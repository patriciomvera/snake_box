import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s29785 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3482023) (lf 57349) (lf 57349)) (node (lf 8486285992611741450374) (lf 8855446079352376918102) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 98531217821735768226848834) (lf 7674539165976971395084) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 141303419363505) (lf 15972810840) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 11544002701) (lf 9372026936926361485336) (lf 11544002701) (lf 11544002701)) (node (lf 16040468655) (lf 1071955127001006092) (lf 16040468655) (lf 16040468655)) (node (lf 102762974726248130400632852) (lf 9445426601454356086804) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 136905708437688)) (node (node (lf 48932092846089) (lf 9150359772062875484200) (lf 48932092846089) (lf 48932092846089)) (node (lf 1466535) (lf 114361222496336) (lf 1466535) (lf 1466535)) (node (lf 1135030266232471708) (lf 936833390794637338) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 70926620958785)) (node (node (lf 1302683) (lf 9371909854331165917228) (lf 1302683) (lf 1302683)) (node (lf 139101174472891) (lf 6493992579054663139336) (lf 139101174472891) (lf 139101174472891)) (node (lf 1126030764565946594) (lf 8781587024572645507120) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3309867))) (node (node (node (lf 1335443) (lf 774704902311346204) (lf 1335443) (lf 1335443)) (node (lf 828759099802157192) (lf 9372063014101892137072) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 13490512009) (lf 7305703363693911605260) (lf 13490512009) (lf 13490512009)) (lf 2007267)) (node (node (lf 5570207763) (lf 6862999529118679597084) (lf 5570207763) (lf 5570207763)) (node (lf 91882494649641645491191848) (lf 1112485875318915098) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 1108003719927611542) (lf 8117414150532183326740) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 70926889492541)) (node (node (lf 10404224882845128286226) (lf 9150449844055423057960) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 3825541145) (lf 140749501890648) (lf 3825541145) (lf 3825541145)) (node (lf 8657838169) (lf 140747824168986) (lf 8657838169) (lf 8657838169)) (lf 9482770506747171569856)) (node (node (lf 105563720745112) (lf 8264979113515059462196) (lf 105563720745112) (lf 105563720745112)) (node (lf 9298023808193998979228) (lf 8781442887394336833544) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 139104396091621) (lf 8781541995173441486908) (lf 139104396091621) (lf 139104396091621)) (lf 3408193))) (node (node (node (lf 11074183301) (lf 8855139800492854706200) (lf 11074183301) (lf 11074183301)) (node (lf 33538393350181) (lf 936847137911209992) (lf 33538393350181) (lf 33538393350181)) (node (lf 5436448781) (lf 8707754992490189996044) (lf 5436448781) (lf 5436448781)) (lf 8121131093)) (node (node (lf 83418980840616371656237074) (lf 9150548916650155622428) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 434227) (lf 1112503468176310308) (lf 434227) (lf 434227)) (node (lf 1794139) (lf 9932832788) (lf 1794139) (lf 1794139)) (lf 9445872513900345131196)) (node (node (lf 51129237069845) (lf 9150666016837537234984) (lf 51129237069845) (lf 51129237069845)) (node (lf 94905178124558541550665754) (lf 6493884492663606050824) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15504007331) (lf 108862657576996) (lf 15504007331) (lf 15504007331)) (lf 3326217)) (node (node (lf 88255274378863047984037892) (lf 9298023806540972556346) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 17114325167) (lf 8707800026287440527368) (lf 17114325167) (lf 17114325167)) (node (lf 69826438291503) (lf 9445669823322025230406) (lf 69826438291503) (lf 69826438291503)) (lf 3211601))) (node (node (node (lf 2751668233) (lf 8265006119719660945432) (lf 2751668233) (lf 2751668233)) (node (lf 103915460010125) (lf 806241099718197260) (lf 103915460010125) (lf 103915460010125)) (node (lf 132506252353737) (lf 8781641047976964751372) (lf 132506252353737) (lf 132506252353737)) (lf 9298276040562678857908)) (node (node (lf 7822230220957885309060) (lf 8855211861385427648542) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 103915996881045) (lf 891816092325429308) (lf 103915996881045) (lf 103915996881045)) (node (lf 105181121517887267174711324) (lf 792718202718519322) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (lf 70927023841377)) (node (node (lf 121506572230797) (lf 9297996777246626889772) (lf 121506572230797) (lf 121506572230797)) (node (lf 68723570860077) (lf 8117233999950018412552) (lf 68723570860077) (lf 68723570860077)) (node (lf 13208400242012121219110) (lf 129753378816036) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3522841)) (node (node (lf 8412526040113757855906) (lf 9372026958916594040896) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12953526449) (lf 9445795890026731372552) (lf 12953526449) (lf 12953526449)) (node (lf 1144045712696983726) (lf 1071971067906162768) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3318163)))) (node (node (node (node (lf 155655) (lf 3449251) (lf 155655) (lf 155655)) (node (lf 31338833158153) (lf 8855473100950141190230) (lf 31338833158153) (lf 31338833158153)) (node (lf 127008023044231) (lf 8707556834106585333772) (lf 127008023044231) (lf 127008023044231)) (node (lf 132507057660081) (lf 140752253354076) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1294470) (lf 8412471988117571960860) (lf 1294470) (lf 1294470)) (node (lf 1450033) (lf 806229005626982420) (lf 1450033) (lf 1450033)) (node (lf 14295916693) (lf 738671708655091732) (lf 14295916693) (lf 14295916693)) (lf 8523833403)) (node (node (lf 10330573028832560988168) (lf 8264925063722461151272) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 2023615) (lf 13959299123) (lf 2023615) (lf 2023615)) (node (lf 6510207007) (lf 8781587012478017601562) (lf 6510207007) (lf 6510207007)) (lf 141304359002337)) (node (node (lf 10671579287) (lf 9371972904725949218860) (lf 10671579287) (lf 10671579287)) (node (lf 139101174472885) (lf 738665111585325064) (lf 139101174472885) (lf 139101174472885)) (node (lf 68726792429613) (lf 1071953475720118320) (lf 68726792429613) (lf 68726792429613)) (lf 3178801))) (node (node (node (lf 1409359877) (lf 783720897659125804) (lf 1409359877) (lf 1409359877)) (node (lf 1342130966965354530) (lf 1112466082901360648) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 745549) (lf 96766418878476) (lf 745549) (lf 745549)) (lf 2023651)) (node (node (lf 14161191059) (lf 9297969746852769595420) (lf 14161191059) (lf 14161191059)) (node (lf 106114751783081) (lf 936847139119169562) (lf 106114751783081) (lf 106114751783081)) (node (lf 66526963769431) (lf 8117459186528457113620) (lf 66526963769431) (lf 66526963769431)) (lf 141304224768189)) (node (node (lf 87421711769747) (lf 9371846801737359360040) (lf 87421711769747) (lf 87421711769747)) (node (lf 12416622745) (lf 1112518865097424988) (lf 12416622745) (lf 12416622745)) (node (lf 70925010313297) (lf 7305703376888051138596) (lf 70925010313297) (lf 70925010313297)) (lf 3162371)) (node (node (lf 123158188507288) (lf 8855301945472603127860) (lf 123158188507288) (lf 123158188507288)) (node (lf 8523358271) (lf 103363220307976) (lf 8523358271) (lf 8523358271)) (node (lf 1135039063399416036) (lf 12617187388) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3162439))) (node (node (node (lf 4764803079) (lf 7379454317788934766616) (lf 4764803079) (lf 4764803079)) (node (lf 59927477755949) (lf 16577003528) (lf 59927477755949) (lf 59927477755949)) (node (lf 5436465223) (lf 8117504218126684389388) (lf 5436465223) (lf 5436465223)) (lf 7852564533)) (node (node (lf 117108257235091) (lf 9371954881531346681884) (lf 117108257235091) (lf 117108257235091)) (node (lf 1482931) (lf 1062947929356861476) (lf 1482931) (lf 1482931)) (node (lf 14832853203) (lf 8707854076080038838292) (lf 14832853203) (lf 14832853203)) (lf 9445872510601273245884)) (node (node (lf 33537050976269) (lf 9372080988917983051816) (lf 33537050976269) (lf 33537050976269)) (node (lf 9224227824150620029082) (lf 630578720528236552) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 59930162520101) (lf 114360215797796) (lf 59930162520101) (lf 59930162520101)) (lf 3260685)) (node (node (lf 99517413499043) (lf 9371954898024021098554) (lf 99517413499043) (lf 99517413499043)) (node (lf 96718788228421268288241712) (lf 9127526408) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 110621361578709332299202606) (lf 120959567364166) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 3342673))) (node (node (node (lf 756688309476966532) (lf 9371846792941266337816) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 846773498580074636) (lf 891811141905858572) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 5839167571) (lf 140746884644876) (lf 5839167571) (lf 5839167571)) (lf 974935)) (node (node (lf 10268893331) (lf 8855446048566051340318) (lf 10268893331) (lf 10268893331)) (node (lf 9002839869819446395028) (lf 1112510066856788028) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123709890977949) (lf 8781442897289941483546) (lf 123709890977949) (lf 123709890977949)) (lf 70927023808577)) (node (node (lf 14832345237) (lf 9371810775139363586092) (lf 14832345237) (lf 14832345237)) (node (lf 68723839311925) (lf 9445399573259522048008) (lf 68723839311925) (lf 68723839311925)) (node (lf 1108016365720846502) (lf 103365904662576) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3277083)) (node (node (lf 8412526040113757855876) (lf 8855401035659521736776) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 581699) (lf 6936642381429482881036) (lf 581699) (lf 581699)) (node (lf 62129856946225) (lf 8781641085360360095824) (lf 62129856946225) (lf 62129856946225)) (lf 3539303)))) (node (node (node (node (lf 548883) (lf 3219847) (lf 548883) (lf 548883)) (node (lf 101716705222821) (lf 9150666047623862812768) (lf 101716705222821) (lf 101716705222821)) (node (lf 1035945575462789254) (lf 6936714439023520940044) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 1085498367919390896)) (node (node (lf 3288440841) (lf 6641602571436743295004) (lf 3288440841) (lf 3288440841)) (node (lf 4362477615) (lf 891811142442729492) (lf 4362477615) (lf 4362477615)) (node (lf 16443416725) (lf 7305703368091958116372) (lf 16443416725) (lf 16443416725)) (lf 16980598971)) (node (node (lf 10268876937) (lf 6862999535715749363752) (lf 10268876937) (lf 10268876937)) (node (lf 9076653869361316282518) (lf 1112518864292118608) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 12913153246644708950046) (lf 1062934181703254042) (lf 12913153246644708950046) (lf 12913153246644708950046)) (lf 141304224751841)) (node (node (lf 15100797085) (lf 9372026947921477763116) (lf 15100797085) (lf 15100797085)) (node (lf 139100905971885) (lf 8781388844198808289288) (lf 139100905971885) (lf 139100905971885)) (node (lf 110016824881924623630434348) (lf 129754184122416) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (lf 3408183))) (node (node (node (lf 2483200005) (lf 1080966172667043898) (lf 2483200005) (lf 2483200005)) (node (lf 3288702989) (lf 1112473779482869768) (lf 3288702989) (lf 3288702989)) (node (lf 745539) (lf 846753701665669132) (lf 745539) (lf 745539)) (lf 2056403)) (node (node (lf 1220629) (lf 8265006121918684200988) (lf 1220629) (lf 1220629)) (node (lf 132504104607917) (lf 16577151002) (lf 132504104607917) (lf 132504104607917)) (node (lf 66526426882073) (lf 9445624759837960749076) (lf 66526426882073) (lf 66526426882073)) (lf 141304224719085)) (node (node (lf 837756402579759250) (lf 9150539916047970631720) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 16711688377) (lf 16577822828) (lf 16711688377) (lf 16711688377)) (node (lf 17248821469) (lf 96768029491236) (lf 17248821469) (lf 17248821469)) (lf 3293443)) (node (node (lf 319523) (lf 8855401024664405458996) (lf 319523) (lf 319523)) (node (lf 12953575611) (lf 8117459179931387346952) (lf 12953575611) (lf 12953575611)) (node (lf 1135039063399366828) (lf 129754989428796) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3342663))) (node (node (node (lf 13355786375) (lf 8855193843688383250456) (lf 13355786375) (lf 13355786375)) (node (lf 59926403915789) (lf 1112519958971924488) (lf 59926403915789) (lf 59926403915789)) (node (lf 7449731143) (lf 9445669791436188024844) (lf 7449731143) (lf 7449731143)) (lf 16712114389)) (node (node (lf 99516071190661) (lf 9372026939125384740892) (lf 99516071190661) (lf 99516071190661)) (node (lf 1482805) (lf 936847140595564592) (lf 1482805) (lf 1482805)) (node (lf 16846119067) (lf 130851816718356) (lf 16846119067) (lf 16846119067)) (lf 1153061709118619886)) (node (node (lf 10478164998020038606860) (lf 9371729710346070769708) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 35738222026805) (lf 8781280757807751200776) (lf 35738222026805) (lf 35738222026805)) (node (lf 15369789605) (lf 990882084149723172) (lf 15369789605) (lf 15369789605)) (lf 3178773)) (node (node (lf 95119098552453) (lf 8265105220901695832128) (lf 95119098552453) (lf 95119098552453)) (node (lf 12953575601) (lf 120955406614536) (lf 12953575601) (lf 12953575601)) (node (lf 140203907735727) (lf 129755660517446) (lf 140203907735727) (lf 140203907735727)) (lf 3195229))) (node (node (node (lf 900812294652502150) (lf 8265105198911463276568) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1062952877763625100) (lf 98415686647820) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14698602707) (lf 6936669407425293664276) (lf 14698602707) (lf 14698602707)) (lf 2023639)) (node (node (lf 10671546515) (lf 6641602578033813061672) (lf 10671546515) (lf 10671546515)) (node (lf 516119) (lf 936857586157355078) (lf 516119) (lf 516119)) (node (lf 139103322218709) (lf 8781496940485470027802) (lf 139103322218709) (lf 139103322218709)) (lf 70926889590897)) (node (node (lf 103914386137229) (lf 7896161321232462676012) (lf 103914386137229) (lf 103914386137229)) (node (lf 33538661785629) (lf 7305604282303086018568) (lf 33538661785629) (lf 33538661785629)) (node (lf 7449976939) (lf 8117459201921619902512) (lf 7449976939) (lf 7449976939)) (lf 3178789)) (node (node (lf 11745435815) (lf 9372026963314640552008) (lf 11745435815) (lf 11745435815)) (node (lf 15302557896) (lf 8117234002149041668108) (lf 15302557896) (lf 15302557896)) (node (lf 70926084186193) (lf 140751448047696) (lf 70926084186193) (lf 70926084186193)) (lf 3260781)))) (node (node (node (node (lf 1204357) (lf 3473791) (lf 1204357) (lf 1204357)) (node (lf 828759099802173604) (lf 9372063005305799114848) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 44535120453641) (lf 90169349013516) (lf 44535120453641) (lf 44535120453641)) (lf 958547)) (node (node (lf 149538950184968) (lf 8264916049926136627228) (lf 149538950184968) (lf 149538950184968)) (node (lf 7583703085) (lf 1062947928283119636) (lf 7583703085) (lf 7583703085)) (node (lf 135254360342726) (lf 96766955749396) (lf 135254360342726) (lf 135254360342726)) (lf 16846250171)) (node (node (lf 828746454143238280) (lf 7822284270745919422504) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 8120639541) (lf 1466456) (lf 8120639541) (lf 8120639541)) (node (lf 6510321753) (lf 8781641055673546145818) (lf 6510321753) (lf 6510321753)) (lf 141303956250817)) (node (node (lf 12953297049) (lf 9298023799943902789678) (lf 12953297049) (lf 12953297049)) (node (lf 9298023808194401697964) (lf 792708307113869320) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 132507057873069) (lf 891816086218522684) (lf 132507057873069) (lf 132507057873069)) (lf 3244349))) (node (node (node (lf 1122437) (lf 1144046255204073539) (lf 1122437) (lf 1122437)) (node (lf 7315234853) (lf 1112485874110955528) (lf 7315234853) (lf 7315234853)) (node (lf 1925339) (lf 7674737324360576057356) (lf 1925339) (lf 1925339)) (lf 1728691)) (node (node (lf 46732801155093) (lf 7896107269240841109532) (lf 46732801155093) (lf 46732801155093)) (node (lf 1080961229026328744) (lf 806241101328810020) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 66526963769417) (lf 8707800032884510294036) (lf 66526963769417) (lf 66526963769417)) (lf 139104664527069)) (node (node (lf 981886983952621714) (lf 8855446054063609479208) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 9150449853405299277976) (lf 17181892736) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 15504023779) (lf 8707709969688055742500) (lf 15504023779) (lf 15504023779)) (lf 3383707)) (node (node (lf 1017911383462019235) (lf 9150666023434607001652) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 12819325103) (lf 9445624753240890982408) (lf 12819325103) (lf 12819325103)) (node (lf 69826572574823) (lf 8117504250012521594950) (lf 69826572574823) (lf 69826572574823)) (lf 3260747))) (node (node (node (lf 13356032135) (lf 8264916047727113371672) (lf 13356032135) (lf 13356032135)) (node (lf 130304007577765) (lf 1112470481216372748) (lf 130304007577765) (lf 130304007577765)) (node (lf 7583965263) (lf 1071933684510818316) (lf 7583965263) (lf 7583965263)) (lf 16980549813)) (node (node (lf 7822122132367603810436) (lf 6346436652957855711262) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 103916265447589) (lf 12013928496) (lf 103916265447589) (lf 103916265447589)) (node (lf 105181121531399715726983244) (lf 7674584209669826576410) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (lf 1148555360443678910)) (node (node (lf 14832345243) (lf 9297969755648862617644) (lf 14832345243) (lf 14832345243)) (node (lf 33539064504365) (lf 6936642379230459625480) (lf 33539064504365) (lf 33539064504365)) (node (lf 16443547813) (lf 120957285662756) (lf 16443547813) (lf 16443547813)) (lf 3326229)) (node (node (lf 99517413499013) (lf 9298167925027583557696) (lf 99517413499013) (lf 99517413499013)) (node (lf 141300197728441) (lf 129751499767816) (lf 141300197728441) (lf 141300197728441)) (node (lf 1144046262788374758) (lf 9445795924111591833670) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 3342685))) (node (node (node (lf 9887797121271134789636) (lf 9150593950447406153752) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 7449600047) (lf 12013633548) (lf 7449600047) (lf 7449600047)) (node (lf 1744981) (lf 8117261028144852451348) (lf 1744981) (lf 1744981)) (lf 13872496543863466033208)) (node (node (lf 14429642887) (lf 8264916056523206393896) (lf 14429642887) (lf 14429642887)) (node (lf 1515687) (lf 13289021510) (lf 1515687) (lf 1515687)) (node (lf 1135030266232520916) (lf 108861986488346) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 70926889525313)) (node (node (lf 8117414155484147122316) (lf 8265105209906579554348) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 95507501207548606221221916) (lf 84671522357256) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 15906726115) (lf 936845485422542896) (lf 15906726115) (lf 15906726115)) (lf 3162411)) (node (node (lf 15503515811) (lf 9150548947436481200212) (lf 15503515811) (lf 15503515811)) (node (lf 15302557828) (lf 9445399575458545303564) (lf 15302557828) (lf 15302557828)) (node (lf 141303419363565) (lf 14764703832) (lf 141303419363565) (lf 141303419363565)) (lf 3260783))))) (node (node (node (node (node (lf 155653) (lf 3391859) (lf 155653) (lf 155653)) (node (lf 1384489) (lf 9150593984532266614870) (lf 1384489) (lf 1384489)) (node (lf 98530627489893313900199942) (lf 693631314334793740) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 132507191877809) (lf 17180917848) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 94568470126724) (lf 8855148809891132719132) (lf 94568470126724) (lf 94568470126724)) (node (lf 16040452263) (lf 1112519959240359948) (lf 16040452263) (lf 16040452263)) (node (lf 12544308438262711230484) (lf 6936714443421567451156) (lf 12544308438262711230484) (lf 12544308438262711230484)) (lf 140754200477880)) (node (node (lf 10330428896601853558792) (lf 9297933724652820332584) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1466519) (lf 135803645395024) (lf 1466519) (lf 1466519)) (node (lf 6510272591) (lf 8117504225823265783834) (lf 6510272591) (lf 6510272591)) (lf 70926084087873)) (node (node (lf 12819095707) (lf 8855446056262632734764) (lf 12819095707) (lf 12819095707)) (node (lf 139100906021037) (lf 6936714436824497684488) (lf 139100906021037) (lf 139100906021037)) (node (lf 1941613) (lf 990888681219489840) (lf 1941613) (lf 1941613)) (lf 3326251))) (node (node (node (lf 89070240841860) (lf 864776894858919964) (lf 89070240841860) (lf 89070240841860)) (node (lf 1342104577880981538) (lf 9372081028500401651824) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 14027399305) (lf 7674638245168773726220) (lf 14027399305) (lf 14027399305)) (lf 2007251)) (node (node (lf 1812127763) (lf 7084360458003596869660) (lf 1812127763) (lf 1812127763)) (node (lf 97318524526761) (lf 846775146571595802) (lf 97318524526761) (lf 97318524526761)) (node (lf 53332287348821) (lf 103364025614356) (lf 53332287348821) (lf 53332287348821)) (lf 70926889361469)) (node (node (lf 10404368998033204142098) (lf 7896107275837910876200) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 8120639513) (lf 14765416540) (lf 8120639513) (lf 8120639513)) (node (lf 8657838161) (lf 8781713113267584204826) (lf 8657838161) (lf 8657838161)) (lf 9482770506746634698944)) (node (node (lf 123155906789528) (lf 8855274923874838855732) (lf 123155906789528) (lf 123155906789528)) (node (lf 4362592315) (lf 7305757404690416893960) (lf 4362592315) (lf 4362592315)) (node (lf 132507057823917) (lf 9445624781828193304636) (lf 132507057823917) (lf 132507057823917)) (lf 3440961))) (node (node (node (lf 1220741) (lf 9150287705672744402968) (lf 1220741) (lf 1220741)) (node (lf 26941055082509) (lf 1112503466297262088) (lf 26941055082509) (lf 26941055082509)) (node (lf 7315628109) (lf 8781541968785162420236) (lf 7315628109) (lf 7315628109)) (lf 8121131061)) (node (node (lf 83418980840616371454885892) (lf 8855446047466539712540) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 483379) (lf 990890335318802468) (lf 483379) (lf 483379)) (node (lf 761947) (lf 1062930883168370708) (lf 761947) (lf 761947)) (lf 9445872513900345000124)) (node (node (lf 33537051025421) (lf 9298239969427482083368) (lf 33537051025421) (lf 33537051025421)) (node (lf 105016045559963) (lf 6936606350433440595976) (lf 105016045559963) (lf 105016045559963)) (node (lf 15772442787) (lf 8707755005684329529380) (lf 15772442787) (lf 15772442787)) (lf 3178765)) (node (node (lf 88255274414894044026257412) (lf 8265105217603160948794) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 17114325151) (lf 8781587002582412951560) (lf 17114325151) (lf 17114325151)) (node (lf 110621361578709332567834702) (lf 990900775847395398) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (lf 3244369))) (node (node (node (lf 4899282953) (lf 9298023787849274884120) (lf 4899282953) (lf 4899282953)) (node (lf 130304812884133) (lf 1112485874379390988) (lf 130304812884133) (lf 130304812884133)) (node (lf 15034097864) (lf 9445723834631716569100) (lf 15034097864) (lf 15034097864)) (lf 991351)) (node (node (lf 1237015) (lf 9371720695450234617886) (lf 1237015) (lf 1237015)) (node (lf 6936804533563976614036) (lf 1112497972228702268) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 105181121531399715324264476) (lf 8117360110635189665818) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (lf 70927023841345)) (node (node (lf 121508719730843) (lf 8855301941074556616748) (lf 121508719730843) (lf 121508719730843)) (node (lf 68723570860061) (lf 81372987424776) (lf 68723570860061) (lf 68723570860061)) (node (lf 131407143526599) (lf 130852890460196) (lf 131407143526599) (lf 131407143526599)) (lf 3162395)) (node (node (lf 8412490009117514285188) (lf 9298276011418640646208) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 17248559289) (lf 9445804897225986129928) (lf 17248559289) (lf 17248559289)) (node (lf 1974385) (lf 1153035862406791248) (lf 1974385) (lf 1974385)) (lf 3342687)))) (node (node (node (node (lf 286727) (lf 3506553) (lf 286727) (lf 286727)) (node (lf 97318121824421) (lf 9150666042126304673878) (lf 97318121824421) (lf 97318121824421)) (node (lf 126458200129735) (lf 8781343810401557757964) (lf 126458200129735) (lf 126458200129735)) (node (lf 141303419117745) (lf 9445804943405474496604) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1425542) (lf 8855193845887406506012) (lf 1425542) (lf 1425542)) (node (lf 3288719405) (lf 806241100255068180) (lf 3288719405) (lf 3288719405)) (node (lf 16443482325) (lf 8117306064141126238228) (lf 16443482325) (lf 16443482325)) (lf 17114833147)) (node (node (lf 10268893333) (lf 8855220874082240544808) (lf 10268893333) (lf 10268893333)) (node (lf 1368215) (lf 13960110160) (lf 1368215) (lf 1368215)) (node (lf 8523620383) (lf 9445669799132769419290) (lf 8523620383) (lf 8523620383)) (lf 141304358969585)) (node (node (lf 12819095707) (lf 8855473077860397006892) (lf 12819095707) (lf 12819095707)) (node (lf 106115557073053) (lf 8117306057544056471560) (lf 106115557073053) (lf 106115557073053)) (node (lf 110016824881924623630630988) (lf 120958090969136) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3391797))) (node (node (node (lf 2483101701) (lf 1080958476085649452) (lf 2483101701) (lf 2483101701)) (node (lf 1417261) (lf 806225706286743560) (lf 1417261) (lf 1417261)) (node (lf 876621) (lf 8707655913298387664908) (lf 876621) (lf 876621)) (lf 2023635)) (node (node (lf 10403111059) (lf 7084387479601361141788) (lf 10403111059) (lf 10403111059)) (node (lf 132503030849705) (lf 936833392875012122) (lf 132503030849705) (lf 132503030849705)) (node (lf 53332287348761) (lf 108861583835156) (lf 53332287348761) (lf 53332287348761)) (lf 139105067180253)) (node (node (lf 102815008792731) (lf 7896161319033439420456) (lf 102815008792731) (lf 102815008792731)) (node (lf 16711622837) (lf 1071977669606621276) (lf 16711622837) (lf 16711622837)) (node (lf 70925010280529) (lf 7674638258362913259556) (lf 70925010280529) (lf 70925010280529)) (lf 3195139)) (node (node (lf 123158188490904) (lf 9298023803242437673012) (lf 123158188490904) (lf 123158188490904)) (node (lf 4228341807) (lf 8781496930589865377800) (lf 4228341807) (lf 4228341807)) (node (lf 1080994218402152620) (lf 1071960072789884988) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3211591))) (node (node (node (lf 1122439) (lf 7822176175558769311768) (lf 1122439) (lf 1122439)) (node (lf 59926672416781) (lf 1062947927477813256) (lf 59926672416781) (lf 59926672416781)) (node (lf 663631) (lf 114358605185036) (lf 663631) (lf 663631)) (lf 7852433461)) (node (node (lf 99516339626131) (lf 8855464061865049227292) (lf 99516339626131) (lf 99516339626131)) (node (lf 1532083) (lf 846775148047990832) (lf 1532083) (lf 1532083)) (node (lf 16846135515) (lf 8781641052375011262484) (lf 16846135515) (lf 16846135515)) (lf 2089087)) (node (node (lf 51129237020685) (lf 7084333445201925619756) (lf 51129237020685) (lf 51129237020685)) (node (lf 1126003273486450842) (lf 8117197971152999383048) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 64328745918501) (lf 8707800041680603316260) (lf 64328745918501) (lf 64328745918501)) (lf 3293453)) (node (node (lf 125905692565667) (lf 9372026955618059157562) (lf 125905692565667) (lf 125905692565667)) (node (lf 11806492703664705601592) (lf 1062924286098604040) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 132507192090855) (lf 8707854103567829532742) (lf 132507192090855) (lf 132507192090855)) (lf 3391829))) (node (node (node (lf 900803497552822404) (lf 7896161310237346398232) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1062952877965025444) (lf 1112497969007476748) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 14430150867) (lf 8781713105571002810380) (lf 14430150867) (lf 14430150867)) (lf 2040055)) (node (node (lf 10671562903) (lf 9298239963929923944478) (lf 10671562903) (lf 10671562903)) (node (lf 9002857884217955877012) (lf 12617932860) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 139103053766869) (lf 7305757414586021543962) (lf 139103053766869) (lf 139103053766869)) (lf 70927023743073)) (node (node (lf 12684861581) (lf 7896107278036934131756) (lf 12684861581) (lf 12684861581)) (node (lf 35738221912093) (lf 6051225685288554807304) (lf 35738221912093) (lf 35738221912093)) (node (lf 1108012517094375590) (lf 8707709976285125509168) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3293467)) (node (node (lf 3154452519) (lf 9298122893429356281928) (lf 3154452519) (lf 3154452519)) (node (lf 15369674953) (lf 7305577262904345001996) (lf 15369674953) (lf 15369674953)) (node (lf 70926084202577) (lf 9445723872015111913552) (lf 70926084202577) (lf 70926084202577)) (lf 3178861)))) (node (node (node (node (lf 548899) (lf 3416479) (lf 548899) (lf 548899)) (node (lf 97318121808009) (lf 9298240000213807661152) (lf 97318121808009) (lf 97318121808009)) (node (lf 126458200121478) (lf 7305649320498383061004) (lf 126458200121478) (lf 126458200121478)) (lf 9445818464107209818288)) (node (node (lf 5435924489) (lf 6862963500321660567580) (lf 5435924489) (lf 5435924489)) (node (lf 7583703087) (lf 936847138716516372) (lf 7583703087) (lf 7583703087)) (node (lf 1098999269653364884) (lf 7674638249566820237332) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 17114816747)) (node (node (lf 12416393365) (lf 7084360464600666636328) (lf 12416393365) (lf 12416393365)) (node (lf 1515577) (lf 1112519963803762768) (lf 1515577) (lf 1515577)) (node (lf 12913288357932333383710) (lf 1071941381092212762) (lf 12913288357932333383710) (lf 12913288357932333383710)) (lf 141304224751809)) (node (node (lf 12953313433) (lf 9298276000423524368428) (lf 12953313433) (lf 12953313433)) (node (lf 139100905971869) (lf 9445471630853560107016) (lf 139100905971869) (lf 139100905971869)) (node (lf 110016824868412175078228012) (lf 130853695766576) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3424567))) (node (node (node (lf 9463472261) (lf 1080987063388209219) (lf 9463472261) (lf 9463472261)) (node (lf 7315267629) (lf 806234502379896840) (lf 7315267629) (lf 7315267629)) (node (lf 876611) (lf 8117414146134136815628) (lf 876611) (lf 876611)) (lf 2056371)) (node (node (lf 46730922074131) (lf 8855301932278463594524) (lf 46730922074131) (lf 46730922074131)) (node (lf 132504104607913) (lf 1062947928685772826) (lf 132504104607913) (lf 132504104607913)) (node (lf 66526963769429) (lf 936830092259754004) (lf 66526963769429) (lf 66526963769429)) (lf 141304224653533)) (node (node (lf 981871590655615122) (lf 8265105207707556298792) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12416524441) (lf 15973376110) (lf 12416524441) (lf 12416524441)) (node (lf 17248821457) (lf 8707655926492527198244) (lf 17248821457) (lf 17248821457)) (lf 3318163)) (node (node (lf 11208532131) (lf 8855446060660679245876) (lf 11208532131) (lf 11208532131)) (node (lf 12953575599) (lf 108860778528776) (lf 12953575599) (lf 12953575599)) (node (lf 1957999) (lf 130854501072956) (lf 1957999) (lf 1957999)) (lf 3162443))) (node (node (node (lf 1237127) (lf 7379472332187444281368) (lf 1237127) (lf 1237127)) (node (lf 59927477723149) (lf 1153019920025387016) (lf 59927477723149) (lf 59927477723149)) (node (lf 909391) (lf 990868890010189836) (lf 909391) (lf 909391)) (lf 16712114357)) (node (node (lf 117110136316053) (lf 9298275991627431346204) (lf 117110136316053) (lf 117110136316053)) (node (lf 33538661720085) (lf 1112503468981616688) (lf 33538661720085) (lf 33538661720085)) (node (lf 1126020867820241050) (lf 140747421515796) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 9445881521099734106302)) (node (node (lf 10537361557) (lf 6862999537914772619308) (lf 10537361557) (lf 10537361557)) (node (lf 35738222026797) (lf 5682263782215928414216) (lf 35738222026797) (lf 35738222026797)) (node (lf 16443613413) (lf 11006574628) (lf 16443613413) (lf 16443613413)) (lf 3195157)) (node (node (lf 125905692598437) (lf 8855401031261475225664) (lf 125905692598437) (lf 125905692598437)) (node (lf 17248559295) (lf 8707854069482969071624) (lf 17248559295) (lf 17248559295)) (node (lf 131407411994799) (lf 130855172161606) (lf 131407411994799) (lf 131407411994799)) (lf 3244381))) (node (node (node (lf 900812294652502148) (lf 8855401009271242670104) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 8707709976289488437388) (lf 135799081992204) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14430134419) (lf 7305604288900155785236) (lf 14430134419) (lf 14430134419)) (lf 2039929)) (node (node (lf 14429642899) (lf 6862963506918730334248) (lf 14429642899) (lf 14429642899)) (node (lf 93696104730989123072213014) (lf 936857582130823238) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 123709890928797) (lf 7674737332057157451802) (lf 123709890928797) (lf 123709890928797)) (lf 70926889590881)) (node (node (lf 121506572181645) (lf 8265096202707324796972) (lf 121506572181645) (lf 121506572181645)) (node (lf 68723570810925) (lf 7674539163777948139528) (lf 68723570810925) (lf 68723570810925)) (node (lf 893035) (lf 108863462883376) (lf 893035) (lf 893035)) (lf 3227941)) (node (node (lf 11342766215) (lf 9298276015816687157320) (lf 11342766215) (lf 11342766215)) (node (lf 14228717700) (lf 81373255860236) (lf 14228717700) (lf 14228717700)) (node (lf 70926084186161) (lf 8781713142954398154832) (lf 70926084186161) (lf 70926084186161)) (lf 3309933)))) (node (node (node (node (lf 1335429) (lf 3211649) (lf 1335429) (lf 1335429)) (node (lf 792726454291169416) (lf 9372081019704308629600) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 48933166964745) (lf 8707601870102859120652) (lf 48933166964745) (lf 48933166964745)) (lf 111830139851395718072385586)) (node (node (lf 1204243) (lf 8855211860285916020764) (lf 1204243) (lf 1204243)) (node (lf 4362477609) (lf 1112518860265586708) (lf 4362477609) (lf 4362477609)) (node (lf 135254360342678) (lf 8707655917696434176020) (lf 135254360342678) (lf 135254360342678)) (lf 16846119099)) (node (node (lf 1269787) (lf 7896071247040891846696) (lf 1269787) (lf 1269787)) (node (lf 4362543145) (lf 2023512) (lf 4362543145) (lf 4362543145)) (node (lf 6510321745) (lf 9445723842328297963546) (lf 6510321745) (lf 6510321745)) (lf 141303956119745)) (node (node (lf 15100780697) (lf 8265105211006091182126) (lf 15100780697) (lf 15100780697)) (node (lf 9298023808194401697948) (lf 8117360100739585015816) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 139104127639781) (lf 8117459208518689669180) (lf 139104127639781) (lf 139104127639781)) (lf 3326269))) (node (node (node (lf 10000375941) (lf 6346382606463792283672) (lf 10000375941) (lf 10000375941)) (node (lf 4094009357) (lf 846775145363636232) (lf 4094009357) (lf 4094009357)) (node (lf 1917146) (lf 891789697939456012) (lf 1917146) (lf 1917146)) (lf 9224480056518695862450)) (node (node (lf 46732801187861) (lf 8855392004271011168284) (lf 46732801187861) (lf 46732801187861)) (node (lf 1080969475564880044) (lf 846775147242684452) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 66526963769369) (lf 8781587009179482718228) (lf 66526963769369) (lf 66526963769369)) (lf 139104664527037)) (node (node (lf 1286173) (lf 9150593959243499175976) (lf 1286173) (lf 1286173)) (node (lf 1531963) (lf 1153051258992459884) (lf 1531963) (lf 1531963)) (node (lf 15772459235) (lf 8781496945983028166692) (lf 15772459235) (lf 15772459235)) (lf 3178761)) (node (node (lf 1351717) (lf 9298239976024551850036) (lf 1351717) (lf 1351717)) (node (lf 12819325087) (lf 936823495189987336) (lf 12819325087) (lf 12819325087)) (node (lf 62129856897071) (lf 114362497499206) (lf 62129856897071) (lf 62129856897071)) (lf 3293515))) (node (node (node (lf 1122313) (lf 8855211858086892765208) (lf 1122313) (lf 1122313)) (node (lf 103915728511117) (lf 806229005090111500) (lf 103915728511117) (lf 103915728511117)) (node (lf 7583965257) (lf 1152998479011446796) (lf 7583965257) (lf 7583965257)) (lf 16443547861)) (node (node (lf 7822230220957885309074) (lf 7379454321087469649950) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 103916265447573) (lf 16577331248) (lf 103916265447573) (lf 103916265447573)) (node (lf 105180088500219139439820828) (lf 90170288537626) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (lf 2105473)) (node (node (lf 86322065875085) (lf 9371756731943835041836) (lf 86322065875085) (lf 86322065875085)) (node (lf 33539064504349) (lf 7305577260705321746440) (lf 33539064504349) (lf 33539064504349)) (node (lf 1099008066820260004) (lf 8707854084876131860516) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3375385)) (node (node (lf 125906229502117) (lf 9371954901322555981888) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953559217) (lf 130851011411976) (lf 12953559217) (lf 12953559217)) (node (lf 1080995317913796782) (lf 990906273405534288) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 3162463))) (node (node (node (lf 94568470126724) (lf 9298167903037351002136) (lf 94568470126724) (lf 94568470126724)) (node (lf 11142328850567662002214) (lf 16577036300) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 64327672078421) (lf 84672327663636) (lf 64327672078421) (lf 64327672078421)) (lf 140754200477940)) (node (node (lf 7895918115861830975622) (lf 8412490009113151242280) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1515671) (lf 16577511494) (lf 1515671) (lf 1515671)) (node (lf 1008927827197329564) (lf 8707755000186771390490) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 70926889394241)) (node (node (lf 1302559) (lf 8486466138791496826924) (lf 1302559) (lf 1302559)) (node (lf 95509714830349899919622172) (lf 8707556831907562078216) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 16846266603) (lf 8117504237917893689392) (lf 16846266603) (lf 16846266603)) (lf 3195179)) (node (node (lf 11745419399) (lf 8855446078252865290324) (lf 11745419399) (lf 11745419399)) (node (lf 1630279) (lf 6493947545257412608012) (lf 1630279) (lf 1630279)) (node (lf 132507192107217) (lf 1062970465587003480) (lf 132507192107217) (lf 132507192107217)) (lf 3285391))))) (node (node (node (node (node (lf 286725) (lf 3252619) (lf 286725) (lf 286725)) (node (lf 22542605918217) (lf 9371954913417183887446) (lf 22542605918217) (lf 22542605918217)) (node (lf 98531217785703672605851654) (lf 8117261023746805940236) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 141303419347153) (lf 1071986461069115480) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 11745353863) (lf 6346436651858344083484) (lf 11745353863) (lf 11745353863)) (node (lf 16040583343) (lf 1153019920293822476) (lf 16040583343) (lf 16040583343)) (node (lf 14832804051) (lf 7305649324896429572116) (lf 14832804051) (lf 14832804051)) (lf 8523849851)) (node (node (lf 10330573028832560988180) (lf 9371720700947792756776) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1564839) (lf 990906279244038224) (lf 1564839) (lf 1564839)) (node (lf 8523620439) (lf 114359544709146) (lf 8523620439) (lf 8523620439)) (lf 116061638510497148122693696)) (node (node (lf 1302679) (lf 9150593961442522431532) (lf 1302679) (lf 1302679)) (node (lf 106115557138605) (lf 7305649318299359805448) (lf 106115557138605) (lf 106115557138605)) (node (lf 68727060930667) (lf 11811881008) (lf 68727060930667) (lf 68727060930667)) (lf 3440943))) (node (node (node (lf 1089541) (lf 1008892084880957468) (lf 1089541) (lf 1089541)) (node (lf 1342130966160048162) (lf 9372081032898448162936) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 114362699792520) (lf 792710506137124876) (lf 114362699792520) (lf 114362699792520)) (lf 2007219)) (node (node (lf 10134659219) (lf 8855247889082935050268) (lf 10134659219) (lf 10134659219)) (node (lf 106114751783085) (lf 891811142845382682) (lf 106114751783085) (lf 106114751783085)) (node (lf 66526426882133) (lf 8781496937186935144468) (lf 66526426882133) (lf 66526426882133)) (lf 68726792364093)) (node (node (lf 10404369013426501156891) (lf 9150485872852442087464) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 12953526453) (lf 16577691740) (lf 12953526453) (lf 12953526453)) (node (lf 53332555800657) (lf 9445804907121590779930) (lf 53332555800657) (lf 53332555800657)) (lf 9482770504547611443392)) (node (node (lf 1008911880251736216) (lf 9297996781644673400884) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 4362592303) (lf 846751502642413576) (lf 4362592303) (lf 4362592303)) (node (lf 139104396091565) (lf 114361826410556) (lf 139104396091565) (lf 139104396091565)) (lf 3522881))) (node (node (node (lf 1351813) (lf 7379409281792660979736) (lf 1351813) (lf 1351813)) (node (lf 59926672416805) (lf 990890333439754248) (lf 59926672416805) (lf 59926672416805)) (node (lf 6241755149) (lf 9445624755439914237964) (lf 6241755149) (lf 6241755149)) (lf 8389566565)) (node (node (lf 83418980840616371656237060) (lf 9150593952646429409308) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 417827) (lf 12013830180) (lf 417827) (lf 417827)) (node (lf 6241869851) (lf 1071938082557329428) (lf 6241869851) (lf 6241869851)) (lf 9445872513899808129212)) (node (node (lf 51129237069837) (lf 9372026945722454507560) (lf 51129237069837) (lf 51129237069837)) (node (lf 855787295844221082) (lf 7305541231908302716936) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1053968771944571042) (lf 936838888352776228) (lf 1053968771944571042) (lf 1053968771944571042)) (lf 3195149)) (node (node (lf 95119098552483) (lf 8855401027962940342330) (lf 95119098552483) (lf 95119098552483)) (node (lf 1581121) (lf 9445669789237164769288) (lf 1581121) (lf 1581121)) (node (lf 110620845065368920025317422) (lf 13288276038) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3260753))) (node (node (node (lf 79791760605869319544422404) (lf 7896107267041817853976) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 130303739076749) (lf 846775145632071692) (lf 130303739076749) (lf 130303739076749)) (node (lf 16107839688) (lf 129751768203276) (lf 16107839688) (lf 16107839688)) (lf 1040503)) (node (node (lf 2080579607) (lf 8855337962174994251806) (lf 2080579607) (lf 2080579607)) (node (lf 9002857885867424759972) (lf 103366106218556) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123709890978005) (lf 96767358402586) (lf 123709890978005) (lf 123709890978005)) (lf 70927023808625)) (node (node (lf 10537312397) (lf 9150449846254446313516) (lf 10537312397) (lf 10537312397)) (node (lf 35738221977645) (lf 8707529810309797806088) (lf 35738221977645) (lf 35738221977645)) (node (lf 131407143297191) (lf 140748495257636) (lf 131407143297191) (lf 131407143297191)) (lf 3195163)) (node (node (lf 8412526037914533249156) (lf 9372062987713613070400) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 17248559281) (lf 5682263784414951669772) (lf 17248559281) (lf 17248559281)) (node (lf 70926084202605) (lf 120960238452816) (lf 70926084202605) (lf 70926084202605)) (lf 3514795)))) (node (node (node (node (lf 548871) (lf 3539321) (lf 548871) (lf 548871)) (node (lf 92919941079177) (lf 9298239994716249522262) (lf 92919941079177) (lf 92919941079177)) (node (lf 117661167575174) (lf 9445426597056309575692) (lf 117661167575174) (lf 117661167575174)) (node (lf 1153054011731837136) (lf 130857722298476) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 1425566) (lf 9297915703657241051164) (lf 1425566) (lf 1425566)) (node (lf 35737416622121) (lf 1112485874916261908) (lf 35737416622121) (lf 35737416622121)) (node (lf 14832803989) (lf 90169885884436) (lf 14832803989) (lf 14832803989)) (lf 16980599019)) (node (node (lf 84122774184073) (lf 9297942731852075089960) (lf 84122774184073) (lf 84122774184073)) (node (lf 2023591) (lf 16577593424) (lf 2023591) (lf 2023591)) (node (lf 8523538463) (lf 990876586591584282) (lf 8523538463) (lf 8523538463)) (lf 141304358772929)) (node (node (lf 10671595673) (lf 9150666019036560490540) (lf 10671595673) (lf 10671595673)) (node (lf 139101174472877) (lf 90169080578056) (lf 139101174472877) (lf 139101174472877)) (node (lf 110016824881924623630630956) (lf 8707854091473201627184) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3506485))) (node (node (node (lf 1409392645) (lf 837768491234181172) (lf 1409392645) (lf 1409392645)) (node (lf 3288703013) (lf 1112470480947937288) (lf 3288703013) (lf 3288703013)) (node (lf 745551) (lf 8781442889593360089100) (lf 745551) (lf 745551)) (lf 2023603)) (node (node (lf 14161240211) (lf 8855274910680699322396) (lf 14161240211) (lf 14161240211)) (node (lf 132504104607919) (lf 1112503467505221658) (lf 132504104607919) (lf 132504104607919)) (node (lf 66526426882121) (lf 8707754996888236507156) (lf 66526426882121) (lf 66526426882121)) (lf 139105067180221)) (node (node (lf 120407194837147) (lf 8265096200508301541416) (lf 120407194837147) (lf 120407194837147)) (node (lf 12953526441) (lf 1153042462899437660) (lf 12953526441) (lf 12953526441)) (node (lf 141302345474257) (lf 792723700276658212) (lf 141302345474257) (lf 141302345474257)) (lf 3227907)) (node (node (lf 1335331) (lf 8855392017465150701620) (lf 1335331) (lf 1335331)) (node (lf 4228341791) (lf 7674737322161552801800) (lf 4228341791) (lf 4228341791)) (node (lf 1135039063399415980) (lf 120958896275516) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3227975))) (node (node (node (lf 10134560903) (lf 7895963151853741735960) (lf 10134560903) (lf 10134560903)) (node (lf 33538124849165) (lf 1112518859460280328) (lf 33538124849165) (lf 33538124849165)) (node (lf 7449747535) (lf 8707800028486463782924) (lf 7449747535) (lf 7449747535)) (lf 16980582645)) (node (node (lf 117108525670547) (lf 9150666010240467468316) (lf 117108525670547) (lf 117108525670547)) (node (lf 1466531) (lf 891811144321777712) (lf 1466531) (lf 1466531)) (node (lf 14832853147) (lf 9445723839029763080212) (lf 14832853147) (lf 14832853147)) (lf 8658083951)) (node (node (lf 51131384569877) (lf 8264925065921484406828) (lf 51131384569877) (lf 51131384569877)) (node (lf 1126004372998078618) (lf 76974940848136) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15906676963) (lf 8781587017975575740452) (lf 15906676963) (lf 15906676963)) (lf 3326221)) (node (node (lf 125906229436579) (lf 8265096213702441074752) (lf 125906229436579) (lf 125906229436579)) (node (lf 11806492703664705568816) (lf 1071931485487562760) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 132507192090799) (lf 8781641079862801956934) (lf 132507192090799) (lf 132507192090799)) (lf 3277145))) (node (node (node (lf 900812293645844612) (lf 8265096191712208519192) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1062946280693858444) (lf 936847138179645452) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14698586323) (lf 9445804899425009385484) (lf 14698586323) (lf 14698586323)) (lf 2089207)) (node (node (lf 10268893319) (lf 9372026940224896368670) (lf 10268893319) (lf 10268893319)) (node (lf 466983) (lf 1062952878165819452) (lf 466983) (lf 466983)) (node (lf 121510733455517) (lf 8117414153830718210074) (lf 121510733455517) (lf 121510733455517)) (lf 70927023743041)) (node (node (lf 14832345229) (lf 8855337969871575646252) (lf 14832345229) (lf 14832345229)) (node (lf 68723839311917) (lf 6493947543058389352456) (lf 68723839311917) (lf 68723839311917)) (node (lf 1108016365720617126) (lf 7674737344151785357360) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3326235)) (node (node (lf 6912598055) (lf 9371909869724328706120) (lf 6912598055) (lf 6912598055)) (node (lf 14295834757) (lf 7674512144379207122956) (lf 14295834757) (lf 14295834757)) (node (lf 70926084202545) (lf 129756331606096) (lf 70926084202545) (lf 70926084202545)) (lf 3195245)))) (node (node (node (node (lf 9518817198302440767492) (lf 3539325) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 101716168319113) (lf 9372026976508780085344) (lf 101716168319113) (lf 101716168319113)) (node (lf 1646665) (lf 7674584201973245181964) (lf 1646665) (lf 1646665)) (lf 1153054011731607728)) (node (node (lf 5436219405) (lf 7084324429206577840156) (lf 5436219405) (lf 5436219405)) (node (lf 3288703017) (lf 1112503467102568468) (lf 3288703017) (lf 3288703017)) (node (lf 1761367) (lf 792714904183635988) (lf 1761367) (lf 1761367)) (lf 17114816731)) (node (node (lf 101715094446217) (lf 8855247895680004816936) (lf 101715094446217) (lf 101715094446217)) (node (lf 4362543157) (lf 1153035865829670992) (lf 4362543157) (lf 4362543157)) (node (lf 12913288357932064948254) (lf 120956614574106) (lf 12913288357932064948254) (lf 12913288357932064948254)) (lf 141304224686305)) (node (node (lf 15100797081) (lf 9372062976718496792620) (lf 15100797081) (lf 15100797081)) (node (lf 139100905906333) (lf 7305703361494888349704) (lf 139100905906333) (lf 139100905906333)) (node (lf 110016824881924623227781164) (lf 140749300564016) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (lf 3506491))) (node (node (node (lf 10000343173) (lf 1135030259721961539) (lf 10000343173) (lf 10000343173)) (node (lf 4094009381) (lf 1112479277041090568) (lf 4094009381) (lf 4094009381)) (node (lf 876635) (lf 103363488743436) (lf 876635) (lf 876635)) (lf 1859795)) (node (node (lf 29139004497941) (lf 9298023790048298139676) (lf 29139004497941) (lf 29139004497941)) (node (lf 864788446912544936) (lf 1071955127940530202) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 53332287332377) (lf 8117504222524730900500) (lf 53332287332377) (lf 53332287332377)) (lf 141304224653501)) (node (node (lf 981886983952629915) (lf 8855401018067335692328) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 16711622825) (lf 16577839214) (lf 16711622825) (lf 16711622825)) (node (lf 140752589652176) (lf 7305757420083579682852) (lf 140752589652176) (lf 140752589652176)) (lf 3326211)) (node (node (lf 15235063971) (lf 9298167918430513791028) (lf 15235063971) (lf 15235063971)) (node (lf 12953575583) (lf 8707754990291166740488) (lf 12953575583) (lf 12953575583)) (node (lf 62129856929895) (lf 140750105870396) (lf 62129856929895) (lf 62129856929895)) (lf 3195211))) (node (node (node (lf 1368199) (lf 7822194189957278826520) (lf 1368199) (lf 1368199)) (node (lf 103915728511141) (lf 1153057303420731400) (lf 103915728511141) (lf 103915728511141)) (node (lf 1712209) (lf 9395961868) (lf 1712209) (lf 1712209)) (lf 16980549861)) (node (node (lf 117110136348821) (lf 9372062967922403770396) (lf 117110136348821) (lf 117110136348821)) (node (lf 93091568025198314593337364) (lf 135801497911344) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1810525) (lf 8781713109969049321492) (lf 1810525) (lf 1810525)) (lf 1153061709118619838)) (node (node (lf 10537361549) (lf 7084360466799689891884) (lf 10537361549) (lf 10537361549)) (node (lf 35738222026781) (lf 6051198663690790535176) (lf 35738222026781) (lf 35738222026781)) (node (lf 134706081079461) (lf 1062939679261392932) (lf 134706081079461) (lf 134706081079461)) (lf 3227925)) (node (node (lf 125906229469349) (lf 8855446067257749012544) (lf 125906229469349) (lf 125906229469349)) (node (lf 106115557171377) (lf 8781641045777941495816) (lf 106115557171377) (lf 106115557171377)) (node (lf 140203773485231) (lf 140750776959046) (lf 140203773485231) (lf 140203773485231)) (lf 3277149))) (node (node (node (lf 1155085) (lf 9150548914451132366872) (lf 1155085) (lf 1155085)) (node (lf 1433647) (lf 990890333708189708) (lf 1433647) (lf 1433647)) (node (lf 14698569875) (lf 7674539170375017906196) (lf 14698569875) (lf 14698569875)) (lf 13872528070710259515448)) (node (node (lf 10671546503) (lf 7084324435803647606824) (lf 10671546503) (lf 10671546503)) (node (lf 1515699) (lf 1112503470458011718) (lf 1515699) (lf 1515699)) (node (lf 139103322218653) (lf 891797394520850458) (lf 139103322218653) (lf 139103322218653)) (lf 70926889590849)) (node (node (lf 121508719730837) (lf 8855392013067104190508) (lf 121508719730837) (lf 121508719730837)) (node (lf 68723570810909) (lf 693629115311538184) (lf 68723570810909) (lf 68723570810909)) (node (lf 909419) (lf 8707755012281399296048) (lf 909419) (lf 909419)) (lf 3309861)) (node (node (lf 15503532199) (lf 8265105231896812109908) (lf 15503532199) (lf 15503532199)) (node (lf 15302459524) (lf 8707529812508821061644) (lf 15302459524) (lf 15302459524)) (node (lf 62129722499121) (lf 9445795929609149972560) (lf 62129722499121) (lf 62129722499121)) (lf 3342701)))) (node (node (node (node (lf 1204359) (lf 3277185) (lf 1204359) (lf 1204359)) (node (lf 828755251310133384) (lf 9372026979807314968678) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 48933703852041) (lf 8781388846397831544844) (lf 48933703852041) (lf 48933703852041)) (lf 2023669)) (node (node (lf 1543675923) (lf 9297933718055750565916) (lf 1543675923) (lf 1543675923)) (node (lf 62126769446953) (lf 806234503587856410) (lf 62126769446953) (lf 62126769446953)) (node (lf 1108003719927611542) (lf 8781442893991406600212) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 2072701)) (node (node (lf 32437673631771) (lf 8265006128515753967656) (lf 32437673631771) (lf 32437673631771)) (node (lf 4362543129) (lf 129754385449048) (lf 4362543129) (lf 4362543129)) (node (lf 8657838173) (lf 129752707727386) (lf 8657838173) (lf 8657838173)) (lf 9482770506747171700960)) (node (node (lf 15101075613) (lf 8855446057362144362542) (lf 15101075613) (lf 15101075613)) (node (lf 9298023808194401632412) (lf 96766150443016) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 130307900350637) (lf 108864268189756) (lf 130307900350637) (lf 130307900350637)) (lf 3350935))) (node (node (node (lf 11074117765) (lf 7822122132363240767512) (lf 11074117765) (lf 11074117765)) (node (lf 7315365933) (lf 891811141637423112) (lf 7315365933) (lf 7315365933)) (node (lf 6241787981) (lf 8117459182130410602508) (lf 6241787981) (lf 6241787981)) (lf 8389599349)) (node (node (lf 83417800140907063963435012) (lf 8265105201110486532124) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1080969475564880040) (lf 891811143516471332) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 66526426767385) (lf 9445669795834234535956) (lf 66526426767385) (lf 66526426767385)) (lf 139104127525053)) (node (node (lf 15944730714125) (lf 9298167911833444024360) (lf 15944730714125) (lf 15944730714125)) (node (lf 4094124059) (lf 5460866824533992112136) (lf 4094124059) (lf 4094124059)) (node (lf 15369789603) (lf 7674737337554715590692) (lf 15369789603) (lf 15369789603)) (lf 3211529)) (node (node (lf 55528894308389) (lf 9372026952319524274228) (lf 55528894308389) (lf 55528894308389)) (node (lf 17114325179) (lf 8117504215927661133832) (lf 17114325179) (lf 17114325179)) (node (lf 69826572574767) (lf 8707800060372300988486) (lf 69826572574767) (lf 69826572574767)) (lf 3342667))) (node (node (node (lf 2751537159) (lf 9150359763266782461976) (lf 2751537159) (lf 2751537159)) (node (lf 130304812916909) (lf 1112473779751305228) (lf 130304812916909) (lf 130304812916909)) (node (lf 7584096337) (lf 120955675049996) (lf 7584096337) (lf 7584096337)) (lf 16443547829)) (node (node (lf 7822230218758660702340) (lf 7895981169550786134046) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 101716973625493) (lf 1062947930162167856) (lf 101716973625493) (lf 101716973625493)) (node (lf 105181121531399715726983196) (lf 7305703371390492999706) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (lf 70927023841401)) (node (node (lf 103914386186389) (lf 7084387488397454164012) (lf 103914386186389) (lf 103914386186389)) (node (lf 68723570860085) (lf 7674512142180183867400) (lf 68723570860085) (lf 68723570860085)) (node (lf 1892455) (lf 8781641061171104284708) (lf 1892455) (lf 1892455)) (lf 3408153)) (node (node (lf 125906229436549) (lf 9150666030031676768320) (lf 125906229436549) (lf 125906229436549)) (node (lf 141300197728433) (lf 140746616209416) (lf 141300197728433) (lf 141300197728433)) (node (lf 1144046262788374702) (lf 13959364688) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 3211615))) (node (node (node (lf 10470137988) (lf 9150666008041444212760) (lf 10470137988) (lf 10470137988)) (node (lf 11879702695) (lf 1062947927746248716) (lf 11879702695) (lf 11879702695)) (node (lf 51133264076821) (lf 8707556838504631844884) (lf 51133264076821) (lf 51133264076821)) (lf 1153058410315284664)) (node (node (lf 1253401) (lf 8486276985408123666472) (lf 1253401) (lf 1253401)) (node (lf 2023609) (lf 1062958375723958342) (lf 2023609) (lf 2023609)) (node (lf 1135030266232520860) (lf 8781541976481743814682) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 70926621089889)) (node (node (lf 2080595991) (lf 8855401020266358947884) (lf 2080595991) (lf 2080595991)) (node (lf 106115557187765) (lf 8781343808202534502408) (lf 106115557187765) (lf 106115557187765)) (node (lf 16040943843) (lf 114361021104176) (lf 16040943843) (lf 16040943843)) (lf 3244331)) (node (node (lf 15503581351) (lf 9150593983432754987092) (lf 15503581351) (lf 15503581351)) (node (lf 56630687899719) (lf 6936669403027247153164) (lf 56630687899719) (lf 56630687899719)) (node (lf 132507192107185) (lf 1153042459476590680) (lf 132507192107185) (lf 132507192107185)) (lf 3309935))))) (node (node (node (node (node (lf 548869) (lf 3424633) (lf 548869) (lf 548869)) (node (lf 26940786647049) (lf 8855464093750886432854) (lf 26940786647049) (lf 26940786647049)) (node (lf 98531217821735768159698950) (lf 84671790792716) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 141303419347121) (lf 129757136912476) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 11678236806) (lf 7084306414808068325404) (lf 11678236806) (lf 11678236806)) (node (lf 1071961176731410598) (lf 1153057303689166860) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 121510330785941) (lf 7674584206371291693076) (lf 121510330785941) (lf 121510330785941)) (lf 8389615675)) (node (node (lf 84628054252196339615170568) (lf 7084333443002902364200) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1564823) (lf 1112510068198965328) (lf 1564823) (lf 1564823)) (node (lf 6510272543) (lf 8707800036183045177370) (lf 6510272543) (lf 6510272543)) (lf 116061638501487749844697152)) (node (node (lf 1564831) (lf 9371954890327439704108) (lf 1564831) (lf 1564831)) (node (lf 106115557138589) (lf 7674584199774221926408) (lf 106115557138589) (lf 106115557138589)) (node (lf 59930565189677) (lf 1062946276331159600) (lf 59930565189677) (lf 59930565189677)) (lf 3522863))) (node (node (node (lf 872488965) (lf 1144000075715338268) (lf 872488965) (lf 872488965)) (node (lf 1342130966965370924) (lf 806221308240166920) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 647245) (lf 8117360102938608271372) (lf 647245) (lf 647245)) (lf 2056439)) (node (node (lf 10403094675) (lf 9150395794262824747036) (lf 10403094675) (lf 10403094675)) (node (lf 132503030849709) (lf 936833390257528858) (lf 132503030849709) (lf 132503030849709)) (node (lf 48934106603545) (lf 7674737328758622568468) (lf 48934106603545) (lf 48934106603545)) (lf 114852675792889672658419772)) (node (node (lf 10404369013426366930962) (lf 9298059825442386935848) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 12416622761) (lf 1062970470351863900) (lf 12416622761) (lf 12416622761)) (node (lf 70925010313305) (lf 6936768495413189017636) (lf 70925010313305) (lf 70925010313305)) (lf 9482761497348356702400)) (node (node (lf 123158188507292) (lf 8265006135112823734324) (lf 123158188507292) (lf 123158188507292)) (node (lf 4362592287) (lf 8117414143935113560072) (lf 4362592287) (lf 4362592287)) (node (lf 139104127590573) (lf 990895278289256508) (lf 139104127590573) (lf 139104127590573)) (lf 3547567))) (node (node (node (lf 1105927) (lf 6346436649659320827928) (lf 1105927) (lf 1105927)) (node (lf 33538393350157) (lf 12013600776) (lf 33538393350157) (lf 33538393350157)) (node (lf 7315496973) (lf 936825694213242892) (lf 7315496973) (lf 7315496973)) (lf 8389566517)) (node (node (lf 99516071190675) (lf 9298167905236374257692) (lf 99516071190675) (lf 99516071190675)) (node (lf 417811) (lf 16577232932) (lf 417811) (lf 417811)) (node (lf 745499) (lf 120956211920916) (lf 745499) (lf 745499)) (lf 9335178535360133824700)) (node (node (lf 51131384569883) (lf 9298275998224501112872) (lf 51131384569883) (lf 51131384569883)) (node (lf 1126004373065261234) (lf 7674476113383164837896) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1876069) (lf 8117504231320823922724) (lf 1876069) (lf 1876069)) (lf 3244301)) (node (node (lf 125905424130211) (lf 9298167921729048674362) (lf 125905424130211) (lf 125905424130211)) (node (lf 70922862567473) (lf 990866690986934280) (lf 70922862567473) (lf 70922862567473)) (node (lf 110621361578709332567638062) (lf 1071965570348023878) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 3293521))) (node (node (node (lf 110512261243017) (lf 9298059816646293913624) (lf 110512261243017) (lf 110512261243017)) (node (lf 130304812884109) (lf 1112492471449255948) (lf 130304812884109) (lf 130304812884109)) (node (lf 16107962577) (lf 130851279847436) (lf 16107962577) (lf 16107962577)) (lf 974951)) (node (node (lf 5838675991) (lf 8855401012569777553438) (lf 5838675991) (lf 5838675991)) (node (lf 9002857885867424759956) (lf 990895284127760444) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 139103322218715) (lf 8707655920994969059354) (lf 139103322218715) (lf 139103322218715)) (lf 70927023808609)) (node (node (lf 12684861589) (lf 9298023798844391161900) (lf 12684861589) (lf 12684861589)) (node (lf 35738221977629) (lf 8781316786604770230280) (lf 35738221977629) (lf 35738221977629)) (node (lf 1108016365720846534) (lf 8781713118765142343716) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3244315)) (node (node (lf 8412526040113556504708) (lf 9372081002112122585152) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 9445602264933595545776) (lf 6493920523659648335884) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 62129856946257) (lf 8707854109065387671632) (lf 62129856946257) (lf 62129856946257)) (lf 3424615)))) (node (node (node (node (lf 286739) (lf 3187075) (lf 286739) (lf 286739)) (node (lf 97318121824393) (lf 9372026971011221946454) (lf 97318121824393) (lf 97318121824393)) (node (lf 126457260597382) (lf 6493992581253686394892) (lf 126457260597382) (lf 126457260597382)) (node (lf 1153054011731837104) (lf 140753327095916) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 11678236806) (lf 9371702679952213475356) (lf 11678236806) (lf 11678236806)) (node (lf 3288719401) (lf 846775146168942612) (lf 3288719401) (lf 3288719401)) (node (lf 134705007206549) (lf 8781388850795878055956) (lf 134705007206549) (lf 134705007206549)) (lf 16980599003)) (node (node (lf 10268893321) (lf 9371729708147047514152) (lf 10268893321) (lf 10268893321)) (node (lf 2023575) (lf 1062963873282097232) (lf 2023575) (lf 2023575)) (node (lf 12913288357932333449294) (lf 10335485978) (lf 12913288357932333449294) (lf 12913288357932333449294)) (lf 141304224751857)) (node (node (lf 12953313437) (lf 9298239971626505338924) (lf 12953313437) (lf 12953313437)) (node (lf 139101174472861) (lf 8707601867903835865096) (lf 139101174472861) (lf 139101174472861)) (node (lf 110016382146554406048989228) (lf 8781641067768174051376) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3359031))) (node (node (node (lf 2483134469) (lf 1080962874132160564) (lf 2483134469) (lf 2483134469)) (node (lf 4094042157) (lf 806229004821676040) (lf 4094042157) (lf 4094042157)) (node (lf 876623) (lf 7305757406889440149516) (lf 876623) (lf 876623)) (lf 2056419)) (node (node (lf 7748434236364146507923) (lf 9297996768450533867548) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 132503030833321) (lf 990890334647713818) (lf 132503030833321) (lf 132503030833321)) (node (lf 48934106505241) (lf 8781541973183208931348) (lf 48934106505241) (lf 48934106505241)) (lf 139105067049149)) (node (node (lf 120409073901723) (lf 8855392010868080934952) (lf 120409073901723) (lf 120409073901723)) (node (lf 12953526425) (lf 15839158380) (lf 12953526425) (lf 12953526425)) (node (lf 15101305041) (lf 8117360116132747804708) (lf 15101305041) (lf 15101305041)) (lf 3260675)) (node (node (lf 303139) (lf 8265105214304626065460) (lf 303139) (lf 303139)) (node (lf 8523341883) (lf 891787498916200456) (lf 8523341883) (lf 8523341883)) (node (lf 1135037413930598572) (lf 8781641074365243818044) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3260743))) (node (node (node (lf 11208302727) (lf 8264898033328603856920) (lf 11208302727) (lf 11208302727)) (node (lf 59927477723173) (lf 1071955126732570632) (lf 59927477723173) (lf 59927477723173)) (node (lf 647239) (lf 8781587004781436207116) (lf 647239) (lf 647239)) (lf 16712114405)) (node (node (lf 117110136283283) (lf 9298239962830412316700) (lf 117110136283283) (lf 117110136283283)) (node (lf 1466515) (lf 1112497971423395888) (lf 1466515) (lf 1466515)) (node (lf 14698569883) (lf 129752305074196) (lf 14698569883) (lf 14698569883)) (lf 115457138711704186634747966)) (node (node (lf 51131384569869) (lf 8855220876281263800364) (lf 51131384569869) (lf 51131384569869)) (node (lf 1548349) (lf 8707493781512778776584) (lf 1548349) (lf 1548349)) (node (lf 130307497681061) (lf 9445669804630327558180) (lf 130307497681061) (lf 130307497681061)) (lf 3457297)) (node (node (lf 99517413531813) (lf 8855392024062220468288) (lf 99517413531813) (lf 99517413531813)) (node (lf 12953575613) (lf 1152996279988191240) (lf 12953575613) (lf 12953575613)) (node (lf 132507192058031) (lf 9445723866517553774662) (lf 132507192058031) (lf 132507192058031)) (lf 3178845))) (node (node (node (lf 7379454317793297612932) (lf 9150539907251877609496) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1062952877965025420) (lf 1112503466565697548) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 14295916691) (lf 6493947549655459119124) (lf 14295916691) (lf 14295916691)) (lf 2023655)) (node (node (lf 14429659287) (lf 6420241649148895789096) (lf 14429659287) (lf 14429659287)) (node (lf 466967) (lf 936857579513495603) (lf 466967) (lf 466967)) (node (lf 139103053766813) (lf 103364428267546) (lf 139103053766813) (lf 139103053766813)) (lf 70927023611969)) (node (node (lf 14832607389) (lf 9150485875051465343020) (lf 14832607389) (lf 14832607389)) (node (lf 68723839311901) (lf 6936669400828223897608) (lf 68723839311901) (lf 68723839311901)) (node (lf 1925227) (lf 891809489148756016) (lf 1925227) (lf 1925227)) (lf 3490077)) (node (node (lf 11342766243) (lf 8855473093253559795784) (lf 11342766243) (lf 11342766243)) (node (lf 15369576581) (lf 666609716570521612) (lf 15369576581) (lf 15369576581)) (node (lf 62129856716849) (lf 130855843250256) (lf 62129856716849) (lf 62129856716849)) (lf 3244397)))) (node (node (node (node (lf 1106053) (lf 3383707) (lf 1106053) (lf 1106053)) (node (lf 101716705222793) (lf 9298276029010826690656) (lf 101716705222793) (lf 101716705222793)) (node (lf 48933703852103) (lf 738667310608580620) (lf 48933703852103) (lf 48933703852103)) (lf 1153054011597390000)) (node (node (lf 5436219401) (lf 7895981168451274506268) (lf 5436219401) (lf 5436219401)) (node (lf 4362477613) (lf 990890334245060628) (lf 4362477613) (lf 4362477613)) (node (lf 5973401671) (lf 8117360107336654782484) (lf 5973401671) (lf 5973401671)) (lf 17114816699)) (node (node (lf 12416393353) (lf 8855274917277769089064) (lf 12416393353) (lf 12416393353)) (node (lf 3825639449) (lf 1153057308252569680) (lf 3825639449) (lf 3825639449)) (node (lf 1843297) (lf 8707854079378573721626) (lf 1843297) (lf 1843297)) (lf 141304224686273)) (node (node (lf 15101075615) (lf 9372080991117006307372) (lf 15101075615) (lf 15101075615)) (node (lf 7084401006900703232156) (lf 7674638242969750470664) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 139104396091627) (lf 7674737350748855124028) (lf 139104396091627) (lf 139104396091627)) (lf 3178813))) (node (node (node (lf 11074084997) (lf 1144037459110920259) (lf 11074084997) (lf 11074084997)) (node (lf 3020201997) (lf 806241099449761800) (lf 3020201997) (lf 3020201997)) (node (lf 12175328519692063703106) (lf 8781496932788888633356) (lf 12175328519692063703106) (lf 12175328519692063703106)) (lf 1859763)) (node (node (lf 46731190542357) (lf 9371810766343270563868) (lf 46731190542357) (lf 46731190542357)) (node (lf 8855301943827497320616) (lf 1153019921233346586) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 66526426865689) (lf 114359142055956) (lf 66526426865689) (lf 66526426865689)) (lf 141304224522429)) (node (node (lf 981886983818403986) (lf 9150548923247225389096) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 16711622809) (lf 17181335680) (lf 16711622809) (lf 16711622809)) (node (lf 6913040483) (lf 103365099356196) (lf 6913040483) (lf 6913040483)) (lf 3514795)) (node (node (lf 15235080355) (lf 9371954894725486215220) (lf 15235080355) (lf 15235080355)) (node (lf 17114341567) (lf 8781541966586139164680) (lf 17114341567) (lf 17114341567)) (node (lf 69826572574827) (lf 936857580050448454) (lf 69826572574827) (lf 69826572574827)) (lf 3244363))) (node (node (node (lf 1630343) (lf 7895981166252251250712) (lf 1630343) (lf 1630343)) (node (lf 97318390243469) (lf 806225706555179020) (lf 97318390243469) (lf 97318390243469)) (node (lf 6510223439) (lf 1062926485121859596) (lf 6510223439) (lf 6510223439)) (lf 16980549845)) (node (node (lf 6641530511650192507012) (lf 9372080982320913285148) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 93091568007182266614972436) (lf 990890336124108848) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 68725718556701) (lf 7305649328194964455450) (lf 68725718556701) (lf 68725718556701)) (lf 1153061708850118846)) (node (node (lf 12684861595) (lf 8855247897879028072492) (lf 12684861595) (lf 12684861595)) (node (lf 68723839311931) (lf 6493920521460625080328) (lf 68723839311931) (lf 68723839311931)) (node (lf 15906676901) (lf 1071946878650351652) (lf 15906676901) (lf 15906676901)) (lf 3293461)) (node (node (lf 125905424130181) (lf 9150593972437638709312) (lf 125905424130181) (lf 125905424130181)) (node (lf 12953559225) (lf 9445723832432693313544) (lf 12953559225) (lf 12953559225)) (node (lf 140203773452463) (lf 8781713137456840015942) (lf 140203773452463) (lf 140203773452463)) (lf 3293533))) (node (node (node (lf 3020136461) (lf 8855446045267516456984) (lf 3020136461) (lf 3020136461)) (node (lf 7449485359) (lf 1112510063635562508) (lf 7449485359) (lf 7449485359)) (node (lf 981902380739747986) (lf 693635712381304852) (lf 981902380739747986) (lf 981902380739747986)) (lf 113643749955258445950812216)) (node (node (lf 14429708439) (lf 7895981175048344272936) (lf 14429708439) (lf 14429708439)) (node (lf 1564857) (lf 990900781685899334) (lf 1564857) (lf 1564857)) (node (lf 139103053717661) (lf 8117459189826991996954) (lf 139103053717661) (lf 139103053717661)) (lf 70926889525345)) (node (node (lf 121508719730829) (lf 9150539918246993887276) (lf 121508719730829) (lf 121508719730829)) (node (lf 68723570745373) (lf 8117261021547782684680) (lf 68723570745373) (lf 68723570745373)) (node (lf 16040960235) (lf 8781541988576371720240) (lf 16040960235) (lf 16040960235)) (lf 3326245)) (node (node (lf 11745419427) (lf 8855401042256591503444) (lf 11745419427) (lf 11745419427)) (node (lf 125358554284164) (lf 8781316788803793485836) (lf 125358554284164) (lf 125358554284164)) (node (lf 70926083956785) (lf 9445804936808404729936) (lf 70926083956785) (lf 70926083956785)) (lf 3211631)))) (node (node (node (node (lf 1335431) (lf 3309953) (lf 1335431) (lf 1335431)) (node (lf 828759099802173576) (lf 9298276037806919712880) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 14027399367) (lf 6936768482219049484300) (lf 14027399367) (lf 14027399367)) (lf 2056437)) (node (node (lf 1812111379) (lf 9371720694350722990108) (lf 1812111379) (lf 1812111379)) (node (lf 7583834161) (lf 806241100657721370) (lf 7583834161) (lf 7583834161)) (node (lf 135254360244374) (lf 7305757411287486660628) (lf 135254360244374) (lf 135254360244374)) (lf 70926889492573)) (node (node (lf 32437539397651) (lf 8855301938875533361192) (lf 32437539397651) (lf 32437539397651)) (node (lf 8120705081) (lf 135805658841176) (lf 8120705081) (lf 8120705081)) (node (lf 6510288977) (lf 130852219371546) (lf 6510288977) (lf 6510288977)) (lf 9482770506747171700928)) (node (node (lf 15101075609) (lf 7084387492795500675124) (lf 15101075609) (lf 15101075609)) (node (lf 9298010295745849426076) (lf 8707655911099364409352) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 139104127639725) (lf 8707755018878469062716) (lf 139104127639725) (lf 139104127639725)) (lf 3375425))) (node (node (node (lf 1155205) (lf 7895909108658213191704) (lf 1155205) (lf 1155205)) (node (lf 7315234829) (lf 1112497968739041288) (lf 7315234829) (lf 7315234829)) (node (lf 7315529805) (lf 108861046964236) (lf 7315529805) (lf 7315529805)) (lf 8121131109)) (node (node (lf 83418980732527781374738436) (lf 8855401011470265925660) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1080969475564863656) (lf 936847139790258212) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 103971162662587912732344344) (lf 990873288056700948) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 9445872513900345131228)) (node (node (lf 33537051025429) (lf 9371954888128416448552) (lf 33537051025429) (lf 33537051025429)) (node (lf 8254890043) (lf 6051162634893771505672) (lf 8254890043) (lf 8254890043)) (node (lf 15772475619) (lf 8117459195324550135844) (lf 15772475619) (lf 15772475619)) (lf 3227913)) (node (node (lf 88253503491431971867082756) (lf 8265006138411358617658) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12819226783) (lf 114358336749576) (lf 12819226783) (lf 12819226783)) (node (lf 69826438324327) (lf 8781587036667273412678) (lf 69826438324327) (lf 69826438324327)) (lf 3178833))) (node (node (node (lf 22541666164743) (lf 9371720692151699734552) (lf 22541666164743) (lf 22541666164743)) (node (lf 130304007577741) (lf 806234502648332300) (lf 130304007577741) (lf 130304007577741)) (node (lf 101553901350691461298487368) (lf 8707854071681992327180) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (lf 16443416757)) (node (node (lf 7822230220957683957892) (lf 8264916051025648255006) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 134702591025301) (lf 1112518862144634928) (lf 134702591025301) (lf 134702591025301)) (node (lf 105181121531399715726917660) (lf 7674638252865355120666) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (lf 70927023841393)) (node (node (lf 103914386186381) (lf 8855274919476792344620) (lf 103914386186381) (lf 103914386186381)) (node (lf 33539064438813) (lf 666607517547266056) (lf 33539064438813) (lf 33539064438813)) (node (lf 61029808136231) (lf 9445723847825856102436) (lf 61029808136231) (lf 61029808136231)) (lf 3490073)) (node (node (lf 6641602578041397330052) (lf 9298239982621621616704) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 17248559293) (lf 8781713103371979554824) (lf 17248559293) (lf 17248559293)) (node (lf 1144046262788341934) (lf 1062963868517204048) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 3277151))) (node (node (node (lf 11543879812) (lf 9298239960631389061144) (lf 11543879812) (lf 11543879812)) (node (lf 12819243183) (lf 1112518859728715788) (lf 12819243183) (lf 12819243183)) (node (lf 12544200349672429731860) (lf 8781343814799604269076) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 1153058410315284664)) (node (node (lf 48929945329673) (lf 8855211866882985787432) (lf 48929945329673) (lf 48929945329673)) (node (lf 1564851) (lf 1112518863621029958) (lf 1564851) (lf 1564851)) (node (lf 1135028616763703452) (lf 9445624763136495632410) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 70926621089857)) (node (node (lf 10671579287) (lf 9150548925446248644652) (lf 10671579287) (lf 10671579287)) (node (lf 106115557187757) (lf 9445426594857286320136) (lf 106115557187757) (lf 106115557187757)) (node (lf 16846282987) (lf 8707800048277673082928) (lf 16846282987) (lf 16846282987)) (lf 3260715)) (node (node (lf 15503515783) (lf 9372026969911710318676) (lf 15503515783) (lf 15503515783)) (node (lf 56630687883271) (lf 7305604284502109274124) (lf 56630687883271) (lf 56630687883271)) (node (lf 141303419363537) (lf 15838576728) (lf 141303419363537) (lf 141303419363537)) (lf 3342703))))))
set_option maxRecDepth 524288 in
private def p29785 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12c76e808b02f6061c0c0818519d6114c281813d028a368409d8c9f1b360a0c01a81110a5e0c4475881aa8943112c21784271dda128409d87f3030e06040c284531dea3be45348a6b18822ffc2c88147027e1fac61e8beb101e1de4773808b003a005c02a83110226123406c4ef982760a24048814f0286052467b8b7119e631cc297804b006a044423381ab00d217fc19683e68fe7128409d8eed085e109c76e8089011a00743f98a69188216443f5880f0ef23be45ff8133026213441dc83469df33b9c04647f3827602440a7814317621b245b844a19dda10bc2168427094205ec0c087f318823be45ff47f3885e109c0488f0919f62dc42c8804b0fd61fcc045880f0fc209d47834f09812210bc21385030b222ed43b187818096022a3b1c42d1dce14263c087e1067a1dac0924503885a109c3f587f3101e1f843b1874b0246000c03c44a19dda0a24217842d084e0224046801d00a609d47848f0b14d631045ff85910fd61fc440787fb0ef21f541378227067604e426684cf187a128426f85090a062372784cedd1e120232772c42f1dc93c2e04682751dba10bc2138091176a16443f587f3101e1f84783c7790e963c1a784ceed085e109c7848091188216447738e450fd53c2613a842f084e2ed42c887eb101e0cf43bc82269e0f01e400282249e0b04ec7794ee382f606046758eff1dc61db42c8879d0fe93c0e2298cae9e0314cc75c4eff885a3aba77ec53308cd3bee217842d084e36f46798ef98b221fac4078763067a049277bc11100d53bd6621814319f93bce03e8ef1810200f41354cff99fa17fc67f4eef8a2e119a120c22b0482092472b8d429ddb09241238c408e9b1e743a647d190221f42775cedb002e0222774c7f11c7e137a773c42f04ea3b9619e82269dc708bc1198d9e9dc3195c3604edf814e1b2276ec04b01113b6e0b6807c9db30c0431b85689daf05bc0d54ed58502022a769c09b01b11da63fd87689da30144210840e9d9f3afc3eb43d387a60f8c1884ecd859e0b340114e119c221642765c11700d53b2639385d10e4137ae28f85210a3237aa763c043091a0fca762c185030e0c42761c03907e93b06223802d00f238442c74ebf8fc21fca75ec0f309351e3e33683bd0f1d1b5633686d49d770cd410f434585960d1275cc5ff08cd3ade23083f49d6b122431d4eb3901e1cea3dec7bd086d0d161dd83448e7f201439f4e538cd6394a341c66b0d053ac619680689cfb20443f6467f9cfa0b521a0c3370cfd0b0e161811d06813abe04f81229d5b1af427e4eab82463aa67098742902b11ac24e47a58f4a1e9c40a4ea781720b52752c66b066a19fa742ce8505a919f6335867c9d4717dc2f985ed1be53a86335867e9d3f18c43614e9d8782176a74dc65905d13a6653c8093148d3a5e0a78ca29d2b04fc0a48e93829a301216ac2c105a93a46336868b0da1204e40987ca820f202c0834e8f85961a5c1a648079012201a746c6550d85202e39b880a85d70b241754e8b85920c941734c7198e205146504e898cb21b0a743c66b0ca60cac33e4e859d020412741c8130eb93a063c5875c9cff14e42b54e7d8f421e2e409878a8f1f1a5c36a47398e721e3c1794e7b83fa173c2b64e798c660c423afc65d05d11cde39b875e85cb0b2417242e985920ba273bc237047230aa73acd33047e303a739c447047e15cc2c840e981d20462738c85d09662152100c1b304011b26266813285c70b2417146c58d92187c3624e6f8ce203bc235849a90df19ac327886e9cdb195436389378c5e156a40bc2cb06891e7e3358e6c879b195c36343a5874a0f3417988170f3d24863358936923719bc0fc85410ad12466490891b094a246270fc61f0c62124a006c00d0002130c222814f086e01e470f87b29cdb0cd432886809cd7276c50a86ff143139a64ee8a1f0dc62882733c169091a13ea732c0a70265398e0b68e61807e01f272fc333043d397608c8e5b82ca00ee01d807c9cb3099472bc03d00fd3956196821f060a0f9a0b9c03b02e601f2729c3310d051e4e01f83f48f0b09ec179878510121e4a727c66b1c9d394601f807e9c9f0cd43414879865a0ccc0d4487584ae01fa110c1f50ad9086e10d82f9044121be19a868090db21b44378875094621e2726c3370d0524de19b86809263393449b893b094624c2726ce4d126612944964e4d895212cc495486d90d621c4252886c90d712a4259886a9c9707f429c85689c93193c33d4e478112022c036806b01ee0efc19981d69c8b203c3bc4e4389be39063a48e3f8ff61f5271dc5771c76006c0dc856b0aae17641fc85a90d2a195c71ec46d0c7538ee0fc81f70bb538e632a863a8e671ccc3c04e378aee10ea71ac11101ad38ce30484668eeb1f843ba4e318bf615dc2d5477b90221dea717c4cb087538b62ba8277044919fe326867e9c5701b40358e2986660862401c81310051ea640787a89c4f17a42c74e258ae6163a40bc8170f1d388e109806c9c431de470fc80f0e85387613a808a9c3717ec232470987861a2c3844e198c12119270bc5570b55385608783109c27203c3b14e118fe61f843a547738e8e0bc6402877285df0bbc17883ca8e1319b438486d483af19bc0fa8310838f071c0eb80228ac307d42b4453781de126a1e4c31506a20f220e8c5370ac107160e281d10045) (ReplayFast.packedGroup 6 0x3d2e26281249e930f9430082bc9e8f052c01680789e8b15442ac863a9e87193c29c855a9e73010479c4f3b8072014479d4edf9c26131476f81229e8311e426d4f3f9c2613140938edf80221cba755c4c51c8f027c093486b806e084c034481f808612341fc481d8216044c188481185020232407c057011d201626484cb0aa218ea3f2c23f0fc92006107821706211fee02b80888fcb05ec3f0c4c70d9d1e9e0258e468d9f00b47554679845a39da33bc4bb10d5074633381d08cc7198c33b46758cc619d2332c6630cf1101e33286ce880b0fa4203440187d2100216bc3e908090b0616082d688070fa420143c987460f223cec1531dbd128616584a08f0f1e9c3c347618f4e1d8239ac79d0e691e6e3ce879a8f071e743c147778f3a1dda3b6c79d0ed91d663ce87588f6b20443da472b90221caa3b7c7e50edd1d3e400874e8fb71f8440f47cd8ff620723ddc7fb0f991cb6402872c8f5b20143d6472f901e1cba394c80f0e511ee640787da886f1ee421b47b78f6e10da3dac7b5086d1ece3dd84368e5f1ecc21b40158e5e0052395c72b00291cd639a80148e631cc400a472d8e5a0052394c72900290d0633583408e331c647294ebd88e63af276cc3350cf939ee3378e7a9cff19bc73f4e498cd63922725c66f1c95088633782208da319b4368434d85960d321a5c2cb06951b6633686d88da719b436946818cd61a0233dc66b0cf51b5e33686d6815f0b3c05742e785920b9a2b5c66f0ad5159e33785668ac319bc2b045698cde15a22b6c66f0ad906e616681b88a6f19c429b44998ce2126224dc6710935127e338849e8c5b18b476c4f3d8b8e144c3fc87df8ff61f7a755c13d013e3aac03c4f3b884201b279cc31102260b7406b4f37808a122c79ac55907f13c3e2658f0e9e6710840354f3183023b7278fc1110776085c1078ec51e3e0682797c497086e100c3da88110f553cb60c086c9034e007405583d107c2021c795c27d06211ff63f087fc9e5310947634f27884a0fd2760c573047e3b02792c1811b3e1b22791c6cd0b8d3c8614085da9e3f3b141e882a90622014c0434f1b82223c6a78ec04d009e0c4278dc0d9003a01a278cc16d1de300cc03e47418f3a1d02401c4f71de11e4632a86c08c3714b423345098d4a137a179c2f30c36200c3c841e9885a14220f0c1e90036078278bc0550506022a788c44f1e213c5632a86c69e2711b42694f11889636ea787c4c90c75327e2278c9e9e1b089c785c7330ed51f5639187d50e491d96408876495d309bc0f4474590221d12038c04b00e12b9e5738ae906213c260e9821a9e0f01141fa4edf83023b7a774c6950da925263528590928f251c49e86e712910eee025803500d10d2616583bb0691109e217842d084e1a947744e4d8cd63932773cee7011920261658348868f0b2c1a34241889e090224ec67109391f9e40487e69e0b069c0d1832f07cd3c0e235863a9dd33ba42c84eff867a2dca77ac33d1a053bb600f81e29b47007c0ef4d9f803a02226cbc42f085a0cf4620c127001e08a22eac5d5087509061208c411b3e365c7768d9b0d3e368c29984670bfe114c6d04eed9b2e31041448ef51dda30ba77acae30122108c5d14d979882112c6cb4ee389b63a0e3e887c08fdb1fb440887c0988309046208ee31d063bd477f85331bb13bfe741824118823bd477186a50a66373a77ac24118823b8c74184671dea37642ff8f069df71cf43a9c8110ea53bd677186a51b9e17fc2298dcc988331041448eec98833bd46208e8315c6108c0488bb49de33bc427c4ef59d0614bc1208e830d422b8c2338ef50bfe3114211809117713bd677a8ae29df307c41434ef58846114c6218091176d3bce02183f89de3122c759c4851dd51d5640287549d0709041448e8308963acc776c16d1de23b6a775cee50875205633888149dcb15fc2be863a9dc71a843518dca9d6736f43528db89d073bb42168c9f089630e40488bad00963b74045817b030e060413a8ef919e614262848ee499ff079416e8310993f112c2298dbe8f973a0c3e54ae38a5e118a039c037022e085403949998c4218bc36347d58c9a1b1a250c691068d090614484a11e0a09042508e5b193e367c21784271dc6396c64f842f085a109c77580891b36005c03f822b0b221fc43fd87d509c211f46cc47f382461d8e007822484831284120813b05123bca120c44b0942090421784270ec61fcc0bd81811df633ec2c887f10ff61f5401f818108a610b42138edb00fa33dc0c884df08ce147467f47f3885e10b42138eeb0112005c3f98cfb19ee16443f88e5b0ff631cc3ea84e108fa33d23f9c15500f91d8e22584a10482046c571817b030e3bec72d8eb30ec6022c00b8edb00fa06440c784670bfe1b1408d84a10482205c3f98291067a27023f9c999078e1fca759cf031e123bfc70987ea95c71284120808d04ea2b8c250844b1dea396c04682750112011c76e8241078a0a6c1e38eb29e1310bc21385911e0f114c6eb4eb38fe614cc23181a9082a3aca3f9c42f084e1fcc6ec4eb381fa10bc21387f3176a32b40148ee50ef3019475987789deb023413a8241085e109c3f98dbc9dcf173421d4ae3867a3b941bd8779101e1e5a3f9c5910fd6203c3bc8ee48a07147426f44a1889610bc21384a11b3e2b8c5708c2f1b2e092c04885911746)) (q (ReplayFast.packedGroup 6 0x209c45c808b211a34c40488b8d02220eec84381aaa11b3cac845c11307c206aa45cc187158e2b140258055171a3b1440e809103560f846984827830a061c8408d59088a05ec7ab8ac7158a145c2998195032e354c8458b8d012234c4413801d002e015c042805501ae350424f8ec5064e125c20d82bd08c222e2413cd651eae3b546b186d708a61b3441385130aea3ee2845c0352113012c211806aa10314bc7ab8ac7158a061c83190811a6202445c6811100960eec0d5808b210f07c41968ec4a10314bc301860b1aa6358c6b286d70a423f1636688c89eaf2b1c562813b1eae3f145c690811a62422460c80931a92421c66d8143028a34dc6ac83db0a5e06ac0d3810b02263cac02a8ec4a10f04ec5638ac50f3a06046ac8089011a053c02a827f1a6e20741ed81a0a1033f145c68f57027602448434fc582763f147308c189f8b3d5c09d8ac7158a3f146a480951e3e34c27e2cf571f8a34c476e818119b6050c8408d369f8b044401a813b158e2b147e281a1035614bc6ac8145029e336c69b80a7030605fc08a8f1d10013f16088803507a20f6c1f08fc51e3a029440050899eae04ec01d508780763062841c18101113d5e8418f571831421617c8118a107323409d814b027a05246ac8cdb1a6e420c69880911e622e32841c18107b613345638ac50d9204d40d081a7003a0d0c2978d4901262e34043827d1c29420609d8ac7158a025404881451a922e346ac852f0222012c1dd808b035607c41eb8ec4822b045483fc2db01ad41f62b98228a0f7131c3f942a980720aa283cce13067a3aaa83bc093171a41d60258ed4a0e7173c838c1fd0ad141be0118ecd03ee0c42347c68d0d1d41b600b801f03cd41ae1429069830e0232833c277044d4196437879f07ed418e29784668ccb190c332506180ae022a1d4c6e307520f2a82fc3a70795417607284b720b702e408250598aee16b282bc68b0da9140e26185029eff01147bf50558bfa176a829c51b08bd1cd604f87350f6141461e186d8a09f14a42f5845ea09b00f476d504b89f61404260869d20931cbc3f58590836306c40f68224a08f15dc2d45045887216aa821c159099a13ea820c43909f540fe2638f5a9d6b124475a503d89862e9a81dc145098a136a81cc437206f38fc26c4fc78b6216ac3468fc6a06b08dc0d780790e5a1d1a7fbcf6709863fda819c51f08bd40c631a8580a05f09d4046502d89f240ae2bd85790916121431d472b835e1caa814cc3101fe2fa2813c0ff017d40961f282bea047027c2628f5a8eef1ddc3fa502182f62042641c23719053f6e2ab8fdaa03f06bc0e0501d8f5a1f0a80dced500aa406a7c1c09f1f05406e40882811d8a0f8410882b4a03314e420750178aee177280ac215041a0714809c0a506213e1e7c38126a02309dc3f9c5730f7a1db43c187f28f0b0eac3c24fb788a23eda807c573046640362c7900b9d7e1eca804c1f70371401e2b9872e8f6f1eb43db50058ae61ed2801c57304660892800c03302c201f27afc04b08423d7a7ffc25f00fd3ff63dd87ae9ff713442678ff98a9a154c31d4ff79c7e10da3d3c0510f4d3e9e3b28fa6802b1da400a4875807e21d27fac4211d8d1e9e21087a69fe7125c4bc4ff181ee127a713c5711c4d3fbe229872e8f4f10343d3840e9e570224795808a9fdb0ca417347598eb21f627f5c3b9068d3cae1df8f2a9c4700dc0258e229fd311cc24e4fe782f602227f2c43b026e1a641a341cd839a008a7f1c4c702453f862ba82249fbf014c02a83109fbb011426884cf1e8a0fe27edc25903c11a5e1de8697068d3f6600f81e49faf11e406f4fd588f2027c05f448f8d72123c27f447788ee18ea7c5c5571f153f4e2ab881e9fa3147426c4fcf9d8a069a7e6c32d04313f2e78b8ec51db90aa60258069042e083c7628087055206827e4c57b1f8f15e431d4fc581ae036432f82e49f8719741754fc18072155c12c821307f207840f1865f003e01a4088811705cd3efe3d687d29f7b125c2014fbb9e1e18ec2bd843a9f731ed43ee4fb78aea1ed27dac635093511de05484769f6700840f14fb18aae3c1a070c4950805036e070801901b5202626584cd1011166e2a6855307d63c3c27f859b08753ebe267863a9f271ae47c94fad830239927d5c3b909413abe09e8eae9f1715dc12c8f8a9f5306343fd4fa78fba1442799c0391e653e9676e8fa3809606340c38185100320040344fa18d6616a27cfc4210aae3b0a7cec25f1ca13e6e022855707f13e6634586d89f2f0ef434b86d89f2b14e42b44f939e1e10ea7c8cec501120234029827f06213e3e044805306213e36235849a9f1717f42d54f89806601fa7c3c769086d3e1619c86071c913e0e26387bd0eda048a7c0cedf0f9d3dfe2ab8f268d1f1a3c21d4e15822e38527b3c4c31ecd3df628887df0f5d3dee2a985af0cae0fe27bcc0d505cd3dde32b86c29eeb11bc0574f739d7e1cc27b8c09f0282048a7b7c69b06913db60b680809ed706bc1124f698d2a18ea7b3c51909b53d9632d855a9ec701440114f6188861a7c2f985909ebf0fcc0358e6f08193d7600982249eb715cc0d787350f793d3e3de87830e6a08940238f4e9eb33d541124f57827639827aac7830f793d4e1158e509ccb054c7324f518d36023413f83469e9f09d40474f3380a23cca7a6c1b30045) (ReplayFast.packedGroup 6 0x38b2877c3df1ffd43b6098808d06860a1a875c057004543a649081aa810700f40414261807a098403f50e7898a0cf40bf800f2169020e130808286f70f1c1bd50678aea419a872c7170355172619482e28b87015c3e385c90ffa10d42e148b9887a22e2871c33d0aea3cfa870c47d097d3a0e74184dea1bf0a0483050dd849a01e286dc0ff10913bb600b8eec8fff1e0c3ff45678a72159a86cc0651df602f286bc08b21ab005c03f437b8d460dea76bc3db1dad10c62188011086605fc19e90d38ed643463998228a19f05ac12d807a82ff0cf40a38126815702ac0bf8132a19b0b840ef50cb82ce0f7c1d050c9814a043406e50c78aaa153c31d4f3d8112022c0bd82751e7917263e387bf0ffa1ee4289850f02f61254047841304ea15742e450c583221fea1fbc03907ed430e35285711c21430619480d3023142fe02082e103ca00841668f3983663ce285ec38d0d8942ee02b8563081d42e62bb8ee908753df62b9823d067a10dc3d987690e66049c007907c8103099c04044038836012424b8f7d080542de26184430a1142d67098e45024a088c0bd902ea167107c1f841b18362074216bc04905ad03de3fd808b01ee126c31a9072a163107c23250af8a9a154c856cf0f09f142ae1d98286a15311ac853c0f7093542960c087faa147107c1f94ac5958a01e282dc65709251e1635a85b08c330f5410882be89071e14114447f8906186423f433f862e416a179c33f05e5428601f83f88903008400d80dc88d311a4240509f80ae103284ec0ef09393f6600b8fd8a137010406e90998042079284bcfd900d142562c0843aa12700e41fc5091896e1904331508f89e2195c35f508d87861b5a844c40f0939421e0338424a103126c33b5079808a0fe2819c36b06e20d7c4cf495392a60d54448835111290d564a9835506b62552754c09f005a049c754807892c30b244b0903312b20d8c44850778936104a4a9c89312a60d9c4ae503392c20d741ad889ca0272afc04b8a3292c30b2c164896112a60dd44494d6585960b246b24c1f847e08f460f4fff82de0e72693cd2712ce25641a889609a4f349c4ae835d12a9349e1ab836912a51fa60698d268f0f006c03e45958f0e1fa22c6c58d085616527eac169091a010c06f4fa58b9e103a7abc16f1e5b1adc2804d6582de0f7c35b839a9ac717e482c4d6181e6008a699c5630825349e32f82e8874b094c1288d26851b0a346b5824d1a650a3612382431a7107ae14681eb0749356622386ce9aa7112c8194d49887234de2fc85a89a6310e44fec66f0cda17624fcc04101ad27d605280d690db105c20c8bc88cef21b433b89f50956129c4fe49f593f212d45014677896e19dc25889f499b7010406d80d90592404a646c571089a1cba60cc17b092a14525c6c145098a048a562ce4109b522e6261844b0f691e9e035806d03e238a23cdc0331ffd0aa612d8080801b0aa46a488b91ab214bc45c8d590f3630643d38b8d012234c41548d491aa618246b084470c1635946b185e3001a32340168f57158e2b1411f80791c221d1c34e86a10eaa34dc0b783db03563cb428080fd1faa336a7b8c333043938462238e1100f1354e1548d4920c6356445cc79b183211140068c8d1eae354c26183d111721f3c0bd81811c263dc466d4fa387b60aea3d3c0390f4d3d7e0ac86c89ac718243018d610ae2358a70dc23f0fc11e9e1548d4908461e9c6a0c04b00d51e9e1548d4908c6065476e42a98f3630645628093171a0aa41f48d4100721e9a154c79b1832025469890771ac615d41548d5909861134220800d191a3d5c21b8e3f07a2354a154c79b183202546988093171a2b1c5628e1b05521e6c60c8093171a0254698804b158e2b140878f1f822e3caa70ec0391ebd386e3cd8c19012a34c483b8d6302b205bc66d8d37098e08ec2ba80951a6241dc6b1844d08820034646802d1eae1b3c03c817b0e861fec39783e91a8111662628f7088af115c22c84268f371e6c7318d588f370034646879b171a00a47ab803f00fa05540b58d5319b634dc23e80ff013e02fc83c87508f3700346468f5700663c646ac807d00fe05540b5822b19b634dc19e8eab0ed6384c39987cf0f35209e2118e1a8f3700346468f570096354c1e8842b1c3a089a1e8c47d1ecd085e3cd87d8841f0f7c0d5400d9cb60032070c76d0fb1003660c800d1a9203846988091171a00d4088908881c330640068d4907a2054c66d81691ab2131422281671a6e2b1c56280e1171a009c10788110ff602346b18d4104ea0fa4228857504760cf43de8783044d083e69b8cdb18323d5c0bd8191042e41846a0844f041e358c3018466841f11141074217888a0a046b18453041f15d411d8edf01f71d0c03c40e1806a3e92006c3d1158e2b1404a8441012634c45c69077006a0444025816902ce358c7d183bb00d6021c6ac8d37089a1fec10b820f082a130c13f8d4106220fa47db80a50aea08ec3d580fb001a03821e8cac7158a0f446a48095012634c478f8b8c87a30f440c083d1014e399436484c11ab2354c22288b887a3336c41383d10a5e35646a98445098a22e676e87fb011a02245c68d41008e02441f4844f092e106c698840305021eac7db8d6287a32b1c56281a7034604445c680911a62023413e83d11039209e66d8ac7158a42046ac84c5030a))) (q (q (ReplayFast.packedGroup 6 0xc422c5c5710bca162a91fc1491b593a5e74b8cc6a47b19b42ef523b88c2183291cc529233148de16d8310a46b008400d80dea4671a840a48e10a39717948e5522987b648a2918c66b0cda1c92917c1ab01d6069a8cbc255232d48b624b9158a45715c42f3858ea453095415f431b829e0c6a913c33d0286049c07d4163899a058c27e415d85c2057285fc09317413d5e0b390be821b1264311846b021a3d5c0b382e4a40b04f490280faa44b32dc3f08d04a44728040cf89d2a443012c8b98fca9e5b05d479651a182b2468290fc1690a0146360ac84cd231948760a5869f1c21486e2279178a43317a46f75217836a008a90ac1fd0ad9484e2db850ea4230b6419c47cb82de1402234c1050f9611a2907c17b0d9d483602b840f241741840fe913ca4130f8c0d5520785b6036a902c45322f1480e07f8141017d419e19e9066a4033b3c2c651ff8112007406b8325034147f624a9158a3f70b7406d47ed8fda117a8fcc2dd067147de78b906b05920c9415c51f584921a942c641cf839e036a8f9c2770aea06bc7ac51f182ce0b8406d51ef867a224a8f6d0050f81414e2259052a3d706047af47c38f86354a8f4c939053627528f3cebd082545ce01b811722e547960f88218a3c713147be51e187660f9a8efc0490d4d47762b88feca3b715c4228872e8f6b15c422887b4a353092435291a8a3b30edc36b51d7828e439a8eac6990695474e09f8e46a3a306d42a251cf8ae608cc2c851cd8d4a472e2b88590a393131c7be51a5a34a117a87ac30721e9471e75f858c9f0f131c7c34f0d9e1a04828e2c2c9059a07928e1c2fb0431043601a810d014a03628e0c215041a0c428dfc0eb062146f62b982391ed546ee26281471ef946e62f38d92a36f17bc70651b587720a1a8d9c285101d46c61e083b30e4146be1248948a35b3af40114e25846638928d5c2770b8d46a62b885e92091469e0f382d10185469664687bea3471b344f0415d814e05744fc51a1899a04d289ec7fb227a41828cfc27520c1467602580371d99077613f808d076a0aea0e6c1dd03993ece00c8fb2a337390403c5199898a051426f519785c2059c8cac3db0741464e21c85ac9f2301047c881e120da079c1058211230e0b3415c4f9185920b747c8830b1e570154795519180ae1fec0c28f2aa31f19bc3388057082546360c08134a31711342f5852b08bd462611b823b1a75461e13f8187010d46162268449176d460e08883ba81eb0a0483585770bfa177407a82bb0c660f9436a518184ba1af42d8517f8cde104a8bec25d22013f860d78fe0a2f716a421c84f8a2f3131c397517783c241b4155808a9fdf130c2ba8fee826f0b3c1658136a2eb03c407589f89e4b05647925173842a01a27d7c4d11f5d45c60258ef6a2df10e42d747c98f061f22864c65d05c93e3e1cc815706990ae67628f8e81eb0a042bb90c91daa177415c82bb011a03d41e1832d03ad04ae1cc812b074145b635a9056a2d744dc0df516982ce20740d04f2388a63c8a885c3d5057d43de7108222a1c70b840f043a98dc60ea2861c14721c50c6e12990c283d70c6c0f55035805e40d2324ce910c9140ce11790f6863f1bd418f4403889e100a1aad03306a93aa609e8ea8991b10fc646505d862e4172827c44d209d05fe262817e87270e4c8854431802610c21d2c24b0749045601a8114a2cf182c30d50c9850241527abc03521913d1e2988f568ccb0c643324eab888a3d1a745c1411d550e1e1c38e8aa2430e248905165807e0fca3f4c3290fd1458e07788149d7b19c475e4ed98c9e3b628b0c5750451457e1ed82bea2bb133421d515b899a056427e5159898614428abc6990b01453e020914ea2ab1b542ee4e9d9d3a17628a9c5390ac1454640e907ea19b0104866514f85c21e9440e89f880f700fc03d514d88423b0a8a5c4231d8545262658ff8a28f13340b184fea28b055c1a181830261450e133807ea283145c2314ef7806a3bda435c11110d544fe76e8781227b0efc1434f1b806a3c6a89dc47d09b544e60aa8e60a26f0bc43be40c7818e008a89ac4e708753f9e0238fe682c30584266807d00321b240c58fe4a267194433d5131890a1394775512f87d2130c227872ea25b176c2ef83c30afe1b52895c54707e144a60218f269edf00e421083f2825f04bc7b751279c3e3dda892c46b0931448e1f480490d4e130c7db87aaa16f012c76e80390846118c0ca806aa12314bc27e4fed89863fba7d5c3831f553e1e19e85751f0d3ef628d8c8d0f9e42da7a6c0a702611e9602c8f4c8d4f113c7de4685829605245d346498dae1e3c1db839c87531a1435383a885ab192416a463d8cbe034c7f643cb8646424218fc31f0c7a0d5c34383cb0d4f1e943535121864a447e32c82e48e271c4c1988ea09ee715cc0d78f730b1d4476326867aa2370f0436b511989e60fe288bc39b222b0ee41a6511387721772888c1450fe5408e0189022a21f193c49041279c8a384c1138223086a003c09347738ee6070a886c6b709f944263299108a217035427b8e1f079944261958680a20f0cac32982e4a20b1dcc0df51038c06418a745c65f01aa3a2a880c6bd0b593ab60b78eaca1ff08fc87ec44700f143ee0a08c02a1f3194449050f7898a0cf40bf8f0b20cd43d61858286a1e7125c44b4705878e1a8c38250f1835e) (ReplayFast.packedGroup 6 0x4552179c1af14ea10f454292e303024a3440887fb08964bc45408a690aea0fa4179808c950b29d421e82cb0592296c262814115920f6c12e839925b203d434e8a85150214a4226857509be1f3c3978edf07d205ec3fd8a68959329d452d814101620b2c1648a6502f24ac2559d2ad149629f404b802925ba398c7308e5115ba011c02b8b2702d6055412b8afd15da2acc56483e91d17027c0d7872d0ece05fa71ac1af067a00c400ac09f086200547454035806a38d28aac63305fe15dc1408fa122a9294e5228a2f2472294a979c2cb05920f6c12e8396873f09741cf52f186020bfc17a83030596130c2638a75231a4a52977c2cd059201040f2408182d60202976c23115b143ae16682cf21d504de0ac8136a5d7086403452e585960b2412d92e4a5d3055477852db9f3a4b6c52f525f86020bd492f92e704b2087a96cc2cb0592097496c52e7859a0b242ab81e4a5cb0f6c1cb405f8016017a971c2cb059e06040ab8130873f0b2c16486bd02de0e7a970c04504c6497a132c03f04ca497a96fc2f1037d4b7601f8ecca5b7096492f52d98d6a0e6292fc2cd0592155c0f342138426497a96bc55b07f1415626284491ef93d8e80287aa8cff0a042bb905487930b341678f62862b0c541a8867f07914b5645a835d11554ab602592ac826f133409b52d385960b2496992d5138e0d444da52d585960b241ab836913414b4e16582c9134e26fc1ae89d8a5a3384c0bf52cf81b20ca406f52538476494a966cfc70d7216c220ec41d18a9365e7098443047a365c861524f8d6e3692818c44704a6493a2b4c49b0c6240c229fc53f0ad14b2e292845ea59305d476392c78b36207a962c5bb1e514b0e2128792a58310f445c87c120a5388e0d78e22a57f106c62352bd884a0fca95dc3fb1efd4ae62128f06a56f179c5ec52b580c206fa827c43d209d452626491488f5b10643d691dea55f1114957518b813e40d22c5c41b0b1545862228de6a0eb0cd410e502388a2125c8ef86cd20031ebc3ef850e9c47027c19e872d0efa4a7a448c23511212cd61f48fee91230cf494f47578fd6163a2c5c3e909861edc8ef454b8d3e162a2a4c83b0b922242179c2751eb109e6221902281430b4c0d780310eae1d443ba87330e52070c0df91bd22c2028404e85490a960814104827905e52ac60a686a509c521ae26184029003196417545bba0ea16ec59a88008b7720048c78afb10022ac459885bb0426012c43588010c56189c30e83091f3609642ab8fc109263ecc1ed86bd23d60d347ff4ab18b76200443a8a7b2002179c21f857107d216ec4008e23082a2c6c6a987c10f7e1dec45c87a924362c943538ab1231a002c19d823f22c140062dd88011c46108c5864ac79f9249823cdc547103d17062e082248b7741d44008b3510021e6c53d8801231e2bec400918f256a2c3483a8c9f1636147c24b8417158e0fa4220866d0cd64a142ba81af2002117c8c585e30bce2ce459883e50e3e16ec3598401164a22e43d545bb8aea19b433885bb0b723d6450284c30a622c92800c57508821f043df877b117245e48b08b2515620cec8c6479b8072012c400862b0c521874186830f0f3639842ad81b92142008c0668493200202ba95ac8010c521874211914b1c32156a959c7770b1d4ac6169833d11413e9e2638fa71d5d407e2a3901ea55f052c7558e4107a120060258801255b00e4766451588a21b3429084970a294aae0a190dd805e4372954cf0b1c8d49b6303926ca54f0b4c4db4801809600e440080889e3f1ad429a45b5880216d46a948018096461c0c28f1f10014a96169833d13453ed648d81b91f6a104a951c53b0b02187c2ad47e38eda1f8a3e1c2d3135d1eb63d687c29197232c44581bd11494a8624b8a0081df03bc24f529f835e458294ec4c7027e4a6e19e90d3835e15d411a90d31c8d442e12e910a8ee70524169877300f14a6611c901ea52f0c3c15c4a9b95362a64188529594ba296c188529383024a1a948c6cd141d497e01b925ea51f08d4617528d846a2992945c13d19d949760c0925c9d3f188c74f50778c7218b483b4c7987ca14c40d54c7198e2050c0a78c78a51308dc56443dd84ba0f72943c1390266055c1a35285846e2b1a1eec60707b9058e35e8162a5071adc0b148c79162231c37188c89cf3189c73c489d86d2227269cc23f1a714a060b382e1072d49fe24380a901b104860908125001e10d41144d39847608dc69c4e9b864e3a6a105c21104160c42769c4db171a11e4769527d898a138293dc24d1b4907ee83781fb0621320e11d8c8280bf06fc004805f0179499611d9264a4f308ec6d2448f896e12d44c2434186821c4c0d54477891e13fc3558476885b10b42178c40a4ef053c8cd9272a4eb059c1ed81aaa4e71a8c2815271892e49be29086cd140949b635985310e451e1612e8784a4d710e427f5269849a0032933c0a702a6035a932c2371705498e04d8b8ca4c31af42d743dd87ba0afa92fc2c9059a077a67fc041238a007c0298cfea26f44dc80f525d82ae068292dc09317b5496659b8b391d89495e0a781431a054956269843aa4a73fbc0a780faa4a33a1c4b189910dd22632924c6db249237ba927c6a123954936291845ea49705bc1cd51c7a38e1d2a924c5e51be1491e71f84e0a48b014420852438c621afa920ca49148e)) (q (ReplayFast.packedGroup 6 0x242e5f2890b18e2052c945490b97ca242a999c143029e3452998cca3186a052c6d644739b6211cc6d2471d8cd619b438e4e93919e234c37288d697cb4cc47498be5028e2fc2749c13f1d254cc60a48c70a65f1b7449f532d87620d1a995c05501114ca602a827d010d034602a8086818f034406341ef83e607ba8d2c43f2349480e014847d24054c9e8388412a64b00f403e5323809601a2906ca8b24194c862cf86c4a63f1744143531d8d3e140a545c0571516418296fcff126111c262bb8f17050219fc73f808d0bba1c242d4464d8cf6392432685a88f331dec80282770f2f004c8014675895230c20f7c1ef0045032606480e88c7f18fc33a4379835e0cf43cb8379051e4b7c3cc531b8d261b4298cc41f175d4c263fd930901114c5e1a5869b23aa10ea49bc61f126d14f629e81b8936b26d41a889d8a62b18d431784d2a62744bc3f55311a48e1fc2987c5730b17113c2c5530d837218d4317854324a94c2e0ff808a88133af40118409261303e424f477f9c7e1dfa0dec1bd00193f9640b8347014e13447f2530784521fd23bbd2990eee3892982c48909223f1a8ebce1323ad165e2cb843aa60717742ec81fd0ad50dbe20f804307e60dbc84f52fb84521ef2963c169258d4b468ef8fbf07a11f8e22c87e322b1447e04f84c500524bea7ccd2d10ea13d2e26384029e1711b484a4959850a023a4aacf4b04473c2c11143779cc239440b5826a86df42a43fd436786ce0dbc1bb837113550dbe1b3896706ea25521b3c36b06de0d9c4ac4e77864e447a73ac5d71c95267e1648327062124261e08f9886e71bb450d436186e60d844cf470d8e1a1b5a471c6e90dda250246fcdeb1211237673b8e748a17142c4bc88df0a1a261a285c50b11ba1414471450b8a0e142c4c04f4986a60db41b289a49cd33d547348f4913c14916028842100723ccc0368e6f22a64912980c54d1f7501be01c842100a201ba979cba924bf081c0064d6b847635aa7aac6cb1ea9388e3748e22a493011492f454b8886152a915c5f12491486e1f4921aa43310fc91551b98bea48628dbc5f5236d46462fa91b8a0a710f4829461984aa18621d1d18f23210c7e1d1831e9f6f0fa47db50f1845a43c2973c54f25e54b960b592e49fd3011497342c18c960b023c2c6070f0903ce0798fe8961f00545874f3d88a63cf27dec43d1f79453e0b3914e8b87114c2e150d98052436297fc69308754bf6846911b0119477e20d91dea5f711f489d8759240544ee21e85252275438628c90e0a5f33c5c83582b8a5ef0fa48ed4d6b847e08c46b54ecb80963b2c7e552f584d63942979c1b50ac6241a805c5712016389a978c6350ab54b8e2ec8e9d1dd103de20f80f6a5b718d43108492a5b3155c7c852b19c9244cc779528d883e2b8a91cc043214547ce0d181a7065e04628f2c2c9064e3b128ccc6910699455608881670341390e0a58e431d55439e0a790dc874b000c5c6428d874a0a32842c39f050d404e7a48e691f4b3d247d24f55a02639a47a48f54a0271b9437686df13c53e9637c8a249e931bfc3748f489eab1b9436e89de9e931bd45114e238dba1b9c4ec4dfd8556479207bd09f00ae103c07b846498830f5c0d54b278ba607f429f4afd9e1e11da576d2d10f9d2b762a390a095930a047a44171a05610ea01dc17100752ae602a91b501192ace2b884430bd246ba54cc6510d012a2e7d28464950b45347b28f6e94a717ec233415f888a4662041c15f010526be025808e8f2f0cf4093879706f115060fc85410ad5254e11691f2821b043424f42c1862e02e416048ab917a270c1ad89ae86ab254c1aa88ab11420d4c45148ab86ca0d64455494d929a294c4eb86ed1431294e375870313c9253637f86fd0dca276a488c04105c2079a076c0eb01da0222485cc3317d205045fe4909921637f428d8de28517244447c828b1211244614782951299242e28e85231bb5241e2bc8544905b0c2c84240f181e204a40668f7488e717c46da439f81160efc044416582ca3bc2149c47301e602ba132c265053e0a4c483426592160a4448f42298eda1e0c620405d80ae103a00ad2ad002a09941cf809700ba29f472d8a9880bb017452b8f9d15150176319863905920b3c7ea80431cb629d40e1843d21d6017496d8a6914ca4a340d783e908920bcc52d84c5067a134c4168f55045120b62b7843a85e70b2c16782f2873f289c72d8a2a84cb005495682cb05920b3c22080950126292c51b8a2b1faa010c522805d147608ec0a7925f146643743a18265145e0bce0c081530261099670990e680bb059c9794015a55a005404a8093149628dc02e823b046e28ec9708a3280bb110402e8137073e28bc51d833d098e3aa202ec02d0882291475587430e92384c71f805d145e4b8c0c08a3b10221fec5278a3d07d2494a02eca4508820b2c164811b013e05fc51d83db04ba0e6496c869d14a500569568ab300ba11540e192dd04ca02047318e611ca2011c1798155045606bc018882d012e28ec5228015145d20b65658ad7153e005619e801485e7404c55c41c394c2025c513405d9f3a017496d804514bd01767ce8a2700520bd418082cb059206ec1798137073e296c53282d3067a070c02e821d1221070e1cf8a6505a60b2c164813714b60cf4416809f251a06bc3988e230eea2a040e185fd0a8e) (ReplayFast.packedGroup 6 0xbd418182cb05922b0c5738a97254a2aba486c0150bce17c44868757165a2b2459547578eae1b4a486cab515922ada3abc4c508920fa400a843f04f23df454746d388920fa400a843f1576478c54e42b3945628bc522827914650a8643a8a7884273d5480989e6837b084c56c81bd045a00341508213037a08ac18082f5043e077a150c213037a08ac9768f8914f1084e0de82130c121b4c15082b3047229f2159c1bd0426182415081bb04a24a22150c6d30426182c30481bd04560acc53e823b054236c2159c2130c1618243198625121a1afc48686d3037a08ac4b081df0566084c3ab81bd04560b2c164839709de084c30486030c6618dc84a490d8da606f411582cb0592256c0ef82b3073208fc48641df859a0b2402281de92b71b4c4b081bc8427084c2c18862842706f47a98213161e06f44ad8961847e297a4adc1bd04722c3a369cf5303790a861ed86d28427084c150490d847a2992150cb0f037a21d411f8a78842706f41158213249106f615081bd121a1824597490d837a218e00a8b0a8eaf18cc31286090c161b02369c6330c4a0b2c1648399072e05bc35f4257807e4b7497291391cb6398c875804715c22a945488af7157a10c413c41bd8b06243415088630c6e18cc0de82a720c2095c3058757166e2be453c83e9088e1b4c12a858115d610ec81884c123b61faa369c583037a095c31286370ab60a84153906115f2182c59b830305fe022c00b863310c61b4c48683f907ea2054230927116311d5e15088630c6e18cc312863910ea396c730855b0b02428421d84ed0925095e5858583054206f415390610b763a6431b862504ae00fc2ad8f26837b0a8472885bb06020bfc17a830325a606f2316c30300ae41da0decb0b1ca2218c316890d0ae2160c2f186370c6606f42a3890f0b0210ec2608a7915f2111c1f491db0ead06f6150860b166e0a842dd830105ea0b248bb821d05fe18cc431860b0da625844c4895b037a24124b0c6cd121b218c59942a190c60a84599471789260fca150c86306020bfc51b8ad9121a1c5c17a8301043e3fa45728605166e0bfc3198863121a1c5c30286d315b20a84006471795b22a7c38b8a7d255a0244525471785fe218c18082870f022a7c56c913d011a05ec38b8a3b12c229e451e8091148928f6262814505fe218c18082870f022b645658a4f14c228f2565c09115b128ee223844314e925864318ad9153e0bfc18082870f02023418082ff05ea0c0c0c08a2f01224a5238bca9f05fe218c1808287011a18cc31b858108762b2c3c08ad91476183c38b8d6504de25845754a3b947635943074a3b85960b241378355147602445324acda4361d0a565c4cd02f60b2c164816f09de05a40c7826f1a4e29945518a8f088e1f8254fc8630c6e18cc18082ff050e1604045843b002e3b6c17f886306020a1c046808b002e01f409686330c72134a530c3e908a2404251bc2870f01243e20f805c806b0b241678034921b218c58580150b0618423c4c6d90e410a8643185e306020bfc13b90f1050e23bc4878e450b4a1e2448686e30541240e20f879290c74ab42f188630c0217fc2fc81c3161e240c568843f22722a7c96e8e611cc6015c09d816b15ae2b34565843120a9240e51b8b0f0386025c89c8aa925ba39847318057027605ac58282411b4a110c4814a37961e070c5208a37087e44e451792dd1cc2398c02b813b02d629141208a3b120710c48f1486386020bfc17a830314c2218c48192409227173c8304903812229e2431c2f506022984144821f10c64d6c572890326b2005414482ff05ea0b241f38b1d0bf62c5455f8da51cb60f1c54982d312252c7617a82ff07ce18cc31282cb05921b0458e8db09207298417a83010512087c431935b15ca4d6c4814b1d84d6349a481c289166e240c9ac8aea9207160c3198625069e1a84360826b12052b9692f830105fe0bd4181924090c70bd418082ff0606490414482f505fe2c8431286370ab609841f386330d820c0c572806105362cdc5758b2f0d4239744314ae585120bd4180821f1642396c5728b1c9643168c7284b1d85120bd4312867d0c6e0bfc31c83030ab62cec96e8e6304c2015c58e849307ce36c424e83c712312b9617a8301043e189433e86370c660bfc31c83030b06185c2ad803f1cc6098435f849307e6428c230849d12621b545728b210d42251a9adc03d238929865308ad90c062c2a906c41f2419298618082ff05ea0c0c53092d3a482024c53c4a61802a160c312863308aa185c97286c11daa204400b807f00fa0ac40c88a6125a62baa530c523166d070e0e18a6115a2024c51b41c3a6b602540e1535b94da0244520535982d639829abc41708bd4c4e9898590a6ab49ac88053538dbe23529a8c62b09254d1e01b9346a69f05045fd48dd846623729a6c3b5076626ba9a5c4cd099202ba9a4c23111b94d1e1068be49e570c347954bf197e232d404a8c96999b33340a2814117f13336631813d199943ee5f790fb18a50eb6837808a83e707c40f9808a85870eb416153458d1e3a229a1c09118b54d0637986e111a94cfe6d8822f18554cf626684f8a67706d431d53399b4a05340a38c74a66f2ddc5a58143174d4cd66b4814f028e2fea913c23b244d235e37388d6a5173a4c37886dd11a131c66038c35028e31725f2c1b303c5)))) (q (q (q (ReplayFast.packedGroup 6 0x39ee23890a6814308e40504e3b9a6238ea738c2391ee5017e000805e9ccf044c8ff4e5d805a4812721c4531f0d365e2618fbc8ee709343b94d619c8a365a67fc02d2465306e2229252967700b490e4b3780aa33fa599c5e31f492cbe2228e428f6b110c8d7477187d21ed2331c25518690ec61d8832506fa0f9a24ec0e505810ef61de8e8e86f311148cd84de85230cf409041d98cbe0baa093c33d035e0de414d8291037e049c3b841c983920764011410381ca040a191c051009a1272083c0e7064612c40838662897f3ff425f4b2d98022fb40a08c48913b229c45286f11151152696a835106d222ba1b3c9651b6a0d9c44a889d0a912cae23784929647133471b4b21898a050489d47578aee1d5a58ec6051df903860708eae9633112c9264b1597aa3b545cd41fd8cde41843fd81fd1d8a065c19c4b05812235ea57ccabb1cfe17624cacaf9132a261c3728984932b1bac37e899495f326344c886e713052bde1ca8ae695d7110c8b2879308f2151c90084e0867f0ccc19f4a5b94b64d3c6134ae789ee3dda572ce71096a12ec4bb4ae19b0a16ec5e447399b0e16ec5e543b3876a0ecc04643a781ca0e9c39c4647862e02d432383751d092b7600682591bd91946328864f07e12b5e8b292db1ec92b462d38f14959713dc1e64ac7889a4692522c68f0d811e5676c85b08edf1dbc3ca480b8ca20cc2332d0fb0fbe2912047cfdf011d0416332880b02092b0e192838507cd2af633781fd06212aee2ec81fd0bb91e5e2b9874b0e861ccc3cb872e8a8315040114ab7809203fc0324997a26e43c233cc8dd269219e460d495192a20a444b4496592ca265a55ac30b0431093e2628147049e480426f4aaf8aee27f4554cf0f1c6d2a9635a82e104c6432a19fc1f1067d2a8e13185b0953f1a3c35f4805903e399c79b8804953b123490f4a9784c62b1a243c81f090e3d1253ac4cb0d1e13fa51bc6ad0d763e6c2ab8489267628da37aca1114261bd44ea47df8fbe04f453a8b7895231c8482881a6951f14c48864a899cfa39ca53ec65121d129d653a8a7d027a341253ec5bb14f92996490872087933dbc242848b229a01442108039099629941e490190c752a06724913307f129f609e809519c929e63fb8f2294eb04f43ef90b716f129a62b68e7b26151f7e09e87df1a1d2996338866f081529868a4916e8fbf024c09e87df1a09297e35e86b70c1d1f7e52d813d0fbe4a3467c47df8122296c09e852f029204ec6728cef07b6440c8b391df034e347c69087af02f61f7c28a4a5b827a052c68a4a579432286c37a89da949f3c3c7594a45997e051463b49678732349c6b44965948a259c36e8964948b1ba43718992932f265c4b486f5132928f635e935494770c9419681e4946f098c4884a3389861a7c7e84a2f8cb20b9a515c68f1dc1289e18282f7043d269621f84431bc926268f58181003a021a4b0c34d0735256e4a487550fa60f424a4c09f2405243676d90631eda005c153808a91ab11e489548c5914a02e4420483b9c3e4282401c65f1ef1121e054804102ea0b8424380de8f431e8446a86ef11891e8637487011191186e2ff861a8f1b121498045658d1e423a207d1df1f7e3d9a02cc0590aca103a3abc5fb0bb91cde21e8ee308bd144622484970a3e1442384d0370fe11b4e3f58e4521e1194e2b9823d129118de27984ed100518b62bb85fd22f9189624591308b8b182470c841f0e1238ca2dfc88500c220ea234c4a701ce14d426a84688b6f0f0482b4331866219f22dac3b71dd10cfe1df91be85830b04740833e85df0c743ae82ee88af0c743c6878b0e6e0bbe3d082ef02050cae329832b05d103e607c8d60885f4c6c74885ac860711e456e42ff892e10d4215842f082e147c17f87df0a1e16dc2df8d53203a100217fc417092e10ac21787af0f8a16d2159c52105650b2e0b3839a854315d422887bc84af2b642dd825705422b62159c41b20450a860de830105fe0bd418184652162119c20a8af924822c6428b81bd20c614cc5918b370986408c20190211665095e56c811f06020bfc17a83031616024c92041378ae6157422685e70b89047e08f8a790c4a18e401f81371f3a396c43a807d04ae0a842798492854306f423342578c6e189496b4137807e18cc31282cb05923e749728e6310ea396c03e8b0f1b4a2c143638abf1526055435282d315520cf44d2411f823e04dc01f807d0276394411588751cc64b9400a90eb04ae2bdc22b8ae0826f047c53480571daa18b208fc11f007200fc5138017002a10fc76a87571501047e22483e9002a0a842dd8ecd008e0acc52f8a27083204dc53a811f14b60604408851b09862a042f391a4823f16ec513802b08920fa400a843f05920b3c26282390ae606bc13c8f5b0f7a1cbc52b87830f9e41f419e811f14ca146c0b38fd709b504de15082b314be3b34023830105fe0bd418182c9059e3f5409b8a57252a027c36947578bce1eb453846d38b76289c015844907d2005421f903e85673b3402385bb08920fa400a843f06020bfc17a83031ca244e476d8e5b25ca01f4115813b0566256c48682030da62b9c8e48aae8da704ec97291390da600ac3ab8015087e2a8c54482d30ae606bc8978771037d256e3198625002a160c36381bd0592256c369875715462a2416986a51375256e0de830105fe) (ReplayFast.packedGroup 6 0x304499d8a6f05a61cc4478936518013a566d28c23192608dc74a5105968e2e5c5c38b5d177a090c9398e9585a606bc8828eaa94c33c5c59e85770876130483583e914062d0c74a8b23101213bc0248097012600a4607872d17f513be9b38b4304d228e45b68b4114c2050c27791ee968735a404b809516853a5678b8b3d07d23a5404b809318514d967fd82eb0cb245ba9a4c09517013a56501826926ca3a549a49367812a2d329a4d34916814d962bb843b030213442678089002e3dec7fc8a29012a28e259ec57708763cc40258edd00720614944934b004614f484984eb1e322cf233fcf1707f615dc33f8811202e15ac0c0916c9f1f3e3c8ca52bfa57e2d1a9b1caed16414d86175865f0aa6424a9afc00d0e6233929aecd2b19261cc466f535b801a32dc7818d04a293449424c84c909fd29ce5399149151d2cf613485ae960b2c146244ac5888a13140a28ac492bb0a7c4ae4a03a6b6025c04a8b3c80632e1c0188a02a693024c2208b6d17022e6c04f8237098a40d69a49034a3df35a4049926523de2db29adcb5701262f9a9aac6e911a13c0e1168f02a69f02449398231170e2dcc5de8eab035e027c22284c50e861ca49a4cfe70d9d4cee5ae809117d94cde65a87e11a051cc601881af067a08d4396809f0e613a2e0188e8aa3171f7c8c54a0385a62e5c5018b72a63f0cf46004e3b808638ea939c02f005a321a80bc5fd050219fc78b906b202e39fc53990b886f7051c6004217a4e6085c1bd531d85d6197c35c84fea6331d943bd8290a6171f7c0a18c74a6034ab457e918305fa0862557c7df1179155653985f90a9e15545574afd807204440b4927f091a207c24c8afca5e703e424f463b952a2a4c31d52d5a5aa3bca976c26313f2008448852e583020b1a96ac68f1d694b4e0b58da4a52b4a5471b52cb8bfa0a0480b85771c6e19fc74e81f515923ba27bdc5771ef616ac2d785f9254911d62d184749c773ad41fc4475a55a012c01c8e370a9a4b2c71d8474a59715dc71b92ad13fa2be434a8ffb09a54b0e18582f9009e02bc83752b389a64c3423ac475004549369268f771f3545b698a843a8edf1a3c3b786c299b73fec21d4b37a5e635a2065d16d177d031e0da8041166e485c0f280c70196033c66d52a58d1e1b0a94ac04b0f023b740198ef1050604b40c29289a61a008c930c475015d45b692f8d7c9c63497c6144c118aee08ac93085fb1c62416457c8e9d045a08bc8b68c10a4c308b460a4e9d860a39fc74e525385022622926c57704c6385a920c4c516f148fe5ac814f16c12a8e2ab8aa2a47b2de40a29336a46705145bc42bb834e06ac19f82ba811f07ec04749f985c2059c4fc40d381a6079290ecec522a906960b783cf03493a5e74b814b247d28de7cd849109123f242ab8a36a40b4884313920491631e844585205a44238dc3158f3109a5480e088815c95471af45514487891a29d4243520184c649828ffd1251f3540fe2bb85f90bb129ce2fc903e94e329cc5389221169147ee53192211681476e20b8c54a37f2d3c53f9220a35f059c06d51ab89a23eb28d2c4851f35426600c9098a33715e48e841e783ce3b8c4cf513b8aea46aa89bd125140140b6359853123261c7481685aca26316ec5e641638a62058a57ec5530a9a2bf24acc3c312b144ae53084fea23f027c09f80c298bf10fc21e8c5e9f4709747d1510d891a3d1a87dc2690b5522661398898a1c7197c24950d5830e26ba868c14f24e5429e6c68e591a5d1cc6398843521a142162b787b48e5700c43954f1b8b762d52396c13f013e06bc19e872d0ece391a0e7c111039e3c6a83bc81d19b747ec66d4807828e201a833c26321c518fe235863ea0ab16ec5c4503f8aee3e82241c73d0ea60302162c2c509051fb613b900284bf097c3f6503785a60302811c2591f36155c242902b0b5e1aac31f4a3784c628dc2d750218d1e134a80ec3c31f49406677c8068a02702546b4443389861cda0e0c01308664acc0e0501184ee00148014ffd8bea09243528aea9fd31314218800f1eb13d3620b8f4c9e1b0cf47864955867a06bc4aa4fdf9c6e13242658ff925853c3604f8f0c9faf3b7471b812d1de13f46261851b09bd3efe21891ba9e9b10f49654f0380620b4c0934a03827e049a403c575098a0cf411482a08cdf19bc91e47eda1aa3b523f3c5570b61120e0d782390ae6120c8de4509829e14222c8c6a5087e164421387ec8edf188c269463f83c607840da865f0c750b1e0a98f4c858b0b14163872885d3197c19382e883eb07d473f42ed8cb63c0a127c6a5049d0b0e50186e91409074628c8db8818b201c3f3863f05da0742060c0c5000603020ffc32703aa43220a8c11d02a21dbc16141f983f207fc0114fbd95b20ae27d2cee925fe1b527c3c02d0fbe01e2797c3e909863cba09bc05720c209d409b84128bb70f7c39341f183e2176a7bcc4c30a3240e27b9c2fd06120f9a63ecc7d1b62051c6644387870e1c827b2c33d19bd3c568c4823518393b8e17d830b043d3b861fe8dba9d674214045477380621dca6b0c1471ac133fe1298cfe9d4f0f0498f4e99845e419a547c16f151d28ce2218a328ca7110c3294e8f862e3a9a150c3e905413a16028840c9d0316ec5d44b3388864c721b6c42326310d861b683608ddb1bb4599470d8282447a1dbc3b70e19)) (q (ReplayFast.packedGroup 6 0x207416d88aa81eb0454018826708ea2d142778475202e03d22fed0611e2e1fec1cf865d0571099e23a8031012603d480b826688eb03d45918583002a015c8c78e3721be132c26490611e2e1fec1cf8185111e3b1207ac115006203d423a8b85167e437c9a4447581ea00c40498c1321be025c60740f5822a03d423a89550bfa16cc04a80571629255623a802f088203d42c18015022a015c8c7851b098617f486f80951e2e1fec830839f057205ec0c0827516da08dc0a286cf244e01e45018b430e92044c0b382db1c7e3d0406d48f18d1e16a2446c095173917f60498475822a11d45a580f521be025c6134513892a143a23ac47501ea015c08a85771e2e3b5404b918f00ae0e7c7de87fb030210ec98a809717f6015c1cf9061231e160c00a8c251cf61c3484f8413140641cc021881d25661a3c2d685a904d20fac0b3920688eb04545a640f5822a00c407a847501262ec223ac0f5022a11d4049803109df02545ca44758126130c28d82370bfa00c42bb92cb0b5244a434e8b2f16b503d60188115168a03d413342cb968a099e04b8c2081eb00c461e84c30a36112c2bb85fd05021774365808d02f6060407a8fa30a262ffc1158c2f0fba051c98c411580620b2c08a8fd71e323bc47c4822b04ce369423a8e1d1a7911d63c082751dba05ec09d8e1d19e625546dc41159c3a045478b8e370b764c042774115859600c469e85bb1ada30e4121802f1b72111457a8af100963cc476e8fcb011633cc261817b04ea0514367922700f2329c6d2874302ce384c9318114859711d470e80310596223404a8c12911b16ec4468d2885970b2c23ace1d1fae3c647788f89252a00cc23a465d9c6e132c73d834d0cb922ae709926301ad0b2e70e82ca8fc7146c3f1488f869a126c32ece37099215dc69984131f763e4c83985a920b2197413483d7249522362dd867e85973cc40188edd02f616ec4468583002a30fc22082cb012a35c466e8acf15fa1f8464842cb805e11042c1801509aa0254025808b04ea3b740c28f170b7615dc66e8acf007210ec9138fcb25664a246b4868f0d360b6c1eb82ca89df13bc59e471f87ba21bc38f488d846e08b461048899112304c11d8d34911308dc94748879cde202624d91c300dd19fe2108f331e7601647144555813e4d8a23ac04b01123c5c23a8ef301e24c34011410b80820b840b3810b13e90c4e6148097169900c601892bb006239642bb8f8b1f36155c189906b233a012c9028e37244245cc2aa881f240213b427284eb1dd22a545378b0307ce2c5c6d281490a42231a189c0310aae3e6c02d8e5907f615dc2c1801506260254538906b0096481471b9221224a45cc40f848b2402202427684e5092e147c17388ab14cd0c4e0188e590b06005422485571f16016c7988edd240a48848fd817b103e2a845468ad5092e147c7d3413d827e3c0a018c67f1e2e41ac1fd8577087600c4040813d02ce0c4c10d91290386153473f8645057220741eb82db0672036c75a91330d2a40fa322c8f107533c9c6208a38862700c409e8167008615dc21d867f1e2e0fec798804b230645c4088930125660864193832d0356036c356853507d6352209ec031010215dc21d867f07d20fec27781c3027a032c4788c111afa4cec1898c01168e305495f809f009200a40d787290e762adc6234313827a15dc21d803109de020433f83fb20d63c5c0e188f118220ae41898d7d26760f5c065821b069e0fa42c187df269e132426586bd02de29cc7fc888d110e42e444486450752223a478ca6f15a60244521413d8cfe00c40408577087613bc50188f1027a025c9b3413d810215dc21d84c107d204f420c8049012638c40148bfb181e027c0d787290e762adc612413d96da2d045c0813d013e110411b903491e319fc018808103860fec2bb8b230302055c046808904ea0074098833b182223c4793c097012a28a2478c8f11883024c5314c118302022400b8cdb1e4d23c65a08b9b170208dc75581af21ed13be78b906b1e62012c76e92ad00720614944816f2696008c0dc853d0c52424c15c8e150c4a3102018c67f20d600c472d82691822205c2778da511e2086c0658e95045e23cc77f8091263d3a566d28269184634ac66f82371d2913be0188e5b0cfe13bc7f2cd691ac7025461a44efa0d600c460888170cfe396c1348577087623c410d84ef012e024c7188c0f17f608d474a44ef8b06005426084ef26ce358a74ac33d11e5358e5c08b6d16822e6c99a81af067a08d422090dd216a1d0a608c1531fca4b92478c67f0062396c13480430aee10ec78b906b07f63cc40258edd23064c0440b92b304320c9c196868f06aa358c693819111be0d847a489d8806319fc78b83e9167a23c489c8e611ca204ec1158c111b4a00c4024935b26b900c60188b5c982319fc60880971ad20124478913907d24d7c64c4c1191e219fc78b8b3d1752160c00a8e610276398c01f91390aee10ec1f48c111d2a2d545c58b6b013e4d8c5c44e9596c63c0c5bc4c11a2723c5c5ab8b8114722db439892f9008e298617d928891e319fc78b8b3d07d2070c5308da511e22c8c608804926ba024499d8c010e623052608cb47172e2e1c5ae8243006123c60658da5220a23c46958091182923c66d280cb220a2c1402482690386086c2bb843b07d20fec0158e950122) (ReplayFast.packedGroup 6 0x317a325c64b1d1d153e2a7919a83fb17fc2e8901d0119070e0e181fc86cf0e841b34127845e049a451c58311b9093e221824e820b0c5c08248638bce2b1a3c3c029156d0e9e18e83a68e070c2c79546738ce64a2a37fd2af194d1bd60cd80708ddb1ac40a287df18e51b8e371814f0dd9075e0eb85de89df024c27746ed828e2ffa07ac2fd061a087a018c0371d0e3a847ec833700d100862c18031004203d400a8af08dc730bc67581451b351ab610a8f1d20290d8684c80cf21c503d607a8e5901ea1ab41b08021006248845358acf012a2bd2358cc3d17d605045ff42cb859630e2356c021084a1c0a247c2d9073100862c1886301ea00848c78f3701ea00849738aa8804303d47cf802084cf3a1c72781e0839321642478972810728440e48a1280430d8413380f50042098c9738577010638dc8c784cf09a2070c7d790c70f0d099e07a802104c615dc13385af0d5a22a471b45f9999a17e2099c181026517e660687df190114ae50a8a130dc62752250c3db1f1d008607a8e5900410cfe46986ec853b0d546d242678aae03d2010c0f50aae00820f8c88511360a7444a41c98dba2852010c0f51f3e0082075c3e7034100862fc80f5039200842d2868f1c6e3a2483688a3011100860e4836101d6289c2fc8e551dc603d401081c30aee07c419388ab00ae0224250818102f21bfc1aa42138a5636920e4c3610bf203ac7278a271caa00842c181c90c8a015c04490611e2e1bd48f281810ba205e44858817067e084a0e4c36101d6289c2fc8e550042070c2bb81f1064e22ac02b8089030205e44858697063d03ae2fc80f50d62099c4a388c704ce3ea413380f506c2070c07581e11dda0ca432192f881d7099c1b08021214a242c3fd80f501d60d14455805703920c7a133c93b0ff603d41b085f90d620ed41f383251fb2099c71b49478b4a4d140f046b18d62411a49dc021127642940bc493b8bf214d40d548c783261fea454c4d308da3e6a2fcc0f51f3e22a42fc86b0915315dc69b48a191424cc2451c1810edd228674b8bf3029a317237fc6ff03891ac63478577087603d497389fd249a1ac49248e3d1f351c0e7d880f48d2f1a5c8898816867f0cfc46341c983921bfe9308e368deb17e429a46eb8dea1bac50b86ff13b11bae37c86f70de2275a2a4c7030dd6279a1abc6df0dee276a18fc549114222a41ab88a280430c7c01080f505ba06f48c792f891af251c997893a804303d47cf802091a7237c446433fa682235c469402186c2008407a8a271fb20e7a010c7fb00420c7c19f802101ea010402b8f7b038a03c47cd48ab9686369219fc18d01ea463c2fc909b031a063c0de88ab22660ce2010c021236600841b0831f0bf214d47824021830e03d48ba8041231e0c7c0de802103ca06f402b90610b9e0cfc20989a1a152036a010c0211e71255652b8e23142e1b8c4eb46438ce245fa083c85b12ae26344be8643020d0c7e07a8f9f063d24f67f28da4911b22344da89c6911b22341b4835d137d22364d08357134d0c7e07a8361111a0c7a455cf170571223618088aa8ddb1bb46d243138626024c44648ab85ea087c977447598e24ccc67781451b590dee1bd8da4863f15dc4fe92e708e907c677181f1043d084e6da8213063d229e1098db483e3075c0f84213914e084c63148a7829e050c68d46ed8e4e35a46da85f70a461bd218fc549114e228c454831f114114ae2958c49029a2fb2295c14f029232d21bdd25706f631221b0cf8b01e9097e4a68e6b14221ba44ea4213828e303208ac1151a4e0d844d583591381056e7aa82131cd21bb437889e4822b0f147a48d2681eb22ac08a8da5006214ac69e80f504be35b40ad8cf3027a396c653452b81ea398c295491390763c4c850452b80ae03d496e803f0a55056e89c80f4822b24f408a8913006228fc0ad8583002a3f7c07a493d81ea097c04b80f502b604544898583002a00c45678fde922703d40ad8583002a38dc26484cb231e00fc7fc8e610c6e0fe23c3c6bb0b5d056e018878702b6045407a8b8504be025c69448f38d360d1a295d1390a5522ae04080f48f0f03d4040803102b603d412f81151cc204ec72d91390f0e2e545d18b631e062dc23c3c0971ae519765cd8b6d173215545ab415b81ea38dc2c1801500ae41843fd8e7b0826173c01f815b0a57463c02b8e371cb64be478b8a608a533654294852b1b05017e3ba875500bd18b632e891c82b715dc4fe8e37099e00fc66d83f90b52195c249815b13fa3ebc2b187870a8917f621e8fd0825f207406d40f581ea04bc60a8115170e17f40488d2a8bfb03d4097803121be34f2097c0f5025e00c46dd412f81ea04bc62542679cf6244c209412f84ce04bc3168b23022a015c8c781c30bf9223e80f85a8825f03d46d2824d04ce045486f80cb022a437c10d8e3701ea369459187fb025e09a474a88f301223bfa133c0f504ce312a32ec93d0dc624fa23ad2d50b51099e017811501ea015c8c78e37098208dc1338a41177a11148528b73028a01e43a18e1308ea3c5c3fd839f057205ec3678b8d16ba026c021816722a111d6222802f01ea04545b9814500f21d0c8eb8da484cf437c07a8b051c6e13048c78057005e437c07a8115088a429404881c320c23c5c3fd839f0572337c13a817b028a1b3c9138079192636943a1804302ce))) (q (q (ReplayFast.packedGroup 6 0x10bc2d883571436154c3788331143102de857917a806300c401086db01ca3a442f580b706be1b340a88039020a268c27a84f111a2424c2d38ac700960d8c4f0819f1d6229821b1c29706d635a20a8c0b701ca00c436d815106250d7e36d815100423a442c180150d9600e41d88105134613d42788a811f36424c2d38363032e067c7b9912115fa0dc41af8c6700ee025442d8957016a32721afc89b06be210445d88c5046e12dc5f74371919a26e44c6837100ee30da1b1c5c306c6276a082c6bd0a6900c636d80e5006200fc7288e612286169c1fc84f71eee396c41d40318042148c2f5880f0d9a1b6c0728e91016e160c00a86cb06ea00c488e8a1104be3dcc89089b30762041457e86ab0716135c242902b1ff243ea26bc0392126166c1f9438b833213dc43b89fb096e02e46624105a23a28447488e9f0716230c24c876f1402064c43b80b501ce12c408243b1a29a49147b7438b831e06643b78f33093100c601086db1d2200c40258b2304bd0dd636d86bb0cf6097c1c7838d1186260c1b1c07718cd05460a885a71ca1054601f83f909e214d2072c5eb016e148c1c586cd0042203c26b86db0c8a13545a084ef23b2065c0ce819f1442288c44088d111da03941ba89bd0762272c1b1868720260542322c0211346203a26bc0810b0600545a084ef07ae0f3c0cb875d0c8a135a277c6db00421e52165c4ef05950e2e29180b70bd60e2c36d8021128e398c29a89aa928f1b6c01086cb007226ac4d189d91016067c530804b1d61204e13485b090171b6c0108ab702b50e2e36d802101020e2c4d189d90d961d743cad2fd02b51d7601c8021079e065c0cf89af00964062365c6cb012a29ca365d0bf1859135e99582b88717020436d8021101e14ac3ae86cb07ae0f3c04187950cfa2b0c405838b0aa63bcc26b475d8db6284c407852b0dba0dcc50845eb816e00842fb44a1931e1b744c6447f8dbe1b9450b437390160cc42a9917a86cb154c2d440b786e617ac3668f9d0942148c2c180150db6008440789471d22447451089b509aa28bc27a84f111a227fc1b28197033e44844768881137a417405b84b70eba204c23f436589ea234459f899106ca01dc61a49b586e61b342f580210db6148c29a880e928f1b6c01089b5060b4764217894704b20c124daca2313462d04510815b07c2065c0ce819f11da26d444080e506ea26f432385b10b52207c12c84392639191e2ab90c886eb0dd432380b5096e27fc2468ca296831b6c01091331c921934341867b1502424c1f882fb05f2188c00b8425093614fc209480f8db628548ec8e91101d2cfe2cf913494cf00ac02f49f5a4b6319a182c6db0042056c36b911b060a0bdc15e85bb04392766899864d150249ac00b8191011126ae36d852b23b2394c041452b8db614aa4d1c6db0a6914ae295880f928e1baa1b9cf9d00420dca37cc6f9231230da3ffc53513290dce63380930b762f6a1abc35706e627623cac3311d42154c2d844a187b6097415f80210ffe1b6c21789ab0941170e36d8a67158d0f5675282be878b0f144fa8bf6878b1f7c630814118150a4611d8290856f1b6c12e842f0d7a464c8c082b709f2286c32d86f106ae28641ea867c856f1b6c4d18a15078a3a4488d86eb0f2a0ada07dc23701f5157621789868a27015c366844b0a461efc28985c30f7209d42ae880f1832104a090c14304760cf4913807904ea1d2c3a189af0e66384c0bd8120967b012c591d17314c1171e13b85c690371f4440d4a798bda15d413b8fb714f12c5e26184c71a052c568788c16960b43c4609451380ae17ac29184530d9a1f1c3df85c30ffa1ee42ae8f23082610d42894ae5892e283a563c42f13212ade36b911b21a92aa65d58b7d027a2d9a539c09716a129869a683e694b73e8c13f827d0c320ae202fc2d3046a131c396833d027e391c3b5805f0ecd26ae75289fc8b8f15d42e390f0934728548ec89d491d30b4c4de47ff8db61af48be816f04ba0f6c8ca931b1d0e056a2e3c7ff0b8d0d964c882bf06ca2782471c02f049a49da1b2c3651cee26f2456c5751cb9229648f88e3128917de2fb8a611af9128612e83db0b6210bc2d6855302b615ec33e8e8705ee1282441ca5b1931135e50989b3118627ec26b80bb17e1072657281c88d1b3e6c70b868d1eed1dbe50a88e90a1a280224ec76f08750d7e42088cd117612dc24e435b89e23e6a1acc3591136255c1ad895e86b30d641b8835f13450d66456835911491276420888311761274452403193563a9401849ab806e169c76c8ea11d0e26aa533c98d129b1ba44b1425f929a097c53387010dde2882533c25f129a278437389dc94c317b46f74a5782ae04d2517c6bd04b2155c7cd8485103e3f049668f7f05fa190c517906c946f14746f449fd91be14d412f49f59996051463f49db919a4d54459499d933a0a3c49c49bf89f2067427f49b58ce623324d5cda322e51f9e12c87e68bef17dc2f58d92934f23cc21d49478dae1b4417b861f0cf91bb68998f9a8d631ac437687df19511a5e8ea8696927701d491e46858d0a48fa46ec5bb227d1426221850891a7110c7df48c7888646ea37cc34f1e29099e72482668a931bdc2a443578df20d5a3c3c44521a10c769708a3685db19c41764103863a040a381c41b0f0d0c0618087029157467491048a98882) (ReplayFast.packedGroup 6 0x3e41fb840d1d7a39bc0379065038a25b44c6885b097a377207cc42100a210340288ebd038e3cea073c42100a200e42068ed11d7a07e405cc0b908d61e541fb40b98a6e202201ac039006a398472d92e91e3205ac7288da5048208ac05c80e701f2041c8508e1f06be0d2c0848497141a27143528ef48213376c4698d00820f151c37e40f99b72234c67940e7a24a127c85081cb01f102e605c81072142387c1e688bb01cd041e6d285471cda377407385b1092e36e40e8824f19e5039e6d28a0d0d4a379205cd12509321e548504035897221040e680e7006a424c05c8ddd020e125c6e08c390a62092c4c184a90956263487c885a820f281c4be858904960924506924f18a102e64208035161a09bc6f88b0b06e500d625c8841039a039c01a80b91b7611e437f83e9089e377424b8a0712fa161c2c4824b1ef2312205cc0b9187236dc125897d12ea0f54253811110b502e66ee8497046625f201ac4b910820734073822b017200d46e08db91b6e07441ea84c3091204240838da48213044457a8af107be27e41b0820d042a487201ac22b006a044443b4035897221040e680e7017209bc6ee8b0d18960d3c24b8873140e08ac02d876f016212240b389f905c200d41b089b10d5a0c5c16a83cf0f160bbc4e940b9845602e408883d50ede1d6205cc22b017236e46db81d107aa130c08391f11b49041e57a8c390a121f5c75f8ab3115636fa05cc05b1bba125c41a887313ee442425a89b1140214d438d87110172274c1b48a0c81cf0fac2ac810701ce0424115824b0492077c6288a6f06e63692084c3eb020e15642a885470582042424b832113ee24d44908a0b053612cc91141099b822bc461c8af50a623c3c2238805208613e40848ca68643125c41a887313ee392425a85488583378c5818b01188e14c47878447100a410c27c8cb302131a748e38f8681cf041c2a3864504661bfc0dd805b12fa25d447f80e710b6044422b83d481cf0c8425380e702120b043b08957101a44241e5898c8c8b1bfc2a3822b0c8a04441ea83e9089e403c7988b1687ab30e41ea8db88c8b076c11586ff0a8e016c3438e490d020f8c322834f0172238c22bc497118902e643989f71362274c32580b908ad231622783e9119119166d28241118a19ac1f48645092e21cc4fb89b113a612d41b48a010e222832322c6ff0c891a1e11586ff0d0e2344471cc391b7236dc95791af194d23461f4844f106a232637b8dda8d0f36941208687118b30e46dc8db703a2130c8fa8ecf0a111a1e37f83e9106a2c0c322cddb098646a44558de0820f016c033886f03a60754083824b187220d462341cd9fe23b72071c49f01c603bc75e9125092a06ec07c81cd039608cc322895710b61a1c1604841885e2104136897d117736ec24b8ddc8bb714c435b85da90ef1dbc62548418072127c07782fb0616013497548378f2a12646dd8ddd106b125c4398a0b096e27da3cac62325e112e67618795106a01c407781110972312c125876e897315644908df11b763774298849713d2282c25c8a008eb3311c3ac849713ed20d640780ef1d86074c0fa823312da262c770897c81a302bc0c080d0901f00e46a0479580721c4a3b7cddd1bca4abc65b410792ea216c4ab80b9020d1d666248bed08fa311a389c04b0f4e022a0c1c1830686295a37fc4470886312237ecdbb134a37941f4844f0def130c807467f9ede45347288f3b0cfe4912378c4ad10f91aee21d8b2708250f267b7848508423b0c32d83c9255a463c77583b08cff074c33f468d84363c2483c46878932188c31a855b01de127c17d80f90d02072c4c684b710b519164ba89f7039646b214ec3970539136626184430a3213622f5d1df0ae60cf426382290f61136635284d880f708ac12492d300f5170e73780d68b6334f424b8d448abb37a49578cba8a9314c4500452b93d221cc25e8a0a89df125c26bc26d12f911fe3a18eaa885f09141258c1487ab1bfc6db438b84da25b2176ce1f05d90dd6061875909c10dce35b8f37008a0f7c5478f470a62132c2648f0f0e4e3d140da8371a2121e7c0f2436b808a1a3c1afc6c7079a3cd2182cf890d1e2b441e690a0856f04444fc41518512095c12c8f3702a104164d1807681cb111447140778062008403b85f706be1b3415b880e80ef00c47ce807706be1b340728105056f14846ee41058d7a369435c80210db63a4414482570b06312c586810504b2169c56e881f196e0bac953410582a249a42ae40e586be1b347ce807700621b6c01080e5060a1b6c08286f70a921bf41b98a2481cb0a2412b86db00420adc0728da504b2003458680b7091612348998cb705d61bac16991d9136d0d7e0188357804237ba03bc6db11be008436d835f1d220d5c36680310b0620dc6f28c4b00ee097456e8da506c700bc60d407780421b6c748855d06c601dc464838f1b4a1a34934435f8db6237c1ab80310042160c072825d15ba37946258da5005e1a8c41a8c1a86af00c436d8021189e37a451b8357085e03941b18713132a0084589835f1a9a0f6c93d43638db60f5412f435f8512095c36d8a5b0d190d5e222802104ba09646d288e31a9905462ab91a51f8d03962d885530db610bc072852b0662020a072c5b10aa61b6c21780e506ae0cc423f41058db6288c37d86f313c20dcc51040e58db6)) (q (ReplayFast.packedGroup 6 0x3e6c006855f805e090c03c441188a61ee49099178820728044398a090cce157c5848d05028a22fc0c8819d02050e9e2108f6f229a01bc7cf8051091215342b0841121120c2c443420d841a237207cd1251f3603e2081c8e713a60e9c3ad81028803125c20b84008b13125c200c2ff07d2130c96088b90f561f7420085b90a1d141e72d81551936339c3868d8685df0bbc01a8d908397072c85042ef85de00d46ca85890a0e175473181c48bab10fc2258e6326b244e46b88d691cc2338c1f4813b2391141e01a8d9505de13540e285890a36130c21f850726b239846b4813b0d4a137c3e787a91ae6477c6c245078b1213549ac8e611cb635a40aa865d0b12130c9ac8d690d4a398409d8e510456116c28d843f09be38fc3e290530a0e0dda22dc41508b62baa2c4c589172e17546bc45f58886162a2eace631cc2396c6bd813b02aa324c22183d119be1f4c2e1c7551291162678c8d7b26b24ba433f8d6919be35b42c3c3e9089e231a1afc69b07350bbe177831306bd038607083d08a93010c73342ef86be00d46ca82ef0a9230a22c2c9d3224a273a2a4c07b1c3a15246c583bd047e4abc64c454984ae362c8b8841507be45540c381850302460c0bd85490a0e0adc8e0905301362a843e08765171915262619171082a0f7c8aa818102f610fc22583bd0792464482987bf0f72144466e8d77028a15c476f43c987be45540c091830096059c78b826d0432022c16d90cb072e1aa488a43bd80b62b82073c051084200e407382e1039a10321c7c3e9071d0ea60b381aa86bf00d46be4351847e4aba177c0351b2a35f41a882ef06be30a21c7c57303b50d7e07483a90a6210fc6b48257047e024c5b6814306be0b2c3fd817b17321f8428f8a0302d2201444c435f9ad2050c263843f08960fa47be42ef86a214c46be83c9185210fc12b823f06be141c1778acf1ade20144558f310a3e32446bb8cdd10660e3a177c23f087e0fa41de851f05dd141e8c884a995b622aa1dec23f15aa20144558f31192a3624670838f8ae239721afc10d1ae609cc11f8d850a3e3fca074c5310f3a05640c091eb0346069c1f180e886a335f46148d6906260d2e70e843f0896362c6b984c30a360fa428490070f9d0cfe13683bd07390c86451826d11c107e6451826d02f63d7c8d083210f1e264428681f8864305ec7af85311306141c0fccebd12f9076e22787b723bd013620b92c0806b00d402681db1cc6093a0edc035009a07e419083770333076c19f81991c0d0cfe8db8b31115506662618e610276394401c844b06d2074c02580690332066c8f44321809a00d4127c09518c907e60268035012e2f620edc51f0a3637ea0e2c24f06ed01ce02b913d2416479c3d2404f871e04c2026c1f9038a3c640fc84a9006a07141bb803f087e17d42258e611cb64ba4130813b1ca20c842a485470ab2076c0e983510f82117c20a916500e601b437a80711c3e12f42498681009e01344ce819906be0d2c31c833f23620c422a4ce5b214212f445592e904c2398409d83210bea112c21f8793082a117c3e0877b0fa21efc85084790a923d9c2b98dad0b0a3a6468a45859b9a486c68c45499cfa09842fa8da90ca637e225ec61d26a10d4673e843f0bea3892190c43f0896147c28d83511b4e0c8468644a9838a19fc0fc41c583f2398c0e243518a3e146c6e141c5838a07e401a8377087e17d42258261012e398409d815506a2146c261842522ca3ff423c8ba3174a105c39b43698f26428423c84150e6d0d465d88b77174e0c861f491c8838b07e41bb805703f200d42fa91391cb6398c7308e510ff643140c78185012e0d444ea829b127207147ba868c83f30c8401a81f9012a38741b480390bea09b433c8c550a3e260c254849712fa12647f892f30c6a40244d744a9988a14c461e43698bea09b433c882b0bea115c18bc573258107e601a83211c3a025425480951c3a0f2c62a8457087e17d46a987bf0f521f043bd8e7d079a131c1b486a7001612e43f68c6d18c214c40fc8316897322ac7988a5c86d3311461e8bff06d2473a254cc5508ae130c1e64457a3b630fa1e6c43f0bea354c3e0844b08ae0f343cc8c4288af22ac53583cd87d240121e5c51f18a90dce20a8ec716c50da634e853122b50d4628f851b178d0c861898034862f08cc177c26f13050b5629f916d20e1041e92f8b4c817311ac742407b8a6205bc1ef85db14fa3d1a01acded006a041c05c8e6300f636ec22783e91bca269426182611b4a44e472d933905a901ee73182611b4a01ec6f291391cb64ce489c90610ff6341413a817b03d307a446942d59efa3412127c261008a44e472d80571cc2394483087fb073e43140c78185049e072c0118ebd015e104c3188e750fa90b0648a891706a2247a127c83b12261f542ea86d883f335941ef853124620dca0efc7d71d7e194a0e6cebd0b86037a083c03506ee02e65df8091189500d601a91b91be22c3445583772372041c028842100b202e420641079bba0034625802f048a2c3458591b91b76041c6f28531021a07347e58637022e48220e6c5311bba125c0068245161a2c2c7a3827312e225e425a8fcb022e215a086d12509321e5484941078a32041c7988d04820f111c0a290fd0e861d248978e3f0b0a057a07cc49f05f6043201ac03501ce108402880390466) (ReplayFast.packedGroup 6 0x434026805100ce0d0462586db0646012c01c8a8105d205bc2f9824b071201c427883f90a8e038c2c687f10f9a0e2c0e7838d033e226c4ba895712fa216c32080bb063211a20e7c6db064605bc4ed852502de0e0c0e7918d0fbe32da1c5c98d0e0e0e340e9829b114901c6038898286830134033805100721b6c540810d05d2145c191825f071a08cc4ca42e982de17cc36d8a1f229228341748a130646056c51181970a1a23aa191c66d11562ada174c6db0a2e1c0437384fd13be16d4511410d80ce014401c804d0db62a042f9810d1e6e1b0434586911b4a0f1c1248c4b009646348b98a6104be258c27a84f1039e4c2c459410d809a36941e386db0219091636d84fd0dd616d404141f98d3a1b6c28b86f30df61b8427e89dd0b6a2882028c04d03f2014434f8d8a80a3013436d8067048a17c40fc8323068201442108f3b1dee0ba21a0c1f91ae607e4033824508922b6c45584008647013436d852904e509166be81f980ce00e402686db03f20c8c34e8245009a1b6c2f985230a6a26ac041866d11550c8e70e804d03f2025422b843f0be60c8658c87c11cfa473a174c42100a20ba41fb81c71d7a1032174c6571c3e1afa0fcc04d03f21a7c6f241f983f201342f986db05d24474119804b11be14d44c190bd072a27f41a08959156d0ba62f986db11be09ce29a8a12848b39347438e4f1c92425a0fcc04d0be6019c36d86c51b4a1a841e3810d967a277a033c37700cd02d621f8591084e10d4741845e80cf019c6148e1d001a013405a80670be2094408683bd09ae125c6b940d1809600e47638ec31a8238ac3d3806d0f2a043c06881ee816b35f4033ce1d001a019c02685f3048a043462a84ef187d01ae224935680cf0254625800d009a17cc0358421076a379405a8067022e09cc6ee816f022200e40fc83f90f2a1d7c84e8dbb196e125c4d889f7017622fa0fcc04d0be601ac1da8de5016a019c08b827302de04441f587e9119632dc3ef818103f20c82139c42f0be61b6c6d28273078e23fc147896323c2253a05ac06b0072013436d83b50842379454085f3064605bc6ee80b50db62a0441b83f8816b00e421085f3091a36ec65b804b00d24494174849710e626c405a88be864710bc2f98da504e61a8442d898d131e377425d84b7130613c44ba406b885e01342f9838b189601342f980390db60fcc035832315822afc70e8ecb22c6353455b85b125210c8e01c804d0c723b0c2a3802d088e17cc025806d04061dda038c38d04bd01ae322804d00720fcc2f9864b090a3b0c36d806b00e20c8c76c852b095e1bc2325c03907e63b0c2f986db16022c0c70e804b1a823b2c6db916300da378455b91530d9a28741fe8a0e8c8b0ed402685f30db6376c407810f1c3a36e446f8535093e4a8231cc3b5009a17cc31c86451d8e2a54549803907e61b6c70e8ecb194e449465d8ab70c9519168b88cb48c73376c7638cb2876b0ed402685f3085e110c625863908fa37721dac3b5022232da1dac04d0be610bc26a8645196e1a7c26a842f0be6377429381670db614d450981a3130602dc1da83408c8b1b6c6d286a104e619121a0c6db068242f482b825e8c97125c94846458d8a263a31cc14b0d3e3aac59d8749086a491a2f7d0070fd6473a1c4c6db07220e249284525929a264222dc45b098a33921e7c52508fa13140a0873687530f5c1e78310874f055c0d340b782220ea2026c0b70cfe01320b2c57504ee3fa4819404d874e0bbc05b803300fe08ac778816b02763c640b292e90042160c0268d690aba429c6c78c9719c6131c94d45d5867a4aa22aecd69193215746b98589887a201c672455d9b121554674404d85de008464f83a7016e3bc40b58f1902ca3964974804d198e16146d6404d82ca00cc72c8ef102d64d8403f822b02764ba42c485d5009a157469a8ceb1b3243c43bf8b208abb146c26185ef087a1c4c20a845f1f6e1f02026c5ef087a0134261855d086220bc1698cd6809b17bc21e83e90aea201c0268d0e8bab328c2f7843d0baa31cc26184310ab9175621e83e90aea201c0268c768b133bc40b58e5925d216246d985d50aaa347a2eacd57027a344a2c4c16519a1161668a813d001915762ba827712a63d6466b800f1c850e9e17780b71de205ac09d8f1902ca396497480211b4a0e9c6c08d2b19be324c7b28b1721a50e9e1778021016e3bc40b58da51e32059472c92e9044308846f28cb701f23412110ccbb1a1204f46a640f9813e40ca05bc2ef00420ec4177822101f200841d38c2918ce30fc2f78583002a315428f849718d229ec29886b3226e02da1d3c2ef01f20084110844b18ce315461f8c5d0a3e115c2c44221989603e6177858301f200541d380951b2a14c4359807b205a1c7411043a781f20bbc0108095074e02e4208cc9f08010e9e177802102220e9c64f80f9012a10066c28d931b1635cc1ddc51f080103e607c82ef161637c458685310d6601ec8168221816e40ac7d0855704d103e66be8de505de03e46ee80b904410a5e077849f23fe01a417d8ab4844337c46dd876f196e125c123829708fa0a646d283df0b0902e62108f6f229a154c05c8492820708c42ae40f985de008408883a701f237741ab8f31162e379408883bb04423cc4058805b1b76146422283e9092e040c682814508221d0c3e78f6708f2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3d1c54785311dba122c26581ab20a22992081c0830206073e026861100d2155c131934711b9040e6f28083009a0fa4034805107be00e42228f31046234140e78103115a32da0e7c1450462111426183fb193e04448b88167016e455420a851702f6064c03c855f000235146a685751e5d064e0a284450e861d247098e3f1da5020e0258069009a01441ef808302de1adc7a38531011606ac87c8ec88243401c084c74321fd026619f826d0e420cac1d040839dba05ec025808b04ea00841188f31039e0fa42278b17010622ac5888b0722222ab2041cf311dba05ec03a80210462073c026805100d20f24912406980d2013402885310106026430886b322b604240c98d691e32048461441f98ace15b42a083f906163dd2090c441193200b40908ce4832701a478c893d021201a402680510a62026430886b322b638740418f19032602546218bff17d6034609f80d08327042404a8069009a014404c86111c3a064c79b804b22e61a0429886b322b6469410680831e3200e453d8c6718aa301c13b833d0a3e125c4cd89c323624b0c8da41939e3238740c98095187d064e70e8f190a62020c025820d032602549b0800d18aa147c24b87c2832702545f941099afa3694034804d00a214c404c86110d66456c0418f1918964c2c65b8def1a0a034674c84c70ba9030e25a80c281330134034805101063c640258039037a016c0108f3101163b742e6817b030a10ec260934b0046026420a80d1115604240c98d6923f62b7c5468aa10882094c367419380d23c640108f311dba05ec026804b0116173421d84c11156042470e80951156016c53f83cd14e104266d28a6f16222b4c54a8aad048e3562068cedd030a3c5c8358531037214f431490931c2a0f4c31b81aa8133012c01c80d100da071c76140838a6204440b4806b153901a670e804d0bc601a43088c9f013235f40418193082a04249748f89045615746c541099b1635a464c814d087a414c08487c108f211f43a28f9b184a437469640839b1645c420a8f311cb6178c99a80831f3611e4084c51b0865020e0888e5b23063cc48b88415266a35a401c85e304d2020c4d783450211026670e804d00d2184464f85e3013239849748e5b1cb23e2409d85a303f208840ff8dac844307fc2c28cc683ff146c261836883f308846d24099809a01a4308809903f2064c20a85e3012a07fc62e420d80720a5a0ffc0951142414c3e087d1087a31541e88bf283f3026470e8069193e01343088d6322e2105479885e3012a317428d84c303f23e6c23c84750e6d07e62f18e1d1e6245c420a9183022200e41348083135e0d140bd905309861efc3dc81090dc6051c2888c028213414c3e087d10986146c39b85fd08f21a741fc81ff01b6063c08a40999b4a02640848c4a8327012c01c8d4100da3b0c1f98fb11c52154c59581ee8213091c3b741038206378204cc06923060834026804b0116020e77c82f71bf901a601080691ad236446be834b009a01440108241185201a6010804d00a209041378e1d1dba3fc40bd804b011617448358f31102e16cc36d80390bc6016c78880830212242c0bc8897013202540348c2f092e30c2034cf3102f2012c83588171dba3c5c02d8069115612e45388a770aaa2962034c26f032607e403441938b92064c1aa4099921602646d241098042013402882411c3a178c8b88109082a36946d88095185e30cc1f4831684833b74025808b1cc20c1497a818f032222ac10cc66b1d910266137808302f2224c44f88210d120ebc20388190e9e02640e79337067a130c68386a50bdd04260108e1d1e223b747f8804b20d63cc440b8f17009a014401c81bd00b6044472d918304de020c084809503f222ac25c91bf11a629da0fcc26f03f23152084ce1d1dba3fc48358f31102e3c5c010804d00a2012c01c810903f222ac5888b0711a62ab20fcc2191f9a0cd4193811506aa266438a81b90cee03c401141098212377a037d14d0a9a044403785611da1073e22391608333131c671410d8fd2132c4b041058d9a27b2071c2d3029202f205dc429255102d635287090f69020e1198d6b267d01c61e9872080d71c5487240678d9a171a028c61700421852026c05100420ec4028804d00620144010804d0db6019c7cd86ed00962adc8b981051546298440584f104bd019e0288021009a1b6c2fb8039020a2a040338ab700d61af40ad875d00ed01ae95686db00422adc6d28b0d001a2bf4366936111d232da033c35700a301446c880671e3201aa033c06700a201c40cc806a80e30ddc035c06700a2093a033cded00a3013436d806700a23c6473092e904c2394409d822b00d635a43508d7d0be214a46c5845b016901ae03380511ca208ac78c804d0db60984362867f25d239842f9824100d6148c038869f0d4236b2038c04d0db609ca035c5f31b4a1a841e3810913be06746f285271425014670e80510072013436d8067150201c42f8804b0646148c035869d02b602ec041406b9b0a35cc29185f1087e01ac3e08e7d1ce630a2038cd7d00a3038c34e8071009a17cc02880390db6019c540804b064645cc0ad809514c20f2c0b780bb0489038e038843f009a17cc70e809508ae0c82038c04d0be6014401c86db00ce2a04038869d0d4236940b781f9048a012c191815b0177065c04440719c3a) (ReplayFast.packedGroup 6 0xfbc3c282790f7e08363dc820c84f3413c634425f872e0ca40d5424f80ae0902122c2f905f6015c8c7824e8447024c11185e70b061fec0bd906104fa015c1cf918f089a13541d190a5030a0f8440b825f092a126c31186310d8e0914485817904f21a9418f88cf116a22bc8f28329054e0d4c2df4245903a091212fc5e7026e427c3fe84150f8e414a111d06104fa015c1cf87fb089a16cc26a83a3214a06141f0881704be088c12084d502f2242c0bd8495093639ec13c862308d60a4a111c22318ad0a4e21d8f9b05d609ca13ccbe90fc62ff2139c3550b3e0c7a12fc057073e1fec0c29061231e16cc26a824f903a0904122c0431d7a126c0118635091206e416e84808483104c8388b2722d9039e2a980e684430d1c34c89a683ff0bec17c8fb48383015c83087fb04fa06247da417f9c3e16020b1cfaf1cc9018e0b181c11ca208ac43a817f0126018a0e0c093048a09020b1c17f0bce15c41f484192581018e2268163007e01f409d84c30056179c226843d0a3607fc2a392190fd63afc80387c70382018c22f417f89aa115411088751f3a396c212817e8443088404982458aea10f42c58c548443113421e82411ca2096c1104241812630fa111cc090e1a2fd2110c8751f3a44e46a18db1020633ea0c9c575205e3daa0bfcad70f25058e6098e5122724d64115816319ad039e7e48cda8167135412b80b3012605fc07383a303260666830827d214a1fec02b803f10ea396c730930d00460a4c07884131f2a42820c9c44b0ff6418413e90a500ae1354605824f01722fdc61b811305b6059c06d90a905aa104a073c44b044239449ac88751cb644e4730822b027606641f4804901ce064c05c82791949039e261844b087a33c480386a501cd06660cc8cfc8443310c261843d07d215cc0ed8c5882ff024c11090a5074605fc43a821118d6302c7ed824f05ba2fda0bfd0a502fe39449ac8f9d1cb608ac6d88d231ace33542188a6682ff418413e827500ae461c85283a3231e135422a8c1d18d6302c0d7930d049e2fdc0218241004630dc37c809b067a088c0bf424184ba20740b382db24ea3c7c8ca42218126115411088751efe31aa110c2210126090402483e9048a3e744fa424f8e1a3162122cd231ace31ac9ac8e5b1b621cc466a424198863e746eb4221a27227d210cc18126520f6c0ab925d034e3dc41ee8534841b112c28d91588167095c049820d016621d4408818121be30fc6038a7b089202e4331901a81671154049820d102206040bd8ed5008e437c01084d5001a088472893591cb63984115813b032206340c78219048a00ac21e844b0a36130c12080b2848b3c5c3008ac920ea1c9a120c455017236d421284730d3e2baa059ccef18f633e435283e90ae63d6c43d80b32071088661f8c07098a146c2018c54841b1154010820d10ea3192106c81103023b5402390df08aa008410642198d1e2b2c73690a0841b31940068dd11a3a4d6472d802b07d2130c6d8872d199d073e91a89108333234c6d04193817234ea0b1c8d31a6904467cd85572609040e2628575112208d439984310f65039e3e785fc817308f446940b78686207204cc25907463e441f0821102260b747c282be8107429488a906080df1b3479e406b8d3610ea034c3df0d6e2a3c29887210cda3c3a026c06900720134028806b00de1adc7a3853122b6121404180210325020e037804d00a201a49ac8611041a0262037ce1d0172020c034804d26b2178c037802108ae30a463381cf18ba02dc82987c10ef62c1205bd359087a115c82987c10f7e1dec08182ff225d01be03580b9010601a49ac804d0bc6115c0378c2717ce309422583cf1e622fea037c06926b202e461f806926b202e462e808308920fa403493590172115c454804d0bc6093c26191ed20a501ae026805100d24434034816700d6039c010806e80d701a405c93591852020c0349359017201ac010844b009a0144552845707be178c05b91550a2e05ec62e843d08be1f043df877b0f72040c9168b051885040e58a8c5880d70134308805100d201ac026861100a201a49ac83c8817301a402680510072044430886b501723d1c0b18531153a12140c940b98332013408886110172040c08884110105066602681110c2201bc03480510206020c22083df0bc6327c8b88f31016e455420a851702f6117c3e087bf0f7206646bb8d7119ba15d40a28ede833308642618198843314447db8d888327012c045839f11ba0c3496141118326040c254406b856e007490182e102ce04441ef88ab011601ac3139116841b0f7c35b8531009622ac10c808a83270084041804d00a201a49ac80990326040c106804b1e623644225808b1dba09d40bd8d73047e11041f48ce5110641ea106c06926b201340288021079102661ef809882070254041c10300d24d640418e1d1871064e76885631509040e0418069009a01441ef9359007238740258d6d15ea040c30881cf0d6a34f40c9816f151e14c454e922f073e022c9a581ab022e41ba0c9c2431b6e0f546dc81d102223cc40b39155088a130c679817b028a064c2af41038106387457a8d6d009a0144034935900423cc44558dbd04623b7467983c9088e05ec3f08ca6813305bc35b853122b62a7404c408380d24d646258d7d00d2013402883df0106184435a810302de)) (q (ReplayFast.packedGroup 6 0xc40318345068e398c7ce8e5104b636c443a8dcb1ab60fa402491391cb6345c3988cc8868f398c21f88750696357469f83471aa10d2e43a8e5b068244e421f8e5104b611541a583571b3636bc676842507d201242f3809f0f26151c7384357a272396c728822b1cc204ec43a8341069610fc1a98cf71a1a0d1c68c435385a606bc04f833d20fa1df43aa82f1256a02f21a5c43f1952332c65f83478bce1eb21a2c0310333398c0cc4341805600a46454093805600a46474031812600c2191c4a10dbe1b944c943198fbe3b02018c03100c6095c62e90df1daa005c78b8455084a0fcc1fa848b090a39fc1738a7b1dc90b9e83582811e4217843008fa484233884448403180c600c40498319042230fc02483e908aa3dfc2128ec705ce47ac04d800d18aa2fcc190d1df0e561eaa173cec700920fa40068c5517e6301c01591df035e1cd2127c6510cf508466338c65187e179c21f87ad18a9064e8ef8497097d04de0c081928063018c18c8137012600c20a8c22b1a7205bc7ff84e704bd00c60188c6480bf3cdc7e991a502a209642ab821122ee2a5c173403198ce015c8c390a504ae463c1d182fb049e08440ff806f062e205c018845d0a3e2fbc6018c171b52148c014805f067a316c30388308063429402b8030862f097435e816f225501be02b8485015e126c01183ed213d00c66038317098e15d4018806f18d10846022821120450c5e303807b062e30d2127c043091a207c0b4811324fe29d47fc41378632095c0498583026e031e022918f00ae0e8c8c390610ff60bec17c8211041a104c48d8b2720e2392c011843b018e4d2a09bc3a305f6319c2f3906104ea1fec21f8583083a083409b87f70ffa1dec3e38d53237a305a04cc5571f360964022918f0746429404c90610422093c70f863e8633024c62e43178d66181c3f383e50a621c8c3938f97220e2232018c5e308aa00c463442ff9f2e192435a839c859716bc3218fc8843313fc3218f0e83f7181c81640e5813e04fc16990d880c7018c0728b9c83970ee411041c5800a43f2072c063038a072c21e80e503f60fa42248e61027605ac6b4821923c639840aa8ce48433398422a80210a0d039610c809308aa0084615843d01ca1eb4612421988aa0b2a0e5c1c500c6072c0fd8e6102d635a489c8e5b1ca208ac2c4821883f744e472d8c9119ba1c346b741cb88aa0b2c04986cb184a11241dd41c580c607ec22a802100ae463c26a8257062600fc72d913906ee4be483087fb1ca201f417d818f0396104c2e985cf0bae10ec0e282ef122639244fe41cb807e3af424d802308d6072a16acd3305b6036c24484911d6a3bac347835e85270e7c07dd0f500ae463c07d41fb84ae07ec111c03f038107ee85281fa8433362464e870d19d107ee0fd8093140630943868bfa83f7095c02181c180ae040e8c790610ff60e7c0c280fba27a482c17c84131d7a07ea072c4550bc617c4177406380c607040728bb308920fa4728825b1f3a21d472d913901f63b5402382e905fd03ee89c84491ca2096c740822b1f3a21d421e810304460a4a072cbb301ca2d34140808d0302130c0bd8455004211241f4843d16f205145ec90070ae61d0c21b90ff0ed20e92072cbb301ca086418b8bdb01f6130c22483bb0a360fa45e5886d10c509e6017825121f903ee22483bb07d210f422a8b751efe051482a802f1fde03ea10cc44907d210f426a845503020c5c13c821909862f345ef8417047e15cc797800b000200247a7427988920eec5e440e597660c640728bab08920c8a072cb4d089210f4072829305aa08fc111c5e704463d3413c429385262f7a072c0e51699057e017922681cb135449d843d068a49941908b9116fa00bc86e851b01ca489c3a587430e922f8c13a8775225e38fc1f286070ade057c15e869d0406223a190c449087a0c841a0434588aa3dfa1a0c2b716d50c861f4836286332ecc1f484d5062e0c6411f833f0d0a0c845d5903d16b2323423f433f83023eb47a892e48633112418c8bab06470eec6d4431988920c6422a8f7f0a36053c0c0843d04ae0c8c5288b91035e437407284c30e861d245f1912f1c7e181c2b784df0d3a16a42a385530a9a1dcc0b18b668647053c0c08449087a0eec182905486431a946cb8b670986146c597431997be0eec39c431796a211241dd8b48856f051426282b68433055c0c083db034e14d435a86070fce0862182c23b21ba38840c942ff96f62e3c6d88e8b16c90ba65bc80b91751040e21e8bdf089a040a094c03f00fa1fec02b8ed510ea04a20e0d0df03810b565bd84c505a9070612b80630381083624d8e7b0c6218d484a41c189aa09148529061049e12543fd817b041a1f3c0e04245a0c2015c8c390a5048a0e8a16ac4d5169e36c45bd893b056f15d411d833d08624bea0e0c1c116c50a5e5b2855517950a4e05c8b7c84fb3e6c5c84279979636a44698b7484471f0473e87bf239a430c5bd41039b622dec0818b8e83832f245908b788167010c77992cf0c8e037a031c4d5016616cc0318199044504a609481c10045088e059806304ae09e4111406b8d3201aa13cc25700c616cc26a83a3214a41843fd82fb049e126c73d86310c6a425404983a305f613542d990a520c2015c127849b08d618d43fd8ebd092a05ec17c8f9b083a41c47da805d0046) (ReplayFast.packedGroup 6 0x2d322e4c4c70565171e74c842c802b005437f429d802a0a721bdc01506f5084e00a82128b6b005498540cb802a032a2d8c01524e516be00a863a83a300540e8459b802a2cb22c8c0152671162600a92788b0b00545554581802a2a9a2b3c0151481158600a8df28abb00546f74555802a290a295c015155914a600a8b108a4b00546d24523802a29b228fc015189d146e00a8c4c8a2700546234511802a3402283c01515e513fe00a8aee89fb00545a344ef802a300226bc01518a112fe00a8cb68977005458944b9802a2c0a257c0151bd912a600a8bc0894300546a54495802a36f2243c0151be9120600a8cb888ff00546bf4477802a3602239c0151af111ae00a8d7a88d30054569445f802a312222ec0151bcd116e00a8de488af005465d4455802a32d2226c01516b9112e00a8bec8893005465e4441802a2a5221fc015192510f600a8cb2886f00545e14435802a37a2219c0151bed10be00a8d04885b005463a4427802a341a20ec0151a11106600a8cd8882f00546814411802a342a206c01516e5101e00a8cf28803005466f43ff802a35f21fbc015177d0fbe00a8ddc87cb00546f843dd802a2c321eac0151b7d0f3e00a8ca6879b00545d643cb802a34f21e4c0151b750ef600a8c38877700546dc43b5802a36da1d8c0151ad90ebe00a8af4874b00546e0438b802a2ef21c4c01517890e0e00a8bba86eb00545cb4373802a34aa1b4c0151a9d0d8e00a8b8686bf00546a34357802a321a1a9c01518290d2e00a8d4c868f00546114345802a312a1a0c01514dd0c663058efc85db4b6c1764313802a396c62443059e323b6c01e8b8e81cb03fc07242e780520d4a15dc3e5204a48c415d4297805a489a122c47d1561089e16984c5013e0dd204ac175090d005622a8015012a0132061c09f027e030c05e417782ee398204ac5bb002900c60798534802b00c404a8014812f0cf409f8228802b025c5a68097002a4d64731913908960ba45e842238d9a20e2106ce1f1e16124a0b2c38d04dd005604b8015006202545a7913916f64d646d88e6317a6396c14b411d85120dda00ac097002a00c422a8021230a088c1068e591cb602041138e6102aa04740b28aa91721059621e8e51045639840aa8031048a2e0c0b28b6a848b0fa49208952844f398c1064223812e00545d94211964e10ea00ac015012e2f6200ac20d002a115401080310512088a106c09726ce00c20ffc955179d07ee246816920ed057e144867904da497c10d88fe82a30114039411d96ee2e9c5c5813d16c1025e04b8030820b46ac7f592e4816f02dc16340f384ba0bfc35a86070e3e1e1204cc16702260b6c4d0408384fe41a2031c33d047a10b200cc01901f500c60418e630132115401080830062018c6c6843f01e604146b883e9089239841309139027635a48e48ce2820b00c422a80990042018c6c6808301e615cc7288e6120c21fec1308e5b227208ac09d827502f635a464b8f0d19c503ce0188455013200841bb80828133020c01f8edb010600c40318d8f1cc2396c9ac91390276325c6b48ce3013e02640dd90a7087e031c6b883e91c85031e01f8072813334bc89c8ce326b235a472d929d192d020e018831280bf4b1c76340318062018c5e88e6300c600c402f8bd104ae020c22a802110223b54929817b002e0154794842507ea0fcc73f848b090a0b9c7728a29149a28b451884411c35020e4fa80630062017c04c8bd108aa095c0418b4d1e522f647bf80c7231a47ac074842510da3e5c0798bc9092e04145ee40c796c615d422083e9001a2de411b8e5c8107115451f8b45176a11047bf8b85046e3ca45ad808317460f6c0b7825d0d7a0c5c0fd82ff226625945dc409997a2115421f809916a22edc2b9823f023a031c7948b66823b15cc21f918d131203a4898833b04ea2f8c20b82270be21f2458c40c796fa2b347c3409988aa2f442c185e71e522ecc5a68099018e46348f5818101d210944368f9701e618344f888e50a1a27a2063c3e908aa3ca406392b90a8e179c18c8b6281330fa42f3843f0b061154017809923d62624074842510da006404d80f3242a18341fa89e913de151c1ff8e70813302645bc40c78ae210fc11f8b6b1cba3c6a04cc251005e0fa42b8843f1cba486c26387431f6e0a8403c87dd0f064a7c08e851116bd020e037814916e20604182406f84224aaa02fc05f00c600c47318bd080bf437c12b8063006202640418b4d0882091402b918f214a0e8c02f81ff05f641843fd806f04ea05ec18b9265018e3e1c3a5873302a21f845be41519fc20032063cb5516a6057c5ac4083969a09142208057214a0e8c0458089018e0bec1f0817b041a2de42099071164e18bc21d8083098205443678b62848b0d040588373103e3b1c0b4824508820d148c7859a868b05a45ef8bcb256e0e8c6a981130a2631e45f043418b06207c02b83a30116022417d8e4b041a104a122c169103e12345148b4f062e154c2a680b31e1e3af423b4099a1be2d2c220834117a609145b087fb02f606045bb87e1046e02645c54341969611041228b61214a1fec3f28b768063018c0188345068e115401083411cb6398c6e58cc907d2012443a8e511ab6096c89c8db10e62345a1a0ce5b1cc644e443a8cc71ca2096c730813b068208ac68a800d06a636b21a3d0df068b))) (q (q (ReplayFast.packedGroup 6 0x2d62ab8fb1063a419c976918f210d00be222809307de02d41b98707005e046c09bc43f01fe11f40a5801082371c1c56c84450086046c2008fad014e13048a2857503b60ec407d906082370dcc0178445098a05142ba823700f21d2c3a6873305423dac8cf83b0816b013408d809106c6113412180b51d55046e222804d01220d8c08d923303023eb426090f10f060a843fd83cc82370d8c072c55f016b1d2c39990f081270fbc0728093016a116a063c46b009a1cb205ac525026e02d428f8561227210740638f11017102d62928137009a02d408d83470e0e10fc23f913901fe11f401485710802031c26283b108a2191208dc525029e110c3528ab30fe238fc08d84fd089a44e423e814d0c2d046e2928ab30fe238fc3f787550fd63914124811b22721364225411b823610b423e86b5001e38b208dc11b1292171a0a7c4810a3644e407c8426816b149472d851b0a460d041a385710bd2053c2778fad09823f7423c85190169053e72d83470a4a2acc6b087ea826f01341498525026e1c1c23f80270636178c2f282ee826f1494026809109522acc2f487eb0636391480840938a4a013409b814f049a054421b834b0a3e158422b80932272110c352814d044e1072126c37708bd05462928151068e0dcc383843f08fe44e4015814d08861a94113840082a301341bb85250a360d4c27e844b156603fc23e87ef0eaa18520a7c04d0e6a053c1a5824d08ad053e03a82130b620a34292844500f21d2c75f814f15660dcc126843e829f120412684a0826f149409b8e5b0a360d4c28f845f068e1b4c55941378a4a01341468293009a1cd4026813709520d8c1ba85e9005e0c6a09bc445029e009c03c874b1d7e024423f831b2062178c17740e58a4a01341f780e51cb204dc28f845f09fa0d1c21a844b042603fc23e80290aea09dc1178151077a1c9c3d591de8e4f1d4c3bd8763017d10d60268557225201040394137809a1cd40268137052710dc123c09108ed04de292804d026e0a4c1ba844d048e4aba149cf9b08f2009c222814f012210fc103c0ff002104de2228525029e013409b8207079a0fa42288f9b08f215d47fb4207809a0dd42928003081a0414830400384ee11148198003244d04de2928027088a053c7cd8479047601e43a48e3f1ecd0396292804d07de039421b8477086a024428f91391cb6107422b8103813e3e644a440e58a4a0fbc09b829302061494026872708be11ac1c583bb2272396c103841b0092105c07284548e4f040c292804d09c61c9c27e8375089a44e407c840c8e4f14940158727227239442c8822b0e6e101c21684010836012407f82070ef243c239bc575067a224426282290efa1ec43aa894923be0f3a393c34708960ef410380ff08fa1c0c77d861489c7396c1a241038a4a040c149c35f06a60dcc89c8e5b083203e41ab41038a4a013408184fd2272396c206929d0899040e02b85250526138c96e803f0205138e0d7823500560d1c225820721e20b4c8b542938a4a08d402b804d1cb6010c291834704d2032c10d8277052623ba0e8c05720c21fec98a8e7b264d04de292804d03a21cd411d84e3088a1d2c037873321e204dc20041d1809a1c9a059c4071f5a029c0a984c103a23d04059473588d61cb6048838a8e4f0dcc04883628e4b114c05c471f8ae6403238ec5732091041e0838c2880c7018c05c471b8e1a0ffa38acb7f0d422dba055c4cd01551c4e2238f868e2317ec2bb8af91d3a3e92340cfab0f1e1a02069ce5f01a514de131928088e344cc72490a085db0bb485843079ca24d641158e350a4903ae73d8471093614dc17d830701d5089e23e822689b311f426c470d8bc617cc17747098c46490a383c04d06e91bfe3eb8ebf239d042676f81088dfb390428445cb82ce41fa249c6c302b5102e2368f6885db06f4481841f22ca196c01f849305da11b42e5840a8df325ac42984b112dd1bd623683648de30c7c6da46eda04210ea1b2d05b06ca124a375d2db0419172e2e5843a8dcb0dfc99646e3867a14920bfd2db02fd1b2e26a8445002a146a363c4431c4d0bb620f90a305da0fd235bcfc305d6197c85042459e8a3c1a088c2590221077e0ef82448d231f441cc869d09b90aa60b582a8839f1a4435f86570caa073a356c47d0d5900d62f18ea300691ad60a6868c8d5b110c55986a5262103069ac85248143028406040ab815647ca354c3571292106205ac4430169097e1eb825e80d3359403441db87d2076a34cc10b1ead1a360149026848b110c12242b7888a0ada345c44f24590a460a18290806b0a2401a468988724b8a343c82700410c0617c83008d031d5c01045c58b8a008233fca53004117ee2fd8020858b391416241c3809a070a331c48b149d19762278f2e86c311bc1b046518aea162a325d1331c9241e2324c79b0899191e1a8844c857714cc30582ba80230f443e787d300223fba322c4430d4a053427087cf0fa61cbc008c755002202fa321c55309223bca320c72512121c9a31fd2f70f9d18ee5e8841b1b9118e62b8858a8907120c0324635892e1ebc3dd90e08c2f49f420644e3888a439a126c525049a4aba26ec4e30852137230ac213206e1492306d27116d117f634e91ca81c700bc07145f18eaa447a129c25321f9179e3c885d582b604546da45d38a5a4a0a2e8cc3f0836) (ReplayFast.packedGroup 6 0x5440078021095208fc1c5800f04261fec0bd8057004212a42aa8567030a061c0c0840d2466418497c8f1704ea08940f48524844b044c02181670752029485482d484270e0c1e68519089e0084254844307d2130c80287dd0d1605ec80387eb10220dd43868e250a8e44a20e2c76b0ed21ccc3a481c520f9081e43f86dd10f907ae97e8a0e83a314845eb41c1883e38620dfc5210343125c80086a682fb2f442d990b7001d053e23089ec826f08cc60f411b90020d52088c09f0e55042634f85ee82071f3c3f5854b11aa28ca070c5ed234503662b880e0814b036406d80a5246d03ce30882ee81c3179479140c78cce19a420285068173111c11f871e816f1e8445b40a1809a10da049c5e9173901be13282bd1ad1003e007845a80630604994833f02a60f6c05b81a08023131c0ed400f802244e41f7800f0022396c0cc8f9d0b764d6443a8e510a4a1644115803108861a94037840d083a16042c2842d080e106407f847d07d2012416980a080df1314037847d013e2bb4270406f88ae201c1e740318952109c2408495094201241834011801e0fbc2dd806f00621b2c05c83db0126429492e80fd0022146c28f84fd0c720ef2008c0e1018e00441a885608023052c23e80270021024e36585bb0126112c27e84ef0b36256a049c5bb0126038632384a88127026404980c708fa0f4420787d30b86101a063c457090218e41e74093804e02643fd817b012611f407f92af002208fc2b040938132115c240842d0ae2114c084403181720f6c049818102ae00c2049c06f0b76024c22584fd09de166c262809f12921d4470987a9024605ec3fd91df0779024e04c85bb012502660a581450859024e22280c702f61fec64f8099089a10dc1e6847d0aea024a04cc4450132115c96883d4813315d401384450b1602641e740c7888a031c2268437081a0f442ba84531f01031e2618445018e115c070841c818f15d4013844508a602640138445085a3b7c3a187510f9e01e47b3823708f23e6c35440b980de16ec292821301724294063844b09fa0ef4077c0ff083618d48ef40c78b7608ec06392af0899031e22290a5004e01e43a187a923be4abc1e740b980de084c29285bb0172112c27e810309dd02e605c8c9f0476031c9578456818f08ec15b92af085902e622285bb20c209d40638027017203ba063c44d052e103205cc445004e031c216809988fa081a037c28904ae16ec03786cb01720f6c04c90a503020b1c1a1932922d212ec29485550c720eba04cc06f01721b2c14482570b760264079851b0a3e13f42b8814e81e7059c1ed80b10b76327c07984370ac24c3c1ea40f3898603cc2549233079a15c411f8519092e0fa47db82a102421eac3ee8783000a000420285c10a1d03ce088857102360514079411b822215c4261858b080e04442b88027051214642c584ff0a0e08fc09090ff158a004c411882510421d2c3a1847b0a6a09543ba87331e7e3b7c36d83cb044a0c540be81eb037d044632884948133015c1d187fb20c2026412040b9867e0dec29286cb0172146c28f872509dd02e629285bb017210dc20680c788a60ada05cc027018e327c088856101721072088c575056e03ce2c58406818f130c8308275018e03be913841c818f114c28c82b7084e02ce37e825280df190c03783db02ce0d14063825d02ce0f6c2dd80f305fe02cc6f58535071210dc9198fc48167111412e816707b60a2412b80f305fe37ac29a927521160e8c33e80ef0166051420e8651080d02ce45888bd092e0e92037c33f0a4a0dec03784ef067a131428f85750b7613f41a0828904ae114c28c80b3077a0acc8ef84d70f62181c1148111016902ce26280570ff641840e8817b08760494593876508261f748fe406f8a4a16ec22280b3086e1554206806f06c6096496c40b3804e11141bd8525047601e43a180b323ae1072059c4450a4a08ec03c874d09860a842ba84450a4a08ec03c87491c7e1d2c399845318360adc00980b3233e0892063c181006300c40d340b5847608d41a9409387d23fda01ac4971179003e049800f018e4d6422f400f81260fbc0078035011e046c05a804d26b213f205ad3590a3e15c422180b5214a04da05ac44b088613bc26289490ea2384c97b80b508b1046e08d804d02a3396c27e411b8236396c28f411b811e110c2b8811b029f396c09bc58b0779046e02190eb0381023e9ac851a806b003c049804d07de00d404784a906ea113412592ae811f11140138091026e11da01ac04d0086053c085811b0aaa159c047804d02360dd40b392330069046e123814f0216010c0488ad908d2046c047c18102ba029c16383430226023a08dc09108fe08fc013811b080100d601a861105de1b6c29385351185053e021844500ea01340a784a906c60dd421b8567049605440c08fad058e0d0c260845304da254c13b83e9105203ec1e64151888a48cc072414f848e009c222809106e611fc1288571023610040c08fad0ff613040ed83b0823715c422284c5028a43f43a192f707621fec0bd84531dbd00be222903a801f024c007802e816b05ec040c7fb077900be0408344801f0134149844501260fbc017800f0e0e009c09b84690639003e131804d016a155c7cd804508f20244226814b005a15d413b82311d561d2c3a387330eaa089400781ad234d)) (q (ReplayFast.packedGroup 6 0x122c242828d1f7606dc483427d84fa0ebc58e80f725be0efc2d9817d07164bf4831852f0c122e649388d94877f0efc5cd8ba10bf6418a1d7c27d09aa0ebc1df8ba106e70dcc71b43bf8b8a2f6a1d7c4530b6609f458e83a125fa03dc1c583af077e3e6c2ba847907cd0efe11b800c875f4b7c5e48497173a16cc180825d0c1215b44bd89810b7225f21c5c0f7176509f6144838b075e0efc16a84c3163a0e8421d8445246615bc906827d08a603941e08f9b08f22ecc1f3d233088a0fa48978ff70f9e2f3c5ba851d005d0f065c98a79170909f6919844516fa2edc5e683e9089e486c7fb874308f2157c13e43bf8a5e3ab21d7c38b163a0ebc85892df17b62f745d98bc90bda1b340f5c49703d50ebe1c583a1163a4bf426080f725be2f6c5ee8bb31792114c36684970a42143c93787dd08c214bc3a28fb102fa003422292330abd0e861268b4c871738dc2fd906306e74c54163c5fb163a3c5c85882c686c714b4158846686170c2c0298eb286a33ee428741038986110c97b810285ff09bc776426581220ec20ebcdb504de3b6c7048dd51c1e161c690412d867a0992014c02901fe120a08fcf01008a41ac7d28f17023e471453d92f8823f087c08f82810c06075a086c3eb00a6007c022805b01620434860811906660792086c0b107d60114780906b1e2e016c17f84610c0604342368307035606a4276812d1c3e134a183c01f14760f9c10f8eed070a3f6217fc0b107d6007c780864b008a41ac7d2841f1e2e016c233906325b6387c25e856b2606177c2bb8281211e0bfc0ad8a3b23ee087c0f242ff9e0231a2086c3eb08f2007c0228f01083e119c0de8ee702f60604603810d027606ac51d92f9150e29ac2908f4a821b027c34687511c263f8a05fc10d069e02fc73180b6817f3c9412b8f6d017d043679290630a5e095c1158f6d0cf20bfc6158a63021a04da17fc22b1eda19e479290630a5e095c11f8d6b15be04360b782b125f241ac1eb825f05b20d3435783a0817f14bc05f8eb920d63e946ca906305fe298c56f810d231e2b3a17fd06b02de4be41eb825f01da46644b2410da0c6178c0b7852f216e0432158c16f0a5e183c52f8a8f07be132c0768a90817f05bc29790630346061c05f84cb069a183c52f90ee817f418c547860e816f095c79280b7017e35a20d1d32b011a42ac0d34111889e114c6bb40bf84da08ac05f40ed82de1c640d58e4d21f23d1a05fc16f0a5e418c79b80bf12421c640d540bf8a5e42dc946816f20c6178c61492df017e111c0868cdd159e201464887e102f6068c07691f2821b111c2b983e9089e412c24682b1004e04346708c95098e0442158c44716da2d5c263802d02231f7c090410d888e477c00887ab18de1d1438940bf95be35d46738d87173e201424b802723be326c3d587df013e03fc3a980bf117a12cc46040b78a5e118c20a90630bc63c948b39103054e0ac497e808b011a418400e8017008e061c54082ff060e05bc12a8ed7021a0e447ea8351016e04446ff40b7995a375c6ec87df0d9a02da088c3e90d4e1eac667800d022234721a8c3911faa1a7411583631ce61fac3fa87a90e9a1c4c3538351196104360b7852f212204343e5436384561a741c88e731faa1fd43a6871319810d460b7852112aa22c434e83910fbe39cc7ea87eb0f521a9c655430784e236d46d48f370a4229144aa42ff8b76319c6348c07169a0b0662a85c9187d093612680211cc6003a0b8d18f02e1093689c824d2142394401f807d1cb60b042cc843b09da11b470f82fe858300fc03e8e51049a428472d82c11cb201bc7ce84670b5215dc58e819d22664bf40ad800d1a42365409e8cd28583167c2d284f70dea10ea0dbc01f036e3aca126ce5b0499068622781a0849b39442ce843b0b4603dc1268af91d3a3bf4774424d9cb201bc1a786b71ca2168c232846707d600fc03e85a70aa603dc7ce824d043644e498b8b1d033a19ec97e92df02b636545ee925f05820a7c48c8e0280df00fc8a18525049a01bc58e8db4849b00fc76e87810d0e108c126406f8db61494728803f00fa39647ce821b166e0c1c03785fb0b3216942d192fd087642843c984ed226611846d58daf0a32235a037c5251cb200fc7ce8b3704361b6c906807d1ad2119c0ce806f25be11c41a388a502b60a7c3478ae7123236a21a3c3c11f490c1e7ce8d690b6639641834343a0a21b641e0808c86630c74030820711010c764a289410dba250a18ac8d7066218b2183c00d00ce36ca17fd13909a50b560be8bd4858f15ac34442978d1e1c8434a92fe836706cc7594293846208fc23f428d8cb61e3211dd18f075d08be11d822f068d09962b98653098a4c1a129c21b110909462c1870c80cf114c2f68066809b16ec0264233868e08cc28d424d809616ec1df8ef900d9091e123885712fe12dc4b84247848e21542588976848f129c252885c848725e44b984a7094a2164726898484831a6c88a422784de142a112c9cd13a2129425389d7221e2182109c5f7004212bc2f983fe83d34b2404a826c82d716cc007415187720232031c063095204a6010800e80c705441c5806309fa191c1c14063889a3984031816b0a49018e03184d90705018e730813b08861f5c3e78ebf0e66384c2b98063225e10341e68e610b061fec094812d06ea1c34842843a82a3) (ReplayFast.packedGroup 6 0x151c36387eb0fea1d3412790fc821315c4223855f0e8644bc5d940ab823a42ca031c52d1e5900662638b788017036400d81090462018c0dd801907f60fa400584a9086e09441c18447049615c48928497091a113472e840d231a06047cb80ab0a62184c94880e681570564055400b8376006c005844717b1002e0848bdb00362f641508bc9037608c41258063091a002c0c18b628017105400c82310e961d0c39987a90d4e002c3f641838376018c7928f86803300641e680631e4a2dc4263906300362ed40848bb70ae206ec118824b0bd2111c23c80d9091a2d6c158802d0fbe3e1c7548ba31c221d1c1ae85f0803306ec03182310212036400d82d50ace12a421b82510706015c223824b0ae2123422682ed05de1b6c366852119fe4bf450a8525107213940458e5d081a47ac0c1801885db036400d81090c210b5620f82a195c6018a127c443000e4772031c1bb02120b540319233049e0364120424f85aa48cc09d80d90d0a420c0c0801d00aa43b2031c01b17b208c4125824f0ae2042416a844500c611e415080790e861d2471f84c3225e3d9c26d836d22810a86127810905aa111400280070ae208c426184530f661ccc3f6424f82122f6a120d2e52106060455c423181b22e72084c0d9173a06ec0f5801b0212018c2aa856709523c9497c8447081a0bec312848d0c6e131c226920f23e504267808bc917ba006c08485f317b1042607b81bb0462418c00d8bd917662f4422383e9089e130c084423181ee44940dd81eb003606f42908bd91766111c1f4844f092e08c45e884c3052508c652481bb1e4a14bc2468637155e2d8a0f5c0d9003608fc1188b9e82fb08ac2478678823b392c48740d9803603645ec41038eda0a8206cc0d900c603dc08180d900c6072c5ed4103976603640be84c3088615c43b887dd020610545e485190d163f9c32e410381b2018c0be84650206182c5ee40d9807a2d34176828103d604741828573055a0a9c88d82750bc608fc12780d9088e178c743911d22662a04958850109f24cf400b80250276130412080891c220e6408a817b0e2a1b3c5ac424f85da0a040f5801b023a0c1415682a70bc648ec127911b04ea036611f8bdd01b225943fb869d15110c16176828117b50bb64c490610116014c1768305023a180c0f592fd0a5e127c5ee8bc924e22eca182c11d0c062f6a176c11d0bc600f427e840d079a111c26383e9089e0bb421b823f102205ec05c86cf0c910bb622783e9098e00f427e844703d6039c2b886cd25ee1dc43f587dd206214940b783db05da05ec0d3851706a2125c1c142ed8a2a0e0a0f5d16707ed04761fb916701ee4b7c08e8bb317b62f7436685e503d62f2208ec46701ee0a2412b830122ce0a0476a866f011a005c08e42e980d60d320e5c281011a437c3018f01203a072c2ee425b86b61f9a0e8d12f1745006e00d83f6837700f45a641998d1e38e20a8c37507d248345ca40f98442062c0a8403d86e6398c0dd82d51ca200f412d9139033203e201ec03d173906ee73180631ca208ac01e81bb0bc6180c2ff920d172a2e6c6ca84430ae61a7c98941bb807a2e747318063007e119c03e81911021047689686251cfe0fe201ec24d007a398c031403d8376396c01e8f01023a2d945e58b8f060a2f8489c8261264a395c5e9851916f636c409d822b08fa475c35187cf09b9047601e8f01023a4134992826102aa2f2498b86c505d22ddc5eb81d1174e0cf435083c7138e06744e042e9823a413401e8261264a055472d82ed01f32ecc22782e8807b0a241bb91391cb6098482693251cae00f45e482d5027608ac26180f908860e245d58b59174618fc1e8438989860e245a986ad16f90e261c48587176d0e262f4812c81f32d946d88b7b01f22f7a1b9c24d17b106ee12681bb02390d960b7825e85271a7c38e4233865a267c08a40998b361f7c04c845483cf0a4c11941e383ce078a1a4c6db0426014447f428d80ea111400a845c80e711144ad403d807a21d403941ff8fbe43fa0e5c30120d6180c140857f0afa1b542b585de826710e48418181003a023409c83b9250d039e02683888187387c78940bb867a052401682771d3202ec913401b8036420c0c0801d011a030c099813902ae072a061cb1d01ee006c7929083002e07fc1d080c31492133c13e83f9148e039a061cf2505aa0604046908300aa007458e860901862ea48a2828684fb10e40c0808d1e4a119437a83eb25ca16ac7d585a883ff17ec2bb8e370e22411426783f90b520d9434092e48037006c1b9801b01ee2c7413e83a105aa2ea406184670a2e07fc5ee84c30f0e1f3c3dc8bdb08a61b342878497176507fe2228bcf175e2f343c383e91fde1f3a061c5e30c1207fc5e78bcd0f0e147440d80c283ff178c5ee85190f0e1f5c3ed8bdb01871b343828b9c803703dc96f8b1d04fa418c29785fb25fa292400d8ba5174636d49388baa80372c7483185fb25fa0e8407b8a690c1206f42f1852f25be09f40db8f9b03fe10e426584c91ff20fe400b801b0112022c48382751e1e3e4c061921f16be2d6c3068b6683ff165c27c40c382f6187c35c83490a0213e48b7818f031a130411581ff01860b4c5c98521171107fe44691090cee07fa061c0c316fe14845ba40c3805a3abc367876b0ece10ac3fe875501862f3c7918bcc836f)))) (q (q (q (ReplayFast.packedGroup 6 0x331a098c86713e612c44f5412f81ca013c36b80f91e4a040c0c09083003a14841f0812302321344230808d054e005c194819b026223cc8ca908f07e5048e0c0810903521b147268954820703dc07c81bd1e4a040a090c0570ad2104a08ec6cd0836125c0a792708237014c0c4808881f30a2412b81810112007400b846701f2046c88c86c8823703e40c0808d0112119c00f8017003a0c043fd856d01ca1b5c02783f92266046421c84d10a8a423c08d813125ca055c0ce819b041a12f432f82b906720a8c2ea411b8302022423380f9002e03943fd83f9009e007408c84d1211e44cc47983db0026040e59c80310205046609c806b250d03e602781810112007407c8e4908ce039436b84650876457426883eb2272046409892e502ae0674362801316723f747e182710bcd04660c08089009e007407c915d0ff610ec72480e511e60f6c08c86290c4200c454f811a8233013c0c08089003a03e421d80e511e6457408c8031001618742ad411983020224027801d01f2457421d80e511e60f6c92e84cf1c92014c3fd85bb02320bf40cc811b8026040e02785bb0002036407dce0919a603bc6ea40f9887214ec8ab813881db0c8c482806110bd013e0c0804e81d716742cf8660809f039471986090512022400e8017009e03e4098813904ae2c7426884cd087219340ce827d07f23fec74680131671013e12e808900a603943048301009e186473c80ec809f182412e804f0b5a15ec099404f8c1202242dd825d003a0c0402780eb057d013e1c0804e81db04cc70b40eb9ee24972072c27f0316023206fc02706f103666ff8df90512095c0c080d91022380206cc5bb000244e48528c5516363714013803107d211442618cc1029602ca05fc02707de36146e283e908a2306c6fc8f250a5e343c71984c7028637fc059c447024102ae2ab821a8137119c15582af21ad024e04682a30671018e15f80411d360e5a020c11b1b5100f6251884c806b0ba41cc402d9ad604dc99f401b9022003a00cc4971269004e7d2815a8017059c1ed825505c24a048cb82bb039d000e048800181b2004c00080030009001e1cf83ac800b0904179818102a6152497c4003800206ec0038445002607ac1fb80d9003619c4313866d149a463c51c8573147e44bc3f58f6114aa14cc0c092e502a6069c372850a800306ec003844503d60fdc06c801b2466130c0008a4d231e28e42b98a3f07d2113c89781210f7a1fac00287831ec238b452a8f0114a100060dd8007246611140f583f701b2006c01e801904de00045cf8a4b16f636c419e8003042e2f7c5f085ff0d2e257c97c83e312b9000600c8007098606ec222801303d60fdc00585731de648e402183f31792151c20a802d000200d435285930fe238fc28c8508806b06ec00384450cba2e8a016c5730376001c919844503d601e401681d10e8500b60dd8007088a07ac91980790e963afc26183f70ca602cc2f18eee8033001c26181bb24661114009800b01b2059c00c804105c2073406f80db003a026c1678113073e022404592f91df21a640bd819501f6151c0168063179a2edc28c803480c709d40dd800724660364229806301560542031c007098606ec919844503d603643f9900b16d900b600d8b7b17be2ed408181228033004c0b381bb000e111400580d9003600645cf8a4b171e03945ef906b25f23c5c02181130149006601e80d9003609b4009816707ee06ec0f5800b003209e491c8b8925be43cc5c240198ae606ec009816707ee001c222800b0e961d0c399912f003246f491c8b84803306ec0f5803d01b2006c136827520c22e541478252800f001c5e84013800e2f445b181bb03d64abc5e44007805a006400985730376111c00383f703d6002c06c801b007a14bc8318f0120d64a3496f85e316d23e945af8b5b02ca0fa4227813b2095004e04983f701b2006c05f800b07ee14bc90f869d037600b422390630bc6473c3f58e450ae6024c0ba84fb0982018c003906b1f4a3c9417481bd20823c5c0f580d9007a3bcc91c8e7f0bc209d47b59003002606b439780eb03d2113c51f40eb9e2e036412f92f9043e433451a409387ee002c00d80071e2e186c297906320d605a490f81bd14ea1b0430e8659025d00b6003801907ee002c06c801b149629345b2861b1e2e14bc8358169005a487c27d881d223a2f2c0758676805b002c1fb801b00322d940ba8a4d1496001c297906325f213ec076854902262f2c73d8676800f00b406c8bdb012615cc0dd844700320fdc0f5800b00362e745b1827708a609042979063056205a45bc8ba92096001c913402d80362f6200cc11d07ee06ec0f580d9003600f4792906302b2060c0bd801916f62f7c15880bb1b6100660dd87df005a07ac22390fd0e86384c00c8eaf16fa114c13b87968307418c297808d2656068c9848ea702de089a0acc1bb03d6036400d8b9f0ae62e840a88b6d088e397208ec3f700364a3496f811d20d63e940dd8f250fbe418c571852f03d6002c06c803d02b208c40b28bcb03060db2118c1bb03d6006c5f08bb90307111c389857315990596290824304de03b40b787cb02ca22c20acc3f720c6178c2978f25037607ac005801b16e22dec5bf83e9089e15cc2238cff209605bc5b7411d8c360fda084c181074d02ae12583f7001602ac084800d20f2) (ReplayFast.packedGroup 6 0x37340398cae816f00542238573001616ec000858b00223462059c1cb1c01026e07b81cb01060a2412b8301013a16ec0008015004e002c297809b016e371c6898b1f07d2131c15c844f012e33143ef80b2816f026c07b81cb1ba602740e5809b016e130400a80bf888e16ec1c78000816f03dc00a84470b76000421d856f1ba600440058d1e8137026c005808305d214bc0e5831925fa03dc04e801500ea0a2467c8dc51baa08fc29086cd1392261c19e80b68137002c04182e90a5e03dc0e5828904ae0c0404e801500ea16ec000809b163602fc15c8da9016e0d9204dc5bb000215c400a844703b60c6407b800b098e026c69040c7802a027422385bb000215cc008409d813a03dc04e805700160fbc21380c70ac2131c2ba811b090e148436681031e79046e1448257013a0e8c063800f0a62046c04b84808237031c2b0809d0aea1fec0bd8057011609d40058427098e003c1f780150b7600043ef809f1d5e1d9c3aa868d08f23d1c6d885891e19031e86f809d9bfe027426380150b76000414480c70396095c294849523be1eac3b2877b20d6204478b817b1d5e100c14884810a2e149440e9274818f383406384ae8233011495e40c79ba216ec000809d098e0acc18c8e0e813b002c68e409ba2ce1484366849725be4bf42978a04812f05a4845409382860cf40e2812480ff15d42dd8001002a009c005842708a608fc87f80b30e961ccc7ae40538986131c20b4031802a002c8c54015802a072c02980150016027472d824d018e020c154831905d236c4362803107c2025c0498329063e066c0c6807f08cd024e01883e1002a027418c82a910ea396c049809b08e21adc19c40938062027400a83e106320aa443a8e5b1cc2394423886b70322024a04bcdb118fa053409f8d168063020c1448257018e025c04e824d1cb6014c18085bb00020e8c94b8030818f0054486809d80a6027463240c18ce63a4c9a988cc813b0054719852f002a386420a8e330a2e182404b8301001616ec00082890182027412b8c431506302c630886b01de01242628b1d01060ae40bd8bf7034231b41f08643256245a49528f548183070400a409d812e30fc00a800b0b76000404e8c05098e0acc18c8c62813b16ec00a8001013a10a4159831918d1027600a8e19082a16ec8918000812f315412680531c0a315472d805310ea002c6aa8d1119864a741548db080a7005418c809700a6072c07b800b0b76000463382c1180d025e00a8c6900a7160c041828904ae0c0472d8875121a0aa418c803f1cc2394423886b700a6025c15382a3054a119c0cd83390572187431484bd25ad025e18c8301011a063c0c8818d01360ce492c405386320aa448686c51cb6020c14482570602025c045808d00a6063c0c8818d01360ce415c862b097a420458d4097854e0a94009408f8c4e18a431584d3212900561a2814b0236398c00a8097011e149200ac14b068a398c00a85e30016027420c835f0232030204ec3451cc6005404e80c68233051c09c40c78bc6002c7308e5126b204ec11582a70a4a41841dd812d080d02761a28e6302d60272051c4430525027600a8345047216ec000814b0bc602740518e6126b2398c72d813b0a4a04e409140a3801610743008410813b113c00a83450b76000402483e90bc6046c00586db013a151c05180c70f9e3984731811902762ccc20b41199cc24d647318e5b027614943988118818f08e40d785730b7600041448e450f523dac83e83ab05ae07b40d8859504f5028e20a8792813b113c0d785bb000201241f483fb0056002c144814f0fd61fbc3d4872905e2031c94c820504120b14051809d1cb610b20a7c2390b1a1a84060414b90ea0d1209cc23d0259005600a8875001610bc08d8015007e3b6c8678525012e16ec0008e611ca2396c09d822b024604de26181318d4a110c2b9833d04521fd43ec859306061382091c35f05ce115204bc00b0b76000421384a108ba08d42188a671cb6120200ac123077a144c2dd800123be1eac227800b09de131c1f4811b0a36401400a80971e52112a04bc11b0a3615cc09183bd0a2616ec00091df0f621d043d5800b09de131c02483e9013e1c0c395820306a648a4292823d012d048e08d851b001613bc1a0828904ae437c3fd90610602147c0bd8ec504ea15c41f084c7001e144c091812f09ae190419b833500f606ac8128525027605a41158f0d089504be2b880570d9a17942908f3c824715c402b85170a62135c36685e51e79046e126834480371b643498e2e80173c94005818100350466240844916661152081d22b095d01fe044808d002e0a9c03f40f981ee3712005c319001503968ef84c31ec503663498342815b20fc41e84a51085013e28c84c301bd00c654d8311165203bc57f400b80160a040c0808c8017013c79280d91e4a03e407286d7009e040c018861d0c4e1afc0c0808d055a19ac1538965227218ac30e81bd009e14844aa8461015a0cfc005928514f502b684180170e2d00c607280310c6202b426792928063046c18080f9037a039418880f725be040c79286d7009e16ec29091392106060401883e1003a005c04682a70246118408c84d1025e497436281311c920fd2098c00112ca04dc09c81310836091444441398d461a7c6d84137800218ec09b886510d21434422413781fe)) (q (ReplayFast.packedGroup 6 0x5403187df0162182403a8179008201fc0608e531d0e19341398dac80ff004400d80850632018c2e2800b1b6a357c68d929d1c15010600580630162005403a8179010a006c008808305d20c6414482570fbe0c0471985bb00021a3c7bb8e9f223a3a3474486c30dda0fe430e80eb002e0ae404483e1032a01fc02040858036004418c828904ae018c05886091f361f9c042912680c70a2412b809300360044304906301060c04719806307c20f6c0cf819d032e0ae404680890c3a09d400e801705ca035c04e40638512095c04980110036171418c92fd0c12418c04183010b76018c10e868305720afc30e86271672097424940638126025c00d8301002216ec005808305d20c6417e809b1ee2393c193806304ba0e5c1cc813b02ce1a740548015088a006c0088e330a2e16ec00084c301be137c3e787a9015a477c11b8c84815b005411b8c888153006c008860920c6331a031c28904ae004405485790af6018c75a80ac80c7006c005801101060ba418c860920c6024c00a80750b7600040bc8c83121602cc139869d2642018c0278ca08153006c00883190c12418c005843b262a02a4056849d0167006c008860920c6002c00a8075121605e404182e90632004c37840ad80360044719804301b603740c88d9e8153006c008843b0c12386405686f481370bf414482570022006c70c83190c12418c00582bd221609d404d843b0c9a4c5404e80a9015b0fac4788eb4813b16ec0008015004e002c6638c7b013a328a054c0110036182415e827522160afc18c9063010600540058ef30b4e004c6da80a908a6382415b8d208153006c00883190c12418c2e285bb00020054013800b1c16349404ec445244d026e00d80110c120afc14482570af215ec2ce8e3b0022006c005808305d20c643049063002a01d40bc890b01363a1c1398ca28137006c0088609057e167c18c80830026334a04bc0f70035024e008801b0512095c3048e331f361f9c12d868f010a0c647bb408580360044719860904b63e6c005825903ba0ba4180861905720f6c29b84bc80f71b7c103401b813600442e2800f00f6463c02b8093010a0fbc1448257002a002c1d19187011e41843fd82fb07c2006c174809724da0274209891b164e41c4011843b0c420fb433d83170a4a0bac0a180a9063e0a742d284e700ef01dc1f240a989d2063433b409d80221714007828904ae01ec1d183e100ae461c00d926d00160ba417d87fb20c2026c8c78093010a0fbc00a8e7b1f1a126c21d83170c4614942c482eb0cf6050c139818d218a0ce415181c8813701ec8c780110b8a003c144825700bd01ee04984c7010a00442e2800f07de005400585bb0002109404d834b07963b1c8ef82b306ae1eac1b487df0eca181c723807b0dc5026e2dd8425002217140078ec701260fbc2dd8001097e0f2404f83e900920c82049c00b085d023e84f805d20c21fec73d8210810b00442e2800f0512095c2dd8f7f1f3646942ab8f3704b2015c0b884eb059501fe07f80ac8023027400a823f00fe0214049808f01360f3c04f801107de16ec00080ff002a002c3ef83d5001e131c04e8447004e1c4c754874b0e8e0cec75f87550d1a02f423c82d102320f2c071852507b605bc7a3839b0bfa0e9204dc08f010a0044962800e812702141f780c700fd0046047807f098e0a240428257002a027422385bb00023b54408801d002e05ec2b9823f01261f8429280a9002212e404d843c815308ec1e7809ba5f2044c2e5408f8ff605ec042807f002a0274223808f047e1f8425f409780ae4d2c75e86ba811f021486f800f07de0c0402b91870512095c1d1918f013a005403a8043022607ec0b4848d103e4b3c11f8c79014a392475e8271048d01fe042800b0136101c04785110512095c04e801521be0e8c830800f083a09d4097807f08221f7c29880970859026e04780850016144400a80bf0139023e00580850b7600042888053011e101c8ef87ab0e8a002c042809d002a16ec00080271e5207fc216408fa1be130421d828904ae0e8c18082fb0a7e0482042c0830512095c180831901664ac404782b9103a0bec1f08085041647e2042c00b01060a2412b80b3011e0c0440e82e905720f8418c92b10136072c97e8085003a02a404580b71de6124406780cd153e0ce41cd82a30556175205bc93725464952042c09b0602002c14482570166023c041881d261a0ba415c83e105f60c64958804303964bf404e801500ea16ec00085cb00461b1411f827112ca229c6da8233022a16fc15a82bf01aa02141f984610351023e04d81cb0016023a059c0b30236026c0e5831925fa03dc00a809d088e002c2dd8001016e15c409281030b16048a081c00b002a01d42fc8dcf020632c2092c5e50ae2145c07b92df002a111c03a800b0b76000436680f90d6237242618b331e7a1f5c3e780171d7e3fb42a588390a8e3ada07cc6cd023a2b92059c09b0632027400a80750016199407c80b28237026c18c80f70396027400a8075001602dc08d866501f303e46fc8571002a111c89787cf1666380a08dc5710632005422392fd25be002c2dd80010236372493881238022346a08dc01500ea002c2dd80010b161ac465581038b76000400a858b001601cc67c40b7813603dc0e5809d002a01d400585bb00020f1405980b719fa) (ReplayFast.packedGroup 6 0xac4375408380120dda01dc00900aa00a48a5800700620bdc143808d08ce183c1ec803b05b609b4041870f006b04ac01a408380120b6c1ec821b02260ce2018c009008e119c30781bd15320c441d9801f003a3b140b381a6803f0ecc049401d8012297c32b86ea800f002401484670c1e06f40229079003a007c0238031153201f41708083000e01547768311070a0e44049d1b10e420f0c046408386c211bc2e980ae80fb00240f28fd9036500c600482f905b23f64759401f8012007483c804508c600a4233841f14d206f400f8047006201f4137807f97ca3bb4759403180620e7c4018fd8808f0024185403186220154995820101e241ba00fc009003a41e4022802908c6119c307841f14d206f417c8eb3003e3f64776837100fe197c1378e6107261c8406c843b23a2102a00ec00920f2011401484670c1e452c7718a270f3e07cc4cf821f065a0074018906d04de0a5c0048e6120f200a4233860f15960d0c3904031801207cc0148eb2803b00243cf8a2708ce183c17c832d064e0ccc759801d20da00241b181ab0b960e5470f8788805300248a580010062011c231906b1e02119c78b867f1f4a06f4041821b1c9e3b8c07a8e5f133e087c022907910f20cb40c081ab01e218dc17480930b96387c789843b0b9a022c8368af7004a00a46ca409380120cb4515826f004a08cc6da4083801200c423381bd0cfe011c041804520f2024c97c809715d218f413782ff05ba0c947d99083242e06ac331817881270024041914b00020c3c17e809301222b6a04bc083008a3c04018864b20f2119c0de867f20d64be416c83d703ca3f640849211036a022404582e9031a198c2e6839b0e121bb2049c0472296047a041c009006219fc0238679001200c407b92df1e0241ac7d2867f008e452c0008083256244247268e53223a06a40c082e904da04544b383990036024481440838012452c01880471e0203dc96f8467037a19fc000800b012e024c041826d1309020e004906b1f4a19fc041806124be35cc56d849725f221c4161809b865e2742041c93111ae24fc47c8a2b0dd2020a049c0090125025e00480010a42024e6ca8085812231a2041c38d1239006e00481e1003501fe0228a3a80cb40741a3808c803719e400d4063801230a2023c0091cc242840188eb908ce44cc0fe8e51120600fc126837702aa398c9ac8e5b06d620ec7898ee7031e00940eb40318012452c0008031049a1e4c48190a11cc21184279837726b2067472d906b1e02192c1b58fa502b603ec00540318012018c02183f508c200c477980d50922207c0b3819d20d63c041108fa52562011c54f826f0ba9018e0048031229600040ce906b1e0206447d28089002e0fd41fc84612266011c2b2815b1b2a018c014c02901223c040868bf880c70024000826d0cf2086c92f815f053e23d2018c533006211841fa83f1002e010c04585cd0876139470f90831e2500c6004914b000200c483c90b31de60fe400b821b0a5e00241cf8fa501124b7c8418197032a0ba403193030aee09b433c85bf0cca242c123832b072d018e2be916c808318bc2bf9302806300c431386330c5e15fc331843b1c3e1a2434a8abb06de15aa018c0090062011c2b2914b0a5e11948358f1721624b6c25e83ed22663e94981813300c60104004906b05d23c5c97c82fb00ca09bc16c83a90735019600482fb05d2078c00f8089032e004c1ce8d950bf236d4016823303e1018e0048001043609b433c80630b7e03b42fc406381fa067c3f4836680630024023914b103e010c244849107ea19ec835841f1e2e3e9403184d305d210ec2b780651dca0b3c16482cd01ae034c0cf803080cb0004592800b166217d457d4063801200146988fac808f002471b857708da139469885a90dea0014376404185ea087c8e240318012423c136839b0ba900a600493431b2900964aa80250de61b9c38089e6804b009437786fb144900964f186e113c9006e42c885f0a0a215a005c011001631540b680090022002c62a81731982006c0b08d0f1b5204fc6c2932500fa003401282d3024d006e0058c5502ee004200ac44704961f840bd8edd000500460058c552272343c008824d1bfd002e00483ef00163612008c0091bf213146c28e5b198205049ac8da9049204c2005d0b70005002600d80f70012371400885bb000201241f4801500821114031823700623aac00587428023010426a80850019002e00480150082111400885c5001633d459a8d128013006c005801101060ba402084d5002a018c3ef80b11c32105471985170c1216ec000802700ea03fc23e800902f206440ce825d0112457c023820300ca00a439e82d10d210026020806308fa16ec00080ff0036020c144825709aa005400587df0162004470c841506021824719802701261a34004807f0e7e019410180970fb21d34755822b057e0f840cf82b9097a20f204bc04100c611f400a844500161f7c7b3407f80c6010423e801500161f7c222807e81270104031847d002a111400587df0eaa01fe3e98f668083004400d8e330a5e37e4031801b002238cc02083db0016020c174825d0c12457c2dd83011c32021410e8327072e064404480470406005420a8001004e03fc032873b0f5216ec000809723be3722020c0110036171418c92fd0016020c174809725be))) (q (q (ReplayFast.packedGroup 6 0x87a005c00904350016009800b01ee0014730813b1ca208ac731913926b2396c85b80010032005c6638c7b026e328a00ccdc91b3a04dc67c401781de36b42f58d148027002c07b90b7000a398c72d824d0002381c6e880ef199d001600490b70002005c00285470026119457185e30032006c545801d1876315c6128c5307d2113c22186f6803b002400984630a66019400d8a8b000a3c5c96f906b0032392428b8ae3216e000400b85d1004a007461f8107008a0fcc23c806103250096004821b03aa3c2472f821f0ab21be41968a9f005a00d40be925d011a01ac88a401d924a24a449184b11092065428688da8037002400c801308c614cc30784648033002400984630a66019400284651c9242dc00080170b0602ac07b85a1003a002c2e889251252249c36e8c688027002485b8001002e0014009801b184a30ac00c854d058e38da00dc009000a42dc00080170026007420f92df07d6319400580ab0aa62c7400d87110049006e00384610035007600481070aae3192009c00b0012001485b8001002e004c08385590406160c0138e4900ca31a400e80290a5e118454f815b033e0cc2014c009216e000400b8013004e31a40028e49083e30fc2c192df07d6119c33b81bd0c1e018c14d8a7b25f2125c290809a804f14cc23385e3001242dc0008017185200242998467037a3c0400290b70002005c00981070aa2156420f8c3f07d6151c6338a7b23be1eac73e82950b1a1b1c34e90ad18b9004e0048583083e4b7c00283eb216e000400b800b005207cc10d8a271d76397c013821f0ab219dc196852f0a66118454f80131b2a311414c88348053002c20f92df000a0fac85b8001002e001c29984611c920194634801d0036195418e401d801217cc614401b925e24d425384a510a224844a040079262193c490801b003a001c49640178122005a013c00903e63c244378e5f048d005e005801700123c046ca8521001203dc6b9800901ee001496f8f0100ca39243888d95004e00a423183eb001219dc56c8adb25f2125c19782c3044900a600484470a5e4c3c6c540278012364200bc00b002e00660048019163a364200cc0f725be006400480651b2a35cc00482b324e2130c2978d8a803300246c940178012364c00484470b06009c00285470ae2005c83182b11e4a178c6b4823f0b1e1fd43a680790286339200bc00901ee111c0028547002e14cc23385e31b1600242b88447004e0c6c6b483df02120444261858b0a3233740a280731922059c41280b8802f00242c18d950c1e019400b854b0fd6179411191dc802f00246c54007894e24ca002c017005241e40038005049a39842798e5b227205fc061843a800b001400580171e0e00a407b8007082a452c000852f0a66024461f8c6718ba31a4024844f09861b340df400580122b6c07b8d730016005c83c84791e0e10540038517229600048ef81930f5603fc3e88c99103e396c0028d8b185200bc67240178012005c2328415003203dc003802b1b22007c00480291b2615c48a580011ae601240058c290062111c40f865d1b1500ae004914b000200340158adb15b2145c1268c290062207c77984890922362c23c8fc71f9208ac21d8ac504fa3392018c0091ae6002c0008c990a5e03bc6c54017801200648a5802901ee001c00085e308c20fd400b80891fe214cc6ca908d1b26002c07c8d72803300248a5800124be086c00c802901ee374c003914b000214cc97e8dd50d9a17b44a2809108c21e4c61f4019a29600040148019003e0244012cc670bd217b46328b1d18d1007e004824d06ed006600480072296000410d925f0016106c00f846101ee002c96f8018803f1e4c1fa8017008602440448bf3032a436a003c0092296000400386710cd603d400f802524be002c4988091007629ea012c00915b5007e004914b000e03d4336866b061a0c242338029008a007c36d860f1d6600c41838024803f0024003801f15b500ee7318e5b0979007e0049079008a452c00380f50cda19ac31384670052000459c8605012229ec730826115960e1c03e400788c600a4233841f2296001c126860525fa007c3028001010a000496f800b0122319c08e8c3e803f00240148463083e119c003860525fa452c0008d951b26002c00f8d728063002403f40258b4a009200fd2df0239006e00d884e803b12d4255892a803700f442540078012118c8a580070052119c307841f003a005c01f804307da0e7c0448eb30cf209b441682f9003e1c64387801b221200d200dc0090e1e1c2c38c826d0cf2086c000822105c6259c08a809125be40a400d401f8392002a00ec0090052011c231914b000e119c30781bd083e0fe440a801d04d639440188055003e0bdc1108287011a0024016826b043606f400083d300764424385870f12ce497c14589510a0a23da01dc00904d6086c01d8083031a0ce406a81d8810706ac860835480770024016826b043600046b48b3701220a2c480867511ed007e54c83110766007c3478acb1f9d00c6004826b1ca200b4014804707f2452c10d80010112022c75981f705f2008c064846f01e216fc0c080af103e11d200ec00900520fe48a584670c1e0074044808b1d6607dc17c8023019203c4107401d801200a400384670c1e015401882f707b20a1c046803b003a020c13680350cbe) (ReplayFast.packedGroup 6 0x1b6c00d8f250112022c1a3817b030a01040578541004617642a1856f1dca01f41a08529047614ac3ef844707d2113c7c1401b8db6012c1f780550036423488d808680371b34507849707910036000809900160014008800707d6013449b87950932006c0138063001a1b6c540401b80161e540258f171e4a022429e8185015e008a006c6db07de015436886cd1442283c25289fe8003002c002801100660fcc1fa808f00b20004242916310de07d400d803100ca0032018c1d3003100364b6897d001a263200dc095000a001c025800b005a009c0418f17015e071c01a400d931612b41fe83b48017002c126805d0035002e0028085001600b429880390bf6012c00386b322b607e402a800d003e3e6c79b854f153201a4292804f0062004a006c00b005a1acc298915b002617ec0de804f07ba0034217813d0a4a01e47a3403181a210ba00dc0050689002e002801b0042002c1a7806f00622a8c01f40318036004c01b800b00620f5c010801b23b205bc35e86830182010c4df926b228e132c26485a90fbe154c2a6807c8087008400d803123b2002c0b786bd07ae1a0c06084850916010c880837f231a1f7c02740438af615e403e8f250fbd00fe00984d70a3e019c1a940318086002c0b7801b0042004c1a7806f0d7a00fc9358a3d0b52098c724854702b600c407340438036008497e403f8016006c1a7806f0d7a44cc0ad80528063135c219836924be015c049401b8042002c35e801b0bb63d1c547853121f2132c391807f0db1006e1ef800b800a1494003824d0062002c01f8fb100a23f0c1a2804f001a14c40a482d307ca392444e84f3003500fe126804307ba00fa021c0310086001c292800b0aae0fac7e1801b8042004c29883ef0036011c1e3800d00be0b4c027405f935a26a44dc89bb00be067c25b807a80bf26a41db89bc80870934335803f0a62392201fc00b0b52014483c805f205500c600584670026008412685250aba0d14027915b017610ba005c00b0d6601dc233800b8d66002c831801b8062093401f400ba0c6002c35586b309ce38dc36884f509e21ae4003824d0a4a01cc7cd82eb0036010c996804706b1010e0098525078e026c4b4894b112a258c2de81490085002e83186b30b6e139c27a84f10a4a09347cd80b51c6e011c005803900aa0fe436685a71321002e023911d016a004c005925f00d622944458fab032e0d1409a806c8137149400983c701c2147a029c013007f135c01bc09101cd00ce0198eda805f17cc051402b87660f8c15c401f806e026a004c01f1cc6001401f913926b21494992813b001200ac01780248013116c004802f0a2214640ef403f800a004c5878529008a00fc9ac91391cc6007c0298525084e117419e809f23a640cc3b385610eaa4be41f789490137027404d80a080cb3d4c002806480b7113c3f9400b80b6002a000cd410001016602c800081434c8c000409d822e000204dc215000102662108000812b043c000403980720002019c033000100de01b80008097012c00040038006004a049c22d132d01ee34e807a809b013408c40859c3a0002041cf3101d101fe0c381a480fb001c2d7406d800e16d2030c0070131017e8ce924880bb02440094059809601b2004c0090025015e00385b0809f001c25f4045800e1202021c00708ad00ae00384548053001c2254025800e10b200ec007079d005e003844080270014012401180c212ba003ce5b000e003c2d9801700ca013400080290476010c01590eb003a00441a78167009e0a14141881d014a12441f5801305d20604053808302ba499c2e5807f0ac60fbc022801922120df442388f511fa23ec480806b11b2040406287a320bd004e014823b0056010c8758e5b000e003c0278283050a20740088167014a12242488eeb1dca013400b92e50dda3c4c34a805707be0f5c1d4802d11be14d4009810b0092011418a4057873a0e6c1708018809f41840154011805641842928e5b002e019400384e3020a0dec02680010022116c25786a5009d00ee36d802d11be011c4c1401d808600ac8758e5b000e003c00b8065005208ec02e909f2176016420490611d7a06e414285cf0bae453c024801d0db6099c3ff402b809a0004271802900f9005e09480078052024c12b823b00be024c01480171fea00ac40f848d00ae396c12b823b0ff641841cf8085030a011400587950936104c0038f43157a14e40ca803b05be156a049c0931cb600a400183bc8127396c7fa8001011b02441a24085891a05a453a804321d6207c02b8f37012a20142a885310f220862017c23d026d00a60268001010a0234007802101260a340148021009a0004048930f005d025e01080648127396c042808d001e0084026800107d20c4c28d86cb089e0392046c04d000200ac72d80910a2500a60488028810b0fec763804d0849000e0268002810706040b1407f83de004a004c00904a101f6004826480f300240db4073801208ba035c0090691019600481e680c70024079406180121c6a02ac0090141014600488128093002417740478012084a022c009019500f60048ea6807700240e14035801238a2018c0091b2900be004847e805b0024028402b801211ca014c00908d5009e0048610804b00241ff401d801209ba00dc00904d10066004826c802f00241d840138012)) (q (ReplayFast.packedGroup 4 0x340038008801b0194022801d004a0fa402d400b8002116a004c00f0689001e000800700420a3495787e10a21001e03a80968007001400081290002001c00986db0012000c22e845f0496003401d400380060114004851b00ca4abc1f740038012002c00180288017000434f80130be6002436580650a3a130c59780170ae6473c03087eb030244bc0404007801e001c02e80190016005400b8010802b000400c80110456004c03080150a36130c0c087fb077a0fa4227802e8033004400a80130042147c2f686db0a3a114c36680190042098c01f4011800200440038e61003500460008007001e004400dc05d08bd004600780130db6004401080150a3e00fc28e85ed08a61b341318019a27614943fc87cd0e090046008800f0276005400bc6cb0026146c2f986ff0a0500460078011000d005602e8006802301740054007800e003e1268008800f00040258013001e008478b906b011200640c08039003e3b3400382b8801b000429a400b8002117c34f851a8003398c0028001011a004a000c03900963b34019800b000a004c00683f90916000401680270a62020c78b8089011600f40c285cd087613b4275800700e200ac8744007868214a400b80150a5500060008099001a0fe4892848b090a002c0028011000e012c76680330092) (ReplayFast.packedGroup 1 0x280010252000c00980910011000e00180010016018c00786cb00960214045808904ea05ec0c084c300c2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29785 : (runProg 6 (evenMask 217) (s29785,get4 s29785 0) p29785).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4499 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [24] 1 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h8 h21 h47 h52 h71 h80 h85 h98 h102 h103 h108 h111 h116
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u72 := (R u8 Z353 8)
  have u16 := (R u80 Z777 80)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s29785 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3830,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z985,Z5819,Z985,Z985⟩,⟨Z1786,Z6924,Z1786,Z1786⟩,⟨Z2894,(R (R (R Z7828 u52 52) u108 108) u116 116),Z2894,Z2894⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z5053,(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨(R u71 Z1184 71),Z6094,(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨Z2140,Z7187,Z2140,Z2140⟩,(R (R Z3102 u108 108) u116 116)⟩,⟨⟨Z585,Z5324,Z585,Z585⟩,⟨(R u91 Z1384 91),(R Z6602 u108 108),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2381 u102 102),(R Z7370 u108 108),(R Z2381 u102 102),(R Z2381 u102 102)⟩,Z3283⟩,⟨⟨(R u80 (R u71 Z752 71) 80),Z5487,(R u80 (R u71 Z752 71) 80),(R u80 (R u71 Z752 71) 80)⟩,⟨Z1530,Z6794,Z1530,Z1530⟩,⟨(R Z2748 u85 85),Z7665,(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4131,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1041 u116 116),Z5870,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u98 Z1848 98),Z6973,(R u98 Z1848 98),(R u98 Z1848 98)⟩,(R u121 Z2932 121)⟩,⟨⟨(R u1 Z415 1),Z5115,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1223,Z6248,Z1223,Z1223⟩,⟨(R Z2222 u111 111),Z7242,(R Z2222 u111 111),(R Z2222 u111 111)⟩,Z3173⟩,⟨⟨(R Z639 u5 5),Z5370,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u27 Z1402 27),(R Z6650 u108 108),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u47 Z2441 47),(R (R Z7394 u52 52) u116 116),(R u47 Z2441 47),(R u47 Z2441 47)⟩,Z3313⟩,⟨⟨(R u80 (R Z824 u72 72) 80),Z5591,(R u80 (R Z824 u72 72) 80),(R u80 (R Z824 u72 72) 80)⟩,⟨Z1552,Z6827,Z1552,Z1552⟩,⟨Z2790,Z7703,Z2790,Z2790⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4917,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1106,Z5998,Z1106,Z1106⟩,⟨(R u37 Z1909 37),Z7006,(R u37 Z1909 37),(R u37 Z1909 37)⟩,(R u57 Z2949 57)⟩,⟨⟨Z482,Z5169,Z482,Z482⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6372,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2276,(R (R (R Z7274 u52 52) u108 108) u116 116),Z2276,Z2276⟩,Z3206⟩,⟨⟨Z678,Z5412,Z678,Z678⟩,⟨Z1470,Z6719,Z1470,Z1470⟩,⟨(R u121 Z2529 121),(R (R Z7535 u52 52) u116 116),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3359⟩,⟨⟨Z906,Z5661,Z906,Z906⟩,⟨(R u91 Z1597 91),Z6860,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2824,Z7775,Z2824,Z2824⟩,Z3690⟩⟩,⟨⟨⟨(R u8 Z158 8),Z5005,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1138,Z6054,Z1138,Z1138⟩,⟨Z2054,Z7025,Z2054,Z2054⟩,Z2998⟩,⟨⟨Z511,Z5218,Z511,Z511⟩,⟨Z1350,Z6498,Z1350,Z1350⟩,⟨Z2354,(R Z7336 u108 108),Z2354,Z2354⟩,Z3267⟩,⟨⟨Z706,Z5452,Z706,Z706⟩,⟨Z1509,Z6758,Z1509,Z1509⟩,⟨(R Z2616 u52 52),(R (R Z7561 u52 52) u116 116),(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3439⟩,⟨⟨Z931,Z5749,Z931,Z931⟩,⟨(R u80 Z1649 80),Z6882,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R Z2858 u103 103),(R Z7801 u108 108),(R Z2858 u103 103),(R Z2858 u103 103)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3861,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1003,Z5828,Z1003,Z1003⟩,⟨Z1811,Z6929,Z1811,Z1811⟩,⟨Z2901,(R (R Z7839 u52 52) u116 116),Z2901,Z2901⟩⟩,⟨⟨(R (R (R u71 (R Z348 u69 69) 71) u72 72) u103 103),Z5082,(R (R (R u71 (R Z348 u69 69) 71) u72 72) u103 103),(R (R (R u71 (R Z348 u69 69) 71) u72 72) u103 103)⟩,⟨Z1201,Z6170,Z1201,Z1201⟩,⟨(R u98 Z2152 98),(R Z7208 u108 108),(R u98 Z2152 98),(R u98 Z2152 98)⟩,(R u57 Z3118 57)⟩,⟨⟨(R Z590 u16 16),Z5333,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u91 Z1389 91),(R (R Z6613 u52 52) u116 116),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u47 Z2391 47),Z7375,(R u47 Z2391 47),(R u47 Z2391 47)⟩,Z3293⟩,⟨⟨(R u71 Z761 71),Z5498,(R u71 Z761 71),(R u71 Z761 71)⟩,⟨Z1539,(R Z6799 u108 108),Z1539,Z1539⟩,⟨Z2771,(R Z7671 u108 108),Z2771,Z2771⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4315,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z5956,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u37 Z1875 37),(R (R Z6978 u52 52) u116 116),(R u37 Z1875 37),(R u37 Z1875 37)⟩,(R u121 Z2936 121)⟩,⟨⟨(R u65 Z441 65),Z5125,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1232,Z6262,Z1232,Z1232⟩,⟨Z2229,Z7259,Z2229,Z2229⟩,Z3188⟩,⟨⟨Z645,Z5381,Z645,Z645⟩,⟨(R u91 Z1423 91),Z6664,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2449,Z7503,Z2449,Z2449⟩,Z3317⟩,⟨⟨(R u80 (R Z828 u72 72) 80),Z5604,(R u80 (R Z828 u72 72) 80),(R u80 (R Z828 u72 72) 80)⟩,⟨(R u27 Z1560 27),(R (R Z6835 u52 52) u116 116),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2800 u102 102),(R (R (R Z7714 u52 52) u108 108) u116 116),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4942,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1110,(R (R Z6016 u52 52) u116 116),Z1110,Z1110⟩,⟨(R u37 Z1959 37),Z7010,(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u57 Z2955 57)⟩,⟨⟨Z489,Z5177,Z489,Z489⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6390,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z2307 101),Z7280,(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3210⟩,⟨⟨Z688,Z5417,Z688,Z688⟩,⟨Z1496,(R Z6724 u108 108),Z1496,Z1496⟩,⟨Z2548,(R (R Z7542 u52 52) u116 116),Z2548,Z2548⟩,Z3376⟩,⟨⟨Z914,Z5692,Z914,Z914⟩,⟨Z1628,(R (R (R Z6865 u52 52) u108 108) u116 116),Z1628,Z1628⟩,⟨Z2831,(R (R Z7783 u52 52) u116 116),Z2831,Z2831⟩,Z3696⟩⟩,⟨⟨⟨(R Z188 u72 72),Z5020,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R Z1142 u85 85),Z6066,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u57 Z2067 57),(R (R Z7033 u52 52) u116 116),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R u91 Z541 91),Z5294,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1357,Z6512,Z1357,Z1357⟩,⟨Z2359,Z7341,Z2359,Z2359⟩,Z3271⟩,⟨⟨(R u80 Z710 80),Z5463,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨Z1513,Z6763,Z1513,Z1513⟩,⟨(R Z2642 u116 116),(R (R Z7639 u52 52) u116 116),(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3446⟩,⟨⟨Z935,Z5764,Z935,Z935⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6906,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2863,Z7806,Z2863,Z2863⟩,Z3792⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3868,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1026,Z5847,Z1026,Z1026⟩,⟨(R Z1815 u97 97),Z6948,(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R Z2908 u116 116)⟩,⟨⟨(R u8 Z365 8),Z5089,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R u8 Z1209 8),Z6198,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u98 Z2163 98),Z7229,(R u98 Z2163 98),(R u98 Z2163 98)⟩,(R u121 Z3138 121)⟩,⟨⟨(R u80 Z602 80),Z5340,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨(R u91 Z1393 91),Z6620,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u47 Z2404 47),(R Z7380 u108 108),(R u47 Z2404 47),(R u47 Z2404 47)⟩,Z3302⟩,⟨⟨(R u80 Z807 80),Z5505,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1544,Z6804,Z1544,Z1544⟩,⟨Z2777,(R (R Z7682 u52 52) u116 116),Z2777,Z2777⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4499,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u21 Z1098 21),Z5968,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u37 Z1882 37),(R Z6985 u108 108),(R u37 Z1882 37),(R u37 Z1882 37)⟩,(R u121 Z2940 121)⟩,⟨⟨Z459,Z5141,Z459,Z459⟩,⟨Z1242,(R (R Z6280 u52 52) u116 116),Z1242,Z1242⟩,⟨Z2233,Z7264,Z2233,Z2233⟩,Z3195⟩,⟨⟨(R Z665 u69 69),Z5387,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1427 91),(R (R Z6692 u52 52) u116 116),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u80 Z2477 80),(R (R Z7508 u52 52) u116 116),(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3325⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z5628,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u91 Z1580 91),Z6850,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2805 u102 102),(R (R Z7727 u52 52) u116 116),(R Z2805 u102 102),(R Z2805 u102 102)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4948,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1114,Z6024,Z1114,Z1114⟩,⟨(R u37 Z1970 37),Z7015,(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u121 Z2975 121)⟩,⟨⟨Z499,Z5189,Z499,Z499⟩,⟨Z1307,Z6462,Z1307,Z1307⟩,⟨(R u101 Z2322 101),(R (R Z7288 u52 52) u116 116),(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R Z3258 u111 111)⟩,⟨⟨(R Z695 u16 16),Z5430,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1501,Z6729,Z1501,Z1501⟩,⟨(R u98 Z2577 98),(R Z7546 u108 108),(R u98 Z2577 98),(R u98 Z2577 98)⟩,Z3412⟩,⟨⟨Z921,Z5725,Z921,Z921⟩,⟨(R u80 Z1640 80),(R (R Z6870 u52 52) u116 116),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2841,(R (R Z7791 u52 52) u116 116),Z2841,Z2841⟩,Z3743⟩⟩,⟨⟨⟨(R Z192 u72 72),Z5029,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R Z1146 u85 85),(R Z6074 u108 108),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u121 Z2102 121),Z7177,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u91 Z550 91),Z5314,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1372 27),Z6570,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2367,Z7351,Z2367,Z2367⟩,Z3275⟩,⟨⟨Z714,Z5473,Z714,Z714⟩,⟨Z1517,Z6770,Z1517,Z1517⟩,⟨(R u37 Z2703 37),Z7654,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3488⟩,⟨⟨(R u91 Z967 91),Z5785,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u102 102),Z6911,(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R u98 (R Z1759 u97 97) 98) u102 102)⟩,⟨Z2873,(R (R Z7814 u52 52) u116 116),Z2873,Z2873⟩,Z3814⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3884,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1037 u116 116),Z5851,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z1825,(R (R Z6955 u52 52) u116 116),Z1825,Z1825⟩,(R u57 Z2917 57)⟩,⟨⟨(R (R u8 (R Z375 u7 7) 8) u16 16),Z5095,(R (R u8 (R Z375 u7 7) 8) u16 16),(R (R u8 (R Z375 u7 7) 8) u16 16)⟩,⟨(R u8 Z1217 8),Z6222,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R (R Z2217 u108 108) u111 111),(R (R Z7234 u52 52) u116 116),(R (R Z2217 u108 108) u111 111),(R (R Z2217 u108 108) u111 111)⟩,(R u121 Z3149 121)⟩,⟨⟨(R Z615 u108 108),Z5364,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u27 Z1398 27),(R (R (R Z6638 u52 52) u108 108) u116 116),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u47 Z2436 47),Z7386,(R u47 Z2436 47),(R u47 Z2436 47)⟩,Z3308⟩,⟨⟨(R u80 Z815 80),Z5540,(R u80 Z815 80),(R u80 Z815 80)⟩,⟨Z1548,(R Z6822 u108 108),Z1548,Z1548⟩,⟨Z2783,(R Z7698 u108 108),Z2783,Z2783⟩,Z3601⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z4719,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u21 Z1102 21),Z5984,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u101 Z1901 101),Z7001,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u121 Z2944 121)⟩,⟨⟨Z475,Z5149,Z475,Z475⟩,⟨(R Z1250 u72 72),Z6354,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2240,Z7269,Z2240,Z2240⟩,Z3201⟩,⟨⟨(R Z670 u69 69),Z5399,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1446,(R (R Z6700 u52 52) u116 116),Z1446,Z1446⟩,⟨(R u121 Z2516 121),Z7519,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3341⟩,⟨⟨(R Z878 u85 85),Z5647,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u91 Z1590 91),Z6855,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2811,Z7770,Z2811,Z2811⟩,Z3666⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4959,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1134,Z6036,Z1134,Z1134⟩,⟨(R u8 Z2021 8),(R Z7020 u108 108),(R u8 Z2021 8),(R u8 Z2021 8)⟩,(R u121 Z2979 121)⟩,⟨⟨Z507,Z5193,Z507,Z507⟩,⟨Z1344,(R (R Z6478 u52 52) u116 116),Z1344,Z1344⟩,⟨Z2350,Z7312,Z2350,Z2350⟩,(R Z3263 u111 111)⟩,⟨⟨(R u80 Z701 80),Z5441,(R u80 Z701 80),(R u80 Z701 80)⟩,⟨Z1505,Z6753,Z1505,Z1505⟩,⟨(R u98 Z2587 98),(R (R Z7553 u52 52) u116 116),(R u98 Z2587 98),(R u98 Z2587 98)⟩,Z3420⟩,⟨⟨Z926,Z5736,Z926,Z926⟩,⟨Z1645,(R (R Z6878 u52 52) u116 116),Z1645,Z1645⟩,⟨(R Z2853 u103 103),Z7795,(R Z2853 u103 103),(R Z2853 u103 103)⟩,Z3749⟩⟩,⟨⟨⟨(R Z272 u5 5),Z5039,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨(R u21 Z1163 21),(R (R Z6086 u52 52) u116 116),(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨Z2117,Z7182,Z2117,Z2117⟩,(R Z3076 u52 52)⟩,⟨⟨(R u91 Z558 91),Z5320,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1380 91),(R (R Z6586 u52 52) u116 116),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2376 u102 102),(R (R Z7366 u52 52) u116 116),(R Z2376 u102 102),(R Z2376 u102 102)⟩,Z3279⟩,⟨⟨Z722,Z5481,Z722,Z722⟩,⟨Z1521,(R (R Z6775 u52 52) u116 116),Z1521,Z1521⟩,⟨(R u101 Z2732 101),(R Z7660 u108 108),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3517⟩,⟨⟨(R u91 Z977 91),Z5793,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),Z6916,(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,⟨Z2887,(R (R (R Z7819 u52 52) u108 108) u116 116),Z2887,Z2887⟩,Z3822⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3835,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z989,Z5820,Z989,Z989⟩,⟨Z1787,(R Z6925 u108 108),Z1787,Z1787⟩,⟨Z2895,(R (R (R Z7829 u52 52) u108 108) u116 116),Z2895,Z2895⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z5069,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R u71 Z1193 71),Z6096,(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨(R Z2143 u34 34),Z7204,(R Z2143 u34 34),(R Z2143 u34 34)⟩,(R (R Z3103 u108 108) u116 116)⟩,⟨⟨(R Z586 u16 16),Z5325,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u91 Z1385 91),(R Z6604 u108 108),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u47 Z2387 47),Z7371,(R u47 Z2387 47),(R u47 Z2387 47)⟩,Z3284⟩,⟨⟨(R u80 Z753 80),Z5490,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨Z1535,Z6795,Z1535,Z1535⟩,⟨Z2753,(R Z7667 u108 108),Z2753,Z2753⟩,Z3525⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z4147,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z5871,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u98 Z1857 98),Z6974,(R u98 Z1857 98),(R u98 Z1857 98)⟩,(R u121 Z2933 121)⟩,⟨⟨(R u1 Z417 1),Z5116,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1228,Z6250,Z1228,Z1228⟩,⟨Z2224,(R (R Z7244 u52 52) u116 116),Z2224,Z2224⟩,Z3174⟩,⟨⟨(R Z640 u5 5),Z5374,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u27 Z1404 27),(R (R Z6658 u52 52) u116 116),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u47 Z2443 47),Z7395,(R u47 Z2443 47),(R u47 Z2443 47)⟩,Z3314⟩,⟨⟨(R u80 (R Z825 u72 72) 80),Z5594,(R u80 (R Z825 u72 72) 80),(R u80 (R Z825 u72 72) 80)⟩,⟨(R u27 Z1554 27),Z6830,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2792,Z7704,Z2792,Z2792⟩,Z3616⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z4918,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z1107,Z6000,Z1107,Z1107⟩,⟨(R u37 Z1913 37),Z7007,(R u37 Z1913 37),(R u37 Z1913 37)⟩,(R u57 Z2950 57)⟩,⟨⟨Z484,Z5174,Z484,Z484⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6378,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u47 (R u37 Z2278 37) 47),(R Z7275 u108 108),(R u47 (R u37 Z2278 37) 47),(R u47 (R u37 Z2278 37) 47)⟩,Z3207⟩,⟨⟨Z679,Z5413,Z679,Z679⟩,⟨Z1476,Z6720,Z1476,Z1476⟩,⟨(R u121 Z2532 121),Z7536,(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3372⟩,⟨⟨Z908,Z5680,Z908,Z908⟩,⟨(R u91 Z1598 91),Z6861,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2827,(R Z7776 u108 108),Z2827,Z2827⟩,Z3691⟩⟩,⟨⟨⟨(R u8 Z160 8),Z5010,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1139,Z6056,Z1139,Z1139⟩,⟨(R (R (R Z2059 u72 72) u102 102) u103 103),Z7026,(R (R (R Z2059 u72 72) u102 102) u103 103),(R (R (R Z2059 u72 72) u102 102) u103 103)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z512,Z5221,Z512,Z512⟩,⟨Z1354,Z6500,Z1354,Z1354⟩,⟨Z2355,Z7337,Z2355,Z2355⟩,Z3268⟩,⟨⟨Z707,Z5460,Z707,Z707⟩,⟨Z1510,(R (R Z6760 u52 52) u116 116),Z1510,Z1510⟩,⟨Z2632,(R (R Z7562 u52 52) u116 116),Z2632,Z2632⟩,Z3441⟩,⟨⟨Z932,Z5750,Z932,Z932⟩,⟨(R u80 Z1651 80),Z6883,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2859,(R Z7802 u108 108),Z2859,Z2859⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3863,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1016,Z5832,Z1016,Z1016⟩,⟨(R (R Z1812 u97 97) u103 103),Z6930,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨Z2905,Z7842,Z2905,Z2905⟩⟩,⟨⟨(R (R (R u71 (R Z349 u69 69) 71) u72 72) u103 103),Z5084,(R (R (R u71 (R Z349 u69 69) 71) u72 72) u103 103),(R (R (R u71 (R Z349 u69 69) 71) u72 72) u103 103)⟩,⟨(R u8 Z1204 8),Z6186,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u98 Z2160 98),Z7209,(R u98 Z2160 98),(R u98 Z2160 98)⟩,(R u121 Z3132 121)⟩,⟨⟨(R u80 Z592 80),Z5336,(R u80 Z592 80),(R u80 Z592 80)⟩,⟨(R u91 Z1390 91),(R (R Z6614 u52 52) u116 116),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u47 Z2392 47),Z7376,(R u47 Z2392 47),(R u47 Z2392 47)⟩,Z3295⟩,⟨⟨(R u71 Z764 71),Z5499,(R u71 Z764 71),(R u71 Z764 71)⟩,⟨Z1540,Z6800,Z1540,Z1540⟩,⟨Z2774,(R (R Z7674 u52 52) u116 116),Z2774,Z2774⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4355,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1095,Z5962,Z1095,Z1095⟩,⟨(R u37 Z1876 37),Z6979,(R u37 Z1876 37),(R u37 Z1876 37)⟩,(R u121 Z2937 121)⟩,⟨⟨(R u65 Z443 65),Z5127,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1234,Z6263,Z1234,Z1234⟩,⟨Z2230,(R (R Z7261 u52 52) u116 116),Z2230,Z2230⟩,Z3192⟩,⟨⟨Z647,Z5382,Z647,Z647⟩,⟨(R u91 Z1424 91),Z6666,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2452,Z7504,Z2452,Z2452⟩,Z3319⟩,⟨⟨(R u80 (R Z829 u72 72) 80),Z5606,(R u80 (R Z829 u72 72) 80),(R u80 (R Z829 u72 72) 80)⟩,⟨(R u27 Z1564 27),Z6837,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2802 u102 102),(R Z7716 u108 108),(R Z2802 u102 102),(R Z2802 u102 102)⟩,Z3644⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4943,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1111,Z6018,Z1111,Z1111⟩,⟨(R u47 (R u37 Z1960 37) 47),(R (R Z7012 u52 52) u116 116),(R u47 (R u37 Z1960 37) 47),(R u47 (R u37 Z1960 37) 47)⟩,(R u57 Z2956 57)⟩,⟨⟨Z491,Z5179,Z491,Z491⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6450,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2310 101),Z7281,(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3211⟩,⟨⟨Z689,Z5420,Z689,Z689⟩,⟨(R Z1498 u85 85),Z6725,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2559,Z7543,Z2559,Z2559⟩,Z3378⟩,⟨⟨Z916,Z5704,Z916,Z916⟩,⟨(R Z1629 u16 16),(R Z6866 u108 108),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2833,Z7784,Z2833,Z2833⟩,Z3708⟩⟩,⟨⟨⟨(R Z189 u72 72),Z5021,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R Z1143 u85 85),Z6068,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u121 Z2093 121),Z7034,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u91 Z544 91),Z5308,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1358,(R (R Z6518 u52 52) u116 116),Z1358,Z1358⟩,⟨Z2361,Z7344,Z2361,Z2361⟩,Z3272⟩,⟨⟨(R u80 Z711 80),Z5465,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨Z1514,Z6765,Z1514,Z1514⟩,⟨(R Z2644 u116 116),Z7640,(R Z2644 u116 116),(R Z2644 u116 116)⟩,Z3447⟩,⟨⟨(R u27 Z941 27),Z5766,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u98 Z1752 98),Z6908,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2867,Z7807,Z2867,Z2867⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3875,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1027,Z5848,Z1027,Z1027⟩,⟨(R (R Z1817 u97 97) u103 103),Z6950,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,Z2909⟩,⟨⟨(R u8 Z366 8),Z5090,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u8 Z1211 8),Z6202,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R Z2166 u108 108),Z7230,(R Z2166 u108 108),(R Z2166 u108 108)⟩,(R u121 Z3142 121)⟩,⟨⟨(R u80 Z603 80),Z5341,(R u80 Z603 80),(R u80 Z603 80)⟩,⟨Z1394,Z6624,Z1394,Z1394⟩,⟨(R u47 Z2406 47),(R Z7381 u108 108),(R u47 Z2406 47),(R u47 Z2406 47)⟩,Z3303⟩,⟨⟨(R u80 Z809 80),Z5506,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1545,Z6805,Z1545,Z1545⟩,⟨Z2778,(R (R Z7683 u52 52) u116 116),Z2778,Z2778⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4659,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u21 Z1099 21),Z5974,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u37 Z1883 37),Z6986,(R u37 Z1883 37),(R u37 Z1883 37)⟩,(R u121 Z2941 121)⟩,⟨⟨Z463,Z5144,Z463,Z463⟩,⟨Z1245,Z6282,Z1245,Z1245⟩,⟨Z2235,(R Z7265 u108 108),Z2235,Z2235⟩,Z3198⟩,⟨⟨(R Z666 u69 69),Z5390,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1428 91),(R (R Z6694 u52 52) u116 116),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u80 Z2481 80),Z7509,(R u80 Z2481 80),(R u80 Z2481 80)⟩,Z3326⟩,⟨⟨(R u65 Z859 65),Z5634,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u91 Z1584 91),(R (R Z6852 u52 52) u116 116),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2806,(R (R Z7728 u52 52) u116 116),Z2806,Z2806⟩,Z3661⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4956,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1115,Z6026,Z1115,Z1115⟩,⟨(R u47 (R u37 Z1972 37) 47),(R Z7016 u108 108),(R u47 (R u37 Z1972 37) 47),(R u47 (R u37 Z1972 37) 47)⟩,(R u121 Z2976 121)⟩,⟨⟨Z501,Z5190,Z501,Z501⟩,⟨Z1324,Z6464,Z1324,Z1324⟩,⟨(R Z2325 u111 111),(R (R Z7289 u52 52) u116 116),(R Z2325 u111 111),(R Z2325 u111 111)⟩,Z3259⟩,⟨⟨(R u80 Z698 80),Z5431,(R u80 Z698 80),(R u80 Z698 80)⟩,⟨Z1502,Z6748,Z1502,Z1502⟩,⟨(R u98 Z2584 98),(R (R (R Z7548 u52 52) u108 108) u116 116),(R u98 Z2584 98),(R u98 Z2584 98)⟩,Z3413⟩,⟨⟨Z922,Z5728,Z922,Z922⟩,⟨(R u80 Z1642 80),Z6871,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2845,(R (R Z7792 u52 52) u116 116),Z2845,Z2845⟩,Z3745⟩⟩,⟨⟨⟨(R Z193 u72 72),Z5032,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1147,(R Z6076 u108 108),Z1147,Z1147⟩,⟨(R u121 Z2106 121),Z7179,(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z3052⟩,⟨⟨(R u91 Z554 91),Z5315,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1377 27),Z6571,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2368,Z7362,Z2368,Z2368⟩,Z3276⟩,⟨⟨Z715,Z5474,Z715,Z715⟩,⟨Z1518,Z6771,Z1518,Z1518⟩,⟨(R u37 (R u21 Z2710 21) 37),(R (R Z7656 u52 52) u116 116),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3491⟩,⟨⟨(R u91 Z970 91),Z5786,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R Z6913 u52 52) u116 116),(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R u98 (R Z1760 u97 97) 98) u102 102)⟩,⟨Z2874,Z7815,Z2874,Z2874⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3888,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1038 u116 116),Z5852,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z1827,Z6956,Z1827,Z1827⟩,(R u57 Z2929 57)⟩,⟨⟨Z406,Z5098,Z406,Z406⟩,⟨(R u8 Z1218 8),Z6224,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R (R Z2219 u108 108) u111 111),Z7235,(R (R Z2219 u108 108) u111 111),(R (R Z2219 u108 108) u111 111)⟩,(R u121 Z3150 121)⟩,⟨⟨Z618,Z5365,Z618,Z618⟩,⟨(R u27 Z1399 27),(R (R (R Z6640 u52 52) u108 108) u116 116),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u47 Z2437 47),Z7387,(R u47 Z2437 47),(R u47 Z2437 47)⟩,Z3309⟩,⟨⟨(R u80 Z816 80),Z5559,(R u80 Z816 80),(R u80 Z816 80)⟩,⟨Z1549,Z6823,Z1549,Z1549⟩,⟨Z2784,Z7699,Z2784,Z2784⟩,Z3604⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4906,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u21 Z1103 21),Z5986,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103),(R Z7002 u108 108),(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103),(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103)⟩,(R u121 Z2945 121)⟩,⟨⟨Z478,Z5161,Z478,Z478⟩,⟨(R Z1251 u72 72),Z6358,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2242,Z7270,Z2242,Z2242⟩,Z3202⟩,⟨⟨Z671,Z5400,Z671,Z671⟩,⟨Z1447,Z6706,Z1447,Z1447⟩,⟨(R u121 Z2519 121),Z7520,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3351⟩,⟨⟨Z883,Z5648,Z883,Z883⟩,⟨(R u91 Z1591 91),(R Z6856 u108 108),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2813,(R (R Z7772 u52 52) u116 116),Z2813,Z2813⟩,Z3668⟩⟩,⟨⟨⟨Z141,Z4962,Z141,Z141⟩,⟨Z1135,Z6038,Z1135,Z1135⟩,⟨(R u8 Z2030 8),(R Z7021 u108 108),(R u8 Z2030 8),(R u8 Z2030 8)⟩,(R u121 Z2980 121)⟩,⟨⟨Z508,Z5198,Z508,Z508⟩,⟨Z1345,(R (R Z6480 u52 52) u116 116),Z1345,Z1345⟩,⟨Z2351,(R (R Z7316 u52 52) u116 116),Z2351,Z2351⟩,Z3264⟩,⟨⟨Z702,Z5442,Z702,Z702⟩,⟨Z1506,Z6755,Z1506,Z1506⟩,⟨(R Z2589 u116 116),Z7554,(R Z2589 u116 116),(R Z2589 u116 116)⟩,Z3432⟩,⟨⟨Z927,Z5737,Z927,Z927⟩,⟨(R u80 Z1646 80),(R (R Z6879 u52 52) u116 116),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R Z2855 u103 103),(R Z7797 u108 108),(R Z2855 u103 103),(R Z2855 u103 103)⟩,Z3750⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z5040,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R Z1173 u7 7),(R (R Z6088 u52 52) u116 116),(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨Z2129,(R (R Z7184 u52 52) u116 116),Z2129,Z2129⟩,(R (R Z3099 u108 108) u116 116)⟩,⟨⟨Z560,Z5321,Z560,Z560⟩,⟨(R u91 Z1381 91),(R (R Z6588 u52 52) u116 116),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2377 u102 102),Z7367,(R Z2377 u102 102),(R Z2377 u102 102)⟩,Z3280⟩,⟨⟨Z724,Z5483,Z724,Z724⟩,⟨Z1524,Z6776,Z1524,Z1524⟩,⟨(R u101 Z2734 101),Z7661,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3519⟩,⟨⟨(R u91 Z979 91),Z5798,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1765,Z6920,Z1765,Z1765⟩,⟨Z2888,(R Z7820 u108 108),Z2888,Z2888⟩,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3854,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z992,Z5822,Z992,Z992⟩,⟨Z1788,Z6926,Z1788,Z1788⟩,⟨Z2899,(R Z7830 u108 108),Z2899,Z2899⟩⟩,⟨⟨(R u71 Z343 71),Z5073,(R u71 Z343 71),(R u71 Z343 71)⟩,⟨(R u71 Z1194 71),Z6098,(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨(R u98 Z2148 98),Z7206,(R u98 Z2148 98),(R u98 Z2148 98)⟩,(R u57 Z3106 57)⟩,⟨⟨(R Z588 u16 16),Z5326,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u91 Z1387 91),Z6606,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u47 Z2388 47),(R (R Z7373 u52 52) u116 116),(R u47 Z2388 47),(R u47 Z2388 47)⟩,Z3288⟩,⟨⟨(R u80 (R u71 Z755 71) 80),Z5491,(R u80 (R u71 Z755 71) 80),(R u80 (R u71 Z755 71) 80)⟩,⟨Z1537,Z6797,Z1537,Z1537⟩,⟨Z2755,(R (R (R Z7669 u52 52) u108 108) u116 116),Z2755,Z2755⟩,Z3539⟩⟩,⟨⟨⟨Z35,Z4163,Z35,Z35⟩,⟨(R u21 (R Z1065 u5 5) 21),Z5872,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R (R Z1869 u108 108) u116 116),(R Z6975 u108 108),(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,(R u121 Z2934 121)⟩,⟨⟨(R u65 Z434 65),Z5123,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1229,Z6258,Z1229,Z1229⟩,⟨Z2226,Z7246,Z2226,Z2226⟩,Z3178⟩,⟨⟨(R Z642 u5 5),Z5379,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u91 Z1421 91),(R (R Z6660 u52 52) u116 116),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2446,Z7397,Z2446,Z2446⟩,Z3315⟩,⟨⟨(R u80 Z826 80),Z5596,(R u80 Z826 80),(R u80 Z826 80)⟩,⟨(R u27 Z1558 27),(R Z6832 u108 108),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2794,(R (R Z7708 u52 52) u116 116),Z2794,Z2794⟩,Z3619⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z4927,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1108,Z6006,Z1108,Z1108⟩,⟨(R u37 Z1914 37),Z7008,(R u37 Z1914 37),(R u37 Z1914 37)⟩,(R u57 Z2951 57)⟩,⟨⟨Z485,Z5175,Z485,Z485⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z6386 u52 52) u116 116),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u37 Z2285 37),(R Z7276 u108 108),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3208⟩,⟨⟨Z680,Z5414,Z680,Z680⟩,⟨(R Z1494 u85 85),Z6722,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R Z2537 u97 97),(R Z7539 u108 108),(R Z2537 u97 97),(R Z2537 u97 97)⟩,Z3373⟩,⟨⟨Z910,Z5683,Z910,Z910⟩,⟨Z1606,Z6862,Z1606,Z1606⟩,⟨Z2829,(R (R (R Z7778 u52 52) u108 108) u116 116),Z2829,Z2829⟩,Z3692⟩⟩,⟨⟨⟨Z165,Z5013,Z165,Z165⟩,⟨Z1140,Z6058,Z1140,Z1140⟩,⟨(R (R (R Z2060 u72 72) u102 102) u103 103),(R (R Z7031 u52 52) u116 116),(R (R (R Z2060 u72 72) u102 102) u103 103),(R (R (R Z2060 u72 72) u102 102) u103 103)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u27 Z518 27),Z5273,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1355,(R Z6506 u108 108),Z1355,Z1355⟩,⟨Z2356,(R (R Z7339 u52 52) u116 116),Z2356,Z2356⟩,Z3269⟩,⟨⟨(R u80 Z708 80),Z5461,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1511,Z6761,Z1511,Z1511⟩,⟨Z2639,(R (R Z7563 u52 52) u116 116),Z2639,Z2639⟩,Z3443⟩,⟨⟨Z933,Z5751,Z933,Z933⟩,⟨(R u80 Z1652 80),Z6901,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨Z2861,(R (R Z7804 u52 52) u116 116),Z2861,Z2861⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3864,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1018,Z5833,Z1018,Z1018⟩,⟨(R (R Z1813 u97 97) u103 103),Z6931,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R Z2906 u116 116),(R (R Z7849 u52 52) u116 116),(R Z2906 u116 116),(R Z2906 u116 116)⟩⟩,⟨⟨(R (R (R u71 (R Z350 u69 69) 71) u72 72) u103 103),Z5086,(R (R (R u71 (R Z350 u69 69) 71) u72 72) u103 103),(R (R (R u71 (R Z350 u69 69) 71) u72 72) u103 103)⟩,⟨Z1206,Z6188,Z1206,Z1206⟩,⟨(R u98 Z2161 98),(R (R Z7211 u52 52) u116 116),(R u98 Z2161 98),(R u98 Z2161 98)⟩,(R u121 Z3136 121)⟩,⟨⟨Z593,Z5338,Z593,Z593⟩,⟨(R u91 Z1391 91),(R (R Z6616 u52 52) u116 116),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u47 Z2401 47),(R Z7377 u108 108),(R u47 Z2401 47),(R u47 Z2401 47)⟩,Z3300⟩,⟨⟨(R u80 Z804 80),Z5503,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1541,(R (R Z6802 u52 52) u116 116),Z1541,Z1541⟩,⟨Z2775,Z7675,Z2775,Z2775⟩,Z3569⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4423,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u21 Z1096 21),Z5964,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u37 Z1879 37),Z6980,(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u121 Z2938 121)⟩,⟨⟨(R u65 Z450 65),Z5134,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1236,Z6264,Z1236,Z1236⟩,⟨Z2231,Z7262,Z2231,Z2231⟩,Z3193⟩,⟨⟨Z648,Z5383,Z648,Z648⟩,⟨(R u91 Z1425 91),Z6670,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2475,(R Z7505 u108 108),Z2475,Z2475⟩,Z3321⟩,⟨⟨Z830,Z5621,Z830,Z830⟩,⟨(R u27 Z1565 27),Z6848,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2803 u102 102),(R (R Z7719 u52 52) u116 116),(R Z2803 u102 102),(R Z2803 u102 102)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4944,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1112,Z6020,Z1112,Z1112⟩,⟨(R u37 Z1961 37),Z7013,(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u121 Z2973 121)⟩,⟨⟨Z492,Z5187,Z492,Z492⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6458,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z2311 101),Z7282,(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u47 Z3219 47)⟩,⟨⟨Z690,Z5424,Z690,Z690⟩,⟨(R Z1499 u85 85),(R (R Z6727 u52 52) u116 116),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u98 Z2573 98),Z7544,(R u98 Z2573 98),(R u98 Z2573 98)⟩,Z3380⟩,⟨⟨Z918,Z5718,Z918,Z918⟩,⟨(R Z1631 u16 16),(R Z6867 u108 108),(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨Z2836,Z7785,Z2836,Z2836⟩,Z3729⟩⟩,⟨⟨⟨(R Z190 u72 72),Z5022,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R Z1144 u85 85),Z6070,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u121 Z2096 121),Z7036,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u91 Z546 91),Z5309,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u27 Z1364 27),Z6522,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2362,Z7347,Z2362,Z2362⟩,Z3273⟩,⟨⟨(R u80 Z712 80),Z5469,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨Z1515,Z6767,Z1515,Z1515⟩,⟨(R Z2645 u116 116),Z7652,(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3449⟩,⟨⟨(R u27 Z954 27),Z5767,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u98 Z1753 98),Z6909,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨Z2868,(R (R Z7812 u52 52) u116 116),Z2868,Z2868⟩,Z3811⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3879,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1029,Z5849,Z1029,Z1029⟩,⟨Z1818,Z6951,Z1818,Z1818⟩,(R Z2910 u116 116)⟩,⟨⟨(R u8 Z369 8),Z5091,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R u8 Z1213 8),Z6204,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z2170,(R Z7231 u108 108),Z2170,Z2170⟩,(R u121 Z3143 121)⟩,⟨⟨Z605,Z5348,Z605,Z605⟩,⟨(R u27 Z1395 27),Z6626,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u47 Z2407 47),(R (R Z7384 u52 52) u116 116),(R u47 Z2407 47),(R u47 Z2407 47)⟩,Z3304⟩,⟨⟨(R u80 Z810 80),Z5507,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨Z1546,Z6820,Z1546,Z1546⟩,⟨Z2779,(R (R Z7684 u52 52) u116 116),Z2779,Z2779⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4667,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u21 Z1100 21),Z5976,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u37 Z1885 37),(R (R Z6988 u52 52) u116 116),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u121 Z2942 121)⟩,⟨⟨Z471,Z5146,Z471,Z471⟩,⟨(R Z1248 u72 72),Z6286,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2236,Z7266,Z2236,Z2236⟩,Z3199⟩,⟨⟨(R Z668 u69 69),Z5393,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1429 91),(R (R Z6696 u52 52) u116 116),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R (R Z2482 u108 108) u111 111),Z7513,(R (R Z2482 u108 108) u111 111),(R (R Z2482 u108 108) u111 111)⟩,Z3327⟩,⟨⟨(R u65 Z866 65),Z5636,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1585 91),Z6853,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2807,(R (R Z7729 u52 52) u116 116),Z2807,Z2807⟩,Z3663⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4957,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1132,Z6028,Z1132,Z1132⟩,⟨Z2011,(R (R (R Z7018 u52 52) u108 108) u116 116),Z2011,Z2011⟩,(R u121 Z2977 121)⟩,⟨⟨Z504,Z5191,Z504,Z504⟩,⟨Z1330,(R Z6468 u108 108),Z1330,Z1330⟩,⟨Z2329,Z7290,Z2329,Z2329⟩,(R Z3260 u111 111)⟩,⟨⟨(R u80 Z699 80),Z5432,(R u80 Z699 80),(R u80 Z699 80)⟩,⟨Z1503,Z6750,Z1503,Z1503⟩,⟨Z2585,(R Z7549 u108 108),Z2585,Z2585⟩,Z3415⟩,⟨⟨Z924,Z5734,Z924,Z924⟩,⟨Z1643,Z6872,Z1643,Z1643⟩,⟨Z2847,(R (R Z7793 u52 52) u116 116),Z2847,Z2847⟩,Z3746⟩⟩,⟨⟨⟨Z247,Z5033,Z247,Z247⟩,⟨Z1148,Z6078,Z1148,Z1148⟩,⟨(R u121 Z2109 121),Z7180,(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R Z3074 u52 52)⟩,⟨⟨(R u91 Z555 91),Z5316,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1378 91),Z6572,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2371,(R Z7363 u108 108),Z2371,Z2371⟩,Z3277⟩,⟨⟨Z716,Z5477,Z716,Z716⟩,⟨Z1519,(R Z6772 u108 108),Z1519,Z1519⟩,⟨(R u37 (R u21 Z2716 21) 37),Z7657,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3495⟩,⟨⟨(R u91 Z971 91),Z5789,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u102 102),Z6914,(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102)⟩,⟨Z2875,Z7816,Z2875,Z2875⟩,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3890,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1039 u116 116),Z5865,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z1836,Z6957,Z1836,Z1836⟩,(R u121 Z2930 121)⟩,⟨⟨(R u1 Z408 1),Z5100,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1219,Z6238,Z1219,Z1219⟩,⟨(R Z2220 u108 108),Z7236,(R Z2220 u108 108),(R Z2220 u108 108)⟩,Z3158⟩,⟨⟨Z621,Z5366,Z621,Z621⟩,⟨(R u27 Z1400 27),(R Z6642 u108 108),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u47 Z2438 47),(R (R Z7392 u52 52) u116 116),(R u47 Z2438 47),(R u47 Z2438 47)⟩,Z3311⟩,⟨⟨(R u80 Z819 80),Z5568,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1550,(R (R Z6825 u52 52) u116 116),Z1550,Z1550⟩,⟨Z2786,(R (R Z7701 u52 52) u116 116),Z2786,Z2786⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4912,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u21 Z1104 21),Z5994,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u37 Z1907 37),Z7003,(R u37 Z1907 37),(R u37 Z1907 37)⟩,(R u57 Z2947 57)⟩,⟨⟨Z480,Z5165,Z480,Z480⟩,⟨(R Z1252 u72 72),Z6366,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2243,Z7271,Z2243,Z2243⟩,Z3204⟩,⟨⟨Z676,Z5401,Z676,Z676⟩,⟨(R u21 Z1455 21),Z6714,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u121 Z2523 121),Z7531,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3352⟩,⟨⟨Z898,Z5649,Z898,Z898⟩,⟨(R u91 Z1592 91),Z6857,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2815,Z7773,Z2815,Z2815⟩,Z3670⟩⟩,⟨⟨⟨(R u8 Z147 8),Z4963,(R u8 Z147 8),(R u8 Z147 8)⟩,⟨Z1136,Z6040,Z1136,Z1136⟩,⟨(R u8 Z2031 8),(R (R Z7023 u52 52) u116 116),(R u8 Z2031 8),(R u8 Z2031 8)⟩,(R u121 Z2981 121)⟩,⟨⟨Z509,Z5214,Z509,Z509⟩,⟨Z1347,Z6482,Z1347,Z1347⟩,⟨Z2352,Z7334,Z2352,Z2352⟩,Z3265⟩,⟨⟨Z703,Z5443,Z703,Z703⟩,⟨Z1507,Z6756,Z1507,Z1507⟩,⟨Z2594,Z7555,Z2594,Z2594⟩,Z3433⟩,⟨⟨Z929,Z5747,Z929,Z929⟩,⟨Z1647,(R (R Z6880 u52 52) u116 116),Z1647,Z1647⟩,⟨(R Z2856 u103 103),(R (R (R Z7799 u52 52) u108 108) u116 116),(R Z2856 u103 103),(R Z2856 u103 103)⟩,Z3752⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),Z5051,(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨(R u71 Z1180 71),Z6090,(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨Z2130,Z7185,Z2130,Z2130⟩,(R Z3100 u116 116)⟩,⟨⟨Z565,Z5322,Z565,Z565⟩,⟨(R u91 Z1382 91),Z6590,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2379 u102 102),Z7368,(R Z2379 u102 102),(R Z2379 u102 102)⟩,Z3281⟩,⟨⟨(R u47 Z737 47),Z5484,(R u47 Z737 47),(R u47 Z737 47)⟩,⟨Z1527,Z6777,Z1527,Z1527⟩,⟨(R u101 Z2738 101),(R (R Z7663 u52 52) u116 116),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3521⟩,⟨⟨(R u91 Z980 91),Z5799,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1773,Z6921,Z1773,Z1773⟩,⟨Z2889,(R Z7822 u108 108),Z2889,Z2889⟩,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3860,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1001,Z5824,Z1001,Z1001⟩,⟨Z1791,(R (R Z6928 u52 52) u116 116),Z1791,Z1791⟩,⟨Z2900,(R (R Z7837 u52 52) u116 116),Z2900,Z2900⟩⟩,⟨⟨(R (R u71 (R Z347 u69 69) 71) u72 72),Z5077,(R (R u71 (R Z347 u69 69) 71) u72 72),(R (R u71 (R Z347 u69 69) 71) u72 72)⟩,⟨(R Z1196 u85 85),Z6100,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2150,Z7207,Z2150,Z2150⟩,(R u57 Z3112 57)⟩,⟨⟨Z589,Z5329,Z589,Z589⟩,⟨(R u91 Z1388 91),Z6608,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u47 Z2389 47),Z7374,(R u47 Z2389 47),(R u47 Z2389 47)⟩,Z3290⟩,⟨⟨(R u80 (R u71 Z758 71) 80),Z5493,(R u80 (R u71 Z758 71) 80),(R u80 (R u71 Z758 71) 80)⟩,⟨Z1538,Z6798,Z1538,Z1538⟩,⟨Z2760,(R Z7670 u108 108),Z2760,Z2760⟩,Z3543⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4187,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z5954,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u37 Z1873 37),Z6976,(R u37 Z1873 37),(R u37 Z1873 37)⟩,(R u121 Z2935 121)⟩,⟨⟨(R u65 Z437 65),Z5124,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1231,Z6261,Z1231,Z1231⟩,⟨Z2227,Z7257,Z2227,Z2227⟩,Z3180⟩,⟨⟨(R Z643 u5 5),Z5380,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u91 Z1422 91),Z6662,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2447,Z7501,Z2447,Z2447⟩,Z3316⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z5601,(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u27 Z1559 27),Z6833,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2797,(R Z7712 u108 108),Z2797,Z2797⟩,Z3620⟩⟩,⟨⟨⟨Z88,Z4937,Z88,Z88⟩,⟨Z1109,(R (R Z6014 u52 52) u116 116),Z1109,Z1109⟩,⟨(R u37 Z1915 37),(R Z7009 u108 108),(R u37 Z1915 37),(R u37 Z1915 37)⟩,(R u57 Z2953 57)⟩,⟨⟨Z488,Z5176,Z488,Z488⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z6388 u52 52) u116 116),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u47 (R u37 Z2291 37) 47),(R (R Z7279 u52 52) u116 116),(R u47 (R u37 Z2291 37) 47),(R u47 (R u37 Z2291 37) 47)⟩,Z3209⟩,⟨⟨Z681,Z5415,Z681,Z681⟩,⟨(R Z1495 u85 85),Z6723,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2541,Z7540,Z2541,Z2541⟩,Z3375⟩,⟨⟨Z913,Z5691,Z913,Z913⟩,⟨Z1621,(R Z6863 u108 108),Z1621,Z1621⟩,⟨Z2830,(R Z7780 u108 108),Z2830,Z2830⟩,Z3694⟩⟩,⟨⟨⟨Z187,Z5019,Z187,Z187⟩,⟨Z1141,Z6060,Z1141,Z1141⟩,⟨(R (R (R Z2061 u72 72) u102 102) u103 103),(R (R Z7032 u52 52) u116 116),(R (R (R Z2061 u72 72) u102 102) u103 103),(R (R (R Z2061 u72 72) u102 102) u103 103)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u27 Z522 27),Z5288,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1356,Z6510,Z1356,Z1356⟩,⟨Z2358,Z7340,Z2358,Z2358⟩,Z3270⟩,⟨⟨(R u80 Z709 80),Z5462,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨Z1512,Z6762,Z1512,Z1512⟩,⟨(R Z2641 u116 116),Z7564,(R Z2641 u116 116),(R Z2641 u116 116)⟩,Z3445⟩,⟨⟨Z934,Z5752,Z934,Z934⟩,⟨Z1654,Z6905,Z1654,Z1654⟩,⟨Z2862,Z7805,Z2862,Z2862⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3866,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1021,Z5834,Z1021,Z1021⟩,⟨(R (R Z1814 u97 97) u103 103),Z6947,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R Z2907 u116 116),(R (R Z7850 u52 52) u116 116),(R Z2907 u116 116),(R Z2907 u116 116)⟩⟩,⟨⟨(R (R u71 (R Z352 u69 69) 71) u103 103),Z5087,(R (R u71 (R Z352 u69 69) 71) u103 103),(R (R u71 (R Z352 u69 69) 71) u103 103)⟩,⟨(R u8 Z1207 8),Z6190,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z2162,Z7213,Z2162,Z2162⟩,(R u121 Z3137 121)⟩,⟨⟨(R u80 Z596 80),Z5339,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R u91 Z1392 91),Z6618,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u47 Z2403 47),(R (R (R Z7379 u52 52) u108 108) u116 116),(R u47 Z2403 47),(R u47 Z2403 47)⟩,Z3301⟩,⟨⟨(R u80 Z806 80),Z5504,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1542,Z6803,Z1542,Z1542⟩,⟨Z2776,Z7676,Z2776,Z2776⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4455,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u21 Z1097 21),Z5966,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R u37 Z1880 37),Z6983,(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u121 Z2939 121)⟩,⟨⟨Z455,Z5136,Z455,Z455⟩,⟨Z1240,Z6270,Z1240,Z1240⟩,⟨Z2232,Z7263,Z2232,Z2232⟩,Z3194⟩,⟨⟨Z660,Z5386,Z660,Z660⟩,⟨(R u91 Z1426 91),(R (R Z6690 u52 52) u116 116),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u80 Z2476 80),Z7506,(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3323⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z5625,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u27 Z1566 27),(R Z6849 u108 108),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2804 u102 102),Z7721,(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4945,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1113,Z6022,Z1113,Z1113⟩,⟨(R u47 (R u37 Z1969 37) 47),Z7014,(R u47 (R u37 Z1969 37) 47),(R u47 (R u37 Z1969 37) 47)⟩,(R u121 Z2974 121)⟩,⟨⟨Z495,Z5188,Z495,Z495⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6460,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2320 101),(R (R Z7287 u52 52) u116 116),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3233⟩,⟨⟨Z691,Z5427,Z691,Z691⟩,⟨Z1500,Z6728,Z1500,Z1500⟩,⟨Z2574,Z7545,Z2574,Z2574⟩,Z3395⟩,⟨⟨Z920,Z5721,Z920,Z920⟩,⟨(R u80 Z1635 80),(R Z6868 u108 108),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2839,Z7786,Z2839,Z2839⟩,Z3742⟩⟩,⟨⟨⟨Z191,Z5026,Z191,Z191⟩,⟨(R Z1145 u85 85),Z6072,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u121 Z2100 121),Z7176,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u91 Z548 91),Z5313,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1365 27),Z6569,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2365,(R (R Z7349 u52 52) u116 116),Z2365,Z2365⟩,Z3274⟩,⟨⟨(R u80 Z713 80),Z5470,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨Z1516,Z6768,Z1516,Z1516⟩,⟨Z2700,(R Z7653 u108 108),Z2700,Z2700⟩,Z3456⟩,⟨⟨(R u91 Z964 91),Z5779,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u98 Z1754 98),(R Z6910 u108 108),(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨Z2869,(R (R Z7813 u52 52) u116 116),Z2869,Z2869⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3881,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1032,Z5850,Z1032,Z1032⟩,⟨Z1823,(R Z6952 u108 108),Z1823,Z1823⟩,(R Z2911 u116 116)⟩,⟨⟨(R u8 Z372 8),Z5094,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R u8 Z1215 8),Z6210,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u47 Z2175 47),Z7232,(R u47 Z2175 47),(R u47 Z2175 47)⟩,(R u121 Z3144 121)⟩,⟨⟨(R u80 Z608 80),Z5359,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨(R u27 Z1397 27),Z6628,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2435,Z7385,Z2435,Z2435⟩,Z3305⟩,⟨⟨(R u80 Z813 80),Z5508,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1547,Z6821,Z1547,Z1547⟩,⟨Z2781,Z7697,Z2781,Z2781⟩,Z3598⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4671,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u21 Z1101 21),Z5982,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u37 (R Z1888 u5 5) 37),Z6990,(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩,(R u121 Z2943 121)⟩,⟨⟨Z472,Z5147,Z472,Z472⟩,⟨Z1249,Z6290,Z1249,Z1249⟩,⟨Z2239,(R (R Z7268 u52 52) u116 116),Z2239,Z2239⟩,Z3200⟩,⟨⟨(R Z669 u69 69),Z5394,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1430 91),(R (R Z6698 u52 52) u116 116),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u57 Z2490 57),(R (R Z7518 u52 52) u116 116),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3337⟩,⟨⟨(R u65 Z872 65),Z5637,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u91 Z1586 91),Z6854,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2808,(R Z7769 u108 108),Z2808,Z2808⟩,Z3665⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4958,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1133,Z6034,Z1133,Z1133⟩,⟨(R u8 Z2020 8),(R Z7019 u108 108),(R u8 Z2020 8),(R u8 Z2020 8)⟩,(R u121 Z2978 121)⟩,⟨⟨Z506,Z5192,Z506,Z506⟩,⟨Z1331,Z6470,Z1331,Z1331⟩,⟨Z2348,Z7311,Z2348,Z2348⟩,(R Z3262 u111 111)⟩,⟨⟨(R u80 Z700 80),Z5439,(R u80 Z700 80),(R u80 Z700 80)⟩,⟨Z1504,Z6752,Z1504,Z1504⟩,⟨(R u98 Z2586 98),(R Z7550 u108 108),(R u98 Z2586 98),(R u98 Z2586 98)⟩,Z3418⟩,⟨⟨Z925,Z5735,Z925,Z925⟩,⟨(R u80 Z1644 80),Z6873,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2850,Z7794,Z2850,Z2850⟩,Z3747⟩⟩,⟨⟨⟨(R u8 Z261 8),Z5038,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R u21 Z1152 21),Z6080,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R Z2112 u97 97),(R Z7181 u108 108),(R Z2112 u97 97),(R Z2112 u97 97)⟩,Z3075⟩,⟨⟨(R u91 Z557 91),Z5319,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1379 91),Z6578,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2374,Z7364,Z2374,Z2374⟩,Z3278⟩,⟨⟨Z717,Z5478,Z717,Z717⟩,⟨Z1520,Z6773,Z1520,Z1520⟩,⟨(R u101 Z2729 101),Z7658,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3496⟩,⟨⟨(R u91 Z973 91),Z5792,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u98 (R Z1762 u97 97) 98),Z6915,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨Z2879,Z7817,Z2879,Z2879⟩,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3891,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1040 u116 116),Z5869,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u98 Z1845 98),Z6971,(R u98 Z1845 98),(R u98 Z1845 98)⟩,(R u121 Z2931 121)⟩,⟨⟨(R u1 Z411 1),Z5101,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u8 Z1221 8),Z6246,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R (R Z2221 u108 108) u111 111),Z7239,(R (R Z2221 u108 108) u111 111),(R (R Z2221 u108 108) u111 111)⟩,Z3172⟩,⟨⟨Z624,Z5369,Z624,Z624⟩,⟨(R u27 Z1401 27),(R Z6648 u108 108),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u47 Z2440 47),(R (R Z7393 u52 52) u116 116),(R u47 Z2440 47),(R u47 Z2440 47)⟩,Z3312⟩,⟨⟨(R u80 Z822 80),Z5587,(R u80 Z822 80),(R u80 Z822 80)⟩,⟨Z1551,Z6826,Z1551,Z1551⟩,⟨Z2788,Z7702,Z2788,Z2788⟩,Z3614⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z4913,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u21 Z1105 21),Z5996,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u37 Z1908 37),(R (R Z7005 u52 52) u116 116),(R u37 Z1908 37),(R u37 Z1908 37)⟩,(R u57 Z2948 57)⟩,⟨⟨Z481,Z5168,Z481,Z481⟩,⟨(R Z1253 u72 72),Z6370,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2245,(R Z7272 u108 108),Z2245,Z2245⟩,Z3205⟩,⟨⟨Z677,Z5402,Z677,Z677⟩,⟨(R u21 Z1456 21),Z6717,(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨(R u121 Z2525 121),Z7533,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3353⟩,⟨⟨Z904,Z5656,Z904,Z904⟩,⟨(R u91 Z1596 91),(R (R Z6859 u52 52) u116 116),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2817,Z7774,Z2817,Z2817⟩,Z3689⟩⟩,⟨⟨⟨Z149,Z4965,Z149,Z149⟩,⟨Z1137,Z6046,Z1137,Z1137⟩,⟨Z2032,Z7024,Z2032,Z2032⟩,(R u121 Z2982 121)⟩,⟨⟨Z510,Z5215,Z510,Z510⟩,⟨Z1349,Z6484,Z1349,Z1349⟩,⟨Z2353,Z7335,Z2353,Z2353⟩,Z3266⟩,⟨⟨Z705,Z5450,Z705,Z705⟩,⟨Z1508,(R Z6757 u108 108),Z1508,Z1508⟩,⟨Z2613,Z7556,Z2613,Z2613⟩,Z3437⟩,⟨⟨Z930,Z5748,Z930,Z930⟩,⟨(R u80 Z1648 80),Z6881,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R Z2857 u103 103),(R Z7800 u108 108),(R Z2857 u103 103),(R Z2857 u103 103)⟩,Z3754⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z5052,(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R u71 Z1182 71),Z6092,(R u71 Z1182 71),(R u71 Z1182 71)⟩,⟨(R Z2139 u34 34),Z7186,(R Z2139 u34 34),(R Z2139 u34 34)⟩,(R Z3101 u108 108)⟩,⟨⟨Z580,Z5323,Z580,Z580⟩,⟨(R u91 Z1383 91),Z6592,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2380 u102 102),Z7369,(R Z2380 u102 102),(R Z2380 u102 102)⟩,Z3282⟩,⟨⟨(R u80 Z751 80),Z5485,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨Z1528,Z6778,Z1528,Z1528⟩,⟨(R u101 Z2740 101),Z7664,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3522⟩,⟨⟨(R u91 Z982 91),Z5813,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1785,Z6923,Z1785,Z1785⟩,⟨Z2893,(R (R (R Z7827 u52 52) u108 108) u116 116),Z2893,Z2893⟩,Z3825⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29785 ok29785)
