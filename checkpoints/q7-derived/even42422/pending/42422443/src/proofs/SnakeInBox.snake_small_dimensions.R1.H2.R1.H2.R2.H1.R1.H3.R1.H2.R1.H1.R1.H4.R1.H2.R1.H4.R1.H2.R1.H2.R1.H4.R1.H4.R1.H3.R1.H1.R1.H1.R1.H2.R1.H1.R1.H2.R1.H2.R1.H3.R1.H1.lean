import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s28948 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178785) (lf 57349) (lf 57349)) (node (lf 1008911880453079192) (lf 1008901983371526190) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 106115691421857) (lf 9150666010240467468316) (lf 106115691421857) (lf 106115691421857)) (node (lf 17248821409) (lf 122055723565076) (lf 17248821409) (lf 17248821409))) (node (node (lf 1122313) (lf 3490133) (lf 1122313) (lf 1122313)) (node (lf 792726454291169416) (lf 1144024269602144328) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 14027399305) (lf 7305541231908302716936) (lf 14027399305) (lf 14027399305)) (node (lf 62129722499121) (lf 129753378816036) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 99516071190661) (lf 1597612) (lf 99516071190661) (lf 99516071190661)) (node (lf 33538661720085) (lf 98966515908636) (lf 33538661720085) (lf 33538661720085)) (node (lf 5704933395) (lf 8191020978444014092300) (lf 5704933395) (lf 5704933395)) (node (lf 16980598971) (lf 140751448047696) (lf 16980598971) (lf 16980598971))) (node (node (lf 33537319477261) (lf 954848892238331932) (lf 33537319477261) (lf 33537319477261)) (node (lf 68723839311925) (lf 138551887888456) (lf 68723839311925) (lf 68723839311925)) (node (lf 1794139) (lf 96766553096206) (lf 1794139) (lf 1794139)) (lf 141304358969569))) (node (node (node (lf 1335431) (lf 3309867) (lf 1335431) (lf 1335431)) (node (lf 95119098552483) (lf 1080962875944468532) (lf 95119098552483) (lf 95119098552483)) (node (lf 9445602264933595480224) (lf 9297969753449839362088) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 130307497681093) (lf 7231970441589584003104) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 900812294652502150) (lf 3539301) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 130303739076749) (lf 1008923977362178134) (lf 130303739076749) (lf 130303739076749)) (node (lf 1794243) (lf 7231790284410349322248) (lf 1794243) (lf 1794243)) (node (lf 811091) (lf 122057602613296) (lf 811091) (lf 811091))) (node (node (lf 10268893319) (lf 15436636262) (lf 10268893319) (lf 10268893319)) (node (lf 466967) (lf 123155906297886) (lf 466967) (lf 466967)) (node (lf 14295916741) (lf 96766418878476) (lf 14295916741) (lf 14295916741)) (lf 139105067180221)) (node (node (lf 6375612447) (lf 954870333990141982) (lf 6375612447) (lf 6375612447)) (node (lf 106115557073053) (lf 139654620758136) (lf 106115557073053) (lf 106115557073053)) (node (lf 1008926177527169180) (lf 8707800029585975410702) (lf 1008926177527169180) (lf 1008926177527169180)) (lf 9482770506747171569856))) (node (node (node (lf 4630618117) (lf 3195197) (lf 4630618117) (lf 4630618117)) (node (lf 8412526040113757855876) (lf 900825487919087680) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 112713432342661) (lf 1135006073687605300) (lf 112713432342661) (lf 112713432342661)) (node (lf 15503769766) (lf 8707800039481580060704) (lf 15503769766) (lf 15503769766))) (node (node (lf 1215997190170861574) (lf 3391859) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 105015240155279) (lf 1117015865977405536) (lf 105015240155279) (lf 105015240155279)) (node (lf 1695823) (lf 96766150443016) (lf 1695823) (lf 1695823)) (node (lf 8389566517) (lf 8191246189211708604484) (lf 8389566517) (lf 8389566517))) (node (node (lf 10330428900450345582600) (lf 878300893584719896) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 4362543145) (lf 14362706006) (lf 4362543145) (lf 4362543145)) (node (lf 14967038163) (lf 9445669791436188024844) (lf 14967038163) (lf 14967038163)) (lf 141304358985919)) (node (node (lf 999903581619609742) (lf 900827139132686376) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 4362592287) (lf 6862999529118679597084) (lf 4362592287) (lf 4362592287)) (node (lf 9371954918371161194702) (lf 8191075026037589147668) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3178761))) (node (node (node (lf 1006706695) (lf 3227975) (lf 1006706695) (lf 1006706695)) (node (lf 22542605918217) (lf 1144021520621748288) (lf 22542605918217) (lf 22542605918217)) (node (lf 8486430125394151096454) (lf 9298059832039456702516) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 139104127639781) (lf 8191237164420267802660) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 14161191059) (lf 3539325) (lf 14161191059) (lf 14161191059)) (node (lf 106114751783085) (lf 1135039060579942512) (lf 106114751783085) (lf 106114751783085)) (node (lf 62128917192783) (lf 114358336749576) (lf 62128917192783) (lf 62128917192783)) (node (lf 1693423836756607032) (lf 114362497499206) (lf 1693423836756607032) (lf 1693423836756607032))) (node (node (lf 6107389983) (lf 1080971123154092056) (lf 6107389983) (lf 6107389983)) (node (lf 1531963) (lf 105565599039546) (lf 1531963) (lf 1531963)) (node (lf 15101239497) (lf 81373390077966) (lf 15101239497) (lf 15101239497)) (lf 70927023743041)) (node (node (lf 10625756967207516225560) (lf 105564660129856) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 17114325151) (lf 8265096193911231774748) (lf 17114325151) (lf 17114325151)) (node (lf 15101321425) (lf 7305757411287486660628) (lf 15101321425) (lf 15101321425)) (lf 3326223)))) (node (node (node (node (lf 286727) (lf 3195173) (lf 286727) (lf 286727)) (node (lf 319523) (lf 1144021519413788718) (lf 319523) (lf 319523)) (node (lf 141300197744801) (lf 9372062967922403770396) (lf 141300197744801) (lf 141300197744801)) (node (lf 7181475939) (lf 129752305074196) (lf 7181475939) (lf 7181475939))) (node (node (lf 9740205143286557491204) (lf 3424599) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 163831125229602) (lf 1008922877850550356) (lf 163831125229602) (lf 163831125229602)) (node (lf 876623) (lf 9445363544462503018504) (lf 876623) (lf 876623)) (node (lf 141303419347121) (lf 7305793455477668479024) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 7822122132367603810436) (lf 13087752250) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 103916265447589) (lf 116558702215196) (lf 103916265447589) (lf 103916265447589)) (node (lf 14295916691) (lf 7231844329804901122060) (lf 14295916691) (lf 14295916691)) (node (lf 16846250171) (lf 1818718) (lf 16846250171) (lf 16846250171))) (node (node (lf 10805813397) (lf 1008892087766876188) (lf 10805813397) (lf 10805813397)) (node (lf 11658900736126696767516) (lf 131955757547606) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 1827035) (lf 103363622961166) (lf 1827035) (lf 1827035)) (lf 141304358772929))) (node (node (node (lf 1597579) (lf 3244337) (lf 1597579) (lf 1597579)) (node (lf 99517413531813) (lf 1144013270727770164) (lf 99517413531813) (lf 99517413531813)) (node (lf 581699) (lf 9298023796645367906344) (lf 581699) (lf 581699)) (node (lf 134706081079461) (lf 103364830920736) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 1155085) (lf 3457383) (lf 1155085) (lf 1155085)) (node (lf 1062946280693858444) (lf 1080981567642140758) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1925259) (lf 81372987424776) (lf 1925259) (lf 1925259)) (node (lf 2007251) (lf 129754184122416) (lf 2007251) (lf 2007251))) (node (node (lf 14429708439) (lf 16644595832) (lf 14429708439) (lf 14429708439)) (node (lf 1564857) (lf 139648580960286) (lf 1564857) (lf 1564857)) (node (lf 1745045) (lf 103363488743436) (lf 1745045) (lf 1745045)) (lf 17249050861)) (node (node (lf 6375596047) (lf 1008913529518686238) (lf 6375596047) (lf 6375596047)) (node (lf 139100905971885) (lf 8412426952121298173980) (lf 139100905971885) (lf 139100905971885)) (node (lf 1135030265628426396) (lf 8707863079980758712334) (lf 1135030265628426396) (lf 1135030265628426396)) (lf 3162371))) (node (node (node (lf 9463472261) (lf 3375425) (lf 9463472261) (lf 9463472261)) (node (lf 6912598055) (lf 963875882702389312) (lf 6912598055) (lf 6912598055)) (node (lf 8412634141899923931268) (lf 900825490133680192) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906726115) (lf 8707863089876363362336) (lf 15906726115) (lf 15906726115))) (node (node (lf 9961593105864873598982) (lf 3408249) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 104465417232526) (lf 1144037463741677664) (lf 104465417232526) (lf 104465417232526)) (node (lf 6375989319) (lf 7305793433487435923464) (lf 6375989319) (lf 6375989319)) (node (lf 16980582645) (lf 114362363281476) (lf 16980582645) (lf 16980582645))) (node (node (lf 10268893321) (lf 878307490654584856) (lf 10268893321) (lf 10268893321)) (node (lf 8120639529) (lf 16644407416) (lf 8120639529) (lf 8120639529)) (node (lf 14430036119) (lf 9445732841830971326476) (lf 14430036119) (lf 14430036119)) (lf 1153061709118423230)) (node (node (lf 18144022470681) (lf 1008898684836642856) (lf 18144022470681) (lf 18144022470681)) (node (lf 8523341883) (lf 7084387479601361141788) (lf 8523341883) (lf 8523341883)) (node (lf 9371954918370892693662) (lf 6936714443421567451156) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3326217))) (node (node (node (lf 4764852231) (lf 3260747) (lf 4764852231) (lf 4764852231)) (node (lf 31339370061833) (lf 963880284506996808) (lf 31339370061833) (lf 31339370061833)) (node (lf 44535120453701) (lf 8855446067257749012544) (lf 44535120453701) (lf 44535120453701)) (node (lf 132507057823917) (lf 9445615761434799013924) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 46731190509587) (lf 3441023) (lf 46731190509587) (lf 46731190509587)) (node (lf 132504104607919) (lf 1144050657881211000) (lf 132504104607919) (lf 132504104607919)) (node (lf 1513271052884099144) (lf 1114120) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 16712114361) (lf 9445732873716808532038) (lf 16712114361) (lf 16712114361))) (node (node (lf 1270064576834289692) (lf 1143997877564981272) (lf 1270064576834289692) (lf 1270064576834289692)) (node (lf 12752224443) (lf 136351925076026) (lf 12752224443) (lf 12752224443)) (node (lf 14295834777) (lf 6051252710184853962766) (lf 14295834777) (lf 14295834777)) (lf 70926889590849)) (node (node (lf 123705863954589) (lf 117659288035414) (lf 123705863954589) (lf 123705863954589)) (node (lf 35738356162593) (lf 8265105201110486532124) (lf 35738356162593) (lf 35738356162593)) (node (lf 17248821471) (lf 107762072190996) (lf 17248821471) (lf 17248821471)) (lf 3277077)))) (node (node (node (node (lf 9518817198302440767492) (lf 3375401) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 124255955353763) (lf 954862086377865268) (lf 124255955353763) (lf 124255955353763)) (node (lf 141300197728417) (lf 8855220868584682405918) (lf 141300197728417) (lf 141300197728417)) (node (lf 15504007331) (lf 90170691190816) (lf 15504007331) (lf 15504007331))) (node (node (lf 92919001325703) (lf 3211615) (lf 92919001325703) (lf 92919001325703)) (node (lf 103915728511141) (lf 1035944475614822484) (lf 103915728511141) (lf 103915728511141)) (node (lf 1679555) (lf 7231763262812585050120) (lf 1679555) (lf 1679555)) (node (lf 140753663525040) (lf 107763951239216) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 7822230220957885309060) (lf 13423370312) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 134702859460773) (lf 136349911810076) (lf 134702859460773) (lf 134702859460773)) (node (lf 46734814781461) (lf 87970325725196) (lf 46734814781461) (lf 46734814781461)) (node (lf 70926889607277) (lf 1933420) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 103914386137229) (lf 1116999920441557020) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115557187757) (lf 138553498501216) (lf 106115557187757) (lf 106115557187757)) (node (lf 16846151899) (lf 107761669537806) (lf 16846151899) (lf 16846151899)) (lf 141304224686273))) (node (node (node (lf 7158066364012550996100) (lf 3473717) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 99517413499013) (lf 900827140340645946) (lf 99517413499013) (lf 99517413499013)) (node (lf 1728707) (lf 9371954888128416448552) (lf 1728707) (lf 1728707)) (node (lf 1062975421309026468) (lf 107762877497376) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 147336437276676) (lf 3195245) (lf 147336437276676) (lf 147336437276676)) (node (lf 1433647) (lf 1144031962425442390) (lf 1433647) (lf 1433647)) (node (lf 15906513101) (lf 9445453616455050592264) (lf 15906513101) (lf 15906513101)) (node (lf 137455329886418) (lf 107764756545596) (lf 137455329886418) (lf 137455329886418))) (node (node (lf 18143619768329) (lf 17047249022) (lf 18143619768329) (lf 18143619768329)) (node (lf 1564823) (lf 125355600674856) (lf 1564823) (lf 1564823)) (node (lf 16443416773) (lf 9445615748240659480588) (lf 16443416773) (lf 16443416773)) (lf 16980549821)) (node (node (lf 105014166282383) (lf 1080971123556745246) (lf 105014166282383) (lf 105014166282383)) (node (lf 9298023808194401697964) (lf 774711505353768988) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 69825498701855) (lf 140747018862606) (lf 69825498701855) (lf 69825498701855)) (lf 3293443))) (node (node (node (lf 10000375941) (lf 3178821) (lf 10000375941) (lf 10000375941)) (node (lf 15503532199) (lf 1026927930309902400) (lf 15503532199) (lf 15503532199)) (node (lf 56630687899719) (lf 1144024268058640456) (lf 56630687899719) (lf 56630687899719)) (node (lf 62129722712165) (lf 140748226822176) (lf 62129722712165) (lf 62129722712165))) (node (node (lf 927837190347636870) (lf 3506553) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 35737416622121) (lf 1135032463510175844) (lf 35737416622121) (lf 35737416622121)) (node (lf 14966989007) (lf 107761266884616) (lf 14966989007) (lf 14966989007)) (node (lf 16980549861) (lf 8707863109667572662340) (lf 16980549861) (lf 16980549861))) (node (node (lf 10268876937) (lf 954870333587488792) (lf 10268876937) (lf 10268876937)) (node (lf 12416622745) (lf 105564793733166) (lf 12416622745) (lf 12416622745)) (node (lf 16711868629) (lf 129751768203276) (lf 16711868629) (lf 16711868629)) (lf 70927023841401)) (node (node (lf 53330676293663) (lf 1135014319756378152) (lf 53330676293663) (lf 53330676293663)) (node (lf 12953575611) (lf 9150422815860589019164) (lf 12953575611) (lf 12953575611)) (node (lf 53332689952801) (lf 90169885884436) (lf 53332689952801) (lf 53332689952801)) (lf 3260685))) (node (node (node (lf 11208302727) (lf 3211601) (lf 11208302727) (lf 11208302727)) (node (lf 92919941079177) (lf 1026930679290298440) (lf 92919941079177) (lf 92919941079177)) (node (lf 13490512069) (lf 9372081002112122585152) (lf 13490512069) (lf 13490512069)) (node (lf 9298240007368016167084) (lf 114360215797796) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 46732801187861) (lf 13087473688) (lf 46732801187861) (lf 46732801187861)) (node (lf 132504104607913) (lf 98966247473176) (lf 132504104607913) (lf 132504104607913)) (node (lf 8855446076609906966728) (lf 7231763265011608305676) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 8523849851) (lf 129755660517446) (lf 8523849851) (lf 8523849851))) (node (node (lf 2214830101) (lf 878294296783290396) (lf 2214830101) (lf 2214830101)) (node (lf 16778772667) (lf 125357211287616) (lf 16778772667) (lf 16778772667)) (node (lf 16711950489) (lf 87970459942926) (lf 16711950489) (lf 16711950489)) (lf 70926621089889)) (node (node (lf 106113677893785) (lf 125357413204068) (lf 106113677893785) (lf 106113677893785)) (node (lf 70922862567457) (lf 8855446047466539712540) (lf 70922862567457) (lf 70922862567457)) (node (lf 1843409) (lf 7674737328758622568468) (lf 1843409) (lf 1843409)) (lf 3522841)))) (node (node (node (node (lf 1335429) (lf 3506473) (lf 1335429) (lf 1335429)) (node (lf 55528894308389) (lf 1008913530995081268) (lf 55528894308389) (lf 55528894308389)) (node (lf 141300197630113) (lf 954857690277511208) (lf 141300197630113) (lf 141300197630113)) (node (lf 64328745918533) (lf 7674638256163890004000) (lf 64328745918533) (lf 64328745918533))) (node (node (lf 756688309476966532) (lf 3490145) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 130304812916909) (lf 1135023667417153620) (lf 130304812916909) (lf 130304812916909)) (node (lf 1695939) (lf 78074452492296) (lf 1695939) (lf 1695939)) (node (lf 1153054011597390000) (lf 114361021104176) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 2080563219) (lf 14362894422) (lf 2080563219) (lf 2080563219)) (node (lf 1098981675520925860) (lf 95668115193886) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 12544308434414017740820) (lf 7305649320498383061004) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 14020102025499227619388)) (node (node (lf 846764701413179532) (lf 810734803673841694) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 139100906021037) (lf 136355548954736) (lf 139100906021037) (lf 139100906021037)) (node (lf 16980386005) (lf 108861181181966) (lf 16980386005) (lf 16980386005)) (lf 141303956119745))) (node (node (node (lf 2483101701) (lf 3408183) (lf 2483101701) (lf 2483101701)) (node (lf 8412526040113757855906) (lf 1080971125435793466) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 11953940565910847266882) (lf 1080959579624177710) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 196819494387750) (lf 108862389141536) (lf 196819494387750) (lf 196819494387750))) (node (node (lf 918828891447050372) (lf 3285391) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 3154436111) (lf 1035951072684589152) (lf 3154436111) (lf 3154436111)) (node (lf 13758931085) (lf 9445471630853560107016) (lf 13758931085) (lf 13758931085)) (node (lf 8121131093) (lf 122058407919676) (lf 8121131093) (lf 8121131093))) (node (node (lf 10330320810210796666888) (lf 878288798956634136) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 4362543157) (lf 12483657786) (lf 4362543157) (lf 4362543157)) (node (lf 1540282755446358086) (lf 8191291194421656813580) (lf 1540282755446358086) (lf 1540282755446358086)) (lf 1720445434923532350)) (node (node (lf 122608365592719) (lf 107213927809064) (lf 122608365592719) (lf 122608365592719)) (node (lf 9298023808193998979228) (lf 837764099160358940) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 140202833862871) (lf 6936696429023057936404) (lf 140202833862871) (lf 140202833862871)) (lf 3482023))) (node (node (node (lf 13221666949) (lf 3293509) (lf 13221666949) (lf 13221666949)) (node (lf 15503581351) (lf 1116999922857476160) (lf 15503581351) (lf 15503581351)) (node (lf 98531217821732469624815622) (lf 1144037462198173792) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1639378441600868458) (lf 8191147092427720228900) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 172051) (lf 3375485) (lf 172051) (lf 172051)) (node (lf 1369155862660497448) (lf 1135033563021803622) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 14966972559) (lf 108860778528776) (lf 14966972559) (lf 14966972559)) (node (lf 16443547829) (lf 1605700) (lf 16443547829) (lf 16443547829))) (node (node (lf 12416458905) (lf 1026904287253135384) (lf 12416458905) (lf 12416458905)) (node (lf 16711688377) (lf 109963242962996) (lf 16711688377) (lf 16711688377)) (node (lf 15101255833) (lf 6493920524759159963662) (lf 15101255833) (lf 15101255833)) (lf 70927023808625)) (node (node (lf 53330676293657) (lf 98967590363188) (lf 53330676293657) (lf 53330676293657)) (node (lf 12819325087) (lf 8855301932278463594524) (lf 12819325087) (lf 12819325087)) (node (lf 1585337444088922144) (lf 96766955749396) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 3211535))) (node (node (node (lf 13355835527) (lf 3342673) (lf 13355835527) (lf 13355835527)) (node (lf 101716168319113) (lf 1117002671837872200) (lf 101716168319113) (lf 101716168319113)) (node (lf 13490512009) (lf 9372063005305799114848) (lf 13490512009) (lf 13490512009)) (node (lf 9298240007367613317292) (lf 122056797306916) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 99516071190675) (lf 13087522846) (lf 99516071190675) (lf 99516071190675)) (node (lf 1080969475564880044) (lf 86871887822876) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1080987069898670280) (lf 9445372553860781031436) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 8255266875) (lf 122059750096976) (lf 8255266875) (lf 8255266875))) (node (node (lf 4093878293) (lf 837755301926486044) (lf 4093878293) (lf 4093878293)) (node (lf 33539064504349) (lf 139650862661696) (lf 33539064504349) (lf 33539064504349)) (node (lf 1117015867253227672) (lf 90169483231246) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 141304359002361)) (node (node (lf 864779649745649816) (lf 138551552737404) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 96718788228421268288241712) (lf 8855464061865049227292) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 15101206689) (lf 114359142055956) (lf 15101206689) (lf 15101206689)) (lf 3277083))))) (node (node (node (node (node (lf 286725) (lf 3211553) (lf 286725) (lf 286725)) (node (lf 1008911880453062808) (lf 1008913530592428078) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 141300197744829) (lf 9298239962830412316700) (lf 141300197744829) (lf 141300197744829)) (node (lf 141302345375905) (lf 129752305074196) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 22541666164743) (lf 3539285) (lf 22541666164743) (lf 22541666164743)) (node (lf 828755251310133384) (lf 963886877818667092) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 936859236700815496) (lf 7674476113383164837896) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 70926083956785) (lf 9445795905419894161444) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 117110136316053) (lf 13087653934) (lf 117110136316053) (lf 117110136316053)) (node (lf 11363716799950966136868) (lf 102265050841116) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 6107619411) (lf 81373255860236) (lf 6107619411) (lf 6107619411)) (node (lf 17114816747) (lf 129756331606096) (lf 17114816747) (lf 17114816747))) (node (node (lf 33537050976269) (lf 954870333855924252) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723839311901) (lf 139651399532616) (lf 68723839311901) (lf 68723839311901)) (node (lf 778331) (lf 8707655914397899292686) (lf 778331) (lf 778331)) (lf 141304358969537))) (node (node (node (lf 1597575) (lf 3440943) (lf 1597575) (lf 1597575)) (node (lf 99517145063587) (lf 1080971125033140276) (lf 99517145063587) (lf 99517145063587)) (node (lf 9445602264933327044768) (lf 7084387486198430908456) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 130307497681061) (lf 8191201133424225517600) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 900812294652502148) (lf 3359079) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 130304812884109) (lf 1026938372113596502) (lf 130304812884109) (lf 130304812884109)) (node (lf 1925315) (lf 7674512142180183867400) (lf 1925315) (lf 1925315)) (node (lf 1666398940121808978) (lf 129754184122416) (lf 1666398940121808978) (lf 1666398940121808978))) (node (node (lf 10671546515) (lf 16107266160) (lf 10671546515) (lf 10671546515)) (node (lf 516135) (lf 125354929586206) (lf 516135) (lf 516135)) (node (lf 14295916693) (lf 96766418878476) (lf 14295916693) (lf 14295916693)) (lf 16980598973)) (node (node (lf 18144022421519) (lf 963857191004717086) (lf 18144022421519) (lf 18144022421519)) (node (lf 139101174472877) (lf 6862900449926877265948) (lf 139101174472877) (lf 139101174472877)) (node (lf 1135030266031145116) (lf 114358739402766) (lf 1135030266031145116) (lf 1135030266031145116)) (lf 9482770506746634698944))) (node (node (node (lf 2483200005) (lf 3277117) (lf 2483200005) (lf 2483200005)) (node (lf 1368103) (lf 900827140743299136) (lf 1368103) (lf 1368103)) (node (lf 125908377215173) (lf 864793394579767354) (lf 125908377215173) (lf 125908377215173)) (node (lf 127008761233574) (lf 114359947362336) (lf 127008761233574) (lf 127008761233574))) (node (node (lf 1216014782356905990) (lf 3506547) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 855780697969049742) (lf 1135030260728823904) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 5436465223) (lf 7231970428395444469768) (lf 5436465223) (lf 5436465223)) (node (lf 7852564565) (lf 108864805060676) (lf 7852564565) (lf 7852564565))) (node (node (lf 88520954929301) (lf 837753102903230488) (lf 88520954929301) (lf 88520954929301)) (node (lf 4362543129) (lf 15033794656) (lf 4362543129) (lf 4362543129)) (node (lf 14430134471) (lf 122055186694156) (lf 14430134471) (lf 14430134471)) (lf 141304358756543)) (node (node (lf 8191210140627843072142) (lf 954855489308098600) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8523358271) (lf 7084360458003596869660) (lf 8523358271) (lf 8523358271)) (node (lf 8265145767599913156766) (lf 87970862596116) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3211529))) (node (node (node (lf 1543577607) (lf 3162443) (lf 1543577607) (lf 1543577607)) (node (lf 26940786663433) (lf 954873081494143048) (lf 26940786663433) (lf 26940786663433)) (node (lf 8486466154191170060422) (lf 8855446060660679245876) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 130307900350637) (lf 107763145932836) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 115458788458643) (lf 3359103) (lf 115458788458643) (lf 115458788458643)) (node (lf 132503030849709) (lf 1144046256076603504) (lf 132503030849709) (lf 132503030849709)) (node (lf 62128917192777) (lf 122054918258696) (lf 62128917192777) (lf 62128917192777)) (node (lf 206716307144760) (lf 114362497499206) (lf 206716307144760) (lf 206716307144760))) (node (node (lf 6107389971) (lf 1116999920173121560) (lf 6107389971) (lf 6107389971)) (node (lf 4228358203) (lf 109963645616186) (lf 4228358203) (lf 4228358203)) (node (lf 16711950549) (lf 8707529813608332689422) (lf 16711950549) (lf 16711950549)) (lf 70927023611969)) (node (node (lf 10625756967207516209176) (lf 109964250415176) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 9371810785588751483038) (lf 8412670146501176623132) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 17248821471) (lf 103364025614356) (lf 17248821471) (lf 17248821471)) (lf 3178773)))) (node (node (node (node (lf 286739) (lf 3227941) (lf 286739) (lf 286739)) (node (lf 811043) (lf 864790093830291508) (lf 811043) (lf 811043)) (node (lf 106115557171361) (lf 9372080982320913285148) (lf 106115557171361) (lf 106115557171361)) (node (lf 15504023779) (lf 140747421515796) (lf 15504023779) (lf 15504023779))) (node (node (lf 9740205152082650513412) (lf 3473751) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 163834346455074) (lf 1026937272601968724) (lf 163834346455074) (lf 163834346455074)) (node (lf 876635) (lf 5460875831733246869512) (lf 876635) (lf 876635)) (node (lf 132507057660081) (lf 8191237171017337569328) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 7822230220957885309074) (lf 12886040640) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 103916265447573) (lf 123155772080156) (lf 103916265447573) (lf 103916265447573)) (node (lf 14430134419) (lf 7305631306099873546252) (lf 14430134419) (lf 14430134419)) (node (lf 16846119099) (lf 140752387571806) (lf 16846119099) (lf 16846119099))) (node (node (lf 103914654638221) (lf 1035935127148740636) (lf 103914654638221) (lf 103914654638221)) (node (lf 11658900734477227950108) (lf 139652339056726) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 1794259) (lf 103363622961166) (lf 1794259) (lf 1794259)) (lf 141304224751857))) (node (node (node (lf 1335443) (lf 3309873) (lf 1335443) (lf 1335443)) (node (lf 125905692598437) (lf 1144021519816441908) (lf 125905692598437) (lf 125905692598437)) (node (lf 680003) (lf 9371810772940340330536) (lf 680003) (lf 680003)) (node (lf 130307497435301) (lf 7305793446681575456800) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 147336437276676) (lf 3506535) (lf 147336437276676) (lf 147336437276676)) (node (lf 1062952877965025420) (lf 1080981571400237142) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 8634058124478226382986) (lf 7674566185375712411656) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 2056419) (lf 7305793462074738245692) (lf 2056419) (lf 2056419))) (node (node (lf 14429642887) (lf 16912572540) (lf 14429642887) (lf 14429642887)) (node (lf 1515687) (lf 11544100904) (lf 1515687) (lf 1515687)) (node (lf 16443416773) (lf 7305793435686459179020) (lf 16443416773) (lf 16443416773)) (lf 17249050813)) (node (node (lf 86441664369572614550765582) (lf 1026907585788018718) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 139100905971869) (lf 9150296715071022415900) (lf 139100905971869) (lf 139100905971869)) (node (lf 1826911) (lf 122055320911886) (lf 1826911) (lf 1826911)) (lf 3195139))) (node (node (node (lf 10000343173) (lf 3440961) (lf 10000343173) (lf 10000343173)) (node (lf 11342766243) (lf 1008911878976176192) (lf 11342766243) (lf 11342766243)) (node (lf 8412670170696942895236) (lf 1008911881190768704) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16846266603) (lf 122056528871456) (lf 16846266603) (lf 16846266603))) (node (node (lf 113811198828687) (lf 3424633) (lf 113811198828687) (lf 113811198828687)) (node (lf 855780697969049742) (lf 1035953271707844708) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 5302181903) (lf 8191237149027105013768) (lf 5302181903) (lf 5302181903)) (node (lf 16712114405) (lf 114362363281476) (lf 16712114405) (lf 16712114405))) (node (node (lf 88520954912905) (lf 900803497686532120) (lf 88520954912905) (lf 88520954912905)) (node (lf 8120639513) (lf 16912842876) (lf 8120639513) (lf 8120639513)) (node (lf 122609976631495) (lf 129751768203276) (lf 122609976631495) (lf 122609976631495)) (lf 140754602934462)) (node (node (lf 35736342749213) (lf 1008913530189774888) (lf 35736342749213) (lf 35736342749213)) (node (lf 4228243487) (lf 7379535384781250838556) (lf 4228243487) (lf 4228243487)) (node (lf 9371950412022486253726) (lf 7231862348601457147924) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3178765))) (node (node (node (lf 4764917767) (lf 3293515) (lf 4764917767) (lf 4764917767)) (node (lf 10920724719606218145828) (lf 1008916277022687304) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 40136939708425) (lf 9298239982621621616704) (lf 40136939708425) (lf 40136939708425)) (node (lf 139104396091565) (lf 108862657576996) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 29139004497941) (lf 3506559) (lf 29139004497941) (lf 29139004497941)) (node (lf 106114751766697) (lf 1144052853146370172) (lf 106114751766697) (lf 106114751766697)) (node (lf 1513271053890756686) (lf 140746616209416) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 17249018041) (lf 129755660517446) (lf 17249018041) (lf 17249018041))) (node (node (lf 1270064576834273298) (lf 1144021517937393688) (lf 1270064576834273298) (lf 1270064576834273298)) (node (lf 137451705696443) (lf 138550948364346) (lf 137451705696443) (lf 137451705696443)) (node (lf 16711852185) (lf 6936696425724523053070) (lf 16711852185) (lf 16711852185)) (lf 70926889525345)) (node (node (lf 106113677910169) (lf 123156846174304) (lf 106113677910169) (lf 106113677910169)) (node (lf 35738222010417) (lf 9150548916650155622428) (lf 35738222010417) (lf 35738222010417)) (node (lf 15101321377) (lf 8707745989688981749780) (lf 15101321377) (lf 15101321377)) (lf 3375385)))) (node (node (node (node (lf 1106053) (lf 3408169) (lf 1106053) (lf 1106053)) (node (lf 1351717) (lf 954870335466537012) (lf 1351717) (lf 1351717)) (node (lf 106115288670369) (lf 8265006123018195828766) (lf 106115288670369) (lf 106115288670369)) (node (lf 8634112179769926238370) (lf 90170691190816) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 110511187370119) (lf 3318163) (lf 110511187370119) (lf 110511187370119)) (node (lf 97318390243469) (lf 1080980468130512980) (lf 97318390243469) (lf 97318390243469)) (node (lf 1794253) (lf 8190993954647226564616) (lf 1794253) (lf 1794253)) (node (lf 132506990543024) (lf 108863462883376) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 1237015) (lf 14228217940) (lf 1237015) (lf 1237015)) (node (lf 134702859460757) (lf 138548935098396) (lf 134702859460757) (lf 134702859460757)) (node (lf 64327135043605) (lf 8707583855704349605900) (lf 64327135043605) (lf 64327135043605)) (node (lf 70926889492541) (lf 140753327095916) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 10537312397) (lf 1134992877333479452) (lf 10537312397) (lf 10537312397)) (node (lf 106115557187741) (lf 139653010145376) (lf 106115557187741) (lf 106115557187741)) (node (lf 15101288605) (lf 8707745986390446866446) (lf 15101288605) (lf 15101288605)) (lf 141304224555201))) (node (node (node (lf 1089541) (lf 3506485) (lf 1089541) (lf 1089541)) (node (lf 125906229502117) (lf 954865384912748602) (lf 125906229502117) (lf 125906229502117)) (node (lf 1859779) (lf 9298275998224501112872) (lf 1859779) (lf 1859779)) (node (lf 1099004218327990436) (lf 8707745996286051516448) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 95118293049477) (lf 3244397) (lf 95118293049477) (lf 95118293049477)) (node (lf 3288719399) (lf 1144031966183538774) (lf 3288719399) (lf 3288719399)) (node (lf 14027432077) (lf 7231862342004387381256) (lf 14027432077) (lf 14027432077)) (node (lf 2007157) (lf 108864268189756) (lf 2007157) (lf 2007157))) (node (node (lf 18143619751945) (lf 702645114081869848) (lf 18143619751945) (lf 18143619751945)) (node (lf 1368215) (lf 131952670539816) (lf 1368215) (lf 1368215)) (node (lf 14295802005) (lf 108861046964236) (lf 14295802005) (lf 14295802005)) (lf 16980484285)) (node (node (lf 122606352326799) (lf 1144001176099864606) (lf 122606352326799) (lf 122606352326799)) (node (lf 9298023808194401697948) (lf 7084306414808068325404) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 69825364418591) (lf 129751902421006) (lf 69825364418591) (lf 69825364418591)) (lf 3318163))) (node (node (node (lf 11074117765) (lf 3195205) (lf 11074117765) (lf 11074117765)) (node (lf 11745419427) (lf 1035933476740448320) (lf 11745419427) (lf 11745419427)) (node (lf 98531217821735768226848834) (lf 1117009267364134996) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 68727060930661) (lf 129753110380576) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 927837191354310794) (lf 3539321) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 62125695688745) (lf 1144039662764933220) (lf 62125695688745) (lf 62125695688745)) (node (lf 14027448463) (lf 9445615746041636225032) (lf 14027448463) (lf 14027448463)) (node (lf 16980549845) (lf 122058944790596) (lf 16980549845) (lf 16980549845))) (node (node (lf 12416393365) (lf 963853892469833752) (lf 12416393365) (lf 12416393365)) (node (lf 16711622837) (lf 131953073193006) (lf 16711622837) (lf 16711622837)) (node (lf 14430150809) (lf 9445795892225754628108) (lf 14430150809) (lf 14430150809)) (lf 70927023841393)) (node (node (lf 35736342732825) (lf 1144006673658003496) (lf 35736342732825) (lf 35736342732825)) (node (lf 12953575599) (lf 9297996768450533867548) (lf 12953575599) (lf 12953575599)) (node (lf 70925010329633) (lf 8707601874500905631764) (lf 70925010329633) (lf 70925010329633)) (lf 3293453))) (node (node (node (lf 13355786375) (lf 3244369) (lf 13355786375) (lf 13355786375)) (node (lf 97318121824393) (lf 1035937874786959432) (lf 97318121824393) (lf 97318121824393)) (node (lf 110514274869385) (lf 9150666047623862812768) (lf 110514274869385) (lf 110514274869385)) (node (lf 8855504637150434525356) (lf 114360215797796) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 83417800140907063963435012) (lf 10470121500) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 864788446912544936) (lf 109961363914776) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1008921229322191048) (lf 7674485122781442850828) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 8389615707) (lf 140750776959046) (lf 8389615707) (lf 8389615707))) (node (node (lf 2214830093) (lf 94568470110236) (lf 2214830093) (lf 2214830093)) (node (lf 1548349) (lf 131954281152576) (lf 1548349) (lf 1548349)) (node (lf 16711753881) (lf 8707583856803861233678) (lf 16711753881) (lf 16711753881)) (lf 70926621089857)) (node (node (lf 123705863938201) (lf 131952939196528) (lf 123705863938201) (lf 123705863938201)) (node (lf 35737953509409) (lf 9150593952646429409308) (lf 35737953509409) (lf 35737953509409)) (node (lf 2105569) (lf 108861583835156) (lf 2105569) (lf 2105569)) (lf 3162395)))) (node (node (node (node (lf 1597573) (lf 3162411) (lf 1597573) (lf 1597573)) (node (lf 10773132748219717271556) (lf 1026919680415924276) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 7121298999747529801888) (lf 1008900885806055464) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 59930162274341) (lf 96767761055776) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 900803497552822404) (lf 3514795) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 130304007577741) (lf 1144030862913814612) (lf 130304007577741) (lf 130304007577741)) (node (lf 1794255) (lf 9445372551661757775880) (lf 1794255) (lf 1794255)) (node (lf 958547) (lf 114361021104176) (lf 958547) (lf 958547))) (node (node (lf 5838725143) (lf 15033524320) (lf 5838725143) (lf 5838725143)) (node (lf 1098981675520925844) (lf 105563719991326) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 1531287650685190164) (lf 90169349013516) (lf 1531287650685190164) (lf 1531287650685190164)) (lf 141304224768237)) (node (node (lf 1302559) (lf 864777999202385950) (lf 1302559) (lf 1302559)) (node (lf 106115557138605) (lf 138554572243056) (lf 106115557138605) (lf 106115557138605)) (node (lf 16980385949) (lf 108861181181966) (lf 16980385949) (lf 16980385949)) (lf 141303419248833))) (node (node (node (lf 4630585349) (lf 3424567) (lf 4630585349) (lf 4630585349)) (node (lf 8412490009117514285188) (lf 1135009370007896122) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 11953868501719538221060) (lf 837768498280611892) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15503999174) (lf 108862389141536) (lf 15503999174) (lf 15503999174))) (node (node (lf 918828892453707914) (lf 3441009) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 4228243471) (lf 1080987065200279648) (lf 4228243471) (lf 4228243471)) (node (lf 1941709) (lf 7674638242969750470664) (lf 1941709) (lf 1941709)) (node (lf 8121131061) (lf 129754989428796) (lf 8121131061) (lf 8121131061))) (node (node (lf 10330428900450345598996) (lf 94568201674776) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 3825639465) (lf 12886310976) (lf 3825639465) (lf 3825639465)) (node (lf 1540282755446358038) (lf 114358605185036) (lf 1540282755446358038) (lf 1540282755446358038)) (lf 14093889002893577273406)) (node (node (lf 855771900802154638) (lf 810740301231980584) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 1564735) (lf 954857689472204828) (lf 1564735) (lf 1564735)) (node (lf 123710025162911) (lf 7231844334202947633172) (lf 123710025162911) (lf 123710025162911)) (lf 3514795))) (node (node (node (lf 13221798021) (lf 3342661) (lf 13221798021) (lf 13221798021)) (node (lf 15503515783) (lf 1135012668542779456) (lf 15503515783) (lf 15503515783)) (node (lf 127008023060679) (lf 1144050656337707128) (lf 127008023060679) (lf 127008023060679)) (node (lf 1639378441399517284) (lf 8707655926492527198244) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 188435) (lf 3391869) (lf 188435) (lf 188435)) (node (lf 1369155863667154990) (lf 1144040758518464614) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 999913480378695822) (lf 9445624753240890982408) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 16443416757) (lf 140750642741316) (lf 16443416757) (lf 16443416757))) (node (node (lf 12416393353) (lf 1026927927625547800) (lf 12416393353) (lf 12416393353)) (node (lf 12416524441) (lf 125356405981236) (lf 12416524441) (lf 12416524441)) (node (lf 16711868617) (lf 6936642382528994508814) (lf 16711868617) (lf 16711868617)) (lf 70927023808609)) (node (node (lf 10625612834976808796184) (lf 107214464712756) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 17114325179) (lf 9298023790048298139676) (lf 17114325179) (lf 17114325179)) (node (lf 12987084341976450596896) (lf 8707655917696434176020) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3244303))) (node (node (node (lf 13355901063) (lf 3227987) (lf 13355901063) (lf 13355901063)) (node (lf 101716705222793) (lf 1135017066589290568) (lf 101716705222793) (lf 101716705222793)) (node (lf 14027399365) (lf 9372081032898448162936) (lf 14027399365) (lf 14027399365)) (node (lf 1974385) (lf 129753378816036) (lf 1974385) (lf 1974385))) (node (node (lf 117108525670547) (lf 11275427880) (lf 117108525670547) (lf 117108525670547)) (node (lf 1080969475564880040) (lf 92369446043676) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 1080987069898653896) (lf 5903624713299868942348) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 17114833147) (lf 9445732879214366670928) (lf 17114833147) (lf 17114833147))) (node (node (lf 4093878285) (lf 837755297094647836) (lf 4093878285) (lf 4093878285)) (node (lf 68723570860085) (lf 123158724870216) (lf 68723570860085) (lf 68723570860085)) (node (lf 1117010369560772760) (lf 8707601871202370748430) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 141304359002353)) (node (node (lf 1008894837821505688) (lf 139649520590974) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 96718788228421268288241696) (lf 9150611967044938924060) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 17248821409) (lf 114359142055956) (lf 17248821409) (lf 17248821409)) (lf 3293467))))) (node (node (node (node (node (lf 548869) (lf 3277089) (lf 548869) (lf 548869)) (node (lf 1335331) (lf 1035935128356700206) (lf 1335331) (lf 1335331)) (node (lf 106115691323553) (lf 9372026939125384740892) (lf 106115691323553) (lf 106115691323553)) (node (lf 1859683) (lf 1212436) (lf 1859683) (lf 1859683))) (node (node (lf 40134926082057) (lf 3359063) (lf 40134926082057) (lf 40134926082057)) (node (lf 828759099802173576) (lf 963886881576763476) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 647235) (lf 76974940848136) (lf 647235) (lf 647235)) (node (lf 1657395039200706608) (lf 140748495257636) (lf 1657395039200706608) (lf 1657395039200706608))) (node (node (lf 117110136348821) (lf 12080734260) (lf 117110136348821) (lf 117110136348821)) (node (lf 11363716799950966136852) (lf 105563585773596) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 102157552558725185994768402) (lf 8707529812508821061644) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 17114816731) (lf 140751448047696) (lf 17114816731) (lf 17114816731))) (node (node (lf 88521223348365) (lf 963856091493089308) (lf 88521223348365) (lf 88521223348365)) (node (lf 68723570810909) (lf 131955623329876) (lf 68723570810909) (lf 68723570810909)) (node (lf 745555) (lf 96766553096206) (lf 745555) (lf 745555)) (lf 141304358904033))) (node (node (node (lf 1204363) (lf 3178801) (lf 1204363) (lf 1204363)) (node (lf 99517413499043) (lf 1135006071473012788) (lf 99517413499043) (lf 99517413499043)) (node (lf 9445602263833815416992) (lf 8265006128515753967656) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 125909316706469) (lf 103364830920736) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1155211) (lf 3408231) (lf 1155211) (lf 1155211)) (node (lf 846773498580074636) (lf 1026938375871692886) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1925339) (lf 8191020976244990836744) (lf 1925339) (lf 1925339)) (node (lf 2056437) (lf 1441840) (lf 2056437) (lf 2056437))) (node (node (lf 14429642899) (lf 16107724912) (lf 14429642899) (lf 14429642899)) (node (lf 516119) (lf 131951999451166) (lf 516119) (lf 516119)) (node (lf 1745093) (lf 7231970430594467725324) (lf 1745093) (lf 1745093)) (lf 141304224719085)) (node (node (lf 52229017165839) (lf 963877533244899358) (lf 52229017165839) (lf 52229017165839)) (node (lf 139101174472861) (lf 7895918118056491204636) (lf 139101174472861) (lf 139101174472861)) (node (lf 1135030266031079580) (lf 9445669792535699652622) (lf 1135030266031079580) (lf 1135030266031079580)) (lf 9482770504547611443392))) (node (node (node (lf 4630683653) (lf 3309885) (lf 4630683653) (lf 4630683653)) (node (lf 3154452519) (lf 954868683447631936) (lf 3154452519) (lf 3154452519)) (node (lf 8412670172896167502018) (lf 954865387127341114) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925227) (lf 9445669802431304302624) (lf 1925227) (lf 1925227))) (node (node (lf 1216014783430647814) (lf 3252619) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 104465417232550) (lf 1135030264486920288) (lf 104465417232550) (lf 104465417232550)) (node (lf 6376005711) (lf 103363220307976) (lf 6376005711) (lf 6376005711)) (node (lf 7852564533) (lf 108864805060676) (lf 7852564533) (lf 7852564533))) (node (node (lf 10268893333) (lf 878304192119652376) (lf 10268893333) (lf 10268893333)) (node (lf 8120705081) (lf 15302230116) (lf 8120705081) (lf 8120705081)) (node (lf 14967038151) (lf 8707863078881247084556) (lf 14967038151) (lf 14967038151)) (lf 140754603163870)) (node (node (lf 999903581552427150) (lf 954870334661230632) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 4228341807) (lf 7379508363183486566428) (lf 4228341807) (lf 4228341807)) (node (lf 9371954918371161194654) (lf 8707583860102396117012) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3227913))) (node (node (node (lf 2617319431) (lf 3195211) (lf 2617319431) (lf 2617319431)) (node (lf 26940786647049) (lf 954873085252239432) (lf 26940786647049) (lf 26940786647049)) (node (lf 8486466157489704943750) (lf 9371810782835944980538) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 139104127639725) (lf 8707745998485074772004) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1220629) (lf 3383707) (lf 1220629) (lf 1220629)) (node (lf 106114751783081) (lf 1144046259834699888) (lf 106114751783081) (lf 106114751783081)) (node (lf 12396716473473078771784) (lf 122054918258696) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 206716776947768) (lf 122059079008326) (lf 206716776947768) (lf 206716776947768))) (node (node (lf 1270046982769180690) (lf 1134990678310223896) (lf 1270046982769180690) (lf 1270046982769180690)) (node (lf 499771) (lf 123157785346106) (lf 499771) (lf 499771)) (node (lf 15101239449) (lf 81373390077966) (lf 15101239449) (lf 15101239449)) (lf 70926889590897)) (node (node (lf 88521357631641) (lf 116559776407636) (lf 88521357631641) (lf 88521357631641)) (node (lf 1581121) (lf 8855392004271011168284) (lf 1581121) (lf 1581121)) (node (lf 15101321377) (lf 103364025614356) (lf 15101321377) (lf 15101321377)) (lf 3195157)))) (node (node (node (node (lf 548883) (lf 3309861) (lf 548883) (lf 548883)) (node (lf 11208532131) (lf 900818890849321012) (lf 11208532131) (lf 11208532131)) (node (lf 106115557105825) (lf 954857689606422558) (lf 106115557105825) (lf 106115557105825)) (node (lf 15772459235) (lf 7231862355198526914592) (lf 15772459235) (lf 15772459235))) (node (node (lf 9740205152083657170950) (lf 3490135) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 163834346553390) (lf 1026937276360065108) (lf 163834346553390) (lf 163834346553390)) (node (lf 1486246157188972610) (lf 6051171642093026263048) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 141303419117745) (lf 107763951239216) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 7822230218758660702340) (lf 13087801408) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 101716973625493) (lf 125354795368476) (lf 101716973625493) (lf 101716973625493)) (node (lf 8043744303020015894674) (lf 7674566187574735667212) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 9372081034554964132026) (lf 129757271130206) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 10805813389) (lf 1080949681804935196) (lf 10805813389) (lf 10805813389)) (node (lf 11658900736126696718364) (lf 131956428636256) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 2056411) (lf 7305793436785970806798) (lf 2056411) (lf 2056411)) (lf 141304224751809))) (node (node (node (lf 1597587) (lf 3375413) (lf 1597587) (lf 1597587)) (node (lf 99517145063557) (lf 864793392365174842) (lf 99517145063557) (lf 99517145063557)) (node (lf 1614019) (lf 9150593959243499175976) (lf 1614019) (lf 1614019)) (node (lf 134705543946405) (lf 7674728328156437577760) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 17985282052) (lf 3539303) (lf 17985282052) (lf 17985282052)) (node (lf 1062952877763625100) (lf 1135024763170685014) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14027432133) (lf 87970057289736) (lf 14027432133) (lf 14027432133)) (node (lf 2056403) (lf 8191237177614407335996) (lf 2056403) (lf 2056403))) (node (node (lf 7895918115861830975622) (lf 16913031292) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1515671) (lf 95668786282536) (lf 1515671) (lf 1515671)) (node (lf 14295802005) (lf 107761535320076) (lf 14295802005) (lf 14295802005)) (lf 16980549869)) (node (node (lf 88521357582479) (lf 1026927928028200990) (lf 88521357582479) (lf 88521357582479)) (node (lf 139100905906333) (lf 9297870667660967264284) (lf 139100905906333) (lf 139100905906333)) (node (lf 69825498701911) (lf 129751902421006) (lf 69825498701911) (lf 69825498701911)) (lf 3227907))) (node (node (node (lf 11074084997) (lf 3522881) (lf 11074084997) (lf 11074084997)) (node (lf 11745435815) (lf 1008913531800387648) (lf 11745435815) (lf 11745435815)) (node (lf 8412670172895966150788) (lf 1135012670757371968) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 137454793089250) (lf 129753110380576) (lf 137454793089250) (lf 137454793089250))) (node (node (lf 783713206178758790) (lf 3449251) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 104465350049934) (lf 1080989267981631588) (lf 104465350049934) (lf 104465350049934)) (node (lf 6375989263) (lf 107761266884616) (lf 6375989263) (lf 6375989263)) (node (lf 16712114389) (lf 9445669822222513602628) (lf 16712114389) (lf 16712114389))) (node (node (lf 101715631349909) (lf 900827138058944536) (lf 101715631349909) (lf 101715631349909)) (node (lf 12953526453) (lf 17047060606) (lf 12953526453) (lf 12953526453)) (node (lf 999917328870719638) (lf 1146892) (lf 999917328870719638) (lf 999917328870719638)) (lf 140204511576254)) (node (node (lf 35736342749209) (lf 1026927928699289640) (lf 35736342749209) (lf 35736342749209)) (node (lf 8523341871) (lf 8264979100320919928860) (lf 8523341871) (lf 8523341871)) (node (lf 1843297) (lf 7674584206371291693076) (lf 1843297) (lf 1843297)) (lf 3195149))) (node (node (node (lf 9597689991) (lf 3342667) (lf 9597689991) (lf 9597689991)) (node (lf 10920724719606218145800) (lf 1008916280780783688) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 44535120453641) (lf 9298276011418640646208) (lf 44535120453641) (lf 44535120453641)) (node (lf 139104127590573) (lf 8707755005684329529380) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 46731190542357) (lf 11543863363) (lf 46731190542357) (lf 46731190542357)) (node (lf 132503030833321) (lf 1144052856904466556) (lf 132503030833321) (lf 132503030833321)) (node (lf 1513271053890756680) (lf 140746616209416) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 140754200461496) (lf 1622086) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 1270064576834289682) (lf 711654512359882780) (lf 1270064576834289682) (lf 1270064576834289682)) (node (lf 137451705696443) (lf 109964048269376) (lf 137451705696443) (lf 137451705696443)) (node (lf 16711950537) (lf 7231844330904412749838) (lf 16711950537) (lf 16711950537)) (lf 70926889525313)) (node (node (lf 123705863954585) (lf 123158389948512) (lf 123705863954585) (lf 123705863954585)) (node (lf 35738221944865) (lf 9371909845535072895004) (lf 35738221944865) (lf 35738221944865)) (node (lf 141302345490641) (lf 107762072190996) (lf 141302345490641) (lf 141302345490641)) (lf 3408153)))) (node (node (node (node (lf 1138821) (lf 3424553) (lf 1138821) (lf 1138821)) (node (lf 55528088969251) (lf 963869285632622644) (lf 55528088969251) (lf 55528088969251)) (node (lf 141300197695665) (lf 8855446048566051340318) (lf 141300197695665) (lf 141300197695665)) (node (lf 1876069) (lf 7231916398394055458848) (lf 1876069) (lf 1876069))) (node (node (lf 110512261111941) (lf 3375457) (lf 110512261111941) (lf 110512261111941)) (node (lf 130304007577765) (lf 1080980471888609364) (lf 130304007577765) (lf 130304007577765)) (node (lf 1925325) (lf 78074452492296) (lf 1925325) (lf 1925325)) (node (lf 1153054011597390000) (lf 8707755012281399296048) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 2080579607) (lf 14228676692) (lf 2080579607) (lf 2080579607)) (node (lf 134702322458773) (lf 139648446742556) (lf 134702322458773) (lf 134702322458773)) (node (lf 1531270608053633044) (lf 87970325725196) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 14020102025499227619436) (lf 2097280) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 12684861589) (lf 1144000076588236828) (lf 12684861589) (lf 12684861589)) (node (lf 139101174472891) (lf 131956697071716) (lf 139101174472891) (lf 139101174472891)) (node (lf 14698586269) (lf 107761669537806) (lf 14698586269) (lf 14698586269)) (lf 141303956250849))) (node (node (node (lf 872488965) (lf 3522869) (lf 872488965) (lf 872488965)) (node (lf 125906229436549) (lf 963872584167505978) (lf 125906229436549) (lf 125906229436549)) (node (lf 1613893) (lf 9372062974519473537064) (lf 1613893) (lf 1613893)) (node (lf 9003074083391570215076) (lf 107762877497376) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 774704907278172292) (lf 3260781) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 4228259887) (lf 1026943873429831776) (lf 4228259887) (lf 4228259887)) (node (lf 1679557) (lf 90169080578056) (lf 1679557) (lf 1679557)) (node (lf 8389599349) (lf 114361826410556) (lf 8389599349) (lf 8389599349))) (node (node (lf 31338296188949) (lf 878287699444989976) (lf 31338296188949) (lf 31338296188949)) (node (lf 104465954029718) (lf 11678351406) (lf 104465954029718) (lf 104465954029718)) (node (lf 16443416725) (lf 8707754992490189996044) (lf 16443416725) (lf 16443416725)) (lf 9445872513900345131196)) (node (node (lf 122608365609119) (lf 1144021518340046878) (lf 122608365609119) (lf 122608365609119)) (node (lf 9298023808194401632412) (lf 8264898035527627112476) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 105784551419033653416149022) (lf 140747018862606) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3326211))) (node (node (node (lf 13221601413) (lf 3227973) (lf 13221601413) (lf 13221601413)) (node (lf 15503515811) (lf 1080969473014235200) (lf 15503515811) (lf 15503515811)) (node (lf 98530627489893313900199942) (lf 1144030865128407124) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13429788193594314408036) (lf 140748226822176) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 7600842271574514024582) (lf 3187075) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 62126769446959) (lf 1080990367493259366) (lf 62126769446959) (lf 62126769446959)) (node (lf 14966972615) (lf 7674737322161552801800) (lf 14966972615) (lf 14966972615)) (node (lf 16980549813) (lf 9445732872617296904260) (lf 16980549813) (lf 16980549813))) (node (node (lf 101715631349897) (lf 1008889888743620632) (lf 101715631349897) (lf 101715631349897)) (node (lf 12953526441) (lf 102266661453876) (lf 12953526441) (lf 12953526441)) (node (lf 15101255881) (lf 5903624714399380570126) (lf 15101255881) (lf 15101255881)) (lf 70927023841377)) (node (node (lf 53328528777241) (lf 1144021519011135528) (lf 53328528777241) (lf 53328528777241)) (node (lf 12953575583) (lf 9371783744745506291740) (lf 12953575583) (lf 12953575583)) (node (lf 70925010214945) (lf 90169885884436) (lf 70925010214945) (lf 70925010214945)) (lf 3326221))) (node (node (node (lf 10134610055) (lf 3260753) (lf 10134610055) (lf 10134610055)) (node (lf 101716705222821) (lf 1035937878545055816) (lf 101716705222821) (lf 101716705222821)) (node (lf 14027399367) (lf 9298240000213807661152) (lf 14027399367) (lf 14027399367)) (node (lf 9298240007368015970476) (lf 122056797306916) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 83418980732527781374738436) (lf 13087506460) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 8855301943827497320616) (lf 125354526933016) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 1080978823360118984) (lf 78074720927756) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 8389615675) (lf 122059750096976) (lf 8389615675) (lf 8389615675))) (node (node (lf 4093911069) (lf 783712106397941788) (lf 4093911069) (lf 4093911069)) (node (lf 35738222026805) (lf 136352327729216) (lf 35738222026805) (lf 35738222026805)) (node (lf 1117015867253227720) (lf 87970459942926) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 70926620958785)) (node (node (lf 123708011454621) (lf 131954482970736) (lf 123708011454621) (lf 123708011454621)) (node (lf 70922862469153) (lf 9298167905236374257692) (lf 70922862469153) (lf 70922862469153)) (node (lf 1843361) (lf 8707754996888236507156) (lf 1843361) (lf 1843361)) (lf 3195163)))) (node (node (node (node (lf 1138823) (lf 3195179) (lf 1138823) (lf 1138823)) (node (lf 10773348921001831055364) (lf 1026927929504596020) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 9445602264933595545776) (lf 1080958479844114472) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 64328208785445) (lf 8707655924293503942688) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 900812293645844612) (lf 3375461) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 103915460010125) (lf 1144030866671910996) (lf 103915460010125) (lf 103915460010125)) (node (lf 1925327) (lf 6051198663690790535176) (lf 1925327) (lf 1925327)) (node (lf 1007715) (lf 122057602613296) (lf 1007715) (lf 1007715))) (node (node (lf 10268893331) (lf 15033983072) (lf 10268893331) (lf 10268893331)) (node (lf 1098979476296204436) (lf 109961766567966) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1745107) (lf 90169349013516) (lf 1745107) (lf 1745107)) (lf 17249050875)) (node (node (lf 2214846479) (lf 900806796221415454) (lf 2214846479) (lf 2214846479)) (node (lf 106115557138589) (lf 139654083887216) (lf 106115557138589) (lf 106115557138589)) (node (lf 16980287645) (lf 8191291195521168441358) (lf 16980287645) (lf 16980287645)) (lf 9482770506747171700960))) (node (node (node (lf 1409392645) (lf 3506487) (lf 1409392645) (lf 1409392645)) (node (lf 8412526037914533249156) (lf 1144016569262653498) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 11953940559313576148996) (lf 864790096044884020) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15503999142) (lf 8191291205416773091360) (lf 15503999142) (lf 15503999142))) (node (node (lf 7527046286980775231620) (lf 3482023) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11142112670088899641358) (lf 1080987063388209219) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 1679501) (lf 96766150443016) (lf 1679501) (lf 1679501)) (node (lf 8389566565) (lf 1540156) (lf 8389566565) (lf 8389566565))) (node (node (lf 10330428896601853558792) (lf 878297595049787416) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 3825639449) (lf 13423181896) (lf 3825639449) (lf 3825639449)) (node (lf 1540278906820018198) (lf 8707800028486463782924) (lf 1540278906820018198) (lf 1540278906820018198)) (lf 1720445434923302974)) (node (node (lf 999887088878010510) (lf 837761898996252712) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 4362592315) (lf 1116987276057837596) (lf 4362592315) (lf 4362592315)) (node (lf 140202833862815) (lf 7305631310497920057364) (lf 140202833862815) (lf 140202833862815)) (lf 3547567))) (node (node (node (lf 7231862348606289805445) (lf 3162439) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8486285992611741450374) (lf 1135014321366990912) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8486466157489772093634) (lf 8855274920576303972398) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1639378441600868452) (lf 96768029491236) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 679955) (lf 3416479) (lf 679955) (lf 679955)) (node (lf 1369155863667154984) (lf 1144040762276560998) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 1712209) (lf 8191291192222633558024) (lf 1712209) (lf 1712209)) (node (lf 2039929) (lf 129755526299716) (lf 2039929) (lf 2039929))) (node (node (lf 6789122479188201341064) (lf 1035911486507892760) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 16711622825) (lf 131953475846196) (lf 16711622825) (lf 16711622825)) (node (lf 14430052505) (lf 7231790287708884205582) (lf 14430052505) (lf 14430052505)) (lf 70927023808577)) (node (node (lf 10625756950164884652056) (lf 102266125246522) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 12819226783) (lf 8855337961075482624028) (lf 12819226783) (lf 12819226783)) (node (lf 1585337444088807456) (lf 96766955749396) (lf 1585337444088807456) (lf 1585337444088807456)) (lf 3260687))) (node (node (node (lf 13356032135) (lf 3375445) (lf 13356032135) (lf 13356032135)) (node (lf 6789194545579406164104) (lf 1135017070347386952) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 114912455598217) (lf 5239505895649074839560) (lf 114912455598217) (lf 114912455598217)) (node (lf 70926084186193) (lf 1343524) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 99516339658901) (lf 13087604776) (lf 99516339658901) (lf 99516339658901)) (node (lf 1080969475564863656) (lf 11544002588) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 5839167571) (lf 6936642381429482881036) (lf 5839167571) (lf 5839167571)) (node (lf 16980599019) (lf 129756331606096) (lf 16980599019) (lf 16980599019))) (node (node (lf 18143888187405) (lf 864776899690758172) (lf 18143888187405) (lf 18143888187405)) (node (lf 68723570860061) (lf 125357748158536) (lf 68723570860061) (lf 68723570860061)) (node (lf 1117015867253129368) (lf 90169483231246) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 141304359002305)) (node (node (lf 8265006124671624773784) (lf 878300895061114926) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 96718788228421268019740704) (lf 9298185919634883772444) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 17248821457) (lf 122055723565076) (lf 17248821457) (lf 17248821457)) (lf 3326235))))) (node (node (node (node (node (lf 155655) (lf 3326241) (lf 155655) (lf 155655)) (node (lf 303139) (lf 1080971124630487086) (lf 303139) (lf 303139)) (node (lf 141300197744817) (lf 9298275991627431346204) (lf 141300197744817) (lf 141300197744817)) (node (lf 6913040483) (lf 140747421515796) (lf 6913040483) (lf 6913040483))) (node (node (lf 9740061028098481635332) (lf 3408215) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 828759099802157192) (lf 1008922874092453972) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 745551) (lf 76974940848136) (lf 745551) (lf 745551)) (node (lf 141303419347153) (lf 103365904662576) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 6641530511650192507012) (lf 13087703092) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11363716797751741415444) (lf 109961632350236) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 14430150867) (lf 81373255860236) (lf 14430150867) (lf 14430150867)) (node (lf 17114816699) (lf 129757271130206) (lf 17114816699) (lf 17114816699))) (node (node (lf 103914654638229) (lf 963877533110681628) (lf 103914654638229) (lf 103914654638229)) (node (lf 11658630518499585720348) (lf 123159664394326) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 1007707) (lf 7231970431693979353102) (lf 1007707) (lf 1007707)) (lf 141304358904001))) (node (node (node (lf 1335435) (lf 3211569) (lf 1335435) (lf 1335435)) (node (lf 125906229436579) (lf 1135014320561684532) (lf 125906229436579) (lf 125906229436579)) (node (lf 565315) (lf 9150449844055423057960) (lf 565315) (lf 565315)) (node (lf 134706081079493) (lf 8707709967489032486944) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 1171595) (lf 3424615) (lf 1171595) (lf 1171595)) (node (lf 1062952877965025444) (lf 1035945571368353878) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1794187) (lf 81372987424776) (lf 1794187) (lf 1794187)) (node (lf 2007267) (lf 140749300564016) (lf 2007267) (lf 2007267))) (node (node (lf 10671546503) (lf 16644137080) (lf 10671546503) (lf 10671546503)) (node (lf 1396149973103722518) (lf 138549069316126) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 2007253) (lf 103363488743436) (lf 2007253) (lf 2007253)) (lf 17249050869)) (node (node (lf 4228112399) (lf 1008893187278503966) (lf 4228112399) (lf 4228112399)) (node (lf 103915996946589) (lf 8264852999531353325596) (lf 103915996946589) (lf 103915996946589)) (node (lf 1135026967093543068) (lf 122055320911886) (lf 1135026967093543068) (lf 1135026967093543068)) (lf 9482761497348356702400))) (node (node (node (lf 4630814725) (lf 3350935) (lf 4630814725) (lf 4630814725)) (node (lf 6912548903) (lf 954870336271843392) (lf 6912548903) (lf 6912548903)) (node (lf 7822338331541218279556) (lf 1135009372222488634) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 893035) (lf 122056528871456) (lf 893035) (lf 893035))) (node (node (lf 1216014783430770703) (lf 3375481) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 96768768655502) (lf 1144037459983581280) (lf 96768768655502) (lf 96768768655502)) (node (lf 5436465167) (lf 103363220307976) (lf 5436465167) (lf 5436465167)) (node (lf 7852433461) (lf 9445624786226239815748) (lf 7852433461) (lf 7852433461))) (node (node (lf 10805780631) (lf 864774700667502616) (lf 10805780631) (lf 10805780631)) (node (lf 3825541145) (lf 16107536496) (lf 3825541145) (lf 3825541145)) (node (lf 14967038103) (lf 122055186694156) (lf 14967038103) (lf 14967038103)) (lf 140754603163838)) (node (node (lf 1318945) (lf 963862688562855976) (lf 1318945) (lf 1318945)) (node (lf 4228341791) (lf 9297969746852769595420) (lf 4228341791) (lf 4228341791)) (node (lf 9371954918371161129118) (lf 87970862596116) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3260681))) (node (node (node (lf 4764803079) (lf 3244363) (lf 4764803079) (lf 4764803079)) (node (lf 31338833158153) (lf 963880280748900424) (lf 31338833158153) (lf 31338833158153)) (node (lf 1646665) (lf 9298059835337991585850) (lf 1646665) (lf 1646665)) (node (lf 139104396091621) (lf 107763145932836) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 46730922074131) (lf 3408255) (lf 46730922074131) (lf 46730922074131)) (node (lf 132503030849705) (lf 1135043458626453624) (lf 132503030849705) (lf 132503030849705)) (node (lf 1513262256791076936) (lf 129751499767816) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 17249018101) (lf 122059079008326) (lf 17249018101) (lf 17249018101))) (node (node (lf 1270064574955225106) (lf 1135014318682636312) (lf 1270064574955225106) (lf 1270064574955225106)) (node (lf 1007675) (lf 131953878499386) (lf 1007675) (lf 1007675)) (node (lf 16711852233) (lf 9445399576558056931342) (lf 16711852233) (lf 16711852233)) (lf 70926889590881)) (node (node (lf 106113677910173) (lf 116561320181844) (lf 106113677910173) (lf 106113677910173)) (node (lf 35738356260913) (lf 9150539909450900865052) (lf 35738356260913) (lf 35738356260913)) (node (lf 15101321425) (lf 8191237155624174780436) (lf 15101321425) (lf 15101321425)) (lf 3227925)))) (node (node (node (node (lf 548899) (lf 3326245) (lf 548899) (lf 548899)) (node (lf 15235063971) (lf 900827139937992756) (lf 15235063971) (lf 15235063971)) (node (lf 141300197728433) (lf 8264925058224903012382) (lf 141300197728433) (lf 141300197728433)) (node (lf 15772475619) (lf 8191093047033168429088) (lf 15772475619) (lf 15772475619))) (node (node (lf 9740205152083657170948) (lf 3162463) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 163834346553378) (lf 1035944471856726100) (lf 163834346553378) (lf 163834346553378)) (node (lf 1695949) (lf 6936615357632695353352) (lf 1695949) (lf 1695949)) (node (lf 140753663525072) (lf 8707746005082144538672) (lf 140753663525072) (lf 140753663525072))) (node (node (lf 7822230220957683957892) (lf 13422911560) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 103915996881045) (lf 131951865233436) (lf 103915996881045) (lf 103915996881045)) (node (lf 1744981) (lf 8191075021639542636556) (lf 1744981) (lf 1744981)) (node (lf 2072701) (lf 140752387571806) (lf 2072701) (lf 2072701))) (node (node (lf 12684894365) (lf 1116978478823964700) (lf 12684894365) (lf 12684894365)) (node (lf 106115557187765) (lf 136354475212896) (lf 106115557187765) (lf 106115557187765)) (node (lf 14967070931) (lf 8191237152325639897102) (lf 14967070931) (lf 14967070931)) (lf 141304224686305))) (node (node (node (lf 1597603) (lf 3391797) (lf 1597603) (lf 1597603)) (node (lf 125906229469349) (lf 900822189384204346) (lf 125906229469349) (lf 125906229469349)) (node (lf 1630403) (lf 9298167911833444024360) (lf 1630403) (lf 1630403)) (node (lf 1099008066820260036) (lf 8191237162221244547104) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 17985404941) (lf 3178861) (lf 17985404941) (lf 17985404941)) (node (lf 8707709976289488437388) (lf 1135024766928781398) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1712333) (lf 87970057289736) (lf 1712333) (lf 1712333)) (node (lf 1859795) (lf 107764756545596) (lf 1859795) (lf 1859795))) (node (node (lf 1253401) (lf 17046790270) (lf 1253401) (lf 1253401)) (node (lf 1564839) (lf 109962437656616) (lf 1564839) (lf 1564839)) (node (lf 16443416725) (lf 107761535320076) (lf 16443416725) (lf 16443416725)) (lf 139104664527037)) (node (node (lf 122606352326807) (lf 1035914785042776094) (lf 122606352326807) (lf 122606352326807)) (node (lf 7084401006900703232156) (lf 9371657643955939688476) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 53332690001951) (lf 1163278) (lf 53332690001951) (lf 53332690001951)) (lf 3252619))) (node (node (node (lf 13221568645) (lf 3547567) (lf 13221568645) (lf 13221568645)) (node (lf 11342766215) (lf 1026926277485690944) (lf 11342766215) (lf 11342766215)) (node (lf 1630279) (lf 1080973873275338824) (lf 1630279) (lf 1630279)) (node (lf 1941613) (lf 1310752) (lf 1941613) (lf 1941613))) (node (node (lf 927828394254614662) (lf 3473785) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1450033) (lf 1117018065000661092) (lf 1450033) (lf 1450033)) (node (lf 14027448519) (lf 8707745983091911983112) (lf 14027448519) (lf 14027448519)) (node (lf 16712114357) (lf 122058944790596) (lf 16712114357) (lf 16712114357))) (node (node (lf 10805780629) (lf 954846693215076376) (lf 10805780629) (lf 10805780629)) (node (lf 12416622761) (lf 98967723868206) (lf 12416622761) (lf 12416622761)) (node (lf 14430150857) (lf 140746884644876) (lf 14430150857) (lf 14430150857)) (lf 2105473)) (node (node (lf 53328528793625) (lf 1080971124227833896) (lf 53328528793625) (lf 53328528793625)) (node (lf 8523341855) (lf 8412553052910864777244) (lf 8523341855) (lf 8523341855)) (node (lf 70925010329681) (lf 8191093040436098662420) (lf 70925010329681) (lf 70925010329681)) (lf 3244301))) (node (node (node (lf 10134560903) (lf 3178833) (lf 10134560903) (lf 10134560903)) (node (lf 97318121824421) (lf 1026930675532202056) (lf 97318121824421) (lf 97318121824421)) (node (lf 44535120437257) (lf 9372062987713613070400) (lf 44535120437257) (lf 44535120437257)) (node (lf 9298240007368016167116) (lf 108862657576996) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 46732801155093) (lf 10201686040) (lf 46732801155093) (lf 46732801155093)) (node (lf 132504104607917) (lf 11543969816) (lf 132504104607917) (lf 132504104607917)) (node (lf 132506252353737) (lf 5903597691702104670220) (lf 132506252353737) (lf 132506252353737)) (node (lf 2056315) (lf 140750776959046) (lf 2056315) (lf 2056315))) (node (node (lf 1286173) (lf 756690508633669660) (lf 1286173) (lf 1286173)) (node (lf 16778756283) (lf 123158187999296) (lf 16778756283) (lf 16778756283)) (node (lf 15101141145) (lf 7674566188674247294990) (lf 15101141145) (lf 15101141145)) (lf 70926889394241)) (node (node (lf 123708011454623) (lf 125355869429860) (lf 123708011454623) (lf 123708011454623)) (node (lf 70922862567473) (lf 8412724189696705167388) (lf 70922862567473) (lf 70922862567473)) (node (lf 123710025113761) (lf 9445615752638705991700) (lf 123710025113761) (lf 123710025113761)) (lf 3490073)))) (node (node (node (node (lf 1204357) (lf 3457321) (lf 1204357) (lf 1204357)) (node (lf 29139809902597) (lf 1008905281906409524) (lf 29139809902597) (lf 29139809902597)) (node (lf 141300197695649) (lf 810742502201393192) (lf 141300197695649) (lf 141300197695649)) (node (lf 59930162520133) (lf 7305703374689027883040) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 110512261243017) (lf 3440993) (lf 110512261243017) (lf 110512261243017)) (node (lf 103915728511117) (lf 1135023663659057236) (lf 103915728511117) (lf 103915728511117)) (node (lf 1679499) (lf 8707502788712033533960) (lf 1679499) (lf 1679499)) (node (lf 140753663295664) (lf 108863462883376) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 5838675991) (lf 14362435670) (lf 5838675991) (lf 5838675991)) (node (lf 846777897163456660) (lf 11544018974) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 1531287650685304852) (lf 9445453618654073847820) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 114852675792889672658419772)) (node (node (lf 12684861581) (lf 756691608145297438) (lf 12684861581) (lf 12684861581)) (node (lf 103916399599773) (lf 131956831289446) (lf 103916399599773) (lf 103916399599773)) (node (lf 16980336797) (lf 9445615749340171108366) (lf 16980336797) (lf 16980336797)) (lf 141303956250817))) (node (node (node (lf 1409359877) (lf 3359031) (lf 1409359877) (lf 1409359877)) (node (lf 6641602578041397330052) (lf 1008908580441292858) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 55531042054213) (lf 9372080988917983051816) (lf 55531042054213) (lf 55531042054213)) (node (lf 1099008066820014244) (lf 9445615759235775758368) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 918820095354028164) (lf 3309933) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 3288719375) (lf 1035951068926492768) (lf 3288719375) (lf 3288719375)) (node (lf 15906480325) (lf 90169080578056) (lf 15906480325) (lf 15906480325)) (node (lf 8121131109) (lf 122058407919676) (lf 8121131109) (lf 8121131109))) (node (node (lf 31338296188937) (lf 711652313336627224) (lf 31338296188937) (lf 31338296188937)) (node (lf 1515577) (lf 12081004596) (lf 1515577) (lf 1515577)) (node (lf 1761367) (lf 108861046964236) (lf 1761367) (lf 1761367)) (lf 2089087)) (node (node (lf 122606218043535) (lf 94569275416616) (lf 122606218043535) (lf 122606218043535)) (node (lf 9298010295745849426076) (lf 783720903631814684) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 105785658228184424664121374) (lf 6051252713483388846100) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3416479))) (node (node (node (lf 11074183301) (lf 3260741) (lf 11074183301) (lf 11074183301)) (node (lf 11745419399) (lf 1080971125838446656) (lf 11745419399) (lf 11745419399)) (node (lf 98531217785703672605851654) (lf 1135030262943416416) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1639371844329750628) (lf 7231916400593078714404) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 1204243) (lf 3219847) (lf 1204243) (lf 1204243)) (node (lf 1369129474381430824) (lf 1135033559263707238) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 13893165199) (lf 108860778528776) (lf 13893165199) (lf 13893165199)) (node (lf 16443547861) (lf 129755526299716) (lf 16443547861) (lf 16443547861))) (node (node (lf 10805780617) (lf 1008913529116033048) (lf 10805780617) (lf 10805780617)) (node (lf 12953526425) (lf 105565196386356) (lf 12953526425) (lf 12953526425)) (node (lf 16711950551) (lf 6051198666989325418510) (lf 16711950551) (lf 16711950551)) (lf 70927023841345)) (node (node (lf 53330676293661) (lf 107214062059566) (lf 53330676293661) (lf 53330676293661)) (node (lf 17114341567) (lf 8265006121918684200988) (lf 17114341567) (lf 17114341567)) (node (lf 1585337444088922192) (lf 7231916391796985692180) (lf 1585337444088922192) (lf 1585337444088922192)) (lf 3162383))) (node (node (node (lf 11208351879) (lf 3293521) (lf 11208351879) (lf 11208351879)) (node (lf 97318121808009) (lf 1080973874818842696) (lf 97318121808009) (lf 97318121808009)) (node (lf 114912455614601) (lf 9372026976508780085344) (lf 114912455614601) (lf 114912455614601)) (node (lf 9298226494919463764140) (lf 8707863092075386617892) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 83418980840616371454885892) (lf 10604339230) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1080961229026328744) (lf 131951596797976) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1080987069898670284) (lf 78074720927756) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 8523833403) (lf 8707863116264642429008) (lf 8523833403) (lf 8523833403))) (node (node (lf 1946329101) (lf 878297595318222876) (lf 1946329101) (lf 1946329101)) (node (lf 68723839311931) (lf 138551351017536) (lf 68723839311931) (lf 68723839311931)) (node (lf 1008923978503880856) (lf 8191093037137563779086) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 70926084087873)) (node (node (lf 123708011454617) (lf 138550008963196) (lf 123708011454617) (lf 123708011454617)) (node (lf 96716463925156082222497824) (lf 9371954881531346681884) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 17248821457) (lf 108861583835156) (lf 17248821457) (lf 17248821457)) (lf 3244315)))) (node (node (node (node (lf 1204359) (lf 3244331) (lf 1204359) (lf 1204359)) (node (lf 10773348927598900822020) (lf 1035926879670681652) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 9445602264933595545760) (lf 7084360464600666636328) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 13134604257418382426148) (lf 96767761055776) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 7379454317793297612932) (lf 3391845) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 130304812884133) (lf 1008923973604081750) (lf 130304812884133) (lf 130304812884133)) (node (lf 1695883) (lf 6936642379230459625480) (lf 1695883) (lf 1695883)) (node (lf 1007699) (lf 8707863098672456384560) (lf 1007699) (lf 1007699))) (node (node (lf 10671562903) (lf 15302418532) (lf 10671562903) (lf 10671562903)) (node (lf 1098981675319459988) (lf 117658348077086) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 14295916741) (lf 9445471633052583362572) (lf 14295916741) (lf 14295916741)) (lf 16980599021)) (node (node (lf 4228128799) (lf 954849991749959710) (lf 4228128799) (lf 4228128799)) (node (lf 139101174472885) (lf 138555109113976) (lf 139101174472885) (lf 139101174472885)) (node (lf 1135030266031145164) (lf 114358739402766) (lf 1135030266031145164) (lf 1135030266031145164)) (lf 9482770506747171700928))) (node (node (node (lf 2483134469) (lf 3522871) (lf 2483134469) (lf 2483134469)) (node (lf 8412526040113556504708) (lf 1144021520219095098) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 11953940565910645915652) (lf 1008905284121002036) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 127008761233574) (lf 114359947362336) (lf 127008761233574) (lf 127008761233574))) (node (node (lf 1171471) (lf 3359091) (lf 1171471) (lf 1171471)) (node (lf 97318524477583) (lf 1080987068958376032) (lf 97318524477583) (lf 97318524477583)) (node (lf 15906480269) (lf 8707655911099364409352) (lf 15906480269) (lf 15906480269)) (node (lf 8389566549) (lf 140750105870396) (lf 8389566549) (lf 8389566549))) (node (node (lf 10330428900450345598984) (lf 810731505138958360) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 8120639541) (lf 14228488276) (lf 8120639541) (lf 8120639541)) (node (lf 1540282755446259734) (lf 114358605185036) (lf 1540282755446259734) (lf 1540282755446259734)) (lf 141304358985951)) (node (node (lf 999903581619609750) (lf 864783496760524840) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 4362592303) (lf 8855220867485170778140) (lf 4362592303) (lf 4362592303)) (node (lf 140202699579551) (lf 7674566191972782178324) (lf 140202699579551) (lf 140202699579551)) (lf 3383707))) (node (node (node (lf 1105927) (lf 3211591) (lf 1105927) (lf 1105927)) (node (lf 1384489) (lf 1144019867797536832) (lf 1384489) (lf 1384489)) (node (lf 7896134315035445444742) (lf 7379535397975390371892) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 139104396091627) (lf 103365099356196) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10134659219) (lf 3441021) (lf 10134659219) (lf 10134659219)) (node (lf 97318524526761) (lf 1135039056821846128) (lf 97318524526761) (lf 97318524526761)) (node (lf 62127843434569) (lf 114358336749576) (lf 62127843434569) (lf 62127843434569)) (node (lf 206716776947828) (lf 140750642741316) (lf 206716776947828) (lf 206716776947828))) (node (node (lf 3959676957) (lf 1080947482781679640) (lf 3959676957) (lf 3959676957)) (node (lf 16711622809) (lf 138550545711156) (lf 16711622809) (lf 16711622809)) (node (lf 16711868569) (lf 8191020979543525720078) (lf 16711868569) (lf 16711868569)) (lf 70927023743073)) (node (node (lf 10625756967207516225564) (lf 102266124656698) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 17114325167) (lf 9298059818845317169180) (lf 17114325167) (lf 17114325167)) (node (lf 1843423) (lf 7231970434992514236436) (lf 1843423) (lf 1843423)) (lf 3293455))) (node (node (node (lf 7305658333200028598407) (lf 3391829) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 828759099802173604) (lf 1144024265844047944) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 13490495625) (lf 7231754255613330292744) (lf 13490495625) (lf 13490495625)) (node (lf 70926084186161) (lf 140748495257636) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 117108525703317) (lf 1409163) (lf 117108525703317) (lf 117108525703317)) (node (lf 1482805) (lf 95667980976156) (lf 1482805) (lf 1482805)) (node (lf 6107603027) (lf 7231790286609372577804) (lf 6107603027) (lf 6107603027)) (node (lf 16980599003) (lf 1704016) (lf 16980599003) (lf 16980599003))) (node (node (lf 33537319477269) (lf 900805696709787676) (lf 33537319477269) (lf 33537319477269)) (node (lf 35738221977629) (lf 131954818023496) (lf 35738221977629) (lf 35738221977629)) (node (lf 1117015867118911640) (lf 7231916388498450808846) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 141304358969585)) (node (node (lf 1008911880453079196) (lf 963865987097739310) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 106115691421873) (lf 9371972895929856196636) (lf 106115691421873) (lf 106115691421873)) (node (lf 15101206689) (lf 8707863083279293595668) (lf 15101206689) (lf 15101206689)) (lf 3440927))))))
set_option maxRecDepth 524288 in
private def p28948 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x129c0538a7b0b8207144d58a8f156e1d8c56d4a8f8c1618fa4d5c2ff004e005411e80a7192a338c65a81a9043226aa541c219196929ee19583290c822adc3b78c7f15ad29ae2288cd694cf2904535876f0ec629ec63f8a7e94c728d44a349998b9614dc00e801506be027c1ac88fb05fe00940868577133223ba50ac8dd105d26660148537093e007422f832b06520cec08b899914c6291404289af140204fc3f587bf106e0c9c1e183bd07822a6c519899f0b7a1c1c3a44a01865a0ca405381c7039a06ec4cf49af848e1904547499981de3e7c48749538f7e20dc19345cb91f6009400e801514021bb41af83530b96158c2ab856d021a2a0c50a895314ce027c7d045cb94021bb41ac83290b96156c4d745cb94021bb42e5835f06b20ca447d801d002a027c4cc8551135d29ce4258815919a20524ccc6ed06a60d7c0128015021a266450b8a8712aa3e8453549998dda0d7c2bb835306b20cb419480a7154e29cc505893f0ec604545148f8b133129ce00a80250dda0d4c1af810d06b229cc522894714823e860778f9e94e7005401286ed06a60d7c086832d0652029c3b18a73022a3e844cf8f8b1535228e47288a29f4304540778fa11f3e29fa7d0c6fb0e9216fc7cf899c954f129c24b859e953f2a5c3b78a44947b28943b78a0a9403129c24b86c90d9a1b3c5008a3d1429280636686c9094e125c5008a3d8aae167a4a7c94f1516298c10c80851969280636686c911f6129c24b859f0d962a8c10c86cd1506009c3678015047a009400e85710ada04344a9809f14ce03bc0428c9c8b970ca41ac85cb0aa2158c4d7ca49153e1dbc3b18aad18fe2ac22e5c9af06b20ca42e58a83148a155c543876f0ec62a5c63f8a9a935f0d4c1ac8329141628542ab8a170ede1d8c512863798fe28a22e5c35906560ca447d80a70b9629244d78637048a0b344ff45cb91f629cc0778025002a0d4c1af810d06b200742ad809f1f4223ec2e5832b140228be355863c92bb1dbc3b188330e022baa2e5ca2f004a00541a9835f021a0cb419480a70b9607144ae4a0186520dc42ab88fb14e603bc36383370656029c5538833146e18dc12282cd140120ce3b181d9147a04ec1ba87ef060a1eec4194aa786521d1a539c35f06b20ca44a389530aae28d64aa89650ec631fc4b44a2f804a00541a9835f021a0d6419482471f4618dc51789af865228d41b887070e022ac43ab8aac92bb007400a895d154e26bc077855b013e29cc0428f968b97009400a835306be043400e85cb12ba2a9c077855b013e3e7c53945cb804a00541a9835f021a0d6419482471f4618dc2e58a2f8aae28bc4a189650e020dc2517c0ef145d172e1968329094e127c0538a3506e21c1c2e085cb0bd606ea517c35f0652007400a855b0aae027c7cf8a6b145e1d8c1b8870714fd3e8e1af8359003a005452489470ab603bc04f8fa194823e7e0428ca68c6f1b1c1af86e906b20cdc24b8029002a0ef41ba8327106e1efc4168305060603bc109821912a624ec4ac855b0aae111c4b2866d0c6d3e7609d83271e861faa7cdc2590c813e6636486ec823b0f5c37d8749094e127c0538029004e007400a85c3023a07ac0dd48498db20c721fbc84907ed3e5e0538c8b035232927cac3df0e953e4e0ab809e9f233e443bb876b14b53e46525876d15853e3e3b78aba9f1b1eec3f74f8b8b7e07127c4c7070d6127be4f7821913b125964aa89650ede251a7c3c151013d3e1645188e51021320e3238658990323944424c7f8df61d1a164cc8318fe11a464042c7858e0cbc1644f838bea053c611c1890405307e21d80f510ae1fa645c87e897672ecc60f837918453e06380836e8c630954308863c884b18c43538636884310941948420984f30ac612875b184d3dfe0c485330b413df60c68055016d3dee3c483d70e913de61ad82849eef014c7964185830a10560528051016d101e20a840706693dd62a2845e9ee7029415084bf00a602e2459c8b310ab231442a4f7186aa0a147b7c32f08393c7e25e8051032602da411c0551e3d0af615e8327104620ee466883a88c310bc2304f6d814a015425c80b898cb0efc1e283cd18c93dae1aa835b04013da614980b8850f0944320428185020cac143411d823e04742e184a70061034605380d09ecf09647b2c60b0c793d8e01f8f61815a0b647afc7cd11ae209a7aec0a7019e034404e809b02520f741ad8f228b7712cc05284cf085e01e422f803109e602dc79480cf02460f742dd81e9037d3cb60528f2c9eb7235440d47af815a1f3c3d7885508793d66213861b08792086213861b008e10f23d9c7b310413d5e34584f69eab011c213843d043e3d4e42c880d9126203240ec8d710393d460628f319e622072795c03f1e5602b27a7c04704ca11ac7a6c06701153d2e29d86a3110e3d2646e88c090bb235442e4f478c8e195a7a2c327105a3d0e47288369e8309dc04e4f3f903623543e54f3d80d2031279dc0c509120a2a79cc7cb1e6f23543eb4f3591aa1fca799c7f51e63235c3ec4f2f916e224c3e94f2d896602e2795c21d10171f3c462880a9e53134c06844fb892a127427944f989f2123c27d4f278d7e1c6244cc89b11313c9627e853a9e47094419a4f2187b61c1c1b64f1f89721122321c2590c853c76128863c9e37181c30f4f1980f6119278bc6070c71) (ReplayFast.packedGroup 6 0x1da448548bd917a205a4aaca970eca2a4a49dc0a70b7a06f2465c70706e120de19388370f7e231c371484b90960a9646688ca842f085c56387511585085e3b3875b15d5009e1b384a7092e009400a82170b420a940ca8189004e0432363c91b0eb624ba013c497094e167c36a86c712e6009c4f58a4b158e1dcc37d89ab15751b1e210834d083e0f5c48d83ad8ee21d6c57182ef13f50a961b386dd042e15e424b84a70b3e168405283ad03321b1c48d877111fe02944aa82ab0e5a257c15246c792e6009c56386c70401009e0528027002a1dd44ac89e10daa1b44396823d05590eb61d283ad133123b67c688d0842f0d9c29485250a4e085c476818f129e24ec10149738eb61d74525493b86e60d9c1cf83a312e6276449d80eb067e1aec3f648ed91da246a4c6c26d13131b8c4a3c817117a233a476c4a7092e1dc43b3875b12b2257c476816f0b4a251c47f895585de248a4a3cf81004e00544a386fb0e6a0a944db893b13ba27cc4ec823701d60de433389ef1b910a960528027002a0a94336823c928f0294571895513f523b6476894692bf0d3418d4959935e25624a3c0a5128e16744c6897312ab19ac1554947814a009c00a89f715be0a941558669047923b64c4859d13ee0bbc56f4217894e125c0528217033216947c089a711da1dc44d7842112aa257c4a38989931a0bbc4b9495f92760bbc4af495593b20bbc51048ed814a066450b8955131228dc075837911da05cc67e49a79f0202940cc80a706360ca4196834d0376269c4d7c7710eb61dd452f89e114aa1bec4d5c66b0e69269e4c48a3702be269a4a3c1d501d623b60528cfb02f636e210bc50f129e1674399821713921dd44df83a3136d085e1b983491356085c50b895513121aec07587ed860a0e6641787b711921b8a10bc3490e1e009c00a87710eb61dd41cc83a312e624ec47689d9046e07540758db71b76371410b82190c8e1964459843e87330dcc0538a0b13c2297c4a3897d0d760e6407581d5145a0c14417815f0f6e266c3f683e10376044c09d49ab873e0ea44ccc9e10eea27aa4a7c4a7092e16944ae83a1129d259650a88c892bb25645618769149525663b3877514b5253e4f5876713ed252e08f83e1037507061ea81ba837b06f419881c0927f0774493c7cd11ae200a363c3e10d8d21363de884c9153005400e809c9117182c317483387a20da2363c0a702523e2a31bc34d0db618da1b3c367124d18de1cf85290635172e04c848286cf23ec24f8029003a00542e5853706ce181431b85670ad61b3422f8a0d127e027c3768085065629ac3208a1e8c6f0d9c2e588fb0d8e181450b88330dda0ca41ac8a0b147a1d8c31b48338d4a1b2451e8a250eaa28a41eb87468fd7222c45e88a88d8f18145088537093e125c014801d002a15c42b6809f08be111c49f8a0d010a29ac50f86e90d8e286a374c6cb151e0cac37646c7886e3332302c6cf06a61bb21b3c8fb092e00a40138025003a005417f83670dda1b2c366844d047a1ba42b8856d021a027c4a7860512b23e84537460584321814363894a8dd30d9c37686c90d9a2a9a363c0ef1ba1181621b8e6286cf23ec19d82ff0b9614dc253849f014e009400a8329065a0d64374835f133215b42b3810d12ca0d9c5228a4b128e03bc08b860514be2a9c37d87490b56170c79281bb110a071c3df87eb0275181629b84a7093e1cdc2d685c11bf90d9e29b8029004a129c286801505fe04341968329146a045c4198a8709fa1b1c07783670d56181451b87011f122b0c3ab8ac68c0b1b1c19d80a706ea0c146b0882d0f7e221479285ab035207144d3436786760dc43588a370c0a0dd4182882d06ce22fe3df88bf0d4520ce08b832d06560ca419d853703b21d8c4ae89ab06e220cc5178a9a9067076408b86c701de04ec41987eb0e921efc2d588851e4926ae08b86ab135e18fc27e80ef089e04ec29e896999021faa4aec76300520094253850d067625a435589af0d8e03bc4d58f8912b926be54f86fb153526ae3b781d906761b1c077813b10661fac37d87bf15ae28ec41b8247150525a624f8029003a11943b18025094e143419d84a9004e0dc4358861312d2170c3a48a5292d31dbc04080a7037624ac24f849712d21cd4310866709ee120a4b4c4a7092e28024b2c5cb0a6e00a401284a71332159c286856d06be1ba41ac832d065223ec19d84a9093e125c0538027003a26ac2328a7b135e25944aa87770ec6257c4b486fb0d621d2430985c30cce06ec39a8a01831e16824d7c32b06520cec08b8a67150e26bc5008a9f0ec604fc54d87eb0df61efc1b8883714662a0e1de832694f729144a38a6789fa1b1c0778117027a298e3f687b7149f21fc28b49ab9332159c2b6835f0dd20d6419588fb05fe172c52789ab08f21902529ca9b0d8e03bc4194a4f804e0054547860b08e218cc31782370cda19a47c88adf1f1e29524d5c537004a005417f810d065a0ca4013823d135628d45278a2f86560ca45178746949f129c24f80a70b8207145298763150e293c4d34a53953626cc527c0ef1f2d26ae012801505fe04345228947149e03bc10c8c9c93330d7c1ac832b06520bfc2e5853711f6127c0148027003a005404f845f1332158c5318a67010a29ac4d58a53151e08f45418a4e9357021424f801d0052117c196832b0652)) (q (ReplayFast.packedGroup 6 0x1fe645c87f893c314a40ca85a283e71f2c46a87f303570d940b4411982d205ac08c81f303552776375857c93b3096416249d3937e02b24e4c52d0211271e14882f29387196479780ae882f102420b8334937f3cbc32c46e78dce1ac24dec893105526ee0d985c2902f010440b49b780b212d42998446936700f40be80aa935f06b40d883349357091c78b49a7912622da2e4c05b089517162e4849b0b89268e24e84a50b85267e027847f089526761ae828493371bc43a98738933303f44cbc351063526561038f2a932702243ebc7d711aa1f024c2c32d065207124bfc5e50b4921b6436848c92fb214c438496d80822576056895989ce25563ea884710f1253e2fa85a492870f641b4493380c224be05687cf01161f1646287c49257143c2cf48e39332238a48bc7d91227235c458490f8d9a167a485c57d0aee1dfc482c6cd004923fe294819891f70f5c3c3842291ef0cb419481ba91cb239447148ef8b0606a40b348cf8662108a454c0d902cd22163ff80ac90ff1f64429c8d710a520ee06c80ab106b059c79a87ca902f205c055482f8a52168240bc43b0fff1f54423885a8fdb054404d463f81de0c12128c2510c7d1efe198815c8f7b36ec0b98cfe8f77046c27e853c8b7316e43a483310a991ee6341867f1e051ede0ab809a8d8f127c24b8637890213ca29cc5450b8514660ab81fc875b120414243678a3a1ac2164c3df049a0b32156c35d1f31085e1978329050904761aa83d705e21072013c32f04fd00961ae86ec803b0d9c00e82ad059100761b382c9042e009400e8027023a1d6c1d683a313f504761ab83d7023a0e9420f411d894e125c08e43ad86ae108420f83d707590e6613583271e86204210bc2170593007448d421786ce085c156c775121507ce193883b0ffd04760f9811c842f009c012801d06ce085c08e86c6842f009c0f8801d094e125c0f9c5530b4100961b3801d12ba085c1eb802706ae129c24b85a503e2253c20f401d804e0d9c00e81f3004a166c052819912b20e8447f40258ab2159407280fd004a1ae435d8a10804b009415689c312fa271a156c025120a0b2415683730fd90ab62cd82ad07320c1a156c213043225f40528aad13d22a8c3b282ad0cd22aa2164c0a50dc623243db882f060a0c1c1b9821304322794545859b055a19a44aa41ed8f7a20d2012c349067e26ea00ec0270ab215941b3802512de26044c283490d721b8c46387bf110a00742d585eb1e4a24cc08d896c803b07b43dd80270aca00944c08559130a13f41b386b912de0d2437188c90f6e21fc28c88c70f7e221429c801d029e250c4c986370ea22654089c3d70e9500762ac89850aca2604089801c83db0d9c012896f0692009c2b289810d721b8c46387bf110a15644c2815906ae250c31b41138226051c08f8f2512da06844d7401d8ade25fc2ac849f003a00a422f82c903d914e6013856f115107b60ae8f9703da25b2164c08108d611bc0ae85ff1be100960138367004a17ac0fb895912161d7449b892e804b1eec01385590ade15941b3899d004a0b242f88539122e005424b8029088e244c487811b014e1ae427e851710fa1efc442853d125623ba29cc1cb12150b2601383670aca15bc2ac87b902a2005424b8029088e205c2f3853911ee16f446782c914921d7455848cf95361d745224539932e26fc2de875d13a50b262d5849f003a00a422f88f70b7a0b2453f875d14810b261a484fd0d72029437188c711921efc3db888510fe14e428c846b08d20b240b98caa902f029c0de899b0eba24dc4d947b9814e1ee2012c7bb004e15642b28367014e00943dcc5df037a23ec1a487b9133e1ae437188c911ba268c27e8a4e8f7302944d781a102e63402012c02706ae26742b28015004a043c1cf8833083e0f543dc89bd02be265a3dcc025002a009c2b2810f06ae1b541cf83190426107c1e98421059e1eec2ac836712260d2435c86e31192233c3db87b910fe205c28b826b09fa09144ff499d804e159425384970b4d25f627e86e30a2e25e6464897391ba21fa3ddc0270f7623ca4a1c93312da046c79285ab0b66265449bc6fb0e8924ce05381bd023e16f40dd899507aa1d744be492b823606a479248ef9ade11a46b647bb8aca005424b80290ade111c2ac849f003a117c05380a50bea17c42ef81bd02e205dc6778d0b1a12343c68681a908d2267231bc9930ed225f2013c933004e24ba0e4c8ed0279009e1b380270ea224aa013c8ef004e24dc2cd8367069618dc49d81c9038e07bc48286bb11e623dc07581150f7604ea0e4c9370c6e24ec013859b014e23cc2ef81bd120a03ac0e488f68c6f009c2cd8025002a041c49b8027004a00542cd8637021107260e489ae92770e7c1a687ef8daa0c6a3ddc7ef0f7623443714937921624cc1b3875d125d24ce013836712e617d449986b30d6e1ae435d86fb004a00542ef859b0b321d240848a8b14220ca418e823313c924ce4d3893b0df6009400a85df0b3616643a4810907760f6c1ef89ab12f224dc4a1815f126525e64bc899b133e25b40e980ed1b8525e64bc81cd039225f24bcc9af136e25e40768a32936f04540af834912ea091441b49af814e35540d48dc0935726f44cb815f12dd269e37d85df1ef5266647288c692e7009c4b983d70bbe1d2a4c6c349131925ce1b389599256) (ReplayFast.packedGroup 6 0x3bde0538f288173029405c40b7814a02da298c42d0a6126de21689b69cc71e2c156401d8e9e0072721c0a51e3d208e21688229c83143c2d04df180e6052c02584790135372642987c28a63016c25a85310c5a11326e0c5f514892a2e2c68a8a9b7710bc23889b6948b12d45224da189aa14e26cec48f093616826aac2bf0669354625a8d3d885a149422649bb89b216242f289ba9a73013c25a842d0a4a11fc2234cf3829633ca687c41300dd343603484290f861f6442f80890116030c0628455022e0f2c12283989a17010430d87ae9a031f0c3ec8089018604bc0cd81fa80df01bc038833499e733cc0844a17814a12f450b439993d602241a3839899ff1c3c30a865c99fb1c3c67dc5810b3d33ce00f809898d73e141354c339166195a53dc0a5097a063453d4c1f806a307a3e4c8470f91307e5828aea97b312d40528f7c960b21c43e680aa95d711b427440a39d6e173c75a40a18142004c0514ac3885a12d4292805b088d293e2578a4e9563019c4f54241864e1a8c7a488388473090400c82389517162c3584a3d947a2a2a51bc7b30ff5034e0698efe907f0c9c427883e81a7034c2618a368feb235c3fa4aad80560432547c8e9054a1b7a51bcef10d023b8a517c1731c5128963e187cd91ae1f32510c5e709ed287e21884aa81a7034c75e49e9885a016c22449c387ea3afa069ceed0996034c6d748ff8b121682466c07f006106ae1aa820281a73bb406984c91e110466382874881a704640d584c101a523066198c2f0eb630da40dcac3103522e61ef82c4916f3d7c16d40d3814e06cc06985ef095e162455884f70b8e210e1ef8842916b01b4025809883573bb426481ab1e110db61ec836c83573bb426581ab02ea35d4053817b1a2a3c7c0bc8dc6905712cc27b41f38a52167a0d5c1190356066c0f980a51e3e393c41585e1095e130427988b1890233a2415c3ed155238120f9c5e10b12066c4158e5303e63542415c4af091223fc3878659105622d468a88b907da28da453c3ed05b506ae08c8eed098206ac45384cb1b5d229e05285890bc2171c25784f709e6034c55b83df0b3e210e3bd8c7e83573c440d58d4d105712244e141ab955a046677684c31d6a3bb408c81aa8fe7055c10041ab8986132c6cf4119835604641678a5287d7233445341199dda04640d543e782d6002c1474119898634fc0bd848909863c0c69f84c109923be40d98a3319c200d405687d3112622dc32b86150f9a235c3e187cb11aa1fcc4158a2f014e0b3c08c82db05ba0ac412f826501aa2a3c73941198992130c77c85e500ce071c265848707ca0fac1bb83e7023205ac13180d9010e37ec097818903f920be2ef882e83573bb426181ab1d691a5646086a2890b008411d41ab9dda132c26484c3098212240d585cd090a1a544218efb1dee367471e871307de196445888d71006209c510819b02ea077a421c5df03551a562f981aa890b173426584c3059e12142f184210d2a33cc6d08d6f1b4a06041f68b050e26287a34ac5cd090a178c26184c110860fb434a8d3d030227a451246958986173424285e310860fb4167869495c705d454b4695884205d478286950e262f642cd8c6a890b132c26484c3098234e46ce8e3d03020fb424289e98fa61f3444988d71056200c16d81df0562066c54d48438912390472289e91a1906ae77684c303563c0a0f9c175090e07cc51241ab9dda06ac4214a2187da029451048438912196445a88b9108628ec2618e42890b13242618d39144a38f20d5ceed0996130c6d181ab0e1e3bb42428ae2947b132477a4485897a130c2c485a50b3e390c0b7819307da37ec06c850f098628f467084850a4a3b2a51ec4c11452292c0cd82b114b60b6c51e87f2890b0114242813308d6307a0d5c1ab1dd92b8e26484c31de906ae26584c31b3e130c69d84c30982121c72183ed030228943e987cb1126235441587f305b60ac454d819b03552ac62fc84af0b122ac42cf47e59162235c438408f91ae1f92046c08f0002023256fc12f04011f9e46287e695b71fdc56bc0d902d52b1e1528896958723544284889919a222255dc24d05892ade2a785c2956316242f081b30b86153c5434aad8bc212bc387858911fd294e25e80a5031a294a554c13314b62a9e0ed8aa38fe623544004a5394a6286a4bfc58912fd2a7e03680490139201e42388069537029c0694a9787da077a549c0d906ca05aa547c01300420aac11d48ff8b4a23fc2cf4a8b94823b8a543c4af0bf213ca541c12f02111c0625a8f7e86d71c041b54a7f88661ac253dc049016d29be66c82651cdd29ae09780869083235c4204a67882e080252fcf5b115d296e24388a894ab0aac5a34a538176014c1534a4f8bee13da525c06d01a1292645c88428fab211c3ea4a458a4a1682520c4c51dc9201645c8804947b23544124a37908628da51dc3ed02ea28de1b28388945b029c5164a358b12171a514c0a5145128ce0538a28945f00d44ff4a2d819e004c50d4a2980da033a512c181015d288616d82b101a5287e2cd8b76943712f40538a17831a02da508c035015928362378265141713b416e8a01937a21da4ffc48913a527ee3758a2e93ef063c10149f382ee22a241dc177107527be17f823c93d700d404549e98e26196445b88930fa627960bd80ae906b05cc4d980d91069))) (q (q (ReplayFast.packedGroup 6 0x421e79b8824a10b178c2d250838012419240dc04710363d62840cf37018d41fe00f809e90db1f84436487f8076132c2358d0b10fe10f2835c6d920d541f606f8334a0f710f442c885b101a1f2410e90798012022a7a9c15111690f167a9821c857b0f1415e50779aaa41d60db80cea0e7011c30d843ea0e3191c41c506f80d2132c061506d8a1e2a0a417c589032620ba835c233063141a63238862a0cf28a41ee8a4aa0cb191c145492b8e1e24aa831c47920c3135c0398461118a117a82fc073085e11e4447503d8876143c81e4815867e1b82136c81504d9417619982c4a0b716242a2905b0956183c232505b8a8a18f423250598b4a168436986fd0d61415e06c902c8d472264351505587ca0bea829c8670b69414614d80b894b7018452d504f806e018480287c30f821fd479b8a5aa09b0674685504b8a4a11c42234f91885201a40ce80111f21184612a86110421412642a843aa08f177c2cf504582b6052419a4d55819e355406850438a463f92820c06d1e7940fe2c4903d8bbe168281dc1b703720cd26aac3dd1aa940e6026806d1e8140de2c4859ea06b035c005810f05fe087a819c227006140c60d08583106940be19481bea05b0684815c58302cd40a62f9859e9fa705f47e99004a04f01d403b8334a04b21ec3514c6b848e31ac4d5501189fa14ec28b8973110d038678f86250a622a2c25a842d0a52029c26c85df0956167c37e862d01c24042811c4b70a5a111a810caa303b9407e010823ca03b191c1478f3f015d406e80981dd0fbb20143ee4f8780963e1a80cc04d0135405e03e8334a02713348094a5b833a296c061501581b203d2809c1a5018540462a0850ca01f01a4265819d02e63eee7dd80c2a01b12ec39685350b4d402e3158f1ea013018404450079fd602aa802c13301113cee15b82071e75400e02480b6a0031ecc3d84fff897e0a8402980bc9ffb12fc14d80ba9ff706a441d4fe99fd23c127fcc35504fd3fde26681a9018d3fd611180309fe706cc26c8a329fe317ec2d24fef82ae3cf27f6c0ad1fd71ffc21e4fe98fb23f9e3e680ac9fcb192c32486b09fc71b6418f4fe181b205dc47741118222086a7efca8b0d62192c255489190c622427eec5430a193f6e12f808a939301644e449e9896e27a27ecc56b04053f3e2668fce93d318ac4f44fd184ca3f44558411185fe042e088801702153f5e5088a2513d53f560048f2a8cc301e426b88db01a20afc4d7841302b2080a221c4b70c42189c2218a8b0b4e19842554a1f8e5a1c7c5458a1f0d613f4e51280aa9e9f3d3c7e8ca2514213f3e0d480c29aa3016c3158d509f9b03bc5ac4f7d83363df27e5c47f01353f2625d87290cdd3f1e00480c488e7013c0ab84729f8b3ee43ec87cd015d3f0e3d48fa89f830a6c7b64fbf8b2e16242c685930e9a1e8a7dec05b0c5611327ddcf3901611e963d387a50df61d321edc3db0e0e1d327dcc2b71e093ede247849d0ce53ed679f828a9f6726bc0678a9b00ea0b0419a4fb1819e01d419a4faf8ff212323dac42700ce11ac3da885b08753eb6026806d04ee3eae0ab80988ffb160c43687fd02cd14ae32586490a3e14ac35847d590b61f540554fa98f9602aa7d3c00901813e96029829301693e8e28480e288e711cc039809a90cb1ed442d480f8c3603642138647040e123443688650ff2203c42a8167043e03c421f4fa18246049c0184f979e6e030a7c8c7d9018534f602a84bd1a793e3e00f809a9f17081c145445d8a8a117256fc3e515bd3e1640e8647056e218c007828a9ea3191c10387b510d937266e4843c95530adc7a88aa89f0311ac21d4f7f82ae02827bec2b101993dd600980ce9ed310641004f5d8d2a22927a4c4d700f20ac406a4f4380b21132316c6250c5a1ac279ec04d04ee0262687c4051a1d3ca601a80aa9e3f12d402c853308993c662c1883a9a17018406141438286053419a4c1f80c20312575c4d700f2035255bc58b0b1a18943584aa98c8e0adc1464a41835223bc51ec00701852376139827b0669236e26b8079019d235e03087cb1e6e03121ccc0350731235626c8ab6918b01b47ae48c382e22aa23d7c0410f5d20ee01e883a913f130c60f489b89862baa449c4271a15223e26a8f74911b02947b4443b884e10ea21fc427087d10e62138438887b109c21e44538852114a22cc42908b1115e214845688ab10a422a484f947a211e2618a408fe3213c3f847b5908e1ed2407c847101d1ff642387fc8fc3211c3f0486391ae218a008c8d70021202646b88089103226c446487b9136220234ac8dd0d2921ae46e88da90d3237444f484591262112282c8c50a091eb646287ac90c32314430483991aa20e23d4c8d50f51219e46a888e8d47230c351450590f61412246c86909192196433848c90c72194246483d90d6123241cc86309190c9e41e83268f5720e419340118f5600423dac7b500211ec63d880108f5b1eb400847a98f520042782c4cb1e793c0e0278448933f10b44cf46c78bfe1b1a4cdc3cd1335172621685c8823b1e1c08e4465885e119222ec42f08b9033605380cc81ab029c06a4efb885e3c62286c4310a1902ee05280ba817b029405e40b5814a02d2223c42d088d118e217846288bf10bc22f46138866184a222c42d08891136216844c889710b42254449885a1122067c0a7019d) (ReplayFast.packedGroup 6 0x22408a83cb22d146e60a880a09f2f3e5c0444485802612128dbc0210c6211828dac07308c146ce305863aa36317fc1015183899e460a8d7c4c700c213a48d6d097011546ae0368ef6a353012479651a780f23bda8d2c06d04f609cc4d780cc93ef10344fb51a38f660a3a8d0c34f062d467e1878236a33b0adc062519b84ee0bf28ccc6290c461ac2883c4c509d542be26190ae90d3124c43443c7878e20fa7acc4cb220d20f62ff87f28ff308ec11c820f06221ac2246c64706ca123441e87f90f6605ac00590e0876f011c7ac88590f66269c30d82070c8e3d54870865b05fe0d8438783b6a32f12fc15180baa32b0fb416e519389661a824b2c5e712c94646340864709d61f963f28656a31f00ec237843aa31b292c83390eea317010421d510790ba3cdc03490e7018614dc88348bd917a3c5a278c4af0be213c28c4c2c1057e051c4d78200a30f12ec252865f0b4d461626785f1230711d4279518180ce115a32ac70f0ca939060b78e40a2ff17f427c517d9e8a3c0a8bdc2650119223e2178471111d430603c9095885e223a45dc5890d3712ec45d42bd857a0a3a28dc4bb2129145628d869b0a290c8619e90c08283046c792413982820c8409c51798966400a80bc07b202d45de25c8446a2eb133c268854ca2e7234c37151719dfa45be2348eeaa2db162426a85c0a2d711bc03084c70f961f3c79b87c5018a030c0459133022a0f2c1229169868e3e728b3c17b1481459603084c7214f429c044515f88ea457a8b1c06708d60222556c057155a08fa8b0c98904d5457e2a28574a2bb13f428b515b87aa06fc196841e92b3256405551598d0613b241bc263106d1f5e03084c71a161f5c89942418c0e09028abc17314b5455603c84d708bd454e1ab841ea2a311bc273501f8026407a4b2c4d109e51efe1ab87bf083d0c1e4b28306889b12d4226514f80ae04348a6c02b0479452e26590e6a293131c273514781b223ba8a2c1a91a15450e0c180aaa28312d42224b0d960e2c2421b8b0ca27f166c5bd513d897a063405d513b832a042a89cc6b90dc144de2de83e10e9535e66bc8d910c3636b2626c4bd032e02f2623cb4309c62cf2621c62d1883016c2264c3d81b200f488f816a987730ec6268c4106ea311a61dcc3b18860dec61e4c3b86ee0e0461d513580763724899511d82064472899c46f00760222898c041015944be26380c4932701844c980c4a25b063c895c72b0b4544a60b785a2a24f21bc2744a419e6a3cdc2668a4090eb1fe443a51258f9a21c427450078082401a891c855087944860928030a23f1fe43e880b0a23b1b6c18e511b824600c288ccd1b0c36352a060c0610181431637890c50e3221ac473489591ca2252633c4c7018d0e161c2837918cd445e26384e8a22b25f42744815808a10ea35dc6bb102923860f688e0910b0104442843aa227130c27451118072443e030808a8f5f109c3d7510d9e6623ba83ec05720fa0422885c017002604b222dc54d08b615fa884c68109d5441e0cd85c2a20b194441c51038092026a880c58320e1414e2c181a120a61f2a87fd08d09d543f62a8845ea1f71f3c3e6885510e210ec273850f21f317342d150f780d2115a2d4c6791621168e2d184930b5143d61ee82c4a1e712cc05b4fa7856e0b6c4138825103a3cdc7d39064a09f05c482750f182e602ba093c127023e026a877c09b013a093482250ed80924142875c4d309e543a60cb8297017526fe4df80b0a1cf01a422a50e58c02104410150e392aa13aa185c30b020d4386323828ea1bf019c22a50dd92fa10ea52dc04101551f8e099817101b203d43f18f371e6a296a828c4bf20a1436e30282368cf31adc36f46718ce2125433c5023810a2632539c24d04fd1bfe018825306690ff653983fc8dfb1bf437f84aa80b301642389022a1b30f3439c50d78026008411f50d588d2139a869c42d096a12aa868c4bd031a1682867c42708de1eba866c4af219717e427b50c983ea0e7420f50c780f2135c06850c58de21ce2781c6bf06860e0431f48ed8d7204ec47686e087f70f041fd44ad895a3c0a861c3ab13314306077813a90971da41a286e110960fea85fc48910e613a285ec681113521b60d4858310da030a418c7cf0f9a21547ac8831087942ee01f80aca17313a42448656a16f424444d50b5852602f2136c26d11bd42ce1f0874c917717cc84a488d8b4216a42c0870f107222bc32c46a180a62232342c68511760fac44486390d4214ea858c49d18d7268c2e083e10e8d22f610482490515082e103820b0412187a418c0670f86217c044808b08ae0d1c635481386760864181826b117a20c230fc26b1026187a857c0671fa600ec21387c310be21c4044845509ce04c42e881d50156205c3e7901110aa1b0c21e50ad83660802847c589211d21a62528672902721a440943f98dc2212c1fc50ab80a2064c05e5005806e4012854c51d0a4e3f92853d09709cd42960c68ffc828f05640a383349f2f3e5c3e04fc3840e3f0a851c4d90366033a850c7290bf6169484fc4a50cdd4276357864ca137081c00850999f2e21ba3f0c7e110f13e4606c8f90a12f1f2443c4fd3806a3f4a84ac7290b3d424e103821ca1232184439508f89b2170a797cf2f015942364aa80ac8ffb03643fe508b807a422403387cf0f8a4012844c03d0159)) (q (ReplayFast.packedGroup 6 0x3bb23f2c7e51a354aae1ea841a9a37119c68d8d3b118a4636770846b19bd346e233846f08d2335c69988c580da01248c647e588ce01e422f84611a361f9469d88c504260a0421a84251dfa3a6466f861b04ca2cc23f2c07908ce11bc3f28ce7195a32f4943861b255d1f96109807908c2117c4628d111a42352c88c905f0fc9346e959846700f2431c46d83dd08be04a468d92aaa567119c03c92b31a3701e4230845f20c223140268d1aa567119c213846f19ce32b49438cbd0c8e13142e8868109d64ac6940886ea55f1314956c5d123211f9634086471a861f9488352aba4fa06fa398d2a70b421cc454552a9a54e1c9c54552a78b4a168c2938a8aa54b06040ef52a387e2077a8ddc49b091e46ea950c2c115360f5417c5033846a40ca7edc05f1fb6121283ac07520e94a7e217848312214a7620683b8a1af124c25286749f673ecc11c90d704de09d494a8fb09f670c347d9833300ee355294dc07911b606b46aa5187897619c48c38676a5333bb494bc479252d1ffe05887ff08754a5e0ab9292a52b0b040d880cca527025405052918986336245ac14b116949be14c926ea51f01040dbd08d09d105162618e3a825b16f42df857881bf01d40db854701be0514096528d9caa446e2e78e4a812b431c16088db09ae01b413d911b012a118422f81291e45446e13d90c705820afc46d84d7085e01b4830926108ca18c488d528b88d238e2944c29923ad3f7e25d8fdea50f42546715285897619bc252859ea4af123c92b5283a49a484a940c4c524ff160c41c4aad861e2ab411c812f04be023293ec46719be11ac8608ee0a0ef04cc802800701e50c2613a830882b741040ad84d900da41da93dc583034205a293cc46909d149de2349112a4eb09e404c527388ce17fc87551078ba2441a4bec43b12fa13b2938c493094a19da937c7330ce149b687180aaa4d713640d98a9aa4d312ec33b4309861208e2933c48f093a19da932c6d90631498e35286ab0c653ec64d78fb0a4c304a419a525f89761ccc0c7897ea47305dc0b2511b80da029c46e8095223547de1878238878b011c1e24fc3807e3f0a436c4cd10d93e462658f908f6b00ec3da48c58092231289ac46f22693fee2c18ffa987b05dc61e50a189764282476c34b11d9439e26590e6a2bf1d948fb5143808a450a864c5e722bd1f8e01b87e28a0b0d34864442b88561412903c4bf247147ae1ea9206a3bf0f0c8f550f7899643da1e4c3c923bd44b62fd912ca1d312f4874525d896602ea417c4bd105d30ce619843ca15712f4855525b897a0a728f9c39f23e545de02a9176a23b0d4488e50c38daa430a92cc6cb0049495e24e8674a4ab3ccc0b65253a49a13a28ebc4bb23ad494620682fca49f1ea43e0808aa49b25f421e524b87a60b2a8f6c04d23d90c2e2678477150d050e0a1830aa493055c4fb52478bca1682922c4791f0d467e02b919e9c83462c7208a5aa487109c40b524189721a82256c13301e511f623e84aca47f019c899523d898611b48c0523b895e17c487550478b12411a91cc2a3017146162579184a46f12c434584f49e7b052c79e4f41809a3d023dbc06d0f6d48d6267845ea467484c918c87520ad48be2348820a45b21bc79b8871103a0adc841919c9eaf12c47ab4d0180c23402915c115073148a607c8030a44f143c4425213898a484a912c0612025488e2f884f6a44322fc46c871894ff10c453f51a7a0ba06fa2ddc4b30172134c23a91a70b76236c27a825307ba0b8c162521f80be066c067505782e2415a4d1c42f09ae16242ef85450956268c2e0859f037231fa90ec8bf11b1486e1508676a02b04cc0b89014a4331f9444d521788f6208a10ec0870012087290ac079111d3ef625b8fbca09712d482540c590a2216c42a8f370f9221cc062808b05a613a21e2c3c508793cee132806100723cec04551af84ca46ba909c5d109cd439e23590e6a42301542929176a41f15142bb520d88f626da905c4cd01853cee3e08f370f86207479d520989a213da80dc1a52035471626891c4a40f07ac8a94e238352388a902c6f50e310c163628304a40716bc0a049978db6040c4cb520184923c5a8ffc3490dc147f61a59138a3f70d2437251f9854a1b928fbc6b50dc147d63608304a3e70d348f8c6d5063147be07e8198a3db09dc11d51eb8eae47a6378873a82d73d6c79a828d0512122c005816aa3cf1b8438c886b1191479602080ad0ffe41ca405c80b043d212e35a884aa3c71854287843ea3c31cac2d251df8dee1cea8eec34f0db208bc18e43fd86820ff4135435386a60c6a524c3530d9e0c621c5c17b06ca02c41c58a490fa1476e15882faa3b31f1404351d78e6619d28eac2b7233a031c004815f0511246e48e891b006143be1ee90ee8fdb012c3f64f5f85ba3d7c05751d3874210828e8c0c7210e0b6a8e7c7310d61472e2c484d12395473613282dca39717842e351c9a33a449e79b9126a28b13348a24cfd856e467484382d8817b014c05e429d80a60a7405c40bd853a02f2047c0d9011e1fd442080f502d60e242878cfca35b019c23691aca38f135c03c88db08be066c29b85b4a38b17bc27951ada35a226a8e0c4d92381470e3c88202a38306cc51651bf86a20c5a8bdc13322f5117626a845ca37b15148b651bb8b4e15842d25169983e091403080c3006a) (ReplayFast.packedGroup 6 0x21444104a839e22440434084c5150544067888d451436004c02990a31cf143e6153913ca0f3191c6194e4590de3736323928094cf18045334aa7861a042a551c4251729105e20b81fc950713a44378427220121ee8ae887b135527be3be8c7e8873214c21c47e5932e0c6c36a85a282ab01340aa9274875347c4085406b87a60b12028c7e500d60ea491880511d31218e21e88b30cb5215e10289ee80a3014471f414187de3912047c17510c62a8c229405199be3bf40a08a8319be023c92d8aa70f861f1c402803b10a610ec28787f51d6a0fb402881931dea06840ba885720592a9e66f808f1506496c75a8051007614a40c98ef507da06842c181751b9a04bc085810905fe035c0b387fb1e6a2114400838d152e1c3c87c4a8399be023c77e8a831dea2a9c6fc4dcd834202240ed800710061fd48164aa79d6a0fb4099817f0fd12a0e1e2925b1ce1215e0ed80d715051fa60d08aa720ad023e0478e3e82830f14738408f99be3bf41e2882f011e05046e643c58076208430d826510b60f143e49078828304cc0a0885b0f9202341328e7082832084738412d91020502047cdf924b63ad40ba84bd007604cc06c808f10ae216c3f487c901ea40142878067025a3b8a047c13324b63ad40ba83ed0bbe12f401d843b0a1e04b47718067200a023c3e152d98f36108295fc089011604bc12f914ea57714a489d52319a760ea603587e51a9a0ea47525115a22a2082894d06910e13a0e384836e934705d4431c36524f50ea61d48e4e8ef3064c2d043a990c60ea46a28e7c825b162426b8079085e029c2a285df1346416c8b6908f0b3e0ccc195877902ba04b21d4c863075233a2740d07904350ea61d492131d023c1c4178e089d033a0c8c7850f1d013a0e099885b0f9248c2740c133007644a404687c310123a0c740820704360c0475d4e83a4264afc78343a9807621c4429918f0a1e4aec70190ab054e42ac43987c510e220240cb8e830d0644a4046808b025e00241d44e8390e61f1443b89bd10e22024894808d01160b74097800907ea0ea608582ff0752086c2d185f31d054aee43987c5026648c6046912984ca39ea455c6812329218e788868119d2496c431921309d2034c340925b115638147aec82f1e11230e10786129157230c75e48639e2233a492d868110e2244c641870f10a6463c2878879100e21cc3e2881d084e218c4558e05032620bc7ae85a3098a17cc75c87131e1d22ae0999005011a002483282b105a244a457548638d0221c44898c830e1e191c429918f0a1e12f421380d31eba218c2c088ab0b3e177c91848c387da4aec7a488c29ebb244c3238c8310c61c3c2c08f5c9157130c03388aaa5af16242ef859f24f31c3c6415129833607840ed85cd225148ce287914ea3fb0d940ba8bc8811f0d9404750bfa5023c1a842c5892109417603c854508c9409627e902522b93d7625e81930b4d039e07387a89a8b1a0485f4b97861a453a455c03b113646b4438886f10e6098c429885d0f8a10ec21e918121be40143618f1722ba21ee43d88aa913b3c6c78b88a3113901ae0358efe912339cc410804711212e162c1848c8de70ccc379481b90364b52448d2cf10b10fa62c188910b6901ae3f28d4500d60fa47884af786624172571c859134e197254fcf5b20c921f630d8e1087d3393c1f48ea48cb315bc2b4859e87e7186c1e243e98d02196443e884707d2025c3498b7e87d31a0443e825f00da012404d84e910ee26f4349828715ee2e5c16c82dd03b209241f983e907ea2e342b0856d0aaa2e145cc8b8923fa045c4a988c6940308a41a783a7062d23162f98b8c90fb2a7c0368049013215bc32c86810d262e34421c5d11e11196634084d914962314158865904be12f4801819701a621f232cc4d91496012403680990ade15742b484d90d02029c25e8589257e167c2e080d30e1e210c274892510e212ac48986450cb122f678692331c11221e02484bd200602e40cb82a690fb13a450082d88f57390c70146f3865e06fa035c06b1a950ad613c827106690ace15982b50f55140e08f833480d734840358d1088a70684571406b9a8a34cc261868124f221bc42e88710fca214c40e87f51226109c3238f4710c6196437986170c3201ac21d800108aa115c2818f5d117901ae37984ff0d2a22fc452888710fa22f428b845708a601ac82b853aa0c7012483152d58c8e3e2a85fc821008e186c42a90bf1865351626b8d4508f22312958c50f087135169588d1309ae01b43f2847920be117c6a28537098a1744909886f10ce16d2969c2db1e93066c7a452d1805608da89dc30f22754b161ef83d30f414ac682f84270c8e350c95892c4a59f186c964c9a70c8e4b247a352cd81b20d940b252cb8c36424a454c17111514b263d9880d21260b4c7c5528780f211bc233928719ce32b465e8681220d4b1e2348d32a58b3444690905f0d02441c6a150358fea202481a902c843b04cc82b87fb0fee20343e2821ca56f191c95b52c387ea174c0ef52bf8bbe12f42c481970b414ade95f92b6a46337dc71d8ee72462441a960c17f03c54afe52f8f8a8b6b06842c185b49f5f160c7d79056a57b05d424652bb87da05d41b282db02d6209295cc5f3254d4ade30d8656a56b416425550f591b643d486352b3840a08ea3f2c7e509ae4abe77f8d1b88d2)))) (q (q (q (ReplayFast.packedGroup 6 0x39fa90fc64f086a35e43d751f78056006408751db8bea0fa288fc5cd22910ea60a781890a520ea41ca4831808220c27acc5891eb133ce0c48cf2a22f19f4351438982f60e2282ac61b1042216440687b325aa447c8494fed8e26060c4df438981621f4c422816b06ca0ac482a83889fab0d943bb83889063132c4184e75942228948044e71852247da6f8c40d222d374630a8fec994f01cc7a044ff89fe329c6d781570832119c8b691050082028412f860104063da40b780b10fa61f2c4068f371ba2066c0208df11cea424c7384e7588d239d47354df18c36151c2348e6a9ba3097c020905f1be24b2c6e84e75898e3f540614dd19ba23fec73a510588ce308e13b8f7e89ff13fc653848122d913fe27f867b1b5e010441aceff0d47131c0db44ff994e476c6d784190e9e20d40e38041084e02b426387cb0f9a224c3d7888512da21c430c86170b9a441427f8c231ba23fec2c386a30bb1476e653841904ee0bec8ed921f0832466c1488eb504ee0bec158804102d5487e15880412255476e20c8ca704ee0bec158919b0522476a653d21f194e1a3477f4ca79b5e487c6534f2f80823cba910d22104053ea680b9094994f329c233916d1dfd329e20c922b0c063ea452784d119c63e0c7fd8ca69f53010450880611f5148ae20c804119be284403085fb1f531f2c3e78f370f8a0224045812f04be3ea2910c11f03fd45b6346916ca43f36bc167921d0082224c15d521d88de33a215dc0ad0f9e1f143e58f37098e33a40308c1f0186022415c82bb2455476e020816b1b1145b630184f8a257131c7e3c0ad0fa61f2c3d98f371f8e419286ed0dd09d1308e0a58c22a22f0a4417e5105898e441488b4fa984020bec060c19b056203020a2c041028905ae1b2817b02d63ea288fc25f23b5444e24c849109ed442e2cf90bf8a4e0d9a846c07908bd414e0b981a125851ffe020859f0b4a143c0b787fe83e712bc2f881f2a06f12bc2f09036a05b05dc0554f61808210f48c586152465044600481109dc70d940b54eb9832a168a713c17b02e6389a73dc25f05fe08e26e6c19522552c1615892d4956314a4085405180a23bfa1cac5f50a52168a1b5c39506d5298e27e811713c3298c09d48a98312168a0fec14f0bea06242d181fd23e6042a44ac46b1561039e0738088908f37e478c8ef4906b151c3d7473b899249fa26fc173223e137a34ac433041e00c22a3c61b1ce1138e2a6857489bf05cc81640f58a8e442a028c0511d49034e2fa81fa80a3034c23780f50d02339c07a868101a6137c271846700a2109c34a905f1e0e1cec9188e7b21761f2c43391c7091642fa39dc69501a6119c07a868120be3c1c26f84e300a2010426b806d08be14dc726905301591a5607a8681108d0ace471873881eb0144069846908de119c07a82b319d110ae39d88950bb10ace02081570142097c77690c705623d8207ac05101a6010405687cd10e203d494380f501a604d6234846f19ad03d6028883513c203d402080ad0fa604d4708887d259104d682f8041015a1f3443887d3220e4b3c73a40f593c201440208835015a1f2c21380f520be373472340f580a2010441a80ad0f9a21c488380d313c2417c02684d708ce01b422f85370f9e1f9c3e58f350fa626f44d384270c8e320c7a381730d7a185421b8617160a3adc75c8487203a37f406c8c3d11523b8c07a842b0dea04541fa81350d2a0acc16d501d82a24aea771c0d9187a10ac7714eb98f9a21c43e584eb107217542c3858524412c160b980a906e646541b282ab04be4acc80e49ff82a214a42bf49e19a36034a423d16f01a520d6069846908de01440208ce7015a1f344388eeb20be3c1c8838e4c81a7034c7524145898620c2069c0511e221a0402080ad0f9a21c4276888509d227fc38785cd098a130424387d3137a143c0a280d300f220d42d183e90312034475c8e05056230f41bb82da906b06cc2a2908e81a7034c1f4c18f0b4505160288f110d02010405687cd10e213b427489ff0e1e173426284c122261f4c4de83e9028a431c15882db07ca1dbc78490c711b60f7403c90750a8a11948b686931e2a09643d389fb0669051626084872522034c42381450b1227846fb8fd3243e20d2541c34d06690fa675283e902ae01b402880411e221a0444980ad0fa61f344de8871222613a426080d105620b6412f80a1013211e40268e6a87d301448468a830082417c1f48b04a0c311e4026906087d3135c23c806d08be14dc82f84271c363a7432384c50ba20fa2582ce1d1d3e05cc58292129507423482f805100822a0c34080ad0f9a21c42749101898a3c22541d08d20be014478384c515054236752805100823c4434080ad0f5e22143e686190c2e21c488984e909da121c4ff80d30b9a1c3c1b988471c7617542c489e11c0a144461e8ee3a40a1bd490e4a839c9a3c1c448c5d112d906c6846911280a301444488467150644040d88ee2a5b701e496d4ee388ce286c0098ce108d63b8c96dc4d708c249d6863825921e948c602687b691232a0c93a8053246206c44488e9aa4eb014450d8a82a46306c477e4a83836234ea4ecc52f062a04320d8c0511a9a2a0c234846f08ce286c009804919b2135c46d90c708c206c44ec510180921eda541c0511a9a3c445418a1b0026014c85186471d4213142138e5d24fe) (ReplayFast.packedGroup 6 0x22fe2408f4090231a348bf4711890246e230cc48112c9037e06f8ce88a23133c46b43ab8ffe0eac2d04463833a13fa1b1c82110b21ecc58241a79036384a06fc0df00821ebc44280ad0c32185c3e987cb0f9e269c3d987c5034e134c1b1893308c63f4c702446393d6010404483471126030416784271b86144407384af041217c413584f7102219ec34688bf19061c44728436381be069c2698f2f008202b43e787c50fa621143d988850a1e1ebc30a8363051a24cc95f82ff1d7a060423188311e2924ce004805f1dee0ac483248318d1a293a0d3c041015a037c16781a7051a461449980611fa620c46f949339ac2422c6cc48d788ea13c20d3c041015a0b3c0d38eed106236ba0d3c0df099e11d427880df1e5e069c02080ad0f9e1f14442850f0f5e18543e58f370d1a36bc0309013257e18148648f0887fb1c3c1c641a7808202b43e787c5110a143c3d7861506c6224c06082cf1c4a35c403089eb257e0bfc05687cb1e6a1f4c42287b302f6235c0b583650716069c12283870e260ff2497c11720210ed62578a20873312bc91140df81be3bfa1b1c2911559037e06f8ce8828b1cac0cc40df81be0d8c02080ad07323cbc3e787c50f963cd43e987b3059e0514442850f219e18547768aeb0336235c75e8291155a24cc7024399808202b416781450182431c71c436380820a3473d8dae851b030472740df9e5e010405687cd10e21f3c42a87d30f66433c30a889301820ac41da828d057e0b0472786470516484c0048f091fa624bc702825f01bd0a3605687cf0f8a1f4c3d982cf1ae2191c146828b001208247e9892f0112358412f81311ce20e641b18d889e5f224c73e4e7b815a1f3443887cb1e6e131c73a8df19a16073c8a44933808205f409989b3200e1f3c30a87c50fce023473d907681bf24cc06f8334972b21743e540ab924e02aa4f9c56f0b4524ce18681531ec1235e0bd84ff86ca4384005816488c71c4c1f8838c88b7047c0ae43b58082131c46b80ac81830304231846708b60ed40369295019a06b446e8f7e876b030422d90c708c6119c27f8135231a45b41da445b8182118c233845b05820afc6f881571efe18047b4827b01963ec222dc0c105820afc231846709fe116c330c4d3150d116e233921d24fa463426b88db00f2423423081ad0a8618f419a81470d56104c3a68f010c021bac330845b0b3a1e82231c0c108c601b47f78041126610645ca90551cf924ce060846300da24cc066819b1fe613fc0208205087a3c3c42891a50b063cd445a89f31c1524ce06084631f5a24ca5cac0410cf62e52231c0c108c6134c7d98df189fe3c52231c0c11be2431c231825f008233a47768067125d118e0608df124d613fc78a841905f619ec2318efe9cd7217486f4df1926637c413a84ff018239ac78a4df19e5e24cc7f68df09e5f0ac40208f2e9fdb03043238933008219ec1718c330c2a121477f90a308c7118c7844933856201044994fb38d1a4332735c4190c024622571c3c307f913fe0608ae309a613fc2338a86994f120481c4933857610f442c87b325aa39f227fcca701822b8c269842710c63c247358ef7218e2a6c03b8eed135e132413a858309fe24cc75e4e6b80820ac473582911e5f05ac75e4e6b81820afc57184d305823ec413a84130c8e010417e867b186618547d983091c0a3fb475e4ca781822b8c2698ca70cf64332653c041172b0aec83c4ae39dfe0304571846925324872571c67d0182118c4e3c8631e1124ce0bd848c90c749ac16085eb214601dc26c886292570d248b04863828e3ec420990ac8a8f186c43144ff881a271a231c4c5251d0ed667583af88d63bba102c61b1cfd03060608467040a46141d78c2319d211ac77643af8182119c10285ff09f219ec02084af150e126c1d7816f01621f4c3e789a710aa0aec21f892b0cb90ebe24d90090e1e3cbc32e82bb8c3639f2102ceff040a0304233846908de33a46538eec840b3bfc27f864f086a39f430d868f084a3c5433e8b9483ff008400c809a821f01cc23140c183fe030408784ff1b5e3c5416780411c0a081433d8e6b016217e486684f9099e1204776883119d1081602082051d7907fe27f804103fd08163238fec83ff36bc78a91171dfd03060c782bb081a151c14880c1233619ec13b82f3008217e410281ff0e1e0f74166820d23da1854571843c818301042068547052236bc0608ce8857736bc2a384ff00820aea1c4c50f0e1e476a060ca110f961f3c79b87c501810aee148840d04260b3c327868f23360aec77f43618bea4922102c40d0bf207fc1da83d90bf212bc91081ff12fe0712087c54709fe36bc3d7810f1e2a185410287131d7908160c48041222e015c1b082051d7a0e246748f3d1a1e46c21c4c041142239d444287d3025e143c4d3810b190608a433d838886c3015c020802b00423cf46748e7520da2212102c041047647b412f893319d1043e020840d0522061c187929d075e1c3c1b080570c8e218c30a823f00560814087828f0a1e412440f50098bf212bc2d2454789fe487c91585470f5d39ae7028cb583063af22a3c2cf0082186c2a38885015a143c3e587cd0bf221748c28e6b099634348a58cb50a6e055c24085768183018480489eb025e097c0fc80c105e53e5e0308f96a36333a477f814b236148ae0208893222e)) (q (ReplayFast.packedGroup 6 0x127417481f8819713044fb8041196a02c43e78855087a17d421d850f0c2a066c0658f5304e6160441d40cb898206b42fa84bb02ae4a5c03692951fe627dc05392850e5a3d6410182fb0b2e0afc06589af04f639c27acc5f50826079c7cc85a10af2162c2a641f9891e07e47db451b8d12106428d4e7582ae18047b442738976167c396866b0d1213040ab806d252a27dc053827301960b9c73a801b1f5509ce13982f29ea701b417480d1019a07bc0f38d9c9ce33eac17e801b1ce10bee17d827384f609cc01292610af1146e30082030f4a3efc2b3851a9e5f165c33b4dbd883217ec10141f98cde0b840fc859b04011306260893393ee24ca260c9f71eb23cbc2608f5909b241d472782c113ee36f446e8f529b7b01040548173033202c43e788551b793d8625d903e9eb3393c62489f708f2213c77f8041036e19ec0208885015a25b428787cf0b9a17442ea8855087a185494287291e153cbe25d85890e66177c3ff4dbd8976162481e45e38b1212ec2f18dbc9cff17cc39487a29ceb12ec255865f0ffd39c625d84ab0cca1ffa720c49b0d353146196902e989f036491c4c499c8201b494a89f71efe09ec1398e711efe0b7c1728c4905ce313c03692951fe63bfc62386010e9631443b08f149ce303340d683349c83130416082bf13ee390416f8b3c9c83411405044c180da034426c84c113ee3bfc727884312d938e61ea81be9b7b1ca43ff49f788ce48ec23389f7057e0b046de92ae93ef119c03687ed13ee034486384d91dfe11a49458df320623b926ffcf3520ad36f682292928e471c8c8e74c47988e2d1a579c17302ee36f251ec6a70c9927de2338f7f04f617d48d282e5231121a60bd8177193d05a60b28169001620d6245828e902f01848024477895e0f2c2f087cb10a23902206c1a91bfd0e2e2c48da0841709d4137833481e714a46e6404b841636bc079840d009628f477f428d8be23d5a025c04b01e636bc105840d051a010426380ad110a25b447f87cf0a1e173442a843d0c2a4a14394838b0baa1744777905f1e150e2e71c8e5120be446a146c40d051a21a477f428d881a010405687cf10aa10f430a87d3108a3814442850f051a131c351896d11fe1734942870f0e523af40c18477052a205c1c58e7e902f1c3c7ea438b86020e2a23bcb3d08f23bb2206c0410cf61a2c41a420b809636bc06f82cf1c0a082c67443b980e611dc91a4309887a10ec30a850f230d0a360c7840d05321ccc1dc926f23ba4942079c04b01be36b406f80f31dfa0c246738e03095e037c40b8e4d13661f2c79b8481230a2594775828d1e0d205e0ab8869090202841768b3c8613037c70182cf041503ce06f8e03059e03cc6738e710fb2217c43891490b9a0c2472688ff110a3bac287807308f2055c7a089f70afe2bcc5248fcc86134524213817d2426401c40b8f070612417c7754e7181be1f344d991431c9a0d8475d453989864352105c041084e02b444287cf0416448a079c041015a1f3c42a843d110a109c10585388107086c003808301e5384639485fb2509082e36180ad0f9e1f1410587ca89130cac708420b9cea018488783470416039a096c0ed0875012e02089331b5e04b46e884890d1612c402588850a1e0544388848104ee09ec91b87ed167a127400f82990cde47c40864a3d890217c427c48698bfe120427c4489891239c49378041015a1f4c3e587b31e6e3cd44348e3f1d6a060451e4869910a143c02584c711fe25b42e692850e5a1ca40a888691c721754777486980e611e404f84f1804a15fa244ce71244e062493784bb0296235c085827704f60c648f8909f201904b60208dd11b5e24cc072848909e21a2c9378511025a010466b900f195904b602080ad0f9e1f143e5885d1e6a3cdc3e987b3110a39d40968e3910d23aca278cdaf01ca13c2434c181209a0d941f344f199d214e477f44898a5224cc25d8daf0312329c2fa84f10b4236747ab8489052a21a4738c0410cf620d2278c29902910f2e26885e11eb104b6020910f068e018426590e7230241bc7828117048e0f2c2788327202604b2708c329059913c61a38061183e030c12284f0947b0d940ce83e7147a0592244c3a9130a07f21f3c48709120f9a6aac809043533ce2e7896c994f16240c49246960b17ac9074aad8baa25b2510c4a50b4d24ce06f8f1091ff010405687cf10aa10f43e688710f96217479b88850612452246bc04b19e514e650880411cf645aa27fc5e7099e14e2278c11507963e72231c5f11b3a13c2207c5e111fd0bd6399926882931ccc8c340df85ea118c06f8149008213fc0c080b10f9e21544108ca71cf90bd606f814908c6030426e8ca7081d0a360d2906e8293052406f80c108c601b41468eb51c7e060417a428d81be118c020828d112602b473e87cd10e2484c0ad8f0888c70a3402080ad0fa61f2c3d98f3509fe06042318dae917f417c78447af80e6491227fc1491d790eae17b82fd07a6101c8a94309a1ee452c8378f0504923c5c3f5920285eb010405887cb1e6a1f4c3d9816b1efa13fa0a4c7af01be3cbc14882f504ee410481c8615061208e40368569029215bc6aa848f09360eaa207ce3f23560d8c70842f581be3cbc13b82910f5e185424282f5117e3bfa17acf2f01be09dc1488daf00821a8c88b867b1e2a103c17a82b12255) (ReplayFast.packedGroup 6 0x404e26990cc9e733ce480947798a661de223bc58908ed4a760c690a0a537012c6934feb80763fac508522d89a63d5a8a5c4c7245a4422837c4c710a2215479b885d10e641bc8a585af09cd3c4e1148f128497092c01852998eb20f3437088e30e794a5e3818744a527191c8d142cb849a0b2a740c46901bd343e23d84f4835f17ec39485a281eb3dfc07a81b5035e237207acf7f02ae08046878405013603d446e48298072209c41488090f8a3a0251bc3651346081c51b90e0a5170cb4198841e94bf0d94757428f8c8e081c32d8a5f051d21f643e8e4c8a8f011c2a34e239c4635aa943c2191cf917b61b28ebe8a1717b4285427d865e0ca413e461989661862653c529194d3e0e0c48f82a4ff05cc52087cb22ad24fe0d08173127e455a93ec0690fc149a6302857e9f07053c55883950bea3e0c0fd839f069a3f861ea841c9e673f847999144a14f019c853526190a634027a5c1171e95034e0ab80d2a08b149c82340718142027403890449e270d3c8f842059e26081476d4ead849a3ab2928c34f0669493e1ea81ef03851f8690987e120254936214806708da493a7a6c03904ca3d32924ccc5248f099473e524585763aba810c1a120413fc625d8ff0a0830dec82052398cfa3bfa39dc4290e7548de3408efe93b3015c4ec41fd8a5207f28d5c6811e2146363408ea4826b04d48c650998bca42624b2c4af12c90ed626883b485830104160439583120e528afc34922bd34362658d0ca0b7135482d480f808a203a82cc4a520b10b9e17391aaa3b311ec5614f2b84ca00d485d8f2b0f9e00248ec50998b1243423f6c4790fd940b6263806121324542735c46d0992160c816883b0f9616bc73545ef8bde142a810d0570ba205c40999020a18311d486048ff88d223fa0d8c04108d206c291acf7320ed48ce01c82650115444613291109cf700d473d50a7898611b4853449d893a19ba915c47b24213f2e0278fca9f1f005c7c75227968e2d2c3298b44a4433b5c746867f1db5487e1ef8746a43b448c162520f87ba0b2a756c3dd24c134966928ddf1e323ab2173c157090217fc05082e7065a0d742bf857d14e7141c3ead175150d10fe02087d5087d0b9e0ab8481014217fc27c82e7049a483c53992310585483e1e983dd107929ce1738a7285af0adc16b919c832306448cb520b8be213ca904d0cf01b61f628e7c7d9018d102e2058202a373096430751b382fa24fc4d94ff18e523fc28d8cf8303122ac48f98394a34b036c43840e7806e039a8cdc60b08c13f1e15b8fc6a313498c3375187937a0b6a8b9c66909e945ae44780132095458679b919c960b053c58240c7856e031a8a4d22d09d1420615b9080a257067483743c7822a0f1c8b94bf1980a30043ad8bf08243047c09080cea1fb19243094fa38ace43f207dc12301f63e8a891c0d107ba033a88dc4d72535142e2599208824b142c09280e2a16b014c85a51178be6478287dc4bd0be2435626984f6a19f018490550b7a16e48f2864c3d707a21c32856c07909ae1182558c189029e2ac284fc7f502cd42362638c1e812b0254025508ba49a45421f4c73307d1421e25f8184a0f3062c8cb45138a26227283bc9db00a1020e0048082888b11c42928444982f0c0460b50758e9a1e72836c041200e02b40b790fa85af421c16b506580c246726a2c4691a8941560249206a09b0adc95b4fcd88da3f32824c46d20092d5e5ab8b6106f62dda800d00121c1222629691768b6f11a40254363840e010c1b141df80aa412a06ec46f0095036e3e68a10801b160c0d085d1098a00d426f8173001a037406d8f290f961f443e68f3510ce49fc402887124f616d42db86f903be484c88383bd0ec21ce423688e9111214f25edc42920d1256601e895897932f6c1bd8bc8a0831b04902503f8ba23b3a81ec46f01bd09d603c84d704de09d481e48019002077281ed03b019d40e602d904a8c1f183c31e47a5880e1e92817c61525613fbe14391b30c6208ea221c4b7085a065439989b70a663c7c2218fed8936169a7f3c1630f513f56870816300213f36033889b212e40127e1c467242131ae28791768fcb0d443f24541893a177c2a08c6a9efb1a247be4fbf88ce2b0a7d6c04108d23eb27d9c5f30e5212ec94290a90cdd3eb67f390ae9f3b185494246558c2a19527bec7290ce13da606c8fc29eb30a9433c4f5388da422a79ec46d1d9139c6235908a95df2cdc8df8aee996b0d241354c498daa0c7a4fbc3651d75276e69c80951db1202e01f80b09007175427544c193b608644f843638602087a160c03f007a372a0f2c8091005032e0c18301101602c204ac0951c86032a0adc0a705821bfa04ac0952082032c7d286a1091e056c0f28a28812b025473e415b82b61a8424790411452047c83381be85bf12f4350409581960124036836308ce027404a8d1b05be3bfa1b1c4c106c613040658049091e02e414b8e050c36081c7aa83011d7913062608f1085bf46a416f91aa926717840df436386c6292a28dc4d920e9130687680cb8196353217dd2c71a7509ee8df80a084e7349c0ba8d1083f319d433886490c65032e06581ad890248ea065c93309820d8406584c1116a09ec0368f3d0751032e70284c106c227dc2608157189201b494a8ff30082146c65a80b10f9e215421e86150bea032c06780cd0402))) (q (q (ReplayFast.packedGroup 6 0x2d417483d300fe124c0ad855d08c6123c20a88cd0382170c12785730922125c4f9846706a2094c37f922911d6110449d84191f2a1dac08d420d88c63004106844a8423265c2d1420d8422090c03f815b1802105412785730922125c4f982cf06a2084c106826f245200c418d82310d6625d2108c07f02b6093c2b98491092e0b3c4cb825505de0bc41088213166908461a891bf063248a4353821084ab056c1a882f7012e095217bcc4100fe123c6008415119a07040ad855d08c627cc5d284930b86124424b824f0ae60bdc2038a83080a23ac11291f3075523ae1a89229006246fc026815c919b01fc127848f01a20f4c15f8a82849f056c2ae846300fe124c247824f00ee31042e0825711d62a6a166c03502d5095e0f58e38849f093c1e982570599093e0ad8c01119a084c127857313e60b3c4cb8afa91d70f4c12b8a82919b3004231844b932e47cc2d1424f82b6024c1a8824f04ab0a0c03f8493091e056c2ae84631882170460082eb016a0bc44f984671066265c1178a8307aa10149508ba5089609545f8441586a203e461a43ab8ed63c2a0e0c1eb038101fe0ad856f00fe265c8f98c010b4509560258d4284171d445fb411b974a17146a4804b1da901fe105815b0ade053c0a8811b23d60f540e081bf09b22fa403f842f085a120a03fc11b23d6082c0a783d5037e03e40e084d902b615bc5f480a700fe05442ae899706a209549328b868237082c03f8997059e27cc6008213023620cc0ad8467082a053c1d588cd11d6082c07c8101180227cc1a883d311e61bfa475c997059e27cc6008213023620cc0ad8467082a082c0a7807f0756233436e896f245208944c043ab85ca0bac11780cd1e862ee447592c880ff082c0a8814f0202300420a89f302b6119c419899700420eac17882eb045e09bc7a18bb9259201fc03c81c111d74a6c02589788757046c36e8213180227cc167899707562e8c24243ab8416053c1a8906b11d60ba412b83aa91d7265c4f98c010426046c36e82cf15f523364b8898311d61ae4466892b048e262a4c0cbb1177626245db48eb92ee25c44c489828237082c60089f302b6265c1a8857317ce046c3618bfb20d62ef208dcc0113e6056c2b9856f0aba046c620883317a223ac1ea8365258d23ae4f988331802056c2b98bd102363104604856f17e615745f585ad132e2f9c0a780e522a61d3c1e488e712e6457208dc9f3106630040ad857317a226444c7899717ce15745f5856f17e6053c072832f041a454c914874f00ee07045d5811b240616bc44088eb079230243be8c070d7e4042105cc01082a27cc167899706a246fc18d82130d521acc35286cf1886300c0ae8405028e082c1218bdd12eb2ef44958bb092df26044c7896f131225d2601c35106361b3c0ad8c01237e27cc419899702ae025c4ed846703822fc45ee929b009625e45dc4c0183e203f40cc82df237d127e1a8849e97d31a3427b425580f209542324be597ca2fa404a8e311d923b3c93e8ec297d3344469d8d4324fa34ca5f2c9db19ea02546c84bdd84260b3c5d1c2e115f52e1e7a18482967f05bc3f240b59f4a02d408091be8477083411d4a219c4e344a4f9c16f13e607dc0a787e4882b3e9420a91be93e728840b7815b132e27ca510c16f06a247c47d2827284ab095420344638ade056e1a884630636053c0ad82e906a2118c18c89991f4a084c17882cf14412cd65958b351692262459f4a21932e28841398afb95f62c2457f8b111313091465a83490d722622510c7970c0925e65d18cf488c71b640ad82f105de0d444bc91bf08c61f9424281f71e8205724bcc9970daa056c17780fd1c86168c0fb827315f9145624a8a2082b7265c0ad86b30daa1b3c36c8b87237e039407e85a303ee390c5f4897918022f745f28bf9180610dc28a897311921b7c3a7875122a60f5c602497992f20bac57e497981ca2bec5848b0d16222c4c8af89790a292fa62d181f704e52e1e0ad86d9062a265c2e4883306a2118c3f28fa503ee05744ed81c104e63cf2231c1f102ba09dc7a08485052606620adc3510636053c0ad423397262e1c2d98b2082b7265c4cc835117d2118c18d89b7106603e40808319259604d42178fa50466431c03c815a846709cc0e08bf1161a08cc57e52cb9f4a09cc5834f3d961a2fc67578e31174636425f4c35102a20c6a517c7990b4509ce139817b145d1dae5f88be90ed61d4c5fb4be9980e1dc45fa4bb99772389209ac13517d23cf47614ba386ca06745d152c99d5e2ee61b28bb8a58f17145d28eb6a587143438686b0a57f10b4928c6670c5d31061eb8a82919b0f4c12c8a82893f07c407e815c80ff0d440ae80f90ade120c889807f093e134c466407fa22601fc27b444b84ee0d440ae80f904de088c116842d1882112c238848f00ff125c018807f25424942689c1751a254aee3a88c30986b0c6c35480e297ab1d5461a425b979a2f443ad8bd484ab095412d4bed8096364212dc25b24512fa609a8ccc928f32d435a89470dbd2ebe33a862e974b2e945d78be90b662fda5d7c5b10b5e2fb25d2cba7174a16b45d752b780ee0afc0665265a0664992914c1012451092e127824a98d7119c635502d835240b2959c05321e545a63e787c50f963cdc8b452b192161702400c19d14822002866c589031a37024acc46d12b1) (ReplayFast.packedGroup 6 0x1c3453f40f983f2109205ac02b016a47740a88319005602d48ee80f9020215bc1178565023207c412d411986a202d403f802b045e07dc2f9811907fe2a0a18cc07f073e0e741cd81f70aca0d4401585f3016a08bc12b802785e2009c2114313885a124433a863484af14548eb422d918e08b205ac07f07360e7405a8afc82b70f4c1748422816b01fc1cd839f169602d4087807f07362d2205ac07f07360e3c59c80b500fe0e6c595815f02b508b61a486e282b701fc1cd837302b608b45a6415b80fe0e6c12b8b16816b1594087807f07363064629815b18aa1d4405a415b8aca01fc1c7839b188a095c0af8c0c816b159403f838f073631140878c530d6a056c05a88de84af16f412b4311805605448ee410f8ae2043a12dc4470849043e03f839f021e040c1ce85a2821f00ac2b9807f06a22124087825b02b90bee1eb878308450bde386862c84b708d48ee807108061812087c10f00fd08ee263846f1f2d08b635f86f506921d448f340cd87aa0f4c06642238cf22b1c2ee410f88221812049cb4116962ce45a1810f01262d3446c85ad05ed08360288e8e821f1d9c3aa8c5a81272d2c59c8b490d6a4812048c4a7094200c2015c07f0736088c04981f7073e0c641b98351012200ac07c85710be617c42ef80e30d521ab418e8f7b23da108c34c83bb021d024604985590121043e5a38b4b16922d3435a87532189024603f809303ee02441eb822306a21e24211820d11ba0e6c1a881510ade096a048c07f0736088c18d809303ee15944cf839f0b9a0c641f28351025e02443538311062615bc2f985f10bbe39f410684230d320cbc31e810f04762dfc6a6822d244108ee17d83ab04750c6e0248c4c841b01fc1a8809303ee0e7c1ce8565041a088c4cf83130ade17c42ef839b07fe01bc22f831a847738c46f48ecf04761fa21d5d22722e10c6e8748be506360bee17d8d2c86372bf4579823b08d205cc71f423b9c6205f46f4409180fe0e7c1ce80930aca088c28a839b071e0d4411d809102a20c72116c8931e0e24fc72640918d5610cc357804d0ff20c6c04884a70b4d088e03f839f073a024c0fb8565041a17341cd8351025e05741878f1f215617cc2f885df04ae08b421183d31536088a11dca8b258508b603f839d0736024c0fb835102ba3c7c85585f10bbe095c18783ff0b9a04bc54192b7044739f457e822d190a34ec6968cf50072088a116c1731ae238c46568e47205a38fa111c46f22c9046613e8422812701fc1ce839f06a2168c88e810304760574292851d0ad2154c0f5840101c60464111822d1e462a0c04981f10c264a9a08cc39b090a1044200839d073e04642d29009091e117c08dc135167904662c4811902363c2211dc07f073a0e7c2d1911d073601341d5827104750eae03f839d073e168c88e804d02060e6c28e83ab094e12842c680e301221fe21d5c07f073a0e7c2d181030a3a310488e838f0b4a1254386804d00fe0e6c07187f90637124424b8091809a02447fa431980fe0e6c1ce839f24e2052425d85650b49096e12d831c8567049407185090ae9096e0268485013909562588636842311bc94741f1892e124412540938952128c125407f86a201fc049832f083607c40a7893a83e30d4403f8093065e106c0f881f70421094e37885b1079e10aa121c5b1079e47a20adc37d240902d615291fa812701fc05a893b04a6090c04982b302b6265c58486b91621094e3c68404819b01b4066424380fe02d412a824301260acc0ad8a8307aa31044198b0b04a61104581425583ee1e4c210424382b6024c1598b10816b024c159815b15060f546208833132e0d4420a906b016a09541218bcf17522ffc5f18bfb17de16c41d582328487095405a80930566056c54183d5188220cc4cb844b0486096c18c820b8636082c5f94243932e056c04982b304aa090c225c6b70d862f9a121c9971066310454183d502b6024c15980b504aa090c5818253162211061198b1484872f8436182530485101e114827e8633302c18c8bf50466301a12ac0b506a2105483580930566056c54183d51882265c52485730abe17242e28ba5161a3b3a05ac41501260acc0ad8a83016a310403f883303ee0954210874f0f322bfc1a88997077641ac203844117fe2f8c5fc8bfb13360eac5474441961e0d441dd906b080e2c544cd88e9054a16a2203cbd318162ff460386f7080e1ce2119c75b046510560ad809305662bf2203cf5911d110160a7842087571ae435f8c0685ef23941e442b383e247ba049c41500fe265c05284bd056607c4861899901fa127c21086a90d9e46fc02685f3208e40a4250809311d6089405c409380e6024c27142b3856607dc1d542b380fe265c21082b30f1a28ba159c15b097a01fc210874f05ee42ac202899715060eec62088330be6168c5e68bf71e261bdc15944058b9a0eae72187e485672fdc5f08bf3176a1ae415991fe86371d9c3aa8c0886332fd45d685b118150bde8df826f80a602da12ac1f725b1094e5858af90b622c52127c0b70555090e5f98bcd17ee08ce36f88e30791056e03f815b03ee17cc210420d891e3fb20adc15b041a09ca118ca211d7508367218b3e838317448a5415b829e2cfa08dc23302362ca42d68b1e8147028c75f411b8b5e16c45c540b587a62a0a03fc20d07a62a0c600820d05c2)) (q (ReplayFast.packedGroup 6 0x29fa181c3390605242e241856f01312416219842d005e006c86d88f38d9618ca476c573013123ae2168ed891bf128c25083592192107a46cc8d91249237646e87610eda2bb246ecae50eae2b8246cc9290eca24b2467c041119b0adc7f4488186ca05a2424c02f0036008c016891a907b00d44c9481f8db60c7a405c00b043518b62518491053218b2400c25f025e02623fcc20704ca49323f2c42d085e04d494f47e3857630ca3eac6d10c5d072608b834b03921b823dec32d119d1c8e33e8ea88dcb2f24363c37507022f4a33cc1831015111625a84448c27179c9164603825e1744400454389621a1c30190d48a1b004c00b85430a1a126c22f45779d220adc6ca453f97da3602175c2eb0141147e79c89b288070d6c20145078d6a13ee378871883cf0f540f3841a89e303bc145447d86aa0bc447d443f8ea21bc479343b987aa0f4c54d43a5822a0f044a9436787a60b9421143318f1a1012190c117064107ae32381ea865f0e5c4a143278b121692185d125015d0bde80b846485cf1b3420242b5864e220429f40d5a04e035209dcf8d02750a2e19e91f4850f03c4076894084ab1ef40bb81711a1107fe47b92aa83e7498c859412787da06047af4003856e3f1c323800300020a2c798919c823b011c849406f823a055c24080a10bfe049c7b584f904020bc4185833100de026c026827f06663f2c0fd84b104aa1a1c8e287e5083a15341d083a50d521abc3199266823b055c24080a10bfe049c7b584f904020bc4185833100de026c026811d1f96440c0fd816f0cf6097c17384251dae0aa45a28d79223207cc3728ea283e739b47e28e5a823b055c2ff84810142049c7b5830b066201bc7e5864f0bfe120427c81570142049c198828703e612040ab85ff09f21e64093820101423dac178806f0136013427d81ff023a10741b484af0f221e5c386859f084a15f428385270c261ac20f9c157014208041788722824f17fc24084f90f32055c05082e709e219e43f2916d0faa049c0f9827f065e07120f9c4f10902055c05085ff0cf213e42be87e522da049c3cc83b9050e1e2c2bb86cd121613ec0ff82b50fc61c340f9861306cd07ce24085ff02ae13e405084f10cf215f43f2916d024e0ad43f182f70f321f543cb820302de1e2c2bb850f03361854117822b23520ec461d8d27087e07cc69242f78902055c2ff80a109f21f948b6857d0f16242c33c857709f61e647c786c7085a013c23e8fcb0a3e092c037827f0fc60bda093c333107a049a3eac4d1256113c6240812909e21aa43ea44f18bfe120427c87990ff213c42a8878b103d20f6026827e903f12bc81444f1890217fc094815709e11fe609485ff0902055c050802509e329cc2bf43318bfe1e6419783310402299c1eb87e50ff21aa428384f08ff315348ba85c68fcb15dc482857c8fc70f441ec883c8f33126c24984f28807093420147019e3e1c042988ab684af1ccc12b4497892e145212bd1d7092e095a3b5c4c721fd1d2629291da8cbb17ec8f043898c3641cc1c4865c8e73438c85d47318e9a1e82397c4c50b9e1c96056895522111c8e208869088173ec40a3840a8e374a9c398851d0e451bde05f804a8dcb0adc7b1469995164ad233cc35b06ba15f231bc73304ad18b631686748c6b1c6c3928a7e8c5b1c843978a7e8b931a0426391488b8b11bc2d741eb83d60b622d7c03b20f505260cb81488b5301043998dd10cdd03f607e91be8b1f0efc42545758a1e42622afca17202644f42a9c01305c603422a3d0211d6d14f602180d9018503d62f580f48a5711b47e840c580c2131c01d846f018914260d491450b064952281d10d2289138e8a281a90b06036484f87d8894f21cc2e68538893f13442c784aa892f1294806904288c7448c0df444b807637248874447913a48f2220c6151f9110ae03984791e8110562f8922c87f743bc0674253839e1d5412941cb868a072c1fd41d383a6212a192c1d301da1da4425832511d910161ac86ec88070f7428143038d820e0418144018b22170209fc117027d0d4e3678352825704ac890413d822e13f4077853d12d204f21ffd297126e19d21e7cfff097a18ac7de852b0b3a486a1ddc197232d0eae235804a873f11ac8c0439d85363eda07fc0ff02b90e6e103861b0c8e20842a38f5510b20dec949431d82660c04578431b8ace15843d34161a09e31ac3f140c3840e3d4405a87ad0fb2207c061816121c106ce26c85e5036628d218cd1931cf90c461628a9a8567309c46087570ed21dbc63c425b88ea42b211ac035015a289444a42279e8e245c8ce41f7926207c63ae892882c712bc0b141eb904e20747c541638902482a08dc4c71f8d04665af837516d5043e2df83e102521d24356854c8207018426380ad1cf645a47eb40b5903a081c7ea90688123058c870407f80c244d2038c68b24ae3d5a015c071016a043c015807f07360e741c7839f06a2168c88e8103044e08d40ae856903d61004159811b012207c408c411b8b46149408d9009202e04d40fb41f98ece1b920fbcb63163a057c583411b89362a1c2d18525202e046a08cc5a5092e40ca049c42d086618ca038c07f016a043c1cd839d071e0e7c1b9807107ae168c2a9809280e301fc1ce8119005608d418880b5073e168c2b4807083e312442d2411980560d440a888488203) (ReplayFast.packedGroup 6 0x331219ec0410879090e3aa82428663177c1c542b5895e103a145c6c9066109761eb89ee804f1c3c0134251806a343210ec0370439020e134883680030004041424183d224ca11fc493255108b6356854083df125482c415b806e12b208ac1710fd10426219842f04a1040649680279e2a0424013802f0036008c01689290ece246a013c0270ade0454498810f020207bc013847d09de10b400d8023085e172a013c02702033c5408488d8804f042408781ef022a23ac219842f02b60d54178847d04a20d9c2118ae915ba28241ea83d102021ad412489b5147e009c0e686db14560cfc1e3823e804f0bc41aa80270c521a420adc109021e07bc15a88fd1222262c1eb88eb005e008c14583570ab2056c47d825d059e0cd408f89290d6a1594120833d190208b219ec98d08d6246447c87bb12290a2e4c589290d6a0d2419e8245068223ec210834d11e21b8c4648a1506e6241c480828b074203ac47a4341859e408c478433d8d6a0cf416782e9127a28141239022867b0d2435a88fb08420d341b9833d13fa24f437188c913ae28541d0828b01d625da19ec8fb06560f5c162423f8aca25aa084c8eb047e158c08482fb87ee15b41904109847e158c087835903de0454475810911be107c1eb8a7f0d9615b40e64109847e15b4084413d898226e2084c23f0ac6043c08a88eb085e0bec0848b83039a2a7451592590dd2155c2b889d515ba2acc4b5833b02790bee0f7810f047e0d6417d88eb0c5a158c4cb8321923e244421b8914847f08fc0874241848a091c50241ef821e07bc25084910482158c0fac1f50b4d0ad608a8930850f1284248818f0b4909060f7823f85ce1284248859e821f043c48641ef821e243478a89290ece0454017801b004600b448d8f150ece09040f788f91262057c11f8908848321240fa88f4847f0f5c4654115822a24b478a87511251040625184a107a2040208ac7371e2a0ad408a823f0ac609040848287144e23ac21785570ada15c45578a7d12ce10dc19e8ad124b21ba44e8813d15b104262b18108850f3c543a98115047e158c12088eb085e288c2ab856d0ae22aac53b8961145e0cf492c86e9139e2b5409ec08508a204f2120ca990ea62a5211fc23f0ea61d5455f423f95c21d7c56241158942124412083f7047e045453e423f87ee0ad439b8f150eaa08fc55a8563021215c41fb8a1d0ada158c00d802d021a158c546895b01de29c42178557154a0a1c49584511be50a1e00d802304be027c7cf423f8942124411f82418ada27c211fcf150eaa0ad41908341047e0b9c544423f856a1cdc2b181090ae2158c509801b004608fc109821913ce2714177809b050108fe2b18557150a006c016810d07ee10cc017842f0482271417882511522114473e8df3047e0a1c4c181f523a50906509802f0036097c120434194da158c53243219e2a1d5415a88eb086e0c8453641098946128400d802d0ae21b3c53f870d07a20e3c282810906a50c8647584370d7a15c43028557129a283c53480ef0642220c8ae432191d610dc0f687f109e20c844f18373038e263a15ac737021e23ac78a8a5d144a1d4c2b18a57148e0fdc2b68a51086e290a087c8eb1e2a0f9408787370eae28944b788dd0ada158c1fb8a7d153210dc568410f821e24b2120c23d250d04563028ad111d600bc00d843715321b34012823d1301043e78a876f12aa043c08a89710eee487c352802507490456087895511d6158c08a856d12f207342ab83df243e44dc3a586a50dde1c1c2d58571004a09044d083c1068227145488951056a2a121a0c437139a2b2c4ad8aa5056b0d04123811708a20ad2120c9c114ca29c44a68a69146229d41a082470d7e045c27e83bd0481045678a876d086610c421792590d961ba42b883f711ba2a544e7896115aa155c7c486bf0682091c5558a39022e0ef41bb8953105a18fc3028a22821f255478a88eb022a043c2b1913711ba15b41fb81cd95022b4c21b8a9c821f3c543b788eb086610bc4b88a03021e0efc55081cd24b218140128251156a28643668ab906722a24124843714da15cc4ab811722f9073678a83a50eed04564aa8f150ede07343bb8a03135204541d2c3a5156a0fde4d68904874b18544e5802f0036181411e9287143104561df8f150ede23ac219842f24b218140128251156a28643668ab906722a24124843714da15cc08a8956839b29840e641159e0604547a241cd92aa3c543b684330862237450389b10ac60efc54a8a67159a496436589cf0ae23e241a0824505a2258451c81cd06ee0e941fb4a679e2a1db447584370ada29da530c955149b15b4488856311d6240448a8437123e26b63348996934326b421b89a0946b0e5c7904a2f959a10dc54a495592aa3c52143c287142603ac4a84a2592e2298452e875514991dde5128ae10eee2b12512c76d0ede2afa510c6d5122d27ce01f876a92df25bc3b4875d15d9265e219842d132d27c62b3859e93330bb448049978d9618ba4c9c65313e1263e177842089eb124424c91130ada13d24c5c433085e18ea4c4c2ab120126064e88ad1250e289a4bcc433085e190a4bac247131925c64b88aed0ec62b124b8c76f0eae2b224b7cae90eae2b9a4b4c3e118fd241692c890492ab1da4494493f87be2aea49dc32b1edd24ae219842f159609444e649178df6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4fa07ec4a30056124433780fd0126093422d842d2496043e0288edc81fb24b4013802b083d025e48f86531249024e0158097021224b44988903124a24843a9899b11d20fac1529201123e103c49486bb120e08bc36c8092812f00ac04b83d7021e1d0c07e8781125a057448640fd812e10cc21883d7021e1d0435880fd1259025e015845b125a009c04b87890f06009c3a78023005e006c0168903124a246c49486b5021204e449085ab04921b7c46388c911a2228c43588990c721a740e1918d0e29070e013874f0bad04e635a80270e9e10b43a6810912421b7c46388a32402247c480822b24c5025e49680270056116c017801b004600b44868903124a0b5404b813902ba1e04889891b1d361744750415d9206249416a83bf12520d1435a80270e9e0f6c1fc89088273009c21984310271025e4968027086610c404b81398e7e1ac42f480fd8056009c2508491121e1e9a04bc903121a00ac49282d5004e116c2508491012e0f6c4848377071e3a1a04bc02b083e116c2168e15085e385c01584a10922386423489110be627c43d3402b925a009c07e85fd092203f424c84f30902025c01580fd004e1a1c22d80270e9e243447883550f2e1e1c14281d1125224c4126834b0dc21bc419a8902812f00ac09c849101fa1264279802708b61284017801b004600b42408217012e1dfc2ad899d0b820ccc12680d1038624c4478891b04a623e204bc02701fa1a1c0e8845b0502084c04b813f920e08a44804097804e1d3c19c8303142a23240ea402b8272124407e849909e6009c343845b06b615cc04b81d105023de4109833302ba03940158569004e1d3c017801b004600b448d8915027e24a41a29138827f231c4648c8112e61142015c0270e9e24a409f89070056243209fc33f060e1aea09cc49101fa126427984a10cb2116c07e8491093213cc09c83550942009c3c381e70b8e0c942048023019e0b2c3438797050e074401381c709ba1d3c0e4813e864b10c4217832483cf116c09c8355004e1044250849103ce16921c9c431085e04a42a6433591c64362192c54d06660eb2143cab3154226942d88f0883a310cc21686b30d6a1af43178ace839307244b585ad12ad07260e880270e9e072446388d111ca22641438ac914061bc486c4287804e1d3c2ee41d195d216b4560413f925204fc4b581d112ad04fe08b813f03930d2c370413f918e23444728c81113214ec2ed869f159243645014139838e009c07e84dd0866116c2188023040204e43d083e1039216ac851873f05961ac43598371004e1d3c09f828712521b8446888990bb624720e4c45b01fa137401381c702721e841008687086610b41ed90b30d4a18bc49f813f050e072435a86bd159d0a1e1a5834314b10726013874f0392075637089288393071c013874f08b6006c4688899142e0a1c2ee82ab13d904fe4a48963128a24f41bb858e827303f4013845b0946128421984310efe04e438686e6827308041ec835d0922126427984a10902156c14285c10666008c24c8335038a093406840fd83aa04fc07e8737004e1284248813913e21e8209cc13f121a075409c88f1085a10bc2418081004e1d3c22d84a309221e542aa85611252246448a86b5064a072447a80e501de241c50091dd0cee1a4a0fcc3fb01a10756216842f12224abc76c413f81fa1bc4013874f005e006c011802d0f2e1e6c09f87e5013624a448d86b50dbe231c472824321b223e42018902827f009c3cd879706aa03f4378874f085e116c216802f0036008c016848302720204494891b11e20d2c0fc88c711a223947c6824321b223e448183d51d5a24642d6813f0792071c0ea890908360e4c47a41d18d6a009c3a78a8f0de2009c3a7824312724364256893c81fb009c2788505004e03f44988785059224340e3802f0036008c016891b03a2252c47c4139885a10bc09c42c9805e006c011802d09e904e604b848281fb14144988027085a10bc3bf8785059203f42418097010200bc00d8023005a24a4486891b120623c41a2858f03f20dcc1c088d11202241c7c68229069e0c5c072813881fb0b24013877f0036008c3f2809b12522434481858f06e60e0c1c0890111ea241c11480fc8a0b116c24c802301a2093445c893089eb243448d81d911e113c63c389308983487416344ad849a483a207c4a3092210cc216840f0d9608ac5d743f986ee0fe223ec9f9132627d222dc45b125a009c4cc847d093f107c3f2447d88b624b40138999083e276c22d8277125a2664492842d003610bc76c8eff1a36012c6a69051084a3c44329891e88b724b4013845b125211f43f2868d09e911f600d8023093d116e496847d004e23f416786dd0d6a12b43d385fd08b61f94040898c895b23f41678433085e1a3431d87e5124202044ba447d804e12b423e8928895b006c011879709ea1f9424fc8ed013911f6013874f11fa0b3c35a91ff118e239448082ef05c2249448182451336263449880810f12444c3f2445b886610bc12282471206190c49044518ad2157448a89192406457447c80e508b5107e2fe9112881f10cc21688f2845b162c11640cb8086032a1e8c4a521610f1e23590ae87830dfc36343a58076458a1d0c6830e450e3e0c7865c87171ae48ae4149854605221b3c431093d0c961c1832486af134c5f4434193b6) (ReplayFast.packedGroup 6 0x1f1430f8347074905761038647057a4b5209ec263088d04e639484bb0ffe41b425284408123191c103882110b221443d9883901221ea2084c17d0ba249b2080cb67161e0de45ae40ff88da3d32078c47522a902761d3835280470e04011409788221e9a049cb95142100be0cb9116805b40fc7184029898614e48488456804f21bc93b40238d820c0c47087168037008c00d8a4d0052245401386d3122e025c08081f71e2900a628788eb0052006c0168571005e0c82016c029003600b42ab8093005e143c04b810111d63c5448f81cd086e1d7453c40938202006c0138431085e1bec2dc402f812e040478a81f1004e1b440e1402d8052143c0118101003604242bd4029812e006c2b685550ade00a41a1834512c500a6013802d00521b4448f4029812e008c0808f15004e10cc21680290eba49445674029804e245c0148ad2805b006c013802d005e03c4077859b126900be016801b004e00bc4b180ed0b362642017c09702023c543ae802f004e2504510896a805f006c01380ed0b3623d2016c027005a24a4017809d122d00be0808f15012e1d74498402d92521b0c04b801b004e1b8c4648a1512e60c141bf838b0b36261a014c023004e10cc95f402382023c540148027121a2494011877312521b2448b402382023c54014890d124a1d84498401b80522434017801b004600b448d8139004e024c3ba80fe82733c54080c0270e3a1c9c53f40eb8d6e08ca04ec6d5120d025e014890c812700a448680270ec6070a014c097004e04040498491003602dc25184330052126450f8988812f02740134093812e009c219843101262454369871d0d61024e01381390da6245c49881c90932057417882ef004e04e4369891703163c5400d8101086600bc218802d0eb624a41fb856b0aa2436c358840123e604f408388f10126241c47a80eb1b9d07260c5891c82bb07240c58f1502ba24720e4c02702721b4c0e1c9171261062e04b80270b3224520aec75f124904fe3c8898e8273025c48a4101804e025c2ce8914812f009c12e809681ff1b24494409d8746240204bc09d1e2a009c4988097124a1d6407f4097804e10cc21680970da2494204bc50f013a040448e88eb012e097c216801b004610bc19084ef1215042617d88ea82033c54013875b01ff0a2c494409d812e009c017801b004600b43c8877d0f261e344928931123624a41a486b901264a64119890312120f4c1b54093827e024a04bc50f004e10cc216802f0036008c01688fd04ba24c404b8925013a1d3c3c9878d123624a435c86df118e228c47280ff123e1b4431a862e81ff0424490802704ba24c4011849924023c5c481832305ca0f4c165873d027e033a04ec0271e2a1d641568928812f009c12e893105e21e4473180971e2a23ac49483210eb624742778696812f199c348402b80563a6491b8efc805746ac8c68ea2804f00ac00d8023012e04040ae8027013a00ac22d802f0036008c24c802d0e9e23f449681c9120603fc3ca877f0f2e265c48d8931121a247c35e890102720e0c1bb81d111e904e609c88e710d613ea09cc2430386477a07fc09d004e00ac47e892d0392240c3a7815d005e006c011802d12520d2435a86e111922344469886b113221340c5890d01fe23d41c181cb11f20f7409c891b0f42075c38c85d90dde16ac3a6413987061d3c35a86e1119221ac3c28931078610fc0e989150aca23c207fc02b11fa009c0ae809d125a0724481818b121a2404494845b0046126407f813906ee0746484832f019e0b1a09cc91d0f0a24c43a781d081ff00ac47e802702ba027449681c91206062c48689010e9e24a435a83490dc22324435845b0b9a1e840ea8a350b9a243449489090dea0ef4793884b02722bdc48a81c705920cac07f41d586e60ddc790890883171d3c494892d0d6a00ac47e83490dc2231c472809d08b600bc00d8023005a1e1c3cd89311236090c47c813f079224240c5890083a31ad41a486e1119221ac283418b8922006c0c541c98e9e00bc00d8023005a0b4448687870f361e5c498891b12520f341a486b50dc2231c472824323d2070e09f88f883170e44197824e82bb027408086870fc9009e04e802b08b610cc216842f11fa24b401387e50d0e18ec490824702ba062c1098e931d1a32f4235891109de2434013874f128e24a43bf857312620b24571418b885a109448f8ea305763a320aec02b11fa2484123892d004e1d3c04e845b085a1e5c49489471d463a34109861b084a247a09fc5ab0b5a0e4c48c40fd80a2361204ec92d004e00ac00d8023093e025e04c809d0942124432c40938b6223e2015c02b125a03f404989010456025a09cc02309321302049c09301fa193c22d8139055e240209cc09301fa193c22d849100360a9c05c40938272024c126845b1ff104e607e892d005604e420780968273062c196813902ba0ec4049802b125a009c3cf83df0f4e03f4327824d08b6008c24c82c3019e16f409f413981fa193c22d81391201062e049824d08b609fa0aec02b01fa0574251843308fa08bc36c831282bb0d3c049824d08b6101a07ec093049a116c07e8329058904fe22d813905520ecc0c581be81fb024c126845b01fa09fa09cc49100360e5c05b82a881fb03f4115890081fb24b407e81090426243448f89210d7a3c6c45081ed0606)) (q (ReplayFast.packedGroup 6 0x3ffc76e83a9031a04f47ff8053143603640088dac82db17d40b6413d8752036453d82cf09ba0eb409e8a1b00a200cc66787f91cc90dae0bc8b0e827b0eb41d480d914f604f4667836b1b2504f602283b10ff204f46bd43b18022325a1d6c3a9031a29ec26e844f20f20b3c2418e7d05022c1c597817904ca33121d4ce431c090e9e01b80670c8e130c21490bd0d020e4c438886f10e642dc90c85830b0e1614489885d0f8a181c64190df01121af47a5439d8f62122c8d143978086426a1c9c681225213a21c8d0691bd503fe6e580ff19410e36169910e818701a4261842901850e2e2618bda86ff41c4428408b90a2217491e803b00ce216c3e4808b048e44cc26190df022e0314342437982f2036410383650f5a2b6a11dc0d9007607dc83781a9231e03b411d41f780d207da104ce431bb10046022806908523ee43ec87db10a600444308815087a081c104851321ed009e01d8067085241bc8a2886d087a3cdc328802682d306741b2817502d104f601d80c51f72463c21e87db0d861f14430813d221d09a601d806709861a0485e91ad21ba494c437887304d21b0c42e87c521be298c89941fd994e07f44c283a886df2a9c83e436b9e7639921b1cc91191a0e6c64742bd857a35da1aac591049d0d3e65b839b198d0d2e6c5839b1af90c866478fcd1ab50c4e6ef8fcd19850c0e01d928285ab408468142c38052353215ec39b1d6d09268108da6839f369c8108d60816b01446d640a18fea415a014c0290142393c19f8e7d1c863814261842908da019c01c9005016a1f0a050c0291c9e028473e922f05862142050c4690c9e137473e80470c36351491782d52506216433e880d01fa390c05081cf13b6359487483631b15073e721861b195233946768589005e0d8c66340a1a45e216c3e488590f663514023846900ce48fc0458137026209840ae402980523c42017c4bd005d00a601481cf067e393c73e846900d21f840238f5d014238120f8c2491e4a1fac31c41cf8052393c2368e7d039e07c414d90ab057a0a6c85581611c090af68278dec83e311b479d8ea4839f11b403487e1057a14e493b85d5039e19ec30a8fb3064219ec23684bd105e0c8c0f88313073a0c0a014c0291e210d267468ecf011e3aba1a2c5d1011d0d0e3248286855b0ab475383f11d0d0bc60de8c1283e311a417881f105f50cd65148a4b20ce469a197c4bd014a0b962c484d9049d03e63328496805339f407c832f05ca00a419a833e8673338c69c8ece866b130c727846d00ce0b9475292330f8a21cc42184e685cb17cc39484bd05361a2486b86752152167a014c0471c9e00a442184690be61ca425e853910e221dc43c87f510a626f4403843b087a0bec2878615067240a42d19285093605bc33d8ce905ca36ba014c84300510cbe07c8e4f065e0a6c876833506863db46684343853642ac7b68ded20423b4a19ac32121da33a2197c0f91c9e0cbc19a833f99d234e476c433581f2393c18284691c9e03e429c887110a60bec210853910e21fd419c83351e290ce675089a31d0d0cd626e868307ea1a5c5b9432f88da019c75283051e2a0a961529232864300a4182c5d50ba23c3a014c03900ce11b426190a7005214e4099887110de21cc15e885310ba1f14941918f21be022c30e887a81f312f4727830506460c8414d832f0e5222ec34480f90ce10cbe87684bd06460c4c26c8c94864312f41918589014a0c8445d851d1fca093c26c8dae864312f4191832106261364192cc951a723642191c72d20890c86234832110e214e42ea8f148643011c2ef82f1105e12f442088530876143c7b0904702de1c3c396831309b236146b28d8b06020e341fa8db48627162425e80a5049e0c1e1168fe4860b12f4727830505360c1c39488bb0d1219c429380f98a4a03e2183c5df05e220bc14d83070baa2d0a183cebf1c160c040998aee860b393c1828ed9097a34f429290470cda3db2182c06708da177c1788589105e16ac25e80a5057a226c29c867b0baa0c0c45d850f0a3a149c7d9918f1fca185442d824f226a1f2426c813301fe3562181c0391d4e3afc13292331c161f0c10383011aa90bee39982a3240e065c019830885e312f43998197064d0bbe1a6831685cb01240368a4b14520ac40cd82d91002077216ac4c308d24452168c5d117190b2e21a82bb084a120c5be41cf90fe073c03f42c9802e41fa161cf3722550af601d806708d2130c438886f10e6214c42e87c5231e10f486f923f200a187449742ad87da270a152d09722b102861038f90809f11fc02780a0821b2c4c6248b00814314b40a8899f01423e3c117810c8037006c34c428980363e82095c01b0255092e00d824a850f006c7ef427b80361bf212ec01b0dfd094e00d905a849f006c2554031803600c2121c47f13d108fe34081b68467130c0d8888512da41b433d850f0b9a3e72114d1a104f5085e234809483ef44347e7400b856e002a0b6d2b9047e1c7485f85a080170d942c181a91fee1f643fa881d001605b20f8c855094d07b630a8f4683cf290443741d78986449c7dc400b80160a220eac70b06dd074e323886c83a30a5c62641cd897a1de20e5c03910e221bc43988530f8a10f421d808b042a039a0e4c17909c5070e688903d1c99062e261846d24a6437493b90b7235a181c3618873048e) (ReplayFast.packedGroup 6 0x44c42348095009602fc0818e8119ce1f3c3e6885510e2462c19e853924ee143c30a820c81eb03d473e4103992a218c67140f581ea0044081810f067d0c2675e84431c09043e033846d0c9e393c01f82cf098602b47eb895d036e1f2c3e782610baa174442e87c52302437c04481310d09040e788803f098610a485d87d30f961ecc103864721c220e419f80671fcd03d607a8ed9021e019c261803f015a1f2c42e84550a6e040c4ae83091b5e26ec78443139b5a26ec78343099cd646c470240f58022119c23680f5021f34e467440f5999a276c07a8d9123620ce47fd8de8820701a401f8429020605dc7b4401180220c4c6908e7d0612043c47f8340821f043c189836306110d061a78309021e11a41898435098614fc65e809321be14dc1a089bb1d390d3e18488ff021e0c4c184834f06c7393c23484c304661ca45568ea6869f043c189830908d210d429f8ff31d3a0d0623484c304661ca46798ea6821f0c242348893062610d426e88ff021d0c862fa8b7a86270b2c261830908d2010411f896d036e23fc2e6867b0d060c4c09c8f148627137405a43099d4a0b2c73e852b067d0b2e0088d4c858700f411f42699f0e3abc12f88aa847719f4401420d8b9e19ec7088cea8413130c2368035047d075e2e7876a83170abc623416985de080a008c01102d211a476c41699f860042045c913190500a63ef82b7230d009e3db8d908023009c0b48010804f00a425e8e430852393c53d818d004e036400890e9142e2f6485a80330116062c03381d70412081c52f90008413193c26e844f0595075e0088e4f097a063485a8e7c83a7193c165418b897a063485a8bd921d229ec1b18341196e05e41808b01237e0c5c1a680c38bea080a045c0111c9e12f40c68a17006642d45ec80270052130c21480690316022c2f290991a02143c42988150a7a399a045c08b01b2030c73c418b8052393c53d801121d22f6425e818d216a0d3c668413d8c9e137407ec0fd1d2102462fa840a811701a421481d28023004475240279c9e009c0c68a7b0052193c00884bd1c86130c26e8429011643a450b8bd9216a00cc09e8067012247040c585831bda390c53d90e917b212f40c690b5027a0e2c3e18871247e226c097867d1b7a382a048cd5d0122355a045cd5917b201446eb40279c9e063453d8029097a390c261808b21d2285c5ec90b5006604f4013818b0bca4264680850f10a6463c6f6418b9bce3adc1cd8dce804f01a432784c30852009c2c18fcf07221f6209ecc9f19420e6c64e40298052071c05482c3027a490409e8029038e02a41618011079e3a8a09ec029027a05a60e380a905be0b0a09ec029038e02a4161801109ba04f47b9810e827b004401481c701520b0c92d8e871c8644ac3ec87f5033a05d49668dd88053393c5ec80288117004410440299c9e00a40c68a7b002212f4721821300a642d47ff8a1b197e376c7478d83006e08ec0c58e9f2132143c40a83a1011500a6727801109ba00a407f8e87027a05a483c810e82d3036453d801102d232fc72d8e8f040e08ec3da85751d3d05a603480d9031a29ec00884290e66481c92f82a3006605a47458e59040e2194184416980d203642148fcf0fb232f411d83971cad04f600880ff1d0e390c83c8dda81ff43a48528eba8053393c07f8028821f08346c140ff82f2063453d84dd089e120c58340299c9e390c0088dd9214a3822008c0110d0203fc0878029098613a443b89bd10e2210440e89131a7202a4161925b0d02393c7e68cc501520b0c72781710d0201540eb410f8052130c008868109d221dc4de887101fe210440e89131c8602a4161925b1bc6393c05482c300aa1a0409e40298986004434084e910de3cdc43b89bd10e2210440e891301fe00a4087808124b6014c3408e4f059e390c8958313027b0fb4455817502d1043e13480ff0022130c34084e910e2244c40e884110ee26f44378f370052043c92d88530fea393c26e9057225604f475b8321246a3aba190d25b0d0212f46c388150a1e4b5a09ec4c300221a04274886f1e6e03fc727912b10e21fd4134905702e2244c40e884110ee26f4014810f10a613741f688ab114e097c158813d246a292c26c8338827b36440298045027a10f2134c0ff0022130c34084e910e2244c40e884110ee26f44378f370052043c72184dd04d248d46f4426980221a0426184e901fe393c4378f372256390c6b2410f8c9e393c1678e4309ba043c92d86811c9e0b3c7218171225609a4189c64f09ba0c4c028832084d3014c34081d787da22ac0b4c25f1e8e04f61b2861521c2215c1c3410f994244ac0288c8a802303fc727810f002200a492d83cf1d760fb492d8ebb00ce393c26187ab026641240bf87c10f8e217440290df03c6076c29b85cd0ba2066c7838161211e36b2087c01100520f3c69c8ce6805303fc014401181fe00a416784dd00223dcc08740119b5e03fc72780a9027a0b0c92d912b0fb21fd406c881d02d20044758413d81fe393c89587d9103a1fd472180a90586496c0b48de481ff2f6409e868114f6071c72183a9074e09a407f80531436075c6ae40ff89861a0427488730f8a09a407f43a9898604f40c68a7b097a390c214868109d221c4429891310de191c1c98c832502160438785a712fe32942878815199504f65ec818d027a))) (q (q (ReplayFast.packedGroup 6 0x462204c0a30bea0eb2011c6050426193c31480230dd9005e25d92570ce2435c33a86230c5212a43258016804b12ec14a86750c9619c431190d70bea442a00bc605004a0a1c00b90bf1fb90f363418ea4878f0f1c75f80a30799100e30284050d4e18a43388201052a0f0c49d8f710c7a407c20143c3881208041e1802508f21a9c78e91b48813013411583be880f1d2c3a283290d4a1bb21e4c3c913d10806247849c80470ca41af898506d2080408c856d06fa008a201c4650ab61182200c29f21ae12ec0c7894e87f717d41d3c3fb074e2e643ad8b9c87f72e4c5c7875917190c0e237830287f31b1440943f7a48e33a21f5c30525190c3e2c6830e874711bc225433d89ae0cf2191c4bb064504fe1d1813e8207188c08143dd8a523ae21ecc4bb143d095e25d85a881071adc0414195832a095a1e9c87d1c610f3e2fa8c68879b3164625875718ad0f262b38fbc80472e045ac8b8316da1bc43ab8022825704ac2a643c78c0a101461d41c5838a08021e1c04d077f01cc23c8f92877b06a40d08d6e87670ecc6c7819d1c5d0ece0d481a11ad90e8663983a118e90e161c283b30eda1dcc5cf43b396ea1d945bb43a98c0a009411c42cb87520b2a1d8cb99173a1d445cd43ad96de2e343b08b9287530e9c5ce875517350e9e3b8875f17410b2e1658b90802f005c96843a18ea231da1c0c38107421dcc3b08ba087432e643ae8b9c870b2e6c5cc876916e50e0e5b28b6f06ee2e421bec3831d690496092803086f70dec1c28c5f06fa31821cecedb08de33aa1bdcbdf17960dec5e243918dca2f045e3837717850e2e5b48b9f06ee2dd20fdc1fb1fc2080a1c3c8c1257630b2105c20b16250e065b98b750eb22de21aac07906aa42b208ccb5702320ddc1c08b54822f045c69d438387063312117c2950c5208bc4af82fc870711bc75741e583c6079410d4363a42621d44d143558a9e11921a7c3ef0d06282a1a0cc950016338a19ec079215a15542324001901a1f9c0004187830e3092192cb3716720dd459d4187985e1d5c6184143830e050a189c2b101a10c2e1f785cf14150b4e43887cd22ad032e30a80ca85972e343b28b8e8593118c06742c384be22d2148c175148109fe79b82b718cd09c603987ec84d718442324269834a46ca128c5d50ba23ba2125c2b7034a4742121cef50352211a07bc301030603da119c17702f6356a10bc24b04fd082679f8365106a30f207bc80b01ed010e021820706ca0de406c839c8363174c951413b8b0604ea0a5c2a323ad05060058eb4827b17d41ca8ab1029e14a4394926882770d9461e411780963b22014c029233903869248e86816b3ad415681411c31013e1c18c20804f337c9238e9880230b2c013813b016a013c1658027006a11b400884c30216393c4ae8daf0ba2038478440b58596009c01a80b5022e0b2c013803500ce11b42618e051fa6393c6d7817712b239ac4e341178596009c08b814b231a04f20a5c2cb004e045c1048dd8816b02d40564117804e0b2c08b813b816a2842085c1890215045e08b813b009e0044165802708da469426184e70b9a36b407087011e0e484c7274117822e04ea09ec177113d04ee1658027006a11b40278011098604ec7a98e4f142225743e5885d21be14dc6a88e6b062504ee6a88e02822f013c8058010821714c478f8ab71b8102d6165806708da004410984c30f961f3c3e68f370f8a21c478289eb09d20b4c128404f809e3b62049c64b217d013e16588ff0596013c7408242809f0b2c47f802708da0b2c0088213098602d4167804f02161f0c42f83c7112a48fc86f9181068e091c08b826b02ee024a085c2cb01a71f34898409382762062013c02719d1013e16580110426024c52d40279a720b2c10b80271d023b62013c0d30022013c01340d38216034c1198e8c8217034c09e821681a70b2c10b84c30006009c138814b04d205bc16582170d0206c4008810b01a63642138c269067a0b2a134c2cb042e1a040d880810022130c0fc846704d248c47e2832484d3009c16582170d0206c426181f908ce00447278fc5015e1a043e989bd134e09a429681ed133d09a66c8901d00da09a2085c47f0a5a2724085899f045e0b22013cd3904e23a3410b82cb0986000c01342718466009a121c4c308d2090a0fcc6810615009e10b8011009a0b2c261827108ce11a40138e8d1bd23644727803d00da1c942e88ecf09b207e2138c2cb0986090c74682c31bd1090e32784dd0082014411f853e804f119c2348026842b0a4410a42179a720b2c13889db042e16dc76b42178022090c76c821705950cf60b98e4e867314a446b42719a7209c2085c52d02a2042a13cd21d01a109c619c8ed881a722d413c8271135e034a19cc0b5046723fc16540b589ba02d47528469059608cc39482cb1e2a1a0c0d840b5816a3b5a187c71d20510bd62108b72842b467c0ca830f23ed08368cc829f05e907f600b914c821f192c1aa41038c92230a07acc8713b633da073ccc713b6362a04ac4bb03f9004600882ca812711a426187cb0f9e21743e288552302225491f918b067a091c1a386070d86187a008ce7d01ea024c7d6801101ea11a404a8ce8812703d472781032262024c23484c300ce115421487cb0f9e1f1442a8895247e462c19e8267042a045c27e861d01ce2782081c01101ea) (ReplayFast.packedGroup 6 0xa6c855842719c237ec01d86a1000239ca07ac01d001a034c0738eb507e2174c69f818114b61f4440281a12549039e87482991a7e06548188dfa81a700347644095834a48943ee81b0803b005c71f800d801a02541fa801d0d060b3c00b874f07760bd2066d2970e8a1c141274095802e393a00ec00d002e393c0668683059e0fd404a8011098a173c0698d37003a49d419e401d8e9e072c00e8c690e6e1ccc1d083590342108c1ea8c14819b005c0068e4f0d0634bc8838879100e414a04ac5cf0e9e2e345b987bd0842044c927873307622e7459285570b662e22006cea5019a039c00b8095001a393c2e7829b097602ec07a89db19d103d61818b8d0c2a166c338400d812a0334006801701ea345204ac0cd01ce005c0aa829b215643b426285cf03f613ac438886f10f2214c79b8807012a08241f8822b1932060c6b2422b834a48940d8817f195108266c59225198d025614d81d1032e00cc04a41fb9aea40b46574155819a039c0068017098a173c68a8cf709d6069443c880702aa34a40ba81b082ab109c14c9289032a19140aa40cd801a005c06641498296065c151828281cf003400b80cd01ce009207ac0bf01ea11bc0a483631a51060e09992c081cf173c0738d4d21da0a6c6748427097613148a8830310de18543398645250105567d78d0681cf109c25d8d1521da0a6c65790ab0076371c35083bb1c26000471440cd9a5e38d474890ed0536334485590211bd9007621082ad18d1003626285cf001a034c006801d1d2213142e7801713b638d4668803524da06040be8eb11bda0a640ca400d803a005c76c8025098a173c4ed80cd0292276c26285cf001a060452d87cd10e24544674400d817e0034073414993b649bc30a830319d103360ab8cae812b49bc8f18636803b3b6400b8e4f24fe36ba00bc01d1dea007400b80951d6e03343418d47210e06341b58e00819b007400b8ea1214a351a04ad0791a8d005e00e8017012a3adc769804102d60ac400890c71dcd025600e80171da60104008818f03ea3b9c05687cf10aa02540238ce4812b1ccc23781fb231d011e23c92da80470044744401d9dfe008c00b85cf0d06007404a80cd008e421c0c68a7b0292331c1b58ca88293084c34182cf0e9e11bc1328a0d171a2dfc59983e50ada09f43a58380808f131434185cf008d033675883ef06ca2d9c4198b72812b1a0c26285cf012a034c0668e5f1a3a421c0c6836b1ba9033634184c50b9e0b3c3a78f731a520fbc0a48c8700da05541e780cd083905267b99151002221dc69b89bd00f2135c18982da812b1a0c7338eb107de3dcc69784eb10e221dc3e689bd1422422416e8cd1058637b200ec0230d0613142e79079003a011e39c8d4c803b41e40118683098a173c02384bb0e66063c069801d1a39011e83c8e671a5e0a7c27588710f9a06548448dec80473bfc00b85cf012a008c0a48ea50426005c85281831a52011c8d88d06808f429405f80f5008e109c000c3010b060de41b2817915ae1fec00087f68307005c4ed8213098a173c0ab8cc7030646c46544183840e082433c4149898a3a444ed90a519a234bc50880390f9600444ae88671d8a119c2c191c68047005c04a84c50b9e3b641158e5d02923a1c3a782430306008c6ee41838082060c05887cd10e20094272424388ce11a496d8e96845713142e790a51a9a005c4ed8ce902af11bc4b641499ee6348a04ac1f51d490076165894e802f025477c8149012a00743a78e9b1b46005c2668e7314f641e46708eb500c209941f782d68293025400e874f1d36368c69f80171ce642ec3e58f37056e3fda04ac01d0e9e005c0ab809514f63b4c7508e791b563394341804708de46ba09ec2c716a5025626285cf02ae1d3c00b801d14f608ac34180951b2a35f464c804708de09944be92530a1e18540a4830b1b15025653d822b031a090c12b828b0d06173c2fa8095027a32a4663830107de318c1778c6885170a8c0a58283a15218da12bc68314f61314668806104ca33f2121c4c50b9e399c65b846f00c245648b0886e8457173c7488d85205a33020abcf090e9e005c00e8156839731dc0898c6881a713ac069887082af13142e781cb02ae173c752868313e635320fdc2570a1e14520e5ce5d1a3a399c6be868300821daa0abcd8519ee1a0c39c413d898a173c213846f00c2454415281cb1bb90076852801c822f0bf417c824d09120a0a00ecd4d003a367c00e8243022e119c09e401d89761d3c00b81fb1db2007478485cf0096119c2fa8157188e0bac1d641fba52e1d1449b918883eb12ec399818f0532435c4a741c59cde09c46ea40dd8502009c5994025879a3bfa011c1890bea2ac40a7830d03f5005e00b8f15126e008c1c08f99065a0ca41af85f50389008e14583fa803b353476c80dd19d1005e00b818d1ffd005e25d80170c563ef429085311fca19ba00bc4bb002e044c012822b003a0b2c0fa82e700450b2e25d84a50b1a162c8cc866e8457100400b81130806008c78a41f583ea167a011c5f50595007600e8ea6802f005c78a401d9dde00446a08da5119e3b3200bc3850976100400b84db00460074337864b0c9217d485f9284803b12ec31186290456198c545801d049d008e20384bb0ce219d43148e830bea0f1a00bc4070802005c1e186050976008c33784091d06)) (q (ReplayFast.packedGroup 6 0x9c02c8141012e072c3408923098a2d1c06984d700f2236c164811f0252048c8aa846703f208fc0b78255006600d401f8031020e089465940d3802213147278cc90ba205b204bc1410d023c242628059004e00940ba80d3012e334c69880350361025e8968097026a004469584d700f23e8a09ac681098a00440aa8cc9006a04d40db41b1873a06da0bac141004e009478480d3098a044469880031b2d055603c912d012e135c7d14059828205d453d805924b6009c0128f090022055419a84d71c9e0d14755415580b205d492d8a7b02821a0478484c5004e00941d981b10ba2441c0e6914b02a9073643c88070ba2079c54b8d86836335b42c181b0832b452c6c3417580b205047848027004a034c0ba81951a5a131488488710f9a02bc80e825483971a040a441958ba2393a0bac0d30282004402c8027004a05d483081111d8d05d606980591e120504013802500221a04262817519e206062c181a9036105d60268175203a0efc12f8181104e20943e6881d1e6e422405791d51ab906062bb82d882eb000c6c640d381a6050200ec57700390166443805882ab35b40ba8d8680b305043408058829306f41d98b24828300940138ec88197459c3e589e4811704bc015c5d104d1009e788802700a23c2401580cb011605046d880510d0217cc1688d708283131402884270282326c2378583072505060c684bd098a17ec3408427028200ec23790dd0a1e191c446414180a2325205ec0111b31022e78480270d0200ac06581410116014401284bd031a02f40ca85c906820df20a0c0510301032e02880cb1b62032c013802b1e1201440a085d10be61a045c6414194f635c2065cf0900a2009c340802b14f60602015c02700a2032c784802b0282345c0e08cf88283131402081488057009c02880cb0d023c240158141022633ba0a0c4c500821c942e88d708057009c0658f0900560552065c0270d023c242628051019605040e68111039507360288db119ea104489685fb031e1464294819b1e3235820e5cc9b042233e20a0c0cb004e3c240288cf5008202b43e989a70d02109c0a08233098a2e146c44141a4f20e52069c68114a9032e013802b1a99022e06580268057010408d40279dfa3c240128027005601446cf402b8056022c92d81408117034c69d402b80a2109415d81bd077a2c8a013c1cb004a3c2478081cd00a2009c6cf84cd1a76496c75a802b011507b611388af00122a7a045ccdf00c2419455480290fb20ddc04541cd80a2367c0888eb5008202b48b387ca839701446cf8f09099a29ec0018d3a8197009406541b19f0a473a0d0c7a707ae1e720cac46f0b91021e3928871000b00148344027804e0a042128ec900b70aec598402580b60094043818380223baa02dc1df1a7200946a5802519ce00d405687d3101a412c222805b0c2a060c8498e7c8307491c6734025804a021c0c18f08831709948ca4183898a34f430a8bd9255a393a0c0c1a9037a2c9208ac0111a65009669c80871e12009408a8d4f02ab1a042f98b8d0ba2344208ac087004a004478484c5022a05547278cdb04a205b601a872482ab3c240438025022a13140aa8cb10ba21c94019904a82ab131401a81498e4a174472841158d02393c089c5d1118900960438025022604546448d1f04ca1a040794115810e00940088eef022600940438681022a32e485d87d3134e07b422241158d0228443e989a70502491c60e8525088a0abc67f91da822700946a78087004a3c2400884c52072336c01a8fbf047d00960438f090226009414086810022149489682af14de3072089cf09010e009423886010a4a44b40c54025a0722b0c012846702161a04262801109d221c43e68d33142221a405741118bf6063c20880971fb244b206ec2811655021e77e923701ba021c08884b9031a34f4312816d1e01044669d80871a7203740898f09022a042c08841158a4a28443e989a700b607b42264113804a3c02088cca302763ad206ed2371a720372079c2811665025e2fd872b012d021e0438055209634e40438f091c7e337c77080671e0201549088d3d0a4a17cc233861501e614c492d86251d6a2a2c1f681cd022103ce66f80271cfa03cc01c9233032637343e18eb502ea40d2088ccdf1bf204cc08a40f399be37e410e8e7c810f021c69c923720720372043cd3b1e1234e47808e3f1dc2337c21484c9006a284403387cf0a4a17cc3e280871bf2373475a82731709021e0999005010e119c561802681cf04bc08840d3899a000a065c68105762a8a04ac471218e11147b390ac803714d4291801a811f17cc079405985522d1a012c72b0e9100761638c38802b004400680151a723bb402c801c802b00542e785f51719005601280cb011e003475e8e4f086a149419f80111dda111402c84712096143431086271c0a0054143817f09ae02546d740cb811e034c14a8011001a3f0475e8d4d1dda39f402c8445040e032c70240d38bea023c26285cf001a12dc3a783ff00223f0475e8d4d1dda11cc6748035074e0f243028e7d12ba30fc2338301136e3812047c373001a07d49448e4f0952052418490311a9900767278ce920423812006cf09001a007407380d302923ad42e9808f1d35034e006801d01ce034c74d8d3f01eb414c493915681cf12ec00e800d01a6039c75a80f521da) (ReplayFast.packedGroup 6 0x4c409b82610f66057203fc1c700fe3aec1188d4b017b44c43e987cb0f663cd47718f49110101fe237903d1a520e6c68e40258002009c43181c2800305d405e8025000201fc14d90ab039d01fe8528d708003009405e8175004e11bc21a800100fe0a5c14980ff01d901fe0138175017a009400090ab00fe496c124846f1abe0d8c6ad407fa156000421a807f026603a407fcd79060503a66d480631aed01fe6b18d5f04d6355a000c4bd007611bc213807f052e0a4c122818501d203b408680ff000235ea086c4c50b0639f4237842706fe2082076c2bd1b5103a61048d6280ff44f46b84025817a05d4013846f00c2009414d90ab00fe1f8414f8e0080ff4294727402580c202f40ba802708de00943f08f0701d20a4c03f40e988de42ac827806108de1f846fe4025817a05d401380ed052e0a4c01284c7007611bc21a82a51a161f6442983d308790096149829700c212f401d846f084e06340c281f90bea009421d850f0b461c3c102827d1d7603a40e48e7681d33aec180810d01d20e5a13ec293104239f2102c18d097a11bc0fc81850526131c14c87d71a1604bc79b8dbd10de13a4704867d1c1503b60ba80bd097a42ac89e8dc301da42d40b7820481db009c0ba913d01da39340cb846f076e39f2076c175227a42ac05e8027058603b406c8e4913ee1422076c4c7007611bc15287d71a161f64429843b104203b413e42c388de37146dc839b1b6d0a960d48e231c920e6c7074299881a20840d48dce848b35cc6b5839b1ad102f614c802702ea09140dd80bc8533009c0ba882f05310a7e237904e85330044122846f0376393c8278df6848b11bc85290e9031a42642f28fa50a1e463c4298025069636ca012c03b098e0092069c68901a505d6013846f00963532031c46f0c36208440d913510b2171412280630f6605d2145c027050f40f46a6426b8c360c0a121c07909ae236c164812904d60a22119c81b1ba908266ab839b1ab501fe73e84c708de186c410807f10a2215479b88731be107e6263803b08de21544298873223e00920f7c2091d7506c61038fb5226100e6195832d0c021bac1194027804e00e465e40958a9607ba013c02700723a3202cca110f9a21c43e989a7136e3c7c23386152171009e02c8039012a009a02cc03900b200e46c081b10072004469082431d2d06c601c801122d63a4a01cc03919d1042e2e889f2818745ac67240398282042c0fc80a500f2135c86388db22460afc0d884bd21d2390c3508369018600e412982c9065a047c18b82871b9638348108e60850f0a1c14585471bbd0a2e18e8de8850f3884719836505362ce201cc4bd0d42390c01c90a52382063407f8e651bd63b441b2817912f60002061c1f9021606c425e86a121d2431c15f8079014a030c1298e311d62399c51b8ed28187135c86382bf00f2448c88d818d0826051c06141f982160a1c0838bd91c9e00446cd80112422119c03087e11dce20bc0fc42878216077c76c41bb897a029426a85450b120cc4133824f11ee0f8417b81bb0666183a01cc039006e372a141c039006e374a13ecdb709c6383a137c4bb09ae029c2c4810f049e19242ef8545217e22ec1e842678bbe46f2085c10b1db1075e0eb8ede8217042c0a04257802234d2085c095021507d624381f484ab30ec75d42338d121e92085c14122d6042a0bac26702b9042e1198115017a05d4030801104aa00448a28f330fb237dc3e6810b217639ba12ace4f0a3e1f8423389b71be508ce1198daf04873c240308471158636ec01a8111228a06a43ec8fbb0f9a05dc85d8dd4847f12d42998f1f0caa169a119ccf71a8e36ec119904b002611142388dbb0a4a12d411f8d290392341a11fc18f0bea1c6c6ce919a8467344416a8d42845711c496d422789ba19ec33e803e844b004466b41b188e206c20f3c70903cd08261668d4a840b03642818e4683f711c426a888f0a8a17ac22e801300fa3d9431e84490d56124c6d085c1036a1d1c7d4814713b907e60b08df2836342b403c80a7097201549209177016e18440d888da83eb20ec702401589ba3afc00a8eb683d721c44898f4683cf1c2c12741cd8576109459141cb9a72011a0d8c0fb0061011e0238ea483431f6428784388223131408840479db2068453d80471a9a068402080ad0f963cdc6d782b71fee22fa0d0c1411dfd060618f8a49062e0d34352873081ef20343f380f682eb0044772416d8f1e470a0afd05f002d055645b80ae827b15dc09e414180223bb2092c45f236e049209ac4270085044e39485fb031222a481790a08223131c6d5410780223b0a069c6010271025e0d0907480b3004402a904b1d2500fe00e8ea4805f0144746402780223a4a012c46f1a01007601280271dae009c0128f09007e00740a084c500b2496c0178e370ba208148c8402f8d02131471885d1220e21c401785f30b022af48344059803a009401381411e1238c42e88348803b00fc25e8059004e00940c681410d020074137809719a639a413280111d8e431c15881ea812f0444529401d82821a0478484c5007e009c012801d012e063425e85fb071e1cac208858d0f4615dc16390b307b62efc62e815f1821025e0c08d96803b05040128027007e063425e826f0d020a9c00e403f804e009478481410d02025c01f8d310226342201fcf09004a)))) (q (q (q (ReplayFast.packedGroup 6 0x5600084dd059e001c0288dae80130b3c26e867b0d060072003cce9028202341dd808d000e000401d846f002a04440048f73003610f430a80e909d221dc4378873137a3cdc3e28065222203b200dc46f10aa03144398d75242636aa004c007002a04440468001007611bc0c68fff003600e427490dd10e221dc43788730a1e20244de8f370f8a06bc0329111001100e62378683007219ec85086151b5e491c1d1401b811a06347ff8007000200ec237801b09d24374438886f10e6143c4048f370f8a039c032d0651af9006e2378683003600e66da8f3b1d09006e33d846f022603146d74015811a001c0dd84bb014a13542c4824f0c92043c0c685e51fe202541e84007800211bc21a800704de02340c8907924b60bec42d88550f9221cc00a867b09d213147028e4b22f639e200ad25b032e0a8c399814b0ce218dc32480d0800f02347b9801b011a135c00082cf08de137401c826f000e0054167806507d613b443b8879137a201c0488e851c2637541f7817f026603e2048c4ed10ee26f41329195069e3952032c4d7031a44f451690f512860cac49d8317023219ac0804007814e12ec167803b08de421c0c9800708420fac127897d09da0754287887110e620243e280e71cbe3a1470983ef23f900e675e803909ba10d400082cf011a09bc00d807908de019404884c51c0a392c73c8265060220a48ca409188de13a443b89bd1c9e491c8ca40399c86023200dc08d1ee60004167808d0cf61a0c23784350036397c75f8265016616bc75b8615098a00e200dc01b0002023433d8683007611bc26e8435012213142708e0501de09bc05e40ef80f20b3c05980651cf2392c1328301040e05fc09983ed03c90246000868308de024474282650b5e1854074409180020b3c046867b007611bc21a80b30072185421e8859101a491c08e8e7c80cb063404840398e5212ec7e484a5253a00e4287918f10aa21cc8a885cd00ca1692059c72909760cbc84288bb0c9202cc33880d18dae18ca059c07909ae029c05990c711b643d4891851b01f60cac12e401b80020234341846f210e001c197801b01a23afa00dc007065e19ec880801a81a33c3c1b18e54811b03446a6400984ca48cc16e808d0012086c0778d5b07de359a07cd2d303b5039e132923301ce023200ac697002903b66c58d75031635f2068c0111dda0004068800104de11bc7f5861501d2440410840e98cf61a0c7d98f1481a311bc508803b0f963cdc3e787c51b5e1a8c1c6908c8147131c2628c928127428c0d9926b00ee22e2048c7290bf63fc42d1849b03aa448c0688181058a09641bd8355090500fe349803e80ff06240a7816c8003000475240398e5200e4394803b08de14542d18fc90b9a18548454039814a12ec01d846f00ca185421e885510e645442e6859f21ae0b2c01c4065814a19c415080398166090a00dc1930e52029425d803b08de135c0038fc90c2a10f442a887322a217342d1801b0c160d52012caf70591001e0c980f921550006013803b08de10d426e8001000e12f435090e91c86009401c829b214a414405d8e4f002605bc008805d00c6213c128915110e221e44298807087a18540329267090644fa032c0cf0592066c4a1915b065a077418b8133064a3782031c065065d017634487291efa17cc33a90d70b3e18340494039804e00040038025097a1a84008846f09ba074c7784025897a029c03c84d7218e236c89182bf00720a6c85280bb004a06fc0948efb1eca46e4797824e807300e40e390c7057e0ac426b80792246236c72184bd0d4211bc01281bf024204a477d8f65117a0aec119813315e900e686382bf0562135c03c9123097a1a842378039031a44f40a385f505c2080a01cc1a71ca5009686382bf00f212f40538252800f00040138007004a018c6a68039060a4404169915080731a24880807e804b018c26e846f086a0094727884f0072004406984831de63b9c2e7832080730454012c0631a9a00e4727807909ba446c94a802511b60cac20981590bea066c02e820302de296c3e987cb0f9a1ecc79a887103ea454444080a280731a2401c8090817b1314787409180fe1314725407f88de04e42e68156807301e488d92950071009601291b080c712ec053846f0b12136412780630bc60196191830680c709bc08a4007804e0004003806308de01946a58f07098a2242032c46f084e0194722921280c7018c143818280cb40f46a14063850e393403c911b252a431c195805d056207ba02ec18f09ae0242012c52900f2446c94a8189029a0cac1b74007804e00440038eeb002240f46994007804a009c145800700ba11bc198819b02e6401c52d87cb0f9e1f4479a87c50fce20147018fd30266313c06c8065011a076c0ad837507f1001e1458001000e09d401281c7004e017429482151d7608c405e405d8516352a003c02500220004013846f00fe01740318df51a6a39b47e989b3026605f400387cf200e1f143f380ec80bb009c21a807f00ba009400080e91a9601e426c80a708de4174318803102e6035c8038a5b0f9e1f143f38e7d1c0604cc076c15b0432023203fc02500220004013807f1dd6018e00880bf08de40f40318d1880ff0004012802700fe177c1338331011e25a41ee40e9804e000401280bf207a11bc68e8063840e208403183f310b2) (ReplayFast.packedGroup 6 0x3bb475e8e051e2a119c82f8301002e08a47bf82ed166d008e01384dd0002011c00180d30046417c957402d804e00048d882c100223b1482f8ed303ae008e01384dd0002011c00186891f66106473a81f31cfd006e72780030002009c26e8047001343b46a64003807e022c016800120be008c00480031e0e006c883402d8046137400082cf039600e2011c0031d4600bc01680230002137483b80031b5a008c001800100b2417c93f8f0680b3008c001800109ba41dc8b7804a805f000c751802d005e0164000403f8046000426e9077000636b2017c02f0002004401f8271010d00be001800109ba008c83b8dad00063aec017809f08ce0004024817f0006028c039905f0136180c78340a38046000c8b7409f8002071c26e802320ee022c82f8479037a067458e408b8022000c77840878006380a01fc00304ae390c6fa402d800213740119077000600b401f804b010e39348828000810f000c72680230002137483b803f005a012c2338003004e39f47bf842522e2097c1388e0306c2119c0208ebb0452450c1808b5b0fa61f3c21b80f680b3021c017403f805e027c01cc0031c9900be0018d4a805b000c00084dd03963872011c003004e3b5a001c0010046137483b80031b5d008e0178001005a1a04013803f20be00e401790f1004500e63e68871017900be059802d804e000426e802d13b600ba016c0271b22000e01184c70006008c00084dd028201cc01c802d0396386c82f847904e23a7480c808b1bb100b6000803904ee05043d780230002050401c802d0182037c2338e4f00e640640978e0520be00ac784402d800200e413b81410046016400a87af000201cc0138479203204bc6f481c7004e00b41348ece8073050401c84dd0002072c0118e7d1c3642ec3e6905f10e2089c8838e9c8073008c04684c70182000404082bb1cfa42ec3e688711c9e08ec85d87d30f6620344d380410c8e06c415c8038811b009c76c4059804e01647188361000101660118015004e3b3c0658eae80470054013800109ba008c83b8d4d015e089c04680590146030c07e910710f2201c2e8925b08a63622061c0a3002a008c6a680af044e0164883886f0ba2023492d914b05223a1a051c0150046353400084dd20ee02bc0e58d711c360164046925b0016389202cc08d015e137400090770146369c02c8e9c8147137400081cb1c8d0236057822709ba000483b82bb0146023426e8001039639f470d904d1ae102be16f800109ba41dc05184c50002012421384bd03a2390c801816f015e2e146f140af898a39f40578d890352160c40740af898a109c5c240a3813e391c00084dd20ee369c01381bd033a073204fca7b000102360f591068047005401180af014600040619063018a012492d80b3013e174404640c5804e137400082cf039638bc6c78059a4b6016475b40c3804e0044760868109ba000416781cb1c9e441c43c88070ba20044013925b08a63aaa051c001007e418c01380c3014602cc2e881c11af2464204fc681220e21e44038877137a1744000847900e6009c1f688ab04be1ebc04f812f03c2078c0d2817f1ab902ce000802709ba0b3c0e58e308047005405780b3004e000453d84bd24b61a841138e8b1c2a3a1c01190631afe441c148886e8187009c76740b3804e3a3425e800114f6009c21284dd13b6400c0de83b316460f4c76785d1164217cc2cd8b270ca61a3c0a440af804e34b2051c027098a131c6c7408d804e0652011c0270045016634082b7114e016441240878092074200ac0150281016679b8f5b210644ba01fc027020d00e632d8207132a438410f833b04da4102013cd390001006e43781a504fd005682f8001802a01640008224800b1d3c01f4001800a01640008027059e006c32784dd010e32bc0fd8038810f001402c85d1018500e667285cf007d001602c800500721314948921519c900e60008027011a006c02c86810e4a4424043803d10e2122c2c087cd122602bc0b780a2800b0004013808d00360164340803910e21f344899089015e02cc64c84c7000902ce0b7848b0b02028e11f8ca8800b0004013801b00b21a0401c88710f9a001405640878002009c00d808d010e4422046c08d0022016466b408d80b2006c00080270d0202348b580a3016631f4062844481670164051801b0002009c34080b308e2208c062c615012102ce02c8c9481230adc0f68f46811b01640488c8480b3000476c801b0002009c059803500b20234008811b1b3102ce059808d0229016604680b30002009c008801b0d020b3c3278d33006a28443e6887100b214946f980c51dca13143979107036e3bbc7278467225a2b0c8a082af1d660a049238e7d1fc6305a062c525096a029c26c85890bbe411c52290d30e1e05bc32289be811b02cc00080270036193c04640bda20e3b3a059c14109ba006c3278001004e0b3c3498681017a077c05940bd81220052059c2cf0279006e0088eed003633a201cc4eb098e326200dc01503be00040138039016636b4263801b20c902ce0008027059e00e4163801508e227a49238281165a025615b8dae8123015403c84d7014e11c44448124811b40e4032c2cf0552491c06e40398002009c167822b002b000476c4007859e491c079400199d2001c000801500c2131c23791ab2391006e3ec80db1a95)) (q (ReplayFast.packedGroup 6 0x42fc6ce400d8be2390c1dd922b0536034c3458f57003601c47db81170e5a167420287bf0c6615e4357928b22e9002e051801f245600347888011042602fc1dd8e43230a010c8528003058e01640258e010016377202cc2811d0e331c15b80c68097084c140817901b2012c66c81f719c9012e1098061026a0162021ccaf1c52371c0258042801b3c4400f80a30022084c05f90ed14f6415472182c71c52387c6e38481056e003204ac09516a100a60769224802339f4014808d00223ffc0c6802b24b60b7c04f80bf058e00e41f682b7017900a673e801f1ee600a2034c22d06cd00a6014801f232602fc0348e95016e496c0dd8ebb01fa3a7a034c0c100d23aea060d25b003d01a615b801f232602dc05f82c71c9a02fc0644029803e464c25980c1053a3aec05b8619090217c427c867b1d5200a41f6800b1c9100a603484cb0051030667380c1003e20bc8ec80b71c063b5c23580ee81833c1c00f919324b603fa059d0bf0211000e2c485e7096613448e285ef031a4264059854f0ad205b4001408b87a201f42e04087a3420c5c1a682fc80fb1644381824e80f71abc326836680b302fc1638577018e3a42025c427085238aa01ec02b005e058402c401f803e3532008c011003f007c77681130146042c2f384d1007a11d42a2845d0f3213fc2e083e11f5227ec2be81531c09007e00f80cb0095007e00f804b822633a200fc01f014600f40888ed8803f044c08580a309a2179c727801f1eae022a00fc04b1c9e00f470281130216028c2f380870226042c0518475212a01f422e85e70a8a053c2be8f65160a143c21a80a9133a007c78891e51cf9007e2a2814f0afa2c1484a807b00fa007c80f81b5020a105c302404b8226042c05184d1017e179c07480fb1c763d5c06080c3009503a601a803d01d237744668df681d3028c089810b01d2040c71d4113814600f40898e04812b02fc04a8ea482271c4424085f10a5227fc27c87991cc60422088d20d1c09043639983dc82173c2467481a9241100f605191850079021e23a84cf096213ca01ec087007a393a084c4af0b3d041e2408810807b3bb401e900e810f021c051408b81823c42043c08712ca022a074c46b08ed022e7848f3300dd021e23d8467010e1bdc76c408788ea11ec76c846700de3a9405f8eed0996025401e8c1f107a1f643e68853025a296a037cce900de028a035c1cb005d013649d806a808701840214047918230dc61782e70ec630a2013c0470392022a011c0270046021c074804c803f15142f5814f160a117484a857d1f5214bc445801f0dd60aac1d44103831214a415a410186ca0a3a07fcebb01fb002c75140fb817e0eaa07bc4b3219503ce87481c9013d03be1e587c1102e3932061c46b1dd502e623584cb007604cc40b8f970f861f040d188531e6e217421e843b1e0a439c1cf861703e102de0c692b2800312f405f80b70172065c06181bd23a6000458d40ed81421f62074c0d902e207da061c19d0185039e2ff9182809f0e441e0804e81bb3a0c0ea824e801f12f453d90e9030a027c007804c803f004c00f8143202d03160cd80c481b7191c4e9400f86ca160c26680d902f223bc24687fb001e4a4a069c29b24b9034633f8fa6805b02340168017146e027a065c035201d03261f680bc803b19ec3dc801c818f491c59640078102001a062c17b11010076167801c818706a404540bd86e6071c0ce8b1903fe2d4205ac687149d02ce2f083268007000c2e14001800202d2057c0010445028e0008efe813f000475a409b8002175a046c0011df9022e0008e3c810f000466e407380023b3202ec0011c5901660008dfa809b00046514047800236fa01fc0011d9500e60008e98805f000466f402d80023bd2015c0011c7d009e0008cd4804700046554021800232ea00bc0011ce500460008d3a801300046cf400392d21702000c4dd002e353400080031b5e276c0e58e4f00223bb40138ed922621f2c82f847910ce3c248aa84c50ba2002200bc001000636bc00890631dd9002629b85b4800700040a08271001200040a08073004211e480c812f20be000c784802b1c09000e26e800100060b3c0e58e4e80073a9400184bb002e0504000800900e6008423c901902a204bc82f829500ba0c1478482691c09005e0048001002e01cc23c8f4109ba008c00040178022009c7628e97002e393a011c1cb1c3d008600480031ee6353200bc0090006000413b8295009a10ac7d584850c52185401082371846119c7f7810300be131c25d85f506720d844af822f05e61fcc3338a8b0562066c2cf81a10191005615682f0801b0c041148b4e801302fc00b80230012005401684dd004e000c33d800d038e3c5478488430be606941638095037a303a016cea50013023400b8009002a49fc7844023802e131c00a802d005e01040118011000239e408481c4805f005c00a802d004e399c0858ed2805b005400b84c7005a00bc42184eb10ee21bc4de8f370072069406340398002000c02492071d6e0adc453402f802e131c6a381a5220e4204437402d9d4a002400080171cfa050482f802382163c22004c0010012000a00dc4bb00b9005e727801b002e19ec01384dd000200442638003011a008c776815f1e29005e00d802709ba00040238011098e02fc0018361236200b473e80230096) (ReplayFast.packedGroup 6 0x109c0518e430162276c67491930506380c06c902b0fee1eb41038e7c80b3024c00080a3014e134c05091931c8612cc0588ef722460b8c174807521d2016404480b304a902f62f880a2816302c46a640b98002021c05140b58002024c257807109a604242bc827b213a1532058c0a301620c62059c317103e40dc628408981260004269827b0b2e1cd404480708163000405190fb014648ac00090e9014e066c26980a102de1a3433d91931c8602cc3fd80b11bd2381c6f1861b0e260402058c0d901620592059c207134e1ecc8708365248a3d1a058c3651d79023691c808c814f000426980cf1536004c1718f2c814b0d6c1ae85788143000425990f30aa602ea025c001012612bc007864909b2043c2c4804a813f0114727407b81261ab403d4097800206b46744095a1820002035c06b0001024e053800080cb02a40408064812302843e1408b86ca28ec4ef83e70e1e33ec95e40898d4a28f2043c47b247501d60f3837080e3029c269824e8097012c39485f10165015639984d3016a029c25880450bf219840c780cd00aa0fa2035c041016205ac3e987cb05621ecc79a80c5153501a6013922d0d160a6c828802f06e60ed402eca4f010e004c06e805d22b6033a030d0fb0001017625e80bb0b3630ea02cc4d30abd01562b3820a808b0114000404b864612bc2688589049e01a41a1404590c6024a01ec03514221f4c3e789bd0f8a0b6c56f8088806f19a42124015802a1dbc3b18c3680670ccc03a8278805f3ff482881e91ee900863a381b9004100b60a98b96801313642688008805702dc87c40058056001200ec18f095e0072015c18f095e404c00ec01d0d2100a600084bf0146134c90b847b22e63db2013c02300aa481c011809f1eda009c000809f0046134c25f8d0e804f19a490b402380463af432584bf05461c8433b8f7324c5008e01183bb013d008e00084d3051a0004269816300020eec26980b51d7e3dcc01380231436404c516913d150e17e40c68013050242cc3358ef701c2168c02685670565008e0008f730776038414084d3016a10840138eb71d7e12fc05280230052093c012801321e6165c2c981870ba63892012c4d3004a3bda014c0e105023afc21085f1094a134c87584f70cbe27c4159402780020eec7b984d3097e029419791c1076a17842c489650d0e197c140859f00223afc21080e10aa223542df82b2804742cc3a6802187be2a6a00fc387080a061a00bc27900ea06fc188401598561d54614400f814e0b92000c0011b5d002e35481fd062a038a004c001001100160008d808007134c4154001803e00040078015105e0012000c0a3002a000c7278015000602fc41780170376002c0008eed0172381200bc0150c3233a200ac0011e110046045824e800b00fc8668d390079000600f8e430002007c70284cd001600148bc81a902de005c21386470ff900166748e05006e03640d4801f0002004400290cf0a0607243ed816f02e21f1400a401d8bee0e3c872912d0ad21e6200ace4f016e3a940308ebd07ee29ac8724011800200142fb801f0d1a13e42338831093643a48c98e050016193c9158011002a0f4c7188045087a214479a914702f238a200ac18d1b7a15a48684011803e000491580050bee041c34684f908ce3814008904f1999004600f80010016464c00285f70d1a13e42338e05008a0aec21e8dff10a10016000801f0b56002c32780bf000a005c21a8011232606f40d481cc80230014000801f0b5602fc01081a500223a9c2f885d3003a46a48bc91d3032e005200ece051982018409981712035004601080050022008400e801f032e007c0009179002e001470285ab017e06f401385f10045009e0058e8519da186c132821c804706942e98171174d008600e8017000a002c70f8e551c2619fc826401d800a007470f81a9000a002c72a801f24b638a41f780d0803b001400f925b0023108415681a5000a004200bc001003e003e9158ed8800b007c5ec8ed9003e000405b8e7d003e00040c685f90966133400580050cf6191c0074005800a007c0008a17006606342fc84cd001613e423392611041003e005861b084e003c4464005800a007a007c50f0cae22cc839400594f633a2000c00f0056007c00280490002008492d81d1001613342d5864f002e00e430d801d01210086005801f099a16ac327809f004200e400e83ed04950086005864f05be00b2002c02f1c0a003c014802a8003003c00f85ab004200fc005864f00aa00140004021801e007c2d58021007e015469c904b00450086702801f001e16ac014805d00aa0744013809e801f007c702804b001e03cc01c400f94f6002c00780208097002c32785ab003a0b3c00f8e0500d601848a287d90fb6072448988530f8a027c92d801724660e242339211007d00462d580bf037a2c6a006c4a50c92192c32f910a8017028c2f8800b038e3c44051801f0022084c05f804b001a004410980a3003e3c4403883bb0016071c210805880e348ac25987290d0e142c8bf84f70936080434d92630ace025a02cc01f1e220eec00580a3096601c4156805880e31ca4343917f09ee0c6c7204059817e0b1c04a404b803e028c78883bb0016071c05f90ed09020b1c27c8687055a108404a4043a27a06342f886690cda03dc8dd84f880374a9c38f866507b2))) (q (q (ReplayFast.packedGroup 6 0x12ec03c80dd00561a1c0108e4300c617c48c2807f000a01740018043227a063450b80190035000e0518f73248e01dc3438027018600940098f2d21e619ac00180151ca900ae05184bb006d007603785f9020a12bc03c804b003a042c0158e43031a285c89e83bb004e3dcc01e80130cd60374030924701120134027402b803a071c029401d803a01a4024804100ca353200ec02b1a9a0114783810500aa0074701813b1d75018618b835102d100f601e835b0355014e6a6804b013e014c258864f0076039c7768f091e9e02b426488851fd608d43e586c304c6217444e918080a712c408d403d807a01ea020c017020a007402f8053002e012405f80410126119c08285f900f2071c037805501b228443a78feb0f9e2d0c05786150f8a2d247ed8353011203fc087823880bf01246a64053802e014c02cc01d0209014e00b8049017e01bc6978079095e03740498467020a19ec59c803314221f3c3e287d3137a269c01a80db1e8e18547ed808905620b6c1bb8eae8093028c015c4b300f20164030804900a63ddc015806d014203fc02f824100fd00ae024805900560002024c059017a3cb4024804b248e01dc5954061896602ec95980bc80b312cc03c85f100c2065c87980130142048406c801d00b21bca03fc8b101d9017e1968123023e041c02f8221022901f61b68f21239501ee04080b080ef0204053405f80be33a2024c04919d101b60368ce8803712ec00d401f8e9e007a023c74f008d003624a800c809f013c5d9406580ca012a008c0090021008601080cc8087010c051406b80f2293a02fc06d0131015602a80a2800312cc00040079586001a02cc1970e560c9a025c005230a00e2010c07d0041001602580051c86021a025c04b000b0014063404b809600e402ac105022e01fc1ca404b816600cc002846b00ce017c0b991572486401c3e587cf0d863cd442e87c5112a0e9401783470262404422a8459090e091c4d588a5115a25cc41f8517033e14040b3403780f2488a005c00b13b100be79a86c309921cec93d84550c121be48124005800a00bc04f80d0805f001401c80d1005e012c069402f800a02cc0688039095e003c32283b50cf600cc738846b010e00e401981c7095e00ec00087e2800b02cc0028087006e040401c8055021600cc03c810502ee00740174055800a015201bc005006e015604380331ce2017a01bc005010e00e43a7807900660e6406c817700aa00be0358102800b001402f803308d6019c0489004800b00e42598033086a17e4082913d142e063405b8037002600640178005003743f400d4005807200140154033818201a401c4029811e036200bc051007d00067218f7725660a747b9808100d201e41cc85f101ba393c0008597027e0294064801701b21e2c3bd80cb0b5600a41f68ebc80532de45b78b6116e203ac5ba4003822204641c18b61013a00a42f6400181e601e414e80dd00a60e642f88f7301b200cc3a78003000216ac0078589208e01ec06f854f01c6170438187870c9a03ec03b80fd066e3af41c1838b013647e444b400380f20a7406e8f772566027400181191d79005600a8186800301e406c802500b201dc00040a5a5663dcc14e859d0b2e17c402980ef1eee029404e90c30fde0cb405a40a580d23dcc03c92b30b2e032400b80e10b3a17c4326805301de1abc1078113047a00f405280b0802f18343ea400382120d6406240018006005c00040258006009400040218042000202ac0550001048600182790001047612d800080e301c4000401d8006007208dd2730001024e3308000801f003c000402b800600aa008c093002101f6049807c8037024c00d411780063e0a026c0030099037604980dc80c7018c00040f981f2000208ac0930006085a066c0930199044e049812a8223000c15640f181e20002087c0031575042e2a1800081ab0354000410987720002083c0930511041680980008207000c743410180063a9a07fd123000103f681d800081f7024c34a40518002000c02840f795d60002079d23b000103be2dd800081db43ac00040e98006474a070c09304f5037e46a800081b3000c348407780ee0002069c0031d4503460018e9c819f000c34b40cb80063a92064c093049d031e0018dd8818b000c20d40c380061082060c0031d1900e60018038817f000c15540bd80060a9a059c0031d2502c6001828480db01b400040a780060a02018c09300610286067800081133bdc00040878006348203cc4d3000101d603c800080d3021c000405f8006386a02ec0011f36190403b8ef680b300041dc92c50f420f8454d40338002000c019403d800201dc1268ef6800b000c002402f80023e6c77b402980521d9c3ad877518e100a601487630ede31ea014cc6d0eaa31ba011c0011e32066c51980cf153633a402f82b10079000e0518001010e008c7888001000648ec23380df1db1008e20a80008007000c0118d430002028c30980230162352a011d0e90146008c00180b11e1a024c00080a3004612cc269883100c2028404485e112ca162481b854f0021008e04980012326390c25984d300d1000e04980010146134c2d58d4d0966390c8c980030d1648b4014802320a20a6c017837300b9000e0008d4d014612cc05884d3017a000c1ab84f30142029c0b7819b08f63b5c02c805f0002) (ReplayFast.packedGroup 5 0x1246a5400b8016000c788400b838e032c0128027001a00740658a5b0f9e1f143e5885d0fa6211400580250a5203940018051095e0ebc77783c5110a401c0338235074a39f430a802f04be04bc8a78f0b22760bfc823811107fa3afa005c025001a00740658529000601442f881c708ea03c428880950052152433d81111d7e00ac52d812702aa1f4c3e8825f056226f440280f701f2314409780850afe401c37686cb00160aea015c0cb038e009a012c01d1c86032c0158a5b0f963cd43e988450f6614a40018051095e0c3c04785f1004a01f475e80bf0115009600e8e4301960094015808f0a5203940068a5b0f9e21543e5885d007600b47598eb700ce11ac7c0802f200d00b652d87cb1e6a1f4c42287b30006014425785f100f202fc06e808a8057390c6a64025803a390c6a6800d0006014408e85110cf618c404a8075003a023c065803b1d7a3c2409384df248e035c02b8030803b0034025801d0049009e0008d4e804b071c0008d4c803f340c000c00300a210d40068001248e109403b805a803b38140068e7114b61f3c3f380a90006014401d81c720624054287801d1dde12bc7729047028a0ad200ed0310006014404a8f08803305cc0559052802b000c0244013803a0142007c0451e1634c40118dee801b025c05140038056000c2f885f3019d000e00f80a3003a393c051801f003a000c6a68013003216540b7802b001e12ec24d8687019a01fc2c5858d001a19ec52d87d30fa226f440280cb002a08348cc81990186044406e82dd05b6319412f82b1005a00940cd81db025e0214098914f200e020c3028b74804b0f8c06a4015803200ac0518687003e007433d80031a9a003c00984bb00fe165c0b78a5b0fa626f401280e900ee126c066924705ba00540888f0b07ba40c4705402580ee49c430a8e7d0196491c8e68f2b03b2306a00fc01902de12ec051807f00561a1c034800f0006353400f80331e521f444028edb20a63b3a00fc013003205bc25d80a300fe01a42c0801b003e063c0018d4d00d23ca43e58f351bd22a4c757401f803e028a00dc0551c61006605180190035007e0348e30803701a476c401980063534051801902ee00740078a5b0f963cd472790571e11006600c801b02060434063401b8976028c03f80031a9a006400e802b001e004c24d8687019a162c2c6800d00361ccc1ee871b041a168c70586a700ee491c0238015003e1d9c2028bd480373adc71280f51d7d006605184bb00fe012c01580a30d0e00741b980c30006003c78a837307de09cc7848e4f0ba62f5a009c02b001a12ec03880a2801f00ac25d800f0bbe0032001c0a30776)) (q (ReplayFast.packedGroup 3 0x43a780d90bbe1624004800d086a12d40198007002200842ad83a6800302e400580010006004c727400b8002006c0058001007e005403c85f3001a012c03580f30cf6119c71880451a5a3b3c0118de880170034000804b000638dc03980550bea01e408280930cf6119c024800e8003028c0348ed9000601440e3800d005a11d4002800b0152000400e400b804a000c0058029004a00340018051005a11d400f8004804b00340018051005a11d4002800b038e390c015802502e6009a015ce43038e00aa016c00301e60142015c08f04e5007e00581c702e605c400f402982e605c46824025800605cc6a9401d8006) (q (ReplayFast.packedGroup 2 0xc0038039001e0012003c0a3000600240098e4f000e3c24000800b01ea0026006800b006a00240348003000e000476e8ed301b61c4c7588059003238d2004c00100060022007c0d90a21002e001805e800f001c000800d0006023404a8005001319fc7884007800600043a780d9000e0ed400b40078006) (ReplayFast.packedGroup 0 0x874f001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28948 : (runProg 6 (evenMask 217) (s28948,get4 s28948 0) p28948).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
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
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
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
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3701 := (m.bitC 40 2 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3915 := (m.poolC true [21] [4, 32] 1 0 (by decide))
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
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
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
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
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
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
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
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 42] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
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
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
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
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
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
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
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
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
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
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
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
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6695 := (m.poolC false [51, 54] [58] 0 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h13 h21 h22 h38 h52 h55 h72 h77 h85 h108 h110 h116 h119
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6693 u52 52) u55 55) u116 116) u119 119)
  have u89 := (R (R (R (R Z6694 u52 52) u55 55) u116 116) u119 119)
  have u59 := (R (R (R (R Z6695 u52 52) u55 55) u116 116) u119 119)
  have u123 := (R (R (R (R Z6696 u52 52) u55 55) u116 116) u119 119)
  have u5 := (R u37 (R u13 (R u1 Z212 1) 13) 37)
  have good : Claims4 f s28948 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3469,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z828 u72 72),Z4394,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1635,Z5187,Z1635,Z1635⟩,⟨(R u108 Z2480 108),(R (R Z7285 u55 55) u119 119),(R u108 Z2480 108),(R u108 Z2480 108)⟩⟩,⟨⟨Z141,Z3713,Z141,Z141⟩,⟨(R Z1038 u116 116),Z4588,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u108 Z1862 108),Z6722,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2875,(R (R Z7564 u55 55) u119 119),Z2875,Z2875⟩⟩,⟨⟨Z499,(R (R (R Z3992 u8 8) u22 22) u72 72),Z499,Z499⟩,⟨Z1324,(R (R Z4755 u8 8) u72 72),Z1324,Z1324⟩,⟨(R u57 Z2074 57),Z6912,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u121 Z3138 121),(R (R Z7814 u52 52) u116 116),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z685,Z4154,Z685,Z685⟩,⟨Z1513,(R (R Z4866 u8 8) u72 72),Z1513,Z1513⟩,⟨Z2276,(R (R Z7114 u52 52) u116 116),Z2276,Z2276⟩,Z3296⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3524,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z910,Z4454,Z910,Z910⟩,⟨Z1656,Z5350,Z1656,Z1656⟩,⟨Z2573,Z7434,Z2573,Z2573⟩⟩,⟨⟨(R Z192 u72 72),Z3783,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1140,Z4624,Z1140,Z1140⟩,⟨(R u101 Z1898 101),Z6754,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u57 Z2926 57),(R (R Z7680 u55 55) u119 119),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u91 Z546 91),(R (R Z4032 u8 8) u72 72),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u27 Z1365 27),(R (R Z4777 u8 8) u72 72),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u110 Z2148 110),(R (R Z6978 u52 52) u116 116),(R u110 Z2148 110),(R u110 Z2148 110)⟩,Z3193⟩,⟨⟨(R u13 Z728 13),Z4220,(R u13 Z728 13),(R u13 Z728 13)⟩,⟨Z1540,(R (R Z4902 u8 8) u72 72),Z1540,Z1540⟩,⟨(R u110 Z2377 110),Z7149,(R u110 Z2377 110),(R u110 Z2377 110)⟩,Z3313⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3599,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z935,Z4514,Z935,Z935⟩,⟨Z1751,(R Z5441 u22 22),Z1751,Z1751⟩,⟨(R (R (R Z2645 u116 116) u119 119) u123 123),Z7465,(R (R (R Z2645 u116 116) u119 119) u123 123),(R (R (R Z2645 u116 116) u119 119) u123 123)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3835,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨Z1182,Z4664,Z1182,Z1182⟩,⟨Z1958,(R (R Z6827 u55 55) u119 119),Z1958,Z1958⟩,⟨(R u57 Z2953 57),Z7736,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z591 u44 44),Z4072,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u27 Z1399 27),(R (R (R Z4805 u8 8) u22 22) u72 72),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2197 108),Z7015,(R u108 Z2197 108),(R u108 Z2197 108)⟩,Z3241⟩,⟨⟨(R Z774 u77 77),Z4276,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R u27 Z1559 27),Z5115,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2429,Z7197,Z2429,Z2429⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3645,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z992,Z4552,Z992,Z992⟩,⟨Z1814,Z5615,Z1814,Z1814⟩,⟨Z2784,Z7526,Z2784,Z2784⟩⟩,⟨⟨(R u65 Z441 65),Z3879,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1229,Z4716,Z1229,Z1229⟩,⟨Z2019,(R (R Z6861 u55 55) u119 119),Z2019,Z2019⟩,⟨(R (R Z3074 u52 52) u59 59),(R (R Z7772 u52 52) u116 116),(R (R Z3074 u52 52) u59 59),(R (R Z3074 u52 52) u59 59)⟩⟩,⟨⟨(R u13 Z634 13),Z4108,(R u13 Z634 13),(R u13 Z634 13)⟩,⟨Z1447,(R (R Z4838 u8 8) u72 72),Z1447,Z1447⟩,⟨(R u108 Z2260 108),(R (R Z7049 u52 52) u116 116),(R u108 Z2260 108),(R u108 Z2260 108)⟩,Z3273⟩,⟨⟨(R Z802 u8 8),(R Z4326 u22 22),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u91 Z1598 91),Z5158,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u110 Z2463 110),Z7239,(R u110 Z2463 110),(R u110 Z2463 110)⟩,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3489,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u21 (R u1 Z842 1) 21),Z4420,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1642,Z5191,Z1642,Z1642⟩,⟨(R u57 Z2493 57),(R (R Z7290 u55 55) u119 119),(R u57 Z2493 57),(R u57 Z2493 57)⟩⟩,⟨⟨(R Z163 u8 8),Z3719,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),Z4596,(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,⟨(R u37 Z1880 37),Z6730,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2900,Z7643,Z2900,Z2900⟩⟩,⟨⟨Z507,(R (R Z4004 u8 8) u72 72),Z507,Z507⟩,⟨Z1344,(R (R Z4759 u8 8) u72 72),Z1344,Z1344⟩,⟨(R u121 Z2100 121),Z6936,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z3149 121),(R (R (R (R Z7844 u52 52) u55 55) u116 116) u119 119),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u110 Z710 110),Z4162,(R u110 Z710 110),(R u110 Z710 110)⟩,⟨(R Z1524 u22 22),(R (R Z4879 u8 8) u72 72),(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R u110 (R u101 Z2304 101) 110),(R (R Z7124 u52 52) u116 116),(R u110 (R u101 Z2304 101) 110),(R u110 (R u101 Z2304 101) 110)⟩,Z3300⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3547,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z920,Z4466,Z920,Z920⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5371,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2585,(R (R Z7442 u55 55) u119 119),Z2585,Z2585⟩⟩,⟨⟨Z247,Z3789,Z247,Z247⟩,⟨(R Z1144 u85 85),Z4634,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u101 Z1903 101),(R (R Z6762 u55 55) u119 119),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u121 Z2933 121),(R (R Z7685 u55 55) u119 119),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u91 Z557 91),(R (R Z4040 u8 8) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1379 91),(R (R Z4783 u8 8) u72 72),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u110 (R u108 Z2156 108) 110),(R (R Z6990 u55 55) u119 119),(R u110 (R u108 Z2156 108) 110),(R u110 (R u108 Z2156 108) 110)⟩,(R u110 Z3198 110)⟩,⟨⟨(R u13 Z739 13),Z4228,(R u13 Z739 13),(R u13 Z739 13)⟩,⟨Z1544,Z5067,Z1544,Z1544⟩,⟨(R u110 Z2381 110),Z7164,(R u110 Z2381 110),(R u110 Z2381 110)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3614,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u27 Z954 27),Z4522,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1761,(R Z5454 u22 22),Z1761,Z1761⟩,⟨(R u101 Z2732 101),Z7480,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R Z326 u5 5),Z3859,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R (R Z1198 u85 85) u119 119),Z4672,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R u37 Z1969 37),Z6839,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u121 Z2973 121),(R (R Z7744 u52 52) u116 116),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u108 Z600 108),Z4080,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u27 Z1403 27),(R (R (R Z4810 u8 8) u22 22) u72 72),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2205 108),Z7030,(R u108 Z2205 108),(R u108 Z2205 108)⟩,(R Z3260 u123 123)⟩,⟨⟨Z778,Z4286,Z778,Z778⟩,⟨(R u27 Z1566 27),Z5127,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2433,Z7204,Z2433,Z2433⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3666,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1006,Z4560,Z1006,Z1006⟩,⟨Z1819,Z5734,Z1819,Z1819⟩,⟨Z2792,Z7530,Z2792,Z2792⟩⟩,⟨⟨Z466,Z3883,Z466,Z466⟩,⟨Z1236,Z4728,Z1236,Z1236⟩,⟨(R (R Z2034 u8 8) u38 38),(R (R (R (R Z6879 u52 52) u55 55) u116 116) u119 119),(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,⟨(R u108 Z3094 108),Z7790,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R u13 (R Z642 u5 5) 13),Z4118,(R u13 (R Z642 u5 5) 13),(R u13 (R Z642 u5 5) 13)⟩,⟨(R (R (R Z1494 u77 77) u85 85) u89 89),(R (R Z4846 u8 8) u72 72),(R (R (R Z1494 u77 77) u85 85) u89 89),(R (R (R Z1494 u77 77) u85 85) u89 89)⟩,⟨(R u108 Z2264 108),Z7068,(R u108 Z2264 108),(R u108 Z2264 108)⟩,Z3277⟩,⟨⟨Z807,(R Z4338 u22 22),Z807,Z807⟩,⟨Z1614,Z5165,Z1614,Z1614⟩,⟨(R u108 Z2467 108),(R (R Z7253 u52 52) u116 116),(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3508,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R (R Z878 u85 85) u89 89),Z4434,(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨Z1648,Z5231,Z1648,Z1648⟩,⟨(R u121 Z2529 121),(R (R Z7407 u52 52) u116 116),(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨Z175,Z3752,Z175,Z175⟩,⟨Z1132,Z4604,Z1132,Z1132⟩,⟨(R u101 Z1890 101),Z6738,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R (R Z2907 u116 116) u119 119),(R (R Z7650 u55 55) u119 119),(R (R Z2907 u116 116) u119 119),(R (R Z2907 u116 116) u119 119)⟩⟩,⟨⟨Z511,(R (R Z4012 u8 8) u72 72),Z511,Z511⟩,⟨Z1351,(R (R Z4765 u8 8) u72 72),Z1351,Z1351⟩,⟨Z2126,(R (R Z6942 u52 52) u116 116),Z2126,Z2126⟩,⟨Z3160,(R (R (R (R Z7849 u52 52) u55 55) u116 116) u119 119),Z3160,Z3160⟩⟩,⟨⟨Z714,Z4180,Z714,Z714⟩,⟨Z1528,(R (R Z4887 u8 8) u72 72),Z1528,Z1528⟩,⟨(R u101 Z2316 101),(R (R Z7133 u52 52) u116 116),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3305⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3568,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z926,Z4476,Z926,Z926⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5402,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R Z2590 u116 116),(R (R Z7449 u52 52) u116 116),(R Z2590 u116 116),(R Z2590 u116 116)⟩⟩,⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),Z3811,(R (R (R Z272 u5 5) u22 22) u38 38),(R (R (R Z272 u5 5) u22 22) u38 38)⟩,⟨Z1148,Z4646,Z1148,Z1148⟩,⟨(R u101 Z1934 101),Z6792,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R Z7695 u55 55) u119 119),(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩⟩,⟨⟨Z570,(R (R Z4048 u8 8) u72 72),Z570,Z570⟩,⟨(R u91 Z1388 91),(R (R Z4793 u8 8) u72 72),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u110 Z2160 110),Z7000,(R u110 Z2160 110),(R u110 Z2160 110)⟩,(R u110 Z3203 110)⟩,⟨⟨Z758,Z4240,Z758,Z758⟩,⟨Z1548,(R Z5073 u22 22),Z1548,Z1548⟩,⟨Z2392,(R (R Z7169 u52 52) u116 116),Z2392,Z2392⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3632,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u91 Z971 91),Z4532,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1773,(R Z5472 u22 22),Z1773,Z1773⟩,⟨Z2754,(R (R Z7485 u52 52) u116 116),Z2754,Z2754⟩⟩,⟨⟨(R Z349 u72 72),Z3863,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1206,Z4688,Z1206,Z1206⟩,⟨(R u101 Z1986 101),(R (R Z6846 u55 55) u119 119),(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R u121 Z2977 121),Z7760,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u108 Z606 108),Z4088,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u91 Z1423 91),(R (R Z4815 u8 8) u72 72),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2252 108),(R (R Z7034 u55 55) u119 119),(R u108 Z2252 108),(R u108 Z2252 108)⟩,Z3265⟩,⟨⟨Z787,Z4308,Z787,Z787⟩,⟨(R u91 Z1580 91),Z5135,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2444,(R (R Z7211 u52 52) u116 116),Z2444,Z2444⟩,Z3376⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3690,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1018,Z4568,Z1018,Z1018⟩,⟨(R u108 Z1846 108),Z5752,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2801,(R (R Z7542 u52 52) u116 116),Z2801,Z2801⟩⟩,⟨⟨Z478,(R (R Z3976 u8 8) u72 72),Z478,Z478⟩,⟨Z1245,(R (R Z4738 u8 8) u72 72),Z1245,Z1245⟩,⟨Z2058,Z6891,Z2058,Z2058⟩,⟨(R u57 Z3106 57),(R (R Z7794 u55 55) u119 119),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u13 Z672 13),Z4128,(R u13 Z672 13),(R u13 Z672 13)⟩,⟨(R (R (R Z1499 u77 77) u85 85) u89 89),(R (R Z4853 u8 8) u72 72),(R (R (R Z1499 u77 77) u85 85) u89 89),(R (R (R Z1499 u77 77) u85 85) u89 89)⟩,⟨(R u108 Z2268 108),(R (R Z7078 u52 52) u116 116),(R u108 Z2268 108),(R u108 Z2268 108)⟩,Z3281⟩,⟨⟨Z815,(R Z4348 u22 22),Z815,Z815⟩,⟨Z1622,Z5174,Z1622,Z1622⟩,⟨(R u110 (R u108 Z2472 108) 110),Z7257,(R u110 (R u108 Z2472 108) 110),(R u110 (R u108 Z2472 108) 110)⟩,Z3439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3514,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z898,Z4444,Z898,Z898⟩,⟨Z1652,(R Z5318 u22 22),Z1652,Z1652⟩,⟨Z2558,Z7426,Z2558,Z2558⟩⟩,⟨⟨(R Z188 u72 72),Z3762,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1136,Z4616,Z1136,Z1136⟩,⟨(R u101 Z1894 101),(R (R Z6746 u55 55) u119 119),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R Z2911 u116 116),(R (R Z7663 u52 52) u116 116),(R Z2911 u116 116),(R Z2911 u116 116)⟩⟩,⟨⟨(R u27 Z524 27),(R (R Z4020 u8 8) u72 72),(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R Z1355 u89 89),(R (R Z4770 u8 8) u72 72),(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R Z2141 u44 44),Z6950,(R Z2141 u44 44),(R Z2141 u44 44)⟩,(R Z3181 u46 46)⟩,⟨⟨(R Z718 u77 77),Z4202,(R Z718 u77 77),(R Z718 u77 77)⟩,⟨Z1535,(R (R Z4898 u8 8) u72 72),Z1535,Z1535⟩,⟨(R u110 Z2367 110),(R (R Z7141 u52 52) u116 116),(R u110 Z2367 110),(R u110 Z2367 110)⟩,Z3309⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3574,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z931,Z4500,Z931,Z931⟩,⟨(R Z1733 u38 38),(R Z5427 u22 22),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R (R (R Z2616 u52 52) u55 55) u59 59),(R (R Z7457 u52 52) u116 116),(R (R (R Z2616 u52 52) u55 55) u59 59),(R (R (R Z2616 u52 52) u55 55) u59 59)⟩⟩,⟨⟨(R Z296 u72 72),Z3823,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u21 Z1160 21),Z4656,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u101 Z1938 101),Z6805,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u57 Z2949 57),(R (R Z7725 u55 55) u119 119),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z587 u44 44),Z4056,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u27 Z1395 27),(R (R (R Z4801 u8 8) u22 22) u72 72),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R (R Z2191 u44 44) u59 59),Z7011,(R (R Z2191 u44 44) u59 59),(R (R Z2191 u44 44) u59 59)⟩,(R (R Z3233 u55 55) u59 59)⟩,⟨⟨Z770,(R Z4256 u22 22),Z770,Z770⟩,⟨Z1552,(R Z5090 u22 22),Z1552,Z1552⟩,⟨Z2414,Z7191,Z2414,Z2414⟩,Z3335⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3639,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u91 Z980 91),Z4544,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1789,(R Z5493 u22 22),Z1789,Z1789⟩,⟨(R (R Z2777 u22 22) u38 38),Z7507,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨(R u13 (R u1 Z411 1) 13),Z3873,(R u13 (R u1 Z411 1) 13),(R u13 (R u1 Z411 1) 13)⟩,⟨(R (R Z1224 u8 8) u22 22),Z4704,(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,⟨(R u101 Z1999 101),(R (R Z6854 u55 55) u119 119),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u121 Z2981 121),(R (R (R (R Z7764 u52 52) u55 55) u116 116) u119 119),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u108 Z610 108),Z4098,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u91 Z1427 91),(R (R Z4828 u8 8) u72 72),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u108 Z2256 108),Z7041,(R u108 Z2256 108),(R u108 Z2256 108)⟩,Z3269⟩,⟨⟨Z796,(R Z4318 u22 22),Z796,Z796⟩,⟨(R u91 Z1591 91),Z5144,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R (R Z2458 u44 44) u46 46),(R (R Z7234 u52 52) u116 116),(R (R Z2458 u44 44) u46 46),(R (R Z2458 u44 44) u46 46)⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3696,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1029,Z4580,Z1029,Z1029⟩,⟨(R u108 Z1853 108),Z5851,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2805,(R (R Z7559 u55 55) u119 119),Z2805,Z2805⟩⟩,⟨⟨Z488,(R (R Z3984 u8 8) u72 72),Z488,Z488⟩,⟨(R Z1251 u72 72),(R (R Z4751 u8 8) u72 72),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R Z2062 u72 72),Z6900,(R Z2062 u72 72),(R Z2062 u72 72)⟩,⟨(R u57 Z3123 57),(R (R Z7810 u55 55) u119 119),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨(R u13 Z677 13),Z4142,(R u13 Z677 13),(R u13 Z677 13)⟩,⟨Z1506,(R (R Z4858 u8 8) u72 72),Z1506,Z1506⟩,⟨(R u108 Z2272 108),(R (R Z7091 u52 52) u116 116),(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3291⟩,⟨⟨(R Z824 u72 72),(R Z4364 u22 22),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1628,Z5179,Z1628,Z1628⟩,⟨(R u110 Z2476 110),(R (R Z7268 u52 52) u116 116),(R u110 Z2476 110),(R u110 Z2476 110)⟩,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3470,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z829 u72 72),Z4396,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1636,Z5188,Z1636,Z1636⟩,⟨Z2481,(R (R Z7287 u52 52) u116 116),Z2481,Z2481⟩⟩,⟨⟨Z149,Z3715,Z149,Z149⟩,⟨(R Z1039 u116 116),Z4590,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R Z1867 u116 116),Z6723,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2879,Z7565,Z2879,Z2879⟩⟩,⟨⟨Z501,(R (R Z3996 u8 8) u72 72),Z501,Z501⟩,⟨(R Z1329 u25 25),(R (R Z4756 u8 8) u72 72),(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R u57 Z2076 57),(R (R Z6913 u52 52) u116 116),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u121 Z3142 121),(R (R Z7815 u55 55) u119 119),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z688,Z4156,Z688,Z688⟩,⟨Z1516,(R (R Z4867 u8 8) u72 72),Z1516,Z1516⟩,⟨(R u37 (R u13 Z2291 13) 37),Z7115,(R u37 (R u13 Z2291 13) 37),(R u37 (R u13 Z2291 13) 37)⟩,Z3297⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3539,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z911,Z4456,Z911,Z911⟩,⟨Z1657,Z5352,Z1657,Z1657⟩,⟨Z2574,Z7439,Z2574,Z2574⟩⟩,⟨⟨(R Z193 u72 72),Z3784,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1141,Z4626,Z1141,Z1141⟩,⟨(R u101 Z1899 101),Z6756,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R Z7682 u52 52) u116 116),(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩⟩,⟨⟨(R u91 Z550 91),(R (R Z4034 u8 8) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1371 27),(R (R Z4778 u8 8) u72 72),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u110 Z2150 110),(R (R Z6980 u55 55) u119 119),(R u110 Z2150 110),(R u110 Z2150 110)⟩,(R u110 Z3194 110)⟩,⟨⟨Z729,Z4222,Z729,Z729⟩,⟨Z1541,Z5061,Z1541,Z1541⟩,⟨(R u110 Z2378 110),(R (R Z7150 u55 55) u119 119),(R u110 Z2378 110),(R u110 Z2378 110)⟩,Z3314⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3602,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z936,Z4516,Z936,Z936⟩,⟨Z1752,(R Z5443 u22 22),Z1752,Z1752⟩,⟨(R (R Z2646 u119 119) u123 123),(R (R Z7466 u55 55) u119 119),(R (R Z2646 u119 119) u123 123),(R (R Z2646 u119 119) u123 123)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3840,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R Z1195 u85 85),Z4666,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u37 Z1959 37),Z6829,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u57 Z2954 57),(R (R Z7737 u52 52) u116 116),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z592,Z4074,Z592,Z592⟩,⟨(R u27 Z1400 27),(R (R (R Z4806 u8 8) u22 22) u72 72),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2198 108),(R (R Z7027 u52 52) u116 116),(R u108 Z2198 108),(R u108 Z2198 108)⟩,Z3247⟩,⟨⟨Z775,Z4278,Z775,Z775⟩,⟨(R u27 Z1560 27),Z5116,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2430,(R (R Z7198 u52 52) u116 116),Z2430,Z2430⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3661,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z995,Z4554,Z995,Z995⟩,⟨Z1815,Z5634,Z1815,Z1815⟩,⟨Z2786,(R (R Z7527 u52 52) u116 116),Z2786,Z2786⟩⟩,⟨⟨(R (R Z455 u77 77) u89 89),Z3880,(R (R Z455 u77 77) u89 89),(R (R Z455 u77 77) u89 89)⟩,⟨Z1231,Z4718,Z1231,Z1231⟩,⟨Z2028,(R (R Z6874 u52 52) u116 116),Z2028,Z2028⟩,⟨(R (R (R Z3076 u44 44) u52 52) u59 59),(R (R Z7774 u55 55) u119 119),(R (R (R Z3076 u44 44) u52 52) u59 59),(R (R (R Z3076 u44 44) u52 52) u59 59)⟩⟩,⟨⟨(R u13 Z637 13),Z4112,(R u13 Z637 13),(R u13 Z637 13)⟩,⟨(R u21 Z1449 21),(R (R Z4839 u8 8) u72 72),(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R u108 Z2261 108),Z7050,(R u108 Z2261 108),(R u108 Z2261 108)⟩,Z3274⟩,⟨⟨(R Z803 u8 8),(R Z4332 u22 22),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1603,Z5159,Z1603,Z1603⟩,⟨(R u110 Z2464 110),(R (R Z7244 u52 52) u116 116),(R u110 Z2464 110),(R u110 Z2464 110)⟩,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3491,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u21 (R u1 Z849 1) 21),Z4426,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1644,Z5192,Z1644,Z1644⟩,⟨(R u121 Z2516 121),(R (R Z7292 u55 55) u119 119),(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨(R Z164 u8 8),Z3721,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R (R u21 (R Z1065 u5 5) 21) u22 22),Z4598,(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22)⟩,⟨(R u37 Z1885 37),Z6731,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2901,Z7647,Z2901,Z2901⟩⟩,⟨⟨Z508,(R (R Z4006 u8 8) u72 72),Z508,Z508⟩,⟨Z1345,(R (R Z4761 u8 8) u72 72),Z1345,Z1345⟩,⟨(R u121 Z2106 121),Z6937,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z3150 121),(R (R Z7845 u52 52) u116 116),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z711,Z4172,Z711,Z711⟩,⟨(R Z1525 u22 22),(R (R Z4882 u8 8) u72 72),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u110 (R u101 Z2307 101) 110),(R (R Z7126 u55 55) u119 119),(R u110 (R u101 Z2307 101) 110),(R u110 (R u101 Z2307 101) 110)⟩,Z3301⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3550,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z922,Z4468,Z922,Z922⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5372,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2586,Z7444,Z2586,Z2586⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3791,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R Z1145 u85 85),Z4636,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u101 Z1904 101),Z6785,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u121 Z2939 121),Z7688,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u91 Z558 91),(R (R Z4042 u8 8) u72 72),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1380 91),(R (R (R Z4784 u8 8) u22 22) u72 72),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2157 108),Z6992,(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u110 Z3200 110)⟩,⟨⟨Z749,Z4230,Z749,Z749⟩,⟨Z1545,Z5070,Z1545,Z1545⟩,⟨Z2382,(R (R Z7165 u55 55) u119 119),Z2382,Z2382⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3616,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u91 Z964 91),Z4526,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1762,(R Z5457 u22 22),Z1762,Z1762⟩,⟨(R u101 Z2734 101),(R (R Z7481 u55 55) u119 119),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z346,Z3860,Z346,Z346⟩,⟨(R Z1199 u119 119),Z4676,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u37 Z1971 37),Z6843,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z2974 121),(R (R Z7746 u55 55) u119 119),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z602,Z4082,Z602,Z602⟩,⟨(R u27 Z1404 27),(R (R (R Z4811 u8 8) u22 22) u72 72),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2207,(R (R Z7031 u52 52) u116 116),Z2207,Z2207⟩,(R (R Z3262 u119 119) u123 123)⟩,⟨⟨Z780,Z4288,Z780,Z780⟩,⟨(R u27 Z1570 27),Z5128,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2434,Z7205,Z2434,Z2434⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3668,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1011 u52 52),Z4562,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1822,Z5748,Z1822,Z1822⟩,⟨Z2794,(R (R Z7535 u52 52) u116 116),Z2794,Z2794⟩⟩,⟨⟨Z471,Z3885,Z471,Z471⟩,⟨Z1238,Z4730,Z1238,Z1238⟩,⟨(R (R Z2035 u8 8) u38 38),(R (R Z6880 u52 52) u116 116),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R u108 Z3097 108),(R (R Z7791 u52 52) u116 116),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨(R u13 (R Z643 u5 5) 13),Z4120,(R u13 (R Z643 u5 5) 13),(R u13 (R Z643 u5 5) 13)⟩,⟨(R (R Z1495 u85 85) u89 89),(R (R Z4847 u8 8) u72 72),(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,⟨(R u108 Z2265 108),Z7071,(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z3278⟩,⟨⟨Z809,(R Z4342 u22 22),Z809,Z809⟩,⟨Z1617,Z5169,Z1617,Z1617⟩,⟨(R u108 Z2468 108),Z7254,(R u108 Z2468 108),(R u108 Z2468 108)⟩,Z3432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3509,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z883,Z4436,Z883,Z883⟩,⟨Z1649,Z5261,Z1649,Z1649⟩,⟨Z2537,(R (R Z7409 u55 55) u119 119),Z2537,Z2537⟩⟩,⟨⟨Z176,Z3756,Z176,Z176⟩,⟨Z1133,Z4606,Z1133,Z1133⟩,⟨(R u101 Z1891 101),Z6743,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R (R Z2908 u116 116) u119 119),(R (R Z7656 u52 52) u116 116),(R (R Z2908 u116 116) u119 119),(R (R Z2908 u116 116) u119 119)⟩⟩,⟨⟨Z512,(R (R Z4014 u8 8) u72 72),Z512,Z512⟩,⟨Z1352,(R (R Z4766 u8 8) u72 72),Z1352,Z1352⟩,⟨Z2137,Z6943,Z2137,Z2137⟩,⟨Z3173,(R (R Z7850 u52 52) u116 116),Z3173,Z3173⟩⟩,⟨⟨(R u110 Z715 110),Z4182,(R u110 Z715 110),(R u110 Z715 110)⟩,⟨Z1529,(R (R Z4888 u8 8) u72 72),Z1529,Z1529⟩,⟨(R u110 Z2359 110),Z7134,(R u110 Z2359 110),(R u110 Z2359 110)⟩,Z3306⟩⟩,⟨⟨⟨Z35,Z3569,Z35,Z35⟩,⟨Z927,Z4478,Z927,Z927⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5415,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R Z2591 u116 116),Z7450,(R Z2591 u116 116),(R Z2591 u116 116)⟩⟩,⟨⟨Z290,Z3813,Z290,Z290⟩,⟨(R u21 Z1149 21),Z4648,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u101 Z1935 101),Z6796,(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨Z2946,(R (R Z7701 u52 52) u116 116),Z2946,Z2946⟩⟩,⟨⟨Z576,Z4050,Z576,Z576⟩,⟨(R u91 Z1390 91),(R (R Z4795 u8 8) u72 72),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u110 Z2161 110),(R (R Z7005 u52 52) u116 116),(R u110 Z2161 110),(R u110 Z2161 110)⟩,(R u110 Z3204 110)⟩,⟨⟨Z759,Z4250,Z759,Z759⟩,⟨Z1549,Z5077,Z1549,Z1549⟩,⟨Z2401,(R (R Z7170 u55 55) u119 119),Z2401,Z2401⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3633,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u91 Z973 91),Z4534,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1786,(R Z5478 u22 22),Z1786,Z1786⟩,⟨Z2764,(R (R Z7486 u55 55) u119 119),Z2764,Z2764⟩⟩,⟨⟨(R Z350 u72 72),Z3864,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨Z1208,Z4692,Z1208,Z1208⟩,⟨(R u101 Z1988 101),Z6847,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨(R u121 Z2978 121),(R (R Z7761 u55 55) u119 119),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u108 Z607 108),Z4090,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u91 Z1424 91),(R (R Z4822 u8 8) u72 72),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u108 Z2253 108),Z7035,(R u108 Z2253 108),(R u108 Z2253 108)⟩,Z3266⟩,⟨⟨Z789,Z4310,Z789,Z789⟩,⟨(R u91 Z1584 91),Z5136,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2445,Z7212,Z2445,Z2445⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3691,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1021,Z4570,Z1021,Z1021⟩,⟨Z1848,Z5847,Z1848,Z1848⟩,⟨Z2802,(R (R Z7544 u55 55) u119 119),Z2802,Z2802⟩⟩,⟨⟨Z480,(R (R Z3978 u8 8) u72 72),Z480,Z480⟩,⟨(R Z1248 u72 72),(R (R Z4741 u8 8) u72 72),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R Z2059 u72 72),Z6893,(R Z2059 u72 72),(R Z2059 u72 72)⟩,⟨(R u57 Z3111 57),(R (R Z7796 u55 55) u119 119),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R u13 Z673 13),(R Z4130 u22 22),(R u13 Z673 13),(R u13 Z673 13)⟩,⟨Z1500,(R (R Z4855 u8 8) u72 72),Z1500,Z1500⟩,⟨(R u108 Z2269 108),Z7079,(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3282⟩,⟨⟨Z816,(R Z4354 u22 22),Z816,Z816⟩,⟨Z1623,Z5175,Z1623,Z1623⟩,⟨(R u110 (R u108 Z2473 108) 110),(R (R Z7261 u52 52) u116 116),(R u110 (R u108 Z2473 108) 110),(R u110 (R u108 Z2473 108) 110)⟩,Z3441⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3517,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z904 u22 22),Z4446,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1653,(R Z5320 u22 22),Z1653,Z1653⟩,⟨Z2560,(R (R Z7430 u52 52) u116 116),Z2560,Z2560⟩⟩,⟨⟨(R Z189 u72 72),Z3763,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1137,Z4618,Z1137,Z1137⟩,⟨(R u101 Z1895 101),Z6747,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u57 Z2917 57),(R (R Z7665 u55 55) u119 119),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u27 Z531 27),(R (R Z4022 u8 8) u72 72),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R Z1356 u89 89),(R (R Z4773 u8 8) u72 72),(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨(R (R Z2143 u44 44) u46 46),(R (R Z6955 u52 52) u116 116),(R (R Z2143 u44 44) u46 46),(R (R Z2143 u44 44) u46 46)⟩,Z3186⟩,⟨⟨Z724,Z4210,Z724,Z724⟩,⟨Z1537,(R (R Z4899 u8 8) u72 72),Z1537,Z1537⟩,⟨(R u110 Z2371 110),(R (R Z7143 u55 55) u119 119),(R u110 Z2371 110),(R u110 Z2371 110)⟩,Z3310⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3575,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z932,Z4506,Z932,Z932⟩,⟨(R Z1734 u38 38),(R Z5431 u22 22),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R (R (R Z2641 u116 116) u119 119) u123 123),(R (R Z7459 u55 55) u119 119),(R (R (R Z2641 u116 116) u119 119) u123 123),(R (R (R Z2641 u116 116) u119 119) u123 123)⟩⟩,⟨⟨(R Z297 u72 72),Z3828,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u21 Z1162 21),Z4658,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u110 (R u101 Z1939 101) 110),Z6821,(R u110 (R u101 Z1939 101) 110),(R u110 (R u101 Z1939 101) 110)⟩,⟨(R u57 Z2950 57),(R (R Z7727 u52 52) u116 116),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4062 u22 22),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u27 Z1396 27),(R (R (R Z4802 u8 8) u22 22) u72 72),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R (R Z2193 u44 44) u59 59),(R (R Z7012 u52 52) u116 116),(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,(R Z3234 u59 59)⟩,⟨⟨(R Z771 u77 77),Z4262,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨Z1553,(R Z5093 u22 22),Z1553,Z1553⟩,⟨Z2415,Z7192,Z2415,Z2415⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3641,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u91 Z982 91),Z4546,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1799,(R Z5507 u22 22),Z1799,Z1799⟩,⟨(R (R Z2778 u22 22) u38 38),Z7509,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R u13 (R u1 Z417 1) 13),Z3874,(R u13 (R u1 Z417 1) 13),(R u13 (R u1 Z417 1) 13)⟩,⟨(R (R Z1225 u8 8) u22 22),Z4706,(R (R Z1225 u8 8) u22 22),(R (R Z1225 u8 8) u22 22)⟩,⟨(R Z2009 u119 119),Z6855,(R Z2009 u119 119),(R Z2009 u119 119)⟩,⟨(R u121 Z2982 121),(R (R Z7765 u52 52) u116 116),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u108 Z611 108),Z4100,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u91 Z1428 91),(R (R Z4832 u8 8) u72 72),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u108 Z2257 108),Z7042,(R u108 Z2257 108),(R u108 Z2257 108)⟩,Z3270⟩,⟨⟨(R Z798 u8 8),(R Z4320 u22 22),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u91 Z1592 91),Z5146,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2460 u44 44),Z7235,(R Z2460 u44 44),(R Z2460 u44 44)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3701,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1032,Z4582,Z1032,Z1032⟩,⟨(R u108 Z1855 108),Z5872,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2859,(R (R Z7561 u52 52) u116 116),Z2859,Z2859⟩⟩,⟨⟨Z492,(R (R Z3986 u8 8) u72 72),Z492,Z492⟩,⟨(R Z1252 u72 72),(R (R Z4752 u8 8) u72 72),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R Z2063 u72 72),Z6902,(R Z2063 u72 72),(R Z2063 u72 72)⟩,⟨(R u121 Z3132 121),Z7811,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u13 Z679 13),Z4143,(R u13 Z679 13),(R u13 Z679 13)⟩,⟨Z1507,(R (R Z4861 u8 8) u72 72),Z1507,Z1507⟩,⟨(R u108 Z2273 108),Z7092,(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3292⟩,⟨⟨(R Z825 u72 72),(R Z4366 u22 22),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1629,Z5180,Z1629,Z1629⟩,⟨(R u110 Z2477 110),(R (R Z7270 u55 55) u119 119),(R u110 Z2477 110),(R u110 Z2477 110)⟩,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3472,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z830,Z4404,Z830,Z830⟩,⟨Z1640,Z5189,Z1640,Z1640⟩,⟨Z2488,(R (R (R (R Z7288 u52 52) u55 55) u116 116) u119 119),Z2488,Z2488⟩⟩,⟨⟨Z161,Z3716,Z161,Z161⟩,⟨(R Z1040 u116 116),Z4592,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u37 Z1878 37),(R (R Z6727 u52 52) u116 116),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R (R Z2881 u52 52) u55 55),(R (R Z7566 u55 55) u119 119),(R (R Z2881 u52 52) u55 55),(R (R Z2881 u52 52) u55 55)⟩⟩,⟨⟨Z504,(R (R Z3998 u8 8) u72 72),Z504,Z504⟩,⟨(R Z1330 u25 25),(R (R Z4757 u8 8) u72 72),(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨Z2086,Z6914,Z2086,Z2086⟩,⟨(R u121 Z3143 121),(R (R Z7817 u55 55) u119 119),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z708,Z4158,Z708,Z708⟩,⟨Z1519,(R (R Z4872 u8 8) u72 72),Z1519,Z1519⟩,⟨(R u37 (R u13 Z2294 13) 37),(R (R Z7116 u55 55) u119 119),(R u37 (R u13 Z2294 13) 37),(R u37 (R u13 Z2294 13) 37)⟩,Z3298⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3545,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z914,Z4462,Z914,Z914⟩,⟨Z1658,Z5366,Z1658,Z1658⟩,⟨Z2577,(R (R Z7440 u52 52) u116 116),Z2577,Z2577⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3786,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R Z1142 u85 85),Z4628,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u101 Z1901 101),Z6759,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 Z2931 121),(R (R (R (R Z7683 u52 52) u55 55) u116 116) u119 119),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u91 Z554 91),(R (R Z4036 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1372 27),(R (R Z4780 u8 8) u72 72),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u110 (R u108 Z2154 108) 110),Z6982,(R u110 (R u108 Z2154 108) 110),(R u110 (R u108 Z2154 108) 110)⟩,Z3195⟩,⟨⟨Z733,Z4224,Z733,Z733⟩,⟨Z1542,Z5065,Z1542,Z1542⟩,⟨(R u110 Z2379 110),Z7151,(R u110 Z2379 110),(R u110 Z2379 110)⟩,Z3315⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3603,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u27 Z941 27),Z4518,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1759,(R Z5445 u22 22),Z1759,Z1759⟩,⟨Z2700,Z7467,Z2700,Z2700⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3854,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R (R Z1196 u85 85) u119 119),Z4668,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨(R u37 Z1960 37),(R (R Z6835 u52 52) u116 116),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u57 Z2955 57),(R (R Z7739 u55 55) u119 119),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u108 Z595 108),Z4076,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u27 Z1401 27),(R (R (R Z4807 u8 8) u22 22) u72 72),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2201 108),Z7028,(R u108 Z2201 108),(R u108 Z2201 108)⟩,(R (R Z3258 u119 119) u123 123)⟩,⟨⟨(R Z776 u77 77),Z4280,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u27 Z1564 27),Z5117,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2431,Z7199,Z2431,Z2431⟩,Z3353⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3663,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1001,Z4556,Z1001,Z1001⟩,⟨Z1817,Z5662,Z1817,Z1817⟩,⟨Z2788,Z7528,Z2788,Z2788⟩⟩,⟨⟨Z459,Z3881,Z459,Z459⟩,⟨Z1232,Z4720,Z1232,Z1232⟩,⟨(R Z2032 u38 38),(R (R Z6876 u55 55) u119 119),(R Z2032 u38 38),(R Z2032 u38 38)⟩,⟨(R (R (R Z3077 u44 44) u52 52) u59 59),(R (R Z7787 u52 52) u116 116),(R (R (R Z3077 u44 44) u52 52) u59 59),(R (R (R Z3077 u44 44) u52 52) u59 59)⟩⟩,⟨⟨(R u13 (R Z639 u5 5) 13),Z4114,(R u13 (R Z639 u5 5) 13),(R u13 (R Z639 u5 5) 13)⟩,⟨(R u21 (R u13 Z1455 13) 21),(R (R Z4842 u8 8) u72 72),(R u21 (R u13 Z1455 13) 21),(R u21 (R u13 Z1455 13) 21)⟩,⟨(R u108 Z2262 108),(R (R Z7051 u55 55) u119 119),(R u108 Z2262 108),(R u108 Z2262 108)⟩,Z3275⟩,⟨⟨Z804,(R Z4334 u22 22),Z804,Z804⟩,⟨Z1606,Z5161,Z1606,Z1606⟩,⟨(R u110 Z2465 110),(R (R Z7246 u55 55) u119 119),(R u110 Z2465 110),(R u110 Z2465 110)⟩,Z3413⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3495,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z859 65),Z4430,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1646,(R Z5213 u22 22),Z1646,Z1646⟩,⟨(R u121 Z2519 121),Z7401,(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩,⟨⟨(R Z166 u8 8),Z3722,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),Z4600,(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z6734,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2905,(R (R Z7648 u52 52) u116 116),Z2905,Z2905⟩⟩,⟨⟨Z509,(R (R Z4008 u8 8) u72 72),Z509,Z509⟩,⟨Z1347,(R (R Z4762 u8 8) u72 72),Z1347,Z1347⟩,⟨Z2112,Z6938,Z2112,Z2112⟩,⟨Z3155,(R (R Z7846 u55 55) u119 119),Z3155,Z3155⟩⟩,⟨⟨(R u110 Z712 110),Z4174,(R u110 Z712 110),(R u110 Z712 110)⟩,⟨(R Z1526 u22 22),(R (R Z4885 u8 8) u72 72),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u110 (R u101 Z2310 101) 110),Z7128,(R u110 (R u101 Z2310 101) 110),(R u110 (R u101 Z2310 101) 110)⟩,Z3303⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3563,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z923,Z4470,Z923,Z923⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5400,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2587,Z7445,Z2587,Z2587⟩⟩,⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),Z3792,(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R Z1146 u85 85),Z4642,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u101 Z1932 101),(R (R Z6789 u52 52) u116 116),(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨(R u121 Z2940 121),Z7692,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z560,(R (R Z4044 u8 8) u72 72),Z560,Z560⟩,⟨(R u91 Z1381 91),(R (R Z4785 u8 8) u72 72),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2158 108),(R (R Z6997 u52 52) u116 116),(R u108 Z2158 108),(R u108 Z2158 108)⟩,(R u110 Z3201 110)⟩,⟨⟨Z755,Z4232,Z755,Z755⟩,⟨Z1546,Z5071,Z1546,Z1546⟩,⟨Z2388,(R (R Z7167 u52 52) u116 116),Z2388,Z2388⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3619,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u91 Z967 91),Z4528,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1763,(R Z5462 u22 22),Z1763,Z1763⟩,⟨(R (R Z2748 u85 85) u119 119),(R (R Z7483 u52 52) u116 116),(R (R Z2748 u85 85) u119 119),(R (R Z2748 u85 85) u119 119)⟩⟩,⟨⟨(R Z347 u72 72),Z3861,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R (R Z1200 u85 85) u119 119),Z4680,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨(R u37 Z1973 37),(R (R Z6844 u52 52) u116 116),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2975 121),Z7747,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z603,Z4084,Z603,Z603⟩,⟨(R u91 Z1421 91),(R (R (R Z4812 u8 8) u22 22) u72 72),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2222 u123 123),(R (R (R (R Z7032 u52 52) u55 55) u116 116) u119 119),(R Z2222 u123 123),(R Z2222 u123 123)⟩,(R (R Z3263 u119 119) u123 123)⟩,⟨⟨Z783,Z4292,Z783,Z783⟩,⟨(R u27 Z1571 27),Z5131,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2435,Z7207,Z2435,Z2435⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3670,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1014 u52 52),Z4564,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1825,Z5750,Z1825,Z1825⟩,⟨Z2797,Z7536,Z2797,Z2797⟩⟩,⟨⟨Z472,(R Z3915 u22 22),Z472,Z472⟩,⟨Z1240,Z4732,Z1240,Z1240⟩,⟨(R (R Z2037 u8 8) u38 38),(R (R Z6883 u55 55) u119 119),(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,⟨(R (R Z3100 u116 116) u123 123),(R (R (R (R Z7792 u52 52) u55 55) u116 116) u119 119),(R (R Z3100 u116 116) u123 123),(R (R Z3100 u116 116) u123 123)⟩⟩,⟨⟨(R u13 (R Z644 u5 5) 13),Z4122,(R u13 (R Z644 u5 5) 13),(R u13 (R Z644 u5 5) 13)⟩,⟨(R (R Z1496 u77 77) u89 89),(R (R Z4849 u8 8) u72 72),(R (R Z1496 u77 77) u89 89),(R (R Z1496 u77 77) u89 89)⟩,⟨(R u108 Z2266 108),Z7072,(R u108 Z2266 108),(R u108 Z2266 108)⟩,Z3279⟩,⟨⟨Z810,(R Z4344 u22 22),Z810,Z810⟩,⟨Z1620,Z5171,Z1620,Z1620⟩,⟨Z2469,(R (R Z7255 u55 55) u119 119),Z2469,Z2469⟩,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3510,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z887,Z4438,Z887,Z887⟩,⟨Z1650,Z5294,Z1650,Z1650⟩,⟨Z2541,Z7424,Z2541,Z2541⟩⟩,⟨⟨Z183,Z3758,Z183,Z183⟩,⟨Z1134,Z4608,Z1134,Z1134⟩,⟨(R u101 Z1892 101),(R (R Z6744 u52 52) u116 116),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R Z2909 u119 119),Z7657,(R Z2909 u119 119),(R Z2909 u119 119)⟩⟩,⟨⟨(R u27 Z518 27),(R (R Z4016 u8 8) u72 72),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1353,(R (R Z4767 u8 8) u72 72),Z1353,Z1353⟩,⟨(R (R Z2139 u44 44) u46 46),(R (R Z6944 u55 55) u119 119),(R (R Z2139 u44 44) u46 46),(R (R Z2139 u44 44) u46 46)⟩,⟨(R Z3179 u46 46),(R (R (R (R Z7851 u52 52) u55 55) u116 116) u119 119),(R Z3179 u46 46),(R Z3179 u46 46)⟩⟩,⟨⟨(R u110 Z716 110),Z4186,(R u110 Z716 110),(R u110 Z716 110)⟩,⟨Z1530,(R (R Z4890 u8 8) u72 72),Z1530,Z1530⟩,⟨(R u110 Z2362 110),(R (R Z7135 u55 55) u119 119),(R u110 Z2362 110),(R u110 Z2362 110)⟩,Z3307⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3570,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z929,Z4482,Z929,Z929⟩,⟨Z1712,Z5416,Z1712,Z1712⟩,⟨Z2592,(R (R Z7451 u55 55) u119 119),Z2592,Z2592⟩⟩,⟨⟨(R Z294 u72 72),Z3814,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u21 Z1150 21),Z4652,(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R u110 (R u101 Z1936 101) 110),(R (R Z6802 u52 52) u116 116),(R u110 (R u101 Z1936 101) 110),(R u110 (R u101 Z1936 101) 110)⟩,⟨(R u57 Z2947 57),(R (R Z7708 u52 52) u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z577,Z4052,Z577,Z577⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R (R Z4799 u8 8) u22 22) u72 72),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨(R u110 Z2162 110),Z7006,(R u110 Z2162 110),(R u110 Z2162 110)⟩,Z3206⟩,⟨⟨Z760,Z4252,Z760,Z760⟩,⟨Z1550,Z5081,Z1550,Z1550⟩,⟨Z2404,(R (R Z7172 u55 55) u119 119),Z2404,Z2404⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3635,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u91 Z977 91),Z4538,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1787,(R Z5480 u22 22),Z1787,Z1787⟩,⟨(R Z2774 u38 38),(R (R Z7488 u55 55) u119 119),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z352,Z3866,Z352,Z352⟩,⟨Z1210,Z4696,Z1210,Z1210⟩,⟨(R u101 Z1995 101),Z6848,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u121 Z2979 121),Z7762,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z608,Z4094,Z608,Z608⟩,⟨(R u91 Z1425 91),(R (R Z4826 u8 8) u72 72),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2254 108),Z7038,(R u108 Z2254 108),(R u108 Z2254 108)⟩,Z3267⟩,⟨⟨Z790,Z4312,Z790,Z790⟩,⟨(R u91 Z1585 91),Z5137,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2455,(R (R Z7213 u55 55) u119 119),Z2455,Z2455⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3692,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1026,Z4572,Z1026,Z1026⟩,⟨(R u108 Z1849 108),Z5848,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2803,(R (R Z7557 u52 52) u116 116),Z2803,Z2803⟩⟩,⟨⟨Z481,(R (R Z3980 u8 8) u72 72),Z481,Z481⟩,⟨Z1249,(R (R Z4745 u8 8) u72 72),Z1249,Z1249⟩,⟨(R Z2060 u72 72),(R (R Z6897 u52 52) u116 116),(R Z2060 u72 72),(R Z2060 u72 72)⟩,⟨(R u57 Z3112 57),(R (R Z7808 u52 52) u116 116),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u13 Z674 13),Z4134,(R u13 Z674 13),(R u13 Z674 13)⟩,⟨Z1501,(R (R Z4856 u8 8) u72 72),Z1501,Z1501⟩,⟨(R u108 Z2270 108),(R (R Z7080 u55 55) u119 119),(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3283⟩,⟨⟨Z819,(R Z4356 u22 22),Z819,Z819⟩,⟨Z1626,Z5176,Z1626,Z1626⟩,⟨(R u110 (R u108 Z2474 108) 110),Z7262,(R u110 (R u108 Z2474 108) 110),(R u110 (R u108 Z2474 108) 110)⟩,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3519,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z906 u22 22),Z4448,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1654,(R Z5323 u22 22),Z1654,Z1654⟩,⟨Z2561,Z7431,Z2561,Z2561⟩⟩,⟨⟨(R Z190 u72 72),Z3775,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1138,Z4620,Z1138,Z1138⟩,⟨(R u101 Z1896 101),Z6750,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u57 Z2923 57),(R (R Z7678 u52 52) u116 116),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R u91 Z541 91),(R (R Z4024 u8 8) u72 72),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R Z1357 u89 89),(R (R Z4774 u8 8) u72 72),(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨(R u110 (R u108 Z2144 108) 110),(R (R Z6957 u55 55) u119 119),(R u110 (R u108 Z2144 108) 110),(R u110 (R u108 Z2144 108) 110)⟩,(R u110 Z3187 110)⟩,⟨⟨(R u13 Z726 13),Z4214,(R u13 Z726 13),(R u13 Z726 13)⟩,⟨Z1538,(R (R Z4900 u8 8) u72 72),Z1538,Z1538⟩,⟨(R u110 Z2374 110),Z7147,(R u110 Z2374 110),(R u110 Z2374 110)⟩,Z3311⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3578,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z933,Z4510,Z933,Z933⟩,⟨(R Z1735 u38 38),(R Z5432 u22 22),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R (R (R Z2642 u116 116) u119 119) u123 123),Z7463,(R (R (R Z2642 u116 116) u119 119) u123 123),(R (R (R Z2642 u116 116) u119 119) u123 123)⟩⟩,⟨⟨Z298,Z3830,Z298,Z298⟩,⟨(R Z1173 u55 55),Z4659,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R u110 (R u101 Z1940 101) 110),(R (R Z6825 u52 52) u116 116),(R u110 (R u101 Z1940 101) 110),(R u110 (R u101 Z1940 101) 110)⟩,⟨(R u57 Z2951 57),(R (R (R (R Z7728 u52 52) u55 55) u116 116) u119 119),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z589 u44 44),Z4068,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u27 Z1397 27),(R (R (R Z4803 u8 8) u22 22) u72 72),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R (R Z2194 u44 44) u59 59),Z7013,(R (R Z2194 u44 44) u59 59),(R (R Z2194 u44 44) u59 59)⟩,(R (R Z3236 u55 55) u59 59)⟩,⟨⟨(R Z772 u77 77),Z4266,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨(R u27 Z1554 27),(R Z5099 u22 22),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2418,Z7193,Z2418,Z2418⟩,Z3339⟩⟩,⟨⟨⟨Z87,Z3642,Z87,Z87⟩,⟨Z985,Z4548,Z985,Z985⟩,⟨Z1812,Z5528,Z1812,Z1812⟩,⟨(R (R Z2779 u22 22) u38 38),(R (R Z7510 u55 55) u119 119),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R u13 (R u1 Z424 1) 13),Z3875,(R u13 (R u1 Z424 1) 13),(R u13 (R u1 Z424 1) 13)⟩,⟨(R (R Z1227 u8 8) u22 22),Z4708,(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨Z2011,Z6858,Z2011,Z2011⟩,⟨Z3052,(R (R Z7766 u55 55) u119 119),Z3052,Z3052⟩⟩,⟨⟨Z612,Z4102,Z612,Z612⟩,⟨(R u91 Z1429 91),(R (R Z4834 u8 8) u72 72),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u108 Z2258 108),Z7043,(R u108 Z2258 108),(R u108 Z2258 108)⟩,Z3271⟩,⟨⟨(R Z799 u8 8),(R Z4322 u22 22),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u91 Z1596 91),Z5153,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R (R Z2461 u44 44) u46 46),(R (R Z7236 u55 55) u119 119),(R (R Z2461 u44 44) u46 46),(R (R Z2461 u44 44) u46 46)⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3707,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1036,Z4584,Z1036,Z1036⟩,⟨Z1857,Z6713,Z1857,Z1857⟩,⟨Z2873,(R (R (R (R Z7562 u52 52) u55 55) u116 116) u119 119),Z2873,Z2873⟩⟩,⟨⟨Z497,(R (R Z3988 u8 8) u72 72),Z497,Z497⟩,⟨(R Z1253 u72 72),(R (R (R Z4753 u8 8) u22 22) u72 72),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u57 Z2067 57),Z6906,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z3136 121),(R (R Z7812 u52 52) u116 116),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z682,Z4146,Z682,Z682⟩,⟨Z1510,(R (R Z4862 u8 8) u72 72),Z1510,Z1510⟩,⟨(R u108 Z2274 108),(R (R Z7093 u55 55) u119 119),(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3294⟩,⟨⟨Z826,Z4372,Z826,Z826⟩,⟨Z1631,Z5181,Z1631,Z1631⟩,⟨(R u108 Z2478 108),(R (R Z7283 u52 52) u116 116),(R u108 Z2478 108),(R u108 Z2478 108)⟩,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3475,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u21 (R u1 Z836 1) 21),Z4408,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1641,Z5190,Z1641,Z1641⟩,⟨(R u57 Z2490 57),(R (R Z7289 u52 52) u116 116),(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨(R Z162 u8 8),Z3718,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R Z1041 u116 116),Z4594,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u37 Z1879 37),(R (R Z6729 u55 55) u119 119),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2899,(R (R Z7639 u52 52) u116 116),Z2899,Z2899⟩⟩,⟨⟨Z506,(R (R Z4000 u8 8) u72 72),Z506,Z506⟩,⟨(R Z1331 u25 25),(R (R Z4758 u8 8) u72 72),(R Z1331 u25 25),(R Z1331 u25 25)⟩,⟨(R u121 Z2093 121),(R (R Z6915 u55 55) u119 119),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z3144 121),(R (R Z7843 u52 52) u116 116),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z709,Z4160,Z709,Z709⟩,⟨(R Z1521 u22 22),(R (R Z4876 u8 8) u72 72),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u37 (R u13 Z2296 13) 37),Z7118,(R u37 (R u13 Z2296 13) 37),(R u37 (R u13 Z2296 13) 37)⟩,Z3299⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3546,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z918,Z4464,Z918,Z918⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5370,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2584,Z7441,Z2584,Z2584⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3787,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R Z1143 u85 85),Z4630,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u101 Z1902 101),(R (R Z6760 u52 52) u116 116),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u121 Z2932 121),(R (R Z7684 u52 52) u116 116),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u91 Z555 91),(R (R Z4038 u8 8) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R Z4782 u8 8) u72 72),(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨(R u110 (R u108 Z2155 108) 110),(R (R Z6988 u52 52) u116 116),(R u110 (R u108 Z2155 108) 110),(R u110 (R u108 Z2155 108) 110)⟩,(R u110 Z3196 110)⟩,⟨⟨(R u13 Z738 13),Z4226,(R u13 Z738 13),(R u13 Z738 13)⟩,⟨Z1543,Z5066,Z1543,Z1543⟩,⟨(R u110 Z2380 110),(R (R Z7163 u52 52) u116 116),(R u110 Z2380 110),(R u110 Z2380 110)⟩,Z3316⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3613,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u27 Z945 27),Z4520,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1760,(R Z5452 u22 22),Z1760,Z1760⟩,⟨(R u37 (R u21 Z2710 21) 37),(R (R Z7479 u52 52) u116 116),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3858,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R (R Z1197 u85 85) u119 119),Z4670,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨(R u37 Z1962 37),(R (R Z6837 u55 55) u119 119),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u57 Z2956 57),Z7740,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u108 Z598 108),Z4078,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u27 Z1402 27),(R (R (R Z4809 u8 8) u22 22) u72 72),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2203 108),(R (R Z7029 u55 55) u119 119),(R u108 Z2203 108),(R u108 Z2203 108)⟩,(R (R Z3259 u119 119) u123 123)⟩,⟨⟨Z777,Z4282,Z777,Z777⟩,⟨(R u27 Z1565 27),Z5125,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2432,(R (R Z7200 u55 55) u119 119),Z2432,Z2432⟩,Z3355⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3665,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1003,Z4558,Z1003,Z1003⟩,⟨Z1818,Z5670,Z1818,Z1818⟩,⟨Z2790,(R (R Z7529 u55 55) u119 119),Z2790,Z2790⟩⟩,⟨⟨Z463,Z3882,Z463,Z463⟩,⟨Z1234,Z4724,Z1234,Z1234⟩,⟨(R (R Z2033 u8 8) u38 38),(R (R Z6878 u52 52) u116 116),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u108 Z3090 108),(R (R Z7789 u55 55) u119 119),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨(R u13 (R Z640 u5 5) 13),Z4116,(R u13 (R Z640 u5 5) 13),(R u13 (R Z640 u5 5) 13)⟩,⟨(R u21 (R u13 Z1467 13) 21),(R (R Z4845 u8 8) u72 72),(R u21 (R u13 Z1467 13) 21),(R u21 (R u13 Z1467 13) 21)⟩,⟨(R u108 Z2263 108),Z7052,(R u108 Z2263 108),(R u108 Z2263 108)⟩,Z3276⟩,⟨⟨Z806,(R Z4336 u22 22),Z806,Z806⟩,⟨Z1608,Z5162,Z1608,Z1608⟩,⟨(R u108 Z2466 108),Z7252,(R u108 Z2466 108),(R u108 Z2466 108)⟩,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3496,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z866 65),Z4432,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1647,Z5228,Z1647,Z1647⟩,⟨(R u121 Z2525 121),Z7406,(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨(R Z167 u8 8),Z3750,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R (R u21 (R Z1067 u5 5) 21) u22 22),Z4602,(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R u21 (R Z1067 u5 5) 21) u22 22)⟩,⟨(R u101 Z1889 101),Z6737,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R (R Z2906 u116 116) u119 119),Z7649,(R (R Z2906 u116 116) u119 119),(R (R Z2906 u116 116) u119 119)⟩⟩,⟨⟨Z510,(R (R Z4010 u8 8) u72 72),Z510,Z510⟩,⟨Z1350,(R (R Z4764 u8 8) u72 72),Z1350,Z1350⟩,⟨Z2117,Z6941,Z2117,Z2117⟩,⟨Z3158,(R (R Z7848 u55 55) u119 119),Z3158,Z3158⟩⟩,⟨⟨(R u110 Z713 110),Z4178,(R u110 Z713 110),(R u110 Z713 110)⟩,⟨Z1527,(R (R Z4886 u8 8) u72 72),Z1527,Z1527⟩,⟨(R u101 Z2313 101),Z7132,(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3304⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3564,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z924,Z4474,Z924,Z924⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5401,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R Z2588 u116 116),Z7448,(R Z2588 u116 116),(R Z2588 u116 116)⟩⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),Z3810,(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨Z1147,Z4644,Z1147,Z1147⟩,⟨(R u110 (R u101 Z1933 101) 110),(R (R Z6791 u55 55) u119 119),(R u110 (R u101 Z1933 101) 110),(R u110 (R u101 Z1933 101) 110)⟩,⟨(R u121 Z2942 121),(R (R Z7693 u52 52) u116 116),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z565,(R (R Z4046 u8 8) u72 72),Z565,Z565⟩,⟨(R u91 Z1387 91),(R (R Z4789 u8 8) u72 72),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2159 108),(R (R Z6999 u55 55) u119 119),(R u108 Z2159 108),(R u108 Z2159 108)⟩,Z3202⟩,⟨⟨Z757,Z4234,Z757,Z757⟩,⟨Z1547,Z5072,Z1547,Z1547⟩,⟨Z2389,(R (R (R (R Z7168 u52 52) u55 55) u116 116) u119 119),Z2389,Z2389⟩,Z3322⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3620,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u91 Z970 91),Z4530,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1765,(R Z5469 u22 22),Z1765,Z1765⟩,⟨Z2753,(R (R (R (R Z7484 u52 52) u55 55) u116 116) u119 119),Z2753,Z2753⟩⟩,⟨⟨(R Z348 u72 72),Z3862,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1201,Z4684,Z1201,Z1201⟩,⟨(R u101 Z1985 101),Z6845,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R u121 Z2976 121),(R (R Z7759 u52 52) u116 116),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u108 Z604 108),Z4086,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u91 Z1422 91),(R (R Z4813 u8 8) u72 72),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2251 108),(R (R Z7033 u52 52) u116 116),(R u108 Z2251 108),(R u108 Z2251 108)⟩,Z3264⟩,⟨⟨Z784,Z4300,Z784,Z784⟩,⟨(R u27 Z1572 27),Z5132,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2443,Z7210,Z2443,Z2443⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3689,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1016,Z4566,Z1016,Z1016⟩,⟨Z1831,Z5751,Z1831,Z1831⟩,⟨Z2800,(R (R Z7537 u55 55) u119 119),Z2800,Z2800⟩⟩,⟨⟨Z475,(R (R Z3974 u8 8) u72 72),Z475,Z475⟩,⟨Z1242,(R (R (R Z4736 u8 8) u22 22) u72 72),Z1242,Z1242⟩,⟨Z2054,Z6886,Z2054,Z2054⟩,⟨Z3105,(R (R Z7793 u52 52) u116 116),Z3105,Z3105⟩⟩,⟨⟨Z671,Z4126,Z671,Z671⟩,⟨(R (R (R Z1498 u77 77) u85 85) u89 89),(R (R Z4852 u8 8) u72 72),(R (R (R Z1498 u77 77) u85 85) u89 89),(R (R (R Z1498 u77 77) u85 85) u89 89)⟩,⟨(R u108 Z2267 108),Z7074,(R u108 Z2267 108),(R u108 Z2267 108)⟩,Z3280⟩,⟨⟨Z813,(R Z4346 u22 22),Z813,Z813⟩,⟨Z1621,Z5172,Z1621,Z1621⟩,⟨Z2470,Z7256,Z2470,Z2470⟩,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3512,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z897,Z4442,Z897,Z897⟩,⟨Z1651,(R Z5314 u22 22),Z1651,Z1651⟩,⟨Z2547,Z7425,Z2547,Z2547⟩⟩,⟨⟨Z187,Z3760,Z187,Z187⟩,⟨Z1135,Z4614,Z1135,Z1135⟩,⟨(R u101 Z1893 101),Z6745,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R (R Z2910 u116 116) u119 119),(R (R Z7658 u55 55) u119 119),(R (R Z2910 u116 116) u119 119),(R (R Z2910 u116 116) u119 119)⟩⟩,⟨⟨(R u27 Z522 27),(R (R Z4018 u8 8) u72 72),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R Z1354 u89 89),(R (R (R Z4769 u8 8) u22 22) u72 72),(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨(R (R Z2140 u44 44) u46 46),Z6945,(R (R Z2140 u44 44) u46 46),(R (R Z2140 u44 44) u46 46)⟩,Z3180⟩,⟨⟨(R u110 Z717 110),Z4190,(R u110 Z717 110),(R u110 Z717 110)⟩,⟨Z1534,(R (R Z4894 u8 8) u72 72),Z1534,Z1534⟩,⟨(R u110 Z2365 110),Z7136,(R u110 Z2365 110),(R u110 Z2365 110)⟩,Z3308⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3572,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z930,Z4486,Z930,Z930⟩,⟨Z1726,Z5417,Z1726,Z1726⟩,⟨(R Z2593 u116 116),Z7452,(R Z2593 u116 116),(R Z2593 u116 116)⟩⟩,⟨⟨(R Z295 u72 72),Z3816,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u21 Z1151 21),Z4654,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u101 Z1937 101),(R (R Z6804 u55 55) u119 119),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u57 Z2948 57),(R (R Z7723 u52 52) u116 116),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z582,Z4054,Z582,Z582⟩,⟨Z1394,(R (R (R Z4800 u8 8) u22 22) u72 72),Z1394,Z1394⟩,⟨Z2170,(R (R Z7007 u55 55) u119 119),Z2170,Z2170⟩,Z3211⟩,⟨⟨Z768,(R Z4254 u22 22),Z768,Z768⟩,⟨Z1551,(R Z5088 u22 22),Z1551,Z1551⟩,⟨Z2406,Z7188,Z2406,Z2406⟩,Z3331⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3637,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u91 Z979 91),Z4540,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1788,(R Z5492 u22 22),Z1788,Z1788⟩,⟨(R (R Z2776 u22 22) u38 38),Z7502,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨Z406,Z3868,Z406,Z406⟩,⟨(R (R Z1222 u8 8) u22 22),Z4702,(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨(R u101 Z1997 101),(R (R Z6852 u52 52) u116 116),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u121 Z2980 121),(R (R Z7763 u52 52) u116 116),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u108 Z609 108),Z4096,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u91 Z1426 91),(R (R Z4827 u8 8) u72 72),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 Z2255 108),Z7039,(R u108 Z2255 108),(R u108 Z2255 108)⟩,Z3268⟩,⟨⟨Z793,(R Z4316 u22 22),Z793,Z793⟩,⟨(R u91 Z1586 91),Z5141,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R (R Z2456 u44 44) u46 46),Z7228,(R (R Z2456 u44 44) u46 46),(R (R Z2456 u44 44) u46 46)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3694,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1027,Z4576,Z1027,Z1027⟩,⟨Z1851,Z5849,Z1851,Z1851⟩,⟨Z2804,Z7558,Z2804,Z2804⟩⟩,⟨⟨Z484,(R (R Z3982 u8 8) u72 72),Z484,Z484⟩,⟨(R Z1250 u72 72),(R (R Z4747 u8 8) u72 72),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R Z2061 u72 72),(R (R Z6899 u55 55) u119 119),(R Z2061 u72 72),(R Z2061 u72 72)⟩,⟨(R u57 Z3118 57),Z7809,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u13 Z676 13),Z4136,(R u13 Z676 13),(R u13 Z676 13)⟩,⟨Z1504,(R (R Z4857 u8 8) u72 72),Z1504,Z1504⟩,⟨(R u108 Z2271 108),Z7090,(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3284⟩,⟨⟨Z822,(R Z4362 u22 22),Z822,Z822⟩,⟨Z1627,Z5177,Z1627,Z1627⟩,⟨(R u110 Z2475 110),(R (R Z7263 u55 55) u119 119),(R u110 Z2475 110),(R u110 Z2475 110)⟩,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3521,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z908 u22 22),Z4450,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1655,Z5341,Z1655,Z1655⟩,⟨(R Z2563 u52 52),(R (R Z7432 u55 55) u119 119),(R Z2563 u52 52),(R Z2563 u52 52)⟩⟩,⟨⟨Z191,Z3776,Z191,Z191⟩,⟨Z1139,Z4622,Z1139,Z1139⟩,⟨(R u101 Z1897 101),Z6753,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u57 Z2924 57),Z7679,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R u91 Z544 91),(R (R Z4028 u8 8) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1358 u89 89),(R (R Z4776 u8 8) u72 72),(R Z1358 u89 89),(R Z1358 u89 89)⟩,⟨(R u108 Z2145 108),Z6958,(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R u110 Z3192 110)⟩,⟨⟨(R u13 Z727 13),Z4218,(R u13 Z727 13),(R u13 Z727 13)⟩,⟨Z1539,(R (R Z4901 u8 8) u72 72),Z1539,Z1539⟩,⟨(R u110 Z2376 110),(R (R Z7148 u52 52) u116 116),(R u110 Z2376 110),(R u110 Z2376 110)⟩,Z3312⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3579,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z934,Z4512,Z934,Z934⟩,⟨(R Z1737 u38 38),(R Z5436 u22 22),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R (R Z2644 u116 116) u123 123),(R (R Z7464 u52 52) u116 116),(R (R Z2644 u116 116) u123 123),(R (R Z2644 u116 116) u123 123)⟩⟩,⟨⟨Z300,Z3833,Z300,Z300⟩,⟨Z1180,Z4660,Z1180,Z1180⟩,⟨(R u101 Z1941 101),Z6826,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u57 Z2952 57),(R (R Z7729 u52 52) u116 116),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z590 u44 44),Z4070,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u27 Z1398 27),(R (R (R Z4804 u8 8) u22 22) u72 72),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R (R Z2195 u44 44) u59 59),(R (R Z7014 u55 55) u119 119),(R (R Z2195 u44 44) u59 59),(R (R Z2195 u44 44) u59 59)⟩,Z3240⟩,⟨⟨(R Z773 u77 77),Z4270,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R u27 Z1558 27),Z5111,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2427,Z7194,Z2427,Z2427⟩,Z3341⟩⟩,⟨⟨⟨Z88,Z3644,Z88,Z88⟩,⟨Z989,Z4550,Z989,Z989⟩,⟨Z1813,Z5588,Z1813,Z1813⟩,⟨Z2781,(R (R Z7520 u55 55) u119 119),Z2781,Z2781⟩⟩,⟨⟨(R u65 Z434 65),Z3876,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1228,Z4714,Z1228,Z1228⟩,⟨Z2017,(R (R Z6859 u52 52) u116 116),Z2017,Z2017⟩,⟨(R (R (R Z3073 u44 44) u52 52) u59 59),(R (R Z7768 u55 55) u119 119),(R (R (R Z3073 u44 44) u52 52) u59 59),(R (R (R Z3073 u44 44) u52 52) u59 59)⟩⟩,⟨⟨(R u13 Z621 13),Z4106,(R u13 Z621 13),(R u13 Z621 13)⟩,⟨(R u91 Z1430 91),(R (R Z4836 u8 8) u72 72),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u108 Z2259 108),Z7048,(R u108 Z2259 108),(R u108 Z2259 108)⟩,Z3272⟩,⟨⟨(R Z801 u8 8),(R Z4323 u22 22),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u91 Z1597 91),Z5155,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u110 (R u108 Z2462 108) 110),Z7238,(R u110 (R u108 Z2462 108) 110),(R u110 (R u108 Z2462 108) 110)⟩,Z3388⟩⟩,⟨⟨⟨Z139,Z3708,Z139,Z139⟩,⟨(R Z1037 u116 116),Z4586,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u108 Z1859 108),Z6721,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2874,(R (R Z7563 u52 52) u116 116),Z2874,Z2874⟩⟩,⟨⟨Z498,(R (R (R Z3990 u8 8) u22 22) u72 72),Z498,Z498⟩,⟨Z1307,(R (R Z4754 u8 8) u72 72),Z1307,Z1307⟩,⟨(R u57 Z2070 57),Z6907,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u121 Z3137 121),(R (R (R (R Z7813 u52 52) u55 55) u116 116) u119 119),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z683,Z4150,Z683,Z683⟩,⟨Z1512,(R (R Z4864 u8 8) u72 72),Z1512,Z1512⟩,⟨(R u108 Z2275 108),Z7108,(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3295⟩,⟨⟨(R Z827 u72 72),Z4390,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1634,Z5182,Z1634,Z1634⟩,⟨(R u108 Z2479 108),Z7284,(R u108 Z2479 108),(R u108 Z2479 108)⟩,Z3463⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28948 ok28948)
