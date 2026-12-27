import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s33783 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 70927023808577) (lf 103365904662576) (lf 57349)) (node (lf 8265006124671624773784) (lf 1026927930309902400) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 139100905906333) (lf 1144050658216755320) (lf 139100905906333) (lf 139100905906333)) (node (lf 9371950412022486253726) (lf 120955406614536) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 7379454317793767399558) (lf 3440943) (lf 8781641067768174051376) (lf 7379454317793767399558)) (node (lf 101716705222821) (lf 1026922979286351930) (lf 101716705222821) (lf 101716705222821)) (node (lf 7822338331541218279556) (lf 1112519959240359948) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9076870067985174806694) (lf 8707601870102859120652) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10671546515) (lf 3342687) (lf 8781650099156684619868) (lf 10671546515)) (node (lf 97318390276241) (lf 8264979100320919928860) (lf 97318390276241) (lf 97318390276241)) (node (lf 6107603027) (lf 12616958003) (lf 6107603027) (lf 6107603027)) (node (lf 7449976881) (lf 122056126218266) (lf 7449976881) (lf 7449976881))) (node (node (lf 10805813389) (lf 126456924602470) (lf 10805813389) (lf 10805813389)) (node (lf 8120639513) (lf 8265096202707324796972) (lf 8120639513) (lf 8120639513)) (node (lf 1794139) (lf 122052099571763) (lf 1794139) (lf 1794139)) (node (lf 13872528070710259515448) (lf 882793493264105504) (lf 13872528070710259515448) (lf 13872528070710259515448)))) (node (node (node (lf 1597603) (lf 3227907) (lf 12617515068) (lf 1597603)) (node (lf 88253503491431971867082756) (lf 1035951072684589152) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12953575583) (lf 12013535351) (lf 12953575583) (lf 12953575583)) (node (lf 15101304993) (lf 8707745983091911983112) (lf 15101304993) (lf 15101304993))) (node (node (lf 918828892453707908) (lf 3506491) (lf 8707854098070271393852) (lf 918828892453707908)) (node (lf 59927477755949) (lf 1008923973939626070) (lf 59927477755949) (lf 59927477755949)) (node (lf 8486466154191170060422) (lf 999897533902471194) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136354744303784) (lf 8117360102938608271372) (lf 136354744303784) (lf 136354744303784))) (node (node (lf 10805780631) (lf 3244397) (lf 10805780631) (lf 10805780631)) (node (lf 1466531) (lf 9298113862040845713436) (lf 1466531) (lf 1466531)) (node (lf 1745107) (lf 16577708126) (lf 1745107) (lf 1745107)) (node (lf 1007667) (lf 8117450182627737239578) (lf 1007667) (lf 1007667))) (node (node (lf 10551960982613777399830) (lf 1035935127148740636) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 105016045559963) (lf 1144024268192858158) (lf 105016045559963) (lf 105016045559963)) (node (lf 16846119067) (lf 1071977669606621276) (lf 16846119067) (lf 16846119067)) (node (lf 17114816731) (lf 990879887542419488) (lf 17114816731) (lf 17114816731)))) (node (node (node (lf 1351813) (lf 3260685) (lf 15972810832) (lf 1351813)) (node (lf 8412490009117514285188) (lf 783712106733486108) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 35738221944865) (lf 1062947927477813256) (lf 35738221944865) (lf 35738221944865)) (node (lf 59930162274341) (lf 8781650052977196253192) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 97316510998665) (lf 3342663) (lf 8781641078763290329156) (lf 97316510998665)) (node (lf 130304812884109) (lf 8265006119719660945432) (lf 130304812884109) (lf 130304812884109)) (node (lf 1679555) (lf 1112496870838009888) (lf 1679555) (lf 1679555)) (node (lf 7315742765) (lf 8781541968785162420236) (lf 7315742765) (lf 7315742765))) (node (node (lf 85232590957989897477251082) (lf 3449251) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 9002857885867424759972) (lf 9371720695450234617886) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430134471) (lf 882808893070671932) (lf 14430134471) (lf 14430134471)) (node (lf 9224480056518695862450) (lf 990876589007536154) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1318945) (lf 1144021519011135528) (lf 1318945) (lf 1318945)) (node (lf 68723570860061) (lf 8265006138411358617658) (lf 68723570860061) (lf 68723570860061)) (node (lf 139103053766813) (lf 8707493781512778776584) (lf 139103053766813) (lf 139103053766813)) (node (lf 139105067180253) (lf 11006902308) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 1630343) (lf 3440927) (lf 882802289357127728) (lf 1630343)) (node (lf 8486285992611741450374) (lf 1134993977180651550) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 869299194036617376) (lf 882803942651101196) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 16443547813) (lf 6051252709085342334988) (lf 16443547813) (lf 16443547813))) (node (node (lf 12147990681) (lf 3359063) (lf 8707863110767084290118) (lf 12147990681)) (node (lf 16040583343) (lf 6862963500321660567580) (lf 16040583343) (lf 16040583343)) (node (lf 1062970472097415308) (lf 1112485875990003748) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1135037413527748780) (lf 1071933685718958092) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 51131384569883) (lf 3309953) (lf 51131384569883) (lf 51131384569883)) (node (lf 1466535) (lf 8486466136592473571368) (lf 1466535) (lf 1466535)) (node (lf 16711868569) (lf 108863664291910) (lf 16711868569) (lf 16711868569)) (node (lf 16980549845) (lf 120957017227296) (lf 16980549845) (lf 16980549845))) (node (node (lf 106113677910173) (lf 878304193998700596) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115557187741) (lf 9371954901322555981888) (lf 106115557187741) (lf 106115557187741)) (node (lf 69825498701855) (lf 8707583853505326350344) (lf 69825498701855) (lf 69825498701855)) (node (lf 115457138711704186634747966) (lf 8781541981979301953572) (lf 115457138711704186634747966) (lf 115457138711704186634747966))))) (node (node (node (node (lf 286739) (lf 8658067577) (lf 120958090969136) (lf 286739)) (node (lf 1335331) (lf 1144021520621748288) (lf 1335331) (lf 1335331)) (node (lf 9298023808194401632412) (lf 9298185950421209350228) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 53332690051105) (lf 7231916385199915925512) (lf 53332690051105) (lf 53332690051105))) (node (node (lf 1155085) (lf 3391797) (lf 8781713125362212110384) (lf 1155085)) (node (lf 12416524453) (lf 1008911879311720512) (lf 12416524453) (lf 12416524453)) (node (lf 1630279) (lf 10335182874) (lf 1630279) (lf 1630279)) (node (lf 16711999689) (lf 103363488743436) (lf 16711999689) (lf 16711999689))) (node (node (lf 14429642887) (lf 3391845) (lf 1071977666184069212) (lf 14429642887)) (node (lf 864788446912544936) (lf 8265006121918684200988) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 14698602707) (lf 13154803780) (lf 14698602707) (lf 14698602707)) (node (lf 8657936465) (lf 7305703371390492999706) (lf 8657936465) (lf 8657936465))) (node (node (lf 121506840682637) (lf 878307490654584856) (lf 121506840682637) (lf 121506840682637)) (node (lf 12953526441) (lf 8412679162496524402732) (lf 12953526441) (lf 12953526441)) (node (lf 6241869851) (lf 129750358917200) (lf 6241869851) (lf 6241869851)) (node (lf 16712114361) (lf 882793496485330976) (lf 16712114361) (lf 16712114361)))) (node (node (node (lf 2483101701) (lf 3547567) (lf 122058944790596) (lf 2483101701)) (node (lf 88255274414894044227608580) (lf 1144037463741677664) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 17114325179) (lf 9127223304) (lf 17114325179) (lf 17114325179)) (node (lf 15504023779) (lf 8781541966586139164680) (lf 15504023779) (lf 15504023779))) (node (node (lf 95668115996806) (lf 3350935) (lf 8117459212916736180292) (lf 95668115996806)) (node (lf 59926403915789) (lf 1144037460319125600) (lf 59926403915789) (lf 59926403915789)) (node (lf 1646791) (lf 1112519960179884058) (lf 1646791) (lf 1646791)) (node (lf 8255283307) (lf 7231970430594467725324) (lf 8255283307) (lf 8255283307))) (node (node (lf 1319065) (lf 3441009) (lf 1319065) (lf 1319065)) (node (lf 93091568025198314593337380) (lf 8412724189696705167388) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16443482325) (lf 15972810803) (lf 16443482325) (lf 16443482325)) (node (lf 2023669) (lf 882790197950447642) (lf 2023669) (lf 2023669))) (node (node (lf 10805829783) (lf 1116999920575774750) (lf 10805829783) (lf 10805829783)) (node (lf 9224227824150620029082) (lf 9371954891426951331886) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332555816989) (lf 1062971569863491678) (lf 53332555816989) (lf 53332555816989)) (node (lf 9372081034554964132026) (lf 8781713116566119088160) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 1543577607) (lf 3375385) (lf 130856648556636) (lf 1543577607)) (node (lf 3154452519) (lf 954848892573876252) (lf 3154452519) (lf 3154452519)) (node (lf 96718788228421268288241696) (lf 135798813884424) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 13134568224772871192612) (lf 1071931486695702536) (lf 13134568224772871192612) (lf 13134568224772871192612))) (node (node (lf 1204243) (lf 3342667) (lf 999906878006476868) (lf 1204243)) (node (lf 1062952877965025420) (lf 7895918118056491204636) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1794255) (lf 1112510064977739808) (lf 1794255) (lf 1794255)) (node (lf 7315693613) (lf 1062926485121794060) (lf 7315693613) (lf 7315693613))) (node (node (lf 120407194837147) (lf 3187075) (lf 120407194837147) (lf 120407194837147)) (node (lf 516147) (lf 1008916278297755678) (lf 516147) (lf 516147)) (node (lf 14430036119) (lf 891820490371940420) (lf 14430036119) (lf 14430036119)) (node (lf 8121131093) (lf 6493992592248802672672) (lf 8121131093) (lf 8121131093))) (node (node (lf 35736342749209) (lf 878307491996762156) (lf 35736342749209) (lf 35736342749209)) (node (lf 33538661785629) (lf 1144024268998164538) (lf 33538661785629) (lf 33538661785629)) (node (lf 139103322218653) (lf 6936669400828223897608) (lf 139103322218653) (lf 139103322218653)) (node (lf 139104664527037) (lf 8191147092427720228900) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 9740061028098481635332) (lf 3244321) (lf 891809488611885104) (lf 9740061028098481635332)) (node (lf 26940786647049) (lf 864785696119324716) (lf 26940786647049) (lf 26940786647049)) (node (lf 581699) (lf 98415686582284) (lf 581699) (lf 581699)) (node (lf 130307497435301) (lf 7231844329804901122060) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 954848893111255172) (lf 3490135) (lf 1071965571556163654) (lf 954848893111255172)) (node (lf 3288719401) (lf 8412490002516081475612) (lf 3288719401) (lf 3288719401)) (node (lf 7449747535) (lf 98417297195044) (lf 7449747535) (lf 7449747535)) (node (lf 7449927727) (lf 720660608143589402) (lf 7449927727) (lf 7449927727))) (node (node (lf 51131384569869) (lf 107213659177000) (lf 51131384569869) (lf 51131384569869)) (node (lf 2023615) (lf 8264952087519248678956) (lf 2023615) (lf 2023615)) (node (lf 16711852233) (lf 1112510067527876678) (lf 16711852233) (lf 16711852233)) (node (lf 16443416757) (lf 10738466848) (lf 16443416757) (lf 16443416757))) (node (node (lf 123708011454623) (lf 1026927929504596020) (lf 123708011454623) (lf 123708011454623)) (node (lf 103916399599773) (lf 1008922878186094676) (lf 103916399599773) (lf 103916399599773)) (node (lf 105785658228184424664121374) (lf 6493992579054663139336) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 140204578824415) (lf 1062939679261327396) (lf 140204578824415) (lf 140204578824415))))) (node (node (node (node (lf 1204357) (lf 8658067521) (lf 11812208688) (lf 1204357)) (node (lf 1017911383462019235) (lf 126457260564582) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 4362592315) (lf 9372063005305799114848) (lf 4362592315) (lf 4362592315)) (node (lf 70925010313297) (lf 8707655911099364409352) (lf 70925010313297) (lf 70925010313297))) (node (node (lf 9887652997285959254020) (lf 3359031) (lf 8707746011679214305340) (lf 9887652997285959254020)) (node (lf 11879653513) (lf 123158725263456) (lf 11879653513) (lf 11879653513)) (node (lf 12027736550504384708614) (lf 891797393312735258) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16711983273) (lf 120955675049996) (lf 16711983273) (lf 16711983273))) (node (node (lf 31338296188937) (lf 3359079) (lf 1071986462277091436) (lf 31338296188937)) (node (lf 864788446778294416) (lf 1008916278163537948) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 1744981) (lf 1466448) (lf 1744981) (lf 1744981)) (node (lf 1657395038999380016) (lf 8707655920994969059354) (lf 1657395038999380016) (lf 1657395038999380016))) (node (node (lf 14832607389) (lf 878294296783290396) (lf 14832607389) (lf 14832607389)) (node (lf 16711622825) (lf 9298167914032467279916) (lf 16711622825) (lf 16711622825)) (node (lf 14967087323) (lf 8590590003) (lf 14967087323) (lf 14967087323)) (node (lf 8389615675) (lf 891800695740088352) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 4630814725) (lf 3178761) (lf 13288210502) (lf 4630814725)) (node (lf 99517413531813) (lf 1117019164512288870) (lf 99517413531813) (lf 99517413531813)) (node (lf 9371810785588751483038) (lf 1112492471180820488) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 15772442787) (lf 1062924286098538504) (lf 15772442787) (lf 15772442787))) (node (node (lf 113261375897734) (lf 3195205) (lf 891820486949388356) (lf 113261375897734)) (node (lf 97318390243469) (lf 1144050654458658936) (lf 97318390243469) (lf 97318390243469)) (node (lf 13490495625) (lf 12013797408) (lf 13490495625) (lf 13490495625)) (node (lf 16040960235) (lf 8781496932788888633356) (lf 16040960235) (lf 16040960235))) (node (node (lf 101715631349897) (lf 3424627) (lf 101715631349897) (lf 101715631349897)) (node (lf 12685090997) (lf 9150611967044938924060) (lf 12685090997) (lf 12685090997)) (node (lf 2007253) (lf 2023552) (lf 2007253) (lf 2007253)) (node (lf 2007219) (lf 891797397205205018) (lf 2007219) (lf 2007219))) (node (node (lf 122608365609119) (lf 878297596123529256) (lf 122608365609119) (lf 122608365609119)) (node (lf 35738222026805) (lf 9150422829054728552500) (lf 35738222026805) (lf 35738222026805)) (node (lf 68725987057693) (lf 129754385612908) (lf 68725987057693) (lf 68725987057693)) (node (lf 70926889492573) (lf 103365099356196) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 4765048839) (lf 3522841) (lf 14899216478) (lf 4765048839)) (node (lf 11745435815) (lf 1116978479159509020) (lf 11745435815) (lf 11745435815)) (node (lf 106115557171377) (lf 1112477078286237708) (lf 106115557171377) (lf 106115557171377)) (node (lf 15369789605) (lf 6936669403027247153164) (lf 15369789605) (lf 15369789605))) (node (node (lf 1269907) (lf 3260753) (lf 990900775847329862) (lf 1269907)) (node (lf 11142328850567662002214) (lf 6346436651858344083484) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1925339) (lf 1071955128343183392) (lf 1925339) (lf 1925339)) (node (lf 139104127639725) (lf 8707854071681992327180) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 981886983818403986) (lf 3416479) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 319511) (lf 8264916056523206393896) (lf 319511) (lf 319511)) (node (lf 14430150857) (lf 1112510067393658948) (lf 14430150857) (lf 14430150857)) (node (lf 8389566517) (lf 8707601881097975398432) (lf 8389566517) (lf 8389566517))) (node (node (lf 53330676293657) (lf 1116999921515298860) (lf 53330676293657) (lf 53330676293657)) (node (lf 95507501207548606221221916) (lf 1008916280579457088) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 9298167940976811344028) (lf 6051252706886319079432) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 1139548161054703804) (lf 7231970443788607258660) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1188972293469052932) (lf 3309861) (lf 8781541988576371720240) (lf 1188972293469052932)) (node (lf 10920724715757726105608) (lf 1008900884195442732) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1859779) (lf 999876089398845452) (lf 1859779) (lf 1859779)) (node (lf 61029808365639) (lf 8707583855704349605900) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 954862087519273092) (lf 3244381) (lf 120954869743696) (lf 954862087519273092)) (node (lf 4362477609) (lf 900815593455075356) (lf 4362477609) (lf 4362477609)) (node (lf 14966972615) (lf 999889283538378788) (lf 14966972615) (lf 14966972615)) (node (lf 140203773452463) (lf 90170288537626) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 103914654638235) (lf 107214867136570) (lf 103914654638235) (lf 103914654638235)) (node (lf 9076653869361316282518) (lf 8412553061706957799468) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 16711950489) (lf 1112518863621029958) (lf 16711950489) (lf 16711950489)) (node (lf 974951) (lf 8191147090228696973344) (lf 974951) (lf 974951))) (node (node (lf 123705863938193) (lf 878307492936286266) (lf 123705863938193) (lf 123705863938193)) (node (lf 106115557138589) (lf 1008923977697722454) (lf 106115557138589) (lf 106115557138589)) (node (lf 140202699612375) (lf 8707601867903835865096) (lf 140202699612375) (lf 140202699612375)) (node (lf 1148555360443678910) (lf 8781641061171104284708) (lf 1148555360443678910) (lf 1148555360443678910))))) (node (node (node (node (lf 1335431) (lf 70926620958785) (lf 120958896275516) (lf 1335431)) (node (lf 29140078370853) (lf 1117009268907638868) (lf 29140078370853) (lf 29140078370853)) (node (lf 4228243487) (lf 135800423866400) (lf 4228243487) (lf 4228243487)) (node (lf 12987084341976450596896) (lf 8707709954294892953608) (lf 12987084341976450596896) (lf 12987084341976450596896))) (node (node (lf 774704907479523460) (lf 3359035) (lf 8707755018878469062716) (lf 774704907479523460)) (node (lf 33538393350181) (lf 139651399680126) (lf 33538393350181) (lf 33538393350181)) (node (lf 127008023044231) (lf 135800021450778) (lf 127008023044231) (lf 127008023044231)) (node (lf 136354878750888) (lf 9396289548) (lf 136354878750888) (lf 136354878750888))) (node (node (lf 1261038684137005064) (lf 3506535) (lf 1261038684137005064) (lf 1261038684137005064)) (node (lf 417827) (lf 1144024266984898588) (lf 417827) (lf 417827)) (node (lf 1531287651155091538) (lf 14765416540) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 958547) (lf 8707709964190497603610) (lf 958547) (lf 958547))) (node (node (lf 52229017165851) (lf 878307490923020316) (lf 52229017165851) (lf 52229017165851)) (node (lf 67624059232283) (lf 9298276000423524368428) (lf 67624059232283) (lf 67624059232283)) (node (lf 14967070931) (lf 999920075568562268) (lf 14967070931) (lf 14967070931)) (node (lf 16980599019) (lf 87969520812064) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 13221568645) (lf 3326217) (lf 13288603718) (lf 13221568645)) (node (lf 125906229502117) (lf 109961364504600) (lf 125906229502117) (lf 125906229502117)) (node (lf 70922862583869) (lf 98415418146824) (lf 70922862583869) (lf 70922862583869)) (node (lf 59930162520101) (lf 8707854069482969071624) (lf 59930162520101) (lf 59930162520101))) (node (node (lf 10805715081) (lf 3342661) (lf 1071964470836330564) (lf 10805715081)) (node (lf 130304007577741) (lf 8264916047727113371672) (lf 130304007577741) (lf 130304007577741)) (node (lf 876623) (lf 792721503333777440) (lf 876623) (lf 876623)) (node (lf 16846282987) (lf 882782501369053196) (lf 16846282987) (lf 16846282987))) (node (node (lf 1269787) (lf 3252619) (lf 1269787) (lf 1269787)) (node (lf 12685058213) (lf 9372080982320913285148) (lf 12685058213) (lf 12685058213)) (node (lf 1761367) (lf 1112510066051481648) (lf 1761367) (lf 1761367)) (node (lf 2056403) (lf 84670985928730) (lf 2056403) (lf 2056403))) (node (node (lf 122608365592731) (lf 1008913530189774888) (lf 122608365592731) (lf 122608365592731)) (node (lf 33539064504349) (lf 1135017069340753972) (lf 33539064504349) (lf 33539064504349)) (node (lf 12839492374438441861148) (lf 76974940848136) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 68726792364093) (lf 120957285662756) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 11208302727) (lf 3391773) (lf 7231970450385677025328) (lf 11208302727)) (node (lf 15503515811) (lf 109961767157790) (lf 15503515811) (lf 15503515811)) (node (lf 7121298999747529801888) (lf 16577036300) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 16443613413) (lf 8191048000041778364428) (lf 16443613413) (lf 16443613413))) (node (node (lf 14161240211) (lf 3424597) (lf 108860241739846) (lf 14161240211)) (node (lf 12819243183) (lf 8264898035527627112476) (lf 12819243183) (lf 12819243183)) (node (lf 13758931085) (lf 135800424497184) (lf 13758931085) (lf 13758931085)) (node (lf 1135037413930598572) (lf 8781650055176219508748) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 33537319477275) (lf 3359103) (lf 33537319477275) (lf 33537319477275)) (node (lf 1515687) (lf 8265006128515753967656) (lf 1515687) (lf 1515687)) (node (lf 16711950551) (lf 1071964475467087940) (lf 16711950551) (lf 16711950551)) (node (lf 16980582645) (lf 103364830920736) (lf 16980582645) (lf 16980582645))) (node (node (lf 10625756967207516225564) (lf 109964250431534) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 95509714816837451367415836) (lf 8265105220901695832128) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1826911) (lf 7305631303900850290696) (lf 1826911) (lf 1826911)) (node (lf 1139544861982818492) (lf 8707745998485074772004) (lf 1139544861982818492) (lf 1139544861982818492)))) (node (node (node (lf 6198790635083801870468) (lf 3522857) (lf 1062946276331094064) (lf 6198790635083801870468)) (node (lf 11342766245) (lf 1144008873016803372) (lf 11342766245) (lf 11342766245)) (node (lf 1459221259480481796) (lf 1062947927746248716) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 15504007367) (lf 6493992581253686394892) (lf 15504007367) (lf 15504007367))) (node (node (lf 5838659603) (lf 3162463) (lf 1071986461069115472) (lf 5838659603)) (node (lf 97318524526737) (lf 8264952078723155656732) (lf 97318524526737) (lf 97318524526737)) (node (lf 1827023) (lf 135800692932644) (lf 1827023) (lf 1827023)) (node (lf 1144045712696787118) (lf 103364428267546) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 14832345243) (lf 116561319952468) (lf 14832345243) (lf 14832345243)) (node (lf 8120639541) (lf 8265006130714777223212) (lf 8120639541) (lf 8120639541)) (node (lf 1117015867253227672) (lf 108860242059334) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 2023655) (lf 8117414157129253093408) (lf 2023655) (lf 2023655))) (node (node (lf 123708011454617) (lf 1144021520219095098) (lf 123708011454617) (lf 123708011454617)) (node (lf 139101174472861) (lf 1144037464077221984) (lf 139101174472861) (lf 139101174472861)) (node (lf 8265145767599913156766) (lf 103363220307976) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 8658083965) (lf 999889285820432420) (lf 8658083965) (lf 8658083965)))))) (node (node (node (node (node (lf 286725) (lf 8658083937) (lf 107763951239216) (lf 286725)) (node (lf 8265006124671624773776) (lf 1035935129564659776) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 7084401006900703232156) (lf 1144052857240010876) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1843297) (lf 129751499767816) (lf 1843297) (lf 1843297))) (node (node (lf 7379454317793767399556) (lf 3457327) (lf 8707863098672456384560) (lf 7379454317793767399556)) (node (lf 97318121808009) (lf 1116994971833925690) (lf 97318121808009) (lf 97318121808009)) (node (lf 8412634141899923931268) (lf 98415686975500) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16711999717) (lf 8781388846397831544844) (lf 16711999717) (lf 16711999717))) (node (node (lf 14429642899) (lf 3490145) (lf 999920072146010204) (lf 14429642899)) (node (lf 106114751766673) (lf 8412553052910864777244) (lf 106114751766673) (lf 106114751766673)) (node (lf 6107619411) (lf 12617932860) (lf 6107619411) (lf 6107619411)) (node (lf 8657952849) (lf 129752707727386) (lf 8657952849) (lf 8657952849))) (node (node (lf 12684894365) (lf 136352529252472) (lf 12684894365) (lf 12684894365)) (node (lf 12953526453) (lf 8412670155297269645356) (lf 12953526453) (lf 12953526453)) (node (lf 6376104027) (lf 122053777408080) (lf 6376104027) (lf 6376104027)) (node (lf 1693419988264583224) (lf 8117450185926272122912) (lf 1693419988264583224) (lf 1693419988264583224)))) (node (node (node (lf 873787397950718084) (lf 3252619) (lf 108864805060676) (lf 873787397950718084)) (node (lf 88255274414894044227608610) (lf 1117015865977405536) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 17114341567) (lf 806221308240166920) (lf 17114341567) (lf 17114341567)) (node (lf 123709958095008) (lf 8781532959386884407304) (lf 123709958095008) (lf 123709958095008))) (node (node (lf 10671497351) (lf 3178813) (lf 8707863105269526151228) (lf 10671497351)) (node (lf 59926672416781) (lf 1144031962760986710) (lf 59926672416781) (lf 59926672416781)) (node (lf 8486466157489704943750) (lf 1062947928685772826) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1925227) (lf 8191147079233580695564) (lf 1925227) (lf 1925227))) (node (node (lf 10268893321) (lf 3309933) (lf 10268893321) (lf 10268893321)) (node (lf 1466515) (lf 8265105201110486532124) (lf 1466515) (lf 1466515)) (node (lf 14832804051) (lf 15838576691) (lf 14832804051) (lf 14832804051)) (node (lf 811091) (lf 8191237158922709663770) (lf 811091) (lf 811091))) (node (node (lf 10805829787) (lf 1116999920441557020) (lf 10805829787) (lf 10805829787)) (node (lf 138001394393243) (lf 8265096203806836424750) (lf 138001394393243) (lf 138001394393243)) (node (lf 9224371956933029675162) (lf 1112519964609069148) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17114816699) (lf 8707863089876363362336) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 1613957) (lf 3293453) (lf 1048656) (lf 1613957)) (node (lf 8412526037914533249156) (lf 837755302262030364) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 70922862567473) (lf 1071931485487259656) (lf 70922862567473) (lf 70922862567473)) (node (lf 64328208785445) (lf 999873892657643528) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 97317584773261) (lf 3162443) (lf 990899678751719492) (lf 97317584773261)) (node (lf 846773498580074636) (lf 1144024266716463128) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1794253) (lf 87966299349024) (lf 1794253) (lf 1794253)) (node (lf 68726792478821) (lf 891789700623810572) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 85232590957988797898440714) (lf 3473785) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 466995) (lf 9371783745845017919518) (lf 466995) (lf 466995)) (node (lf 14430134423) (lf 1112496872717058108) (lf 14430134423) (lf 14430134423)) (node (lf 2007157) (lf 8781650062872800903194) (lf 2007157) (lf 2007157))) (node (node (lf 18144022470681) (lf 878297596391964716) (lf 18144022470681) (lf 18144022470681)) (node (lf 35738221977645) (lf 9150449853951027707962) (lf 35738221977645) (lf 35738221977645)) (node (lf 139103322218709) (lf 8781280757807751200776) (lf 139103322218709) (lf 139103322218709)) (node (lf 139105067180221) (lf 7231916400593078714404) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 13355901063) (lf 3522847) (lf 8117450194722365145136) (lf 13355901063)) (node (lf 1384489) (lf 1144001176435408926) (lf 1384489) (lf 1384489)) (node (lf 869298094524989600) (lf 1112496869495832588) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 15369543845) (lf 87970325725196) (lf 15369543845) (lf 15369543845))) (node (node (lf 12147957893) (lf 3408215) (lf 8781650087062056714310) (lf 12147957893)) (node (lf 1071961176731410598) (lf 900814493943431196) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1695823) (lf 882803944261713956) (lf 1695823) (lf 1695823)) (node (lf 1957999) (lf 87971265249306) (lf 1957999) (lf 1957999))) (node (node (lf 33537319477261) (lf 107212585435160) (lf 33537319477261) (lf 33537319477261)) (node (lf 1466519) (lf 9298167911833444024360) (lf 1466519) (lf 1466519)) (node (lf 15101239497) (lf 108859637760070) (lf 15101239497) (lf 15101239497)) (node (lf 16980549813) (lf 122056528871456) (lf 16980549813) (lf 16980549813))) (node (node (lf 106113677910169) (lf 878307492533633076) (lf 106113677910169) (lf 106113677910169)) (node (lf 139101174472891) (lf 9298276011418640646208) (lf 139101174472891) (lf 139101174472891)) (node (lf 69825364418591) (lf 8781370829800298774536) (lf 69825364418591) (lf 69825364418591)) (node (lf 115457138711704186634616894) (lf 891802894763343908) (lf 115457138711704186634616894) (lf 115457138711704186634616894))))) (node (node (node (node (lf 548883) (lf 70926889590881) (lf 122057602613296) (lf 548883)) (node (lf 11208532131) (lf 117661167542358) (lf 11208532131) (lf 11208532131)) (node (lf 9298010295745849426076) (lf 9298276022413756923988) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 70925010329681) (lf 7305703361494888349704) (lf 70925010329681) (lf 70925010329681))) (node (node (lf 1206980094170578948) (lf 3473717) (lf 1062946277673500720) (lf 1206980094170578948)) (node (lf 11342749833) (lf 1116998270368809024) (lf 11342749833) (lf 11342749833)) (node (lf 12027736550504854511682) (lf 12013748250) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16711999657) (lf 107761535320076) (lf 16711999657) (lf 16711999657))) (node (node (lf 7895918115861830975622) (lf 3424613) (lf 8781713150650979549278) (lf 7895918115861830975622)) (node (lf 797232803100295312) (lf 9150449837458353291292) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14430134419) (lf 16577495108) (lf 14430134419) (lf 14430134419)) (node (lf 8657936433) (lf 792718202181648410) (lf 8657936433) (lf 8657936433))) (node (node (lf 121508719763613) (lf 109964250251288) (lf 121508719763613) (lf 121508719763613)) (node (lf 12953526425) (lf 9371909854331165917228) (lf 12953526425) (lf 12953526425)) (node (lf 6376087635) (lf 135805524607056) (lf 6376087635) (lf 6376087635)) (node (lf 2039993) (lf 891800692518862880) (lf 2039993) (lf 2039993)))) (node (node (node (lf 4630585349) (lf 3358983) (lf 129755526299716) (lf 4630585349)) (node (lf 95119098552483) (lf 1117018065000661092) (lf 95119098552483) (lf 95119098552483)) (node (lf 12819226783) (lf 12013600776) (lf 12819226783) (lf 12819226783)) (node (lf 15772459235) (lf 891787501600555016) (lf 15772459235) (lf 15772459235))) (node (node (lf 113260302041222) (lf 3522881) (lf 8191246189211708604484) (lf 113260302041222)) (node (lf 59927477723149) (lf 1117018061578109028) (lf 59927477723149) (lf 59927477723149)) (node (lf 13490512009) (lf 84670985691162) (lf 13490512009) (lf 13490512009)) (node (lf 7449960547) (lf 7305757406889440149516) (lf 7449960547) (lf 7449960547))) (node (node (lf 12416393353) (lf 3482023) (lf 12416393353) (lf 12416393353)) (node (lf 11363716799950966136882) (lf 9150593952646429409308) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1810645) (lf 15973376110) (lf 1810645) (lf 1810645)) (node (lf 2056437) (lf 891797393983979546) (lf 2056437) (lf 2056437))) (node (node (lf 122606352326807) (lf 1135014319085289502) (lf 122606352326807) (lf 122606352326807)) (node (lf 1126003273486450842) (lf 7084387492795500675124) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 51133398294557) (lf 1071978764487606323) (lf 51133398294557) (lf 51133398294557)) (node (lf 2072701) (lf 1062937481580478496) (lf 2072701) (lf 2072701)))) (node (node (node (lf 2617319431) (lf 3408153) (lf 14764998748) (lf 2617319431)) (node (lf 6912548903) (lf 963856091828633628) (lf 6912548903) (lf 6912548903)) (node (lf 106115691421873) (lf 806229005090111500) (lf 106115691421873) (lf 106115691421873)) (node (lf 13134604257418382180388) (lf 5903651734897633214476) (lf 13134604257418382180388) (lf 13134604257418382180388))) (node (node (lf 5570256915) (lf 3178833) (lf 8781713136357328388164) (lf 5570256915)) (node (lf 1062952877763625100) (lf 8264852999531353325596) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1925327) (lf 1062937480237834272) (lf 1925327) (lf 1925327)) (node (lf 8389500973) (lf 1071933684510752780) (lf 8389500973) (lf 8389500973))) (node (node (lf 837756402579759250) (lf 3219847) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 417831) (lf 1144024267119116318) (lf 417831) (lf 417831)) (node (lf 122609976631447) (lf 107764152664132) (lf 122609976631447) (lf 122609976631447)) (node (lf 8121131061) (lf 7231862355198526914592) (lf 8121131061) (lf 8121131061))) (node (node (lf 53328528793625) (lf 109964250415148) (lf 53328528793625) (lf 53328528793625)) (node (lf 68723570810925) (lf 9371954898024021098554) (lf 68723570810925) (lf 68723570810925)) (node (lf 139103053717661) (lf 7231817306008113594376) (lf 139103053717661) (lf 139103053717661)) (node (lf 139104664395965) (lf 8707655926492527198244) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1188963496369373188) (lf 3277089) (lf 8117459201921619902512) (lf 1188963496369373188)) (node (lf 31338833158153) (lf 109962706681900) (lf 31338833158153) (lf 31338833158153)) (node (lf 1614019) (lf 135799081926668) (lf 1614019) (lf 1614019)) (node (lf 134705543946405) (lf 7305631306099873546252) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 954862087519273106) (lf 3539287) (lf 999920069864292432) (lf 954862087519273106)) (node (lf 4362477615) (lf 9150359765465805717532) (lf 4362477615) (lf 4362477615)) (node (lf 6375989319) (lf 90167940087844) (lf 6375989319) (lf 6375989319)) (node (lf 8523735087) (lf 8117288053041151606810) (lf 8523735087) (lf 8523735087))) (node (node (lf 10478164998020239958042) (lf 107213927612460) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1368215) (lf 9150395803058917769260) (lf 1368215) (lf 1368215)) (node (lf 16711852185) (lf 999907980940656710) (lf 16711852185) (lf 16711852185)) (node (lf 9298276040562678857908) (lf 7231916398394055458848) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 106113677893785) (lf 1116999922052169780) (lf 106113677893785) (lf 106113677893785)) (node (lf 139100906021037) (lf 1026937276695609428) (lf 139100906021037) (lf 139100906021037)) (node (lf 105785658228184424395685918) (lf 6936714436824497684488) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 140204578824383) (lf 1071946878650286116) (lf 140204578824383) (lf 140204578824383))))) (node (node (node (node (lf 1335429) (lf 70926889394241) (lf 107764756545596) (lf 1335429)) (node (lf 1351717) (lf 136352865214584) (lf 1351717) (lf 1351717)) (node (lf 4228341807) (lf 9372081019704308629600) (lf 4228341807) (lf 4228341807)) (node (lf 53332555735073) (lf 8781442887394336833544) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 86321394720901) (lf 3424567) (lf 8781532987974186729532) (lf 86321394720901)) (node (lf 12416524425) (lf 125357748519012) (lf 12416524425) (lf 12416524425)) (node (lf 98531217821735768159698950) (lf 891811142845382682) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15369576617) (lf 122055186694156) (lf 15369576617) (lf 15369576617))) (node (node (lf 1261025489527685128) (lf 3408231) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 1466419) (lf 1026930676673052700) (lf 1466419) (lf 1466419)) (node (lf 51132995625029) (lf 974928) (lf 51132995625029) (lf 51132995625029)) (node (lf 974965) (lf 7231970438291049119770) (lf 974965) (lf 974965))) (node (node (lf 121508719730829) (lf 878296495806578716) (lf 121508719730829) (lf 121508719730829)) (node (lf 9150449853405299277976) (lf 9371954890327439704108) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 14832853203) (lf 12013535312) (lf 14832853203) (lf 14832853203)) (node (lf 8523833451) (lf 990879885126402080) (lf 8523833451) (lf 8523833451)))) (node (node (node (lf 9463472261) (lf 3211529) (lf 120959567364166) (lf 9463472261)) (node (lf 95119098552453) (lf 1135043458626453624) (lf 95119098552453) (lf 95119098552453)) (node (lf 1581121) (lf 882803942382665736) (lf 1581121) (lf 1581121)) (node (lf 8634112179769926238370) (lf 1071931485487497224) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 9731940489) (lf 3227973) (lf 990899676335702084) (lf 9731940489)) (node (lf 130304007577765) (lf 7084252369413516525592) (lf 130304007577765) (lf 130304007577765)) (node (lf 13490495625) (lf 10738393120) (lf 13490495625) (lf 13490495625)) (node (lf 15906726115) (lf 8117450174931155845132) (lf 15906726115) (lf 15906726115))) (node (node (lf 10805780617) (lf 3473779) (lf 10805780617) (lf 10805780617)) (node (lf 12416622757) (lf 9298185919634883772444) (lf 12416622757) (lf 12416622757)) (node (lf 14832804037) (lf 882803945067020336) (lf 14832804037) (lf 14832804037)) (node (lf 2056439) (lf 990876586591518746) (lf 2056439) (lf 2056439))) (node (node (lf 10671579287) (lf 878300894658461736) (lf 10671579287) (lf 10671579287)) (node (lf 35738222026797) (lf 900825490670485556) (lf 35738222026797) (lf 35738222026797)) (node (lf 68725718556701) (lf 135805524770924) (lf 68725718556701) (lf 68725718556701)) (node (lf 70926889492541) (lf 107763145932836) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 9666409167489918369799) (lf 3162395) (lf 130857722298476) (lf 9666409167489918369799)) (node (lf 11342766215) (lf 1134992877669023772) (lf 11342766215) (lf 11342766215)) (node (lf 106115557171361) (lf 806234502648332300) (lf 106115557171361) (lf 106115557171361)) (node (lf 130307497681093) (lf 7305604284502109274124) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 1728659) (lf 3293521) (lf 999907975236288582) (lf 1728659)) (node (lf 11142328850567662002214) (lf 6862945485923151052828) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1053962173398220994) (lf 1071944680231256096) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 139104127590573) (lf 8781641047976964751372) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 981886983952621714) (lf 3441021) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 93696104730989123072213014) (lf 8412490009113151242280) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16711868629) (lf 999906881429028932) (lf 16711868629) (lf 16711868629)) (node (lf 7852564565) (lf 8781388857392947822624) (lf 7852564565) (lf 7852564565))) (node (node (lf 10625612834976808796184) (lf 1135014320024813612) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 95509714830349899919687724) (lf 1117002671636545600) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 9298167940976811278492) (lf 87970057289736) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 1139548161054572732) (lf 7305793448880598712356) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 92919001391241) (lf 3375401) (lf 891809491833110576) (lf 92919001391241)) (node (lf 10920724719606218145800) (lf 1026915282704957484) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1613893) (lf 999897532962947084) (lf 1613893) (lf 1613893)) (node (lf 61029808136231) (lf 8781370831999322030092) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1237015) (lf 3277149) (lf 1062971565098647632) (lf 1237015)) (node (lf 11215908654132681343016) (lf 7895990175650529263644) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 16040714439) (lf 1062939679261089828) (lf 16040714439) (lf 16040714439)) (node (lf 1144045712696983758) (lf 8191093043734633545754) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 121506840682651) (lf 107215269789760) (lf 121506840682651) (lf 121506840682651)) (node (lf 1515577) (lf 9150422824656682041388) (lf 1515577) (lf 1515577)) (node (lf 16711753881) (lf 1071965570347876403) (lf 16711753881) (lf 16711753881)) (node (lf 974935) (lf 8707655924293503942688) (lf 974935) (lf 974935))) (node (node (lf 123708011454621) (lf 109964250529850) (lf 123708011454621) (lf 123708011454621)) (node (lf 139101174472885) (lf 1144031966519083094) (lf 139101174472885) (lf 139101174472885)) (node (lf 140202699612319) (lf 8781388844198808289288) (lf 140202699612319) (lf 140202699612319)) (node (lf 1148555360443547838) (lf 990882086565675044) (lf 1148555360443547838) (lf 1148555360443547838))))) (node (node (node (node (lf 1597575) (lf 8657838145) (lf 122058407919676) (lf 1597575)) (node (lf 55528357437477) (lf 1135023667417153620) (lf 55528357437477) (lf 55528357437477)) (node (lf 8523341871) (lf 2023475) (lf 8523341871) (lf 8523341871)) (node (lf 15101321437) (lf 8781496930589865377800) (lf 15101321437) (lf 15101321437))) (node (node (lf 918820095555379332) (lf 3391803) (lf 8781541995173441486908) (lf 918820095555379332)) (node (lf 26941055082509) (lf 1008922874427998292) (lf 26941055082509) (lf 26941055082509)) (node (lf 8486466157489772093634) (lf 990876586591281178) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 126459139653800) (lf 7231916387398939181068) (lf 126459139653800) (lf 126459139653800))) (node (node (lf 10805780631) (lf 3539303) (lf 10805780631) (lf 10805780631)) (node (lf 417811) (lf 8265096193911231774748) (lf 417811) (lf 417811)) (node (lf 1531287651155091524) (lf 16577691740) (lf 1531287651155091524) (lf 1531287651155091524)) (node (lf 958515) (lf 8781496940485470027802) (lf 958515) (lf 958515))) (node (node (lf 52231030448159) (lf 954870333855924252) (lf 52231030448159) (lf 52231030448159)) (node (lf 11585104751533025091634) (lf 9372062976718496792620) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 16846151899) (lf 1062970470351863900) (lf 16846151899) (lf 16846151899)) (node (lf 16980599003) (lf 8191345248612301635616) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 1155205) (lf 3178765) (lf 14764703824) (lf 1155205)) (node (lf 125906229436549) (lf 711654512695427100) (lf 125906229436549) (lf 125906229436549)) (node (lf 70922862583841) (lf 135798813491208) (lf 70922862583841) (lf 70922862583841)) (node (lf 55531981545509) (lf 8781641045777941495816) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 11879456905) (lf 3162439) (lf 107760730112068) (lf 11879456905)) (node (lf 103915460010125) (lf 9371720692151699734552) (lf 103915460010125) (lf 103915460010125)) (node (lf 876635) (lf 1112485875721568288) (lf 876635) (lf 876635)) (node (lf 1941613) (lf 891789697402585100) (lf 1941613) (lf 1941613))) (node (node (lf 32437673631771) (lf 3375481) (lf 32437673631771) (lf 32437673631771)) (node (lf 134702859460773) (lf 900814494077648926) (lf 134702859460773) (lf 134702859460773)) (node (lf 52232641372183) (lf 1112511165563125808) (lf 52232641372183) (lf 52232641372183)) (node (lf 2056371) (lf 8191345245313766752282) (lf 2056371) (lf 2056371))) (node (node (lf 14966579351) (lf 1026927928699289640) (lf 14966579351) (lf 14966579351)) (node (lf 68723570860085) (lf 1144024268595511348) (lf 68723570860085) (lf 68723570860085)) (node (lf 12839492372788973043740) (lf 6493884492663606050824) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 114852675792889672658419804) (lf 122056797306916) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 13355786375) (lf 3490077) (lf 7305757426680649449520) (lf 13355786375)) (node (lf 11745419399) (lf 963857191340261406) (lf 11745419399) (lf 11745419399)) (node (lf 869299194305118384) (lf 792710503654096908) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15906676933) (lf 8707556834106585333772) (lf 15906676933) (lf 15906676933))) (node (node (lf 12147957907) (lf 3473749) (lf 8191345269503022563398) (lf 12147957907)) (node (lf 131404458762415) (lf 9150341751067296202780) (lf 131404458762415) (lf 131404458762415)) (node (lf 15906611405) (lf 11006271524) (lf 15906611405) (lf 15906611405)) (node (lf 1067481769849749676) (lf 999876091680899084) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 51129505521691) (lf 3383707) (lf 51129505521691) (lf 51129505521691)) (node (lf 1515671) (lf 1144024267790204968) (lf 1515671) (lf 1515671)) (node (lf 15101255833) (lf 1112519962998456388) (lf 15101255833) (lf 15101255833)) (node (lf 16712114405) (lf 107762877497376) (lf 16712114405) (lf 16712114405))) (node (node (lf 10625756967207516225560) (lf 1008913530592428078) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 95509714830349899516968988) (lf 8412724209487914467392) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 53332690034775) (lf 720650712538939400) (lf 53332690034775) (lf 53332690034775)) (node (lf 2089087) (lf 8781532974780047196196) (lf 2089087) (lf 2089087)))) (node (node (node (lf 7379382255801213173892) (lf 3391789) (lf 1071953475720052784) (lf 7379382255801213173892)) (node (lf 97318121824393) (lf 837768496401563700) (lf 97318121824393) (lf 97318121824393)) (node (lf 11953940565910645915652) (lf 1112518859728715788) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040911047) (lf 7231862344203410636812) (lf 16040911047) (lf 16040911047))) (node (node (lf 5838725143) (lf 3211615) (lf 129750962896976) (lf 5838725143)) (node (lf 106114751783081) (lf 9150395794262824747036) (lf 106114751783081) (lf 106114751783081)) (node (lf 1958095) (lf 11811577904) (lf 1958095) (lf 1958095)) (node (lf 1144045712428351662) (lf 107762474844186) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 103914386186381) (lf 117660831580246) (lf 103914386186381) (lf 103914386186381)) (node (lf 8120705081) (lf 9150449846254446313516) (lf 8120705081) (lf 8120705081)) (node (lf 1117010369560772760) (lf 135802974634054) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 2023639) (lf 8191201133424225517600) (lf 2023639) (lf 2023639))) (node (node (lf 123708011454609) (lf 109964250579008) (lf 123708011454609) (lf 123708011454609)) (node (lf 103915996946589) (lf 1135032463845720164) (lf 103915996946589) (lf 103915996946589)) (node (lf 9371954918371161194654) (lf 107761266884616) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 70927023841377) (lf 8781713118765142343716) (lf 70927023841377) (lf 70927023841377)))))) (node (node (node (node (node (lf 155655) (lf 8658083905) (lf 108863462883376) (lf 155655)) (node (lf 8265006124671624741008) (lf 1116999922857476160) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 9298023808194401697964) (lf 8412724220483030745172) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 53332690051153) (lf 130851011411976) (lf 53332690051153) (lf 53332690051153))) (node (node (lf 106507) (lf 3309873) (lf 8781650074967428808752) (lf 106507)) (node (lf 11879653541) (lf 1135009370343440442) (lf 11879653541) (lf 11879653541)) (node (lf 8412670170696942895236) (lf 135799082319884) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15504023753) (lf 738667313292935180) (lf 15504023753) (lf 15504023753))) (node (node (lf 10671546503) (lf 3514795) (lf 8781713149551467921500) (lf 10671546503)) (node (lf 106114751733905) (lf 9150422815860589019164) (lf 106114751733905) (lf 106114751733905)) (node (lf 14430150867) (lf 12617441340) (lf 14430150867) (lf 14430150867)) (node (lf 8657952817) (lf 130852219371546) (lf 8657952817) (lf 8657952817))) (node (node (lf 14832378013) (lf 138551552508028) (lf 14832378013) (lf 14832378013)) (node (lf 12416622761) (lf 9298113870836938735660) (lf 12416622761) (lf 12416622761)) (node (lf 6241869907) (lf 135804584968272) (lf 6241869907) (lf 6241869907)) (node (lf 1693423836756623416) (lf 8707745996286051516448) (lf 1693423836756623416) (lf 1693423836756623416)))) (node (node (node (lf 1089541) (lf 3326211) (lf 13153992772) (lf 1089541)) (node (lf 88255274378863047984037892) (lf 1135030264486920288) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12819325103) (lf 1112466082901360648) (lf 12819325103) (lf 12819325103)) (node (lf 6913040483) (lf 882780302345797640) (lf 6913040483) (lf 6913040483))) (node (node (lf 11745353873) (lf 3277117) (lf 8781713131959281877052) (lf 11745353873)) (node (lf 33538124849165) (lf 1117015862554853472) (lf 33538124849165) (lf 33538124849165)) (node (lf 13490512069) (lf 1071941381091909658) (lf 13490512069) (lf 13490512069)) (node (lf 7449976939) (lf 8707655913298387664908) (lf 7449976939) (lf 7449976939))) (node (node (lf 10805780617) (lf 3285391) (lf 10805780617) (lf 10805780617)) (node (lf 1482805) (lf 9150548916650155622428) (lf 1482805) (lf 1482805)) (node (lf 14295916741) (lf 15839158380) (lf 14295916741) (lf 14295916741)) (node (lf 811059) (lf 8707745992987516633114) (lf 811059) (lf 811059))) (node (node (lf 105014166282395) (lf 1135014318951071772) (lf 105014166282395) (lf 105014166282395)) (node (lf 855787295844221082) (lf 9298113871936450363438) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1810525) (lf 120954869743667) (lf 1810525) (lf 1810525)) (node (lf 16846250171) (lf 8781650066171335786528) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 13221798021) (lf 3326221) (lf 122060555403356) (lf 13221798021)) (node (lf 8412526040113556504708) (lf 864776900026302492) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 70922862567457) (lf 74775381041160) (lf 70922862567457) (lf 70922862567457)) (node (lf 13134604257418382426180) (lf 8781713103371979554824) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 97317584773257) (lf 3195211) (lf 8707863109667572662340) (lf 97317584773257)) (node (lf 1062952877965025444) (lf 9150593950447406153752) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1925325) (lf 98417028759584) (lf 1925325) (lf 1925325)) (node (lf 59930565189677) (lf 990868890010124300) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 85232590957989897410068490) (lf 3506553) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 516153) (lf 8265006123018195828766) (lf 516153) (lf 516153)) (node (lf 14967038151) (lf 1112510066856788028) (lf 14967038151) (lf 14967038151)) (node (lf 8389599349) (lf 1062934183045595162) (lf 8389599349) (lf 8389599349))) (node (node (lf 35736342749213) (lf 878300894926897196) (lf 35736342749213) (lf 35736342749213)) (node (lf 35738221977629) (lf 1008916280176803898) (lf 35738221977629) (lf 35738221977629)) (node (lf 123709890928797) (lf 630578723212591112) (lf 123709890928797) (lf 123709890928797)) (node (lf 139105067049149) (lf 792723699739787300) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 13356032135) (lf 3178785) (lf 8707746005082144538672) (lf 13356032135)) (node (lf 22542605918217) (lf 837761899331797032) (lf 22542605918217) (lf 22542605918217)) (node (lf 1597507) (lf 891811141905858572) (lf 1597507) (lf 1597507)) (node (lf 134706081079493) (lf 6493974566855176880140) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 14295670937) (lf 3424599) (lf 999907977518104646) (lf 14295670937)) (node (lf 1450033) (lf 7822194192156302082076) (lf 1450033) (lf 1450033)) (node (lf 5436465223) (lf 1112496871106445348) (lf 5436465223) (lf 5436465223)) (node (lf 7449960551) (lf 6936696432321592819738) (lf 7449960551) (lf 7449960551))) (node (node (lf 51129505521677) (lf 107212853870620) (lf 51129505521677) (lf 51129505521677)) (node (lf 1564839) (lf 8264925065921484406828) (lf 1564839) (lf 1564839)) (node (lf 16711950549) (lf 135802974240838) (lf 16711950549) (lf 16711950549)) (node (lf 16443547861) (lf 129753110380576) (lf 16443547861) (lf 16443547861))) (node (node (lf 106113677910161) (lf 109964250480692) (lf 106113677910161) (lf 106113677910161)) (node (lf 103916399665325) (lf 9372062987713613070400) (lf 103916399665325) (lf 103916399665325)) (node (lf 105785658228184424664186958) (lf 720650715760164872) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 115457138711701987074490430) (lf 990882084149657636) (lf 115457138711701987074490430) (lf 115457138711701987074490430))))) (node (node (node (node (lf 77978150488493595035746308) (lf 70926889590849) (lf 129754184122416) (lf 77978150488493595035746308)) (node (lf 15235063971) (lf 123158725681248) (lf 15235063971) (lf 15235063971)) (node (lf 9298023808193998979228) (lf 9298185957018279116896) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 53332689952801) (lf 792708306576998408) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 1206988890263601156) (lf 3506485) (lf 7305793462074738245692) (lf 1206988890263601156)) (node (lf 101716705222793) (lf 1135012668878323776) (lf 101716705222793) (lf 101716705222793)) (node (lf 12027664488512300269574) (lf 846761396367941658) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15503794345) (lf 108861046964236) (lf 15503794345) (lf 15503794345))) (node (node (lf 1253401) (lf 3457381) (lf 1062971566440939614) (lf 1253401)) (node (lf 864788446912544912) (lf 9371810766343270563868) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14698569875) (lf 13289021510) (lf 14698569875) (lf 14698569875)) (node (lf 7315529777) (lf 8117360110635189665818) (lf 7315529777) (lf 7315529777))) (node (node (lf 12684861581) (lf 1116999920173121560) (lf 12684861581) (lf 12684861581)) (node (lf 16711688377) (lf 8412724198492798189612) (lf 16711688377) (lf 16711688377)) (node (lf 8255168603) (lf 130849266335795) (lf 8255168603) (lf 8255168603)) (node (lf 2056315) (lf 8117459193125526880288) (lf 2056315) (lf 2056315)))) (node (node (node (lf 2483134469) (lf 3383707) (lf 130855037943876) (lf 2483134469)) (node (lf 99517413499043) (lf 1135032463510175844) (lf 99517413499043) (lf 99517413499043)) (node (lf 17114325167) (lf 16577003528) (lf 17114325167) (lf 17114325167)) (node (lf 15369789603) (lf 990866690986868744) (lf 15369789603) (lf 15369789603))) (node (node (lf 113261375783046) (lf 3547567) (lf 8707755023276515573828) (lf 113261375783046)) (node (lf 11068532865974057410596) (lf 1135032460087623780) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 13490512009) (lf 1112479278651703328) (lf 13490512009) (lf 13490512009)) (node (lf 8255299691) (lf 8117414146134136815628) (lf 8255299691) (lf 8255299691))) (node (node (lf 1253513) (lf 3359091) (lf 1253513) (lf 1253513)) (node (lf 11363716797751741530148) (lf 9298167905236374257692) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 16443416773) (lf 1048627) (lf 16443416773) (lf 16443416773)) (node (lf 2007267) (lf 8117459189826991996954) (lf 2007267) (lf 2007267))) (node (node (lf 12819112095) (lf 1144021518340046878) (lf 12819112095) (lf 12819112095)) (node (lf 1126004372998078618) (lf 900822192135553076) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 68725987057749) (lf 1071978769118249054) (lf 68725987057749) (lf 68725987057749)) (node (lf 70926889607261) (lf 1071944680835235872) (lf 70926889607261) (lf 70926889607261)))) (node (node (node (lf 4764803079) (lf 3473689) (lf 129757271130206) (lf 4764803079)) (node (lf 6912598055) (lf 1008892088102420508) (lf 6912598055) (lf 6912598055)) (node (lf 106115691421857) (lf 1112473779751305228) (lf 106115691421857) (lf 106115691421857)) (node (lf 15906676963) (lf 84671790792716) (lf 15906676963) (lf 15906676963))) (node (node (lf 10109185075051814371347) (lf 3211601) (lf 1062957272789778500) (lf 10109185075051814371347)) (node (lf 8707709976289488437388) (lf 9150296715071022415900) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1794243) (lf 1062937480976498720) (lf 1794243) (lf 1794243)) (node (lf 68726792429613) (lf 76974404534284) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 981871590655615122) (lf 3375485) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 417815) (lf 9371954882630858309662) (lf 417815) (lf 417815)) (node (lf 9076798001593970114710) (lf 135802840023108) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389566565) (lf 738678305187987488) (lf 8389566565) (lf 8389566565))) (node (node (lf 53330676293663) (lf 1008913530458210348) (lf 53330676293663) (lf 53330676293663)) (node (lf 68723570810909) (lf 954873085050912832) (lf 68723570810909) (lf 68723570810909)) (node (lf 9298167940976811344076) (lf 693629114774667272) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 139104127525053) (lf 8781442902787499622436) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1188972292462395396) (lf 3326241) (lf 8191246178216592326704) (lf 1188972292462395396)) (node (lf 31339370061833) (lf 954857688666898476) (lf 31339370061833) (lf 31339370061833)) (node (lf 1630403) (lf 990890333708189708) (lf 1630403) (lf 1630403)) (node (lf 9003074083391570215076) (lf 720652911562194956) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 954862087250788484) (lf 3178845) (lf 1062970465587003472) (lf 954862087250788484)) (node (lf 3288703017) (lf 9297933718055750565916) (lf 3288703017) (lf 3288703017)) (node (lf 7449731143) (lf 135800692539428) (lf 7449731143) (lf 7449731143)) (node (lf 69826438324327) (lf 8707583863400931000346) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 10805813403) (lf 107214061830190) (lf 10805813403) (lf 10805813403)) (node (lf 2023591) (lf 9371756731943835041836) (lf 2023591) (lf 2023591)) (node (lf 16711950537) (lf 999907976914124870) (lf 16711950537) (lf 16711950537)) (node (lf 991351) (lf 792721500716531744) (lf 991351) (lf 991351))) (node (node (lf 123705863938201) (lf 1135014320561684532) (lf 123705863938201) (lf 123705863938201)) (node (lf 139100906021021) (lf 1135023667752697940) (lf 139100906021021) (lf 139100906021021)) (node (lf 140202833862871) (lf 7231862342004387381256) (lf 140202833862871) (lf 140202833862871)) (node (lf 140203773386943) (lf 90168544067620) (lf 140203773386943) (lf 140203773386943))))) (node (node (node (node (lf 1597573) (lf 8658034785) (lf 108864268189756) (lf 1597573)) (node (lf 55528088969251) (lf 138551888470140) (lf 55528088969251) (lf 55528088969251)) (node (lf 4228341791) (lf 9372081032898448162936) (lf 4228341791) (lf 4228341791)) (node (lf 70925010313249) (lf 7231970428395444469768) (lf 70925010313249) (lf 70925010313249))) (node (node (lf 95118293082253) (lf 3473719) (lf 8117459208518689669180) (lf 95118293082253)) (node (lf 6789194545579406164104) (lf 136352864796792) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 127008023060679) (lf 1112497969947000858) (lf 127008023060679) (lf 127008023060679)) (node (lf 16711753897) (lf 129751768203276) (lf 16711753897) (lf 16711753897))) (node (node (lf 1261038684137005078) (lf 3424615) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 434227) (lf 1117002669220626460) (lf 434227) (lf 434227)) (node (lf 64327672045637) (lf 2023504) (lf 64327672045637) (lf 64327672045637)) (node (lf 1007733) (lf 7305757414586021543962) (lf 1007733) (lf 1007733))) (node (node (lf 8117414157133615939724) (lf 878297595318222876) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1531963) (lf 9150611975841031946284) (lf 1531963) (lf 1531963)) (node (lf 16846135515) (lf 8590909520) (lf 16846135515) (lf 16846135515)) (node (lf 8523833403) (lf 999887084515360800) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 1122437) (lf 3227913) (lf 129755660517446) (lf 1122437)) (node (lf 125906229469349) (lf 1144050657881211000) (lf 125906229469349) (lf 125906229469349)) (node (lf 35738356260913) (lf 1112496869227397128) (lf 35738356260913) (lf 35738356260913)) (node (lf 1876069) (lf 74775381278728) (lf 1876069) (lf 1876069))) (node (node (lf 10805715085) (lf 3260741) (lf 999906875724660804) (lf 10805715085)) (node (lf 103915728511117) (lf 8264843990133075312664) (lf 103915728511117) (lf 103915728511117)) (node (lf 1646729) (lf 16577200160) (lf 1646729) (lf 1646729)) (node (lf 16846266603) (lf 8707745985290935238668) (lf 16846266603) (lf 16846266603))) (node (node (lf 12416458905) (lf 3506547) (lf 12416458905) (lf 12416458905)) (node (lf 134702591025317) (lf 9298275991627431346204) (lf 134702591025317) (lf 134702591025317)) (node (lf 16443482325) (lf 1112496871911751728) (lf 16443482325) (lf 16443482325)) (node (lf 2023651) (lf 999883785980477466) (lf 2023651) (lf 2023651))) (node (node (lf 12819095707) (lf 878307491728326696) (lf 12819095707) (lf 12819095707)) (node (lf 68723839311931) (lf 8265006135112823734324) (lf 68723839311931) (lf 68723839311931)) (node (lf 12839492374438441861204) (lf 135805658988654) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 70926889361469) (lf 108862657576996) (lf 70926889361469) (lf 70926889361469)))) (node (node (node (lf 1122439) (lf 3195163) (lf 15838740588) (lf 1122439)) (node (lf 15503532199) (lf 1144000076923781148) (lf 15503532199) (lf 15503532199)) (node (lf 106115557105825) (lf 1112479277309526028) (lf 106115557105825) (lf 106115557105825)) (node (lf 130307497681061) (lf 693631313797922828) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 10403111059) (lf 3342673) (lf 1062958370958999622) (lf 10403111059)) (node (lf 11879702695) (lf 900812294920142876) (lf 11879702695) (lf 11879702695)) (node (lf 14832738501) (lf 87969520574496) (lf 14832738501) (lf 14832738501)) (node (lf 139104127393965) (lf 990868892426141708) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1286173) (lf 3506557) (lf 1286173) (lf 1286173)) (node (lf 1515699) (lf 9297996775047603634216) (lf 1515699) (lf 1515699)) (node (lf 14430150809) (lf 1112511166905303108) (lf 14430150809) (lf 14430150809)) (node (lf 7852564533) (lf 738678308409212960) (lf 7852564533) (lf 7852564533))) (node (node (lf 10625756950164884652056) (lf 1144021519279570988) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 95509714830349899919687708) (lf 8265096213702441074752) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 9298154428528259072156) (lf 6493974564656153624584) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 1139548160517701820) (lf 882795692287361060) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 110511187435657) (lf 3408169) (lf 990888681219424304) (lf 110511187435657)) (node (lf 97318121824421) (lf 1116987275252531244) (lf 97318121824421) (lf 97318121824421)) (node (lf 1459221260487139394) (lf 999876091076919308) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 13208400242012121219110) (lf 720652914783420428) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 2080579607) (lf 3293533) (lf 1071978764487606352) (lf 2080579607)) (node (lf 97318524526761) (lf 9297942725255005323292) (lf 97318524526761) (lf 97318524526761)) (node (lf 1695943) (lf 1062939679999754276) (lf 1695943) (lf 1695943)) (node (lf 1144045712696983726) (lf 8707601877799440515098) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 10537361549) (lf 13422952459) (lf 10537361549) (lf 10537361549)) (node (lf 3825639465) (lf 9371783753541599313964) (lf 3825639465) (lf 3825639465)) (node (lf 1117015867253227720) (lf 1112519963132674118) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 2040055) (lf 8781442900588476366880) (lf 2040055) (lf 2040055))) (node (node (lf 106113677861009) (lf 1116999922454822970) (lf 106113677861009) (lf 106113677861009)) (node (lf 106115557073053) (lf 1026943873765376096) (lf 106115557073053) (lf 106115557073053)) (node (lf 140202699579551) (lf 738665114269679624) (lf 140202699579551) (lf 140202699579551)) (node (lf 1148553160883421374) (lf 8707863092075386617892) (lf 1148553160883421374) (lf 1148553160883421374))))) (node (node (node (node (lf 1335443) (lf 116061638510497148659564608) (lf 129754989428796) (lf 1335443)) (node (lf 55528894308389) (lf 1117010368419266646) (lf 55528894308389) (lf 55528894308389)) (node (lf 12953575611) (lf 135802974158899) (lf 12953575611) (lf 12953575611)) (node (lf 123710025212065) (lf 7305793433487435923464) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 918828891648401540) (lf 3440955) (lf 891816088902877244) (lf 918828891648401540)) (node (lf 59926672416805) (lf 1026937272937513044) (lf 59926672416805) (lf 59926672416805)) (node (lf 7896134315035445444742) (lf 990890334647713818) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1117019166727536808) (lf 7305703363693911605260) (lf 1117019166727536808) (lf 1117019166727536808))) (node (node (lf 10268893321) (lf 3441003) (lf 10268893321) (lf 10268893321)) (node (lf 1482931) (lf 8412670146501176623132) (lf 1482931) (lf 1482931)) (node (lf 14832804051) (lf 14898937907) (lf 14832804051) (lf 14832804051)) (node (lf 1007735) (lf 7305793443383040573466) (lf 1007735) (lf 1007735))) (node (node (lf 86441664369572614550798358) (lf 1008913529384468508) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 94905178124558541550665754) (lf 9372080991117006307372) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14967070875) (lf 1112518865097424988) (lf 14967070875) (lf 14967070875)) (node (lf 16980598971) (lf 8707854082677108604960) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 11074117765) (lf 3195149) (lf 14898937936) (lf 11074117765)) (node (lf 6641602578041397330052) (lf 756690508969213980) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 35738222010401) (lf 990890333439754248) (lf 35738222010401) (lf 35738222010401)) (node (lf 64328745918533) (lf 990866693402886152) (lf 64328745918533) (lf 64328745918533))) (node (node (lf 11879587985) (lf 3211591) (lf 8191345268403510935620) (lf 11879587985)) (node (lf 130304812884133) (lf 8264925054926368129048) (lf 130304812884133) (lf 130304812884133)) (node (lf 12175328519692063621130) (lf 846764694902824992) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 7315742821) (lf 8117459182130410602508) (lf 7315742821) (lf 7315742821))) (node (node (lf 85231410240267290920763402) (lf 3408249) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 16443220149) (lf 7895981169550786134046) (lf 16443220149) (lf 16443220149)) (node (lf 12618104422856248672278) (lf 1071953475719815216) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1859795) (lf 8707854079378573721626) (lf 1859795) (lf 1859795))) (node (node (lf 14966841503) (lf 1116999921246863400) (lf 14966841503) (lf 14966841503)) (node (lf 33539064438813) (lf 9150593965840568942644) (lf 33539064438813) (lf 33539064438813)) (node (lf 12839492374438441811996) (lf 7231754255613330292744) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 114852675792889672658419772) (lf 129753378816036) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 1237127) (lf 3359007) (lf 8707709976285125509168) (lf 1237127)) (node (lf 15503581351) (lf 1008893187614048286) (lf 15503581351) (lf 15503581351)) (node (lf 869299194305118368) (lf 1112485874379390988) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15906676901) (lf 8781343810401557757964) (lf 15906676901) (lf 15906676901))) (node (node (lf 12147990675) (lf 3490133) (lf 8707854103567829532742) (lf 12147990675)) (node (lf 16040468655) (lf 9297915703657241051164) (lf 16040468655) (lf 16040468655)) (node (lf 14832738445) (lf 792723697793630244) (lf 14832738445) (lf 14832738445)) (node (lf 1135037413930401964) (lf 8781713105571002810380) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 33537051025421) (lf 3473791) (lf 33537051025421) (lf 33537051025421)) (node (lf 2023609) (lf 8265096200508301541416) (lf 2023609) (lf 2023609)) (node (lf 16711868617) (lf 107764153057348) (lf 16711868617) (lf 16711868617)) (node (lf 16712114357) (lf 108862389141536) (lf 16712114357) (lf 16712114357))) (node (node (lf 10625756967207516209176) (lf 1116999921649516590) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 106115557187765) (lf 9150593972437638709312) (lf 106115557187765) (lf 106115557187765)) (node (lf 69825498701911) (lf 8117288043145546956808) (lf 69825498701911) (lf 69825498701911)) (node (lf 70927023824959) (lf 882795695508586532) (lf 70927023824959) (lf 70927023824959)))) (node (node (node (lf 7379454313395251101828) (lf 3440941) (lf 8191345257408394657840) (lf 7379454313395251101828)) (node (lf 11879653543) (lf 1008905282241953844) (lf 11879653543) (lf 11879653543)) (node (lf 125908377247941) (lf 1071933684510515212) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040911015) (lf 738667310071709708) (lf 16040911015) (lf 16040911015))) (node (node (lf 10671562903) (lf 3277151) (lf 130850474541136) (lf 10671562903)) (node (lf 106114751783057) (lf 900822190524940316) (lf 106114751783057) (lf 106114751783057)) (node (lf 184724396580942) (lf 12013928496) (lf 184724396580942) (lf 184724396580942)) (node (lf 8657952877) (lf 10335420442) (lf 8657952877) (lf 8657952877))) (node (node (lf 121506572230797) (lf 123158389719136) (lf 121506572230797) (lf 121506572230797)) (node (lf 3825541145) (lf 9371810775139363586092) (lf 3825541145) (lf 3825541145)) (node (lf 1117015867253129368) (lf 120952453726259) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 2039929) (lf 8707709967489032486944) (lf 2039929) (lf 2039929))) (node (node (lf 7084274890716363292816) (lf 963877535526600768) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 139100905971885) (lf 1144039663100477540) (lf 139100905971885) (lf 139100905971885)) (node (lf 9371954918371161129118) (lf 108860778528776) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 70927023841345) (lf 1062939680603734052) (lf 70927023841345) (lf 70927023841345)))))) (node (node (node (node (node (lf 286727) (lf 70927023611969) (lf 11811815472) (lf 286727)) (node (lf 8265006124671490523280) (lf 1135014321366990912) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 9298023808194401697948) (lf 9150593983432754987092) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 70925010329693) (lf 9127854088) (lf 70925010329693) (lf 70925010329693))) (node (node (lf 221195) (lf 3375413) (lf 999895882890199088) (lf 221195)) (node (lf 101716168319113) (lf 109964048859200) (lf 101716168319113) (lf 101716168319113)) (node (lf 8412670172895966150788) (lf 720660606197432346) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15504023721) (lf 96766418878476) (lf 15504023721) (lf 15504023721))) (node (node (lf 14429708439) (lf 3375461) (lf 1062970466929311836) (lf 14429708439)) (node (lf 7084346957107568115856) (lf 900825489059872796) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 14698586323) (lf 16577429564) (lf 14698586323) (lf 14698586323)) (node (lf 7449747505) (lf 7231916395095520575514) (lf 7449747505) (lf 7449747505))) (node (node (lf 103914654638221) (lf 139651064135806) (lf 103914654638221) (lf 103914654638221)) (node (lf 12416622745) (lf 8265105209906579554348) (lf 12416622745) (lf 12416622745)) (node (lf 8255152219) (lf 129749620490291) (lf 8255152219) (lf 8255152219)) (node (lf 2040053) (lf 8781532972581023940640) (lf 2040053) (lf 2040053)))) (node (node (node (lf 872488965) (lf 3514795) (lf 120959433146436) (lf 872488965)) (node (lf 88255274414894044026257412) (lf 1144037459110920203) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12819325087) (lf 1112479277041090568) (lf 12819325087) (lf 12819325087)) (node (lf 7181475939) (lf 8191246156226359771144) (lf 7181475939) (lf 7181475939))) (node (node (lf 13892837521) (lf 3309885) (lf 891820483728162884) (lf 13892837521)) (node (lf 59927477723173) (lf 1135030261064368224) (lf 59927477723173) (lf 59927477723173)) (node (lf 13490512069) (lf 1071955127940530202) (lf 13490512069) (lf 13490512069)) (node (lf 7315742819) (lf 8781442889593360089100) (lf 7315742819) (lf 7315742819))) (node (node (lf 12416458905) (lf 3375473) (lf 12416458905) (lf 12416458905)) (node (lf 11363464596172608782372) (lf 9371909845535072895004) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 14832804037) (lf 16577822828) (lf 14832804037) (lf 14832804037)) (node (lf 111830139851395718072385586) (lf 8781532969282489057306) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 122606352326811) (lf 878307491057238046) (lf 122606352326811) (lf 122606352326811)) (node (lf 1126004373065261234) (lf 9298167915131978907694) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 53332555817045) (lf 135804451029084) (lf 53332555817045) (lf 53332555817045)) (node (lf 16846119099) (lf 999887086797176864) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 1105927) (lf 3522835) (lf 129757136912476) (lf 1105927)) (node (lf 8412526040113757855876) (lf 109961632940060) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 70922862469153) (lf 98415418540040) (lf 70922862469153) (lf 70922862469153)) (node (lf 13134604257418382426148) (lf 1062924287440945160) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 792721505079361672) (lf 3244363) (lf 8781650085962545086532) (lf 792721505079361672)) (node (lf 1062946280693858444) (lf 900806797361922076) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1695939) (lf 990879885126164512) (lf 1695939) (lf 1695939)) (node (lf 8389501029) (lf 999876089399083020) (lf 8389501029) (lf 8389501029))) (node (node (lf 102815008792731) (lf 3539321) (lf 102815008792731) (lf 102815008792731)) (node (lf 466967) (lf 9150449838557864919070) (lf 466967) (lf 466967)) (node (lf 14967038103) (lf 999902483382517820) (lf 14967038103) (lf 14967038103)) (node (lf 8121131109) (lf 90170691190816) (lf 8121131109) (lf 8121131109))) (node (node (lf 53328528793629) (lf 878304193461829676) (lf 53328528793629) (lf 53328528793629)) (node (lf 68723839311925) (lf 1135017069743407162) (lf 68723839311925) (lf 68723839311925)) (node (lf 139103322218701) (lf 84671522357256) (lf 139103322218701) (lf 139103322218701)) (node (lf 139104664527069) (lf 8117360116132747804708) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1122313) (lf 3211553) (lf 8781532981377116962864) (lf 1122313)) (node (lf 26940786663433) (lf 837764098355052588) (lf 26940786663433) (lf 26940786663433)) (node (lf 565315) (lf 1112497969007476748) (lf 565315) (lf 565315)) (node (lf 134706081079461) (lf 6936696424625011425292) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 810733705035399300) (lf 3473751) (lf 1062958372301406278) (lf 810733705035399300)) (node (lf 26941189365801) (lf 8264916049926136627228) (lf 26941189365801) (lf 26941189365801)) (node (lf 6376005711) (lf 891802890870874148) (lf 6376005711) (lf 6376005711)) (node (lf 7449960495) (lf 7231844337501482516506) (lf 7449960495) (lf 7449960495))) (node (node (lf 51131384602653) (lf 107212988088350) (lf 51131384602653) (lf 51131384602653)) (node (lf 1564823) (lf 6862999537914772619308) (lf 1564823) (lf 1564823)) (node (lf 15101239449) (lf 990900781685899334) (lf 15101239449) (lf 15101239449)) (node (lf 16443547829) (lf 130852622024736) (lf 16443547829) (lf 16443547829))) (node (node (lf 123705863954577) (lf 1008913530995081268) (lf 123705863954577) (lf 123705863954577)) (node (lf 139100906021045) (lf 9372081002112122585152) (lf 139100906021045) (lf 139100906021045)) (node (lf 105784551419033653416149022) (lf 90169080578056) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 115457101795695841518534718) (lf 999889283538616356) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 1106053) (lf 8658067553) (lf 130853695766576) (lf 1106053)) (node (lf 15235080355) (lf 125357748936804) (lf 15235080355) (lf 15235080355)) (node (lf 1564735) (lf 9298276029010826690656) (lf 1564735) (lf 1564735)) (node (lf 70925010329633) (lf 8117360100739585015816) (lf 70925010329633) (lf 70925010329633))) (node (node (lf 1206988891270258698) (lf 3522869) (lf 8117450201319434911804) (lf 1206988891270258698)) (node (lf 12416589993) (lf 1144019868133081152) (lf 12416589993) (lf 12416589993)) (node (lf 12027736546106338197510) (lf 882803943590625306) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16711983305) (lf 9395896332) (lf 16711983305) (lf 16711983305))) (node (node (lf 18143619768329) (lf 3539301) (lf 1071978765695696990) (lf 18143619768329)) (node (lf 864788446912512144) (lf 954873082634993692) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 8043744303020015894674) (lf 655411) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8657707057) (lf 8191147086930162090010) (lf 8657707057) (lf 8657707057))) (node (node (lf 14832345229) (lf 1135014318682636312) (lf 14832345229) (lf 14832345229)) (node (lf 12416524441) (lf 9150593961442522431532) (lf 12416524441) (lf 12416524441)) (node (lf 6376087579) (lf 135805658841168) (lf 6376087579) (lf 6376087579)) (node (lf 8389615723) (lf 8707755003485306273824) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 4630618117) (lf 3424519) (lf 13154385988) (lf 4630618117)) (node (lf 125906229436579) (lf 1144039662764933220) (lf 125906229436579) (lf 125906229436579)) (node (lf 17114325151) (lf 1112485874110955528) (lf 17114325151) (lf 17114325151)) (node (lf 15504007331) (lf 999873890375827464) (lf 15504007331) (lf 15504007331))) (node (node (lf 113261375897744) (lf 3178821) (lf 8781541999571487998020) (lf 113261375897744)) (node (lf 103915728511141) (lf 1135043455203901560) (lf 103915728511141) (lf 103915728511141)) (node (lf 1646789) (lf 10737836064) (lf 1646789) (lf 1646789)) (node (lf 13355992209000642732130) (lf 8707709956493916209164) (lf 13355992209000642732130) (lf 13355992209000642732130))) (node (node (lf 1515673) (lf 3391859) (lf 1515673) (lf 1515673)) (node (lf 103916265447589) (lf 9371954881531346681884) (lf 103916265447589) (lf 103916265447589)) (node (lf 1745093) (lf 1466496) (lf 1745093) (lf 1745093)) (node (lf 2007251) (lf 8707755000186771390490) (lf 2007251) (lf 2007251))) (node (node (lf 14966595743) (lf 878296496611885096) (lf 14966595743) (lf 14966595743)) (node (lf 1548349) (lf 8264979113515059462196) (lf 1548349) (lf 1548349)) (node (lf 53332555767837) (lf 122057804218462) (lf 53332555767837) (lf 53332555767837)) (node (lf 68727731888189) (lf 96768029491236) (lf 68727731888189) (lf 68727731888189)))) (node (node (node (lf 4764917767) (lf 3490073) (lf 130856782774366) (lf 4764917767)) (node (lf 11342766243) (lf 1026906486611935260) (lf 11342766243) (lf 11342766243)) (node (lf 106115691323553) (lf 806232303625043980) (lf 106115691323553) (lf 106115691323553)) (node (lf 15369789637) (lf 6493947545257412608012) (lf 15369789637) (lf 15369789637))) (node (node (lf 1237139) (lf 3244369) (lf 1071964472044535876) (lf 1237139)) (node (lf 1433647) (lf 9371657643955939688476) (lf 1433647) (lf 1433647)) (node (lf 1925315) (lf 1071944679626792992) (lf 1925315) (lf 1925315)) (node (lf 13429788191944845590572) (lf 8191345237617185357836) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 981886983952629915) (lf 3391869) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 516119) (lf 9372080983420424912926) (lf 516119) (lf 516119)) (node (lf 15101255893) (lf 990899682174271556) (lf 15101255893) (lf 15101255893)) (node (lf 8389566549) (lf 8117306070738196004896) (lf 8389566549) (lf 8389566549))) (node (node (lf 53328528777241) (lf 1026927928967725100) (lf 53328528777241) (lf 53328528777241)) (node (lf 68723570745373) (lf 963880284305670208) (lf 68723570745373) (lf 68723570745373)) (node (lf 8265136760400524181660) (lf 8781343808202534502408) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 1139548161054703836) (lf 792723702961012772) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1188972293469052934) (lf 3227941) (lf 8707755012281399296048) (lf 1188972293469052934)) (node (lf 10920724719606218145828) (lf 963864887921655852) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1728707) (lf 1112510063635562508) (lf 1728707) (lf 1728707)) (node (lf 1892455) (lf 8117288045344570212364) (lf 1892455) (lf 1892455))) (node (node (lf 954862087519223940) (lf 3195229) (lf 1071977664975962192) (lf 954862087519223940)) (node (lf 4362477613) (lf 9371720694350722990108) (lf 4362477613) (lf 4362477613)) (node (lf 7449862223) (lf 1112510065246175268) (lf 7449862223) (lf 7449862223)) (node (lf 69826438291503) (lf 720660611364814874) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 88521223397517) (lf 107214464483380) (lf 88521223397517) (lf 88521223397517)) (node (lf 2023575) (lf 8264979109117012951084) (lf 2023575) (lf 2023575)) (node (lf 15101141145) (lf 1062958375723958342) (lf 15101141145) (lf 15101141145)) (node (lf 1040503) (lf 8117360113933724549152) (lf 1040503) (lf 1040503))) (node (node (lf 106113677893777) (lf 1144021519816441908) (lf 106113677893777) (lf 106113677893777)) (node (lf 106115557138605) (lf 1144030867007455316) (lf 106115557138605) (lf 106115557138605)) (node (lf 140202833862815) (lf 8117306057544056471560) (lf 140202833862815) (lf 140202833862815)) (node (lf 1148555360443678942) (lf 8707854084876131860516) (lf 1148555360443678942) (lf 1148555360443678942))))) (node (node (node (node (lf 1204359) (lf 8658034753) (lf 12617121852) (lf 1204359)) (node (lf 55528357404707) (lf 139651400097918) (lf 55528357404707) (lf 55528357404707)) (node (lf 8523341883) (lf 135800021213210) (lf 8523341883) (lf 8523341883)) (node (lf 70925010214945) (lf 7305757404690416893960) (lf 70925010214945) (lf 70925010214945))) (node (node (lf 112711552966797) (lf 3522871) (lf 8191246184813662093372) (lf 112711552966797)) (node (lf 1417261) (lf 138551888052348) (lf 1417261) (lf 1417261)) (node (lf 127007083520135) (lf 84667764465690) (lf 127007083520135) (lf 127007083520135)) (node (lf 136354878750920) (lf 130851279847436) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 1261038683667218440) (lf 3457383) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 483379) (lf 1135017067730141212) (lf 483379) (lf 483379)) (node (lf 1531274456545771588) (lf 14764703795) (lf 1531274456545771588) (lf 1531274456545771588)) (node (lf 958563) (lf 8117414153830718210074) (lf 958563) (lf 958563))) (node (node (lf 1302559) (lf 878300893853155356) (lf 1302559) (lf 1302559)) (node (lf 67624193466427) (lf 9298185928430976794668) (lf 67624193466427) (lf 67624193466427)) (node (lf 14832853147) (lf 16576938064) (lf 14832853147) (lf 14832853147)) (node (lf 17114833147) (lf 1062937480238071840) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 11074084997) (lf 3260681) (lf 130855172161606) (lf 11074084997)) (node (lf 99517413499013) (lf 1144052856904466556) (lf 99517413499013) (lf 99517413499013)) (node (lf 35738356260897) (lf 891811141637423112) (lf 35738356260897) (lf 35738356260897)) (node (lf 59930162520133) (lf 8191345235418162102280) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 11879456909) (lf 3293509) (lf 1062957271447371844) (lf 11879456909)) (node (lf 130304812916909) (lf 8264898033328603856920) (lf 130304812916909) (lf 130304812916909)) (node (lf 745551) (lf 792721498770374688) (lf 745551) (lf 745551)) (node (lf 16040943843) (lf 8781532961585907662860) (lf 16040943843) (lf 16040943843))) (node (node (lf 12416393353) (lf 3539315) (lf 12416393353) (lf 12416393353)) (node (lf 16443187381) (lf 9372062967922403770396) (lf 16443187381) (lf 16443187381)) (node (lf 16443416773) (lf 135801497845808) (lf 16443416773) (lf 16443416773)) (node (lf 2056419) (lf 1071941381092147226) (lf 2056419) (lf 2056419))) (node (node (lf 14966579355) (lf 109964250382376) (lf 14966579355) (lf 14966579355)) (node (lf 33539064504365) (lf 9150449850652492824628) (lf 33539064504365) (lf 33539064504365)) (node (lf 12839366271999406669852) (lf 6051162634893771505672) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 68727329366109) (lf 11006509092) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 10134560903) (lf 3293467) (lf 15972958318) (lf 10134560903)) (node (lf 11745419427) (lf 774706006990356510) (lf 11745419427) (lf 11745419427)) (node (lf 106115288670369) (lf 12013633548) (lf 106115288670369) (lf 106115288670369)) (node (lf 125909316706469) (lf 8117261023746805940236) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 14161207443) (lf 3391829) (lf 1071965570347958342) (lf 14161207443)) (node (lf 131403519221927) (lf 7822176177757792567324) (lf 131403519221927) (lf 131403519221927)) (node (lf 15906480325) (lf 87969521131552) (lf 15906480325) (lf 15906480325)) (node (lf 1135037413930598604) (lf 8707863078881247084556) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 18143888236557) (lf 3539325) (lf 18143888236557) (lf 18143888236557)) (node (lf 1564857) (lf 900825489865179176) (lf 1564857) (lf 1564857)) (node (lf 15101255881) (lf 1062957276212330564) (lf 15101255881) (lf 15101255881)) (node (lf 7852433461) (lf 96767761055776) (lf 7852433461) (lf 7852433461))) (node (node (lf 87046201075363972919820312) (lf 878307492130979886) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 95509714830349899919622172) (lf 8412670166292385923136) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 9298167940976408625308) (lf 6936696422425988169736) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 9335178535360133824700) (lf 8117450188125295378468) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 110512261177481) (lf 3457321) (lf 999895880608383024) (lf 110512261177481)) (node (lf 92919941079177) (lf 1135001673762045996) (lf 92919941079177) (lf 92919941079177)) (node (lf 1459212463387459588) (lf 1112511163147206668) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 16040911075) (lf 90169349013516) (lf 16040911075) (lf 16040911075))) (node (node (lf 5838675991) (lf 3342685) (lf 122054381387856) (lf 5838675991)) (node (lf 106114751783085) (lf 900818891990007836) (lf 106114751783085) (lf 106114751783085)) (node (lf 16040845519) (lf 98417297588260) (lf 16040845519) (lf 16040845519)) (node (lf 1076488969238724782) (lf 96767358402586) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 12684861595) (lf 13423370384) (lf 12684861595) (lf 12684861595)) (node (lf 3825639449) (lf 900825490133614636) (lf 3825639449) (lf 3825639449)) (node (lf 1008923978503880856) (lf 108863664685126) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 2089207) (lf 7305757417884556427296) (lf 2089207) (lf 2089207))) (node (node (lf 123705863905425) (lf 1135014320964337722) (lf 123705863905425) (lf 123705863905425)) (node (lf 139101174472877) (lf 1135030264822464608) (lf 139101174472877) (lf 139101174472877)) (node (lf 9371954918371161194702) (lf 96766150443016) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 70927023841401) (lf 8781650068370359042084) (lf 70927023841401) (lf 70927023841401))))) (node (node (node (node (lf 1597587) (lf 3162371) (lf 130854501072956) (lf 1597587)) (node (lf 55528894341157) (lf 1144031966183538774) (lf 55528894341157) (lf 55528894341157)) (node (lf 12953575599) (lf 135804450734131) (lf 12953575599) (lf 12953575599)) (node (lf 15101321377) (lf 8117450172732132589576) (lf 15101321377) (lf 15101321377))) (node (node (lf 918828892453732493) (lf 3473723) (lf 8191345264005464424508) (lf 918828892453732493)) (node (lf 33538393350157) (lf 1135023663994601556) (lf 33538393350157) (lf 33538393350157)) (node (lf 8486430125394151096454) (lf 999883785980239898) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136354878521512) (lf 792710505600253964) (lf 136354878521512) (lf 136354878521512))) (node (node (lf 1253527) (lf 3178861) (lf 1253527) (lf 1253527)) (node (lf 1532083) (lf 9150539909450900865052) (lf 1532083) (lf 1532083)) (node (lf 14295916741) (lf 14899634270) (lf 14295916741) (lf 14295916741)) (node (lf 1007699) (lf 882790194729222170) (lf 1007699) (lf 1007699))) (node (node (lf 10551960982613844549654) (lf 1026927927893983260) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 11585104751532957909018) (lf 8265006131814288850990) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 14698569883) (lf 1071977664975962163) (lf 14698569883) (lf 14698569883)) (node (lf 17114816747) (lf 8781641058972081029152) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 13221601413) (lf 3244301) (lf 15838576720) (lf 13221601413)) (node (lf 8412526040113757855906) (lf 774704907478728732) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 70922862567481) (lf 999897532694511624) (lf 70922862567481) (lf 70922862567481)) (node (lf 64328745918501) (lf 8707863076682223829000) (lf 64328745918501) (lf 64328745918501))) (node (node (lf 88520417976457) (lf 3227975) (lf 8707854102468317904964) (lf 88520417976457)) (node (lf 130303739076749) (lf 8264952076524132401176) (lf 130303739076749) (lf 130303739076749)) (node (lf 1695949) (lf 1112492472791433248) (lf 1695949) (lf 1695949)) (node (lf 8389501035) (lf 8707754992490189996044) (lf 8389501035) (lf 8389501035))) (node (node (lf 85232590831888008332066826) (lf 3424633) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 16443154597) (lf 8264916051025648255006) (lf 16443154597) (lf 16443154597)) (node (lf 14967038163) (lf 98418102894640) (lf 14967038163) (lf 14967038163)) (node (lf 1859763) (lf 8781641055673546145818) (lf 1859763) (lf 1859763))) (node (node (lf 8191210140627843104918) (lf 1135014319756378152) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 68723570860077) (lf 9371954894725486215220) (lf 68723570860077) (lf 68723570860077)) (node (lf 139103322218715) (lf 8190984947447971807240) (lf 139103322218715) (lf 139103322218715)) (node (lf 114852675792889672658288700) (lf 130852890460196) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1368199) (lf 3408159) (lf 7305793455477668479024) (lf 1368199)) (node (lf 15503515783) (lf 1116979578671136798) (lf 15503515783) (lf 15503515783)) (node (lf 869299194305052832) (lf 1112492471449255948) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 16443547845) (lf 693631317019148300) (lf 16443547845) (lf 16443547845))) (node (node (lf 14295474323) (lf 3539285) (lf 990900778263347270) (lf 14295474323)) (node (lf 16040452263) (lf 6420241642551826022428) (lf 16040452263) (lf 16040452263)) (node (lf 15906480269) (lf 792723702357032996) (lf 15906480269) (lf 15906480269)) (node (lf 9298226494919463764140) (lf 1062926486464200716) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 51129237069837) (lf 3506559) (lf 51129237069837) (lf 51129237069837)) (node (lf 1564851) (lf 9298113868637915480104) (lf 1564851) (lf 1564851)) (node (lf 14430052505) (lf 135802840416324) (lf 14430052505) (lf 14430052505)) (node (lf 16980549861) (lf 10738073632) (lf 16980549861) (lf 16980549861))) (node (node (lf 88521357631633) (lf 1135014320159031342) (lf 88521357631633) (lf 88521357631633)) (node (lf 106115557187757) (lf 9298167925027583557696) (lf 106115557187757) (lf 106115557187757)) (node (lf 53332690001951) (lf 8191075019440519381000) (lf 53332690001951) (lf 53332690001951)) (node (lf 70927023726687) (lf 8191246171619522560036) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 7379454317793297612932) (lf 3408175) (lf 8707854091473201627184) (lf 7379454317793297612932)) (node (lf 11342766217) (lf 1008908580776837178) (lf 11342766217) (lf 11342766217)) (node (lf 8412670172896167502018) (lf 1071955127001006092) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15503777959) (lf 8117306059743079727116) (lf 15503777959) (lf 15503777959))) (node (node (lf 10268893319) (lf 3318163) (lf 8707863122861712195676) (lf 10268893319)) (node (lf 106114751766697) (lf 7822257242551085383708) (lf 106114751766697) (lf 106114751766697)) (node (lf 5839167571) (lf 16577331248) (lf 5839167571) (lf 5839167571)) (node (lf 7449976913) (lf 120956614574106) (lf 7449976913) (lf 7449976913))) (node (node (lf 121508719730843) (lf 125357412974692) (lf 121508719730843) (lf 121508719730843)) (node (lf 8120639529) (lf 1144024268058640428) (lf 8120639529) (lf 8120639529)) (node (lf 1117015867118911640) (lf 135804450734160) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 1693423836756623476) (lf 7305793446681575456800) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 8264866511433774596240) (lf 1008913531800387648) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 139100905971869) (lf 1144040762612105318) (lf 139100905971869) (lf 139100905971869)) (node (lf 9371954918370892693662) (lf 9127460872) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 8658083961) (lf 1071946879858491428) (lf 8658083961) (lf 8658083961)))))))
set_option maxRecDepth 524288 in
private def p33783 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12d403d4ee985260dc2736ce6d02c6491a736ce6d02ba3ba244bc353115a225a42ac94b10a949d693a816102ce3ba293acf9302b23cca939c01d01d9463649f877e91df463447752718d421a7c3148680a4df1a642ae869a9d5b3ab427290430e1640fa8dec7590fa13de601b828b048d3ab675690d50e1e439a756c70b0e1a4362733c46b09aa12cc01c91bc9ca33b947338e5102b63ab2772cee502ae059478b4ee59ef2057c772526d85463a22935c833107b252c41e526988de134a933c46b008a120a479c8f3124a22d2932d2651d9e058472c526582ba05a479d52638346484a930c7a107c9497e21682e29dd7015401a807887530c7c21383a89c97392c0b1815902ce395a725ceeb02d205847254eeb9cde0574775525d812a25ca92dc4b70f6a496630a85b8a4af0c7c1d4525586b20b8a929c663048549460c0812903fd24564a08914a49f14143a051b98c3646e2497c92f0e4d493601d817524970344077524980320902923c1591ca90b2691188cc80e314442ea406f85922de2000c071000201ba922c84110d60772429c853129222ba472c94111c9490e12882e2874f0c7c1d3524180aa02cc05651df8b22477a91fc055006602cc03e486d915221b291ec6b90d6e1d0291dc44103b148e6121923786660dc291ac92d21ae13bc869492d89d2139c87148d7925a235a919c01f09a548c608680e8a45f1fb42fe522d8f3a0e9a915c4d3245311c43a052278c0e16e2912c33301d9229649288a4908b22a4422486b924a21aa911c94b11dd488605a920b001e02aa90fc5910bf9487605780b124370154063521980aa02cc055521782ce16e290ac46b09b200fc3318482a42703443ec521180aa02e4055520f81a248362ce814ca417137405a818901354826013808ca40f1dec3bb8600a40b1dec3bb85f68f131e243a05203804e01b28bdd17b01d1223e447819ea40300e403f51ff825214bc0744307855e0c1a8fec52f01a2010c07451fb898247e61918321004547de1348220a3eb19ec253849e910b23fc44251f3835e17e28f8c8d511ee13f425b85b6a36f00bc8db51ef852604ac03f51ed808613548de51eb835206b41b851e98496444a491c8ff1245479e26c80a08bff011424245fb8bfe13242fd5183899613442fc47f38eee10a48c143e58eee1fca1d2c3eb0f3a1f421a0c31f07ca0d041d28041045a034401151e5807212c424251cf863e473a8f1ce6502be3dba8f0c52b0ba9477e30e85d2a3bb19f413048c9919212f28edc8b11199476601791d7811a475627e91d3908a22a446a51d18c42174a8e7c427074947361c6842308b5472e046883f00da20d649c8834a393156c300439d862e04ec1ce51c7862e0e724acc95b12b147161b38460a38707cc22f51c183de117a8dfc957011922c64a588b0a37b149c24051bba24e20ea8dbd1b7011546e629585cea36f11dc4abc845115222e2455c8ab115a255a44cc95b11311e163b68784a2b70f9c8ad51b58c9a1d028c8d191065546168c2832aa3671c3c385870521f146c6099807aa35f15142fc51ad8a3a1d028d5c12901cd468639c87d2a29710b437b48e18eda1d24892878323422382447c35322962182414c829111d0cae18a832aa3531ddc3cb87eea34f146449e91a592a2235a8d1c6010c45465e0e19196a343256c49d4877925621da8cfce631d22056c726493f928224fa8cec7970fa1466e43b892b128546663288240a32f04ec77151959e8e3d941548e62a3270dfc3b683150e9608643c183292323222449e518f8a5603ba8c6c94b10cd462e3b187d2a3131e5c3e9518788461182473c8e7122f24ac48b5185a30a0452496c951109520b6416892d0e4d4616425888992a222228c1c7a30fe52246416889106a524464ad8910a3031cec1b8517f90ee24ac426517d8cfa0dc28bdc3f101d945e62b280e8a2ef1ddc21687f30fea1cec16b8370909f1e5c3e782b70fa5209e413884ea2eb3ed41549034a2e70c741a05171825a01fa8b7cfaf201a0aa4743516d88261e441cdc317073545ae488895b109145a610d826ea2cf24444ad8872a2cb21cc8b1c95b11c145863cb87f0a2bf18840948185040d457610582608fb3165c0a647d58fb21cac3ea515b863e1e741d54463863e0e9222fc46306ae117a8acc5330b9d455e21187f2a2ab06048a9c03b013545462a2849ca29f0afc26f803d0139248649088b3927222ca8a6c36508b5447626e803b031e026a440c03f22390b4e16983531102452e4a08892893f11b424f495d807e136404e47e58562027220dc76f08361f94169895d110724ac44151498646040412a5147815602b403e807b020e10ac1c782549047023441f8823116611e28a2c84122872494479514188ce190423c513f88ce19040188478a27b1d7c3a0513b8d62134a89cc8b710e323fc43851378f361f4a89ac5990e8144ce2ce84d290df00b4437808d810a0232898c031225f09a4026806ca25b0e2c230512b8a7a1c9c4718951125d22ee4a488baa25310bc3cb9122a24f2524429486f844a20fc49c886e92072414481512589fe14f2891c7770bde1fca12ac77904aa0dc2890c7530d92445a88fc4fb0161447626c8482a2371ddc378825d0d014466374824d05a1445e3128646859b02541665115851e09f41b851138c4a19d23bfc76d0efd) (ReplayFast.packedGroup 6 0x4694471536789ae4b2a9b2c75d0f1645ca9b1c04326c3135c9afc52f09014d7600c8242a6b704bc08f8370a53f11b494f5171806a45c29acc17922254d5e0328370a6ab03449a9c0350a5604b4074535188e24c3a9a7c53f0a1d4d3626d87c70a6a17529a5c6b122654d262cb9347a4b603449a2c5d502a24d0e213890aa6834c743a0533fa662022a4a5c4f3129502fe01980bf01354cf626f82bf007a028294fc6b1253d4cee26f80c30572027a250c67f09414ce614d808ca58700dc961476981ce1da40745337835e13e49085335817213ec93d91eb242148b627d922ca6670234998c95708f14cbe35a932d8d661d02995c7ab0b694ca693b87410d6a134a993c4fb26331ac432e9318a64b18d423c5323908e23ea990c46b09ae134a98fc26300d9499e26b9266a63b034c287531b803a0902933c66924cd4c0614d826901e34c0493e40eb81e200440755319a36e4c3a98bd20924d6480a984c4db0cce195498453158b3e1d02989c0bd228e0b7493d81ad035247ac88a8457061d4c46312824b0cea1d4c48988f90c8d4c3e26d86d724d31f1c3e0927724d21d02955c1a325554c36337848ea617136c32c864d261349dc2e985cf0f8246b2983c42512154bf697e808aa60b1ac415986daa6070a6c8989301a4d6482297fc8b1106a4b469689208a3ff010c8ff52fd907e20d403552fb89f64862357c78f112a1aba97cc0b900aa12cc8d852f78cb612bc44052f58f561b5a979c5790d1215da978c79b0e81077e05681df016146d632c91b4a5df12a449652ed8c8e243444952eb897e132c36d4353922e0d4a974c0430cb64b92973c0ab00ba0dc2972c4af09054b8e35886daa5c313e42fe52dfa58e4b7635a86b325b7147c2968740a5b316240a152d78b0616da96ac8b925a7211404552d1805e49f410d8478a59f197412052cd8cba1b6a965c0390a5e4ada964c7610fa54b1e26b865b0db54b1601e82b101314b0e145807887531e9c1d452c186e20406080810500454afe33d8696a57b242c8e852bb8e7a19b295cc67b093544ce27b9132a56f12c424052b58a8a126a959d2a108f14ac647685b6a55f136401f809aa36f08348db52ad9212244a955c16d24b54aa630f85f8a54f0b641d352958416008a946c043090d498e33e86f68cd705b488946578cae19ac3a0400ba24e162409f800b105d496e068814ca46b009c045522f89aa010c94a522d817a0b7405651f5a22a0c3a8f7c2dd015d47a608d812706e146de32891518cee18ca8a3c0bd05ba13ec057512589ea0184058511381a203a24b0c28b00fd256e3d18429074d254600e80e6929f12a424f494b8cf6127a146c061115909ee13d828d06e1252627a80610155250602a9146927302148db4823805e208a49bc467251924d60b3925a926700d48f7493189ee48ba497c77123d124b6278915092571dc488946758ee219d223bc46708ed11ee233847a88eb119c23a447988ce11e21cfc317073d14f63b9853c8f031dcc892476d8eda1e023c1c76d0f051f8e3b787e28fcf1dbc3f347e18ede1f82249c469092505160438144827b021c09e4143810e050a0a0c0870281122e234848a892311a4248448f88d2123a09fc087027d0c9e18a832686530c54194432d862a0cb2246c4690919022e042808a811f02140474091810a024248ec16d24c5242e18f922c920b48d4272892c915b13cc8fa40cd915a033243cc8ad10f1218e456886290a322b4428489592822252415c941105520964a0882491b3250448548a992822362006c8a90019211e4a5884691d3241447448dd920a237242dc90510b52436495890c9213254449748ff92a2253a47cc9511211226e4a8889a90f7254443d485992a22162029c95b00a521764ad885c918f23fc4b048a791fe229a410c939104122fe49c88be905f2524417481f9292207a462c94911f11c9e49b8726918724d4393489592621c9a449c9330e4d1abe48e86ae897b231c25e4847918a12f2417c8c309790d4e44a83529057224c1a940cd908e0332029c82b00a520964178052801b209400648219042003240fc81f00194a960b7809b098605328f2c46b23c945863bb91608bff11ac2ff51578eee455a251c46d0945126e236849a8fdf1ddc3f743ad863e0eb21d5c31f07551fc63bb87f08a1f11bc287448188d612023fac7770fe91a063bc8680894311b4250449d88da1272319c4710c6511fe235847e890f11ac243448588d61212241c46b0905084619082108a9b1dec2a6527b89f649ea8f6c46b23d922062358880924b14442e748fd924a23f2951c33301cd4a864588832a2b318848ac529f89e6134a93bc59524ed456626a9158a35f13c48d7529d817a18848af81290a56115c0ff91eb00be0b54056929b897e13242e7529985aa0dc294bc64f0cbe1d0294ac46b0a4e121a949c4f90b2218748f9529189f6031616e86f68107031425a8082a51f0104120528d805e0aa4320882280b3015c02c528b8cde1a6a944c0bf2511016602c8370a2cf459c137528989ba0624943c033013520e64548838a50b14e40868576a5070aa47d8408382660a44040c081001e020a940c75f0fa149fe3dc85b8a4fb0134901424785120dc211fc247002608fa93dc05f05be02b2283c5070b4549e60d98370a4ef164c3a05235a46a13ac27690f4a48f)) (q (ReplayFast.packedGroup 6 0x3b4a3dc01d048551e622f8392a8ef12dc09f54758f8e4152a39c2a5012151c60c880eaa8df1d243b6546d8b861d843e7546b8bde10bc3fa546989ba064c05054678cae011424354638556518a726ce4d05563c0a8c7c31d0646463a4a7c061129d519674a9463854a3ef2959c02b2566517a5b0c249049a2d82a30c1850a66010c077545f805601aaa2ec02f0119214e429813ea8b7193493b533f805e4cfa081c10300452f1e1e683b9178d4e963a593a4a37f00bc8df8476a8b3134426494578ef21ddc37954558082039a9e7c04101d603a418e93cea8a7120433644958a9a12542bf5451a28a16daa27c58309ce211aa26c83f107a22cc466847709fa14442ebc6030ba3174426185d6a89710ac1715449805e4ff2a23c07b00fa09449ca40c180660302a22c7df0bd1510e22a830ca88323cc2dd543f824e115c103543d88ee23cc2db412b836604aaa1dc4df22a550e619880e6a86f0134246543582be50ce017808aa86313ec05640c189be0302a17c4fb24811dfe255807f0ac21272370c7470efd1b6636c84c50dc150b63cb85ed22ad50ae2ce814e84af008c8fc825706e150a63cc879b09a54d8602184a526c1509e00780190489509617081ad015d508e23584d509a5208e2338822a8431e5c3e7541f8e961e0a92bc41d24ad50763a785b30f7d506e0f983f108b9501e03084f50159501635886dca53b1e5c1f252278b06489a8a0c83f107a22cc8a0929d08f121ee13782ad10f621d29f4c59109ee134a9efc02d0552023284ec4fd04ca03dca034189a02e4fa40c48df8a0b70ac40504f7782ca4f6c9f14d058a1e4cb22d5c7ab0b9906262d5818909c61394274905b21360b7405b80ad001e027415c90990e1242720c4d01503124da49ef90011a0a22cc46793e3214200ec15c80b70139341601584790c6a340468290191eee407430993e324460ae446588cf0dc200ec45d88350f5602849d99404a80f18143088914a6d31c24810531d8a1e4cba3f2c03d0fc906260c49369263a40029b4c8b11eed24563888929122a239433a87230a794c76015847908ee18d428893692639460e8c185f7085e1fc298ec04d1a0e340c80e82b90dc21b6c3e384d1265e408430b84fd119622ec246853926394da601591411f6200f4158940683130624800529d809a20cc45e806b00da123c1be93688313341c6818f5903124cec80e86ff2626407a2d5c5ab253a139480a53518d624d44269529da53a3a22956d2ad125d4ece0268583276550662b785cea82f21dc445529da8024a7480c539fa73e496a94ec02b253950563128111282709bca06d40d0c8d5046026802b08ce20cc45e88cd00d6123427e810f0c1a073c0458939107e238c459875308f14a762958f77107a022c0aa815726923be27bbc8cd09fa185c81045aba0023ddc2d546c5817a06bc10245aba53a3a24042802b08ce4064a08883d1162022c046847908ee0a5c31a85ab108e1a8c36286db2039504646684fd0c22408294ecd071a063d640c2929ca7b316449ec540f89a21b6aa06c8f910e9502e26885cea81300eca03c18f014150160aa85b8a80705d492d5401a7fe474c9f153ff804e4ff60b2808aa7f74f8427e53f983124cea9fbc5890b6d4fd60b681a724b54fce05e81a303fd4fc699693ef8eea1a62996c6e10db61e6499653ed8cb648ba410c821107d4fae27c81af01554fa62579012a7cf06bc10153e5818645529efcf5927be45529f1c61309f94f8641c88d4a7bf40040618f58a7bb22fc46753dba3a6022a9ecc4f90bf1425e2c488469eef139427384e91eee426c82d9097228f06bc8a352e1835e4b829ebc01700fd4f5611c80eaa7a71ac437c520f836e483a9e8c4c9014e496a9d8c76727614f3e0678370a79b11e445b88b910e220e411293cb800e01b29e4c0b725894f1e1d387a509a5491e0969246a78b043407653c38a5e03b289cd13904494f0641c806ca77f06ec05553bd8b36166432953bb807613649af53b98b36134a9dbc0310c8211ea9dac54909394ece2c385850056123403580f708ee11e4246848f0a2a189489551b98b22063c8dc53b1847245ca9afc4af26bd4ebe25791eca43348642159240a68705449a1814ca75b0a2c1214941895625029d3d3a708ed250627a805b093e250424e53ab80b611b4255892c84f7016c13d53a989ba05f404d53a791e64b5a2dec7b10c2a16f29d2c3790ed94e0e9c187d8929712a44a553a380c24bbe23692eea7431e8c21487f0a73f109c0a840c18182199615c809c8ca7194c3328740a3df02dc8f7539d807e136429384af090112b612c862f042109ee256894a8257015405d929904f604aa9cdc61b0b994e661928220a72f0dc4095c12b1dd53ba613f8ee8a72b04dc0918370a4571f04997922aa56316249b98609224e4ac29c9c4ef105d4e4616c80a8a53302ac94c80aca71f0b7c1708370a71b148c997538b83764e260de8370a53310ac94c52d78c124b5a9c3c179270b03440a85383836a4e0626981510f4a0e9a9bfc83d24694df6422808ca6f71204241864f25b54de61b8878b0d414dde1178022a6eb0d5c0df53738332163c09f5225825e48929b8c2e124394dbe02e805f06e149e60da9278a6db1464461c8dd11854dae27f86250a32191c46dc90d11b54da61259167125d238e27f853d0a32) (ReplayFast.packedGroup 6 0x16e496988f6957f03642874abd835e2522496c46d094a24b255cd1bb01152ade88a83710e331144184451ba8a2023a28bc51b0e32145a1a3c3770229046607d8780822704641a3811289430194250488f80c64d5a21fc4d9090110e62178152875306dc0a9406f8ec21d8c0378185025203aa0edd3fb00d501bea3a87c703b601bc1d4818f1ce2185c21f43a98ebe1f1ca3a806f0752223c30b8438911f48bc7c24439a45e42da1d4c7cb0f8e51d45d981db00de0ea40aa802f286620fc420883510d610e4086888f088a183c30b81d321e6065c0968e3127b2151443490d4911f04347cb812d0c1637847d1945f008e01349778f8e90d30134035404b8096224221cc1db0eb21f2c3af87610f8e1d8ca3a8bb300de1eac0aa83a9286620fc41a883b1176210c453802f011215fc99f85790a7210e47cb84b5095237847c784e5286d10e6222860f0c2e43cc2a28439096a43547f48e31009a520c0364439911e51f41808077018d0ea67be82838c2e405a037c1db176651d43b187c70ec21d7c3e5875900de0a0c917818f21223abc0aa9433107a23342bf84a9202e4264166c4e509f90a0e3ac87cb0ebe1f1c3b194751766076c037874305060ea421c845f176a2f741bb9485065a084c55b82cd16f110e63ac87cb0ebe1f1c3b194751766076c03783a90e860a0c172886928fe0c0417c8bb517ba2f6c5ac8b9f06ee10e2434c7590f961d7c3b087c70ec651d45d981db00de0ea43a1828310d2063c4479464956f2ed410f8bda911f0104939824490d30b945bc8b69171e2e3417e830506ee2d945a88439849208741e4c26f078b466c3c143a9888a3d92141cac5157e0a0c40b8ac085070de48e0947f05fa0c141728ab9157a2adc10c8249293901be0bc818f00de0f1408683a902aa0a0c1e484451f4639c4a19883d119a10e21e4c155079250cc420883d10d623340ee8fa3087352547cb43c982aa39c476b8e5b03ba219c4348855106a4dcc00280bb28be3702141c45f234e2f4403a80c680df04341d4818f245e3e1475a84450506117c0379064850705541d48f85088a0774433883d011e022c14b82a5004e3f647108283047d0f1608683a902aa0f141e481dd10ce21ac41e88d1286610fc21c870f031e3a9221fc18f1d9110e627e84e5016e4e8c75f43c9821a0554776818f1ce250cc41d883f107a449c41a88cd1f2e0f2405d8de128be011c00284fd096e13a409f8fa9032e0b7488f43c98e1e3dca037c29f00dd0f162ec8155087e111422184391dda3dcc0c78e71286620f4466883f106a20ec893810d1f2e02ec1e28de128be0014a3b84fc878b332c66680bb1bc2517c024804b111d0ea60aa8f7d245e063c0bc90911d5e3c64a19883f108220d443581dd03aa41740cb8199214613e405d8e19202e517c023870301620b7485241db976651d43b187c70ec21f2c2d280eb021a492c2e785910b2e0ea47be90a31e32183c0cc8af902ae3abc1e281db10d62344a4a9016878b52447be43a98ec61d843ac872b15b62bec58583a9102e2ed4a3f925716d20ef45d743a98e561d0c1e283b907922d1c5ea8bc107521fcc5e88b4517c2157ca458bd8968f51fc92b8b6e96172ef41e283c917ba51fc5c74afb8ec61d64395881515f62c2c40d8bb6961751fc92b8b6b077a2ec257dc3c507720f2457d947f24ae2dca57dcbc307521fcc5a38be5038e17847d14adb8ec61d6457c8adb102a2bea56dc75f0eb22b6c40d87590e561d0ca498b0b28fe495c57583b71609524e1bc832d290b2224a424adb95b620545984adb843a087c40a8aeb15b651fc1808b0b234f1114a494b1b89fe146257cc7630ec21d643a18b2b16362be41bc8b110abe2c8c27f91a6a90b24f4a0f524b8f961d7c3b087c70ec651d45d984d5249642447c290b7290a111430b8af91612117ca3f8305047e2b9c56c82191fb1492e3e5875f0ec21f1c3b1947517661d6407584dd098612fc086872b0e8604b406382e52496526ca50949910ce21a441e883528663704764945f0c2e012c594949f00015266222810d03ba074c3078617032e43cc9ec925b0bfa157ca4c8423290d52866f08f971ce250cc99f883f106a0004a2f8047009a012c7c7949f0c164bbc7d1549f96562be41bc821d293b09bca0b832ca937526c738815d1dda496c068949ca93711140ac81631d92396c30b925b241e065c76b81db09ce21ac46884fca4973df480b8eaf2936055c9258f190022496ca4ec151036a0e9aa4dc61728662cac420886b102e0772a4cc445160e05640b18e5aa92f10840df835b08b9524e2218f72a0bb3df4223905c97671d843b18bb32925525627384fca92717240755491888e02dc82e548582c6056475a924d1e492ece2b78bb2a57f055ca194bb38eb21f2c3af87c70ec651d43b0948503ee4afc08686030b4a186c2ad8bb3088a405c70c90a30d42139c131948f89fa4f84000548d80c213d424e548b8bc603ec47152b989e64ae25d9c74317655226182845e97672ecc22f8bcf860a1a825d9cbcf17a62ecc5e684ff06f2469e8d3941ea90f0e2c22e52bf83ee3e5c0fb8de10ade07dc08686030d42098c0008835119e13f438184e51f524afc7c7524b82ae492c78c548580ea01cc3505483843608741ed5233a4660542a40c4a508fd4d76007935ca8ff0c0c22f547d8082))) (q (q (ReplayFast.packedGroup 6 0x136c3e692b70db2134431a8c9106360c5c017815502fe022c41d9127027a3222648c02f0ba61754301851108f622cc4678d291a1e13a427e4b67885204ac0cb831b062e00bc648808b107620f489388cd027a2d9c6c68d9f194a06dca618daa9923059468b44299b4a0c4c233808509f61ac494894570df219ec33e92b71922447c00b804700ba208455b815510f210a40a54c918626065c2178c9103662ada648c31b062e00bc43c808b107620f489388cd027a326c64b95071921369616e94f4988b29ec5b3cb671a1d29ee53d887896cf00bc045883d119a13a45b384fd2802185c6d24b678e06311253dc15524b521e60b2815719351dfe18b8315097e132c36e92cd121651dc5b3870329f240823b6c11d1dd504aea86812b0176136c03382e506860d2c18b83150efe0a44a8a830b06221ad416c83a714ca29ec139936528ee21e45418a85128e1db2a86c12b0f9a136ca0294f59a5253d4687412b9a2e04aca89950d0996545636e80bb062e0c5414892cd06160c4416c9477121629ea095d5130256345aa84d4b11195476e23c91db298504ae05d91bb0522542436e84cb0255544e25f950d1a2d5446017808b1086229c18b8315054a53b41ec86352a1f1eac36c550da37604aaa85c339047d04ae05d8055015602b421583131912306c0955509862e0c5418883e307e629ea89cc031227149060e49240a6f712bc9bd400b810e002a204d1a90811526e3ab949a86f720341bd550789ca4f8a958c15b25611dfe159877ea3ef00a48fb476d90121db25acc02716b14a0e1559282a8370e0ca0d52cd85664b32066c31b0199534e26f94d28df7108437d4bdb806a2f6a952c0b52549061e0618186a823105ca084bc38e962f0a9afc04326bd507e1bc941ea84b13eca12534f8b324d3a8f7c4fb23dd46e626e91b8aa0b13e40de842d0161502626e9408a4af137492b547787e651da21fc03f087d46de35b91b6aa07132c36e55018db253fe3e68d16a9fb1f3436c4071805e119c18d8319103e2084457815500e211ea99cc02f26714ade26d92b6a9f7110c1e954f9854a336aa7bd1db08f11dfe26d8291006e4b3432e93050482082c10684cb096a006434d86a10efe1a02a7ac7031a5953b601782a529da0232255c05b095553ce20f9486a9e305e49aa4cbd82ae057465e54ef8f9a535a99cd339053653b6421887129c553ae2c185e6a9d320ec46285e8a88b181ca225247806a491aa73c3e50df150e60979438a9bb0a7ca6e41a582da069494a841d040146ee0af943523764b6618d831725b1208618d8319005e2084a19514ba2961bcaa72c5910c3a173a255c4ab22e133360208ccca9c70c6418a802d044d24965858925286553862338938a9bf13643f251e7807e479a909c179242547de18c831523ed537618b831502c611041e854db809a517aa6cc4e515f54e6e2c8939aa9af165c0bf85d4a9ab05c41d081a50295534e160809ca9a31ac437b54cfa72a01fa8d8c055017246c2a66c1ad1dd1444e2889112a997053426480aaa99349ac00054c781b6008aa62c5bf09a5530e273860509f9530628891bea97f151425492b8a95701844a5523789ce52aa032c065246d52f62c185b8a977134c914c46f24514e0e008801527054d1626e818f01a2165c9a29402a9730afc36f54b7816e3e8a90ac4af242952d60ba920e844b01a40038224a967018449654b188d2160c275882ea54f168405792a72529448e37b86f5085e1ae489154af80864b929fac59d27e92af605e8abca95b196c23f5139a27211e2a55c60d09f952a60688152a94f15142bb53c1807602829c9d3c111714c1e2c193928df7078ca4343eb87d64c1a37ac6fb09961bd2a52c4df01414a56068814a80cb11b40329294a947151c2fc44098fea1fcc2118408a9431e443df549f8eaa0caaa4ac755076e5252728ce4b1ca152762ef8118a93716bc58d5499849a1ba44955495843e0ca2a49c37f0f091e563ca839aa31b46344a95491a2c62532a42c0f70229520e74c82a920a91db63a2876c9157092413744498ea20caa1bdc37b0e8a0ed43c8844911561ef2a3bc38328eb1d8c8b9546585523eda8e3c791238d514621687f4a88f109437c54318eb2213a47fc8ff127950463ca87e2a81f18d499f53fb884211729abc3fd0ba94b4e04883d9114b229442052b78f9a1b7225ec8b309794ad64be8022a54b068c0b792a50136005c25f80aa871f0e3c1b8527f87ea117a939d2230b71495e0c990a4a49700b499c52498f961d02920c1cb17a1012e024804aa467018401151c182ea454a852c03d2149469e0da80d12701429615d80a0a1470e3c14a509989e24ad2848c2dd016e501a82ec2c90b713f6626780229f470b74a184f8f801e49227c2c4ed15f53abe0d69114830f061c15a80989c6313740be92869c33059c91d4ccd867208f2665c177241d2f6e067811d01d9199e33386550e812f66272941097ab130ca074bc386f20cb25e0c317082a225a5dec3f70fa92ede2d083a324652ed629c857697671a9435692ec97631ac426d93e924c2134a5d7c65d09be0afc9714b9f89be0b0404f4b738066136495b4b6b82ce18242c1927e96b3058c0484b47805611da5a2d2412432511a585c02f08ed2bee026848e924b055449248f388ee23cc2da4af98cba1b6256dc165158b) (ReplayFast.packedGroup 6 0x2ba68ec0bd00c225240d492989a2f1de43bd8061094534060d1814e994b0acc32e8285025608fc18e8ca499e305540b18ee5241e427a0b9c1a30b2e05cc3ec814f002e336c95e4ce78122255c23b4cbd997a3efa66dc0bd05b206b40544cc789d213947144cc38c0a18447214cbd854a407a652c0bd25d6329416a82d90efe32be22b828f0621329605e80ad015e0c2c02e8eae824b04947754105817a0b745b394250d6213ec37c8105193f1cec1f24c97856e53f2648cde50c223772644cde30e063792621c5ef0bea15e2614c05d0376151c067811f0215307e7d6860b1f49307630286111f4d2eae3bc84a294f70adc95b482589b64ca23dec16525ad1eee26d86d709a21732390c4bf2a051c6e276943689c753dc91b43d989ce0f4e2c7882e87a316242c18f34869b163c0cc8140869716e425b84fc8693184c30b904a827b184c09e41a1863a0c7c205414386460c7c0a8413d8c1a185c8814071815606cc94c40538696138c6878071052e00bc0468843114e014c09e8d010f560c5c18a94dd18860f4c221891d19a904f60388297005e023418d883b224e210c453805309b616941a6872106921c6c18b83150d7606840e087bd1a020f641e884430f76253442e88251912050c09e858f033d20960b98ca48f7b06840178071052e023402984db02aa477c680815d194a1ef464f44e3805e01c414b808d1086229c1a58317062a340441287ab07b20574687805309c6165c6444825869633ec6808d0f00e20acc14b802f011a210c438805309b6336c27194e309a218d436b44e380e20a5c017808d10860c548df8511107a2334453805309b60c5c41287ab0f821f1c36883d909c6055427e86030b9d20960388297005e0234421887114f6336ca71883d119a20948df44e38626138c27284d308da307491448258a22136c2e68603104929ee1598cfa904b18d427e84e90dae1ac4694434b80a60d2c3e6807109b60a5c017808d0316477c6878d1d0f7b139ca26434b80a61f3403884db052e00bc046883b224e0c6c18b83151a1e32bc1a58c8902ae29ec0a184b7107a2334a2684fd07f60fa41fa81cd17550d2ea6094d680a732f4029834b0f7a35f480b8c1f0f6a36423dec071052e345c64b802f011a20f446693f519210d2e0298071052e32f415e8c97005e02344218871198602e466d91f71851014e65e8053034332bc0d08d0080a732f468b8071057a0a5c35d8d0f005e119c04283190636023441d881f008e20f4466884310e2014c8fb804d2986339c9778cf080a700bc046883d119a119c0428319063620ec40f83af069a1c841a5871b195e014ca83882512a61c3c3de4cc3805e119c04283190636023441d881f008e068c05584c9255532f664b8cfb00e20a5c017808d1a2e119c0428319063620ec40f8047107a23346558c911a1d32ae27c81b701560be40584ca58b2e47420d0c02f0341229604888a507a131160b981a30fb20a1e00b80aa80f30a1c03c41178b424c52038c1170c6a31140384c97991246ec68b4c91a9863472643c4d10ba501c60388cfa988b4ce432e8cda98870a7c18b83150f560f641e9815d088632aa60dc4c309a21b7a08bc1171835307e18b8315005e0a7c0b492d298371b643d58071062e0c540178c1b011a210c4538cfb1a0253ec6964c1b99f60a7c6804343a42605e48d341a1853e5374452808c822f1b6408b8bd52a0246ec9558c88822f1f343d581171b2235f466191bb2892059464b884102ee450c90792271b01045e3d594ff195e014ea2481650c26014c4209401228612dc2dc4053a3760d341a1834b0692119c042944902ca184c420883d104221ac8a188cd0b72541c2c1882500a6218442481a1022e075260cc79d0ec6456c90987d2982f15043a04b6789f206bc0574ab7802a008411e4a7b86360c5c0178157157204f2197c32f047d299620e890a90f31d9c8b9477fa3d64b9a392c51d0ba90f563bd810706e104ae3bc93ee80e301c41ea82e506860d2c38d8725062e1aec43c807106260f54082812b06360c5c18c802f08ce021468094f9011a299c41d881f008e2994a03830d015a29ec20e877f1a1d299616c890b19b61b6431a94ec90f3084c32e82850db20c2c16c890b14ce2994540940d22d101c61ea80710626041455b8197192221e255bc3d500e20c4c5b3830b061a02a413e844b08aa017460c8ab696cf0f54038831305aa0b646578c1b08aa060c8f481fc90f30c4c43c830b061a112c22a8c19198e44548dd81b3190d21e618982d9195e11540d481a30622445460b91bb183d041616e84fb0d62515c7d186f9061602bc082842f22290f5605e8caf10f202f40958313188619741428bd50db208fc6228b6709b64b342658ca507aa32367c780b087ab1eac18b8315005e0b644858c8d0116210c4538d011a5a11141ea4c8d82aa32f40b1814f1919329605e80a50612326e1c193fa96cf343c5b38d28988b197436c8285047e1d8c16e84fb0d62515c99391890df1310e43c8d0102c6544466d4b6789d230a4a008d1690f302f40388cae885319ec94840719b4a04ac042842916ce21e426d87cd256e1b6426584d10c6a02c4023807090f3119c04288791042011c05884c909ea311453dcd73009a310a43cc31314f621e40b285a117aa167c60f91b496cf10a40cb8b671923)) (q (ReplayFast.packedGroup 6 0x47ac8f481812a3a0ccc95180eb202e0324288816110a611daa76c31d0252060407352a383024a8a8b5d16b1bfd532e905903aa81b54fc81f53a789f206bc05852d98a620cfc07652c38de21a6225ec0870b1e1a9425e52b18ac2081292bc539032e53aa0b7c00f002202d40d1816f299548c619980eaa3f71dec3bb85faa36308c4075516b806644e625a91b0897b12f489f511791d6214408a4ead830a03a23c4c371048e1e2434c4bb38252060c19c80ea924345ac08a4837809a00ac41b806c91df2c6c88b892e91471e2c1b8485781ee1e0241bd437091e536c07b95388e7f1aac5d941318de217ea03cc037026201e2353c18308a60cc4103856301d5175e20f845a881709fc25a8ee907aa0e663ba857c85431c3c76f41d38172015409992c28283107c17140058e7e54fcaa88005200d04fe23c89210d9d00160028f5e8273065c90940059bfe40fc0a08dff027240fc0029017027e20cc41b922310d6074c81e8b6b2075032e0ac9373069a0e64065936c83a700ac45884770a22215480b84410076063ca7d903d1dfa06640ac86a726e504fe6ff8139207e001480b8441054200ac09f903d03a640ec5b581670f724e9c47a8511114e0f6c192924d1df9074e80b819911de40ea09fd017054200ec015852b031e53ec81e8efd088206642c7815903a6043407580e9064a032409f8857224e229c43283db24761eac2eb4005807600ac0c692572a3e102c85288b51172011c002804d228620e48fd95590a2240f44518ead29da53fc6b24eadaab2144492b8f3329f21ec479c48a3a56240ea0e9c19900d6074c002886710aa4dca354c7011e6d1a9e0e980c9246104e609c8f5e881700aca8f92a100da01ac131810d281904e609c94b51df90aee23388bb276620ba09ccdff207e04e40a0d1391f6d04e66ff903f2aba228c45788b51172450c41c93a302b6449c96c88bb0b12021c27c85d90056119c09c90171d5a1ee441790311a2616ec35386a9009a1234035810f225504e62c481390576063419c9559214a144426185b70b76180c3d5840b081a0e5420e8141075a065c3d185fc914754ec2ec93a30056547c80b847908ee16240ad80871d5a119c3dc82a10e02110431b86351a2a34446878d13206241048db88a310661af442348a3809a1444015955500d60c9419f810f07b61d04451878d117644ac246555da37240eaa06c18d067250349e5c01d28a944e6015913f0c820a7413488b9227220e49e5555ba74640c2895c5150a2644aaaacc339031a00f407580ef021a007400082632819547e23c84770c6a1444a8f555788461fd2aaac06b00da0434131947caa771484a9d55038a56540aaa9c78b0d3101960208064aaa354fc747554f8a7250daaa6d3a320e1552e37f900eaa9300ac46688b108f2233c41a88cb1176013457d94db00da459e497824b0222459aa9fd53f2a8f54d4aa2c7092021550e2729072aa8314fc3a043ab8f4a0eaaa9fd535201954f60cc858f0bd150563399414a6230134272802b119a232c46788b1117620d45a3847915f64c44036553b81a64d3aa9cc78111ce24baa9bcbc111d554d63869528aa674bbc8275531841a18caa97c60d209d54b63878707222154ae288947caa531c3c82a552784ce349aa8ec03d2a39548e33d84a2918713fc4618b1aaa3f00f415d818d06724f16077801d04894e160ba9384a3bf0ccca3e494f89ea253a88bc8dd1231349e88b892b1222241a5a2c1d501924f1239fc73f1a2a1cfc67f870d1a4d1cfe8ef900723be548ca9394e309f648fc25a803300aa11cc5a287310e7e47e4a8f8ce8a7134e3c88f93392711549e8ef8e8eaa4b0fec1214961806e12d44b05523a3be4ddc764523f896a0a2c91f5521863a0c84121551f8cda1904507551d857654628efd37723bd546e25a8b44aa33063404c5517896a29aaa8ad23d0df1544e25a9170aa2305dc0a854cf896a533a08ec11d019e042aa80c1992a01543608381be88eb144423a5503867251c2a80c159247501960bc921301a203bc0d981b500c953fe27a8d16850f13e40db828702a553e62c186090b694d5e2c494f8844b21c441a8224a68b49340ba84dd0b2e50249ab934488170aec19c818d081553b60ba80d1007a0aec19c90a50132039c261812f2806028ca7654fb8a56495c9a254f982b616daa7ac01709ba05f43ec80a30135457693c867d22b953b6068803d0982130c0119403041649e2a71c7012081537617081bd223d512e223860f03b1457693c80a522b9503615d8ccc848f09e412353ef8016232a9dfc0d502a54e1e2cb85d4a6ef02cc9b8c055248d4ca602a803700fe0a2c02a932905be4ce633e915ca65304dc9ca927926e14c6e49186ce8bcf06642c785e6a5cf066477e52d781a205d407452d381a205dca2a43d3810e0f4a95ec59d295147de4a4944b280d477e74391bb8e1a3a525a2c055016600cc5a248ef82ce18245b588ef2475469e8c485cf0f9649da8c4c5d30ba214a493b516982c60762214c6b108510d0e2cb8342a2b7165c9c3509f8c2a11140ec4fa580aa00dc8fc4f3585b202bc210830c847708ec9bb4eeb80224c6a772c16302d23e4a757c2a51f6d38a6a5481949b5745140484da580ba4efa6cfc58902be16e26c6c1b71afb447c00b81529ae7130c26886dc9a5b017c94c4d2985b2) (q (ReplayFast.packedGroup 6 0x1a9490e536d850a00bc046883f1166208c31a936d05ba4ce40958d1126224e2a9b6c02f104618d48df808d107620fc41a82850bb222cc31e808508ce512c80b81632ab601340358821021e41047c2c8bb1f0a1dc49b654c9867a0cc4a64536d9176021435284ed0e360aec4715141926e0f647db458d805e45022c5c08509de4c1c417858d0b164db28aec3d922ba0a14a32515d87b20aac80b82970f665194aae951d05ba345418583091a22512c05184510c6a457499f81571df95576a258635267e055c0b2903b24263bf2a8ec3d92a39552e45d883aaa930ccc19f94c9aa2a0dc26d7c56f0ba11ece3d983d9a99236bc01786ff05ca02341ec95492ac54c46199812f262154563f6953b2a294ce602f9338aa9336bcaa594ab005e023441e88cd246e1c2437f93a3221d36be1728daf2aba1bfcaa495638e1240e2aaec30d241f1c247b44daf9b5e552ca5586ff0556407c37f8061050a00bcaae923502aa055c782944b241e18d4271904eaabb20f446692372a65552e18686ff29563d9a6d7c2e52a9636bc37f955d2a9324dc272804d2a920f6427e92350d92073c959555d926e3ed2aa5d4ab0dfe24dc7df4daf926e0c347a34d778846341e1c6845c98431c247aa47b3861a3d7a35ec7b3088a0f6a189c17103f90c3668384fb061a02f416e8b67280e5094aa58c9f0d720f9437a877926260c4c6bb8d931b5e308427286bc9a0f341caae4f3382d2057479955618b46134aaafcc45097e05ca683d54b1a0d5576aa590569a0f1bfc821430d817a509493d82dd052e0aac186845508ae341c681877e8d8b02f45b382d90c3e06bc8fd93eb00be13e436243c986fe0f22aa5c6fd2a951b168f4877f08ae1b12aa5c7092a964102aa8c2a91f7d04fe320813e860f11541834c9f817a0b745b3942528ae327c37c554b9a2a34449894c9f993e4c4aaa1cfb719531bfc7df4ca7994e32a41b8553f855e0c22a9cc6fd208554ae0418e04aa3f19b434e551da0861bf48205517836217e2a7dc7390f9d53e60418de6a9db1ddc37a54e38c06081a9e5c3392795532e00e801301dd53263848e06a7974f2c66654bd859632baa25c2af2a15503622a940ca66718d49994117822e054aa06c2af06214f6e273860523b14e660c18339279519863308763047d4e26350869f0c5219b21ecc02f07b145062759140a6e720f44588924a35b14a48d6525982ae0664a254cff8f6249625a2ccff03322d129aac59702fe174a969c33925a54d260bc9348a65305e49c35311805e11e458586352a554bfe13494c924954a9626892a38a1e48f2912c609297901e602a80b900f24cd26c6c59d1b1925860ae81571ef900160028961200d487681e80c91df947de310852b0ba145ae20e83e3121545960948621030a1744100947701d5448e3c583929d5b04a42958eaca21714e4085508b87ee0802843c0412449420e27583d2a0e749e48924ab982ae2ae467f4fcf888e07727b9c31d01d925864b080050e16410a2c6c6ad0b1a20ba69fd39901d933fe0ab937292c3001481f49098ebe19b2040c12d2a05001600280812a6a403437f8df7201e24dc017808508ce258448486c90d8211e4a5588af117222cc80288bb105e20e446794d924fa536ca1b84fd04960df407b85db0a0609bc8b2853c92c31c24a559542921300bc04687090dfe4504a5590728d7b1bfc017808508ce208c04691bf23b218f431b86bd107620bc45d85010b1a176c484848d0916244c0288674916b233446792ff26210f662729140826f0e0c1b84081916a0f64aa583d9026e04cc05c84b501020a4c67e8cff266922d680683d98e1a001409b80b90112074c42982c72a2d04de002802f026e4eac1ec88b52956552a45acf732106422c9ed923687b31c341ec952c8817139c88543d9a95604de002840b116a552c0448937026e3ebc25a84fb05163bdc67e8cff265104de7ab8709126e00bc042846702ae022c99f883b0c6a1af41ec8fcf00aa0a2c4b0812b026e048c8438d3f271122d67b9906f116a422e0aa815702ca3c449aa907e916b13947b9802f011620f446684fd0c2e422a205c70d2a5a4dc401a84b5206a001402a802f0e1e102c25e8853011a20f44668fab246e4432205c00509ca02243548d2510a646fc8ec85110c0604b427d805500fe15fc2bb840b0eea151c90e82e11dd1214e14d8fbc88170a4c27d81bd0376029420582552245102e14981bd0376102a354c055097b04b44b04453a80e09748fb4407866203aa0d6d4ab206105be0b792a4819313bc1e94005aa7e0014aa880b5281a03240d68407001e05bc0558f0b09f61aa20d6c0052aa202d4064940d2a7e101c007803d27d602ac27d81ac880f101c0a2d40d2a7e0512203c0052aa202d406484fb0156005c2038129030202640fe80e707de0b12203c0052aa202d406484fb0156017400b927b284a54fc68a8d1123d24a8c1b840c9800a54fc06481a31df90326aa8803b019106b6a71846703590326a06953f019205120d6d0771f8a41ec27784bc828b538c80340c9800a554405a953f24f6532c8b5802b29da214c0c08099058a34542c481ad032e47ac8f4833108a6039c0758207019214443018477115e22d48939143028a16d41ca87ab080d214ea768d1510a553b619194ec90a745ac01594cb0b1202d493d81ad032e) (ReplayFast.packedGroup 6 0x48ae27c85910c3648142c884db0a5654ec9cd87c724555786015808d107a2f62065c4730dda032c63555df85724baaaeec7031f55576e37f95d98e06441aaebd539207d0a0606c8280abab17f42a78600aba706dc05851838996186c29f9182ab4b569441f55d18e063b52ae7c7031ed1573606c934e8b5749dc2d555cb8cc648baae4c6ff2b8f1c0c76f55c5809a233446588cf116222ec41a847929b201b431a95c38cde098c34c55c18e0602ec70355bf9f0a02140188469009a2f6441e88b1011a4b445a38479106220d432182171176233c40f871b246e03e607c88e2ab7b02ec6e9559d8c6a1eeaa56d40f2b3e180c46684fca5bf1c0c6fa4d89a5be1c9a6c3c4af0d35237e008934e8e4f135c25794ac8ddb54e415d80b7007640fc332c4df0cc90aee812953911be56dc74782bb1ebe03360298085009a00c4276846920764ffc0b2883b107e4cfc49c88bb118a20d445986430c76144c57d871b00d601b43b880cc842b1824ace40cb806251cc41f88b308f2190c23b883b11761c6c27f84ed15f619c43b88835118a014c042804d08d2085406542bb810a013401884ed08d23e5c6c38d8921da4ffc0b2933f127220ec41f86430c76144c45d88c5106a22cc57d871b042b01ac03680cd85764ecc376810f042a1ab4895881f0e4e1824066959d833217a246fd0252a7256dc46f8191207e0adc3e681a129f9237e2d288df1ebe169480b8e8f0197013401884ed08d202140298163127250cc99f883b107e190c31d9127117620d457d871b00d601b43b880ca91bf405c026803108d23e5c6c38d891d925674a398085107620fc49c933f224e22ec41a86430c761c6c035806d019713fc58d810f042a237c471881f01960332a7ec7cd03220adc26d94fd14f635cc390864d0cb2133c2ea852310494af60db92bcab770344a8855b98b12056c67f53a9817637ea9c1c4dd2752165c0be9382ab6f02ec6ff55b586fe09baad9d32f2a414be601c92f8a55f05d49574901908a2402ad8c46b007247e2ad7c15d28e700b4a3955ad807212c49ca807aab573ecc1548e8a939f271410e89ceab531ce43e855a7a0260a947d95519856a54626d2c4f91b49312e6268c4b06e1315e62c8c5706e15696459847aab471c0c74c557382ca55ca79fc1571e7d52ee3e087c70da252ea189c1a3062556862bc85930a99468639791a0a72f1dec2bc535383224d4a3b6c76d272d3bfe0ab81651dfd49263e684db2491567e01788b12b314926a6b856324914d5643c94750db13e167c2950699e3059467852498f9a4d523e2c7c52491547e3ba87790e521cd4a8f54638c2a43aa8c0c73323013dee7bd9016a5074a0ca31440383060ce420153c58a46034c0744f3d86723cf2850c52b26913cf602093c49e33060c3e691f69ddb3bb40ae81691e793bb678c815f214125864b08f1902c63bb21fdc3fb01d9518ea31901c850314742874275850209d41b84f7d9efa058c0b48f9c9efb3df40b290a0ab3b405c0b18f96a78b11e423b86350a224f12acdc3e102a5566623c86350db1565e7579016ab2b3d641528f46ab27095c12d8370aa3b5474702487b843621eaa07c4db0db235cca0785d2ab23139427e958f89ca00bc04288cd1196233c41e88b1106a4b4445a847908ee563615d958b8ea6144c39f55898ae21a82ac3c69b0ad21a62abfc7590fa5529e25494a69987330c71b860b1c793dee81086170c163dea9a0c4db269a17543e09340912b55fc3d7889512521c42ac2c60b23b1560e01781691b5655f2ac0c18308aa081aabfc6110f6a0d2aabec7b5244d529e30f94a6906f1394a6c88370dca0aeaabdc61723b155e626885d4a51718d494544ab852212aaabbd1411c05235e28c88d7022955d64088bd0aa6754cc81b540f82aa503aab9c1571e7955c6068816d01cd55be7b0956d82be3b8aab5cf9d02be3bb2682cbd51a0955a614b94fd0f9a136c53d864d0cb206846b98721099e17542918d1510490f9e1f380eeaacf3d843088f68aacb011ca89555d8cba512aa87d50f0695556e30b8e3caa931c0c16855218f9a136c36f551d8e06381aa79c70320a94de618594f306214db60dc893091cf239ca4e531186e20b5c187930788461be28a0c0bb03590b5e16b91409ee70c8c7b940bb81764dc291cc17724b548763bc87750d3d457618e83210479450616d83709f0b474ca244d1380ba10842c54d0f88f211dc31a851100820abc19c819127891ece88a830a8b1704ac2c5463d8082548400c805d247118de228830e8b1b44549bc458b826e090a1ecc0f711c504de18e8136835b0f646ff83d90f6645748a0858b0c6e0b94017808d035a18f4892903d0b1a40c231bc7b322ba45041ec81ad0b16119c042802f011a20ec37186368d7b043c035463d805e119c16e904105ba023441d80850c6f1a9481e921d260e484c81d458b87b21ecc8ae9141035a0a14017808d107e22cc41a883b1086229c8df88230c7a18d404284670bb213e42c591250162003c00c804700be01747c79521048601ac1578325021e405c095816310421af486c8f852a9243f22c5d15d22820f64017808d107e344468a82d905aa0a14459931118520dc20d6c02f011a0b949b6858b0dc640f42c681ac8b1700bc046883b237e208c31b863d08ce41046878d13207a1a942c5521da082))))) (q (q (q (ReplayFast.packedGroup 6 0x10142148c731846319427c80cb09ca31fc16e88b518f222fc64188cf0c2e13f245ac52b009a00ac18e86bb0e6222f446088b1107211e489f86352aaa314a398c61b0a56164439d873129b219bc37b84c52736173c0c887d08853169405d88b5187e35ac2148ca0916b02ec2d291411272136c2c8945b1a1a169406584e517b220f445888b5124a180c27e49399ade3104651842982ae4dfc5ec4405a746347a1b1c363080a31b463993a30176308c6328c7927ba541a202c0bb080a30cc6a98d4f0c264ffc41e88cd27460b346a4440586c602ec2028c3f187a3e149d18c36880b119c615861302ca3e14a2494011272210425b84e90a2221ac8a185b91a1a1eac18e806118ae0b74892819703aa07640868433102203ac20284291b51101618f831d257a065420282b71b61315e9778dac98570c7c6cc8d9b257a32740ab9235107622ec61593a31b4130ae35892910cde53642148d6686c70d8c6a7914118d90d8e05d831f06c630cc6a98c6127fe4af40b28841191e450c2c48cff1ab90d8e1b0835f06aa0d8c8a08c56850f2dac67e873b0e620c7c18e8323016e30ac16e8fa3280e003c3328c8b050e53d46d48d992a3205d492686131a8e1f5c07385670f722a9a681c4e51a31322e332911d2a32322c6814d19aa0e056c9f74c8b9a4a34646868c8b0c26056c2c487b920ba541a6abc31d06464f0a615c0b706420c7c1918c2b050e36b40658d6b08da018401d802298570d7c1b18c2b037e4e8c6ab4c2b9a5602dc4a480cb1a192dae67e835f06c617645b581bf185652b405b91ef129244746d0cda10196359aa56cc8b28b60d841af835506c6315c9f8c157246a20f44669236a55f139ca004c2b86be0d8c2ec81bf255e02ec61584e706c20d7c1aa83632802315a957c0b723de25246abcd0d019634aa5b5ccfd017630ac67e93f11a32530c46588bb119a488c273836106be0d541b19401295a52bc6ab8b6b18ae02dc01d92af2a3235026abcc79016e05d4957943b1aad31e66328c790196536463f866f29a30b7427d94d0a95f4fc468c84e72802530c46688b106c20d7c1aa8363063a2d1c288924d18ad52b61b0835f06aa0c841b1832308da0184011803b18ad516e05d8c2aa82b188c2bb53f1863e456a7b9c52b1ee50a1e2ce8286a5d30154ad84f73806a04b47b94345868a0e6a937c0e9070e03ba8e5c4db265a1f1c36c515d855e1f3457c4f2d8cb22092659c1571e59313e311857e874703441d1951092a30be48924537a1ee182487845258dfe54e2291c541050106b60d6803b016e19940658f650dfe25420d6c0bb0196374c0d680cb09da313c4a88d230a461bfc14b8027008601347b284d70cb6121c5ea85250a6e559c27e88cd1196233c41e88bb106a48d4a6c806d02aa55bc337826302864fc2291d22f0cb61bfc7b241ad92a2032c0d685231cc63d6c7b280531ec232ccab39590989f032c7314523835a254406584ed0a46313c69182971eca06443e694ad03423304a7e4c4f989e3144a7e8e708a4706b44a880cb0a45348e0138085009a13b42348d228a471224371915d1cc656542918f64a2bb013427684691cc602140138d23a396023441d883f107a22ec41a88cd29b21c6c03584fd0dca03dc1be882f022a140c2ed884922c614f20d6c0cb0176398c0d68f5a92a3032c7af44758c6a11d2334c8b11e79032e06595c10cd1198632c945a8a47136c020828505664b3432e812b15f2457426584cf09a21acc1208eeb0cc2209410585230a1e1a049374669ab6e032e33493bb019519a606586470cd2348c4a884ed2802576a935c6ff1fdd348e06586471d2a1bfc3344ceb8cc6255e021852f095e12124a8d3af019719a4065887d8e0640ba376c1571e410ab602082af050a0ce415646698196575c812864789ae4ba215dc66909ae52ba156c0ef003a3332066c02706720104026927d00d6098c08689511999032e27680cb016e447401d95190cca0334aed861327c6233446588cf244622c445d883529b21dc437f901d1a46059c9d985b90f6a4152066c0cb007602dc33295d6819700ac17280cb075e033415d86bb2b463e14adf95e117b20ab4458887d168e11e446c88a90ea6191c391851885770aec05d95c92b7e06b47de42bbaaba13b493594012b910336065847309da11a405d8957057602140d686ed00a65054af180cd27fe0594675883b107e24e499f883511665632a0ac473017606b437682b700560644ab44957aaba0abc02680bb2bce57a44ab8e8e8197032c01594152b463e145ec883d1162022c5a3816302ae144480c8ef909b64d22a0ac02b017657247c281ad17b220f404581632039032e0158473009a13b423480bb05ca405ca0a82bb035a058c49c9433267e20ec41f8753117620d457d920300d619cc33881110dda032ca0946ed9fd2362c3765415a02e00ac02684ed08d20b9410995ed0d763a3c0b1893928664cfc41d883f0ea622ec41a8afb2406505403555ed81763a3c0d6903eabd700eca8c526b855e49acaf395eaa4d701345ec88b124d557ae37f8ed0aad31f34acc88b9108a55a404642bb98d60aec73e4957a7fe255c935555d850a5572935c339005611e423b8f3d0c6a14440aa955524d650caaf4cec5035a43b2af3c02b1a1e22e441c95e580560134035810d2a05578e7f28d7f0dd9) (ReplayFast.packedGroup 6 0x1de412e8136a4b7108422792951ca12d5672d81591ce12b4e5aa8ad315ba0efc5684b558bf6499459e83cf077a2d52725c5fb15922bac58283bf20352c0e7258b3316060efc574425f84b2097c1294b27883a2c9ca434a9b8b6616c454d4d4598f614946404cbf997e3144637816718bd32fe65f8d4502c6332265fc16502d232fa593c1e303d61074593925b08c52c9e2648acb899a4f02564cac915962c8c2f18b2e959717842ef8b2695932b2c56485dd159d55be02f82d5015155a602f8252aacf2a7c52685ad14912a7e5298a9f0b5e2a9a380c70120ce1bfc83047018e1a1c0485c48e186fe2382ab0c6e91a4d553e5738aed0b5a2b92a63c23b10f1094e07194c6849f094c1275539816a3102a92c6b909a536c66d888f6aa331ec491353c189864f02372c6e515f5545e272802b009a0b340ed88cd1196233c45888bb106a11dca1b806d0a2603dc1be9117a22e14f2a88d14b25394916015933124110e3e9ff8165248903f601980b3013901f627d805524f601ec03e8d1901fa0e3aa7ec2310709093e1278022a9eb46a452a8803221d502e3cf87ee801b0c6418d800ca27713ec89d4229898a502a111c5c907f21f52001c2290006088aa53c62d04211cde39e87370b4504fe018813ea8071cac39b866c8c630084108873d0e6e18c4ab053c78bde06fa5c5c18d17154f0623183a701a216849c0538586ca0d5c14a41b9975e3d520bdc59d28064e140dc817b278d4bbe2a284f10252187ca9d84a925de529c84c857d0a6219e43c58741111e166ca8b53b98bf222ecaa753a58d6213dc9904941816625029cfd14b17614d1629593448ce715e4160809526ca03aa20bc899082d19c63a986730ce20df4a095139806a44e296ac03f2506136427b92d4a67301340ed52d98a524e6a96ac46b27724dea941c4c525a94646170911e9717137c16093c0870b0e14a3a4b8784624d9259fc80518251d2e3a5919127492cf659e8b87167e178c5c94b3d97162cf42ee8b409717177c2f08b8a9d134a0c744512f89b202cc9434d2b805244ba62bc29b1a55250662b89408197070406551f784f24ce2841c4692105459602092d89a1b14ac8b24c1d8c263072208d4ff1a190dee208837a8f2b03449cf4417882e1e52140c5930501148e2cf8522823b06148fb405780ae0472a73c00f29e952be05c8124a95b0acc57c4cc5800233129a8c4db26a12f667c28bd8a8d31e7c269545baaea2fdaa26c5151a4d50960d180bd12914fbe33191e4a50b149c94253e9808604a4297866aa787177c80d53ada4f650943bf537fa7ea3c4a996cc3f0166453a995c02904d201b2796c64d1e594bf665195e0a5db02dc00252d58d724dea965c18125891ece7d1805d05ba3cd43d952ada28200120edc4e503b5494e15f86daa46719ec94f86f32296498290dc4472041417626586d690a70a8c42946c794ee1b1c539505baa4a09027e8c29b05463fba60ac81718293f3e3ff88050ff22f8a60ac81118292dee3ff880516f53de601795a5012111ee01792d508f536c642293fc874716841d14dad816638c21f3c3e729ad36a62a685789b43457c0c2892528ee47da6cdc511265536666b985d29adf02f40d64d6b89ee1bda6b3c2c128d1353ea04818f1a9d355e0178467010a1624417883b19611e3e41e8cb08d8714443de46278c4e1b0c3c792ec9aa7057c91a4d4fa976174a0bdc17b21490f9e0c880d107ce456a6a4c329282e09c26a3c7710c4a4ab2697cd2f053e0a6c7e84d2fa0b20a947e14d258e421be268fc36906be4cb2608cd1f1a4a2f744028c109a570a948004d259006206c5f24d1f902e20543ff8be081ff010419c824481fb03f407f80aa9a3b1acc3194d19815a10ac05540bf830202fa686c4f51a3932c60af808a99471394a004ca18c2a3f3a64ec03d20b5324e358902c991f10743d44c8b8e761c24697449f80c213d424f4925830a04a44924c4189b24552049c65d012530de01b8c40924b14ac075473b9a4a24940008c37017a1cec1af86b109f60b74a7382dd16cd31fe0c0933a86430acc142865d047d024e190831d012524964928cfc8127453c15f933d0126091263cc4a90cf61a7a639c321063a01041214c6d89be319605a915498af0c84191846d2465314e35884db27d13106190831d0cba4eb261fc0bb000930f653f8a7d07762a9a61bcd2b0e0634ba615c2631847196c6c34b6b89f6447c90d80ae958300bc99f808d02aa5132559c02b2b8924e626b865b0dad24b615e865d1ef1000600089258e1e34ba45ac4b512ed050e18f83230296050c05184cd23f11cc622089c8885310a40e581c3161110a656081c71565101626c92ca834306440d043638d624b1a143c83d116220e49684001996233f45b5828706c60004030892d1a3d0006a2d846b008647e40238405085231cc235804323f2011c2148321063a0c8c29780ed021a1cc403580010052098c9298c528e63032c63f82dd09f2139441888351176233c63c93e30d761cc4636442980860c7419180270a5e03b4077810d02aa4bf2202c46b008647e4023831f18ca35ac01392bd1926055c91a883f106a01ac0868d5683431f340d04363850e2dac67e80bb063e0d8c8ad8405186631846478157246a20f446684291a924e8c6a9442989ca13f430b8d5c880b0c7c1b1915b0176)) (q (ReplayFast.packedGroup 6 0x38410988e9033e157c2b7877d14b2266c05186350cc6017cac68137159217ec63b933f1aa9266e1728a40879326444cd8acd0e924f041e4824b13412b7e5688ae5078a2b7a566c99513220f144cd48e981c22964117819f01ca0e1c2b7855f025215cc58f8af32b1a23a43a98b3127622baca438b3116562c9459b85dd084256942fd8e930cc619744afd33f0e6d23a6070822f033e15cc2b78b2b0abe2c94579958d166e17745938b0501ca2c7c0948aff08422b342fd80fb293a3d8c47188e90c2a257ca084aff8252521a579c12906ca521a52cd1530606038c0504961964e038437d92948fcf0bdc52047d782c60574773465181c60262120c20b048108be5798155164e0e1c3eb88790cba198c11783690ca21beca43929503ea4b143f38961061a3bb24b0cd4302d235423f3c36d06d231bc625816118bd19461c38af30fae21e43b3822f15e21ccc32e815501ca1f442e84497898213342e7422f870e2bcc3eb876710f21944117849702aa067c072831d15fe49dc3f3830b083e04dc12d8253098250623f3c38715e61f5c43c8aff0fce2c9c8ad8663033e1a1432e815501ca07d417e856f253608a443186f714b22c3c4b08b54961f1c2437f90cf22823b8257fc38715e61f5c43c8155164e2bfc58780b724b52c3e57983870fae21e457f81f5164e036c0aa8137016e571257fc0db092e05545938387063a0c2c20f813702525702579c49702aa067c59380e5070e0c741828285070a45cc2b780e30e52174404c925b22291f5e0cf87d70ae61a623ebc12b092e2c9c9e0830b03ea1f5c05b80db02aa0e1c18e8e51252a054493c84cd04bd1f5e1c3819f0ade125c0aa80e525361744a3a8f8f0b171bec05844978252055459387d70986125c06d8150892f1f5c26284c1097e0bfc1818155033e0e1c18e858b1ca24b1443c917326ca04ac396869904be12b49888253092e1a022c5c7d7098212fc17b82ff060605540cf80e5070e2bc42e8947501c608e411685730d32097c2c58421015d1f5e18181550fae2bcc8a98e510fae05540cf80e51b5d2bce0aa80e5270e05545938387063a036c8a9925b197e56fc09b47d782aa2c9c1c3876328ea0acc06d8af322b605442d087d695e70554181838728ea4b1457882b30ec6039472885cf0f361f42578c56f033d2b1e12483c8948328f45248a4114a20f1612495b506fe1d241e24aa1835a376252ace73035a39aa106c7750ef21a720e3c4c52af1067e59380e5033e1d8c3ae876701c2071c8ad87e714aa0834350830505fe28fc52183bf14a51b1e5728aff077e2c82106c20d0db2407435083050d8e1b245274a558ba207e4350830505fe1b644318a5514b34da480e4a5594aa2a141de8a7694ab0f3c1e08a6690c739b480b47e7a23a0c0ca0441c7833e1d9c3ae8bcf038d106e88a86a0841b0bfc35041c7833e1d9c07180e10eba1ca4593831d0d420bfc88a809924b6291a0cfc129070e45cc1068af1033e106c2b08571038d106e14286a10d3e08e49e0830a838f0e1c8b980e501c208a494d85d1050a48742d2831d0df6521c3e883650846107c2ca9379262217dc11c841b0fce296454c81c70bc23d8a3f3cbf517d22d245f88bf90ea6522a375caa91542178c52e441b959229545208a4d0dd653d20cfc38722e60a1407280e1041a04b457891ed164e456c06d810d063a0c0c17e94091a3e174494d822908361584a4686fb290e1f4405893d9081e108c3c680471f1e1be431a86830fce2b245638b0f033e2c623f3d48d0fce3dec7368863038e05647268b3a90c7322460f92b3035a1bfc85647e796922f145f88bf90276178c780441b81ca0384114929b243a0e1c06d9173063a1a8434f865124ee173c26094c704be0184ac686f924e1067e172841b01f6067c08c441b95e62d8459186eb1006106a0cfc8eb11d2218c4af819f0fce032c29290e09a3f48742b8855b0d421a7ca4694870ca20d94211868124ee13ec95186f895e30e1c10680db01c245cc072831d0566136c5788bd50b9e521c2ad850f1a3d2bc632a948706d249dcad89308841b04b41064ad58cba1a82106d493290e107c211836506d20e1c8b9821301c20b945938af124b6083456a4b39966a1ffc59c4c8d965a203c3fc8b2e965b2cd440a8b2c8e6f0aac815420d964e0384a43838706d20d94211841f29262bc492d86fb252a036c071917301ca15842b88ac92b4a17ec10682b30cba4bac646420d88460da418e87d50e6e12fc26484cb0902565410686510c6619e41208297162238dc7cd90db21d63b3c97e90bc8e6f107c2118369063a1cdc95286f88e6f108c1b283690e6e13142408b1121fe3b3c8a090bc96232c3c58b85ad16211cde18e919923361cdcaeb82392b6d575e34d948d0d01466e26984712b29466626195950ca217fc2704af1870e036c07180e122e6039418e8c9d267a0ac425f84c1098613143ea86f915e21584aca820d23312bc68b9831d0d421a7c93894c70ca21264aca4ad595aa2bc458a8b1904921ffc8cd5493870e0a148b9519b962a2b54a49919b2b695716728805f02a21334a6355c1a58a3944adfc151099234b2adbcb1715fa0efc57155b18ab64d0298ec6dd1ae64c72ad2c5fb1592406a8d1c48123da12fc26191a2ab2b143c3d48740ab1b1ddc2118136aaeb202c88153c1883e) (q (ReplayFast.packedGroup 6 0x253449f8899068a51ba3fdcaf51546411a250c0a307e60fc40ed857109420f241f78a6b078b2bd4551904705520f12250c1db0ac215c43ba8af51546028c1f783f107e607d419c87fb08960c1409b869b094219f412f89cb15ba45d4317833f035a086caa88ffa8ff7028c0fa83390ac215c40448af515460fbc1f883dd07e62a6c2108423252a17ec4298ad7167a2b9456b8ae715da2bbc3fd91028bbb1324265959483b715cc05183f107e615bc0ed83c90bb90db61b695bf0f7e55ba2eec8e901c6076c2af856f078a028c22a838701b60fbc1f8809908962bd455183dd07e60ebc18e89a12b1a04dc2ee8d9d055231ba4d0c09906da56fc3df8a5714c63a423dfc1bf09f22a0a1e2c0a306722bd47dc41db814623a422a80e305ca15bc57a8aa307de01d418282fd0672268458181db1e9e3fcc1e286171fc9076e1d783f307ba0fbc2b7855f0f7e076c3208b05095e430a582c641095e1c2485941db821a3e7471c9107005212a486e90ed009a185c0ed4b038146112c57a8305025604dc537869901460ce457a8aa307de0fc456e8ed10142130412f4a6fa0961c2481d49a181461154182844b07de0fc44d080a1098229bc09581369343028c1f983f10c5e0fbc56b833f04360ce45518433021a26843648ffd0c2a3d424d0cb031342379a581c6c91d0126861c78f4691d315bc55180a307de0fc41f9838711d201d419c8b0515ae18bc5818295067e086c4d08b0fa3ce4bb47d94b0383ea0e1c5814b05814623a40fa838706722c3c2af856f15ea2a8c2f08b0386ca1182537c25f0d3117861f783f12b1a118421085e11606479c97690268bc317ec59e85e091d3028c1d783f307ba0fbc2b7855f07e20f2458f958d0bba2c3c57a8aa301c6026419c8b028bbb29bc53b8a6714e22c1457f8a79129a17744744b1f870e0d940948460963b29dc53a8aff0e9a463252bca6f14ee299c53a8a3f14da29c452b879110165074a48949c92ab25545d385af174925562d985b117451efe5cb8b8316e22e545c68b890f221d2458d880b0f7e23744aa4b0f81c6028c1f9856f15ea2a8c1f783f1070e2c7458f8b0f00ce036c8048ad70c5e086c19f829514b602848b74b1f8ade3f1c7e58ad70d9218ba58ec33901452c3e002856f095e3824831807507912c06002906495bb3ee4531c2a9208d18be3178a6295af553c56b8b0117212b5e2d985b117010cfe56e833f0b6216b456b4add96be2d8c2d78adc960b202c3fd8b9a96073f44768829d1cfd2b66add83a326290cfe19f8ad8960316bc5c24aff94ee299c53a874529412bd60968af495e72bcc350485390a645ba02cc471063a04dc02c820f00452bd618e8387014609dc0fc856f067215c43508a5f08962bce12a869694bf4e14230427781460fc41f980e50ba1090613b824094bb297452f4a85a392188a541c36d1a591bb63768f8294ff2e2c0634a6180be2b4a1e4c3c92acd297652e8a61027629344058a5294c32a144058a7e94bb29744058a6094bf2944541813b14bd2bc6526880b14a12b4e1b2836d15a52b967cd8ecf02ae3cea56fc4c1099e1b7a569c25701592b3626b8486958f017c0554aa381460fcc1f786d8953f07e42304a9b870e1182531cb33163a16b45944a5b8982093a52cc4cf049d25b64b682e912d10e7620a839c94830f04a5049a180ea07d4063499b94921d24528496189ae4a324afd26d203923a64ac94108fcf0b9c563474386fe51ba138c87704e11bee30486051ed90f165b28b5117020f145c746eb8b2e1732363c4212529194626f86d68c5f18bc2d785b1181118be60285b318191786875870d21fd162e809902702ce058477340a3814604a422f43c982aa2a6c54f433f96ba16cc5b1422f897e130c2fe419f8dd6067c53185dd14b50846932901a833f177c2f08aa283131cb410840e18c5e12a434040a38312028c25f858b031213041c380db0146531c0cf857305f64f0434c40a3833e157c5788189098612fc0708961045e028c02f958d0bee078c0578ac91a42096a0f1c1e3047710840df40a381ca0b9411780e1033e15cc19f823b04260c0c17e83c903123e3c262855f15e2130c25f93c900be028cac685f91592569437c895e87932b7c575423b867e067c2b98af101c2258411782e5164e03941c3887922e651dc394874304b60f2418180b704750f261c391730e52096c0c484bf0df602ba12dc41f04b604da19fc19f15e2062407080e5070e0c1417f8651050a51dc9aa85d1095e138211dc5d10df6157c09494870846569458186c715a60cfc11d8b01077e2b9a19fcb3515da2bd410d8ac6847717ec5648e4b0b5a55d20c4c0e5070e062443c928d28ee4d940708a59045e067c37d856f0abe04a409694870846107c6468ac90bf6569476d8ff91f4e390c8649125054a439497e90f68417202459641898df61f9c096819f0abe15bc474877d067e084c06d80e114b208bc17280e5070e0c7414283c90952062411d8253298e08b41058adf2b1a2b242fd8e9305563484682904c84774f0411d86988fcf0a14474877d0426038411782e501ca266c7c783030fcd266e09483872762266c17e937893370e1c9d8819f0abe15bc474821301c2296411782e501ca2b7c4cd84210846569456485fb0d0a1bd44afc6350cc619744af8ed70a4a3b624cdc0e5045e) (ReplayFast.packedGroup 6 0x29e05183f301ca096c12b824f12aa0fc41f78ad7063a01643b3877501b60ce42b08747025a04a407183dd070e029c0f1862d04a6017c09b829508420cfc173864d0c9e45bc04c92ed1ed64a540ad8f0683c70e1c09480a7230e028c1f980e504ae0fc41f78561025a0ce406d80e300b215cc3b3877507ba0c742ee81e3026e108405785df041f2e2c8f3866c83c72c7c053c0590ae61584a4680a307e6096c072824f07de095c18e87670eea036c19c87470252038c1ee844b0d2204dc185805f0e8a02dc12980a7041e2b640f1953b0e82166c2fb87e906da29540ad8e5d035a394a1b6c1652ad9093e12d831d01460fcc1f780590ece1dd407280db067215843a3812907e21744071857307ba0e1c1278421026e52341b6805f014e094c1078ad903c654ec3a0859b0bee461c3f480b7081206b47698f3f1f3d10267c68cb31d79093e12b825b063a028c1f983ef00b21d9c3ba80e501b60ce42b08747025a04a41f885d101c615cc1ee8387252a18ac25f84c30bf2411420494a50bbe067cac69187049e0c2a204c0a307e20fbc02c857301c60ce41f980e50ba204a42b0825b07ba4a5406d82570c5612fc26185f9098a411434186f70e3e1b1c2048b3c8e3f016405180e501b60ce42b083f10ece0c741f783f30ba204b43ba87470c6a04348f3866d0c5a094c0238a6f1c724acc85f462b87e20fcc2e887670eea0fbc18e80a1263a1204341866d280618ac363871f15ca17ec2118d6b0fe11c7e2ec915716791b1e56e8e9084af0c7405183f307de01643b3877501ca036c19c85610e8e038c1c3825684b70c7405183f307de01643b3877501ca036c19c85610e8e04b409480e30ae60e1c38f86c704ae096c1f883f30ba20ce41f785df1716028434184bf098613142fc86f708122b2487f90eb0dfe44022efc745018d096e1f883f3147629245298a4b149a03ec2ef874f11c5095e20f825b04ad1d1e235847109824c7433646c781460fcc1f880e50ae61b1a3a2c7670eea0fbc1f9844b05fa0c14341813700be02c413084bf0e42083ca29471f863a028c1f983dd07e215cc07280db01c61dd41c38421026e0db4363871e86db017c210856102521dd4474836d03c6461c27c85f7099a2b4a38fc0a307e2036c1f780590c6a038c1f980e50ba204a409685730ac252343ba9033063a1d9c38f9047294a29fc9b1931d035a131434192911da64cfc860471f962e1b2c571462f8d62349214ec7a1226901660728058833b181c0ce424181f6177c0ce886110be239444d853d0e3e0e720edc037048101ce4058a7080b3028c1f983f107de0a741c380e301b60ce43a280590142076c039862f15ea07d425f84c30e8e254c5518b0e8e8f1b3423041db81460fbc1f880e300b20284260874503b6121419c8aa3060a547c49f407380e6296c14a46c78d8e2c42317c05901460fbc1f880e30142130c25f874503ea0a740ed8af507e60e1c18e862f0d9a15c457946cd8842108c54240598e8a0a740ed80a306720fc41f98387082e0164ac4862e80b30e1c071874501460ce420b829d03b6121402c83ef07e20fcc3668e7b2b12254a366caa300b2028c19c81db01c612143a281f5129a0e1c20b829d0e8e562432083ef07e20fcc56b86cd1d0a18545fb47479546028c19c805903b6038c24287fb0e8d254e56b821b067d1d1e1c3874501460ce420b81f500b2076c5518747089604dc34d867d0cfe3b740d68ebe8e8b0a740ed80e3090a028c19c80db00b22a8c1f783f107ba0fcc1c3831d0132254c4d087fb11d21d1454b8a470d9a056c72d49a181460fc414e83f3149e2a742d98aac92a7254c07180a307de0fc404c829d03b6121419c805915460fcc4a68b1317d616cc5fd495381460fc414e83f303f20f224a6ce711cd2190473047fb98f631543208c62853b076c3fd829d152523a694a95bb24f213242668a60853b016457a8aa3053a23a49768ed091d32bd4537429d8ff6076c071848501460ce406d805915ea2a8c1f783f1070e3acc85f8d5101421304096893f1c3e3f5c831829d04d22d4c12782948ff7076c071848501460ce402c8af515460fbc1f887fb0132028426088e9217e3544859893f0e1a418a49fc1db0146112c182813704be1a6a474d2ed01311fee7688eb30c8239fa376d16f053a39da363c6c70b6616bc5fb46c797da16c45f44345981e16bc6054059868a028c1c38339082e0162250d5732ad5105e0fa8073078b0c1452f405983b6028c2508387063a0f140ed80e3090a028c19c80db0ff60d140fa84a115ea2a8c1f783f107ba0fcc1d78387082e1b1ca8f833d01120fc41ee831d018e1d1c376929515b2108402c46c795ae057c0b281f501121b1c3a3cc3f018d1b1e77386c7153d105e5758ae915c22b443a3837f0f06461c49d841715dd1fee25081db1546028c1c383390112214c18e83c588962bca1a2c1db1546028c1f783f107e60d140fc83c50e8a038c19c8485148e05947b282a305523d248a08f4a8e8b29dc51f85b314d90f1625080a307de0f741f983af078a29d45398a7710122c721a2c4a101460fbc1f883dd07e60ebc1a28ad714ea29cc53b8a7110161d1457f434581460fc41f983c906891d1647f86e0868b12840ed80a307e20f741f983af1522291c54b87fb0d9a2aac54e8a8110161d143c88a4112a6)))) (q (q (ReplayFast.packedGroup 6 0xddc22449979322265c10e899e949307d48964a4181ea2f0251fc38307de116a51ec77904ba0dc247ec02d054a0232429c4d709011c5e35886f28c9715fc2bb87872a81192632487170c951bb637688531d290d4e1bb83528ddb214c37643998ef60e623dfc6050b06139c16e84fb0f7e17a40cb80b1008e123c9ee94c28f7f23f43df4a3b8d62136c27d9457245249dc89d49a1927e44ea1cdc7cd07351bee15e95b28b2b1654a1485d487374adc37d839a93370ce4a65874a92bb1c0c8084125824a25560d494cc8a3b46248d3851d0f89126e3bd87790935254e94b922e929b115415780bd06210fee1fd80e887cf010c26a853307cd24fe2c984c91e5923fe9de93a491d3063485248e5899e130416088d190ce1b72456c867057a2b7a3a5c2bd01fd0de61bc874a90cf1f0c3e4922890cb00ac9e64861805e1f3495b86d7052e4cca42fc24d0dde24aa41bc2b929491fee06192ca8fc3450c3dfc8d129851ece05b8664841f0ac41074793a556068c0b680bd09924a9a3a3d4c3117620da2f8c5090be2168a3a2c79107390a561c48251052917fe33184af0bfd045e06c81168e871504a464735982e523238fcf690e1e3d7a37dc4d1269a4e32313c74d0c4d1b3668c81be8d8f1c1c69394d88d5713ec3d9462f805e057c2c4943c8c5b1ee4562462b8f861d02314c2dd23ee13ec1428fa3015e0c3c00780191a250c2e056805d06163cd413a45f792b21e4c41686ab0fc117862e394c48bbf170c96445dd884649822e8c45d27f610740a7455580824d92282c42b25811266947936487ff0ffc8c5441987e2326a084c147239d040e0848102882f0fcc22d4409a81646a436e43c9816e1f921e2c7cd1b31064e0c98b9e875303a4076833903290db63d58ac4868b0c7c191859d07510cfe2c18605158909de6458d1084bf20d431a85112aa9095e7e78c1517cd094e27c861d035e487a107c0b712b9038e30494ea814f155424040a38bea10bc08383e50e72153204cc8ad001e129c95c84c50d7212042418505252d01ce20c80f51121016630886151f01002e1c380a307e60fc41f780590ece029c005812d04ee01cc0fa80e301ca0ce41298a5f08c2096c1b284210846449406391e7294a028410792ed045e1cf42a68257068a02642f0906281332b5c19f895501321854173825e868b40448618e2508123f7212bcc8d15924322129c25704ee412c096807303ea095c1298433021a0d1482186131ed10d16703838f1ed1095e129807305fa028c22581f504ee002c05383f107e6095c1e4820b06da105a12bc7790eee1bd4646834529fe095a1a2c1651969094e03980a303ea0ce407282770016029c02c876707de0fc41f983450e6a1ddc129820f18de321430a809904150d1603980b70789026604c83450b66301a1e2c0a3089601cc1f983f1014e002c0fa83c50792082c13b919e879304dc02c876701460f7418e95bb15b213343169568878b02dc74c40db8be2498204cc8090ffe304a039c2770016029c05183ef07e20f741f98387063a04a407180e501b60264039844b079212644748137078a1efc72b8a5d1da912663bb8cc91b4e35fc30b8aa5154e1fdc55443c5863a0e1c05183f307ba0fc4053800b04ee04a407180db00e603941e488e9078a105e77f8f60878b112c1f883dd07e60ebc18e9115078901ce05183ef07e2038c04c833901ca09dc00580a707ba0fcc1e481e314da28fc53b8a6714ea01cc3a4918d14811026134833e80e729dc0398a74878b0f145788a5284ef002c13b43c58792292451e8a531336294452194a111fe1d0a12fcf710df63dba12ad00305463a2a105c25504162caa12ac815101e2cd20ebce99205e450482a41c78f5248a2005c12d00b2071c1c3823503f2297c13e8387038e0c740518059046a07e452f844b04aa0bec07183ef07e20f1404c855b07ba15bc12f800b0ace180c3b38433021a563409b86f50e6a19b424091ed234612fc0cb849b1a8a075c12b425fa2b6097c311400b81460fbc1ee83f31ae656ec05183f307e20fbc0fc8567070e071c1cd8d730e42036c0718b8b0ade180c219810d063a002c2628a5b0d9a188cac6813708c209542ad812d21321bcc300819704ae075c62c42578ba233220ebc257196a075c433883d27fe30b2005c0a307e60fc41f781f90ace0e1c02c81c7046a0e6c6b9872101b6038c5c584170ade180c219810d0dba501436686230d4629643438461025a426409b82fb015e065c2048257196a126400585d19b46032c6b44499994e032c64a400b83ae219c432883d00164ffc6638c3a881331bc6268c5118ce340c6354257881231bc12b8c4c88130db477f8cc884bf1674add41c78ade028c19c80e303f2159c02c8767070e487412f84610842108c2048629038e19b42ad91a2838f01641c381f901460fcc1f787670ace0ce490e825f08c2107c2048629084610841b280db01c60c740e3862f294e1b7498e868109323f6212fc0a301b60c741f983ef00b21d9c2b383390896156c09b874704bd071e05183ef07e635cc39083f100b21d9c05381f90ace0ce40e384c1150a563412fc25f0811071e0e391ed256e4e22204c0a70d3d0e6e0e392b684b7107c17e846084af056c0af8c5084a71d9c39a8c510672083a127c4130735029e2b880a683c73a44804829b1f71) (ReplayFast.packedGroup 6 0x515c6da4113916a172c4bb81c10042005400d801f1d5a04a44b1835112d20d3c1be81131c7a21244289163128e1e144c1856d0aba15a495a897b12f2181442b43518d261a54346897f1306260437083810e0e24ec4a28911104e24ac1a88114869f258c4bb8021002a006c00f846d12d209b413480f31fc63fcc1a780f7022a21244289163128e1e144c1856d0ad24ad44bc86050f010d3e27289770042005400d801f12f650dc2ab8551117a4ad44bc883d0b5e48d2079c96308de007c23691650b7e260c3c2893b127a25144ac8889104e2f0ca42811512de25ec079834f01ea0c743bd85510a9a259c91485d918861e343f189868b9722d417281c108d6008400a801b003e11b485d90d91c6a4c0c4bb8fed0252258c2ef89690b7e172c1368983256a1e142ab894512f6209ca4245df84c61a4c078829701fe0c5a2e5c96308de11b44b4826d0b7e260c3c28945104e240ca4281150c3225ec07985d90a9916fe4b482e50042005400f878b0ad21a3c074896d20b60bc42eb89728b6711c4235846f1aba357c3e245b1933227c41e08a06846f13e42cd9524845b08b411b80228aeb0d6c8e245558e121c0c844441589aa149ca4043dd8e5e56a20d3c171034e50aa1e7c4db0f8247421dec1672af90e7e2cd866685cf0b9c5c987ff171d0ca62df85c926850c9e3ba8574862f408414f901085cf200c40a8b9a85a323fc26b848285073b5472f815b1ce9070e07683fb26c906763cb91bc82d7172c96440d38f2e0fe42ef40738842107c057400b871a01cc0b5800b1742107c17b8460801705ac069807300162b0c1c6819d16b60924174887f06fa0fdc1fa83df07de300c58c8bc917761124443888b113221dc3a2826f1696108454c8a5708c106760b5807300162b0c1c682ff0d221a2c22f846117fa2ffc1ef83ef08421dc4126949917922eec5a5891b06ee29020b5c0d300e6002c561838d16fe05ac0ce86910d162ff45ff824f174252640e18913180622241f983e317762f241bb9494849f107c17d846083871d34364824d29325584489821f11362eec8b681c2833b002c5618b5b06fa0e3403980d302d62dfc1768a9904b606745d0846120220924127840f084210746018b4b1792203c07a831722da2fe444e855910561dcc5f9419d80162b0c5ad837d071a01cc069816b16fe096c5d0824f180606741208bbb07e20f7458c8bc9039e45b45fc889d0aca15644548bef17e61d3c2d98b1a84831d4410c82410651093e1be83f3177608641938241a82e0b9a0cecb5b071a01cc12d8ba104922dfc176800b15860df40698c030d96067443d8bfc83870f745e4419d96fe300c365838d00e6096c5d080d302d6112c3ba868317fe1bd43748fad1f5233444078d73295a19345fc8f530aca156452b8bef1776506c58c93410b663e7a0b5c45f049e1172069c24115320c0c5bf819d075e01cc0058ac3071a1e1c9fd845d169610740e181cb17922c645fc83bf1806034c2e4816a84830ebc039845e833b0ebc039800b15860e3422f93fb08ba0b945a5841f01ea2e840ce8bbb26ca084c1428b5b06fa092411ac11522fe09ba0cec38d075e01cc22e841d17920edc43f8b7e82d70ebc22f81950faa1f4c26f82b90f324b345bf9477076e2eea069c17902ea44dc714407380162b0c1c681c1153207bc0f283cf01a60ebc0398a65179101ce1d78b4b01ea2c6418b83b9077a105409d8bbb16fe22ac1818b5b0bae0df45d081150492212444c80730e3a0e7a069c3cf00162b0c54c81e5169603d40fd8bf903de2c640e087750b6240841418bbb063a51dc2aa8c1917924a5420a813b048205ac5f981150aa60df45f780e916b616bc069823504620a1478b91cb16fe4004a04895e82d72124425885d10b206740b5428380162b0c0e08a9903de2c640f28b4b079e16c407a838d062a0ddc08a8849109622241958327293e1c4c52b8bfd05060b422d8c0f507e60f8c5dd8bc906ee0454424884b1132222438a43cf80162b0c54c81e5169603d40fd8bf903de2c640e0838d180616c41e68bbb079e1d5c1ee8bc9082a04ec42d4757871a2a640f78b1918060f3c0fd8bf9101e40821e7c3af079e0f045bf8bc90606107422d43cd86ee1d441e691848507116c2eb840f17420924448400b949e0a0c5dd811f00150a0e473828316b60dd42b88bf9071a15ac22e856117de0ebc5f987570656223446e949b16362c642d683f91805239e1418b5b06ea15c45fc841f084210745d08b4b179209242b5856114962fbc5f9949d0ee654da141c57117f20e342b586910d1615845f78bfd17fe2fcc473828308c1239e20f842117422d2c473949894af0c141818b5b04322dfa527c1f51531293699185e8949703d407d8ac30ac22fca455c3fd29f904261f481088e2b0cac38a839c90ff51fc54c42d18d222d6a127c24f16b60a0e1828a98849f107c20e8421089e103c5d0824916fe2f2481082e5049e1eac8b686cb1012227c80e8c0111061b64341911917fd093e5bf8ba1179240841728c030506407437e86c905a22ff443f875f11361f443c6824e8507300c5e48b4b1eb20a0c5fc88ab163204ec94a8ef885070a0c81048aba042172445593d3203e1c0c80b48aba042405c311870309ee407a173c2e711552286258920090b7471c0b5885b1141267e9b780b08893)) (q (ReplayFast.packedGroup 6 0xb4e22f873083a30e2412741cb82c6408203ac1cb0212074476a846d1d8603cc73a85bf00ea005400f82d31d9a541c1fd88cf021a04b441a94db1b890b4e28881cb0212074476a846d1d86321464180f31cea01d476686132a0e14c4466922924460e8c72f828327ed074603a819100ea11c423781090396321464187c5099a13048f041cb839616fc14b94c08397005400f807507f616fc14b945d0bbe00bc41f8835021a21a40968e06818b11ac0848eb91abe03cc7c48d5d098205940ab80c521863ca491485b30a6a535a062c46b02123ae40798f89099e1304263815502ae2edc79440a382123a6203ac0f305a6000414b84cf098211c423580150036131c00f846d0146021403a8cd519ae3e4466c8f89005e51748df883b107e20f428888bb106a22cc46684790c6a023c00286d7261e3e843a38de5025a03b4a7e9512811f03cc2368f91099e131c05d81ad1bca3eb406294d880eb0b4c05180f302120004810829708da058c047883d119a0744808845f088225cc4cc80c7087a0014383834f086e02944d38075059a0ee48744075839627ec03a8988886f110421b8972887b11ac16980a301e60424810816303a240446af845f088225cc063899900021c1c38690cf219a10dc1dcc4cf099a130426380a50586197498c85b10dad074614b808f107622ec267846b098e11b405d81d12162389406594d9219e031633780c483a3023c41f88b3005e11e48a08635011e20f446688412286133c260846d03a2184c7c2834b25ea439a0e8c0f300020ee497e8c4903a10ee62678471098e11b46bd90e7261e437a0e8c4cf08e2131c723930f1c79028e079810905a6133c235801b098e11b475c8e751d8613941dc80bb01963714770802b1f460b74a3f80b1018a1be433780a329b222f446088bf116220e44678b4708f2536c16693e3246e1d4c08781d111c627f21dcc10901e639d4810901108be11044b989fb096a031a169c0f3052e0424766846b217600bc8108f9902c6024441f883511660ee422f9011088225cc00282d31b26365c26784cd098211c426384790c6a10f405286d7261e16c61f58e28887b03cc7cc829702123b3423590bb005e058c048883f106a22cc1dc9011088225cc063843793f601dc4da82e913ad0ee623590bb02123b340178d931b2e11b486c80f3099e13342608015098e007c05d81ad1c6a43f4026847708f2450403582dd0a2218d487d810d01da1b5c9a893d30ec6213a169c29702123b3423590bb005e40840798f9902c6024441f88351b2211b486c8d9512ca51fc4cc8441087a10dc808830105f226444ca8249017635bc71a82d3009a1af2084c10920850ed62608015013a026c332927e876749740dcc9f1133216c41dc94fd13c5042600a81b920221ecc0dc810920210e061c089c9076e278a1c0c3b307622712084c4c1002a006c26380b7015602b404e809b05ee042415a897312e240841da8985031e1f520dcc707069e1c3417280f30002133c26684c108e211ac26383811f12433c86688e50372408422f8299088227244b9868513f50e062369039070218640dcc0f305ca0004383834f11ca117c81081b9088227ec4b984cf099a130423884c70cce3ffc37086858d92025498794bb0d0a16c44ad87168dc3133c26086db13921a4c17689b48ccf133c260865d24a506e60dc8fac87030e0433386190d9203cc7b446c981e60b940008707069e239422f9021099e1334263801f088225cc4fd8095133205640b38f41221205449a1895b0ca21a1438b46678e0e0d3c17280f30002001417280f311ca408422f8299139211047b44381870218661728004870300c4383834f01e600042678471098e4c3c31a84791166233c26084c7099a0b343018d4e869f133c263834e81e703cc05a83811d31177e2369038870316fc01780f3002a007c23685df0c3240441c08fe324960a6c05c8843107e38ac4388835237e09a497f932b0a2204340038d3e8703186480885df0b7e03cc26784c10172001435d86671fda33e467b8df507020a5c46883168ccf16fc07980b90c32001480885df0112133c26093030536312462388230c6a1b6c36b88670585186605e80f28bbf03cc05e904308da40e42df80050d761cec07980b92022084c7038381062e34c432e88ac8703517441191bf01e220ec3a98267070103ce23580f3205d0d4626784c1056e2342079c01b098e03cc80880ab035209dc1a88d310036131c05682d508e211b47d186811a324a6488a955286a30d44079827720221304238846b0bbe19b43f28619190a45046d946198036131c0558285015a0b540d48d192532115c657823923d2448a2efc01b098e02b416a80ab0352346439487670eb64a6488a845723d20e4a2e5c78b25310d460799011099e130496680150cca006c7d184c7015606a405d904304ee070423683511fc63ffc7428df519f2348c94c8297195d0d46079901100363e8c82b80f32022005433290431d32404405d827703820d441e7c4cf09820a5c15286dd204234c4433435188da40e46918e06822713341e740f38982044c07991551d9903ce2609155022603cc00d92471b8903ce4bb8113038203cc2e58e8504d204a44b4835112c5172e260915481e7084c4bb81c10252258c1a8896904da03ca2dfc46b205d0e0645d86c6869f) (q (ReplayFast.packedGroup 6 0x93c2d845b3899e130436e43fb86f20e2404783fb08b611ac1dc83ea88cb133c26086910db50fee00d84c70b650f1e4c187ff130d0de61fd89c1078e0de403a801b098e1ffc4de877508ca16ce20f85b1884202c2232c08f0d7611ac22d843d90ce10de39d8d4a87f70f1c1bc808f08d61ddc211845b07d7342443343c786f2023c03a835d06aa0d5c1c68867137a117c3ff8815138226e430f929c86f3023c03a89bf10121fe440789bd138226e41c68379230d0d3e1a789be875320344098a22872b006c26381e5815a0794058437983f625a21a7c80913790bfe1ac914c85f31ddc17ac797245108f66978ea91d360a6473d41ed8d2208f2079c6ef2059028e4ee880913bd023e04783b904ee0d42047c075099e11ac263808f1a9a515c3818d5a811f11ac812808f099e130403a80a3057203cc36b846b099e131c3818eb703da0a8c34786830dee0be44bb41ed88d61c0c75b84cf098e0bdc18186f70d06072a079c46b011e01d405182b9099e1304966827708e2131c93486d31d6618443818eb70b6211ac7548e7b052e133c26381c301e607b437c83eb05ea11944da821d140107b62668015003e1e5c4ad92c908ca03b407789ff03da0d3a0e1c07507f6462a079c075086e278a051c277099e130436e846f0db646d43cb846b002a131c38180a30df21c5c34182d305fa027474540a388d640b2047c08f08d6404a047c46b04ee133c26092cd00ea023c7ea80a30dba1b5c2d882a326ca1a3c4f28a15078e27ea051c4cf09824b34235846d1fa6139423884c724d23f5c30880a3017637b401391d6814711acad3408f88d601d407984c7098209dc23884cf038649a402c82a5005a4b34236808f0212028c22283788213133c260846f0db60ea43cb91b481470234420886b1086229c3d580890da6028c1ed83d70b660c941ca819705fd023e235807501e6131c260827708e2133c0e1926900b20a940168089259a4d943ac92290f3a1e5c084809110862104453886b087a119404786d305fe065c2d9405980b242cc30b8f828b6711ac236916906f33dfc2e98f80838703cc26784c1259a1b7436b837900ea16cc26684c1002a007c29581c30ae217322d9c2a30b63006c26382f7060602b21bcc08900ea11ac00d85b10226188c65587d7032a0de22d8c075002a007c34785b70aca15c40e141138b7e288c4048a2481e709dc26784c1259a01d423785b10dae46d408980f286f3269440489a281e70de42d980f30d1e4d944f98a1507762792079c2a5005a16fc2ef87b501e628922efc46b08da42cc85485d389ca475a2d9c1850b6516fe4078815146516de506880f142916ce26684c123a10de6152802d099a1304235801f08da05540b4815d02a23c8478f8f1d0ba6139430191d682271334235837902aa05a40ae811325563c821bcc379114e210ca39437980ea256c1bc8395054a0f5c3da811d08d6409a2d8c46b098e130413b8471099e49a43d582a5005a01d405180911082450c8139025244e18446cf902927ea3bea29ac12901d9119603a83b1138e201440b89f9286227d221ec7ab00ea27141ed8437900a205c4f7943113d50fee9b2879705a50f3e4f3880713dd0ee62358d0a875327543ff89d085a70b4c402881714690de64028811146d0d3e8948e2885ff13342358e2913323ecc17f899685a728243ff8a0485470a8c503880914090a8e40b881114650a0e40b8a228397260c404898482131334235801f02aa05443eb40f381e6202440889a303e62812079c9a5146607cc40b8a06818b36ac2dc40a3899a11ac00f815501464d0c847815f1e25028e266846b003e05540b4815d26863c82047c075099a27544c989c90ffe38a49fd838d13a101d6235902f0212177c062807501e60084051808f1c8e3eac0e5901105064c0c1d78ffd01fe333419c86930d2227941bc8a128397028c0628109011e177c0798fab1c8e133c26684c10036131c87d81ad194644445ec910705ba20f49b9852b01621be495f912926523c0a047c0a3005e01d426784c10db618d499880a3011e4044267807509821b6c32e86dd005e492c0468cf719f2219c18b408f899e01d426086db0c6a1b74051802f0bbe03cc13b82a3267e11e445781ad11760d3c047886703950a8e13b80a3005e133c03a84c10db618d423c88b9108a197404683cf1fd90426235902f014645040848e992022031403a810901e60a8c063896a818b11b481c81091d3211ac062902e85070c5c16940c587520314810816305050ea60629021021203cc73a83a902ba3bbc0b494f11f410ea608480f31cea11ac7c4828380ea133c26083fa818b03cc00f80c505064d4c7d04283a086042407980c51cea11ac7c48cd9000201d426784c107723b8c0af83fa818b410c0798109000201d426784c108d6005400f80c51d72321421b8ed50c26541c466812d0772488c4588e5f050616242db85b9187e14443d586df075218d4742803108f110de00f9352818b007c9a99043018a3e14079800100ea133c2608da707723d040ab83fba67e18d436d8c3e818b410c27280f3000211ac00d801f1abe03141dc8f2926a6430c2c483fb005a12f47ee43fb8c26021403a84cf098211ac232808b158a20ec3d5882f0d7e1b7486642d3a02201d407982d320410ee600a801f025a05dc1d187692451) (ReplayFast.packedGroup 6 0x912141c81b05050ec640880748753200c504439588e211ac10c821b13da28b43b3866c870b206c51243818eb250821bcc777099a008400d84c7003e17e4085917706e244548ee432d80ea005400f80e701de07e42b58112863f273440a89d085ff56ac81542eb899e131c079c41f260d023e175808f01e50bae03a870906f10a5614a87090dfa42e214ad0b70e06432a12ac4c1002a026c18180a0849f274c11ec80913a108e64f691931465070e2608015052906e62f787f28213005400f80e70ace03ba07ace8b0e6e404a079c46b2055024e12a902a811f1aec2358437099e130404986d70cb20424079868f0eea1b740478075245206e42db83ef0ae203d20dcc38d099e13348e68c8f08b503d61c684cf099a0fd41ef87a9230e07040fd81e9130a25bc4b1896501ea259a084c4cf0982024c36b86590cba03cc047846f037208e408483b92369042603a81130386117c8b981f9021108e635d846b086d070e26784c10dba0f7c03a8113099a1ea4211846103f6072a07ac0f5079906e626784c10dba03cc0478015003e0e2c1c1810907ea039a084c0750226005400f91c301cd024e079809304c6023c03a84c108d6005411c81c30372093c1ae835510ce042422f823d052b02840f7809c849f03cc175809300ea0bb417489d1138625ac40a825b03f627320dcc4cf098208e436d809304c6070c07982eb011e005400d84c7071a1a0c34782ed05d2093c4e1896b2296175c524807f0371093e079838d0eea0bac049808f00ea11ac17682e90e0a270c6ac88670bad08e6079808f07ee117c11c838d0bae0e5211cc08f01e60fdc17f809304c61b4c35d807508e2131c236869904721a049e9841f0bae28fc1b9824f052a28bc3ff8a2a852b08743aa8649121e20a4196424f93d61ffc4f742398126098c369812b01e60fdc04784cf098211c426384230f2e28fc22d8355071649a496481df802a007c07640f385d6077c049826300ea11ac0798239049e0b4c3bb82a305d21c1443386d313ae4b0c6ac424f8eea03cc35d846b087a077c03a84cf0982093a11cc2eb03be024c17689c881e70bac0ef809304c611ac07989c90386404c14c8fb28387008400a92ce81e7023c18f82c301e608e426781c305290de62359024838703cc17581df01261aec03a847108da1b4c50082e90e0a070c4eb82130c92241c488892f1406446c169868913f503ce049826301e60c7c04782c2863f077c0498075099e130415f81c313c60c7c127c24f0dad0c7e23586d3140208747d941c380ea133c23884c7063a4d9415182d30da6070c3bb930e85eb273c10c821b13d10bae235808f2005093e4fd868f0545077e235808f20060bc404941b988d606e44338d35186a09a467241b99a6630cc1348ce281e7008400a865d0485024e04786bb00ea11ac0dc81df01261dd43ac82f5049e15942b4843710ce48a40798797079e0bac40d89b885d711ac263868b0e2e0bac1c0424f849e0bd63ac8775063a219c914879705ea20144e042f5970e1192127c7750eb211ac263824f0d160bd418f92290f2e1c5c1bc8381a1261c1482c437988d6110c830870320cd0c7e69984431a810bd635d846b08790bae1d889f2849f005400f881b137204662b880ec8127077c0dc80930d7601d426784c108e211b4175824f223610b436d86990d2e4a7445588170bb228ac51889eb103618943aa8a230c8a44a42f68907135228748b1856302322862127c24f05a601d2175c24f00ea0b4c0dc86bb08d611bc3bb8797086e46d20efc1b9049e01d426784c108d611bc4da81df08ca0b4c3bb87970db634248da41df849e26d403a81df05a61a544fd41df849e06e44da88ab13c61b4c500875501261aec238846b08da1ddc88d87971406189432288f9127a507c5028759086e48a20dcc24f00ea06e4127807505d626d2049c24f00ea024c4da81df05d720444df41df80ea023c1278093136a077c3ba89b108d61d6440282eb138234cc17a41df936a205c4de40f38eea133c2608471098e1e74934957e8127024c127807508d603cc0ef82d30eea0faa0efc46b0eee0faa079c24f00ea006c26385b101e602c40ef831f146620644008a2528d628da18fc075075220343fe946b1469077e03a8a07140a1fdc4058a0928d627fa049c24f00ea024c0dcc2a301e7133c26086910dad024e03a824f01260c7c4ad890b0f3a0da4914875905a5024e0498075011e093c079838508d606e480983b308d6077a0dcc46b08ca06e4809838113e20f0c4f041b99392205c4e840f388d60b0c11e84650b6627244e88385100227544ad89c70702404a049c0930cba133c26086d70036131c48584270161024e14482790cba093c0478075098211c42358021002a006c263846d06f206e415f8baf0142024c12286812812060402c918b0e661e5c058938b0c4628844ed80f3145106e614482790516197435d84cf098206e436d41df8886400a0dcc46b0036131c21b80b1015a031c8f581df1a6a350c22181b886f31974267829589821b5a127c08f099e1334260846f06f20e241fd824f08b60da41af8423083a1ea48da86d6849f023c235900307720de41fd85b3057a0e24047807508d63424127844d0b7e0a5499a92428b7f11ac2d88705205916c626784c1098e1bdc34386d6849f0e2400d84c708c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27644f2840f049a217c18a83528147028c069c00b1429028e0518a13002a007c2b880750aca0f0c50b880513f6090407640a38efa1a8403a800b0ffe285450b875f0771006e03a80d30036005400f80a312e6205c4c185650231028e051831d0ec60be417d4211863a067e3b1874082d71dd49cb413b8f2e55fa069c0d300e9042614189ff102a2812069c0d312f9039612283ea81a7006c40d8972803705ac0cf813b0706116c0b580a302760e0c14e8987033e006c4bc80e50212034c4b284c1002a026c266846f098e11b41b384210f2a57540ff89670a9a170c108897a82770424069813a833f042405180d307e604ee00a801f23550426051801b12f21d84069896502d6130400a809b099a11bc263801f08da117c1f983e307ee05444b8896b06aa0be42ba835d08c21084aea89670a9a04ec084819f1e010d761fb83f306ba0e244338ab70dd90d560b5835506be1182111c8030ffe288a0b5c22302d601d4401897c844709dc051839d0ec20be44c3416b803625e406980a3099e13042e1810907e651dc96687d481a7028c00a801f07f20e1403a827702d6088c1da83692836521c22e80ed071a034c1e3416b82d625f21b4c3f9099e13342608471098e0da420e842124d238a20b5c2eb01460fe400d89870f2e05ac4bc439d803625e21cac76105f10e1605183f902aa006c4bc83ef00ea200c0b58797130d090626784c107e651dc1e791c3259a088a07dc7ff102a28a200dc0a308e2008400a846f0036007c03a82fb0eee1e5c07d92b504ee20543a08759130503ee05182fb2252259ca16897b01f6108c94e85d90f2e1ddc120847108de09dc3a0875911c2260a17dc075130e0bac4be87ff130615b44bb42eb900601d2120c0a312d20bac120898700ea1ffc4c1869512ed0bae4b484cf098e0bac1c286f285d70bac17d83890146006c94e93eb08c10bee26784c705f61bdc1c2c68d12ed0de665e8e9686eb1c1c002870120c908462f1821085470a8c0058a0686e7002c1c28a36865b084c1ca41f38b2607ca17ac1c119e10916301824485d31c3c2aa429d8846105a139c7770539098626f94b884b3201460a4255805e11e20f0c1e10831038612c80e0849f00ec96b424985be47da120c42322c1002e3d5800a847b12dc9d9421f863a532210cc157168907e61b4951483ef164c39241f38e72460a0f6c05f0c7907ae233882083bf487493841cb8d764ab20e1c1290d4d06ae0b3909e81472614005c0750016044c03a8809038601d41c2800b03be108c0d581f7014607ac22f8461075e0dcc1c48383069e27ac0f9824100ce07b412781cb0582031a0f6c005011d07ae005898305ca01d400581f701460e140ef81c3099e13041818305047a1b744de86cb03d609241d781ed13ea104c8b6889f207e220caa441f78016070c0fb82fd130507de00581c300ea0e140ef84230eee06ac047845f08c20d540fb80670396031c47292ec83ef002c0e18075070a077c21181ab08c20e0c4f5875108da11c488d8a3107120d3c125838b131a0dcc22f83af1a920864127927f07be268c4fa87910892221c44c839d135202940e541f38016070c03a838503be108c0d58461070627ac1c5898d07120d3c1b9845f075e0ba4124827310ea222422441ed88461e8c1d683e1037107ae4ad901d077e27d20efc8091469002e0ef81c3071a06ac1c2800b08ba108c2b68a168017077c2b6800a838f0bd44dd89b3043e26ba005c1c3070a002c0d581c3075e0e348c381eb12ee06ac0e1838d230e077c2b284cd0982006c263825b060602c42f786230baa10644e589d9136e071c4f241eb860a25da0efc0750b6e15cc0e1838d0ad206ac03a8385086e108c22e8015003e077c0f583f101d107ae40789e683bf0c940ef41c786ea09020e1c3b3054601d440789ff0ada27ea0d5c2a300ea06ac1e682a303560fec0d582a3075215940fb8015003e03a20d5c3a9035607cc00f8565002a07e407441ab87520e14266846f098e11b40d5836706be108c210841d038e113451489f9135a17f43ae854d13de287c1dd93c2835706ac1d4838d08b607ac0e1807504aa133c26086dd0dda0ce40f64255901e27320f5c1ab07520e3422d83f5147e0cb20d5c3a9071a0e1403a84cd098e113c13b8437035609540f581e10b6e15741bc41ab80ea0e1421b8277089e0ea41c68775084e1fc43fa81ab222a46041e580750042006c17b843d04c106ae26684c70356528a213c3a908860f2e21383ca888701d426784c705ee1bdc21ec6890b6d10de4078a28884f0ea403a8021050a4a3c34785b68797133c26086dd04ee115422783a9071a0e1426684c726ca0f2c21381eb03c2077c2a983798bf20de4aab442788aa0ea49b2832c879727544f783cb1d110fee0f8897287530ea4404807487df0fbc0f981fb12c90fbe01080150036007c4ce81ef25690ea61518a0500ea0fbc089438580ea0e141d443ef83f6260a0e3c4cf099a0da420e81c6876307ec23043a98ffe1fe4519438580ea0e141d487f900e90e163fc880314490a8e03a843305460ec403a8385075315b450a4245848a0ea21f5c24513fd0f3e00a801f0ae245e21e6c80f13fd0f0e3ac83b984ee0be21c2c81107090ece15180748373133400f8151037205320fbc1f712e5091640d8805145107b6010801503da) (ReplayFast.packedGroup 6 0x7d645e82871181016602c82eb00020da403ac6b109f65344a2b8677050501667b281fb05d63d7402c836906aa0d8a02cc2eb03f601d47ae81f500b20d5614b84e529a219bca6c88bd117e20f4467920909fa39bc3088e7480b300a410986b1009a139416e84fb29a24f4ca2b866f0cfa536445e88c1117e22c441c88cf00da01ac27e8263021a0c241aa86d90c6a11e402c8f8886ab108c27d82dd00021e5ca3b83e506be11443cb92c901d606544ad92bc83eb07ec1758f5d03ea29547cf8ccf19a60d547c341fb83f63d941a882ea83f70dcc7ae82eb00ea0e147b286e305ca000415c84df25c618d41c881fb005201342728479256622bc45c88b3117620e446794d9286e427403641fb998207ea1c8c2b9000233240fd4385ab9e3d9a1b9d2f71ec90c66211929c80eb0c64675807486d30bac1a7c1f51ecd01d61a78e6106320bac7ae81f51ea601d46108f5080eb53441b1866f052e01d21aec00104710c667ad834f06320bac1ae8f6483f313ec3c3878b03f20d7e9c5899e86bb4504731431986320d3c1758f5d06ba06b432e82eb09b64c147b3435d839a06b41ae41cd839a52b21aec6bb1ce63e7c6678cd306ab56443088fac86330d3c18c82eb1eba01340008cad1cc245047a881f51ea65344337867729b2006c14188bd1e9e20f445892350b5e11da1a9d5dd1f510c2e15882dd016e13ec185434f869e483c7b2434f85d60d3c1a8c2b928110d3e1758f4706434cf426f82b9259a0a14a56865d0d6a0a8a175cf5705d60c82196d4090a66063c9ea922e85d70bac7ab431f85862f52175c31f1eba0bac69588311176536433787070e1e002c7d686b109f64e7c38b431f85d61c7c18f8f491976000499342eb85d63d5c190c70d0e1e3eaa175c6471eba0bac190871f1cca3dac65c8cb70d760c9e18a959086431c7c7b7431f92ba3dd218cc027005639a217dc2670d8d0bae97b82d31eba0bac01486e3009a139417c82fb1ed60c6446688cb119e22c445d883508f25364a1b94db00da24bc07b831b84d6248218cc4fd062b184480842fb85d600a410984e500ce34ac4198831106a22c445d88cf0e1e5364a1b84fd0cde14e417d863508f23e2217dc6b109be4b8c36b82c11f12180c23b85110d6213ec38b86f702760b7c96190a30af10be67b7870f1f410bae5d78f490e1e3d52169c2d30e0e3d5a169cf750e1e3eb2151c3ff047d0a769f094c28507002c35884fb09b626849874239801600fc94184d905ba13ec11c84d284831cbc2d1423989b200fc9bd87a10df108462bf81090af907ee05b86aa83eb06b47ae41d181762a846f141cd89f61ac419082dd0df21e5caae918a838f19743a541c582da4a520dcc3190636207a0cec3fd28e9044e21481cd0392071455a41098eca493a072c5c50b861032051c00b02f2165c0688795223a13749e893808143002c930946907c9023e8f18ee280eb5364aa5920880431dec193400b8016023a00fc6870de5002e010800b0545006e27282cd27ba123a00ac4e5156613f2005c00b002a008400d8a330ad2028a00dc77d014200542b180a2802b008400d80e50846005400f810903f606741d8845f00ea002c4e9838307120d3c1d7823882130054050c0210225007e00a802100360c1417e83030372002c0848a32802b039400a80a10ae6028a00acd77003607bc00f801503ea03a20dcc01b099e130418186dc833b06e422f4109937e286c4ef89d3065a1d243f340fb835a40d2072c02106e5028600a801f22f50086050810901ca00840ce83f9003607bca444021833a0fe400d81ef08be06741fc801b021202840518021002a007c181807501f615a42b9868f093203b20cec1090142028c00a801f00ea03ec2b4857301d1039607280748233295476580cb1d75042600f8109014615bc00a856301d1042605080750146172400d81f10ada042426684c70aae188c30081e105a50426051856f002a007c2b180ec814304643cb80a128da1ddc108829d0145028605180a10d2a006c08c8005060a0902050c3c305d601d41d7819d0eee1e5c1088119156e0a0c0e384c1002a042418f83f901421bb422a919503a2185c7db42eb82320bac17c801b00de1f5217cc19d02321ddc3cb8211156e0a0c0e380750e123eda175c11923390a0e238846b121107464e689e71372464c511419d82321e5c05181d10eb206743e784010ad215b424b41d18232001403a87770f2e0844051801b002a007c181827702120e5414141198eee1e5c10880a30036133c2608471098e074413b8351072a0464934813b0db601d41818109053b005400f82838ade03b20e8c1d101460a0c2b9856f003601d4084842314910a0e00f87770f2e084400a80ec849b1cec67442458dfa1c248204223a4ea405a07dc22301f628d2120c10900e90846238846f0421074613b83948373002c00d81fb08460c0c93f83df149215d44d281b913ee263c8cb93c71355044e089807482331d7c17c40d3924e1c42051c0a3141a034c0e882770231074650b80a305d6283208cc2f900ea1d6440a8a128147046450980a3142e1ffc03a40a381460464509801b00ea205c4fd830503f60e248c341198232285c00583c314290466051868b14221dc41c8801b001628542b8898b00ea1a442ac8805141e282c4fd80f7060a07ec0e8824108c2)) (q (ReplayFast.packedGroup 6 0x22ec46988c70c26013400a94d929b601b43be8111021e09940d68771125631f4770891b1a8e225c3d687dd08762072267c8cf106a0134015931f09311336a83803129ed131e05b84c18076199224cc8cd119622c445d84792516123a24bc1891d220004238846c88eb13dc1dc844288e30ae404e446f8056139446688cb119e22c445d8835168e11e4a1b94db0c860f62236c1ad209108b633b8d1c833b110490d418983120674116421b895a1a5a0cec059033a086c9b38e8a843712d43588001043511960869414888713dca2b9135072910f630b90c2833b067421e84430c8e1192235c70f1b8911966de823d1cf51126831870f2185109e2b38a90847b541c9f08d2a845b0624116936720064d9c383902c845b062402c822d047a541c21384438c8e3a6a213c8cf106a0bac69587071b850bae3238e7a847b5744769422d80b2067697b90272a0e4bdc8018fb3119e20d46958dfa8313016411e819d26ee39dc0188e912a0e233446588b1118a11e423b86430c76144c2888613096a1ac427284fb28ae0bac0968189045a393c7518623176a179a175c5110c2612d427282eb084e04b40c486230aee1c3c29c85e71cbd109e28892230c261b8c35d84e508d231d46388189084e3962175c6b109f6515c116c055096a544c499827f043b0004614822c843713eca2b8033016601f20cec23d00b20bac06386e3086e00c421e86132a0e233446588cf116222ec41a847908ee18d43218513088636ec62d804d002a5364036878b0cde098c10d821d1a8e404434d87ad0ada29f4538819d154d110ea8388cf106a44c46dc443d9d421c3c76a44379b6e39fc1c3c02b086d0bae17580591716137c358838720024024309950702ce233491188b108f211dc31a85110ca21eac12792250b7216042c4839509ee3c3a1c3cb8b09be1ac422183870c26541c46688cf244622c441a847908ee44c431a85110ca21eac127843d02ce056c6e4438788920d261a482cc849f093c926838728e91126467883522623802221cb8b09be1ac47dc86132a0e233491188b108f218d432887ab086e37ac0b3843d87ea16042dc4437aa0e2334458847708f21d4c4678835119622ec30986bb084108f611e9377086e3a1a0c4c0552a2609fc25a8933025a00d406880ed01d2008c0bb818922e510de11e870726ee3a9c214c70f1dc1109e0ad8589010e1abc2dc44198f56489211ec23d05d700ac0188de6847b1aec02c84190c26541c46688cb119e22c445d883508f211dc31a8515084e08f46fb85112a0e235443688cd2446184c27284690e0e370c5c58e1b02ce11040ee810d049e373c2c480870b721a8c175423d80b2541c46688b108ee11e446788350c26013499c913100da0434087895d00b2541c46788352262232c45d94d9047a3a9a213c4211bd21c1c6f94421809a4ce4a6c806d022218941258d270e0e504a11ec0592a0e232c45d84e50ee2233c41a91310c76144c28a8511119a22c491186131716093c8008167047a1084abe90108843232c45d9437119a11a467d8ef722561ab4043423d8ee234f46a3823d0f5e16e2043c087212d10668048707209103e607c881e882f0a0c18f864d08271f3436b40599eba483c02c440d88a20d7c3f943ff8772168a116d38f03a1002e005822c846f002c11b43fd801616521fdc00b0bc10406005810087ef002cac941038016040a0bdc00b02f50fd6005913a87e3002c9a543ef8016314a1f5c00b1e590f8e0058fa48687002c1a143cf801620921e6c00b17610f2e00591f88773002ca1443ad80164e021cec00b22650d060058340872b002c26940238016008a02cc39d00b1023e258926680b301641d6808f07290746000938b16d5023e8a08f5a80b3016404783b903a23d6a1e3c59d2b3648321d9c7cd075107461d6808f076602ec0e843b5983a3e820e8c05903a21ac453d8ddd005e534416e84fb0cde1be43ed87bf1bbe332c6488ee3059a474c658408f9eca0eb416983b300b20ed404787cd1eb60ea627283a9052e46fc8ec8ac10a22180cace43a9ab3e23341668603281d023e04783a91ed50be615e8af8811f0be438f8035025a0c5416688cd107a22c4a198b0b02aa444c04743b59baa1c3c6f243b3876601641da43c389b64b320e8c05903a10ed63548dd2863f002c26d913b127e0c7a1d9c3b3072a01641da83b9817637821dac0bb00b2000403a8c8887673d6c1ca8059075a0ecc05d84e500b2375c1528c9123b10ece05d8dd0875b0b4c73142ada89611d415643a98e1e3e221cacf570e1e3da2169c0592b7a0b4c1d484fb24320eb41ca805524f6000465a95ac875b0b4c000839507520ecc1d6836f801638c427d921925f6314c0df836f06d10ece1d48033072a0ecca6983ac87670b4c1d4839507660eb40a4c00b25f6137c89d8149250d0ece16983a9072a0ecc9968f5a876700041d984df07590ece005942f09f6486401992fb24f603f416286b128ae1db4149938b0c6214121d8c5830c0a16e21d6c0051eb50ea602c8dd2873b01646e993671ec90e5602c80b31ba50e46147863686e7198c314436980161ac426f913b09f6314c141893f0cee19441aad5110e2d0bae3d5865080b3483c02c42878ef253b204ed4b7001e13ec05b86ab013a1314a2b405980b23d920fdc8bb106a50dc03584af2509) (ReplayFast.packedGroup 6 0xb940d680b7086e57ac84943218d760014a8388cf106a2334911861309b252d419095590a224d5c77d43218dfe424a151c4d908da1aec002902682f7021c90a83c90d7605ec37f82798e1a419a0bdc00525da1f92043c279010e137c26c817a810f485402c808702f7432c0d68374810f13e42728469057e0c8432e86db0d460a8c9f188cd010e05ec79387071e0d0a8e860870720c50986911933d02aa021c2c486a30b721eac13042798426016413c84df033a07e4309835c84f34cb402c80010b86180c30981f91c021394015827883f307e40024279809a13e415f933d0cba1b6c5ea86d90d6a48141518263051209e4036938b277220c22e1d32d09f2084c02c82cd119a488c1ae819d0cba16cc0bd84208b674cf40aa84bb0d4609843d585b91c01108627284691b8e021c700435d859a233c41a88cb11762334458802b09662d1c23c851508410c7e0cb87db0bd501ee02c807b004a0d742d9805900f600941ae831f275e1c2475c45b3863e16cc9d78eb4882713ec26d86b100ea0fd4a2b8412863f0c7c2e186bb0dc60b3446688b1227e0b344678835119622ec46688b1187e00146db85c585ca10da18fc31f0b87185c74c441787de3b7a18fc001082e00c437185a5059a11bc46688b108f218d42e184fb187e02ec26d86b128ae0c7a2e1cdc1184a136c3588075063f1b5c3e6831e8b6f0fbc6e044179d02315426d86b100ea105a209c31f0cc2104a1aec025047a0d722d8d5c71db90d761ae80250b6201ec01285b3a7da3a2a214d3ed1d6d0d7603d80251cee16cc214835d004a01ec2d280590b6e06b47434429804a1c1c21445bf8c2e183476d45b79b863b64306846e8b6713e400082c50b633b740d687071d49133611c8edc858b186c2c881f3a40a136c1ca84db058207ca012c07b058a009224cc70d2a890b1624c84cd0589164ea7394b6858b4e74a04911d0e1a0b1415a9002858b1aec05b82c4893312642c98595816e44722c9c001273a0da42bad0650e1e43321b7c0b306dd126688e80b7000200141b4c6b106d213eca2b4025804a01ec2ba86ff093115d6012807b099b1aec976911c804b009403d4499a73a40b221dd2df1be508e60d68004833b30fc0ce4025804a08e49ce902a8473009421d8004833b126400240c1833a40442229000804b03041a8823900b2133401285750e0e164c73390028b274e747044575a73a4ddc7114025847201642ba80590472133416688cd1162009422f85930b171c0c2c54593a01e1c3c7249021096a02cc2208a868aeb185c3069050899b13342ba858b099a1c3c97b90028aeb15d4387939d219d15d697b9066899b169426685750c2e162e38390108aeb0b3446788351a562572266d52f08df00a402684e500360b3446688cb119e11bc45888bb106a138c5a3943700da190c477423989ba0b04000823885831f1c96c423989f2186c2c884dd240a0e540f9c1f3265d062630b902e8183169402c939d23720b040608189099a18342598238899b06b47fb42c180b246e49ce85a50aea0b042c587070999162e6d68de8899b36b46f942c19f66133416688cd11aa22c443680251f5e13342c58fba804b1f341608d67004a56622c5cef12a023ec22bac4cd09663eca266c6170c1a3fe2259c04d09ca00ac166801b119a232c45888bb168e11e4246875326d508e60d68df2831306b47ed407b831201ec11c84278e123a621aec0bb1d0d08f637f8e968473062474a807b86ba01ec02c823d084e08e224bc709205d109e3868427092e02ec80144978c821332213cc3f01763f0a202cee90ed90d76202823880f708f411c835d00b2184c259843f006602cc02a842700f50d7611c8291987e40aa11ec4c7208d08e602c8239052208f424b8dfb0dfe1c341ae455585ba0a1a1aec35d1c0914163dc921686bb37dc616835c89a71dc43b9848a892f016414882391c0608f602695071196233c46a88bb106a21b4a6c866f092e08f4014806d04c64eec3099003035a40b405b82dd23de4a44af5830f032e131421991c10b1607621d6c0d10f2a0eb224bd3bb1f650d2627b9459240908e61488349092e08e4263c709209508e60008d9d03f208e485f449780b200047009047092e20d4467870d0dfe48dc69c908120c64b5483e44979a564eec83143499fae33bc7f78349035a0d747f843498e1a3f1a148c0590522541c46688b1000a0d2489f84971c060164a838031119e20d4000804d00da2acc131878b016e027416e91ef056a4fec1874499835a391224bd507119a22c489f843b835a414a1a4d507119e20d446588bb119a22c430982e506921b8c6f38437809a00ac99c94d900da459c23c4349835a3efa148c0591f720d2446688b1227e411a132c6ff209107e60d691048313062424b81f900b2099414843e987d20c22175c01127ad0a469b380c11d150996a8384e5052212d413280312aca1262132c0c11ced07e60c48497098e01640fc82650c8e36f2132c04d2a0e232c46788bb106a5364175866f005201b41318c231d1507e602c84972a0e23344588189098e184c0008437006211dc28882650876309416e84fb29a24f4c337867d0fb6006c3df80471b7e447c0fc8c43025e4e2a21dc4e5002a133c34494d084cb09940d68dc284cb0164a8388cd116200c423b8513099a190c46788351196))) (q (q (ReplayFast.packedGroup 6 0xdd498084af0e1e4d8c72342d1a74a23fc16886b10e4e135c2cd80130a5a08b422142a18d621c9c26b865b127213ec15043758e1e191c7fe429d804a0a741ba8c610826179c75a4375853a00949f691bb0c790a760128375053a18f2150c3b9090611ac96d429d895e122403d80250e1a1cec97c829d05421ac439384d70cb624e4296851f0906004c116847518ee1a12150c025054111ae009822c853b12bc339873b095e009414e86b10e4e135c32d89390a5a147c2418013045a1a3c2c186050c3223c441a8d2b08d51a3e6378685a5e20fd214ec0251da2370414e8d2a8ce700947408e7f0d62160c30287e10c31199e26d86210f9a062c98586d68cc31c3c712465982d255f2326d367201919169b395288c7b00947434637a292008a319c0251d3118a63238e108c33135c32d89391b3611fa2fed2db0e4d17be46688cf107a20d490482ed240517ae96d864a8bcf00943868e9a8bc71fb437c45e1810637ea2efc70b1f81175e33b86b70c65147635b851c8bab030422f8b568ba71c3c82b45c5816a453a2e1c49720550cb668586ff262640b20eac61300b1063e7f88cef262502fe3878e3c804b02fc9a280bf031e137404484890bae174c01285c50ba9009605f85c50bae00942e1848900b2183491b88d510da3bdc26e88e9200205640cc81d52006043419645d78076482c05f45d5817e46e48054025804a02fc0c784dd0112122400285d3993a01ea2e1c4890b85171601295348b87022403d4025817e063c01d933d0112122490580248b671c3c72445898e1e40ba266d231279d07fe26f8c3e817f0224244808703fe1cec26680bf27ca131425f8428899b02242448087030213342c4943b000916260448489016a021a266c1ff01121224043953918da40aa236c2370fa510de99a8293295d07fe05f80890912021c0ff93e5097e131464f4429a8ae4c4a0ffd3bb0e1a1aec002900281875424a6140bf8112122404381ff0852030c05f84df20a5030e21481ff018610dc722442983fe030c0448489010e0604214933b0106380a214c0890912021c21480bf09be07fc383900c885307fc06184370e0e38420ffc46d0112122404386ff2a56030e0448489010e06040268429277613343fd80c30dfe41248168fbf0c8244fc95988b3021a233c16694c30c0607fc0d7904e899b10a4236c6ff0e1a403a214c42929e610a48294437807602242448087030220dc2148e050e0e37da214d2f708521c1c0448489010e00ec0c0883712b910a60448489010e04a401d8181294a50ec41b933d201e40b42148d2b1f7d10a62728833106220d445888bb119e2d1ca1b82cd0a2214e4301867288431694214952f09650e1e27c95d286431c3c86742c589f20b12043c0870d5201ea15fc2bd2a150ab60608a8884c301548b8408780b20afc27293e300b201ec0438261057e0ab419088cf106a232c45d88cd042636e435d88b10c261b8c0fc8e8a855b232c45d8059057e01ec04382610dc6084c0008387039a370463d94d9055a19bc75a929100824a0a1c3c07b19d601ec04382611b72021c03d826100b20afc10986e3055a0dd674d870f1d710afe03d80871d22098600082a3242a098415f870d265a400a15fc2bf00b2098438684e527c6184c3718213119e20d446588bb119a22c46fb843720050afe2638260855b541c4678835119622ec46688b10c26013421b802b168e536423c806d0a2a549a130d21500022ebc13082a385620272130c0052055067600290be82f70a14156408780f60164043817b033a0984675858884c301ec043817b04c20aec74a426180f6021c0bd82a300f6021c0bd826104f3133475a426180f6021c0bd8e8b033a01ec109838700b1067603d80871d2205ee02c817b033a485435d826104f208e491f8dfa84f30dd435d800504f1098637f9507119e20d446588bb119a22c435d8613042640b40fcc5c50009067690a817b00b207e413082bf033a48fc71042bf8c26453c99e865d0166541c46692230b6605d4210426184c20afa1aec02b09c50afe11c902a84c3139402c9507119a488c309821308d20afc99e865d02aa09841ae92250f562be21aec35d02ea3c8a0fcc1f908da0674865446d8c261394234914f267a19740599507119a05d41308dce83f3184c1099507119a232c46788b1117620d40fc82e5016e10dc8a790ca83f311b432e81f888db001486541f9aa0e2334309821309ca11a499e826102ea0e1c793417ba42a05ec35d805903f208e481341f984264404860860d265a00141668e3b05ca2334465846d119d05ee0bd80590b8648540fc914f016638022e1d215035a084c38390630b8641f20fcc1f9217d170e30684b282f7084c02c91052202453c30680b31c7612cc90a90c0810f05ec03d80870479162635d858904723a2a2c4c61304263adca838005187e233446588cf05ca370c236c8b1117620d421b417b82f60c86675807a82f7016403d80871d2205ec03d808705471aa46dc417b8c26084c1ae8e8a810f021c0bd84d905460c840d6837581763812190c6bb000a1bfc27c80011c46356ca8d42a382f6136404386bb0426016415186132a0e233446588cf244622c445d883506421c34282858906ea06b421b94b51e4d0dd600294b51e0d0c8626c82130642541c4678835119622ec46688b10c26) (ReplayFast.packedGroup 6 0x32c7c29141017609dc0c488fd1c02009470184130766386a0c4c01501863e148a080bb004a20f446682cd246e185c71e80cb04ee391c20982c51c81013e06184e509120164027804d03ea12343b9818911fa0054061945d00620a5c05e914104ee1b140f1805305fe1154188826324fa20d446782cd0c0604a4ac042ffa0364064135c6052b21078e8a0812905fe50d4823418983ea1394026848d0ee600bc0428469107620fc41e81b9106a22cc466927d29b62c2c12a826b01ee1d1c27f864311ad013e00a80c3017609dc0278189286623f40aa8e01286a371c05e81a32ade04a495581fd09921154227845718621dfa0c4c277107a233416686c519850446013804d010a139441d883f107a22ec41a88cd15f650dc0359203246e13f407b81110496185c137891510e60dd48b185030a79030e06181e3194606247d993af1f71078e0c480150176379a061c46b002a09dc24480590312030c0f144438d8a3fd20f1c6c51f75030e244805904ee078ca7c8443052e133c01380850aee1814a6180c326722334351810d107a4b1c91a8d5302aa47f477a457799de36247f744cf8912016413b844303c602147dc86c10185110e0f194f9004e139490491d70c0a063c221926a83c7133c05d81e327da37c2267c0bb099e078e01381e2899f309c98986ff1be511ae0c48fb288cb0adca21443da3d2192a193c70920ad0bfe05e901d08aa0c4c7814189802a0bfc0c48327087a191c2448ca300b209dc0fd82770912328c02c86c5004a119423592092906131e381905288d7139441e88cd09fa530c308910c88cb00b427282a90dfe1c248eb8605221d10f613b84e5087a110c90482971a36362221ec04d04ee00b4272848908ca131c6ce931300b2010c941843d25211196132844dabb24412221c04d107620fc45d883515f6480c3378c2a864f0bfc323801501760a7213ec4f904fa0a3c1af42ff831200b400a84e505fe070419393a9009a328c0d690c129a210f63378afb117a230445f883d1072233c045806b039e13f2196c165038217643de92250b0614443fc88110bca077429c8464864f00b427293a9194642fc154843d23ad0bfe0c480150912016417f8327052e21f4082902c864f122402c85e109ca00b4046883b11762bec33794d1091201642f084e5005a023441d88bb286e475c13b8085205a0dd42ed86c520510bfe01282ff04ee00b4046883d119a0c9c85f86c529864312193c27706590626027801503120a94154802500020c9c9d7841305fd0c9e9d78327035a324c53d9092864f06b48654189a75e062214ece070e12380a0c4c02d009e122402c84e50312475a0fdc2dd050e4c4a0f1c04d0c4213949178527095e197c327802124ee45640aa9235107607ec41f404f802a00c605e8da0802b0a7402781e3004a39e4002803118ba122403d8cfd09ca0c9c75091391b76013480886110e060b3499c801b002a3a9c267810d0cde1e2c2ae86b107b313ec37b82df271e47ac067805d02150dd6234846a864f0094002831512ba3a9a0f1c3750d76013c0f18cdd19be0a7424483d91f8e3e1402c9139064e37a21ecc025062a25747e64375800a0a720f1c29d009e110c0f1844d07b2113480883750c220b3446688cf107a22c441a92d11bed0f66a2e883f116609543218835107622ec8df84e523b24044308860b1c1e50dc1ec94da8917517441f88b304aa18d441d88bb01e2570c57d444d804a1134808870319fa0c54162908483c7110c027829d22724044244805909163e1401284e50c2e078c8ec448b89ca0ea43e6900120220a94abd444d89ca0ea43e6900120220a94ac24443853a24dc02784731601013e027870f0c650bee3ed93d2809f1c3c0278fc08543517441f8835107622ec8df88230ea61c3417d927c809f013c38793011c0d074622682a0809f0a7401284890886074402780591f0a078a027c29d0e0e110c027870d0e1e1cec7ff8cf9086d074614e87070886013c272870d0e7647648df945d1046144441d870f0c6a22ec09891bf0a2213948ec86031ffe04cc0b58436809f1394386829b249647648df85110e1e208c31a883b1176210c438873b009e04c624480590c26180c01284e5096a0084884813d0aee1a6c350866f0cfa1e2c245938b03a214e4098457780aa12d4010829304fe4e2c0e89191271e4e542a38576809f46fc27291d9005e070431a85110c06139409984b50aee14e4246848b000e0144027866f12561a6c48c8263104e08841a380b91471110e38380250886174c38783151ffd174e3868fbc88871c1c14e870d0e760094244924b107a233438780052272016491b8413058a443a1bac02503c50a762218375053a174c32395452111174e1ba895c88d720bc45d86e48887400c1bac707053a174a1a4c0251d150c5635d873b08250b461a48d54853b0a74801829d0b110a869c7899e853b4ebc14e84990e760dd4150864d09120b4402c8ca30c510a862578d39054241fa168c73b095e110c16886b10e4e135c32d89390a5a120c009822d08ea34ec27d83b925b50b4639d844305a200b401284e50dda0c548eb42d1895e3f2c67082d11f91110e25786050b06110c016846b0d620d8c30c829726fa23da235c0430a5e04a4a61866b119a1e3c78844438c8e3f2a1bac375093219121bac29d0932)) (q (ReplayFast.packedGroup 6 0x12240b2815f00b2046c013832103f24314049826a8643014400a84e5057a033441a88cf09fa18441908f288237010461a8dcb03464aac06892d30992535408d812706930fdc4cf40bf841a055403f8051002a00bc19d819d057a3cf445c8839019a02fa19dc051005e055403f801509ca12247c2815f0506016414b8f3d117220e40668dc7064304a496942eb80fe3802148c04d00a2006c3b89590850746fc2d791d8841b08342248051002a1394244828300b209e491a883b107a22ec466943709fa530c29c86030c22433415e865d21922f5497591f284f301fc13c428380fe014465182798cc23822106c07f00a2005424494e12866144441e88cd059a08345d9805884e30a840c440bf817e383a11cc051286620fc41a80150426013490182ed031107ae2728051286620ec45d84d3107a233441f88b3106a4cfca708085009a07ac3a3420d9f0a2f64aad407f802a33ac106805100fe450424b422d8672060ca2a420d893201fe05d807e83b705a4800407f8b1602ec03f81d399d60052099d01f02d2412203fc133205604cc03f873b002a074c8338d35264d074e00a8321051619748db812b050504ce148807f0e76014400a84e50912074c808900f0cba136c971829723b2185c09941d380a20ecc00a84e5091208340ed91d9045a074c02c422d858a54ba106c05107521f1c3e08015236e28ea099c13300b107e60b2815f00b24fd4792407f80fe400c03f858882b305a40af937f203504c614f901280ff001400a828b00a2122403f8131045a52bc02c4131891204c40ac805883b70a7c80f415983a60052098c0511f0a03e6387910880ff005432e828b0e761224095807f01f201447c2900880ff0054145865d02561cec244807f01f301e402c407f80fe005432e805109ca07047c2870f010e4764a2e91bf1076144445d8130810f0a7c80c407f802a0a2c03dc65d057d0146028846f010d01460ac805106921aec03d80f90382005410980250472001476c82eb0c1a07e491b4051869201ec01280f9038209e40ac8087002a084c02881ad08420baa028c07b004a03e40e08279010e169400a82130b7e12cc6dc80f90382000404380150cba01ec1098489006e0a2c25a805500fe076c060845f0baa2f442b885670d3a2f4c5e6866f06fe1d243c1801b1286014413841db896a1974145820d09b61f3415e892d0786076c60d8eeb06761ad435986fb235a1a0428785cd0ab21a721f7c65d002907ce26d94ee82b305641a486bb01f2070411c802500f63a5a0acc07b010e03e40e08001004a186c2c8827909f207ca03dc08708de009474583ef00f605643848c3f02b21b8c07c8015042600942df8dc5059a07e646688cb119e22c445d883503f10fbe03d8159010e169407c80150426009423f8eb51dae02ec30684b31b8101ee03d8159010e169407c80150426009423f8eb5017616dc2598617082d0566358808709b603e400a80250cba1b5c26d865d260a070435883c308be030400084fb07ea0fbc1fd85c1091a05643068b0882b3133c358865d0786056462f9326899f136c1fa8597189a4c9a246cc77264d0f0e15e9520810f122407c81c1010d0bae0d6831a81f301ec07c41e3802a1ac41e140f9802a122402c80f9091a078c159810483c7123413b80f90912016401281e2826704cc01b828b096a0bac756448d804a18cc3878e8688ff001475a41c7a732071a23ac61f0fd24b8221dc18301d503e60128e97087603e2237d5cb002911ae008947a8877009421d8e9688871acca98443b802a122402c8ca50b15109e329847e863702ec6e142ff8176386a135c60523ad08b68408f8520cd013e2179190802b009400a804f1ced085e05e93e68107196c26b84af0906004c393852d0d6208b423a893880f70094213401581060054244804f018601ea0c7c4af0afd03e601295c88107020c014804d0912013c03d81c1002a009427280f905fe09ac0c782172986181446688cb119e006c99c88b1117620d423c943700da24bc29d831a85ff0054244804f006201ea0f1cc7b262503e6244804f00f6005401281e301f2063c3818eda81f3009413580f8842f09dc63793131da503e610b84d70cb602f407c860b0e4e12bc2418a91001e159466d922d152a1fd43ff8a98842f09dc10b426b804a568a0f1c04f004a078c74a421798c64c4c75b418f84ee063a0f1c6ff002a1224027807b004a1c2407c418f98ee4c4c76c40f984ee3b846429312818709dc3624083802a1224027807b004a020c6dc404f802a0b9427280c32282013c07c804d031250cca2e818f2892032c5ec84b31162185c0e78b0b04aa1c44a2f89291062236445d912115f5063e02780c3002a0b948a080f9031250cc24480590062078c0298155009a09dc0c79435042e530c302958f0ee2006a10bc2770912016436295171de6180c09493f2831f063c3818ff283c70054061804f01f2450401882771fde110c67a8cf304d50626272883b107e22ec41a88b315f649f4a6d8b0b04aa092c1be86250ea6504a07cc04f002a030c8a080bb04ee12246f880f900b206b47c28df300ea37ba07cc04f002a02ec6138277262610ea027c015018600bc04284e508d2013c7c280cb0312013497e81f517b211bc246883d11621834585825525a2190c10b80f91061062600a80c3009e) (q (ReplayFast.packedGroup 6 0x30a4774403780aa0a2c01b8249299d073e77494ce8397003481241b98de24e3c3c58696834b003481d419d888e18540ec41898cfa228a0acc00d1d1d052627d8197014a0bec2f441318166052208dc02d19623bf208accb127fa3b8a088c02f02ca5124a70933f04be20fa082c4eb0b0618242f440fd85363eda07ac5a30c62143401140db8f2e036c2f980f502764b242bc40f58802422a066c0d102ee03ba05fc0d10045024e1dc82410fa5021e275821480ff005c0a5406b85323eda028c02b272611e2012c4df01f9006e0c28129008a135429993c50c4205ac94d83fd28cd00360e9800c802b0af4971400d801a006c24b400d8036014403f8027009a005410984e5004a20ec41f88bb106a50dc57d920300d6092c1be80f7001a15d417281110469003600a805100fe009c01284e5107622eca1b8afb009a20fc41a920300d603dc1be824b0426021c00682e504690036043801500a2003403f801b004e0094272883b117650dc57d804d107e20d4901806b021a540c07b837d0496098c33784d3010a11a40dc85a504260454424884d10961974448890d10ee469434d8699081e192413785170ad21e2c22d82f117ad021e028807f09ca009441e88cd09fa180c39d801b001a00541098111246e1c1c04382c5218d021e1689326804b006c03f8051004a48d49048087012603d400d800d00a2122408284db02c6055c8508f128127021c049801b2055024e006915d0029021e03f8051246a006c0068489010e024c800816302ba016448e8f06812701fc0289209003604c2043c07f00a2482414b923502aa006c006802509ca021c41a88cf09fa180c049906509b60f12049c2970e0e024c64992b6810f01fc0289209052e48d40aa80cd0029006e00d81cb00a1006e03f8051002a084c27280bf05ca006c41988bd17b249f4a6d943715f60df412580f70469006e03f80bf05ca06240288087001a0094244883d28ba006c80e816302ba016448e8e4c803701fc02888b104aa18d45858753107a517414b804d001a169404280150426139423484db17aa1b6c9b986a30c06211c00d85012242236c28c40bf810e01fc08d80bf00fe014408d883d28ba0c5c3878703201d046e02880150426139441988bd17b249f4a6d943715f603dc1be824b046a0144419927d002a084c17682a0817f021c028883d28ba02fc80e829f160102fe02888b104aa18d441e945d052e003426d92e2810f014403f80150912021c05f88b9116220e45ec927d00b2098c4a640bf80a2003403f80271a1e0052043c051001a0ecc002407f8236014403f80872aee0012043c00d00fe005404381e31c0a32940d6408780fe021c05f858b1c2502fe03f87070b65021e00686bb0e7601fc00a8087185e4c9a043c6bb0e7601fc00a870f18924c9a006c00d204e014404382e5033a073c0aa80bf09121394a008059004e01340068015004a056446781a5106a348c901806b052e098c08693cb01e9056605e815f02aa13f4a61860302b2115410b820303463c8a0d2c0870912067427280512802016405e82e5039e05a405f804d001a005401288cd119e20f441a920924060a5c13181a505ba0c1c07a41cf80a2009c0268085002a084c2729235107620fc41e88bb106a2334a1b8afb240601aca61824b06fa03dc13788731222458c29e87230b0a0dd433a40bf80a2021c0ce801509121394a0080be834b05540ce800d00a200540669092833b003408dc07f1bf5003604382e504ee014400a9141001a046c0c4819d1b3a0694989844c834b05548a0802f091201647be8bd9055e19a20cec0870236003400a8489017e0b9402891410312055400a8bd911622c2c12a85110c6a067491b899b05e9067600a8213119e20d425981cf29b50626028801504260624a19411b801a0baa05fcca500b100360438051228200bc172808508d202fc026811b059a0a4400688d48237014427281eb010a16a42d786110c0a2c2c45788b911760dd441c943715f649f4a6d80f70496245205fc051010e450405f816902360cec80e411b80a2021c2448f85020b01646528014817f12240288f8500b2450413b807f286620f446694c3017e1b1471f40bf80a2021423484e5286620eca70883d119a0b342d3882f298622ec269933f0a261d4c2448f8500b201fc00a80530566046c08280be82370054109873e817f1b14720408780fe01442728489017e021c08d8155033a418c8478e1f053e058c0ae802723ae1c1c02c8f210c06430406881a3255604a40d284fb1596052a0cec08700a202fc08d807f091205940b480591c2a40040ac804d0bde530a08dc499010e112439d80510236139491a883d119a13f4301804d107e20d49018263107622ec57d866f286e14e404384892802530c3088059219a005432e84430d321e1c86481af09f217e413985fa823709e4043c051039607e408d80bf00a2021c0ce81692039021e028801504261224029820d07de021c800816302ba016478692ab17aa0a5c0c49208810f014400a8213010e0a82106c05109ca05a4141829120020bb42d7927d25422c2a0fcc11b017e014403f8e0102d237e208dc49900a250cc03f8015042607e408d8e0083f30144a19883d119a0b3430881eb00fe381a08dc23904e102fe24c820d017e409c0aa873b00fe014400a802509ca) (ReplayFast.packedGroup 6 0x42ac3f690b104fa0d7c098908d020a1ed46cf8f1c82630adc38c4083a64224e42c0836c80af015c27386b10d761cec0d2940100b1015e016800b0262389c8a380591c56020c9fe883d119a21048a181650c263ddc99f893500ae07b2098c6b1005a1aec39d84e7034a3ddc02c40ff8e1e38aa041c6bb0e76389c0418e1c80af0adc70b40358c3e10f200fc27b039a09ec0058fb50d761cec02b942f05be03fc05984fb243200cc09884df00aa1ac4a2b876d006a369400f405784f6015a035c6cd0155015e0fa86bb0e7601ac925829b108621c4209805680d701ac02c82150d761cec20981ea80d71ac403541eb801602ec74e8217108621c40f58056842f41aca248e9c842b002c9b39022840312b425141f98c2e183487241f580163a320f6c6352a1d07ae08a8e8c83c73ed480a82992009074e14f9582839b002c81841cb85861b620acc70f21bd052638790388237057c78441158536401207bc2bd065d021e36a83b9231500d602a8035039501ae01a84fb00aa4844a2b83cb12aa52ba005c00b00d609dc238407580ea0732035c06b00161ac496684db039901ae0ac81d3010e002c358806b056e09dc07b84f728ae0b74a688d8d27a619f41d0840d04fa0c2207bc00d00161ac453d82b706c603dc42091431076231405d81eb001600340f1903d02ca0b7415b8277050e1aac2758583244a18243d581491ae648e207bc0f71faa3d34a248fe481ef00b47af93fd2075021e00586b100d60adc13b81d3010e13dca2b82dd29a24f4c33e87ed04fa1c641af408780161ac453d82b706c6003407b82dd09f64f4c3ed81eb07a2021c7c08f1f1faa42d4304811b09d60664a7440878fb60adc006802f022a20ec41f88c5106a22cc043927d04c60954184863508464a7436c408787a237346ed80871c5d07ae00690b31fca38b40fa81f881ef02ec005406b82b2191c035800b01ee041616e81b703d903de00690171d5e07ac006901703a63b9400580f7107622ec46280bb03f213eca68866f05ba4f4c3ed8201008e013488f8ddb1c5e065c0824201801a405c77280f7107640f445d84eb091d07e6005800d21d638b4275804d261a53420f6c4f70b3a4f4c4ad94a883d7136c035859707e901ae0068e8f00161ac40f584f728ae01ac006901703a649d413b959705ba534405d93d30cde19dc3f485fd001a03dc41d88411176450c81d8f5f1bfe410c0268935091d07ae03581d3001a3a3c006901724ea002c358959709f6534405d866f03d6135c32d893900864c8456683b90a0d07ae00680f7107622ec81e8dff09d62bea0e9c00b04ee1ac40d2c4fb085103dea2e8091005a3f52035c00b04ee01d2005c06b175e002a07ac1611ca901ae00690070c8e00347db902501ee069400686b10016137c035839d171603d46368223202e13dc1ca81e30b0200346ff9131208620cc3da861524e501ae07b864700162e2c01d84df0d6231b403581752382050c27d83f528ae16842cf81d280d703dc0d280f5001600345c590170d62088c81e800d00d63edc812800d03c637fc134913110ca20cc31a9223083219420f1c00d1ebd074661484f70252060c0d7861f01d6080419881d083a746d432892c9049d072e1e5840481eb4ddc005c00b02b1007e358839501ea1e6c3d0801f0dad03de00580f7001a34441b440ff80664a2402a83cb06dd03de0068c690825037626485dd0df1023699384128017002c0e9808d0d52078c0448412811b084c00581d301123dcc209400b801a401c006800b03d60232005c00d1bfe023400581a5009a136c00686b10d761b8c4309017053e51740789245237e20ec41f82670ea622ec41a8d2729b6124457d80f709d6238a046c00b034a00349f69024801707e4323800d001640940068d11001a37fc09481c10d6213ec00680dd0dee19bc046829f202e071c7db408d809a00bc04691bf01e220ec41f851304da072a06ec04d005e1ac427d9457001a1aec37182df05c23edc32e80ff202e05a414f808b29c24cfc078883b107e144428a826304ce22ec41a84cd2aaa07b469380dd066612441b891eb2215072e45d8835091e1244a6d84eb01ee445a07fc2bd045a007407f400b8c8e002c0e541118d6213eca2b8c29042a0dc2005c1f90d760034005831d049a30e4662804d0221002e04480c724f61ac427d945703f200340058b6b015a1bdc9e9842f002e003c02e867706e204bc3c5820d037e37fc10b829f202e05dca1c4217801a03c4922848b04c618d427581ed1fcd002e04480c724f600341708fb71bfe3d7c026811106660ce41b88459202e0174067829f0882002c53442158f1604bc32e824706660afca3c420d80be003c00b84fb2a761fb43f4835f0e8214c419b80ec8413068c0e241f98c8e0034812800d03d74c0c6ff41d3801a074c80341e38d7630dc12641d383a6015400684bd1f6d074e14d924b108621c402bc03500aa0f2c35884fb28ae10dc09684b52a26074c499827f00ae1bdc9e980b10d1610bc1ea86230af9015e02a84b512664dc401a83cb0d6213eca2b80a5271e078c02b82090205078e0168213006a015435884fb28ae4dc425a95131266098c43782210c6a0c940f186f727a602c4256842f0c6d078e02a8933006a0f2c052938f019e015c5ed80230aa6086a0e9c03500aa0f2ca6e80552a26))))) (q (q (q (ReplayFast.packedGroup 6 0x93c06380af054208540f381f10ac615bc8d884fb258602c400b800f01d102be35880070cba1b5c26182f915f252ac35d800b052213eca2b808d175e2b5410d823103ce07c4057814f03ea0a2a081c297062a13eca2b878b020609fc00f82730c460ab2081c78b09f6515c12480c7059208ac11986950d161bdc8a581b923d2040c1ec42c989f6515c3c5878705921a242ae857307b10b2627d9457049247ac8db869b0de202c44cf8017001e1fac3a081290a4203a40f882c928b5085e0038af9052e13ec35894ab0d76002c1489457011a0aec5d7821701060c5686c8ec32162437c9ed90e4842f13ec38b868b27a60b8435880070cba1b5c2618af905f252ac35d800b0522515c03a8baf006e0b8427d9457049246dc3c5878706e2085c06b85430a42143a10bc4fb28ae0dc402e87410f520d0410b846b24f202ac0a6816d018d08b61168aa90ffe2a92183d4ff20e5085e1d5821684ff13ec9d640dd89a20372046c369011906861d78378832306840c8423989f209fa008c01104710836408820c802b197400a42fb8b3611d2084c77b02110bae1b082ea80f30f8c03c42c189b60b0217ac6550885087e27b821e85e3136c93442ef8ee6230a0c8c19107350bb63b785f680cb53fc03242eb86d62a0a0acc56d02b22a1a03dc2d30d1601ea169c6b106a901ee03d800685a3160c0178605059b05a45624271a74e1bc413842c9a0720a86150903085674a74217842d16d50abe3f984250de90a86308860b21b50a4639d8d6085173aac78a815f21290a0e3c08a4111d509fe0d792a884f3035c085427380b23e2a138c61f25c109be2a1810a83b73a740ed906a84d711aca2a42418482405212fca7514ee1fdc53c4241a00a0a7c74642398a1608e210dc21b042908e6081854c803f007c11c824128c63e5212cc2ef2021095e35894570db21f24315424f849e204440b8aae849f2a2c4048a8c849b16641cf4243871203da10dc80f0435007e00f85371f31090630786071f2508e630b8c1d0c163e6a11aca89100a2aa2116c81510062ac2111c88f276a0dc209ec13d102e20145584221805e2b1210ecb7b15dd067e0d18d010296167c3cd8323033e11aa0fac1f5178e2eb41e08bb88437205440d8be2842f256ca238462842b0854607881717bd0856408880f10122f72106c7f9101e2f820facb1715fa0eec57b41ed94862944529837b148907ae5c88b6907762dba0f1c02f19cd07460208243003a14d20e6c53101d506c60da9190834b1dec5d54159900a2a6209eca8b0ffe2a3a049c0610126127a07ac0f5202d046e217842b0df103d679980f51d8903fe420886b22d102be58388171629025643691f081073f3c12b825910122f9200fc13d0769001e00381cd0d6213cc041811a800f007c00386bb0e760da2049c5510945007e00f800b02363ed203fc7a7074d007e0038b8b0016046c00f8dfd0016046c81980930016001c08d86bb0e7611c40f1807f202a137c1fa8599046e160427d86b128ae46d432887ab08da1cb404a8c6d00b1025627d86b128ae09a435d873b02ce110430985b911ea23dc442886d05e638640ee82cf032e04340f593d28127002c003811b0d761cec238900480ff01fc97b800680ff002c08d801f1bfa1ac40058007023613ec26f83f50d761cec23881e300fe401413480930ca218d4432902280ff002c08d86bb0e76001c238801f00fe03fc705407f8236001c0b782d309be0fd42cf85a100161aec39d847103c6160427d86b10052515c0d291b525c619443d581b103a209a40ac844109f6059c30985b911ea23dc442886d05e648ec1678197015e447c04a807e83a341ac8368167246e0b241d841b18f564254846861311e6144412741a592b6511c1d3414983621fb42fd4131894a523208dc00709be4a7c08d806109e619ec38b84a30f4217c208dc00709e61ac426f929f0b3a48ca08ac42f2539001ea55800703990416030922c810719ec379914b0799001e18a94ab000e002c7da405789ce3dda025c5f5094501260c18406800f52ac003402d9296018c44791150f1631e2003c007001640ca003c1f5005a007c0058057020a020c02981150c261844808826924960a6c41192ff262e210c8df86430c76001c0248871114e144c2d785ad04420ddc1a38849109622241958d79009620b421a839707ad0456005801f03ea015c0828083022a00b40a484fb0d62515c00f800b20da046c02c80c7042e0594a00927b108220f499f84b7228623340f68ac5043a1e2c808881110122a2c93f8a50823713ec35894570d761cec9fa8f091aa6057c3178841107a4cfc2889143119a07b40e882c28107007c0fa8057001604c404186110c8e42c2041c01f020a00b427d800b0106492c4209143053609a401686b123ae4c5c25b800710de18d481189390f5616d4288896081071ac482f906d09ae020c1f8811a826307d400f80570016045630284e7005a04548eb4105801637f202bc02d09f61aec39d800b0d621b8c17282dd29a20a1c37c8057020a014c0d2867d0cee016430993fd02ca210441e884523e24cfc4359143119a1454289863b069607b415b81310fda0d7c81c881103b204bc0cb81eb841a447a098cd6d112a406a082c6b109f60b7437c828729a21aec39d800b034a19f402c861327fa059442091430106) (ReplayFast.packedGroup 6 0x2b1442087ab102221ac6b981d9032e066491c8f3681e700bc56d40c180024092057c02900023d7a04fc4091725023616a807e80031c3c0004087a9fe35d2027c25b083e4952000c001009e00a40038703201e1c0c26d860b000e021c15c80b70812064c332809f001e05f404685c90db21c84055949706221a44041408d816e199400782b9081208b411a838d27f64e4422e4087800e3a5a000c0290c46013c30580070e06023400090811d4e3dd426f8b8b2002117c06087b517be46a460887590fa60ee427a800d20e100063818f67017600040438e050c16139c7b384fd06ba233431a9223015e137c05b82b92bbe10241168f351a0e08d2057ced3077a3ac2043c08717160c6a043c2b70c160d7431a86d923521f243e18087016e2e7c1fc8234810f00346408ec1129e12a433c8734809f013c0148703010e056438180071ece00bc05784e70c16001c079816323aa50ca07bc52309ea0fac8e540f3801a136c84d82ff09ea4fc41a18f1a815f325c31a84e2810f1c0c02784db005200040038f8720ce356c05d800d1c4642bc9f884f51e4e0d0c26d87cd192e05fc0fb83ea80171a6c35086790f0e0f3c3a087c10015015e003902c809f1c0c0148007009e001c7b39049005e015a027c4e71f0e419c86080bb2802388a014c029207a001c081802980521c14043804f01ee00a4043804f01e602bc8038085010e405c26d802909de02ec0b990311bfe3bf4652858f02ba3edc1ba883b28e503ce07980f7a00e4fe474740f3815e405c13b900709de1f7c05e8411284a252422b8197194a3edc77e858f2b5e20ec4628185024e538c2f440af84ee03cc69b80f6809f021c0278c6d1d1d013e04380af04ee021c80380bd08ca0b6416a82b7195e34548f5804f06e102be0579007202e3294acb9583207502be81280878e0600a609d870f000e4104003860b010e02bc09e80290266403a092c125129104ce003813327f23a5a099c4e70c1604ca014c21309ce419c84980bb27f206847118eb70052475a09ec087015e001c0a7813d02b3001c807413d89ce182c00393f902b204ce00391d9194a32f2057c007027a40b480780af18da3a5a057c0bb09ce182c0998e3b015e386a09ec007029e04f484090011f9a067c2e28ea6833f1ed4168413d827a31b40ac413d8176139c3058e05026713f4466883d026648d2043c60b000e403c00380bd08aa1194a288086809f1dfc02e872125d61f0c02791b4810f02f4043813c82b33294741414fa0ce32947ed413b800e4102088c00702071c0c82740f783161f3426d8621190e199a079c4db0f9a062c15b8d7323a103a63da82cc81b723f48a28658815f0a94ac1408d8e0640b2043c159046901fe25481a5044500de01b903880f71c3c382904080eb15649584037801a410a01ac07f072900562ac856d0939002e25f905c800f001ca5586bb00160a4403a80150d6200dc06b82490221005605786b129561aec0058291006e001c8db807b0daa13eca2b808d002a08dc96483f5010e035c124865d0c3e47a401a80db0e2e1a34a3e40af806e1ac406b800709f652ac35d800b0522515c32e86d7098606bc12484fb236e187c17d807929461d043c48371048e0cd49ae827080f700dc00394ab0d76002c14880150d62035c27d9457011a197457c8bd5035e13ec30f82fb2946462c123823e802b1ac401b80d729561aec005829109f6515c0038075049246dc5d7865d057a095c00a80af00f5035e27d82e10bc502be0dd805d0a96369406b810b0246031a03dc65d06e2091c07b4015800e0054261865d236e52ac35d800b05220af427d8257006e01e629f8238806f1ac427d803701e6001ca5586bb00160a4403a865d00f2117c22d838907060e349ae81e5258601e435884fb006e03cc00394ab0d76002c1489457011a01d422f845b070619741c4838d07162ebc12082bb26ba0c5403d80ab03d208b203dc1ef04d501e6a5586bb00160a44003865d006e01d435884fb01e646dca2b8249057a0be4121825707e611841b891eb284e013e06b91e904dd00de05794ab0d76002c14886b109f6515c0038075175e013c03c82b327a60b8401b404f815e13ec00386b129561aec005829128ae023415d8075175e197403d80e90482468418a810305661e5c94e895b2316013ca1386d507ea08242d14103a956002c35d82910d6213eca2b808d015e001c03a91b7175e19749e9813d18220b8406380a503e2242c08186d507ea0ee42d1819f029603541234103800e02bc27d93d305c2242c09e8baf29561aec005829100ea031c3589457011a30440f880a5048219745ea821d029e076c38780f481d302bc00394ab0d76002c1488075175e0af407482b30fe6100a074c0070cba46dca5586bb00160a4415e84fb04ae01ec05782d30d62515c046807504922ebc9e982e101d2007c0638623151229c409e825881d319748f480e90512091c8f5805d0a8609e2074d1e9057a03dc7758f8f147a47ac137407b815e13ec16980070d6252ac35d800b0522515c04682bb00ea2ebc3ac868900f6090409d87d307720c5436a8b7f100a2dda03dc0af09f601ea057c007042e13ec35894ab0d76002c1489457015e01540278036815f001c17c821712b61ac432e8af9052e13eca5586bb00160a44a2b808d057601d45d783150206)) (q (ReplayFast.packedGroup 6 0x9dc016803f0d8a09940b780b70056060402491db0c8232a2024d01b00921bfc7a14049801a1bfc0b090e30952291a01fc02d04ee00fc0038049228204440fd804b2956003402c92af21c1012e13b803f005a012408881fb000e0b7400691410056012c143805903aa05949ff940129c2210425b851110d62b1461490e7102203a41c781d9203a04340cb911f002e003c02f821f01d904460039141208d012601f94ab022100fe0ee802d04ee07940f3803f001a012481b804902e211cc9d18001032251247d64191907a2334a61910e82e3003481b8abd284a064441e88cd2986413a024c47309d250040248059274600047b4404989d211cc05e80490d8a00040cc81a30f260adc22a817106260c44101810d04c6180ca474199801a06640af8f30833350cc41e88cd29864142024c0bd09d211cc55e8411000232bc14b819923b100fe0f3905309d250047b2800d009235c436290e12986233441e94331aa605a4797803f203901260158abd284a07a4466883d116250cc23b851100923bb20f4d4c30e0644320f3d04702764e8c2398001209507960ee802d1d2a00347468473274607860008e9883bb00b40edd1410479063e3c5818e8317062ca7241b98ff21ffc5cc41a1813240d20bcc53309aa165c0bc83e7268d002e254948d0a8215241f581a100160a3c0dc41cd89d2102a0ddd4831ff906e61809298834b003437f8ec083434bac24d91ca82970114a3386570aa2120a016c02d029606840169002834300b4146936100ad067626b86b525ba109a02bc2e9028d00b602b819d005901ee3d2807a8093104409a8048833f0c041818392806b0e9c3d28034833b1bfc381864720a906663029050807f115405e81a3062655bc8f48cdb002e5352011c4a7093e018426c803f041e02dc21f809b095a008a0c9c00d000e40d20c8cd531e0905f613b81fa805b015c016832702ee4d848294177801a40da016c177001a001c016903482ef00b404cc00d2ac500b613b84f3094a126c33d8099229600b20b9c4f500c215242a2806a82bb19ec279894b005a005c16d82af22961bd4268843880970b74892806109f619ec02586f482b3187c8d7414f8002433a06fc3a123d1015e43e80570b8501ee3d38394806f1ee432093b7006e22dc25d931a806f51049db402381be008a014c02926ce053a014c07b029e00dc9d5802880f701ec0a78007006e0564006870320e10566803807b829e00dc003807a829f053c0ac815d001a41bc01b827b05d105760a78709006d05660a7870f006d053e803903f0e1600da092c7d507461f3a05cc33d039900de01b81470d76410c39d94ff017204920a5c00d2009051e0849010827b13ec030867b224a128c37a842f2a190426084905482770034819413989e6548a099c5090a16054208cc00d2069044e13d952c8223003474641098e1a410a081d48d24ae449207fc18323fd03de2c181650c12146a079c6f7023645f2008c01d002103062a98696806700cc4a040af8ef21dd434b409f8c8e0002032c20d167e2f7a000c001207a0444000c00100ca001c089904080cb03cc1a880af000200a407980c10206405c22284db0c1e001c07f8065013e046427a8342813f0a5c017816301222104435813922d101960798029000202bc06080ff000e040c80b810904ee019463580f70231019626d8007081206b43ef8103202e111430781630272027c90981b500ca2df4577941b0b92051c5b68b9d07762dd2032c2772b2e40c42958064813f102404f8be1165e2d340a381e117960edc5df40ff800e040c80b8109035a1114307886302660a5c09d8e8f005e03fc048413b832e06647958951129104ce0818863000e405c08484ef0fbe111426d860f0812052c09d8e550b1e06642f4813311f6525c42a8b0d16fa0d342e483bf17cd04ee0d684ef0fbe040c80b844508ce09dc3078007010a04ec26d8409033204f409986a3292e1b742e48b0c8277326479584f500c212a424e813b0a82472a0a5c00708122f84a4b92e7169904ce26d840916822b3c2e486dd169e0eac1df8b42821311143078ecb02c650cc420886b22d2065c0cc92131e6d040e5c5860f02061f7c13b8c9714f61ad43598103035a042427786a3056e1f343908467026604ec042813c821307cc9248109235a52346b2413d8b1e0664526413b99323cac1f584a90e8504ce15b8c6b0321040e15b80071b1e0642079c0af0c1e000401480070c4603cc80b84450206117c09987b517be46a45f087df208104ce877870520e9040e06080af000203cc0148623020640ec15c800709be10242339017088a183c2c181672afa23b409d87df09de289c5f0882f0dce2ea417e8aa882070304057800101e6405c22280290c46183c08181331d8a058c0d690d128662104435916903ba065c4a4912509520bf49204133820613bc0d681331d1d040e307800721de3b2c2c181670f6a0882079c001015e00a40818007027a188c07981138e0a401a079c60f000e43bc83d858317163b2c0b280f328921eac420886b24b206746508f37032e04340bb80d12472044c0a583df1ae504f683087052171040e5c580c1005202bc0008103035a3a3c277903b026702ec30790311bfe4ffc41d8841118a21ac8a184a90659040e00382b70c1e43bc7658583005e059405d8e3327fe) (q (ReplayFast.packedGroup 6 0x3f2115c00b10c5088e00594648443002c87c421d8016362a10dc00b1afd085e0059016841f002c765420d80163b22104c00b1b05081e0058d808407002c6b14201801636420fcc00b1ca907de0058ecc83eb002c6cb41f38016363a0f8c00b1b0907be0058fe883db002c86a41e9801640fa0f3c00b21e5079600590fa83c3002c7cb41dd801641e20edc00b20c10766005907a83ab002c83a41cd80163b120e5c00b21d9071600590f08383002c87541bf80163b1a0ddc00b21ed06960058f948343002c85b419b8016429a0ccc00b2165064e00590ba8323002c85c4183801643d20bdc00b21dd05de00590fc82e7002c83b417180163db20b1c00b1f31053e0058d14827b002c78f413b80163bf209cc00b1e6d04b60058f38824f002c795411b80163c2a08cc00b1bfd044e00590068223002c81d4107801640c2082c00b20490406005903c81f3002c82140e580163d7a071c00b2081038600590d681bf002c86940d38016434205fc00b20d102660058d64810f002c86c407180163832036c00b1fcd016e0058fc480b3002c7db4057801639f2019c00b1fd500c60058cec805f002c74f4015801631aa006ce8f0017002c0368031000e01c402c803300aa02ec01484b500ae016c00694491082450c0969513017e127c9d5868b0002188c88786c30afd00360388031000e016407c803300b600bc018805308ce015c006800b096a02ec042805900e2001c35d908120e20594a248613291a4eac41d8841108a14e400a9085118a450c2c1833f01c617943de88c90e9e066c3fc851305da034a02dc07100b5016603880310d761cec003800b01320b940198089001a021c25a805909ea127ca4686790a820fac1e787c70f0e14a43b586a9067a072a02cc0710062001c04c800d00b100ce005803100e2001c05f80331d2d02fe018800700e205da04cc0310d761cec003800b01760b1404f901080e31c1c00580bb12b9016e0068031000e01b400590af2756053a02bc0710062001c1c240318062026400581130016026400680bf20de016c4a58056817f002c25580308133551c00584ab013102560148f56812713743f2406d80160254049819300d9025613d806c8127002c036827b013101c689c800a80db002c9b3800b0176015a028c2e50d7600f638581468017002ca9a803c8017001c028800b0b6600f2028c7070079002e00580510e1e001c82b40598e1e43a2028c7070015012e06f81c4808f060c0938331287e153c075403f817a557a01ec00b053a002c003951c805b09dc2788d1725dd002e005803f005a00f4002403f801600b4002800720220034381954c807b40442398000802b13a42739084801700542ca800a806300340d0400b802a00b401582770062001c26d922b007a0034005890503f213f4466883d116211dc23c85110c6a00fca1992bf02c6325c9a48f14807f003423980011d85002e27a806129fe002a01ed22b007a00342398001207100f6915803d000e11cc00080471ed200ac05e8411195e0a5c8df945d23b2144441f860311664c9401f404789d2139c887403f89ea53fc3dd86d1261e19e44a7403da45600f2018c015005a00ac13b804700620034025803f21c23afc27392370c1a23348ec883d11620a5ca19815502c6407479e9174809709dc0168015008e00c40258051209a48dc466883d2866058c80e81551162139c30691d9295605ec26381ba80a352ac2d8404b8a4a4504030804b09ce48dc30688cb118a076c16e81390cf6449429c831f0de9012e4a58ed8806300c408c803100b245040fd81a48063012c01880511ec900c6025803100da52ac1a9406d817a04142088185024e073422b8207297a180c19891d928e20a5c0724031806239c2025d14100965094a5586ff1ce5012e03086ff00950146295806129fe104466d8185024e0d64266404b9d2e0b74916813c808f003401693a3206a00fe00691411d1900f623981e0802b00fc006803d002a001c8489034802b00f401f80b704ee005402384c10231012668c804b1291011e02384f5016e00ec02493c902ea02fa024c0b709ea0184a7f803b00e2041a00ac03f007a005463f8118802b00fc63f8277007e00f40248411016e005415a8cae802b104422b835900c2336c05b894909ea53fc0b791cf23d240740e08181040e1f5400a824f03da05847a2404b837e0d6c03f4049816e13048234047801a02dc9d184c1206900f601f802d04ee00f41518093212207ec02c81d5009252dc02e8047001e005c8f78197016e49ec27d82dd013a0a1c15a8051036a49e488a830f08660e0c0254051801a00ac23381bf047610bc08d830f0dea1a8c131868d00da01444ba88330c82513c7ef4093a12204ea024d4b700ba003c00b91ef032e424400680b7228e06f4024927b05ba0a1c1b89115061e0e0c1c8843303aa0164025d48701ce03b40aa8511012a0762024d091206500f601f8049009602dc049803d07924f2425f86ff02ea003481b80bf80c225240b9806b093a128c0708100812700b401f80490096003405b82770dfe021c088817100c213d4038c07109ea018401d817501a249bc05f84ad012505c6006805921c63f84320835c8223003401d9037020f018427a894900d6041c10081008097003437f85d9206e0184a994049807e02dcaf5803f0ff6) (ReplayFast.packedGroup 6 0x4140138053020e055409d84ed01fa355a096d33700e2046403c802d24121c141008087032613b407e8d5727ea04b2091d30300b103f625c883f116620ec45d8027009a11e498184770406562a078c005052a064a03cc01909f200cc03c879f0b364c84060c1e9017f091407c4079806601e43bb8277252e255a038c0330eee006427c807102221644a11879f0fe2541400784d50b2213e4a11827700f2149c9cd8291090e062c9404071835e01c405f81cd0c3e02d492840bf835e13e4910800c80e300cc00c81af00e20184a8287f10b360562038c0c100e2030c0ea407180e200642c8861d252614e406181d9017e076c078800480e309dc36280708183030408840f189b608b438d40c185ca03f400c8277058900ce01980c3022500ce00c8253035e187c2fd854525c2166c268822f23f6030c03c9337023209dc15680e10066052c0c880050b8a093436b86db041e0a5c15e80f12592462c13181d08067006430f82ad035e17ec2a280e1045e4cdc08c80330182319410740c1a6064d7c0c840a7982203e2015c02b0e36124493e847708f2092ca26401984ee187c05387e9035e47ec09180c100f20062053c1af23f6048c06092e10b36166400cc0a70031048e003914701fb001408240f78eb21f3a060d147000e001408281af0c3e47ec17d807904ee4a5c0d7807905f609dc30f91fb29ba4e9c16f91e901ee13e4257937b046a12142618677018217e207bc61f23f6004c94b85d70469029e02e800f002e06bc30f91fb09f204d405382770691029e30f87ed029208bc2af80a68033006400792972506454411a40d1883a0f8401a40b3837a34a2058c12f23bd0116331804525c902960658609069d025605180070129028e01d87b30225020600080f8804b05bc07280a50f564bdc0828081075e137c012802b0146059c01d91c102ea4f44068933d075a09042c085110b7623c445984768147028c08840a582ea137c04083af23824f441d6859f0b4200ec0a182a3029e46d432840819716085a014c025042e046401480b3031a0292014c025042e056c6658119005203dc091811901020aec156800102ed02060068081023202ec733811102260464014851101fa02c20adc1190052056c295811082b700340ad8119005214440e48105286621048a1813b26ae185407c41c9823214bc01441459b621ef2040c119010203dc014408f83e6087437e81f4810304640478105001a020408881650052050628894e0810304640128081042d048e08c8029000e03de61f852f020901de03b82f2804b009408c4099a9fe0262012c0250d520162058c0f702010096012852b0052046203ed3af020900960888119004a02ec10983af26ee0b0a012c0290a5e041461f8025001a02ec014852f020a30fc012807d02ce14440f140a5a25e4a1c0ff810480fb0ebc62b8299005d01561f5841b05c500a6014805500f9025615680e280fb038c15682ba80ef111c07c4055800e30fc082403983c218240f34029a7de00e401480550962120442984bf098a12c403b80bb028901de97480390df20294a2b807c80ab00a4217877702464ba477484b104c100a601c805500ee2dcc258848110a612fc26180b100520254128825d114205042fc85610d3d050603b8039096212040148055097e02c45b98853012a0944450825d0ae21a7a04ac0bb097e015405886ed058e130c0a082e3085a08bc30085590ab603e40e791b316fa2aec5a081c90129073e37682c716f500a602a80390176399c03b84b1090212fc05880ab16e6214c37682c700520a4c1b2804f0fea073a149c055007202ec73380770962120425f80b116e6214c37682c702820b8c21681cf817600a40a38623003e2e4c4028b7880ef12c402a803900ee447c16f919102464ba490e81ce80ef015488f82df09f602ac8c8812325d200e403b8481098a0a4ca2b83708247399c05d802900aa4794258812311421a4462784b10246151c2bd42bb8176044a15cc139035a049a15bc52501c10ace292818280d702dc9e4817500d50abe35280e2855b1c1407c406386b60d9c031807e85571bf409642a7abd6085a152c3d50f16106a0aaccb10275039e073815501d90a8e26584d107590a8607c858328890a762c2858711250a46160932e851714940f442038ee21dcc2498202851312bc26584c526f612043cf95d484ff147cae64021895e1354310922f0a4e18d4327865f004216ac367427b842e09e60f482ab0019012e0d1956f0f2605b422a804b03f903ee07d822084e70834292820e819706940c180cb01bd09c607a800c84df0a7c5ac426b8fd2062613b84af252e09ac0c4841a84d709dc88a92971b0d09962ce936c823f047c097935b05ae498a0aac1550a2211ea077c0ef24de090443c8b32835723dc43681aa84b7115410b403d85ca00f212cc24702fe147212bc72f29f501c60148070849f1cbc95d42478b2e0e52121c3ff07290906077926f28e908fe48b949883f305340a983c707d1056e0ad816503f104268d9810881e70a1c079414b8ef6052a0aed4bf02b900de1538036809f0bf4027409f8bb2027a051cb8b014501e62cc8078847b0d6417542398b3e2afa11ac4af0bd5087e143821e84230e64108423389f20d7a118c15f012108b69b988bc81eb07a418681048017002c07a40fd8016)))) (q (q (ReplayFast.packedGroup 6 0x15401a93a30fea523433c806b007209ec037838b05ee02bc24a8057009e097a037c033095209dc0118523129e19fc03084f5019a01fc3c580fd00c6015401c93a30fea19e403280ae80d702dc9c140658106304402bc5c7005900e608f8176806b14ac0114033a956019416e84fb0046165c019803500721be435c86f50cee0a1c0038277235a015c9178953250208e40bf813280af0b740118597006600d401c86f50cfa0a1c13b80651afa49e427d86f90d7219dc003810500ae4a04228807280af008c16e82870b2e00cc01a80390dea19dc27d86f90d7209dc8d6810300ca35f40da91150cfa49e403586a30f56164c00380af00e204dc228838b042e1f441ee854d0af20ca400b846b1f4609e40379141027e015a038c2dd050e09dc27d81030046165c0328d7d036a4454019803500721bd433e927900d61be435c807123ea0c242b78557033e0a043b1814a80cb0b7427d80230b2e00cc01a80390df21ae437a86770cfa0a1c003827722d646b4038806500e601e43e5890b0652005c0d840798b921ae413b82dd050e13ec0818007247a1f4406c823907421f642ab82a480e74a043af866d0d0e54fa032d22f0cbe1a1c03240718046164c019859705ba00d401c806b09f61be435c84c5050e001c13b8c1104b2021c1ee8953020901ae16e84fb0046165c019803500721be435c84c5050e001c13b875900d609643e84065874a0c2201cc7f3022a35f201ac03304ee0b7414384fb0206008c2cb8039006a019426286f925221fcc33e86830d1235f40da80ae80cb0b7401c8035050e13ec0118277048e1ae435b806500d70b74143802304ee15643c38281029500e60118593000e021c0bc8104806b00cc16e828709f6008c13b8039006a091c35c91570dea19f4035841d074e114409a406ba2b6008a032d1ad0dd500d601982dd09f6008c26280350df100e60118083006b1fcc8ad403385ba008c27d8597036e186c90f838712621fa400b80788047008c27c81b70b3a00cc00382dd23de447c6c68017029a00d408284e100f6034404380790fda09941d086010faa15640414035836e0b7488f800f04ee167427c9207020609fc14486f901ae09aa019c17500464e8c0834023806a008c065809f01f1008e01a80230066007c05d811902a60194139858300d6085c2258451017e09dc07d803909ea0184046406b804e05a431680e903c900d60118033003e188c13b84fb000e0b74143810301ba01ac37a86f90cfa1314039835708a20e0c03887d5042e00d4a3f8c3c810f07948a081f680e709dc93c83710896107471485d080e30d5c22883830faa085c01a827b03d501ae13b82dd050e13ec00391570fe6108c18c8125014211441c184e1042e0094181827903d5009616e82870d560dcc1654023806609dc01280b7004613ec16e8287296e027493d810300e6037400b800f056a2ef409b821700d61fcc050809702a101ae27d801f0c461be4262809b01a230f2011c0b7004a00cc3118277013201c427a8061129e12a4a4685490046252411e8073253219e4152838b071a0844035940280e300940a4406d835a021a032c12d039500ce053801f0c4609dc05d8119013200cc0e081a5040e08240dd8065037e4ffc0b288431076210449188bb2286032c00382dd02ba079c06f87b119fe16f40269141096e12ec28881050bfe12bc0368223282a15fc36780710a7203dc31c829d092608fc5d340cb837609dc0658153129e12a4a468549000219fc32d80cd015d01960dd802503ce019437e818280cb02dc13b84fb05ba47bc081816680670264053862304ee02ec08c80652956253c254948d0a9219e433f80cd0fea44541b880af0f1608442bf872b0a2200cc60881f7038a045c0b1403384ee009401180332711045e0138144819b09dc1ab82d9060d019607c8099014e007c3118277013e019460882152352095c94e879702960d9c3b08da880cb027c04c82770f0e01943f980cd0fde0f940a581b50e7a045a066c3810fe61e2c04c801f0c4616843cf814322ee049409780fb019a1ec405b8aa6819b03ec066852502b104963cf827709f64a443f5867d026903362578689020a4a440a7827280cb1e1c311809f003e049403240a7819a0b7407181ad020e188c06682dd28a212a4a468561014d047e29281e4819b03e40668561023e15cca4680cb02b605d60d680e2819b007c3118215182204548d48797223e001c3e7800f0faa1d843b180cc82cf06d48fa415b810e027c0aa4159803e188c0bd822102ee1ec45fb411f8ad6158411c809904ee13ec3c3923d02961be43f5811e81ef13ec07b87970d721be20aac2b701f5054e15981e6829f450407d414b8e8248f433b929082070d6c1b381b3133d00e605d8119039603ec11081e103ce00e425484ef27fe24040814149817e03ea0a1c1b3277d04d693c899e825f05ec0d680d2825b14940bd4033816e1f9415884bf1e6a00ca04cc099035a15540f940fd813206b40f940f181c603160d68106815f02bc2c640c380ba06cc05540b5804e031203cc1b70b3a054c27c9207068a09f40fc83a680e31edc31f86ce806709d4188402d877244f200cc019035e13e401980c3005a02d4563925f16cd00b6006801901c6030c089801900e24cdc08c80c300f203c40168033274204b414f8217034e) (ReplayFast.packedGroup 6 0x4f7c4209143108621c415491390232009c00c800b00060434192957100a2007c01680350046057ca8c40098012114a01bc009028d00d60049010800b002400240338012031a018c00903b900be00481d8805b00240ea4023801205ca010c00902e1007e004811a803b002480140158012044a009c00900b5003e004802e8017210c112883e801300240be800f0016002405e82770822070c023948c8017085c00480bd001e09dc20884570032008c044801522be002c0888101002623b4abe80f88027038c0048019001e040427780bd1292065c46282a0801f003c009864703d1004e00480190102002407a8022801f003c2348106801f003c00480230d7603d429785ff2a85003e0048023061a003c05d8119004e00541548013024e03840cd86a5095e03248f6883b0462034a009c02305520024186800f002a02ec08c801d027206442c793af02f605dc0af86070025007601182a90426002418680bd0176046401380150d4a007409e8da12106066441d8230803b1a9400a82ab095e008c00480bd003209dc05d8119004e022400a9083123e20ec01080910016057c07f852f26be04a410d8017019e00442bd84bf0b95004e3d880b4801f002400c8100801303940048015027500260048007002500260f48013005a0164011815701760464013808b1076449c0188ab900122104435884310e20aa400e8105008614bc00780bb0232008c0138957275e18d41138325003e0862018c00f003a041405d81190046055c013808b1082450c9d781c12b7206ea016c01d004b33ac082401da282008a009c0e30dc60314009828b094a00540988541296613d407e827709ae067432d841504861b5a009c013020a009400e8100804b008c00a92bf0275007600a813b1076231407c84ef0fbe183ca9e4013a74603c4007c09904ee0b74018800f01ae4a4433e8232801f09dc04c803100260b74003800f046609f402f824923ba19f400e8025269e093cac3402585ba026413b8031001e08cc33e827d0d6e1ae42628013020a001c27c8023002a1d043c386990c6a1d940169141267e4e6c250400f8d6e1ae42688277013200c4009802505ba13e400a87ed29ba06f400b800f1262180430d8a850a7e155c2ac874100661a841828431075603e404183ed017100ce08280230c6a1d9c07340138026537406b800f2505004e16e84f9046609f44cf836b00be47740798013250500c604c827706b60d5c3c5828f006200cc257869f083619dc01a40338062144414782dd00660c2414b8023237e0412018c28f05ba00cc18482970f160d641ad93a3013209dc0038023011202ec08c8031020a517441f88351166450412a81ed0c6a536c08680b10726087c16540318f160d5c1ad84f9095e106c32f803700624a0c46f923c806f0d5c1ad87e92a760622019c28f0f160d5c1ad8277013213e42289487006612bc34f841b0cee197c01a818f0af614fc2f6923d006100d696d847d046d00ce228802301120054115810502820094181845106ae521c1c1878b0066005c00780ec80670b7488f8c4300460224003827b002a03ac0ca861b05ce03e2012c09904ee0b7400384f90046022400a8da5016608f47d18233002e1aac8fa828f07220a5c1c1822b059600949ae81050c6a3de4288908680630b7437c40238046003401887fb002a04ec011800d006202dc6208023001a0414018803b241604440188c65097e060401d920b030e085c0f480b702c21ee402c8641006e04a428880ef01d61f5407c801726ca082ca5b80ab28d62ce2018c0b70062005401984f5047a09dc0308048806300e40198099016e09dc018809329be0c2c0978105120a03ec1a780350b06029401f88ed0a0a0a9a018c1e9006203c201fc467055e0f4a018c0390066026405b8277002a02ec08c82dd23de52dc93d803100ba0dc411d842f061e1bd4343866f0d1a2204082810709d62bec45e88b1227e016201cc101006700cc9d180f0806b005415c403383d2005405b84f9047a026413b80b31b4a0dc416e8033042e47bc0cb80f9027600d488e8110806b03940d595b8806702dc1c8403186b64dd2011c2e50146003200ac03504ee008c0b78033034602f400c804b025205b400a81f5043607c401881fd01b6096a01ac285004602f401a82d9089e0c3a01ac023017a32940d1956f04ee07ec01a8caf0072023c1b84039804605bc65280bd018612fc0228270806b0a1413b802303f6068c05e956f284a00d402e812101aa02a408582f700ea08142ab81de806b008c652816f006a198c13840358046006413b81fb0fea00cc6528285017a50343ea816f034655bc09580af06e212bc22b878b0106075a019c033004609dc0fd80c08067008c05e8c45099629ec01f4023806600d401c802304ee013c0718033006a06b40aa404f858a4fb4000403980da05da01ac03301fa008c13b84f50a46253c254867f019a018c01a803907d602ba01ac04f280e02dc01a8277129e19fc03084f5019a01fc3c593a300661fd403184a9291a19e4011852301fa02bc1f5806508a20e2c181827b092a015c0dc8b9b10122e72027c277129e19fc03084f5019a01fc3c5803301fa018c9d187f5095219e4011852300aa013c3e28451010600e2027c4a904ee008c291894f0cfe018427a80cd00fe1e2c01980fd00c6)) (q (ReplayFast.packedGroup 4 0x31cc9ac947d042e48ac115832508820a7c48283db114a50dc57d87910c4a0bba008d3af001f33ac082800f00220444002865d0d76014c00580e50052084c0138085009a05949fe933f29c2210c41d883f1082144428988a7117620d4459886b24fa536c015826304da099c086810f0ee60afca3e8217064a110414f83db114a189c2d694b1050648ea008c213001603940148027005a00bc0b293fd09da20ec41f88bb106a33ac0828005267e538493e94db15f61aec338400f800e0014012400b801e0094005400f82520064005800f000a31b400681c7042e0054088810103a603e2007c00b001e0044082400f801e006a008c1850016010400c8489000a14ac3108129023a3ab48c78229253605ac178801125e60bd2005c4890016008c082800509b6061400c852b0c4204a44928d0d1e32173c0d493652b41008e9d7800a801f0c8c18e946080170054007800b2272046400fc1230209003e005800f003e31b4006401f800a0682007c00b0d760014082400baa72002c0078647007a0832005d139023200640058647039600c40f381ef04d20a6c925884310e214bc4ab81290c6a079400180db064a10ec10b400b92ae18d400580138bbe004a005c0432272046400c93df1082450c0058269005a00d401193e90f62181c6cf801e8017) (q (ReplayFast.packedGroup 3 0xa40338005000e028c0198009129d002e005936127460202005c005020a0a34084400380164eec001400b820a001404a8003801a002c0728029001e005400f800f0006191c00981ee8007002c0728029009a009c00a8269249620fc41a8069021a210c43888850536010c033808900664d7c2978957097e18d4001832501da005c05682cf00ed003e008800f000e001403e4011801e002c0728029002204140028015003609bca2e8217052e1f34acf88332bc9006e00a800b00220414002805301ca00a400785a50082009c0448489108620ec41f88a7117620d4459927d29b611dc12a8263021a144431a8753057e) (ReplayFast.packedGroup 1 0x6041c0058009003a00140038019000200d2004c00b26c20a34018802f0dfa00da003c00b0042)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33783 : (runProg 6 (evenMask 217) (s33783,get4 s33783 0) p33783).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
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
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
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
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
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
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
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
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [24, 58] 0 1 (by decide))
  have Z5902 := (m.poolC false [20] [24, 58] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5930 := (m.poolC false [45] [24, 58] 0 1 (by decide))
  have Z5951 := (m.poolC false [63] [24, 58] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 20] [24] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 63] [24] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6297 := (m.poolC false [15, 20] [24] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 20] [58] 0 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [58] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 20] [24] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6401 := (m.poolC false [20, 23] [24] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6407 := (m.poolC false [20, 29] [58] 0 0 (by decide))
  have Z6408 := (m.poolC false [20, 29] [58] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 45] [58] 0 1 (by decide))
  have Z6429 := (m.poolC false [20, 46] [24] 0 0 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6437 := (m.poolC false [20, 53] [24] 0 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6445 := (m.poolC false [20, 63] [24] 0 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 46] [58] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [58] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h36 h38 h52 h56 h71 h74 h85 h104 h108 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u10 := (R u74 Z459 74)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have good : Claims4 f s33783 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3271,(R (R Z7567 u21 21) u85 85),(R u1 Z3 1)⟩,⟨Z826,Z4532,Z826,Z826⟩,⟨Z1546,(R Z5787 u36 36),Z1546,Z1546⟩,⟨Z2434,(R (R Z6812 u21 21) u85 85),Z2434,Z2434⟩⟩,⟨⟨Z192,Z3539,Z7676,Z192⟩,⟨Z1026,(R Z4843 u8 8),Z1026,Z1026⟩,⟨Z1760,Z6096,Z1760,Z1760⟩,⟨Z2646,Z6956,Z2646,Z2646⟩⟩,⟨⟨(R u91 Z550 91),Z3757,Z7835,(R u91 Z550 91)⟩,⟨Z1239,Z5131,Z1239,Z1239⟩,⟨(R u57 Z2070 57),(R (R Z6405 u21 21) u85 85),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u56 Z2863 56),(R (R Z7327 u21 21) u85 85),(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨(R u74 Z708 74),(R Z4032 u8 8),(R u74 Z708 74),(R u74 Z708 74)⟩,⟨(R u27 Z1404 27),Z5474,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2276,(R Z6609 u104 104),Z2276,Z2276⟩,⟨(R Z3074 u52 52),(R Z7445 u104 104),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3321,(R (R (R Z7587 u21 21) u85 85) u128 128),(R u65 Z33 65)⟩,⟨Z904,Z4656,Z904,Z904⟩,⟨(R u91 Z1585 91),(R Z5951 u128 128),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u108 Z2474 108),Z6845,(R u108 Z2474 108),(R u108 Z2474 108)⟩⟩,⟨⟨(R Z298 u69 69),Z3595,Z7720,(R Z298 u69 69)⟩,⟨Z1110,(R Z4876 u8 8),Z1110,Z1110⟩,⟨Z1815,Z6274,Z1815,Z1815⟩,⟨(R (R u116 Z2699 116) u120 120),Z6976,(R (R u116 Z2699 116) u120 120),(R (R u116 Z2699 116) u120 120)⟩⟩,⟨⟨(R u108 Z598 108),Z3813,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5163,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 (R u74 Z2147 74) 108),(R (R Z6432 u21 21) u85 85),(R u108 (R u74 Z2147 74) 108),(R u108 (R u74 Z2147 74) 108)⟩,⟨(R u57 Z2925 57),Z7356,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R Z750 u7 7),Z4172,(R Z750 u7 7),(R Z750 u7 7)⟩,⟨Z1476,(R Z5550 u36 36),Z1476,Z1476⟩,⟨(R u101 Z2322 101),Z6666,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z3143 121),(R Z7478 u128 128),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3376,(R (R (R Z7610 u21 21) u85 85) u104 104),(R u74 (R u65 Z69 65) 74)⟩,⟨Z932,(R Z4754 u8 8),Z932,Z932⟩,⟨Z1620,Z6018,Z1620,Z1620⟩,⟨Z2560,Z6876,Z2560,Z2560⟩⟩,⟨⟨Z391,Z3651,Z7757,Z391⟩,⟨Z1141,Z5005,Z1141,Z1141⟩,⟨(R u101 Z1890 101),Z6312,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u56 Z2757 56),Z7007,(R u56 Z2757 56),(R u56 Z2757 56)⟩⟩,⟨⟨Z642,Z3861,Z642,Z642⟩,⟨Z1355,Z5221,Z1355,Z1355⟩,⟨(R u108 Z2198 108),Z6494,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u121 Z2945 121),(R Z7387 u128 128),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z777,Z4312,Z777,Z777⟩,⟨Z1510,Z5656,Z1510,Z1510⟩,⟨Z2365,Z6728,Z2365,Z2365⟩,⟨Z3192,(R (R (R Z7500 u21 21) u85 85) u128 128),Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3463,(R Z7644 u104 104),(R u71 (R u65 Z127 65) 71)⟩,⟨Z985,(R Z4782 u8 8),Z985,Z985⟩,⟨(R Z1657 u128 128),Z6062,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u116 Z2582 116),Z6932,(R u116 Z2582 116),(R u116 Z2582 116)⟩⟩,⟨⟨(R u74 Z497 74),Z3716,Z7788,(R u74 Z497 74)⟩,⟨(R u71 Z1194 71),Z5090,(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨(R Z1957 u104 104),Z6356,(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨(R Z2805 u120 120),(R Z7036 u128 128),(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨Z681,Z3891,Z681,Z681⟩,⟨(R u91 Z1384 91),Z5392,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2259 108),(R Z6570 u104 104),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 Z2978 121),(R (R Z7417 u21 21) u85 85),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z806,Z4424,Z806,Z806⟩,⟨Z1529,Z5737,Z1529,Z1529⟩,⟨Z2392,Z6790,Z2392,Z2392⟩,⟨Z3233,Z7537,Z3233,Z3233⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u56 Z3275 56),(R (R Z7572 u21 21) u85 85),(R u1 Z15 1)⟩,⟨Z830,Z4552,Z830,Z830⟩,⟨Z1550,Z5805,Z1550,Z1550⟩,⟨Z2439,Z6819,Z2439,Z2439⟩⟩,⟨⟨Z247,Z3564,Z7685,Z247⟩,⟨(R u116 Z1030 116),(R Z4852 u8 8),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1765,(R (R Z6241 u21 21) u85 85),Z1765,Z1765⟩,⟨(R u116 Z2681 116),(R (R Z6960 u21 21) u85 85),(R u116 Z2681 116),(R u116 Z2681 116)⟩⟩,⟨⟨(R u91 Z558 91),Z3776,(R Z7842 u128 128),(R u91 Z558 91)⟩,⟨(R Z1249 u120 120),Z5141,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u121 Z2102 121),(R (R Z6410 u21 21) u85 85),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u56 Z2873 56),Z7334,(R u56 Z2873 56),(R u56 Z2873 56)⟩⟩,⟨⟨Z712,Z4080,Z712,Z712⟩,⟨(R u91 Z1425 91),Z5482,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u37 Z2285 37),(R Z6619 u104 104),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u116 Z3093 116),(R Z7452 u128 128),(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3339,(R (R Z7592 u21 21) u85 85),(R u1 Z38 1)⟩,⟨Z909,Z4672,Z909,Z909⟩,⟨(R u91 Z1592 91),(R (R Z5977 u21 21) u85 85),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u121 Z2516 121),Z6854,(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨(R u71 (R Z347 u69 69) 71),Z3613,Z7735,(R u71 (R Z347 u69 69) 71)⟩,⟨Z1114,(R Z4888 u8 8),Z1114,Z1114⟩,⟨(R u116 (R u108 Z1852 108) 116),Z6288,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R u37 Z2708 37),Z6982,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R u108 (R u74 Z604 74) 108),Z3828,(R u108 (R u74 Z604 74) 108),(R u108 (R u74 Z604 74) 108)⟩,⟨Z1329,Z5172,Z1329,Z1329⟩,⟨(R u108 Z2155 108),(R (R Z6441 u21 21) u85 85),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 Z2930 121),(R Z7361 u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u71 Z755 71),Z4244,(R u71 Z755 71),(R u71 Z755 71)⟩,⟨Z1496,Z5571,Z1496,Z1496⟩,⟨Z2333,Z6678,Z2333,Z2333⟩,⟨Z3155,Z7486,Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3432,(R (R Z7621 u21 21) u85 85),(R u1 Z90 1)⟩,⟨(R u27 Z941 27),(R Z4759 u8 8),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1629,(R Z6028 u128 128),Z1629,Z1629⟩,⟨(R Z2564 u52 52),(R Z6883 u128 128),(R Z2564 u52 52),(R Z2564 u52 52)⟩⟩,⟨⟨Z406,Z3670,(R Z7762 u128 128),Z406⟩,⟨(R Z1145 u85 85),Z5065,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u101 Z1895 101),Z6328,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u56 Z2766 56),(R Z7013 u104 104),(R u56 Z2766 56),(R u56 Z2766 56)⟩⟩,⟨⟨Z648,Z3866,Z648,Z648⟩,⟨(R u27 Z1367 27),(R Z5270 u36 36),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u108 Z2205 108),Z6534,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u57 Z2949 57),Z7399,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z783,Z4328,Z783,Z783⟩,⟨Z1517,(R Z5671 u36 36),Z1517,Z1517⟩,⟨Z2371,Z6768,Z2371,Z2371⟩,⟨Z3202,Z7507,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3471,(R Z7652 u104 104),(R Z162 u8 8)⟩,⟨Z1001,(R Z4802 u8 8),Z1001,Z1001⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z6070 u104 104),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2586,Z6936,Z2586,Z2586⟩⟩,⟨⟨(R u74 Z507 74),Z3722,(R Z7796 u128 128),(R u74 Z507 74)⟩,⟨(R u56 Z1208 56),Z5096,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u37 Z1961 37),(R Z6370 u104 104),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u56 Z2813 56),(R Z7299 u104 104),(R u56 Z2813 56),(R u56 Z2813 56)⟩⟩,⟨⟨Z691,(R Z3988 u8 8),Z691,Z691⟩,⟨(R u91 Z1389 91),Z5436,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2263 108),Z6580,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u121 Z2982 121),(R (R (R Z7422 u21 21) u85 85) u128 128),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z813,Z4448,Z813,Z813⟩,⟨Z1534,(R Z5754 u36 36),Z1534,Z1534⟩,⟨Z2406,Z6794,Z2406,Z2406⟩,⟨Z3251,(R Z7543 u104 104),Z3251,Z3251⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u56 Z3279 56),(R (R (R Z7577 u21 21) u85 85) u128 128),(R u65 Z21 65)⟩,⟨(R Z878 u85 85),(R Z4572 u36 36),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u27 Z1554 27),Z5851,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2449,Z6826,Z2449,Z2449⟩⟩,⟨⟨(R Z272 u38 38),Z3572,Z7694,(R Z272 u38 38)⟩,⟨(R u116 Z1034 116),(R (R Z4861 u8 8) u36 36),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R Z1789 u36 36),Z6257,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u116 Z2688 116),(R (R Z6965 u21 21) u85 85),(R u116 Z2688 116),(R u116 Z2688 116)⟩⟩,⟨⟨Z582,Z3784,(R Z7852 u128 128),Z582⟩,⟨(R Z1253 u120 120),(R Z5150 u36 36),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z2117,(R (R (R Z6418 u21 21) u85 85) u104 104),Z2117,Z2117⟩,⟨(R u56 (R Z2881 u52 52) 56),Z7340,(R u56 (R Z2881 u52 52) 56),(R u56 (R Z2881 u52 52) 56)⟩⟩,⟨⟨(R u74 Z716 74),Z4128,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u91 Z1429 91),Z5492,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u101 Z2304 101),(R (R Z6625 u104 104) u128 128),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z3112 57),(R Z7460 u128 128),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3351,(R (R (R Z7597 u21 21) u85 85) u104 104),(R u1 Z45 1)⟩,⟨Z920,Z4700,Z920,Z920⟩,⟨Z1603,Z5988,Z1603,Z1603⟩,⟨(R u121 Z2532 121),(R Z6860 u104 104),(R u121 Z2532 121),(R u121 Z2532 121)⟩⟩,⟨⟨(R u71 (R Z352 u69 69) 71),Z3633,(R Z7740 u128 128),(R u71 (R Z352 u69 69) 71)⟩,⟨Z1133,(R Z4902 u8 8),Z1133,Z1133⟩,⟨(R u108 Z1859 108),(R (R Z6298 u21 21) u85 85),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u101 Z2729 101),Z6990,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z608,Z3837,Z608,Z608⟩,⟨(R u74 Z1345 74),Z5180,(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u108 (R u74 Z2159 74) 108),(R (R (R Z6448 u21 21) u85 85) u128 128),(R u108 (R u74 Z2159 74) 108),(R u108 (R u74 Z2159 74) 108)⟩,⟨(R u121 Z2934 121),(R Z7369 u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z760,Z4260,Z760,Z760⟩,⟨Z1501,Z5595,Z1501,Z1501⟩,⟨Z2345,(R Z6706 u128 128),Z2345,Z2345⟩,⟨Z3172,(R (R Z7490 u21 21) u85 85),Z3172,Z3172⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3439,(R (R (R Z7626 u21 21) u85 85) u128 128),(R u1 Z104 1)⟩,⟨(R u91 Z967 91),(R Z4765 u8 8),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1643,Z6044,Z1643,Z1643⟩,⟨(R u116 Z2571 116),Z6921,(R u116 Z2571 116),(R u116 Z2571 116)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3692,(R Z7770 u104 104),(R u74 (R u65 Z437 65) 74)⟩,⟨(R Z1170 u21 21),Z5073,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u101 Z1901 101),Z6342,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2788,Z7024,Z2788,Z2788⟩⟩,⟨⟨(R Z669 u69 69),Z3875,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u27 Z1374 27),Z5320,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u108 Z2251 108),Z6548,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u57 Z2953 57),Z7408,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z796,Z4360,Z796,Z796⟩,⟨Z1521,(R Z5710 u36 36),Z1521,Z1521⟩,⟨Z2378,Z6779,Z2378,Z2378⟩,⟨(R Z3206 u128 128),Z7512,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3495,Z7658,(R (R Z167 u8 8) u36 36)⟩,⟨(R Z1013 u52 52),(R Z4806 u8 8),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6081,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2606,Z6943,Z2606,Z2606⟩⟩,⟨⟨(R u74 Z511 74),Z3745,(R (R Z7807 u104 104) u128 128),(R u74 Z511 74)⟩,⟨(R u56 Z1219 56),(R Z5105 u36 36),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u101 Z1995 101),Z6381,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2850,(R (R Z7307 u21 21) u85 85),Z2850,Z2850⟩⟩,⟨⟨Z700,(R Z4004 u8 8),Z700,Z700⟩,⟨(R u91 Z1393 91),Z5448,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2268 108),Z6592,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7429,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z818,Z4472,Z818,Z818⟩,⟨Z1538,(R Z5761 u36 36),Z1538,Z1538⟩,⟨Z2420,Z6803,Z2420,Z2420⟩,⟨(R Z3259 u128 128),Z7555,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3283,(R (R Z7582 u21 21) u85 85),(R u65 Z26 65)⟩,⟨Z894,Z4612,Z894,Z894⟩,⟨(R u27 Z1570 27),Z5894,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R Z2460 u44 44),Z6836,(R Z2460 u44 44),(R Z2460 u44 44)⟩⟩,⟨⟨(R Z294 u69 69),Z3589,Z7702,(R Z294 u69 69)⟩,⟨Z1106,(R (R Z4867 u8 8) u36 36),Z1106,Z1106⟩,⟨Z1811,(R Z6264 u104 104),Z1811,Z1811⟩,⟨(R (R u116 Z2695 116) u120 120),(R (R (R Z6970 u21 21) u85 85) u128 128),(R (R u116 Z2695 116) u120 120),(R (R u116 Z2695 116) u120 120)⟩⟩,⟨⟨(R (R Z591 u10 10) u44 44),Z3791,(R (R Z591 u10 10) u44 44),(R (R Z591 u10 10) u44 44)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5156 u36 36),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R (R Z2140 u10 10) u44 44),(R (R Z6426 u21 21) u85 85),(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,⟨(R u57 Z2917 57),Z7350,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z728,Z4148,Z728,Z728⟩,⟨Z1457,Z5506,Z1457,Z1457⟩,⟨(R u101 Z2313 101),Z6654,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z3136 121),(R (R Z7467 u104 104) u128 128),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3359,(R (R (R Z7604 u21 21) u85 85) u128 128),(R u65 Z65 65)⟩,⟨Z927,(R (R Z4741 u8 8) u36 36),Z927,Z927⟩,⟨Z1610,(R Z5998 u104 104),Z1610,Z1610⟩,⟨Z2548,Z6871,Z2548,Z2548⟩⟩,⟨⟨(R u71 Z384 71),Z3641,(R Z7746 u104 104),(R u71 Z384 71)⟩,⟨Z1137,Z4959,Z1137,Z1137⟩,⟨(R u37 Z1880 37),Z6303,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u101 Z2740 101),(R Z7000 u128 128),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z618,Z3854,Z618,Z618⟩,⟨(R u74 Z1350 74),Z5192,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2170,Z6472,Z2170,Z2170⟩,⟨(R u121 Z2940 121),(R (R Z7376 u104 104) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z766,Z4288,Z766,Z766⟩,⟨Z1506,(R Z5615 u36 36),Z1506,Z1506⟩,⟨(R Z2353 u38 38),(R (R Z6718 u21 21) u85 85),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3178,(R (R Z7495 u21 21) u85 85),Z3178,Z3178⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3452,Z7633,(R u65 Z117 65)⟩,⟨(R u91 Z977 91),(R (R Z4774 u8 8) u36 36),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1653,(R (R Z6052 u21 21) u85 85),Z1653,Z1653⟩,⟨(R u116 Z2578 116),Z6927,(R u116 Z2578 116),(R u116 Z2578 116)⟩⟩,⟨⟨(R u65 Z450 65),Z3710,(R (R Z7775 u104 104) u128 128),(R u65 Z450 65)⟩,⟨(R u71 Z1182 71),Z5081,(R u71 Z1182 71),(R u71 Z1182 71)⟩,⟨(R u101 Z1938 101),(R Z6348 u128 128),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R Z2801 u120 120),Z7029,(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨Z674,Z3880,Z674,Z674⟩,⟨(R u91 Z1380 91),Z5366,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2255 108),Z6562,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u121 Z2973 121),(R (R Z7412 u21 21) u85 85),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z801 u8 8),(R Z4384 u36 36),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1525,Z5725,Z1525,Z1525⟩,⟨Z2382,Z6784,Z2382,Z2382⟩,⟨(R Z3210 u128 128),Z7528,(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩⟩,⟨⟨⟨Z188,Z3515,(R Z7664 u104 104),Z188⟩,⟨(R u116 Z1019 116),(R Z4812 u8 8),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R (R Z1735 u36 36) u38 38),Z6090,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u116 Z2623 116),Z6947,(R u116 Z2623 116),(R u116 Z2623 116)⟩⟩,⟨⟨(R u27 Z528 27),Z3750,(R Z7815 u104 104),(R u27 Z528 27)⟩,⟨Z1230,Z5120,Z1230,Z1230⟩,⟨(R u101 (R u71 Z1999 71) 101),(R Z6400 u128 128),(R u101 (R u71 Z1999 71) 101),(R u101 (R u71 Z1999 71) 101)⟩,⟨(R Z2856 u120 120),(R (R Z7321 u21 21) u85 85),(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨(R u74 Z704 74),(R Z4016 u8 8),(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u27 Z1398 27),Z5457,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2272 108),(R Z6599 u128 128),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7438,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z822,Z4512,Z822,Z822⟩,⟨Z1542,(R Z5773 u36 36),Z1542,Z1542⟩,⟨Z2430,(R (R Z6807 u21 21) u85 85),Z2430,Z2430⟩,⟨(R u56 Z3266 56),(R Z7560 u128 128),(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u56 Z3272 56),(R (R Z7568 u21 21) u85 85),(R u1 Z6 1)⟩,⟨Z827,Z4536,Z827,Z827⟩,⟨Z1547,(R Z5788 u36 36),Z1547,Z1547⟩,⟨Z2435,(R (R Z6815 u21 21) u85 85),Z2435,Z2435⟩⟩,⟨⟨Z193,Z3540,Z7679,Z193⟩,⟨Z1027,(R Z4846 u8 8),Z1027,Z1027⟩,⟨Z1761,(R Z6098 u128 128),Z1761,Z1761⟩,⟨(R u116 Z2675 116),Z6957,(R u116 Z2675 116),(R u116 Z2675 116)⟩⟩,⟨⟨(R u91 Z554 91),Z3762,(R Z7836 u128 128),(R u91 Z554 91)⟩,⟨Z1241,Z5132,Z1241,Z1241⟩,⟨(R u57 Z2076 57),(R (R Z6406 u21 21) u85 85),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u56 Z2867 56),(R (R Z7329 u21 21) u85 85),(R u56 Z2867 56),(R u56 Z2867 56)⟩⟩,⟨⟨(R u74 Z709 74),(R Z4040 u8 8),(R u74 Z709 74),(R u74 Z709 74)⟩,⟨(R u91 Z1421 91),Z5475,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u37 Z2278 37),(R Z6611 u104 104),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R (R Z3076 u44 44) u52 52),Z7447,(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3322,(R (R Z7588 u21 21) u85 85),(R (R u65 Z34 65) u69 69)⟩,⟨Z905,Z4664,Z905,Z905⟩,⟨(R u91 Z1586 91),Z5954,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R (R Z2485 u104 104) u128 128),Z6846,(R (R Z2485 u104 104) u128 128),(R (R Z2485 u104 104) u128 128)⟩⟩,⟨⟨(R u71 Z331 71),Z3598,Z7724,(R u71 Z331 71)⟩,⟨Z1111,(R Z4882 u8 8),Z1111,Z1111⟩,⟨Z1817,Z6282,Z1817,Z1817⟩,⟨Z2700,Z6977,Z2700,Z2700⟩⟩,⟨⟨(R u108 Z600 108),Z3816,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5165,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u74 Z2150 74),(R (R Z6437 u21 21) u85 85),(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨(R u57 Z2926 57),Z7357,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u71 Z752 71),Z4180,(R u71 Z752 71),(R u71 Z752 71)⟩,⟨Z1483,Z5552,Z1483,Z1483⟩,⟨Z2325,Z6668,Z2325,Z2325⟩,⟨(R u121 Z3144 121),Z7480,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3378,(R (R (R (R Z7611 u21 21) u85 85) u104 104) u128 128),(R u74 (R u65 Z70 65) 74)⟩,⟨Z933,(R Z4756 u8 8),Z933,Z933⟩,⟨Z1621,Z6021,Z1621,Z1621⟩,⟨Z2561,(R Z6877 u128 128),Z2561,Z2561⟩⟩,⟨⟨Z393,Z3661,(R Z7758 u128 128),Z393⟩,⟨(R Z1142 u85 85),(R Z5020 u36 36),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u101 Z1891 101),(R Z6317 u104 104),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2758,(R Z7008 u128 128),Z2758,Z2758⟩⟩,⟨⟨Z643,Z3862,Z643,Z643⟩,⟨(R u27 Z1362 27),Z5257,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u108 Z2200 108),Z6496,(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨Z2946,Z7390,Z2946,Z2946⟩⟩,⟨⟨Z778,Z4316,Z778,Z778⟩,⟨Z1511,Z5660,Z1511,Z1511⟩,⟨Z2367,Z6729,Z2367,Z2367⟩,⟨Z3193,Z7502,Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3467,Z7646,(R u65 Z129 65)⟩,⟨Z989,(R Z4783 u8 8),Z989,Z989⟩,⟨(R Z1658 u128 128),Z6064,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u116 Z2583 116),(R (R Z6933 u21 21) u85 85),(R u116 Z2583 116),(R u116 Z2583 116)⟩⟩,⟨⟨(R u74 Z499 74),Z3718,Z7789,(R u74 Z499 74)⟩,⟨(R Z1196 u85 85),(R Z5092 u36 36),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z1958,Z6362,Z1958,Z1958⟩,⟨Z2806,(R (R Z7294 u21 21) u85 85),Z2806,Z2806⟩⟩,⟨⟨Z685,(R Z3976 u8 8),Z685,Z685⟩,⟨(R u91 Z1385 91),Z5401,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2260 108),(R Z6571 u104 104),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u121 Z2979 121),(R (R Z7418 u21 21) u85 85),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z809,Z4428,Z809,Z809⟩,⟨Z1530,Z5750,Z1530,Z1530⟩,⟨Z2401,Z6791,Z2401,Z2401⟩,⟨Z3234,(R Z7538 u128 128),Z3234,Z3234⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3276,(R (R Z7573 u21 21) u85 85),(R u1 Z16 1)⟩,⟨(R u65 Z859 65),(R Z4560 u36 36),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1551,Z5814,Z1551,Z1551⟩,⟨Z2443,Z6820,Z2443,Z2443⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3568,(R Z7686 u128 128),(R (R Z269 u8 8) u38 38)⟩,⟨(R u116 Z1031 116),(R Z4856 u8 8),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R Z1786 u36 36),(R (R Z6242 u21 21) u85 85),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u116 Z2682 116),(R (R Z6961 u21 21) u85 85),(R u116 Z2682 116),(R u116 Z2682 116)⟩⟩,⟨⟨Z560,Z3778,Z7846,Z560⟩,⟨(R Z1250 u120 120),Z5145,(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R u121 Z2106 121),(R (R Z6412 u21 21) u85 85),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u56 Z2874 56),(R Z7335 u104 104),(R u56 Z2874 56),(R u56 Z2874 56)⟩⟩,⟨⟨Z713,(R Z4084 u36 36),Z713,Z713⟩,⟨(R u91 Z1426 91),Z5487,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u37 Z2287 37),(R Z6620 u104 104),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u116 (R u108 Z3098 108) 116),(R Z7453 u104 104),(R u116 (R u108 Z3098 108) 116),(R u116 (R u108 Z3098 108) 116)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3340,(R (R Z7594 u21 21) u85 85),(R u1 Z39 1)⟩,⟨Z910,Z4684,Z910,Z910⟩,⟨(R u91 Z1596 91),(R (R Z5978 u21 21) u85 85),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u121 Z2519 121),(R Z6855 u128 128),(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩,⟨⟨(R u71 (R Z348 u69 69) 71),Z3619,Z7736,(R u71 (R Z348 u69 69) 71)⟩,⟨Z1115,(R Z4891 u8 8),Z1115,Z1115⟩,⟨(R u108 Z1853 108),(R Z6289 u128 128),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u37 Z2712 37),Z6983,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R u74 Z605 74),Z3830,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R Z1330 u10 10),Z5175,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u108 (R u74 Z2156 74) 108),(R (R Z6442 u21 21) u85 85),(R u108 (R u74 Z2156 74) 108),(R u108 (R u74 Z2156 74) 108)⟩,⟨(R u121 Z2931 121),(R Z7362 u104 104),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z757,Z4248,Z757,Z757⟩,⟨(R Z1498 u85 85),Z5587,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2336,Z6681,Z2336,Z2336⟩,⟨Z3158,(R Z7487 u128 128),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3433,(R (R (R Z7622 u21 21) u85 85) u128 128),(R u1 Z91 1)⟩,⟨(R u27 Z945 27),(R Z4760 u8 8),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1634,Z6038,Z1634,Z1634⟩,⟨(R Z2567 u52 52),Z6917,(R Z2567 u52 52),(R Z2567 u52 52)⟩⟩,⟨⟨(R u1 Z424 1),Z3689,Z7766,(R u1 Z424 1)⟩,⟨(R Z1146 u85 85),Z5066,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u101 Z1896 101),Z6337,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u56 Z2768 56),(R Z7014 u104 104),(R u56 Z2768 56),(R u56 Z2768 56)⟩⟩,⟨⟨(R Z665 u69 69),Z3868,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u27 Z1368 27),(R Z5276 u36 36),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2209,(R Z6538 u104 104),Z2209,Z2209⟩,⟨(R u57 Z2950 57),Z7401,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z784,(R Z4332 u36 36),Z784,Z784⟩,⟨Z1518,Z5692,Z1518,Z1518⟩,⟨Z2374,Z6769,Z2374,Z2374⟩,⟨Z3203,Z7509,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3472,Z7654,(R (R Z163 u8 8) u36 36)⟩,⟨Z1003,(R (R Z4803 u8 8) u36 36),Z1003,Z1003⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z6072 u104 104),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2587,Z6937,Z2587,Z2587⟩⟩,⟨⟨(R u74 Z508 74),Z3724,(R Z7803 u104 104),(R u74 Z508 74)⟩,⟨(R u56 Z1210 56),Z5099,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u37 Z1969 37),(R Z6371 u104 104),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u56 Z2815 56),Z7301,(R u56 Z2815 56),(R u56 Z2815 56)⟩⟩,⟨⟨(R Z694 u10 10),(R Z3992 u8 8),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u91 Z1390 91),Z5440,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2265 108),Z6582,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨Z2998,Z7424,Z2998,Z2998⟩⟩,⟨⟨Z815,Z4460,Z815,Z815⟩,⟨Z1535,(R Z5755 u36 36),Z1535,Z1535⟩,⟨Z2407,Z6795,Z2407,Z2407⟩,⟨Z3252,(R Z7544 u104 104),Z3252,Z3252⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3280,(R (R Z7578 u21 21) u85 85),(R u65 Z22 65)⟩,⟨Z883,(R Z4580 u36 36),Z883,Z883⟩,⟨(R u27 Z1564 27),Z5852,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2450,Z6827,Z2450,Z2450⟩⟩,⟨⟨Z284,Z3575,Z7695,Z284⟩,⟨(R u116 Z1035 116),(R (R Z4862 u8 8) u36 36),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1791,Z6258,Z1791,Z1791⟩,⟨(R u116 Z2689 116),(R (R Z6966 u21 21) u85 85),(R u116 Z2689 116),(R u116 Z2689 116)⟩⟩,⟨⟨(R (R Z587 u10 10) u44 44),Z3786,(R (R Z587 u10 10) u44 44),(R (R Z587 u10 10) u44 44)⟩,⟨Z1254,(R Z5151 u36 36),Z1254,Z1254⟩,⟨Z2122,(R (R (R Z6419 u21 21) u85 85) u104 104),Z2122,Z2122⟩,⟨(R u57 Z2914 57),Z7343,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z717,Z4132,Z717,Z717⟩,⟨Z1446,Z5493,Z1446,Z1446⟩,⟨(R u101 Z2307 101),(R (R Z6626 u104 104) u128 128),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 Z3116 57),(R Z7462 u104 104),(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3352,(R (R Z7599 u21 21) u85 85),(R u65 Z62 65)⟩,⟨Z921,Z4724,Z921,Z921⟩,⟨Z1606,Z5990,Z1606,Z1606⟩,⟨Z2537,(R Z6861 u104 104),Z2537,Z2537⟩⟩,⟨⟨(R u71 Z380 71),Z3635,(R Z7742 u104 104),(R u71 Z380 71)⟩,⟨Z1134,Z4910,Z1134,Z1134⟩,⟨(R u116 Z1860 116),(R (R Z6299 u21 21) u85 85),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u101 Z2732 101),Z6995,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u108 Z609 108),Z3839,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u74 Z1347 74),Z5181,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u74 Z2161 74),Z6454,(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨(R u121 Z2935 121),(R Z7371 u104 104),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u71 Z761 71),Z4264,(R u71 Z761 71),(R u71 Z761 71)⟩,⟨Z1502,(R Z5598 u36 36),Z1502,Z1502⟩,⟨Z2348,(R Z6708 u128 128),Z2348,Z2348⟩,⟨Z3173,(R (R Z7491 u21 21) u85 85),Z3173,Z3173⟩⟩⟩,⟨⟨⟨(R Z113 u7 7),Z3441,(R (R Z7630 u21 21) u85 85),(R Z113 u7 7)⟩,⟨(R u91 Z970 91),(R Z4766 u8 8),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1644,Z6046,Z1644,Z1644⟩,⟨Z2573,Z6923,Z2573,Z2573⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3694,(R Z7771 u104 104),(R u74 (R u65 Z441 65) 74)⟩,⟨(R Z1173 u7 7),Z5076,(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨(R u101 (R Z1904 u69 69) 101),Z6343,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2797,Z7025,Z2797,Z2797⟩⟩,⟨⟨(R Z670 u69 69),Z3876,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u27 Z1377 27),Z5321,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2252 108),Z6550,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u57 Z2954 57),Z7409,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z798 u8 8),Z4364,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1522,(R Z5714 u36 36),Z1522,Z1522⟩,⟨Z2379,(R (R Z6780 u21 21) u85 85),Z2379,Z2379⟩,⟨(R Z3207 u128 128),Z7522,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨Z184,Z3508,(R Z7659 u128 128),Z184⟩,⟨(R Z1014 u52 52),(R Z4807 u8 8),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1712,Z6082,Z1712,Z1712⟩,⟨Z2613,Z6944,Z2613,Z2613⟩⟩,⟨⟨Z512,Z3746,(R Z7809 u104 104),Z512⟩,⟨(R Z1222 u8 8),Z5107,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u101 Z1996 101),Z6389,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R Z2853 u120 120),Z7315,(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨Z701,(R Z4008 u8 8),Z701,Z701⟩,⟨Z1394,Z5451,Z1394,Z1394⟩,⟨(R u108 Z2269 108),Z6593,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7431,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z819,(R Z4476 u36 36),Z819,Z819⟩,⟨Z1539,(R Z5767 u36 36),Z1539,Z1539⟩,⟨Z2424,Z6804,Z2424,Z2424⟩,⟨(R Z3260 u128 128),(R Z7556 u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u56 Z3284 56),(R (R Z7583 u21 21) u85 85),(R u65 Z27 65)⟩,⟨Z896,Z4616,Z896,Z896⟩,⟨(R u27 Z1571 27),(R (R Z5902 u21 21) u85 85),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u108 Z2462 108),Z6837,(R u108 Z2462 108),(R u108 Z2462 108)⟩⟩,⟨⟨(R Z295 u69 69),Z3591,Z7703,(R Z295 u69 69)⟩,⟨Z1107,(R Z4869 u8 8),Z1107,Z1107⟩,⟨Z1812,Z6269,Z1812,Z1812⟩,⟨(R (R u116 Z2696 116) u120 120),Z6972,(R (R u116 Z2696 116) u120 120),(R (R u116 Z2696 116) u120 120)⟩⟩,⟨⟨(R u74 Z592 74),Z3792,(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5158,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R (R Z2143 u10 10) u44 44),(R (R Z6428 u21 21) u85 85),(R (R Z2143 u10 10) u44 44),(R (R Z2143 u10 10) u44 44)⟩,⟨(R u57 Z2918 57),Z7351,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z734,Z4156,Z734,Z734⟩,⟨(R Z1469 u21 21),Z5507,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u101 Z2316 101),Z6662,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z3137 121),Z7474,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3372,(R (R (R Z7606 u21 21) u85 85) u104 104),(R u74 (R u65 Z66 65) 74)⟩,⟨Z929,(R Z4751 u8 8),Z929,Z929⟩,⟨Z1616,(R Z6000 u104 104),Z1616,Z1616⟩,⟨Z2551,Z6872,Z2551,Z2551⟩⟩,⟨⟨(R u71 Z385 71),Z3642,(R (R Z7747 u104 104) u128 128),(R u71 Z385 71)⟩,⟨Z1138,Z4965,Z1138,Z1138⟩,⟨(R u37 Z1885 37),Z6304,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2753,(R Z7001 u104 104),Z2753,Z2753⟩⟩,⟨⟨Z621,Z3858,Z621,Z621⟩,⟨Z1351,(R Z5212 u36 36),Z1351,Z1351⟩,⟨Z2188,Z6476,Z2188,Z2188⟩,⟨(R u121 Z2941 121),Z7383,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u71 Z768 71),Z4292,(R u71 Z768 71),(R u71 Z768 71)⟩,⟨Z1507,(R Z5616 u36 36),Z1507,Z1507⟩,⟨(R Z2354 u38 38),Z6719,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3179,(R (R Z7496 u21 21) u85 85),Z3179,Z3179⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3456,Z7634,(R u65 Z118 65)⟩,⟨(R u91 Z979 91),(R Z4776 u8 8),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R Z1654 u128 128),Z6053,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u116 Z2579 116),Z6929,(R u116 Z2579 116),(R u116 Z2579 116)⟩⟩,⟨⟨(R u74 Z488 74),Z3712,Z7782,(R u74 Z488 74)⟩,⟨Z1183,Z5085,Z1183,Z1183⟩,⟨(R u101 Z1939 101),(R (R Z6349 u21 21) u85 85),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R Z2802 u120 120),(R Z7030 u128 128),(R Z2802 u120 120),(R Z2802 u120 120)⟩⟩,⟨⟨Z675,Z3881,Z675,Z675⟩,⟨(R u91 Z1381 91),(R Z5381 u36 36),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2256 108),Z6564,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u121 Z2974 121),(R (R Z7413 u21 21) u85 85),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z802 u8 8),Z4396,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1526,Z5732,Z1526,Z1526⟩,⟨Z2383,(R Z6785 u104 104),Z2383,Z2383⟩,⟨Z3211,Z7529,Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z189,Z3528,(R Z7665 u104 104),Z189⟩,⟨Z1021,(R Z4826 u8 8),Z1021,Z1021⟩,⟨(R Z1737 u38 38),Z6092,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u116 Z2626 116),Z6949,(R u116 Z2626 116),(R u116 Z2626 116)⟩⟩,⟨⟨(R u27 Z531 27),Z3752,(R (R Z7816 u104 104) u128 128),(R u27 Z531 27)⟩,⟨Z1232,Z5124,Z1232,Z1232⟩,⟨(R u101 (R u71 Z2000 71) 101),(R (R Z6401 u21 21) u85 85),(R u101 (R u71 Z2000 71) 101),(R u101 (R u71 Z2000 71) 101)⟩,⟨(R Z2857 u120 120),(R (R Z7322 u21 21) u85 85),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨Z705,(R Z4020 u8 8),Z705,Z705⟩,⟨(R u27 Z1401 27),Z5461,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2273 108),(R Z6600 u128 128),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7439,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z823,(R Z4516 u36 36),Z823,Z823⟩,⟨Z1543,(R Z5777 u36 36),Z1543,Z1543⟩,⟨Z2431,(R (R Z6808 u21 21) u85 85),Z2431,Z2431⟩,⟨Z3267,Z7564,Z3267,Z3267⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u56 Z3273 56),(R (R Z7569 u21 21) u85 85),(R u1 Z9 1)⟩,⟨Z828,Z4544,Z828,Z828⟩,⟨Z1548,Z5796,Z1548,Z1548⟩,⟨Z2437,(R (R Z6816 u21 21) u85 85),Z2437,Z2437⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3550,Z7680,(R u37 (R u1 Z201 1) 37)⟩,⟨(R u116 Z1028 116),(R Z4847 u8 8),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1762,(R Z6100 u128 128),Z1762,Z1762⟩,⟨(R u116 Z2676 116),(R Z6958 u128 128),(R u116 Z2676 116),(R u116 Z2676 116)⟩⟩,⟨⟨(R u91 Z555 91),Z3763,Z7840,(R u91 Z555 91)⟩,⟨Z1244,Z5135,Z1244,Z1244⟩,⟨(R u121 Z2093 121),(R (R Z6407 u21 21) u85 85),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u56 Z2868 56),(R (R Z7330 u21 21) u85 85),(R u56 Z2868 56),(R u56 Z2868 56)⟩⟩,⟨⟨(R u74 Z710 74),(R Z4044 u8 8),(R u74 Z710 74),(R u74 Z710 74)⟩,⟨(R u91 Z1422 91),Z5479,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u37 Z2281 37),(R Z6612 u104 104),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R (R Z3077 u44 44) u52 52),Z7450,(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩⟩,⟨⟨⟨Z35,Z3327,(R (R (R Z7589 u21 21) u85 85) u104 104),Z35⟩,⟨Z906,Z4668,Z906,Z906⟩,⟨(R u91 Z1590 91),Z5956,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u57 Z2490 57),(R Z6847 u128 128),(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨(R u71 Z334 71),Z3602,Z7730,(R u71 Z334 71)⟩,⟨Z1112,(R Z4886 u8 8),Z1112,Z1112⟩,⟨(R u108 Z1846 108),Z6285,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u37 Z2703 37),Z6979,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u74 Z602 74),Z3823,(R u74 Z602 74),(R u74 Z602 74)⟩,⟨Z1307,Z5169,Z1307,Z1307⟩,⟨(R u74 Z2152 74),(R (R Z6438 u21 21) u85 85),(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨(R u57 Z2927 57),Z7359,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z753,Z4184,Z753,Z753⟩,⟨(R Z1494 u85 85),Z5557,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2329,(R Z6669 u128 128),Z2329,Z2329⟩,⟨(R u121 Z3149 121),Z7481,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3380,(R (R Z7618 u21 21) u85 85),(R u65 Z71 65)⟩,⟨Z934,(R Z4757 u8 8),Z934,Z934⟩,⟨Z1622,(R Z6025 u128 128),Z1622,Z1622⟩,⟨(R Z2562 u52 52),Z6881,(R Z2562 u52 52),(R Z2562 u52 52)⟩⟩,⟨⟨Z396,Z3663,Z7760,Z396⟩,⟨(R Z1143 u85 85),Z5039,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u101 Z1892 101),(R Z6318 u104 104),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2760,(R Z7010 u104 104),Z2760,Z2760⟩⟩,⟨⟨Z644,Z3863,Z644,Z644⟩,⟨(R u27 Z1363 27),Z5261,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2201 108),Z6512,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u57 Z2947 57),(R Z7396 u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z780,Z4320,Z780,Z780⟩,⟨Z1512,(R Z5665 u36 36),Z1512,Z1512⟩,⟨Z2368,(R Z6730 u128 128),Z2368,Z2368⟩,⟨Z3194,(R Z7504 u104 104),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3469,Z7649,(R u65 Z130 65)⟩,⟨Z992,(R Z4787 u8 8),Z992,Z992⟩,⟨Z1659,Z6066,Z1659,Z1659⟩,⟨Z2584,Z6934,Z2584,Z2584⟩⟩,⟨⟨(R u74 Z501 74),Z3719,(R Z7790 u128 128),(R u74 Z501 74)⟩,⟨Z1201,Z5093,Z1201,Z1201⟩,⟨(R u37 Z1959 37),Z6364,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u56 Z2807 56),Z7296,(R u56 Z2807 56),(R u56 Z2807 56)⟩⟩,⟨⟨Z686,(R Z3980 u8 8),Z686,Z686⟩,⟨(R u91 Z1387 91),Z5424,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2261 108),(R Z6572 u104 104),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u121 Z2980 121),(R (R Z7420 u21 21) u85 85),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z811,(R Z4432 u36 36),Z811,Z811⟩,⟨Z1531,Z5751,Z1531,Z1531⟩,⟨Z2403,(R Z6792 u128 128),Z2403,Z2403⟩,⟨Z3236,(R Z7540 u104 104),Z3236,Z3236⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3277,(R (R Z7575 u21 21) u85 85),(R u1 Z18 1)⟩,⟨(R u65 Z866 65),(R Z4564 u36 36),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1552,Z5841,Z1552,Z1552⟩,⟨Z2444,(R Z6821 u104 104),Z2444,Z2444⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3569,Z7688,(R (R Z270 u8 8) u38 38)⟩,⟨Z1032,(R Z4857 u8 8),Z1032,Z1032⟩,⟨(R Z1787 u36 36),Z6249,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u116 Z2683 116),(R (R Z6962 u21 21) u85 85),(R u116 Z2683 116),(R u116 Z2683 116)⟩⟩,⟨⟨Z565,Z3780,(R Z7847 u128 128),Z565⟩,⟨(R Z1251 u120 120),Z5147,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u121 Z2109 121),(R (R Z6414 u21 21) u85 85),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u56 Z2875 56),Z7337,(R u56 Z2875 56),(R u56 Z2875 56)⟩⟩,⟨⟨(R u74 Z714 74),Z4112,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u91 Z1427 91),Z5488,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u37 Z2290 37),(R Z6621 u104 104),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3105,Z7455,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3341,(R (R Z7595 u21 21) u85 85),(R u1 Z41 1)⟩,⟨Z914,Z4688,Z914,Z914⟩,⟨(R u91 Z1597 91),(R (R Z5980 u21 21) u85 85),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u121 Z2523 121),(R Z6857 u104 104),(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨(R u71 (R Z349 u69 69) 71),Z3620,Z7738,(R u71 (R Z349 u69 69) 71)⟩,⟨(R Z1117 u21 21),(R Z4892 u8 8),(R Z1117 u21 21),(R Z1117 u21 21)⟩,⟨(R u116 Z1854 116),Z6296,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u37 Z2714 37),Z6986,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u108 (R u74 Z606 74) 108),Z3833,(R u108 (R u74 Z606 74) 108),(R u108 (R u74 Z606 74) 108)⟩,⟨(R Z1331 u10 10),Z5176,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u108 Z2157 108),(R (R (R Z6445 u21 21) u85 85) u128 128),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z2932 121),Z7364,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u71 Z758 71),Z4252,(R u71 Z758 71),(R u71 Z758 71)⟩,⟨(R Z1499 u85 85),(R Z5588 u36 36),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2341,Z6682,Z2341,Z2341⟩,⟨Z3161,(R Z7488 u128 128),Z3161,Z3161⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3436,(R (R Z7624 u21 21) u85 85),(R u1 Z92 1)⟩,⟨(R u27 Z954 27),(R Z4761 u8 8),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1635,Z6040,Z1635,Z1635⟩,⟨(R u116 Z2568 116),(R (R Z6919 u21 21) u85 85),(R u116 Z2568 116),(R u116 Z2568 116)⟩⟩,⟨⟨(R Z429 u10 10),Z3690,(R Z7767 u128 128),(R Z429 u10 10)⟩,⟨Z1147,Z5070,Z1147,Z1147⟩,⟨(R u101 Z1898 101),Z6339,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2771,(R (R Z7015 u104 104) u128 128),Z2771,Z2771⟩⟩,⟨⟨(R Z666 u69 69),Z3873,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u27 Z1369 27),Z5297,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨Z2222,(R Z6540 u104 104),Z2222,Z2222⟩,⟨(R u57 Z2951 57),(R Z7403 u104 104),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z787,Z4344,Z787,Z787⟩,⟨Z1519,(R Z5708 u36 36),Z1519,Z1519⟩,⟨Z2376,(R Z6771 u104 104),Z2376,Z2376⟩,⟨Z3204,Z7510,Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3475,Z7655,(R (R Z164 u8 8) u36 36)⟩,⟨Z1006,(R Z4804 u8 8),Z1006,Z1006⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6078,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2592,(R Z6938 u104 104),Z2592,Z2592⟩⟩,⟨⟨(R u74 Z509 74),Z3742,(R Z7805 u104 104),(R u74 Z509 74)⟩,⟨(R u56 Z1214 56),Z5100,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u37 Z1970 37),(R Z6372 u104 104),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2817,Z7304,Z2817,Z2817⟩⟩,⟨⟨(R u74 Z698 74),(R Z3996 u8 8),(R u74 Z698 74),(R u74 Z698 74)⟩,⟨(R u91 Z1391 91),Z5442,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2266 108),Z6583,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7426 u104 104),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z816,Z4464,Z816,Z816⟩,⟨Z1536,(R Z5759 u36 36),Z1536,Z1536⟩,⟨Z2414,Z6796,Z2414,Z2414⟩,⟨Z3257,(R (R Z7545 u104 104) u128 128),Z3257,Z3257⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u56 Z3281 56),(R (R Z7579 u21 21) u85 85),(R u65 Z23 65)⟩,⟨Z887,(R Z4584 u36 36),Z887,Z887⟩,⟨(R u27 Z1565 27),Z5872,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2451,Z6829,Z2451,Z2451⟩⟩,⟨⟨Z287,Z3577,Z7699,Z287⟩,⟨Z1036,(R (R Z4865 u8 8) u36 36),Z1036,Z1036⟩,⟨Z1799,Z6260,Z1799,Z1799⟩,⟨(R u116 Z2693 116),(R (R Z6968 u21 21) u85 85),(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R (R Z588 u10 10) u44 44),Z3787,(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5154 u36 36),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2134,(R (R (R Z6420 u21 21) u85 85) u104 104),Z2134,Z2134⟩,⟨(R u57 Z2915 57),Z7344,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z721,Z4136,Z721,Z721⟩,⟨Z1447,Z5496,Z1447,Z1447⟩,⟨(R u101 Z2310 101),(R (R Z6627 u104 104) u128 128),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z3118 57),(R Z7463 u104 104),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3353,(R (R Z7602 u21 21) u85 85),(R u74 (R u65 Z63 65) 74)⟩,⟨Z924,Z4728,Z924,Z924⟩,⟨Z1608,Z5992,Z1608,Z1608⟩,⟨Z2541,(R (R Z6862 u104 104) u128 128),Z2541,Z2541⟩⟩,⟨⟨(R u71 Z381 71),Z3637,(R Z7743 u104 104),(R u71 Z381 71)⟩,⟨Z1135,Z4914,Z1135,Z1135⟩,⟨(R u116 (R u108 Z1864 108) 116),(R (R Z6300 u21 21) u85 85),(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R u101 Z2734 101),Z6998,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u108 Z610 108),Z3840,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1348,Z5190,Z1348,Z1348⟩,⟨(R u74 Z2162 74),Z6456,(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨(R u121 Z2936 121),(R Z7372 u104 104),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u71 Z764 71),Z4272,(R u71 Z764 71),(R u71 Z764 71)⟩,⟨Z1504,Z5601,Z1504,Z1504⟩,⟨(R Z2350 u38 38),(R Z6712 u128 128),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3174,(R (R Z7492 u21 21) u85 85),Z3174,Z3174⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3443,(R (R (R Z7631 u21 21) u85 85) u128 128),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u91 Z971 91),(R Z4767 u8 8),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1646,Z6048,Z1646,Z1646⟩,⟨Z2574,(R Z6924 u104 104),Z2574,Z2574⟩⟩,⟨⟨(R u65 Z443 65),Z3696,(R Z7773 u104 104),(R u65 Z443 65)⟩,⟨(R u71 Z1180 71),(R Z5078 u36 36),(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨(R u101 Z1936 101),(R Z6345 u128 128),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2799,(R Z7026 u128 128),Z2799,Z2799⟩⟩,⟨⟨Z671,Z3878,Z671,Z671⟩,⟨(R u91 Z1378 91),Z5361,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2253 108),Z6552,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u57 Z2955 57),(R Z7410 u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z799 u8 8),Z4368,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1523,Z5718,Z1523,Z1523⟩,⟨Z2380,Z6781,Z2380,Z2380⟩,⟨(R Z3208 u128 128),(R Z7523 u104 104),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨Z185,Z3509,(R Z7661 u104 104),Z185⟩,⟨Z1016,(R Z4810 u8 8),Z1016,Z1016⟩,⟨(R (R Z1733 u36 36) u38 38),Z6083,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R Z2616 u52 52),(R Z6945 u128 128),(R Z2616 u52 52),(R Z2616 u52 52)⟩⟩,⟨⟨(R u27 Z518 27),Z3747,(R Z7810 u104 104),(R u27 Z518 27)⟩,⟨Z1228,Z5113,Z1228,Z1228⟩,⟨(R u101 (R u71 Z1997 71) 101),Z6391,(R u101 (R u71 Z1997 71) 101),(R u101 (R u71 Z1997 71) 101)⟩,⟨(R Z2854 u120 120),Z7317,(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨(R u74 Z702 74),(R (R Z4009 u8 8) u36 36),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u27 Z1396 27),Z5453,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2270 108),Z6596,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7432,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z820,Z4504,Z820,Z820⟩,⟨Z1540,(R Z5768 u36 36),Z1540,Z1540⟩,⟨Z2427,(R Z6805 u128 128),Z2427,Z2427⟩,⟨(R Z3262 u128 128),Z7558,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3287,(R (R Z7585 u21 21) u85 85),(R u65 Z31 65)⟩,⟨Z898,Z4640,Z898,Z898⟩,⟨(R u91 Z1580 91),Z5918,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2465,Z6839,Z2465,Z2465⟩⟩,⟨⟨(R Z296 u69 69),Z3593,(R Z7704 u128 128),(R Z296 u69 69)⟩,⟨Z1108,(R Z4870 u8 8),Z1108,Z1108⟩,⟨Z1813,Z6270,Z1813,Z1813⟩,⟨(R u116 Z2697 116),Z6973,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u74 Z593 74),Z3805,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5159,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2144 108),(R (R Z6429 u21 21) u85 85),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u57 Z2919 57),Z7353,(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨Z747,Z4164,Z747,Z747⟩,⟨Z1470,Z5508,Z1470,Z1470⟩,⟨(R u101 Z2317 101),Z6664,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z3138 121),Z7476,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3373,(R (R (R Z7607 u21 21) u85 85) u104 104),(R u65 Z67 65)⟩,⟨Z930,(R Z4752 u8 8),Z930,Z930⟩,⟨Z1618,Z6006,Z1618,Z1618⟩,⟨Z2558,(R Z6873 u128 128),Z2558,Z2558⟩⟩,⟨⟨(R u71 Z387 71),Z3644,Z7754,(R u71 Z387 71)⟩,⟨Z1139,Z4972,Z1139,Z1139⟩,⟨(R (R u37 Z1888 37) u38 38),Z6305,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u56 Z2754 56),Z7003,(R u56 Z2754 56),(R u56 Z2754 56)⟩⟩,⟨⟨Z639,Z3859,Z639,Z639⟩,⟨(R u74 Z1352 74),Z5214,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R Z2193 u44 44),Z6485,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2942 121),Z7385,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u71 Z770 71),Z4304,(R u71 Z770 71),(R u71 Z770 71)⟩,⟨Z1508,Z5635,Z1508,Z1508⟩,⟨(R Z2355 u38 38),Z6721,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3180,(R (R Z7498 u21 21) u85 85),Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3460,Z7640,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u91 Z980 91),(R Z4777 u8 8),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1655 u128 128),Z6056,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u116 Z2580 116),Z6930,(R u116 Z2580 116),(R u116 Z2580 116)⟩⟩,⟨⟨(R u74 Z491 74),Z3713,Z7784,(R u74 Z491 74)⟩,⟨(R u71 Z1184 71),Z5086,(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨(R u101 Z1940 101),Z6353,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R Z2803 u120 120),Z7034,(R Z2803 u120 120),(R Z2803 u120 120)⟩⟩,⟨⟨Z679,Z3884,Z679,Z679⟩,⟨(R u91 Z1382 91),Z5383,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2257 108),(R Z6566 u128 128),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u121 Z2976 121),(R (R Z7414 u21 21) u85 85),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z803 u8 8),Z4412,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1527,Z5735,Z1527,Z1527⟩,⟨Z2388,Z6787,Z2388,Z2388⟩,⟨Z3215,(R Z7530 u128 128),Z3215,Z3215⟩⟩⟩,⟨⟨⟨Z190,Z3530,Z7673,Z190⟩,⟨(R u116 Z1022 116),(R Z4831 u8 8),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1755,Z6093,Z1755,Z1755⟩,⟨(R u116 Z2627 116),(R Z6951 u104 104),(R u116 Z2627 116),(R u116 Z2627 116)⟩⟩,⟨⟨(R u91 Z544 91),Z3754,(R (R Z7817 u104 104) u128 128),(R u91 Z544 91)⟩,⟨Z1235,(R Z5128 u36 36),Z1235,Z1235⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R Z6402 u21 21) u85 85),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u56 Z2861 56),(R (R (R Z7324 u21 21) u85 85) u104 104),(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨Z706,(R Z4024 u8 8),Z706,Z706⟩,⟨(R u27 Z1402 27),Z5463,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2274 108),(R Z6605 u104 104),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3052,Z7441,Z3052,Z3052⟩⟩,⟨⟨Z824,Z4524,Z824,Z824⟩,⟨Z1544,(R Z5778 u36 36),Z1544,Z1544⟩,⟨Z2432,(R (R Z6809 u21 21) u85 85),Z2432,Z2432⟩,⟨Z3268,(R Z7565 u128 128),Z3268,Z3268⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3274,(R (R (R Z7570 u21 21) u85 85) u104 104),(R u1 Z10 1)⟩,⟨Z829,Z4548,Z829,Z829⟩,⟨Z1549,Z5799,Z1549,Z1549⟩,⟨Z2438,(R (R (R Z6817 u21 21) u85 85) u128 128),Z2438,Z2438⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3563,(R Z7681 u128 128),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1029,(R (R Z4849 u8 8) u36 36),Z1029,Z1029⟩,⟨Z1763,Z6233,Z1763,Z1763⟩,⟨(R u116 Z2677 116),(R (R Z6959 u21 21) u85 85),(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨(R u91 Z557 91),Z3775,(R Z7841 u128 128),(R u91 Z557 91)⟩,⟨Z1248,(R Z5138 u36 36),Z1248,Z1248⟩,⟨(R u121 Z2096 121),(R (R Z6408 u21 21) u85 85),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u56 Z2869 56),Z7333,(R u56 Z2869 56),(R u56 Z2869 56)⟩⟩,⟨⟨Z711,(R Z4048 u8 8),Z711,Z711⟩,⟨(R u91 Z1423 91),Z5481,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u37 Z2284 37),(R Z6617 u104 104),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u116 (R u108 Z3092 108) 116),Z7451,(R u116 (R u108 Z3092 108) 116),(R u116 (R u108 Z3092 108) 116)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3337,(R (R Z7591 u21 21) u85 85),(R u1 Z36 1)⟩,⟨Z908,Z4669,Z908,Z908⟩,⟨(R u91 Z1591 91),Z5976,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u57 Z2493 57),Z6851,(R u57 Z2493 57),(R u57 Z2493 57)⟩⟩,⟨⟨(R u71 Z335 71),Z3603,(R Z7733 u104 104),(R u71 Z335 71)⟩,⟨Z1113,(R Z4887 u8 8),Z1113,Z1113⟩,⟨(R u116 Z1847 116),Z6286,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u37 Z2706 37),Z6980,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R u74 Z603 74),Z3826,(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R Z1328 u10 10),Z5171,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R u108 Z2154 108),(R (R Z6440 u21 21) u85 85),(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u57 Z2929 57),Z7360,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z754,Z4212,Z754,Z754⟩,⟨(R Z1495 u85 85),Z5570,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2330,(R Z6672 u128 128),Z2330,Z2330⟩,⟨(R u121 Z3150 121),(R Z7482 u128 128),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨Z88,Z3410,(R (R Z7620 u21 21) u85 85),Z88⟩,⟨Z935,(R (R Z4758 u8 8) u36 36),Z935,Z935⟩,⟨Z1626,(R Z6026 u128 128),Z1626,Z1626⟩,⟨(R Z2563 u52 52),(R Z6882 u128 128),(R Z2563 u52 52),(R Z2563 u52 52)⟩⟩,⟨⟨(R Z405 u104 104),Z3665,Z7761,(R Z405 u104 104)⟩,⟨(R Z1144 u85 85),(R Z5063 u36 36),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u101 Z1894 101),Z6325,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u56 Z2764 56),(R Z7011 u104 104),(R u56 Z2764 56),(R u56 Z2764 56)⟩⟩,⟨⟨Z647,Z3864,Z647,Z647⟩,⟨(R u27 Z1365 27),Z5265,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2203 108),Z6514,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u57 Z2948 57),(R (R Z7398 u21 21) u85 85),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z781,Z4324,Z781,Z781⟩,⟨Z1513,(R Z5670 u36 36),Z1513,Z1513⟩,⟨Z2369,(R (R Z6766 u21 21) u85 85),Z2369,Z2369⟩,⟨Z3201,Z7506,Z3201,Z3201⟩⟩⟩,⟨⟨⟨Z141,Z3470,Z7650,Z141⟩,⟨Z995,(R Z4801 u8 8),Z995,Z995⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6068,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2585,Z6935,Z2585,Z2585⟩⟩,⟨⟨(R u74 Z506 74),Z3721,(R Z7795 u128 128),(R u74 Z506 74)⟩,⟨Z1202,Z5095,Z1202,Z1202⟩,⟨(R u37 Z1960 37),Z6365,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u56 Z2810 56),Z7297,(R u56 Z2810 56),(R u56 Z2810 56)⟩⟩,⟨⟨Z687,(R Z3984 u8 8),Z687,Z687⟩,⟨(R u91 Z1388 91),Z5431,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2262 108),Z6578,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u121 Z2981 121),(R (R Z7421 u21 21) u85 85),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z812,Z4444,Z812,Z812⟩,⟨Z1533,Z5752,Z1533,Z1533⟩,⟨Z2404,(R (R Z6793 u21 21) u85 85),Z2404,Z2404⟩,⟨Z3237,(R Z7541 u104 104),Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u56 Z3278 56),(R (R Z7576 u21 21) u85 85),(R u65 Z19 65)⟩,⟨(R u65 Z872 65),(R Z4568 u36 36),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1553,Z5850,Z1553,Z1553⟩,⟨Z2445,Z6823,Z2445,Z2445⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3570,Z7691,(R (R Z271 u8 8) u38 38)⟩,⟨(R u116 Z1033 116),(R Z4858 u8 8),(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R Z1788 u36 36),Z6254,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u116 Z2687 116),(R (R (R Z6963 u21 21) u85 85) u104 104),(R u116 Z2687 116),(R u116 Z2687 116)⟩⟩,⟨⟨Z570,Z3783,(R Z7848 u128 128),Z570⟩,⟨(R Z1252 u120 120),(R Z5148 u36 36),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨Z2112,(R (R (R Z6417 u21 21) u85 85) u104 104),Z2112,Z2112⟩,⟨(R u56 Z2879 56),Z7338,(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨(R u74 Z715 74),Z4116,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u91 Z1428 91),Z5491,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u37 Z2291 37),(R Z6624 u104 104),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 Z3110 57),Z7458,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3343,(R (R (R Z7596 u21 21) u85 85) u128 128),(R u1 Z42 1)⟩,⟨Z918,Z4692,Z918,Z918⟩,⟨(R u91 Z1598 91),Z5984,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u121 Z2529 121),(R Z6858 u104 104),(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨(R u71 (R Z350 u69 69) 71),Z3632,Z7739,(R u71 (R Z350 u69 69) 71)⟩,⟨Z1132,(R Z4901 u8 8),Z1132,Z1132⟩,⟨(R u116 (R u108 Z1858 108) 116),(R (R Z6297 u21 21) u85 85),(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R Z2722 u21 21),Z6989,(R Z2722 u21 21),(R Z2722 u21 21)⟩⟩,⟨⟨(R u108 (R u74 Z607 74) 108),Z3835,(R u108 (R u74 Z607 74) 108),(R u108 (R u74 Z607 74) 108)⟩,⟨Z1344,Z5177,Z1344,Z1344⟩,⟨(R u108 (R u74 Z2158 74) 108),(R (R (R Z6446 u21 21) u85 85) u128 128),(R u108 (R u74 Z2158 74) 108),(R u108 (R u74 Z2158 74) 108)⟩,⟨(R u121 Z2933 121),Z7367,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u71 Z759 71),Z4256,(R u71 Z759 71),(R u71 Z759 71)⟩,⟨Z1500,Z5591,Z1500,Z1500⟩,⟨Z2342,(R Z6686 u128 128),Z2342,Z2342⟩,⟨Z3168,(R (R Z7489 u21 21) u85 85),Z3168,Z3168⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3437,(R (R Z7625 u21 21) u85 85),(R u1 Z103 1)⟩,⟨(R u91 Z964 91),(R Z4762 u8 8),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1640,Z6042,Z1640,Z1640⟩,⟨(R u116 Z2570 116),Z6920,(R u116 Z2570 116),(R u116 Z2570 116)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3691,(R Z7768 u128 128),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1148,Z5072,Z1148,Z1148⟩,⟨(R u101 Z1899 101),Z6341,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R Z2778 u38 38),Z7022,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R Z668 u69 69),Z3874,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u27 Z1372 27),Z5312,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2250 108),Z6546,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u57 Z2952 57),Z7405,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z790,Z4348,Z790,Z790⟩,⟨Z1520,(R Z5709 u36 36),Z1520,Z1520⟩,⟨Z2377,Z6777,Z2377,Z2377⟩,⟨(R Z3205 u128 128),(R Z7511 u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3491,Z7657,(R (R Z166 u8 8) u36 36)⟩,⟨(R Z1011 u52 52),(R Z4805 u8 8),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6080,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2594,Z6940,Z2594,Z2594⟩⟩,⟨⟨(R u74 Z510 74),Z3743,(R Z7806 u104 104),(R u74 Z510 74)⟩,⟨(R u56 Z1216 56),Z5101,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u37 Z1972 37),Z6380,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2824,(R Z7306 u128 128),Z2824,Z2824⟩⟩,⟨⟨Z699,(R Z4000 u8 8),Z699,Z699⟩,⟨(R u91 Z1392 91),Z5447,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2267 108),Z6590,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7428,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z817,Z4468,Z817,Z817⟩,⟨Z1537,(R Z5760 u36 36),Z1537,Z1537⟩,⟨Z2418,Z6800,Z2418,Z2418⟩,⟨(R Z3258 u128 128),Z7554,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u56 Z3282 56),(R (R (R Z7580 u21 21) u85 85) u104 104),(R u65 Z25 65)⟩,⟨Z890,(R Z4588 u36 36),Z890,Z890⟩,⟨(R u27 Z1566 27),Z5890,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2455,Z6830,Z2455,Z2455⟩⟩,⟨⟨Z293,Z3579,Z7700,Z293⟩,⟨Z1095,(R (R Z4866 u8 8) u36 36),Z1095,Z1095⟩,⟨Z1801,(R Z6261 u104 104),Z1801,Z1801⟩,⟨(R (R u116 Z2694 116) u120 120),(R (R Z6969 u21 21) u85 85),(R (R u116 Z2694 116) u120 120),(R (R u116 Z2694 116) u120 120)⟩⟩,⟨⟨(R (R Z589 u10 10) u44 44),Z3789,(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5155 u36 36),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R (R Z2139 u10 10) u44 44),(R (R Z6425 u21 21) u85 85),(R (R Z2139 u10 10) u44 44),(R (R Z2139 u10 10) u44 44)⟩,⟨(R u57 Z2916 57),Z7347,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z724,Z4140,Z724,Z724⟩,⟨Z1451,Z5497,Z1451,Z1451⟩,⟨(R u101 Z2311 101),(R (R Z6628 u104 104) u128 128),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z3132 121),(R Z7465 u104 104),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3355,(R (R Z7603 u21 21) u85 85),(R u65 Z64 65)⟩,⟨Z926,Z4732,Z926,Z926⟩,⟨Z1609,Z5994,Z1609,Z1609⟩,⟨Z2547,Z6869,Z2547,Z2547⟩⟩,⟨⟨(R u71 Z382 71),Z3639,(R Z7745 u104 104),(R u71 Z382 71)⟩,⟨Z1136,Z4945,Z1136,Z1136⟩,⟨(R u37 Z1879 37),Z6301,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u101 Z2738 101),Z6999,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u108 Z611 108),Z3841,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u74 Z1349 74),Z5191,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u74 Z2163 74),(R Z6464 u104 104),(R u74 Z2163 74),(R u74 Z2163 74)⟩,⟨(R u121 Z2939 121),(R Z7375 u104 104),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u71 Z765 71),(R Z4276 u36 36),(R u71 Z765 71),(R u71 Z765 71)⟩,⟨Z1505,Z5605,Z1505,Z1505⟩,⟨(R Z2351 u38 38),Z6717,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3175,(R (R (R Z7493 u21 21) u85 85) u104 104),Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3447,(R (R (R Z7632 u21 21) u85 85) u128 128),(R u65 Z116 65)⟩,⟨(R u91 Z973 91),(R Z4769 u8 8),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1649,(R (R Z6050 u21 21) u85 85),Z1649,Z1649⟩,⟨Z2577,Z6926,Z2577,Z2577⟩⟩,⟨⟨(R u65 Z447 65),Z3708,(R Z7774 u104 104),(R u65 Z447 65)⟩,⟨Z1181,Z5079,Z1181,Z1181⟩,⟨(R u101 Z1937 101),(R Z6347 u128 128),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R Z2800 u120 120),Z7028,(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨Z673,Z3879,Z673,Z673⟩,⟨(R u91 Z1379 91),(R Z5363 u36 36),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2254 108),Z6558,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u57 Z2956 57),(R (R Z7411 u21 21) u85 85),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z800,Z4380,Z800,Z800⟩,⟨Z1524,Z5719,Z1524,Z1524⟩,⟨Z2381,Z6782,Z2381,Z2381⟩,⟨Z3209,Z7525,Z3209,Z3209⟩⟩⟩,⟨⟨⟨Z186,Z3512,(R Z7662 u104 104),Z186⟩,⟨Z1018,(R Z4811 u8 8),Z1018,Z1018⟩,⟨(R (R Z1734 u36 36) u38 38),Z6084,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u116 Z2621 116),(R (R Z6946 u21 21) u85 85),(R u116 Z2621 116),(R u116 Z2621 116)⟩⟩,⟨⟨(R u27 Z522 27),Z3749,(R (R Z7811 u104 104) u128 128),(R u27 Z522 27)⟩,⟨Z1229,(R Z5117 u36 36),Z1229,Z1229⟩,⟨(R u101 Z1998 101),(R Z6398 u128 128),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R Z2855 u120 120),(R (R Z7320 u21 21) u85 85),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R u74 Z703 74),(R (R Z4012 u8 8) u36 36),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u27 Z1397 27),(R Z5454 u36 36),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2271 108),(R Z6598 u128 128),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7435,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z821,Z4508,Z821,Z821⟩,⟨Z1541,(R Z5772 u36 36),Z1541,Z1541⟩,⟨Z2429,(R (R Z6806 u21 21) u85 85),Z2429,Z2429⟩,⟨Z3265,Z7559,Z3265,Z3265⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3317,(R (R Z7586 u21 21) u85 85),(R u65 Z32 65)⟩,⟨Z901,Z4648,Z901,Z901⟩,⟨(R u91 Z1584 91),Z5930,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u108 Z2468 108),Z6842,(R u108 Z2468 108),(R u108 Z2468 108)⟩⟩,⟨⟨(R Z297 u69 69),Z3594,Z7718,(R Z297 u69 69)⟩,⟨Z1109,(R Z4874 u8 8),Z1109,Z1109⟩,⟨Z1814,Z6273,Z1814,Z1814⟩,⟨(R (R u116 Z2698 116) u120 120),(R Z6974 u104 104),(R (R u116 Z2698 116) u120 120),(R (R u116 Z2698 116) u120 120)⟩⟩,⟨⟨(R u108 (R u74 Z595 74) 108),Z3810,(R u108 (R u74 Z595 74) 108),(R u108 (R u74 Z595 74) 108)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5162,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2145 108),(R (R Z6430 u21 21) u85 85),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u57 Z2924 57),(R Z7354 u104 104),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R Z749 u7 7),Z4168,(R Z749 u7 7),(R Z749 u7 7)⟩,⟨(R Z1473 u21 21),Z5535,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨(R u101 Z2320 101),Z6665,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z3142 121),Z7477,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3375,(R (R (R Z7609 u21 21) u85 85) u104 104),(R u65 Z68 65)⟩,⟨Z931,(R Z4753 u8 8),Z931,Z931⟩,⟨Z1619,Z6010,Z1619,Z1619⟩,⟨Z2559,Z6875,Z2559,Z2559⟩⟩,⟨⟨Z390,Z3645,Z7756,Z390⟩,⟨Z1140,Z4984,Z1140,Z1140⟩,⟨(R u101 Z1889 101),Z6308,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u56 Z2755 56),Z7006,(R u56 Z2755 56),(R u56 Z2755 56)⟩⟩,⟨⟨Z640,Z3860,Z640,Z640⟩,⟨(R u74 Z1353 74),Z5215,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u108 Z2197 108),(R Z6490 u128 128),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z2943 121),Z7386,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z773,Z4308,Z773,Z773⟩,⟨Z1509,Z5637,Z1509,Z1509⟩,⟨Z2358,Z6726,Z2358,Z2358⟩,⟨Z3181,(R (R Z7499 u21 21) u85 85),Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3462,Z7643,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u91 Z982 91),(R Z4781 u8 8),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R Z1656 u128 128),Z6060,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u116 Z2581 116),(R Z6931 u128 128),(R u116 Z2581 116),(R u116 Z2581 116)⟩⟩,⟨⟨(R u74 Z492 74),Z3715,(R Z7786 u128 128),(R u74 Z492 74)⟩,⟨(R u71 Z1193 71),Z5088,(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨(R u101 Z1941 101),Z6355,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2804,(R Z7035 u128 128),Z2804,Z2804⟩⟩,⟨⟨Z680,Z3885,Z680,Z680⟩,⟨(R u91 Z1383 91),Z5388,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2258 108),(R Z6568 u128 128),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u121 Z2977 121),(R (R (R Z7415 u21 21) u85 85) u104 104),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z805,Z4416,Z805,Z805⟩,⟨Z1528,Z5736,Z1528,Z1528⟩,⟨Z2389,Z6788,Z2389,Z2389⟩,⟨Z3219,Z7534,Z3219,Z3219⟩⟩⟩,⟨⟨⟨Z191,Z3538,Z7675,Z191⟩,⟨(R u116 Z1025 116),(R Z4842 u8 8),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1759,Z6094,Z1759,Z1759⟩,⟨(R u116 Z2630 116),Z6953,(R u116 Z2630 116),(R u116 Z2630 116)⟩⟩,⟨⟨(R u91 Z546 91),Z3756,Z7834,(R u91 Z546 91)⟩,⟨Z1238,Z5129,Z1238,Z1238⟩,⟨(R u57 Z2067 57),(R (R Z6404 u21 21) u85 85),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u56 Z2862 56),(R (R Z7326 u21 21) u85 85),(R u56 Z2862 56),(R u56 Z2862 56)⟩⟩,⟨⟨Z707,(R Z4028 u8 8),Z707,Z707⟩,⟨(R u27 Z1403 27),(R Z5472 u36 36),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2275 108),(R Z6608 u104 104),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R (R Z3073 u44 44) u52 52),Z7444,(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨Z825,Z4528,Z825,Z825⟩,⟨Z1545,(R Z5782 u36 36),Z1545,Z1545⟩,⟨Z2433,(R (R (R Z6810 u21 21) u85 85) u104 104),Z2433,Z2433⟩,⟨(R u56 Z3269 56),(R Z7566 u128 128),(R u56 Z3269 56),(R u56 Z3269 56)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33783 ok33783)
