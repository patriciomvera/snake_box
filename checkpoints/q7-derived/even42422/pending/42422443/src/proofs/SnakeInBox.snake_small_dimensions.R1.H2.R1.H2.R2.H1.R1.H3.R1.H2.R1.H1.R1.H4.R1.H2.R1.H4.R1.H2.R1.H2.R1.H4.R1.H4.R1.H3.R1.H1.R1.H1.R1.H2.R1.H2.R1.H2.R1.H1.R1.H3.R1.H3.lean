import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s21644 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539327) (lf 57349) (lf 57349)) (node (lf 1351717) (lf 806241099718197260) (lf 1351717) (lf 1351717)) (node (lf 17114325179) (lf 87971265249306) (lf 17114325179) (lf 17114325179)) (lf 1657386792661942320)) (node (node (lf 1206980094170578948) (lf 1134999473396146216) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 4094009381) (lf 1112503468176310308) (lf 4094009381) (lf 4094009381)) (node (lf 1925315) (lf 7674728330355460833316) (lf 1925315) (lf 1925315)) (lf 9372081034554964132026)) (node (node (lf 5838725143) (lf 1135023667417153620) (lf 5838725143) (lf 5838725143)) (node (lf 1482805) (lf 7231817308207136849932) (lf 1482805) (lf 1482805)) (lf 14430150809) (lf 3211553)) (node (node (lf 12684861581) (lf 1080950779504492574) (lf 12684861581) (lf 12684861581)) (node (lf 1126004372998078618) (lf 6493992582353198022670) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 13134604253569890156580) (lf 3375445))) (node (node (node (lf 1335431) (lf 878304192388087836) (lf 1335431) (lf 1335431)) (node (lf 125906229469349) (lf 1112496869630050318) (lf 125906229469349) (lf 125906229469349)) (node (lf 106115691421857) (lf 792718201510559770) (lf 106115691421857) (lf 106115691421857)) (lf 2023669)) (node (node (lf 1171597) (lf 107214061240366) (lf 1171597) (lf 1171597)) (node (lf 61026184060943) (lf 15972810803) (lf 61026184060943) (lf 61026184060943)) (node (lf 6375989319) (lf 114361826410556) (lf 6375989319) (lf 6375989319)) (lf 17114816735)) (node (node (lf 10268893333) (lf 1144039662764933220) (lf 10268893333) (lf 10268893333)) (node (lf 516153) (lf 107761535320076) (lf 516153) (lf 516153)) (lf 1794203) (lf 3457327)) (node (node (lf 88521357615255) (lf 9371756729744811786280) (lf 88521357615255) (lf 88521357615255)) (node (lf 68723839311901) (lf 8191147080333092323342) (lf 68723839311901) (lf 68723839311901)) (lf 16175112361) (lf 3514795))) (node (node (node (lf 1613957) (lf 878297595452440606) (lf 1613957) (lf 1613957)) (node (lf 15503532199) (lf 81371846983700) (lf 15503532199) (lf 15503532199)) (node (lf 1728707) (lf 96767761055776) (lf 1728707) (lf 1728707)) (lf 8389566565)) (node (node (lf 1812111379) (lf 1144021519816441908) (lf 1812111379) (lf 1812111379)) (node (lf 62125695688749) (lf 135802839941188) (lf 62125695688749) (lf 62125695688749)) (node (lf 1513271053890756686) (lf 936845484885590064) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 17047617728)) (node (node (lf 85232590957989897477251082) (lf 7084306414808068325404) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1368215) (lf 936825693676290060) (lf 1368215) (lf 1368215)) (lf 69825498701911) (lf 3440955)) (node (node (lf 8191210140077751713934) (lf 8855247897879028072492) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 139100906021037) (lf 7231817312605183361044) (lf 139100906021037) (lf 139100906021037)) (lf 8389533741) (lf 3211631))) (node (node (node (lf 11208351879) (lf 783718703467708456) (lf 11208351879) (lf 11208351879)) (node (lf 1384615) (lf 882793495881351200) (lf 1384615) (lf 1384615)) (node (lf 647235) (lf 8191291205416773091360) (lf 647235) (lf 647235)) (lf 2023639)) (node (node (lf 83418980840616371454885892) (lf 1135014321366990912) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 11879686313) (lf 5460875833932270125068) (lf 11879686313) (lf 11879686313)) (lf 1745107) (lf 3162383)) (node (node (lf 33537319477261) (lf 9297915704756752678942) (lf 33537319477261) (lf 33537319477261)) (node (lf 12953526441) (lf 84671925010446) (lf 12953526441) (lf 12953526441)) (lf 193520556818464) (lf 3162439)) (node (node (lf 10805829789) (lf 8855401031261475225664) (lf 10805829789) (lf 10805829789)) (node (lf 4362592315) (lf 9932685332) (lf 4362592315) (lf 4362592315)) (lf 140203907735787) (lf 3449251)))) (node (node (node (node (lf 155655) (lf 878307490654584856) (lf 155655) (lf 155655)) (node (lf 55528894308389) (lf 1112496869495832588) (lf 55528894308389) (lf 55528894308389)) (node (lf 1581121) (lf 6493992588950267789338) (lf 1581121) (lf 1581121)) (lf 16175194289)) (node (node (lf 11610988677) (lf 878304193461829676) (lf 11610988677) (lf 11610988677)) (node (lf 103915728511141) (lf 12617932860) (lf 103915728511141) (lf 103915728511141)) (node (lf 8634058124478226382986) (lf 1071946878650204196) (lf 8634058124478226382986) (lf 8634058124478226382986)) (lf 2072827)) (node (node (lf 10671546503) (lf 1135024766928781398) (lf 10671546503) (lf 10671546503)) (node (lf 93091568025198314593337364) (lf 7231844329804901122060) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 1753240) (lf 3195173)) (node (node (lf 52229017165851) (lf 6862963506918730334248) (lf 52229017165851) (lf 52229017165851)) (node (lf 35738222026781) (lf 8191093037137563779086) (lf 35738222026781) (lf 35738222026781)) (lf 16443547813) (lf 3359063))) (node (node (node (lf 1597587) (lf 954870333855924252) (lf 1597587) (lf 1597587)) (node (lf 8412526040113757855906) (lf 1112503466699915278) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 106115557171361) (lf 882790194058133530) (lf 106115557171361) (lf 106115557171361)) (lf 2023651)) (node (node (lf 1319055) (lf 107214061633582) (lf 1319055) (lf 1319055)) (node (lf 131403519221927) (lf 882802291974373424) (lf 131403519221927) (lf 131403519221927)) (node (lf 6375989263) (lf 122058944790596) (lf 6375989263) (lf 6375989263)) (lf 17114587327)) (node (node (lf 10805780629) (lf 1135039060579942512) (lf 10805780629) (lf 10805780629)) (node (lf 516119) (lf 130851279847436) (lf 516119) (lf 516119)) (lf 16846119067) (lf 3326257)) (node (node (lf 122606352326799) (lf 9371783751342576058408) (lf 122606352326799) (lf 122606352326799)) (node (lf 95509714830349899919687724) (lf 8781496933888400261134) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (lf 16107995304) (lf 3359079))) (node (node (node (lf 11074183301) (lf 107212987498526) (lf 11074183301) (lf 11074183301)) (node (lf 8486285992611741450374) (lf 1071955127537877012) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 11953868501719538221060) (lf 114359947362336) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 16980549861)) (node (node (lf 10403094675) (lf 107214866743354) (lf 10403094675) (lf 10403094675)) (node (lf 35737416605737) (lf 999906881429028932) (lf 35737416605737) (lf 35737416605737)) (node (lf 6107603027) (lf 999902477678067772) (lf 6107603027) (lf 6107603027)) (lf 3227907)) (node (node (lf 8043492070650799079562) (lf 8855211860285916020764) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4362543157) (lf 8781587004781436207116) (lf 4362543157) (lf 4362543157)) (lf 69825364451359) (lf 3309885)) (node (node (lf 35736342749209) (lf 8855301941074556616748) (lf 35736342749209) (lf 35736342749209)) (node (lf 139101174472885) (lf 7231844334202947633172) (lf 139101174472885) (lf 139101174472885)) (lf 1639378441198141484) (lf 3457393))) (node (node (node (lf 1253509) (lf 864783491727163403) (lf 1253509) (lf 1253509)) (node (lf 12416524453) (lf 12013830180) (lf 12416524453) (lf 12416524453)) (node (lf 876635) (lf 107763145932836) (lf 876635) (lf 876635)) (lf 2056315)) (node (node (lf 99516071190661) (lf 13087014984) (lf 99516071190661) (lf 99516071190661)) (node (lf 16174686377) (lf 6493893502061884063756) (lf 16174686377) (lf 16174686377)) (lf 1745093) (lf 3326223)) (node (node (lf 103914386186389) (lf 7895981169550786134046) (lf 103914386186389) (lf 103914386186389)) (node (lf 1531963) (lf 693632412638461966) (lf 1531963) (lf 1531963)) (lf 6778806307) (lf 3424585)) (node (node (lf 12953329823) (lf 131948912312392) (lf 12953329823) (lf 12953329823)) (node (lf 4228341807) (lf 792714902975676436) (lf 4228341807) (lf 4228341807)) (lf 140203773485287) (lf 3187075)))) (node (node (node (node (lf 77978150488493595035746308) (lf 107212585041944) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88255274378863047984037892) (lf 1071955127001006092) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 35738221944865) (lf 8781388854094412939290) (lf 35738221944865) (lf 35738221944865)) (lf 1007733)) (node (node (lf 1171471) (lf 107213927219244) (lf 1171471) (lf 1171471)) (node (lf 96768634421388) (lf 573491) (lf 96768634421388) (lf 96768634421388)) (node (lf 1679557) (lf 103365904662576) (lf 1679557) (lf 1679557)) (lf 2072765)) (node (node (lf 1253401) (lf 131954482479200) (lf 1253401) (lf 1253401)) (node (lf 103915996881045) (lf 6493992581253686394892) (lf 103915996881045) (lf 103915996881045)) (lf 8255168603) (lf 3375401)) (node (node (lf 52229017165839) (lf 6641611585233067819048) (lf 52229017165839) (lf 52229017165839)) (node (lf 68723570860085) (lf 107761669537806) (lf 68723570860085) (lf 68723570860085)) (lf 61029808136231) (lf 3539287))) (node (node (node (lf 2483134469) (lf 1035935127148740636) (lf 2483134469) (lf 2483134469)) (node (lf 8412526040113757855876) (lf 12013699092) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 12953526449) (lf 1071941381092065306) (lf 12953526449) (lf 12953526449)) (lf 1859795)) (node (node (lf 1450125) (lf 107214463893556) (lf 1450125) (lf 1450125)) (node (lf 855780697969049742) (lf 1071953475719815216) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 16040845519) (lf 15972810822) (lf 16040845519) (lf 16040845519)) (lf 17114833137)) (node (node (lf 12416393365) (lf 8855148807692109463576) (lf 12416393365) (lf 12416393365)) (node (lf 1515687) (lf 8191147079233580695564) (lf 1515687) (lf 1515687)) (lf 138553096568988) (lf 3506485)) (node (node (lf 122606218076303) (lf 1080956277062434856) (lf 122606218076303) (lf 122606218076303)) (node (lf 95509714830349899516968988) (lf 8781532962685419290638) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 1007723) (lf 3539303))) (node (node (node (lf 1543626759) (lf 1026927928028200990) (lf 1543626759) (lf 1543626759)) (node (lf 1333091880732508196) (lf 1112485875318915098) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 1026932878448541828) (lf 792721500045443104) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 16443547829)) (node (node (lf 7748434236364146507923) (lf 1135014320964337722) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11216124826914795126824) (lf 1112519962998456388) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 14295916691) (lf 1071964470836248644) (lf 14295916691) (lf 14295916691)) (lf 3547567)) (node (node (lf 1286173) (lf 810733701276532764) (lf 1286173) (lf 1286173)) (node (lf 4362543145) (lf 6493920524759159963662) (lf 4362543145) (lf 4362543145)) (lf 1144036915530088654) (lf 3440961)) (node (node (lf 53328528777241) (lf 8855464070661142249516) (lf 53328528777241) (lf 53328528777241)) (node (lf 103915996946589) (lf 90169885884436) (lf 103915996946589) (lf 103915996946589)) (lf 62129856897071) (lf 3424627))) (node (node (node (lf 92369178378372) (lf 954870334661230632) (lf 92369178378372) (lf 92369178378372)) (node (lf 1515689) (lf 882803944261713956) (lf 1515689) (lf 1515689)) (node (lf 1794253) (lf 130852890460196) (lf 1794253) (lf 1794253)) (lf 8389615675)) (node (node (lf 7822122132367603810436) (lf 13087211592) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 434227) (lf 7674485122781442850828) (lf 434227) (lf 434227)) (lf 16443416725) (lf 3490073)) (node (node (lf 88521223348365) (lf 9371720695450234617886) (lf 88521223348365) (lf 88521223348365)) (node (lf 94905178124558541550665754) (lf 87970459942926) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 15504007331) (lf 3195211)) (node (node (lf 12953329817) (lf 1144046255204073568) (lf 12953329817) (lf 12953329817)) (node (lf 8523341871) (lf 846758098504220692) (lf 8523341871) (lf 8523341871)) (lf 8855513644349823500462) (lf 3416479)))) (node (node (node (node (lf 1335429) (lf 1135014318682636312) (lf 1335429) (lf 1335429)) (node (lf 99517413499043) (lf 1112485874513608718) (lf 99517413499043) (lf 99517413499043)) (node (lf 11806208975238779502624) (lf 10335338522) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 1007699)) (node (node (lf 9961593105863866925062) (lf 1135014320024813612) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 26941189316623) (lf 13960110160) (lf 26941189316623) (lf 26941189316623)) (node (lf 5436465223) (lf 122057602613296) (lf 5436465223) (lf 5436465223)) (lf 14093884496544902529086)) (node (node (lf 10330428900450345598996) (lf 1035953271707844708) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 9002857885867424759972) (lf 7674584201973245181964) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 12765696389844703002650) (lf 3522857)) (node (node (lf 52228882882575) (lf 6862999535715749363752) (lf 52228882882575) (lf 52228882882575)) (node (lf 35738221977645) (lf 130851414065166) (lf 35738221977645) (lf 35738221977645)) (lf 16040911015) (lf 3318163))) (node (node (node (lf 4630814725) (lf 878294296917508126) (lf 4630814725) (lf 4630814725)) (node (lf 3154436131) (lf 882803943187972116) (lf 3154436131) (lf 3154436131)) (node (lf 565315) (lf 90170691190816) (lf 565315) (lf 565315)) (lf 8389599349)) (node (node (lf 1712289) (lf 1035935128759353396) (lf 1712289) (lf 1712289)) (node (lf 8781505959783715618958) (lf 1071960077420576828) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 53331750412361) (lf 882802288686039088) (lf 53331750412361) (lf 53331750412361)) (lf 17047716080)) (node (node (lf 1269787) (lf 8855148809891132719132) (lf 1269787) (lf 1269787)) (node (lf 1466519) (lf 882782497476739084) (lf 1466519) (lf 1466519)) (lf 1826911) (lf 3424567)) (node (node (lf 8191075032088930599054) (lf 9372080988917983051816) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 139101174472891) (lf 8191291195521168441358) (lf 139101174472891) (lf 139101174472891)) (lf 137454927306978) (lf 3260781))) (node (node (node (lf 1171591) (lf 107212987891742) (lf 1171591) (lf 1171591)) (node (lf 97318121824421) (lf 12013797408) (lf 97318121824421) (lf 97318121824421)) (node (lf 98531217785703672605851654) (lf 7674728328156437577760) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 974951)) (node (node (lf 46732801155093) (lf 107215269396544) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879702697) (lf 130849870561350) (lf 11879702697) (lf 11879702697)) (node (lf 46734814781461) (lf 999913472794427462) (lf 46734814781461) (lf 46734814781461)) (lf 3244301)) (node (node (lf 15944730714125) (lf 6346436652957855711262) (lf 15944730714125) (lf 15944730714125)) (node (lf 8120639513) (lf 7674512145478718750734) (lf 8120639513) (lf 8120639513)) (lf 1144036915261587614) (lf 3178821)) (node (node (lf 10625756950164884652056) (lf 963865984212058158) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 9298023808194401697964) (lf 8781388850795878055956) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 110621361578709332567834702) (lf 3252619))) (node (node (node (lf 1155211) (lf 92367030124555) (lf 1155211) (lf 1155211)) (node (lf 33538393350157) (lf 90167940005924) (lf 33538393350157) (lf 33538393350157)) (node (lf 1794255) (lf 7674638258362913259556) (lf 1794255) (lf 1794255)) (lf 17114833147)) (node (node (lf 7822230220957885309060) (lf 1026937276360065108) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1482931) (lf 6936642381429482881036) (lf 1482931) (lf 1482931)) (lf 12618104419007622332438) (lf 3277083)) (node (node (lf 10805813389) (lf 8855301933377975222302) (lf 10805813389) (lf 10805813389)) (node (lf 855787295844221082) (lf 7674566188674247294990) (lf 855787295844221082) (lf 855787295844221082)) (lf 6778806309) (lf 3211601)) (node (node (lf 6644080675) (lf 806234502648332300) (lf 6644080675) (lf 6644080675)) (node (lf 12953575583) (lf 8781532965983954173972) (lf 12953575583) (lf 12953575583)) (lf 7584211025) (lf 3383707))))) (node (node (node (node (node (lf 155653) (lf 125357412614155) (lf 155653) (lf 155653)) (node (lf 55528088969251) (lf 846775145632071692) (lf 55528088969251) (lf 55528088969251)) (node (lf 12819226783) (lf 720660607472500762) (lf 12819226783) (lf 12819226783)) (lf 1974511)) (node (node (lf 1206988890263601156) (lf 1135014319756378152) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 3020201997) (lf 1071955128611618852) (lf 3020201997) (lf 3020201997)) (node (lf 1925339) (lf 8191237164420267802660) (lf 1925339) (lf 1925339)) (lf 2072701)) (node (node (lf 10671562903) (lf 1144030866671910996) (lf 10671562903) (lf 10671562903)) (node (lf 33538930286613) (lf 693631313126834188) (lf 33538930286613) (lf 33538930286613)) (lf 1753300) (lf 3277089)) (node (node (lf 6936696433977169445004) (lf 9372026940224896368670) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1548349) (lf 6936714440123032567822) (lf 1548349) (lf 1548349)) (lf 15369789637) (lf 3391829))) (node (node (node (lf 1597575) (lf 878307490923020316) (lf 1597575) (lf 1597575)) (node (lf 125906229502117) (lf 78070023610382) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953575613) (lf 8781442897289941483546) (lf 12953575613) (lf 12953575613)) (lf 2056437)) (node (node (lf 10805698701) (lf 954870335063883822) (lf 10805698701) (lf 10805698701)) (node (lf 61026049777679) (lf 15973376110) (lf 61026049777679) (lf 61026049777679)) (node (lf 7449731143) (lf 122058407919676) (lf 7449731143) (lf 7449731143)) (lf 17114816703)) (node (node (lf 10268893333) (lf 126456924405862) (lf 10268893333) (lf 10268893333)) (node (lf 466983) (lf 9395814412) (lf 466983) (lf 466983)) (lf 14967070931) (lf 3178801)) (node (node (lf 105014166282395) (lf 7084387486198430908456) (lf 105014166282395) (lf 105014166282395)) (node (lf 68723570810925) (lf 8781442890692871716878) (lf 68723570810925) (lf 68723570810925)) (lf 16108011748) (lf 3539297))) (node (node (node (lf 10000375941) (lf 878300893987373086) (lf 10000375941) (lf 10000375941)) (node (lf 15503515811) (lf 936830091722645524) (lf 15503515811) (lf 15503515811)) (node (lf 1859779) (lf 103364830920736) (lf 1859779) (lf 1859779)) (lf 8389566549)) (node (node (lf 5570207763) (lf 878307492936286266) (lf 5570207763) (lf 5570207763)) (node (lf 35737416622121) (lf 936856486645727300) (lf 35737416622121) (lf 35737416622121)) (node (lf 16174948559) (lf 1071953475719970864) (lf 16174948559) (lf 16174948559)) (lf 16913400000)) (node (node (lf 85232590957988797898440714) (lf 9297915703657241051164) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 2023575) (lf 999876089399001100) (lf 2023575) (lf 2023575)) (lf 53332690001951) (lf 3522875)) (node (node (lf 1318945) (lf 9297969755648862617644) (lf 1318945) (lf 1318945)) (node (lf 139100906021021) (lf 7674539170375017906196) (lf 139100906021021) (lf 139100906021021)) (lf 8389435437) (lf 3285391))) (node (node (node (lf 1253511) (lf 878297596123529256) (lf 1253511) (lf 1253511)) (node (lf 101716705222821) (lf 1112496870838009888) (lf 101716705222821) (lf 101716705222821)) (node (lf 745551) (lf 8781587015776552484896) (lf 745551) (lf 745551)) (lf 206716307161204)) (node (node (lf 83418980840616371656237060) (lf 1144021520621748288) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 12953460909) (lf 5903597691702104670220) (lf 12953460909) (lf 12953460909)) (lf 14295916693) (lf 3211535)) (node (node (lf 33537050976269) (lf 6420241643651337650206) (lf 33537050976269) (lf 33537050976269)) (node (lf 12953526425) (lf 6493947546356924235790) (lf 12953526425) (lf 12953526425)) (lf 1585320401457250336) (lf 3227975)) (node (node (lf 106113677910173) (lf 1080969471202164800) (lf 106113677910173) (lf 106113677910173)) (node (lf 4362592303) (lf 114359142055956) (lf 4362592303) (lf 4362592303)) (lf 132507192058031) (lf 3473785)))) (node (node (node (node (lf 286727) (lf 107212584845336) (lf 286727) (lf 286727)) (node (lf 55528088969221) (lf 76970511982604) (lf 55528088969221) (lf 55528088969221)) (node (lf 35738356260913) (lf 7231862351899992031258) (lf 35738356260913) (lf 35738356260913)) (lf 1974481)) (node (node (lf 11611119757) (lf 878307491996762156) (lf 11611119757) (lf 11611119757)) (node (lf 103915728511117) (lf 16577429564) (lf 103915728511117) (lf 103915728511117)) (node (lf 14027432133) (lf 8191291207615796346916) (lf 14027432133) (lf 14027432133)) (lf 16980598973)) (node (node (lf 14429708439) (lf 1144031966183538774) (lf 14429708439) (lf 14429708439)) (node (lf 93091568007182266614972436) (lf 720652910891106316) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 1736856) (lf 3227941)) (node (node (lf 18144022421519) (lf 7084324435803647606824) (lf 18144022421519) (lf 18144022421519)) (node (lf 68723839311931) (lf 8781388847497343172622) (lf 68723839311931) (lf 68723839311931)) (lf 15369543845) (lf 3408215))) (node (node (node (lf 1597603) (lf 963877533110681628) (lf 1597603) (lf 1597603)) (node (lf 8412490009117514285188) (lf 1112511163281424398) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12953559225) (lf 7674728324857902694426) (lf 12953559225) (lf 12953559225)) (lf 2056419)) (node (node (lf 1450127) (lf 1135014320159031342) (lf 1450127) (lf 1450127)) (node (lf 131404458762415) (lf 1112496871911751728) (lf 131404458762415) (lf 131404458762415)) (node (lf 7449731087) (lf 130855037943876) (lf 7449731087) (lf 7449731087)) (lf 140204578824415)) (node (node (lf 10805780629) (lf 138551552344184) (lf 10805780629) (lf 10805780629)) (node (lf 93696104730989123072213014) (lf 7231916387398939181068) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 16980287645) (lf 3391797)) (node (node (lf 122608365609119) (lf 864783495485456424) (lf 122608365609119) (lf 122608365609119)) (node (lf 95509714830349899919687708) (lf 882783596988366862) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (lf 1925227) (lf 3408231))) (node (node (node (lf 13221666949) (lf 954870333990141982) (lf 13221666949) (lf 13221666949)) (node (lf 1384489) (lf 806234503587856410) (lf 1384489) (lf 1384489)) (node (lf 11953940559313576148996) (lf 122056528871456) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 16980549845)) (node (node (lf 14161191059) (lf 1026927929907249210) (lf 14161191059) (lf 14161191059)) (node (lf 62125695672361) (lf 999906877402497092) (lf 62125695672361) (lf 62125695672361)) (node (lf 6107619411) (lf 1071960072789737532) (lf 6107619411) (lf 6107619411)) (lf 3252619)) (node (node (lf 8043618172539944263818) (lf 774704905868115996) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 3825639465) (lf 5682263785514463297550) (lf 3825639465) (lf 3825639465)) (lf 69825364418591) (lf 3350935)) (node (node (lf 53328528793625) (lf 8855401020266358947884) (lf 53328528793625) (lf 53328528793625)) (node (lf 106115557073053) (lf 720657308937617428) (lf 106115557073053) (lf 106115557073053)) (lf 1639378441600794668) (lf 3482023))) (node (node (node (lf 1384581) (lf 864783491928686632) (lf 1384581) (lf 1384581)) (node (lf 1384613) (lf 806241101328810020) (lf 1384613) (lf 1384613)) (node (lf 12175328519692063621130) (lf 11006427172) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 8523849851)) (node (node (lf 117110136316053) (lf 126456924258376) (lf 117110136316053) (lf 117110136316053)) (node (lf 16174817457) (lf 6936615359831718608908) (lf 16174817457) (lf 16174817457)) (lf 2007253) (lf 3227925)) (node (node (lf 10537361557) (lf 8412490003615593103390) (lf 10537361557) (lf 10537361557)) (node (lf 34638710399003) (lf 7674539167076483022862) (lf 34638710399003) (lf 34638710399003)) (lf 106993846205060452603936802) (lf 3457353)) (node (node (lf 10805813401) (lf 1080981565830070358) (lf 10805813401) (lf 10805813401)) (node (lf 4228341791) (lf 7674638249566820237332) (lf 4228341791) (lf 4228341791)) (lf 140203773452463) (lf 3219847)))) (node (node (node (node (lf 1106053) (lf 1026927927625547800) (lf 1106053) (lf 1106053)) (node (lf 88255274414894044026257412) (lf 806234502782550030) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 35737953509409) (lf 96767358402586) (lf 35737953509409) (lf 35737953509409)) (lf 958547)) (node (node (lf 25840603750407) (lf 1026927928967725100) (lf 25840603750407) (lf 25840603750407)) (node (lf 103365905588364) (lf 1466438) (lf 103365905588364) (lf 103365905588364)) (node (lf 13758931085) (lf 107763951239216) (lf 13758931085) (lf 13758931085)) (lf 16980549821)) (node (node (lf 18143619768341) (lf 13087211616) (lf 18143619768341) (lf 18143619768341)) (node (lf 134702859460773) (lf 6936714439023520940044) (lf 134702859460773) (lf 134702859460773)) (lf 6376087579) (lf 3408169)) (node (node (lf 52231030448159) (lf 6862972514117985091624) (lf 52231030448159) (lf 52231030448159)) (node (lf 33539064438813) (lf 9530032142) (lf 33539064438813) (lf 33539064438813)) (lf 13208400242012121219110) (lf 3391835))) (node (node (node (lf 4630618117) (lf 1080971123422527516) (lf 4630618117) (lf 4630618117)) (node (lf 1368103) (lf 16577101844) (lf 1368103) (lf 1368103)) (node (lf 12953526433) (lf 8191291202118238208026) (lf 12953526433) (lf 12953526433)) (lf 1859763)) (node (node (lf 1712269) (lf 954870335466537012) (lf 1712269) (lf 1712269)) (node (lf 1071961176731410598) (lf 1112519961656279088) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14966972559) (lf 122059750096976) (lf 14966972559) (lf 14966972559)) (lf 17114833089)) (node (node (lf 1319065) (lf 8855211858086892765208) (lf 1319065) (lf 1319065)) (node (lf 1515671) (lf 8781442889593360089100) (lf 1515671) (lf 1515671)) (lf 138553096503452) (lf 3522869)) (node (node (lf 122606218043535) (lf 1134999473396383784) (lf 122606218043535) (lf 122606218043535)) (node (lf 106115557187765) (lf 936826793187917838) (lf 106115557187765) (lf 106115557187765)) (lf 8255299691) (lf 3178861))) (node (node (node (lf 2617368583) (lf 1035935127282958366) (lf 2617368583) (lf 2617368583)) (node (lf 1333096278779019300) (lf 846775146571595802) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 56630687899719) (lf 8781442900588476366880) (lf 56630687899719) (lf 56630687899719)) (lf 16443416757)) (node (node (lf 1220629) (lf 1144021520219095098) (lf 1220629) (lf 1220629)) (node (lf 11216124835161333678124) (lf 114354578571315) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 14430134419) (lf 8191291225207982391364) (lf 14430134419) (lf 14430134419)) (lf 3383707)) (node (node (lf 18143888236565) (lf 8855301932278463594524) (lf 18143888236565) (lf 18143888236565)) (node (lf 4362543129) (lf 6936642382528994508814) (lf 4362543129) (lf 4362543129)) (lf 1004422578034032798) (lf 3506497)) (node (node (lf 53330676293661) (lf 1080958476622889004) (lf 53330676293661) (lf 53330676293661)) (node (lf 139100905971885) (lf 7231862348601457147924) (lf 139100905971885) (lf 139100905971885)) (lf 69826572574767) (lf 3473779))) (node (node (node (lf 106507) (lf 107213658783784) (lf 106507) (lf 106507)) (node (lf 1417261) (lf 1112496871106445348) (lf 1417261) (lf 1417261)) (node (lf 1925325) (lf 6936768495413189017636) (lf 1925325) (lf 1925325)) (lf 8523833435)) (node (node (lf 7822230220957885309074) (lf 138551552344136) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 483379) (lf 8190993956846249820172) (lf 483379) (lf 483379)) (lf 14295802005) (lf 3522841)) (node (node (lf 103914654638229) (lf 7084333437505344225310) (lf 103914654638229) (lf 103914654638229)) (node (lf 11585104751532957909018) (lf 6493974567954688507918) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 8634112179769926238370) (lf 3293515)) (node (node (lf 864779649745649816) (lf 135804584968243) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 8523341855) (lf 8781496937186935144468) (lf 8523341855) (lf 8523341855)) (lf 9372026984762365821102) (lf 3441021)))) (node (node (node (node (lf 1597573) (lf 878294296783290396) (lf 1597573) (lf 1597573)) (node (lf 125906229436579) (lf 846775145766289422) (lf 125906229436579) (lf 125906229436579)) (node (lf 11806208975238511067168) (lf 114359544709146) (lf 11806208975238511067168) (lf 11806208975238511067168)) (lf 1007667)) (node (node (lf 9961593105864873598986) (lf 1144021519279570988) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 61026184060967) (lf 13959618640) (lf 61026184060967) (lf 61026184060967)) (node (lf 6376005711) (lf 130853695766576) (lf 6376005711) (lf 6376005711)) (lf 14093884496544902398014)) (node (node (lf 1261038683667218452) (lf 1080989267981631588) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 9002857885867424759956) (lf 8191093036038052151308) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1827035) (lf 3457325)) (node (node (lf 86440483642843358226989070) (lf 7084360464600666636328) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 35738221977629) (lf 7231916388498450808846) (lf 35738221977629) (lf 35738221977629)) (lf 1108016365720846502) (lf 3408225))) (node (node (node (lf 1155205) (lf 774706006654812190) (lf 1155205) (lf 1155205)) (node (lf 3154436103) (lf 1112496870032703508) (lf 3154436103) (lf 3154436103)) (node (lf 581699) (lf 6493992592248802672672) (lf 581699) (lf 581699)) (lf 8121131109)) (node (node (lf 1712305) (lf 1080971125033140276) (lf 1712305) (lf 1712305)) (node (lf 1071961176664227982) (lf 107756837699635) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 62128917192777) (lf 7674728336952530599984) (lf 62128917192777) (lf 62128917192777)) (lf 139654890127552)) (node (node (lf 32437673631771) (lf 6346436651858344083484) (lf 32437673631771) (lf 32437673631771)) (node (lf 1564839) (lf 7674728317161321299980) (lf 1564839) (lf 1564839)) (lf 53332690034775) (lf 3473719)) (node (node (lf 8191210140627843104918) (lf 6641611587432091074604) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 103916399665325) (lf 8781587005880947834894) (lf 103916399665325) (lf 103916399665325)) (lf 7584178277) (lf 3309933))) (node (node (node (lf 1237127) (lf 1135014319085289502) (lf 1237127) (lf 1237127)) (node (lf 11342766245) (lf 10738393120) (lf 11342766245) (lf 11342766245)) (node (lf 98531217821735768159698950) (lf 936836688792567840) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 974935)) (node (node (lf 46732801187861) (lf 1026927930309902400) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953460911) (lf 999913478498795600) (lf 12953460911) (lf 12953460911)) (node (lf 64327135043605) (lf 1071971067906097222) (lf 64327135043605) (lf 64327135043605)) (lf 3260685)) (node (node (lf 33537051025421) (lf 6420223629252828135454) (lf 33537051025421) (lf 33537051025421)) (node (lf 12953526453) (lf 8191020979543525720078) (lf 12953526453) (lf 12953526453)) (lf 9371950412022486253726) (lf 3195205)) (node (node (lf 10625756967207516225564) (lf 1080959575597514798) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 9298023808194401697948) (lf 96766955749396) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 110620845065368920025317422) (lf 3375481))) (node (node (node (lf 1171595) (lf 92367030345768) (lf 1171595) (lf 1171595)) (node (lf 4094042157) (lf 936838887815667748) (lf 4094042157) (lf 4094042157)) (node (lf 1925327) (lf 8191147092427720228900) (lf 1925327) (lf 1925327)) (lf 16980598971)) (node (node (lf 2080579607) (lf 1035944475614822484) (lf 2080579607) (lf 2080579607)) (node (lf 1532083) (lf 7231790286609372577804) (lf 1532083) (lf 1532083)) (lf 14967038163) (lf 3359007)) (node (node (lf 12684894365) (lf 1080950779504295966) (lf 12684894365) (lf 12684894365)) (node (lf 1126004373065261234) (lf 8191075022739054264334) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 7852564549) (lf 3244369)) (node (node (lf 10699552943005363372067) (lf 1112479277309526028) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 17114341567) (lf 936830091722801172) (lf 17114341567) (lf 17114341567)) (lf 7584210993) (lf 3408255))))) (node (node (node (node (node (lf 286725) (lf 878288798956634136) (lf 286725) (lf 286725)) (node (lf 29140078370853) (lf 882782497342382092) (lf 29140078370853) (lf 29140078370853)) (node (lf 17114325167) (lf 7674566195271317061658) (lf 17114325167) (lf 17114325167)) (lf 16175194321)) (node (node (lf 1206988891270258698) (lf 1144021519011135528) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 4094009357) (lf 12013928496) (lf 4094009357) (lf 4094009357)) (node (lf 1794187) (lf 936838887815823396) (lf 1794187) (lf 1794187)) (lf 8389615677)) (node (node (lf 14429659287) (lf 117660831187030) (lf 14429659287) (lf 14429659287)) (node (lf 33538661720085) (lf 7674539165976971395084) (lf 33538661720085) (lf 33538661720085)) (lf 14363033752) (lf 3326241)) (node (node (lf 1302559) (lf 6420241649148895789096) (lf 1302559) (lf 1302559)) (node (lf 35738222026805) (lf 738668408912248846) (lf 35738222026805) (lf 35738222026805)) (lf 15369789605) (lf 3490133))) (node (node (node (lf 1204363) (lf 85771235688476) (lf 1204363) (lf 1204363)) (node (lf 125906229436549) (lf 78073312100366) (lf 125906229436549) (lf 125906229436549)) (node (lf 12953575601) (lf 7231970438291049119770) (lf 12953575601) (lf 12953575601)) (lf 2007251)) (node (node (lf 11879440525) (lf 107214061436974) (lf 11879440525) (lf 11879440525)) (node (lf 61027123585039) (lf 15972884590) (lf 61027123585039) (lf 61027123585039)) (node (lf 5302181903) (lf 13153910852) (lf 5302181903) (lf 5302181903)) (lf 17114718431)) (node (node (lf 10805780631) (lf 1135033563021803622) (lf 10805780631) (lf 10805780631)) (node (lf 466967) (lf 114358605185036) (lf 466967) (lf 466967)) (lf 16846151899) (lf 3211569)) (node (node (lf 122606352326811) (lf 837761897721184296) (lf 122606352326811) (lf 122606352326811)) (node (lf 68723570810909) (lf 7231970431693979353102) (lf 68723570810909) (lf 68723570810909)) (lf 15436906664) (lf 3228003))) (node (node (node (lf 11074117765) (lf 878304192522305566) (lf 11074117765) (lf 11074117765)) (node (lf 15503581351) (lf 936847138716516372) (lf 15503581351) (lf 15503581351)) (node (lf 1613893) (lf 107762877497376) (lf 1613893) (lf 1613893)) (lf 8389566517)) (node (node (lf 5570256915) (lf 107214866546746) (lf 5570256915) (lf 5570256915)) (node (lf 62125695688745) (lf 1112503470323793988) (lf 62125695688745) (lf 62125695688745)) (node (lf 131955422773452) (lf 882808885755805756) (lf 131955422773452) (lf 131955422773452)) (lf 3162371)) (node (node (lf 102815008792731) (lf 6641602571436743295004) (lf 102815008792731) (lf 102815008792731)) (node (lf 9076653869361316282518) (lf 1071933684510670860) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 69825498701855) (lf 3195197)) (node (node (lf 35736342749213) (lf 8855274919476792344620) (lf 35736342749213) (lf 35736342749213)) (node (lf 106115557138605) (lf 87970862596116) (lf 106115557138605) (lf 106115557138605)) (lf 1639371844128374828) (lf 3309935))) (node (node (node (lf 1384583) (lf 878300894658461736) (lf 1384583) (lf 1384583)) (node (lf 11879653541) (lf 936847139521822752) (lf 11879653541) (lf 11879653541)) (node (lf 876623) (lf 96768029491236) (lf 876623) (lf 876623)) (lf 1693419988264583224)) (node (node (lf 99516071190675) (lf 116561319460936) (lf 99516071190675) (lf 99516071190675)) (node (lf 16174686381) (lf 6051171644292049518604) (lf 16174686381) (lf 16174686381)) (lf 14295916741) (lf 3244303)) (node (node (lf 10805813403) (lf 6641602572536254922782) (lf 10805813403) (lf 10805813403)) (node (lf 12416524441) (lf 6936669404126758780942) (lf 12416524441) (lf 12416524441)) (lf 193520556703776) (lf 3375433)) (node (node (lf 10805829785) (lf 9372026958916594040896) (lf 10805829785) (lf 10805829785)) (node (lf 4362592287) (lf 130851816718356) (lf 4362592287) (lf 4362592287)) (lf 140203907735759) (lf 3506553)))) (node (node (node (node (lf 548871) (lf 954870333587488792) (lf 548871) (lf 548871)) (node (lf 55528894341157) (lf 98415686500364) (lf 55528894341157) (lf 55528894341157)) (node (lf 35738222010417) (lf 738675005982015514) (lf 35738222010417) (lf 35738222010417)) (lf 1974449)) (node (node (lf 112711552966797) (lf 107213927022636) (lf 112711552966797) (lf 112711552966797)) (node (lf 103915460010125) (lf 13154803780) (lf 103915460010125) (lf 103915460010125)) (node (lf 1712333) (lf 8781587017975575740452) (lf 1712333) (lf 1712333)) (lf 2072821)) (node (node (lf 14429642887) (lf 125357412614240) (lf 14429642887) (lf 14429642887)) (node (lf 103916265447589) (lf 7674566187574735667212) (lf 103916265447589) (lf 103916265447589)) (lf 1794139) (lf 3309861)) (node (node (lf 52229017165847) (lf 8855211866882985787432) (lf 52229017165847) (lf 52229017165847)) (node (lf 33539064504365) (lf 96766553096206) (lf 33539064504365) (lf 33539064504365)) (lf 1099004218327990436) (lf 3424599))) (node (node (node (lf 7158066364012550996100) (lf 107212853477404) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8412526037914533249156) (lf 806229005626982420) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12953559217) (lf 8781532969282489057306) (lf 12953559217) (lf 12953559217)) (lf 2056403)) (node (node (lf 1712271) (lf 878304193998700596) (lf 1712271) (lf 1712271)) (node (lf 131403384938639) (lf 1112503468981616688) (lf 131403384938639) (lf 131403384938639)) (node (lf 14966989007) (lf 13959299142) (lf 14966989007) (lf 14966989007)) (lf 140203773386943)) (node (node (lf 12416393365) (lf 139651063988344) (lf 12416393365) (lf 12416393365)) (node (lf 1515699) (lf 792710504929165324) (lf 1515699) (lf 1515699)) (lf 138553096569036) (lf 3424565)) (node (node (lf 87421577519247) (lf 9298023796645367906344) (lf 87421577519247) (lf 87421577519247)) (node (lf 95509714830349899919622172) (lf 7674728318260832927758) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 909419) (lf 3424615))) (node (node (node (lf 13221798021) (lf 963877533244899358) (lf 13221798021) (lf 13221798021)) (node (lf 31339370061861) (lf 12013748250) (lf 31339370061861) (lf 31339370061861)) (node (lf 11953940565910645915652) (lf 130852622024736) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 16980549813)) (node (node (lf 10403111059) (lf 1080971125435793466) (lf 10403111059) (lf 10403111059)) (node (lf 62126769446957) (lf 1112511166905303108) (lf 62126769446957) (lf 62126769446957)) (node (lf 6107586579) (lf 936856480001867844) (lf 6107586579) (lf 6107586579)) (lf 3326211)) (node (node (lf 8043618171440365453450) (lf 9297933718055750565916) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 3825639449) (lf 6051198666989325418510) (lf 3825639449) (lf 3825639449)) (lf 105784551419033653416149022) (lf 3375425)) (node (node (lf 53330676293663) (lf 9371909854331165917228) (lf 53330676293663) (lf 53330676293663)) (node (lf 139101174472877) (lf 7674566191972782178324) (lf 139101174472877) (lf 139101174472877)) (lf 1957999) (lf 3359091))) (node (node (node (lf 11342651525) (lf 878307491728326696) (lf 11342651525) (lf 11342651525)) (node (lf 12416589993) (lf 1112485875990003748) (lf 12416589993) (lf 12416589993)) (node (lf 1695949) (lf 114360215797796) (lf 1695949) (lf 1695949)) (lf 8389615723)) (node (node (lf 117110136348821) (lf 131948912115779) (lf 117110136348821) (lf 117110136348821)) (node (lf 8855301943827497320616) (lf 7231763265011608305676) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 1745045) (lf 3375385)) (node (node (lf 10537361549) (lf 8855211861385427648542) (lf 10537361549) (lf 10537361549)) (node (lf 67624059232283) (lf 8781343811501069385742) (lf 67624059232283) (lf 67624059232283)) (lf 15504023779) (lf 3539273)) (node (node (lf 106113677893785) (lf 1080989262411497568) (lf 106113677893785) (lf 106113677893785)) (node (lf 8523341883) (lf 8781442893991406600212) (lf 8523341883) (lf 8523341883)) (lf 9372026984762366017742) (lf 3375485)))) (node (node (node (node (lf 1138821) (lf 1080971123154092056) (lf 1138821) (lf 1138821)) (node (lf 88255274414894044227608580) (lf 12013649934) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 11806208975238779568176) (lf 103364428267546) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 1007735)) (node (node (lf 9961448981879698046982) (lf 1080971124496269356) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 846773498580074636) (lf 974918) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1679501) (lf 11811733552) (lf 1679501) (lf 1679501)) (lf 2089087)) (node (node (lf 31338296188949) (lf 138551552344160) (lf 31338296188949) (lf 31338296188949)) (node (lf 134702322458773) (lf 7231862344203410636812) (lf 134702322458773) (lf 134702322458773)) (lf 6107586587) (lf 3424553)) (node (node (lf 17044242358287) (lf 7084333443002902364200) (lf 17044242358287) (lf 17044242358287)) (node (lf 68723570860077) (lf 114358739402766) (lf 68723570860077) (lf 68723570860077)) (lf 13208400238163494748198) (lf 3490139))) (node (node (node (lf 2483200005) (lf 107212853674012) (lf 2483200005) (lf 2483200005)) (node (lf 3154452519) (lf 806241100255068180) (lf 3154452519) (lf 3154452519)) (node (lf 7121298999747529801888) (lf 8781587012478017601562) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 9224480056518695862450)) (node (node (lf 14027071629) (lf 107214464090164) (lf 14027071629) (lf 14027071629)) (node (lf 1071953480082833550) (lf 882808893070671932) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 16040714383) (lf 130855843250256) (lf 16040714383) (lf 16040714383)) (lf 17114734785)) (node (node (lf 12416458905) (lf 8855301930079440338968) (lf 12416458905) (lf 12416458905)) (node (lf 1564851) (lf 7231970430594467725324) (lf 1564851) (lf 1564851)) (lf 1135026967093543068) (lf 3359031)) (node (node (lf 122608365592719) (lf 1134999473396580392) (lf 122608365592719) (lf 122608365592719)) (node (lf 106115557187757) (lf 999877188910628878) (lf 106115557187757) (lf 106115557187757)) (lf 16040943843) (lf 3195245))) (node (node (node (lf 4764852231) (lf 1080950781316562974) (lf 4764852231) (lf 4764852231)) (node (lf 1333096279248805926) (lf 882803943590625306) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 98531217821735768226848834) (lf 846764695573987360) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 991351)) (node (node (lf 46731190509587) (lf 107215269199936) (lf 46731190509587) (lf 46731190509587)) (node (lf 11216124835161333661736) (lf 114357195898950) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 8043744303020015894674) (lf 8781587035567761784900) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3178765)) (node (node (lf 18143888236557) (lf 1080949679992864796) (lf 18143888236557) (lf 18143888236557)) (node (lf 8120705081) (lf 7231790287708884205582) (lf 8120705081) (lf 8120705081)) (lf 1144036915530088606) (lf 3522881)) (node (node (lf 53330676293657) (lf 9298239971626505338924) (lf 53330676293657) (lf 53330676293657)) (node (lf 139100905971869) (lf 738671707447132180) (lf 139100905971869) (lf 139100905971869)) (lf 69826438291503) (lf 3506547))) (node (node (node (lf 122891) (lf 1026927928699289640) (lf 122891) (lf 122891)) (node (lf 26941055082509) (lf 90164651515940) (lf 26941055082509) (lf 26941055082509)) (node (lf 1679499) (lf 7231916400593078714404) (lf 1679499) (lf 1679499)) (lf 8523833403)) (node (node (lf 7822230218758660702340) (lf 139651063988296) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 417827) (lf 8781289767206029213708) (lf 417827) (lf 417827)) (lf 1761367) (lf 3162395)) (node (node (lf 10805813397) (lf 783713203023888414) (lf 10805813397) (lf 10805813397)) (node (lf 105016045559963) (lf 7231844330904412749838) (lf 105016045559963) (lf 105016045559963)) (lf 1876069) (lf 3342667)) (node (node (lf 1335331) (lf 806222408020246540) (lf 1335331) (lf 1335331)) (node (lf 12953575611) (lf 882786895523250196) (lf 12953575611) (lf 12953575611)) (lf 9372026984762097385646) (lf 3539325)))) (node (node (node (node (lf 1138823) (lf 878297595318222876) (lf 1138823) (lf 1138823)) (node (lf 99517413531813) (lf 882783596854009870) (lf 99517413531813) (lf 99517413531813)) (node (lf 11806208974138999439392) (lf 130852219371546) (lf 11806208974138999439392) (lf 11806208974138999439392)) (lf 811091)) (node (node (lf 11745353871) (lf 878300895061114926) (lf 11745353871) (lf 11745353871)) (node (lf 34637904994319) (lf 16577593424) (lf 34637904994319) (lf 34637904994319)) (node (lf 7449747535) (lf 107764756545596) (lf 7449747535) (lf 7449747535)) (lf 14093884494345342271550)) (node (node (lf 1261038684137005078) (lf 125357412778084) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 9002839869819446395028) (lf 8781388846397831544844) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1794259) (lf 3359023)) (node (node (lf 86441664369572614550798358) (lf 810740299956912168) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 68723839311925) (lf 792711604440793102) (lf 68723839311925) (lf 68723839311925)) (lf 16175128805) (lf 3440993))) (node (node (node (lf 1220741) (lf 878296495940796446) (lf 1220741) (lf 1220741)) (node (lf 6912598055) (lf 81368558493716) (lf 6912598055) (lf 6912598055)) (node (lf 811075) (lf 6936714450018637217824) (lf 811075) (lf 811075)) (lf 8121131093)) (node (node (lf 936845490254889100) (lf 107214464286772) (lf 936845490254889100) (lf 936845490254889100)) (node (lf 1450033) (lf 107764152582212) (lf 1450033) (lf 1450033)) (node (lf 1513262256791076936) (lf 8191237171017337569328) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 17047716032)) (node (node (lf 50031738724379) (lf 6641584557038233780252) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564823) (lf 8191237151226128269324) (lf 1564823) (lf 1564823)) (lf 69825498701915) (lf 3522871)) (node (node (lf 8191210140627843104910) (lf 8855220876281263800364) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 103916399665309) (lf 8781650056275731136526) (lf 103916399665309) (lf 103916399665309)) (lf 8389533797) (lf 3342701))) (node (node (node (lf 1368199) (lf 1144021518340046878) (lf 1368199) (lf 1368199)) (node (lf 11342766245) (lf 16577200160) (lf 11342766245) (lf 11342766245)) (node (lf 44535120453701) (lf 999887084515278880) (lf 44535120453701) (lf 44535120453701)) (lf 2089207)) (node (node (lf 83417800140907063963435012) (lf 1080971125838446656) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16174686383) (lf 1112511167710609488) (lf 16174686383) (lf 16174686383)) (node (lf 1531287650685304900) (lf 1071978764487606342) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 3293453)) (node (node (lf 18143888187405) (lf 7084306415907579953182) (lf 18143888187405) (lf 18143888187405)) (node (lf 12416622761) (lf 8781316789903305113614) (lf 12416622761) (lf 12416622761)) (lf 53332689952801) (lf 3227973)) (node (node (lf 10625756967207516225560) (lf 1080962874132398132) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 9298023808194401632412) (lf 103364025614356) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 110621361578709332567638062) (lf 3408249))) (node (node (node (lf 1269899) (lf 107213658980392) (lf 1269899) (lf 1269899)) (node (lf 3288702989) (lf 936847139790258212) (lf 3288702989) (lf 3288702989)) (node (lf 1695883) (lf 8781442902787499622436) (lf 1695883) (lf 1695883)) (lf 17114816699)) (node (node (lf 5838675991) (lf 1080980471888609364) (lf 5838675991) (lf 5838675991)) (node (lf 1466531) (lf 666609715362562060) (lf 1466531) (lf 1466531)) (lf 14967038103) (lf 3440927)) (node (node (lf 10537312397) (lf 963857188119035934) (lf 10537312397) (lf 10537312397)) (node (lf 9224227824150620029082) (lf 8781370833098833657870) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 7852564517) (lf 3293521)) (node (node (lf 11208532131) (lf 12013633548) (lf 11208532131) (lf 11208532131)) (node (lf 12819325103) (lf 8191291198819703324692) (lf 12819325103) (lf 12819325103)) (lf 62129856716849) (lf 3441023))))) (node (node (node (node (node (lf 90119) (lf 878300893584719896) (lf 90119) (lf 90119)) (node (lf 55528357437477) (lf 882803942651101196) (lf 55528357437477) (lf 55528357437477)) (node (lf 17114325151) (lf 90170288537626) (lf 17114325151) (lf 17114325151)) (lf 16175194289)) (node (node (lf 9887652997285959254020) (lf 878300894926897196) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 11068316686594672459788) (lf 16577331248) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 1925259) (lf 999889283538534436) (lf 1925259) (lf 1925259)) (lf 1711436586065756220)) (node (node (lf 14429642899) (lf 1026938375871692886) (lf 14429642899) (lf 14429642899)) (node (lf 93091568025198314593337380) (lf 87970325725196) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 14363033752) (lf 3457315)) (node (node (lf 18144022454287) (lf 6641602578033813061672) (lf 18144022454287) (lf 18144022454287)) (node (lf 35738222026797) (lf 7674584203072756809742) (lf 35738222026797) (lf 35738222026797)) (lf 16443547845) (lf 3539285))) (node (node (node (lf 1335443) (lf 107212853280796) (lf 1335443) (lf 1335443)) (node (lf 6641602578041397330052) (lf 936847138313863182) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12953575585) (lf 846761397039104026) (lf 12953575585) (lf 12953575585)) (lf 2007219)) (node (node (lf 14026924173) (lf 1026927929101942830) (lf 14026924173) (lf 14026924173)) (node (lf 11142328850567662002214) (lf 882803945067020336) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 7449862223) (lf 114362363281476) (lf 7449862223) (lf 7449862223)) (lf 17114718399)) (node (node (lf 1253527) (lf 131954482544752) (lf 1253527) (lf 1253527)) (node (lf 516135) (lf 122055186694156) (lf 516135) (lf 516135)) (lf 14967070875) (lf 3309873)) (node (node (lf 122606352326807) (lf 9297996775047603634216) (lf 122606352326807) (lf 122606352326807)) (node (lf 95507501207548606221221916) (lf 846754799969337358) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 16108011688) (lf 3391845))) (node (node (node (lf 13221601413) (lf 878307491057238046) (lf 13221601413) (lf 13221601413)) (node (lf 15503515783) (lf 936830094340128788) (lf 15503515783) (lf 15503515783)) (node (lf 55531042054213) (lf 10737991712) (lf 55531042054213) (lf 55531042054213)) (lf 7852564533)) (node (node (lf 10134659219) (lf 954870335869190202) (lf 10134659219) (lf 10134659219)) (node (lf 62126769446959) (lf 999906875724562483) (lf 62126769446959) (lf 62126769446959)) (node (lf 5839167571) (lf 8781532987974186729532) (lf 5839167571) (lf 5839167571)) (lf 3195139)) (node (node (lf 6862900449933387776138) (lf 6862963500321660567580) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1515577) (lf 8191291194421656813580) (lf 1515577) (lf 1515577)) (lf 69825364451415) (lf 3277117)) (node (node (lf 53328528793629) (lf 9297996777246626889772) (lf 53328528793629) (lf 53328528793629)) (node (lf 106115557138589) (lf 6493974571253223391252) (lf 106115557138589) (lf 106115557138589)) (lf 1639378441600843820) (lf 3342703))) (node (node (node (lf 11342651527) (lf 878304193193394216) (lf 11342651527) (lf 11342651527)) (node (lf 11879653541) (lf 1112511164489383968) (lf 11879653541) (lf 11879653541)) (node (lf 647179) (lf 103365099356196) (lf 647179) (lf 647179)) (lf 206716307161144)) (node (node (lf 99516339658901) (lf 117660831105096) (lf 99516339658901) (lf 99516339658901)) (node (lf 12953460905) (lf 78074720927756) (lf 12953460905) (lf 12953460905)) (lf 14295916693) (lf 3293455)) (node (node (lf 86322065875085) (lf 7084324430306089467934) (lf 86322065875085) (lf 86322065875085)) (node (lf 864792845361676440) (lf 7231817309306648477710) (lf 864792845361676440) (lf 864792845361676440)) (lf 6913040483) (lf 3408201)) (node (node (lf 106113677910169) (lf 1080981565829988424) (lf 106113677910169) (lf 106113677910169)) (node (lf 8523358271) (lf 7231916391796985692180) (lf 8523358271) (lf 8523358271)) (lf 140203907735727) (lf 3539321)))) (node (node (node (node (lf 286739) (lf 963877532842246168) (lf 286739) (lf 286739)) (node (lf 88255274414894044227608610) (lf 135799081844748) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 35738222010401) (lf 7674584209669826576410) (lf 35738222010401) (lf 35738222010401)) (lf 16174948529)) (node (node (lf 7527046286980775231620) (lf 954870334929666092) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 103365905588388) (lf 16577495108) (lf 103365905588388) (lf 103365905588388)) (node (lf 14027432077) (lf 8781650068370359042084) (lf 14027432077) (lf 14027432077)) (lf 16980549821)) (node (node (lf 7895918115861830975622) (lf 126456924258400) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 101716973625493) (lf 90169349013516) (lf 101716973625493) (lf 101716973625493)) (lf 6376087635) (lf 3326245)) (node (node (lf 34636831121423) (lf 9371720700947792756776) (lf 34636831121423) (lf 34636831121423)) (node (lf 33539064504349) (lf 103363622961166) (lf 33539064504349) (lf 33539064504349)) (lf 1892455) (lf 3473751))) (node (node (node (lf 1409392645) (lf 1026927927893983260) (lf 1409392645) (lf 1409392645)) (node (lf 8412526040113556504708) (lf 806234503185203220) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953559201) (lf 936833390257684506) (lf 12953559201) (lf 12953559201)) (lf 2056371)) (node (node (lf 1319053) (lf 878307492533633076) (lf 1319053) (lf 1319053)) (node (lf 131404458745999) (lf 1112511165563125808) (lf 131404458745999) (lf 131404458745999)) (node (lf 16040730831) (lf 14898937926) (lf 16040730831) (lf 16040730831)) (lf 9408965512754617893054)) (node (node (lf 1253525) (lf 8855139800492854706200) (lf 1253525) (lf 1253525)) (node (lf 1564857) (lf 7674638245168773726220) (lf 1564857) (lf 1564857)) (lf 119860996178076) (lf 3473717)) (node (node (lf 105014032031887) (lf 9371810772940340330536) (lf 105014032031887) (lf 105014032031887)) (node (lf 95509714816837451367415836) (lf 8191237152325639897102) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 876643) (lf 3457383))) (node (node (node (lf 1105927) (lf 107212987695134) (lf 1105927) (lf 1105927)) (node (lf 10920724719606218145828) (lf 10335739930) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 954875284410613892) (lf 7231916398394055458848) (lf 954875284410613892) (lf 954875284410613892)) (lf 16443547861)) (node (node (lf 14161240211) (lf 107214866939962) (lf 14161240211) (lf 14161240211)) (node (lf 62126769446953) (lf 1071964475467087940) (lf 62126769446953) (lf 62126769446953)) (node (lf 14430150867) (lf 999906875724578884) (lf 14430150867) (lf 14430150867)) (lf 3514795)) (node (node (lf 8043618172539877081226) (lf 8855220867485170778140) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 8120639541) (lf 81373390077966) (lf 8120639541) (lf 8120639541)) (lf 140202699579551) (lf 3408193)) (node (node (lf 35736342732825) (lf 1080958476085887020) (lf 35736342732825) (lf 35736342732825)) (node (lf 139101174472861) (lf 8781370836397368541204) (lf 139101174472861) (lf 139101174472861)) (lf 69826572574823) (lf 3391859))) (node (node (node (lf 1384601) (lf 107213658587176) (lf 1384601) (lf 1384601)) (node (lf 1450153) (lf 846775147242684452) (lf 1450153) (lf 1450153)) (node (lf 1679555) (lf 122056797306916) (lf 1679555) (lf 1679555)) (lf 8389615707)) (node (node (lf 6641530511650192507012) (lf 131954482479176) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1466419) (lf 639588117598289932) (lf 1466419) (lf 1466419)) (lf 14295802005) (lf 3424537)) (node (node (lf 12684861595) (lf 774706005379743774) (lf 12684861595) (lf 12684861595)) (node (lf 11585104751533025091634) (lf 6051252710184853962766) (lf 11585104751533025091634) (lf 11585104751533025091634)) (lf 15369789603) (lf 3162443)) (node (node (lf 12953329821) (lf 131949449314400) (lf 12953329821) (lf 12953329821)) (node (lf 4228243487) (lf 7231970434992514236436) (lf 4228243487) (lf 4228243487)) (lf 9372026984762366017710) (lf 3391869)))) (node (node (node (node (lf 1204357) (lf 107212585238552) (lf 1204357) (lf 1204357)) (node (lf 99517145063587) (lf 9530433550) (lf 99517145063587) (lf 99517145063587)) (node (lf 11806208975238779568160) (lf 107762474844186) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 1007715)) (node (node (lf 9961593097067773902854) (lf 107213927415852) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1433647) (lf 13959299123) (lf 1433647) (lf 1433647)) (node (lf 1695823) (lf 114361021104176) (lf 1695823) (lf 1695823)) (lf 14093884496544902529118)) (node (node (lf 1261025489527685140) (lf 139651063988320) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 6936804533563976614036) (lf 738667309400621068) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 8255135771) (lf 3457321)) (node (node (lf 52228882915343) (lf 9297942731852075089960) (lf 52228882915343) (lf 52228882915343)) (node (lf 68723570860061) (lf 122055320911886) (lf 68723570860061) (lf 68723570860061)) (lf 16040911075) (lf 3162463))) (node (node (node (lf 4630683653) (lf 1135014318951071772) (lf 4630683653) (lf 4630683653)) (node (lf 6912548903) (lf 846775146168942612) (lf 6912548903) (lf 6912548903)) (node (lf 1597507) (lf 8781650062872800903194) (lf 1597507) (lf 1597507)) (lf 2007157)) (node (node (lf 1450145) (lf 1026927929504596020) (lf 1450145) (lf 1450145)) (node (lf 1071961176731410574) (lf 1112496872717058108) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1712209) (lf 130856782774366) (lf 1712209) (lf 1712209)) (lf 16980517057)) (node (node (lf 1515673) (lf 1080947480969609240) (lf 1515673) (lf 1515673)) (node (lf 1466535) (lf 846753700457709580) (lf 1466535) (lf 1466535)) (lf 138552693850268) (lf 3408183)) (node (node (lf 7010483411371519295630) (lf 1144006672785539112) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 106115557187741) (lf 1071934784022298638) (lf 106115557187741) (lf 106115557187741)) (lf 16846282987) (lf 3244397))) (node (node (node (lf 4764917767) (lf 1080971123556745246) (lf 4764917767) (lf 4764917767)) (node (lf 1333096279248805924) (lf 10737836064) (lf 1333096279248805924) (lf 1333096279248805924)) (node (lf 98530627489893313900199942) (lf 882793492593016864) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1040503)) (node (node (lf 29139004497941) (lf 954870336271843392) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879702701) (lf 130849266253875) (lf 11879702701) (lf 11879702701)) (node (lf 1744981) (lf 8781650085962545086532) (lf 1744981) (lf 1744981)) (lf 3195149)) (node (node (lf 33537319477275) (lf 9372026939125384740892) (lf 33537319477275) (lf 33537319477275)) (node (lf 8120639529) (lf 666610814874189838) (lf 8120639529) (lf 8120639529)) (lf 1144036915530023070) (lf 3547567)) (node (node (lf 10625612834976808796184) (lf 9372026947921477763116) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 139100905906333) (lf 7674584206371291693076) (lf 139100905906333) (lf 139100905906333)) (lf 69826438094895) (lf 3539315))) (node (node (node (lf 221195) (lf 1080971124227833896) (lf 221195) (lf 221195)) (node (lf 3288703013) (lf 98417297113124) (lf 3288703013) (lf 3288703013)) (node (lf 1695939) (lf 792723699068698660) (lf 1695939) (lf 1695939)) (lf 8255135803)) (node (node (lf 7822230220957683957892) (lf 116561319559252) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 417811) (lf 81373255860236) (lf 417811) (lf 417811)) (lf 12618104422856248672278) (lf 3195163)) (node (node (lf 103914654638221) (lf 8855220868584682405918) (lf 103914654638221) (lf 103914654638221)) (node (lf 138001394393243) (lf 720654010402734094) (lf 138001394393243) (lf 138001394393243)) (lf 6778806341) (lf 3178833)) (node (node (lf 2617548835) (lf 806225706555179020) (lf 2617548835) (lf 2617548835)) (node (lf 12953575599) (lf 8191237155624174780436) (lf 12953575599) (lf 12953575599)) (lf 1974385) (lf 3359103)))) (node (node (node (node (lf 1204359) (lf 878300893853155356) (lf 1204359) (lf 1204359)) (node (lf 125905692598437) (lf 882803942785318926) (lf 125905692598437) (lf 125905692598437)) (node (lf 106115691421873) (lf 7231916395095520575514) (lf 106115691421873) (lf 106115691421873)) (lf 111830139851395718072385586)) (node (node (lf 7600842271574514024582) (lf 878304193596047406) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 61027123601455) (lf 14899634270) (lf 61027123601455) (lf 61027123601455)) (node (lf 5436465167) (lf 12617039932) (lf 5436465167) (lf 5436465167)) (lf 17114816751)) (node (node (lf 1261038684137005076) (lf 1135032463510175844) (lf 1261038684137005076) (lf 1261038684137005076)) (node (lf 9002857884217955877012) (lf 96766418878476) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 2056411) (lf 3440943)) (node (node (lf 86441664369572614550798350) (lf 9297969753449839362088) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 68723839311917) (lf 7674638246268285353998) (lf 68723839311917) (lf 68723839311917)) (lf 16175128745) (lf 3490145))) (node (node (node (lf 1351813) (lf 783713201077731358) (lf 1351813) (lf 1351813)) (node (lf 11745435815) (lf 98416223371284) (lf 11745435815) (lf 11745435815)) (node (lf 1614019) (lf 738678304516898848) (lf 1614019) (lf 1614019)) (lf 8121131061)) (node (node (lf 1204243) (lf 1135014320561684532) (lf 1204243) (lf 1204243)) (node (lf 35737416622125) (lf 107760126050372) (lf 35737416622125) (lf 35737416622125)) (node (lf 1513271052884099144) (lf 8781532981377116962864) (lf 1513271052884099144) (lf 1513271052884099144)) (lf 139654890127552)) (node (node (lf 85232590831888008332066826) (lf 6862945485923151052828) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 2023615) (lf 8781532961585907662860) (lf 2023615) (lf 2023615)) (lf 53332690034719) (lf 3359035)) (node (node (lf 8191210140627843072142) (lf 6862999537914772619308) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 103916399599773) (lf 84672327663636) (lf 103916399599773) (lf 103916399599773)) (lf 7584129069) (lf 3162479))) (node (node (node (lf 10134610055) (lf 878296496611885096) (lf 10134610055) (lf 10134610055)) (node (lf 11879653543) (lf 882793492458659872) (lf 11879653543) (lf 11879653543)) (node (lf 180325276262470) (lf 1071944679626948640) (lf 180325276262470) (lf 180325276262470)) (lf 2023655)) (node (node (lf 83418980732527781374738436) (lf 107215269593152) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 106114751766697) (lf 1112519964743286878) (lf 106114751766697) (lf 106114751766697)) (node (lf 1531287650685304852) (lf 8781650092559614853200) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 3326221)) (node (node (lf 33537319477269) (lf 8855193846986918133790) (lf 33537319477269) (lf 33537319477269)) (node (lf 12416622745) (lf 6051225688587089690638) (lf 12416622745) (lf 12416622745)) (lf 193520556818512) (lf 3342661)) (node (node (lf 10625756967207516209176) (lf 1080966172667281466) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 1564735) (lf 107762072190996) (lf 1564735) (lf 1564735)) (lf 110621361574202983892762670) (lf 3424633))) (node (node (node (lf 1155085) (lf 1134999473395925003) (lf 1155085) (lf 1155085)) (node (lf 33538124849165) (lf 936838890433151012) (lf 33538124849165) (lf 33538124849165)) (node (lf 1794243) (lf 846766894597242916) (lf 1794243) (lf 1794243)) (lf 16846250171)) (node (node (lf 2080563207) (lf 116561319755860) (lf 2080563207) (lf 2080563207)) (node (lf 1466515) (lf 6493947545257412608012) (lf 1466515) (lf 1466515)) (lf 1108007568553951382) (lf 3178785)) (node (node (lf 12684861589) (lf 8855401012569777553438) (lf 12684861589) (lf 12684861589)) (node (lf 1126003273486450842) (lf 90169483231246) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 6778560549) (lf 3342673)) (node (node (lf 15235063971) (lf 16577036300) (lf 15235063971) (lf 15235063971)) (node (lf 12819325087) (lf 8781587009179482718228) (lf 12819325087) (lf 12819325087)) (lf 7583965233) (lf 3473791))))))
set_option maxRecDepth 524288 in
private def p21644 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xaf405e805908ea125c2328c5f168a33442088c550dba1b5c3cc87eb0f761c9c38085c505a615fc14b8c89037b027c01f818503ae362c0ed40b5993e09ec0de8b0b016a309c65646ad8d5a155a585cc27037a02e45854d238d4a17ca585cb411b26366c0ad8163006630bc5fd8ccd0a4212446914b038cf60dea57ec4430c6906f657e81bd184e125c6568b93091e12ac3028cb095fb09ec0de82bd017a35a40a88b0b02be2c0c0b08afd091a14846af4d6984f6119c23285c70f761e6436e80851645348637a83a88e8b1fac3a24c5786c610d25e5c46708c61ecc3dd87e90f321bd436e813f0006021a1d4c46708c635a20dec0a9184e348464f807b08ca09ec6d0815116161044581816102be2bf42e380c90a421ee40a687c306d21d1c1d48301007a06f2585cb0b02c6366c5e5803318ae13ce21f84f29b4712342624d9388ce11946c98b409a43029c6564c0380f634840d88b031806056c5854d2182a2368c5858b0302be149c6908afc9b4705440b0815b02c6300c6d28bca9b43309c6d080ad1681368613d846708ca364a6cfc7c30e8d35963a586de984f309c24f8b92999313a42974c5588ce368a613cd9f0936309c0d48cae984f367c0c28da9093611946d08cc918aa06c42e38c271aca028459b4d6588ce118c0aa8d649b6f146c24a817d1abd36866d4849b08ce36dc62e8da10f761e6436e80a11b462d0a6ddc6030d3e17ca381c7c30e0536de6cf81b1188e02846cf81851b5236dc581c16102ae2c0a6dbc46708ca36dc6c98b029b6f11946db85c69b7313b407a4db788ce118c6b28b229b3f127c24e849b092e367c5db8dad176936d630186c09b3f127424d84971b3e33246d68cca9b3f02a46cf4db38f5a1f843fe4d9f9b52367a6d7c6030be5367e03d84971b5e10446cf87eb0e4a0b4c14b8db180b2027a6d7c49b093a125c62e8c5f1b5b1a946d5c51b0aad36a613d8c9e88a310fc24980470b1611426d3c07d1b4b03246934da382c202126d0c465199209ec2e34d9f8f6a11942e34d9b88ca36322adc6610cba156a25cc4b908ce118429985311b36135c6ae4d9d8cc219742a84d9b8922126465246f98f861be26ccc4ed02fe14c2304c6090be51a3e35285568d171a2c34786349acb1ecc3dd87e90f321bd436e8d649b1b36340414d97893632ba6cac6030d85364e2e38d050109364621384330689363e17f82fd0059363668285c69b1704440ea80711b13092c16a4d878d06171a2f3c6c30bce1af26c2c7990e4d35760198d5c825b09c4096807089e7012c24884f3089d360e039802f02ba02022f2c04108a1178611b8ce08ab300bc0438d050b8915563cc87ba8777156423c855486f317942f0848886330bec1dd831b06320de40248219019200b26c0c2f901ce0d7c18d41c186660cbc0e047758eea11aa6bfc75b0ef135f636f874b0efd35ee0f785329a9b0d8403847f79a9a1fda6bcc6e31aef1fac3da4d7589da060a1b8c5010a5904ee179813b06e135ce17983709ae30ccc19781b69adf1d346b6c7f90fed35ae2898197027d35a6060813e9acf356c0414d658102000c09f475b8fd61d6a6b1c4e9089d181630284c49ac304fc68486d49abb35740404d5f89da14ba6aec4491ab71b7c3a5875e9ab31d8c3ec86e48eab1d543ab87f48e5b1f843964d5781b20c2239fc7f90e7d199e32a86669aab100c1584d3b9a760c2223ec47d08ea131269ec2f10c7e34f26a9c13303e5354627086349a7b19541a78d3c857710142f3823f05751cce20285f08da31b44399430985e20c223c1c7f10f05353e17c83c906b6193418d4d4d8ff21f6a6a5cd4304a91c5e3e587169a931d443efc7e10fbd351e36787e4863f0be418f4d458bce0ad26a1c7170f961f8a6a0c2f906b60c6a69fc3570caa0bc431f82051a7b19941838d3b8e561f720dec4ed01ed06e60dc833d037934e60ec86d70fd61c0269bc6d10ea91bbe377811c8f9b1e3c3d7c7cb0f5d1b4e36987cd0c3d1bb63c486ec8e571fc439547358da61cd419547c98ea21c563f087148f531fe43d446ef8dde1f843a8401d8f961f2200ac01d002a01c269ac65106391bc609980708d9f1b3c3784cfb85f633ea699c2fb0cba19f431a42b78cb2159c15b4d3185f20c6218ec2f9063934be09780709a5b0a146484d2b87d219c41b7c2f306dd33ee33e8cfa8f131fe43c442b788a6165215ac2b506760ada694c1fd0491349e2908148862f0be418b49419282266c1c789a286ff0bec33d837e9a4b0bec1bc4d2382ea13cc2974d218192052268fc7b70ebb1f643ae47218ffe1f2c3904d1d806209d468dc0831a330b4436b87eb0e490d961b28cfc8d97020c36c86cb0eba112a68bc4390afe00e42254d15825203ba386c7990e19344e15080989a23149c244408380e6020a04cc07501311d863f487609a1f17ec2e24d0d80aa0262685c6d50dc31fa43704d098fd21bd2683c6f70fd61b8a682c7bb0f321b72681c6d90e171f643854329864a0ca420b4d018c861a1a3cfc7a10f3d33fe26384f699fb197c120834499f710041c04cf9880219f41be4cf7896a027a67ac3e5039a106a679c65d0bd633c6122859a99df174411e82a699db13fc082850a99d70b84674c08b0529339e1a482f1041a0e641834ce584da097c1a24ce386920e1420a4ce18ace164a331c6550cc5) (ReplayFast.packedGroup 6 0x339e03d8cf6813f01ec04f438185f60e02357c65d0d5d052603e814889ab110426a408f80f2023a227c43f089d034617f80d086370be418d4cdb8cbe33c22cdc65f0b3533263238ce68ae7110c2b944ff8cc213fa631c4d70a5d30ae0398159018235840434c058a422f2a28ec51f0a392f2e2488cc888db11b423c852e8f8b1e643e24b4780660a0c2bf86ca9687016c02e8344961b16b42ee4af18962146c2a94a659a3e17123ddc45d006612fc3bc8c55010117961418c66846310fc24884e9009a113a114c4fd1b2106a60d485e519410066118801904511cf60d683448a3b147431a41a995e206a42ff8b4319f11c9e6af84a10946337a37bc27106891bd637a81610e4d1bd6586815b18091b5e19587570e7917962ff8af088cf1fac37b44618ffa1f7c33143658a1616a41b285a2876316a42d3856d0b3506a624b851b07622bc40d48cdb092e146c0d48460876302841d844618932128c65a43b188c233e424c827b0a362bc42fb82bd092e1a946d68d7518c615440c281b10d061a3414983b10cc211cc0a8852f099e13b45a08bcb14c90ec624c8c490822369423984810932119436e86d50dae1e643f487eb0f761d2437a87010b920ec40eb8575060204442f28467185615fc607803f04d608c2233c46708c604fc5a380bf007a36e267ccaf10bfe32b2631c6a51b5a02742f94461857a2bc466d849909462d2463182790822058436f846119a91b7e21f84910082358a230c49909462d242338465010a1b7436f87990e961eec3a4875f08c20ec42e483010aea15fc646803f04d633e2230c0330bee118434185bd089a135c36186b90a161aa462b4cf9852608c266dc5fb0bfe336a62ec43f0916113a62ac7eb0dad309e26b850a97770bec67c4b5987f22d640df437d85f60ffc1be4bb985f60df25acc33308692c1638181d695e3365c0514a2988220b4a1d4c6b10a590da62c5822c8147028c1b483a88f5b1f843d647298e961ca21b4c0a906d1289e3528db48f9f133c31a4369814612641b48ca08f871f3c30f40f78086059c06480f68e8f0084115472782ae2c121d4c499094a2e521b4c0a3094612942508499092e119413d87270b8e1ecc3dc87e90f861bd43a38af100f212540508a29144e2ee45dd8b790a3636b420881851b6e2d640af83a9075a2dac1b4816d029a14cc01480cf0d1a309a5e5c15702be2f0a5a3c3a917c52bc6232827b0e4e171c3dd87990dba028c2528499168e2f2c5788c5516f12d1e2508499168e31546304bcb814609ec23287270b8e1eec3cc86dd18ba126424b8dad030a06c45e58da598aa2c925e5cb0d180a056c5e54c5d894612646318c5516911c9e05184a3094a128424c84970d061c9c24a8da517722eec28d8c5c9b4b02843934b43894232ca393c6830146128c25284a109321c9c5dc81bd17751c9e0518da50d0609ec25184a109322d0c66f8b4718c2104462a86dd0f32180c39382d5049611943dd85c516ef15d42d44b43857a125c28d85330a5a2d0c5bb8b4896872d0c0d88dac96ef125c631841118aa1b743cc872705a60a5c5bb84b89b4b1244341827b0946128424c84651b4a337c5a38cd318c200cc20880830dba1e6430187bb0e4e171416a8575049616a26d2c4a3093206f465a40a38146327a3dac7b50fd61de25a1c07b1b5a06d45a14da1867a10d2051c0a31b2f123424b8d938c1613123b4c7e10ed135d635286b88dd71f643754d698fbe1e723c6c7e10f192c2e11f82b286f70bec1bd40a3814632b20dec6a5016b180c35c40a38936127c0de80b50d06125458581791a42028c5da4d218a3614ca585cb0b1b2d1c163a58704961706f424a849d093e02d434184970a362c2c5db8c5d9b5a1a94299855102da042c0db83f90d79309e5a084889687146c352852d0aa2198426784eb0d7a10d41968b410912110c31a8d250d012d062db85b50c692c2e05081bc835306a434744b980f636c20edc41103b506f605a81bd09722c2c6cb8cac961709ec341846708c6146c299852d02a205d40b284d716862d045fd8b0b185d2d0e28d827b092e119c24f849d01522bbc5db8b6916ae021436a868f0fd206146904b0b810a00bc06086d50db21fa43ec86f50dd6050c1c880e0897306f425c8cad093e126c0548bb4897306f4656849d093e11c405a8683092e02a45db868f0d4a07a435e41bd84f62c2c25c8b4318b62d0462a86dd0f3211943dd85c50aea33642548bb300f605840de4b4384f6119424d8c5d1686315436e87990f7617142ba8161093e2ed403d81bd837a300e21f85e4897332b405a849d161609ec34182bd092e02f402c8c470972146c5a28dad0a6614b45bbc1b11ae912e6208807b093e2ddc28d849718aa1b7436b87990fd61c9c38082d3052e027c0c281b103b612e46ba852c96ef300c5bb816115dd2c2e248847504f60af405e8b0b184e2d0462d81610379309e13d849b18ba2d0c0b08d6896170af405e849108e609ec24b8c03184e2c2c3528dad013a36ba0dec2bd017a016424b846708ca35a45a08c5b199a021420886dd0dae1e643f587bb0e4e1c042e282d30afe0a5c0de8c849ad3016424b846708ca126c62e8b43199e104404286dd0dae1e643f587bb0e4e1c042e282d30afe0a5c0de8c869abf334466d84a719b1334624e849b19b9309e24e8cac9617)) (q (ReplayFast.packedGroup 6 0x1e0e0808782938f12742fe84be9387129472149bf893e12f24a6c17f01e5251e31e86648df312540c0808e8287030401786f90285251617c8947129a270c1cb8944929b251c1c8838f1299251e17d82f9138e26fc1d289469cdb0bec17c8e6c98cf09ec13b8c669cef331413d8cb89ccb03ac7324e758066020a739c49f013139c630185a89cdf1a442984e6d82f610bc34883da8ff3342437084a90ff139ae62a8779097d36d60198db49cd3041c0164e67807e08b237cc6f90db6021a732c653063931ce142828318e5398e346864f0a611f261f182c3046a1f22044c089007e0a52730c49f0135397e24f84be9cbb35fc25f4e5b806e112272cc4bf006e38fa589c27d04ee09ec5894e578c7e37aa72ac73f0fd9394e0198d670891394624c84be9c9f120c23c8e4d8cbe19742f64e4b82b60212683c04901dd1b2e21c86ca8f97341c3e54e49968601c2302c4af0c09391e2d6849d0e6d18262ff84c0875f1a9430443ad875e0eb41a4830a8fe309f42fd85c68a6f06142a9413f8fe204fa22cc05508b114c629884710a6d39160b28cf09c87015422b4e418dba1b9c0418001012d38fe6bf84489c7b00cc04047c986a21f223d1c63b0cc51bce37987a29c77149c0a547c984aa1f2420d411d81f6072c08e4e3983ca02740df4e3787e21a6271ac45d097938ce31f86649c6319d46b94e2f8c860d4c1ce8d569c5b0f9c20b4e2b87ca105a245c48b180538a61ea8d809c4f19346c0437d828a0df2712c3e51c470d543328e219a92105a232c4650ef612fa70fc49f097e381c04c4e1d8a3612c42444e1b8062386614180829c2f101c3574e159a1a164a709c7370f66171a30ec7ad0f1a164c30e84f68bc334342f0472f8e2e1cba249c49319d91e5e290852e8e271e5c3894e11890614ba707c6651a921052706c04302fa023a705c16719d904d609a8125068935762588d5c9c1307d400845b98c6216e2703c6e90efd1c3e38787bc9c0b35f40414e03805e020a700c6e10e4537fe2548191013537f63708df09bf7007c0384df98a4e06fa6f7c6511bdd37de33d8bb88e7309dc2d687391bcd37d62b686348e73155439c4df3807215fc2264df180aa129404b4def844634c26f6c2a1013536fe0a68dbf0291344e2558d129bd70d3c3324de986820aca274c0c11ba9124e1ff814c808f011c24984e9089d379e2bf8d0f8b5a343a37bc2610ded379609b81270689378e1af831a9bc3111c46d40bf804e02fc116830101b9377e15682af068937760d981b50689376e0b58dd98192053233fc489029a19fc1bd4dd78a3614b230fc7430c3d37560c48513027d374e15784b88e7b06bc39e4dd18f0a1dca3c1c4c709ee137c3c1878a9a232d0468841318262048c1a24d2f807a34ba671c16b19c5373e01f807104ca02f26e6c4a90322025a6e5c0c9007a3726276812f01e1371e27d84d49b8b0154252818702aa370e04b8d0b0101344603e8d109b8314d40a68dbf87fe1e826dacdb5010136f613a80828fab065c3ea4dbb9b6233da10bc217005936e6077865301e136d66ad844a9b631b8c62a80829b5f116414b858f0be1365e2548d9681f3009c11540f381f2005c0794dad84e6020a6d2c3fd0f41365e0cb80969aeb342c67b4d6b8dc631540424d638daa021a6b0c6c30d8219e43574d5f880219f435747af8f5e0caa3afc75f1aca02026aec6a50aa1349e318858c9a2312c4688457383fe15ca686c7a50f5533fe2c78cf989ea116a676c0c9029115ce2c285970ae51d563aa868699c703240784ce18106000404c4cd184d601c2615c557168f19f4200837a96070a8467b47f9832e1f2c3f8c009012d1fbe2d682a10bb91fae28d84b10aad1fa62488c028fc31e64343476f83f61dba3ecc0731ab9156603985588d9700cc36547d78cc233b23eac02f18551f4e21c8b468fa316dc6dd412d807a04b2347c4b10d1d1ab625886ac8f9701dc6b545e18cb217823e1c65919c1165632c85948b2719642c9444988721122226c4390899112e21c844a86e70bcc1b944f78cb613da3dfc65b19fd199632a866489f3196c27c469b8cae1a6a34ec6570d391a5e32b86968d33195c34c445b8876116a0a1c0770285050603b814088ab10ec22a44598876116209fc077027d026e03a809a860f0bc4183430b85e20c2a04ac0750129025e03a809688af10ec22b47a787c2338a040c073010102160398084810f01cc04347a185f62c0a393c7270ee312646684757896236b23a1c7570e851c663ab87188de71d5c379474b8fc21dc2383c7e10e0d1b363a586cc8e1f1d2c38746e98e961ba2235c7eb08d500463f580108e131fac38445198f4214623c2c7a10f0907ee3e581fa8e371f2c38d476b8f961daa3d2c7f10f851cee3f8873a8f331fc43f747978fe21e9a38ec7f90e391bee3fc86fa8e931e643a4456b8fb215aa364c7d90d911d8e3ec87628e6f1fa439b46c58fd21b123cac7e90f7d1e4e3f487968c3f1f5c30f47738faa187a3b8c7d10c3d1dbe3e9861e8ad71e942b545198f2a146239dc7930a3111ae3b8846a8e731dcc23547378ede11aa195c73b06551c1e39c832a8d8f1cdc19541fb8e0e07ea008c6c700211b3636680108d931b2400846c58d8a004267bc4a500ea3432678c07d1a4d052e03e814a828f01f40a3414d80fa05320a7c07d029d) (q (ReplayFast.packedGroup 6 0x6a43418383190e1dc456b8ad90a3614c46cc816f1e3230c426c81431dae19c46d24c8789363d840de8c869ec309ac7384e7980663c1472885750ef239e41154f5f894e3c7218ac51b0d5905c6095817101dd03d6278831501e93d762d685da9eb708740794f5982ea03c27abc52101993d56773831b0c9a14c27a9c6910d853d461308f070a113d3e2988ecd01e53d362258d1f0b913d2e5a085970bd93d262d684a30e6d148e2d684a308d5138e2718522929b13b44a64d879cba345a3b9c4d70a6b12540b68521011e361c29a45198a321dca291c0cb0a45361e1398d869c8717fc13d8e429e8f1a0c2984f458d1a14b274ec6890d1a3a726ecc5ad0b8d059e0b38dd888cb17fc232407780ee3c7a22ac0a108aa2c927a1c3d10459334601f8cd088ab028422a4de9867a37a27a0c5550b953cfe1ce8d3c9e5b0be417e822c95ef16b464d4121807a048406380f084d309a412d834488ab2c7c7968b23093217fc78b87790eb6345c5878b231e5a12642ff8f170eee1d843bc875b04d60164697845515ed3cf639a871104a5115624c80371cb6112c26b85750b4a163c22a8f3b89ea140a514c27b145129960c48eb283b7057c0ed44659a2e00e42bf82770eba11945324f3987fa0aca79bc54f0d790c3e01f8269061d2536188894c9d67055c0ed4405880a0fdc35e4e139bce32d26e0c5ad0bf6384a07bc0f702ce12542908e0d1d663702794cf290d121a346a885f49d4712547514f2d81423cb279ac79f0abd1ce621c87389e5b3cb45924f3384c216642d34e6f82de39ba798ce470eed3cbe24a851b030214ba3e0c5ad0f82177434a85569e5b028422e8b229a0f016401f807104d6016468382ad1ba716646944d07826e379439e8dd2861f0c3c1134169819205a46834f2b8a42052a794c49502da376a78ec0771e393c2e2938f0a9e4f15fc13b85c49e4b0fe421a46939bb614bc349851c9e47376c346851c9bb714cc29884eb0a39317e2908dda979b05840b18bcc81f3005c07c41b384c60c3c00c41239c0a12fa087c49d0932317a02fc05f036613f40638123021d297652e8a591bc935fe6bf85ee9e43306c2748cb29e3f126c78ec5130e6d3c361318f0c8283144c0c481409e370bfc17d814c9e3312745f24f1788ba12fa78ac45d1ca13c4e0b785210a653a3e2ae8e8e9e23006c01582269e1f12cc04f4f0d861a0062785c0c9029d3c2623b802c9e0f198408583449e0b00cc22e8d7f1ca13c0e188801899c3127c67046ef83921bba3eac5130fa9050e0ac81429c4b18e471247ef8bf61fba771c6411dc5392e31d86649c730a147254c7384fa31ca696c27d1a59179614285e48ad7100c71c443d887a15aa0fdc2f503f53b461a78ed09d2300fc7484eb787ce3b0a22cc4a508b138c61f68eb69b8f0fb471845238a46371a532ca6508953c0625981b5080a027a706c4951c193a9624a8ea49d630f1c7584ecf87923b3a732c35f1cc938a63268e288ae716d42b94eff897e35fe6bf844a9dfb05ac6e54efb87fe3be608181be9deb17ec2ed4e9384f23bd2399c7330bd9366e0248e928f7f366c3df8e3c9def10e43ec4da782d6369a77ac2f305e2058420883a69bcf09dc6f34ef3895a368a67cc58f19f2154a778c2a11a393bbe6f280709b9304bc6e44eed88ba345a072c0e5005917be24d85ee9c171b4c3f6868695fb110457e4dc1892a05f406485211b82382a274c15309d1369636987ec8f2f12742fc84be8beb12543cb45ef8aba12f21e0c3c11b4911ee2fa847b0bdd3bae27e85529dd3150c08f4ee78ca603ac6f14e2781ce389a772c3570cc93b8e1d1820d060d3b861ab86669dbf1d4476ec7df0ccd3b6e33a836e9db30d543334eb587da3ad276bc6710d0d1bbe07d83530dde38aa6f5c63f1bd5383e31f8e0e9dab18e43324ed38c8a0c22768c63f060d3b3e1ad8ecd8c9a34c2765c0e703053b2639f8d729d8f040c0db4ec5850631b2761c66b0d353b061fe83809bd735246f54ebf8e9a35b434c4ebd8f3e158a75dc6651c331a1c3cc87dc8e8f12ac3a34d5b806638646ad8df29a07340c1094e238c72388a75cc6910a653ade33a869a863b0d74328822106393ad633a85450d351c1e02880530e0d36be2528dae9d670f4c29a4eb18ca603b46a04eaf9ada1c42713c07d00f2060c073848508ea0d7c0bd831b1c4e194c2964ead8d5206ac2ab4dc9807a37ec6e44eab8a6e1dda754c09b1c020b4a753c2d106a20b4a752c1811d353a8e0b6808e9b7b00c46de4ea18a3612b42ab4e9f9c020b4274dc0451d353a7631a8b410886387274dc28d011d3a6634486349d2f0d7c18b47479d2e02620c5c0510316025a009c0130e8d3a5e37387c50bb9346615081a19a320212066c0cd0342052274ac35d062d3a4e18882269d23096c0fe82269d1f126c2604e8d846e3a22745c3f30d393a262b385949d0f12742fc84c08a6f129429b4e858ffa1a6a6d7c0550dc21d846d780989d0708ac00c81ff062618d2721c41105a9366e01984489a1b159c2d88d0d0f8514de3b086e100aa390c04b84f50a6d318e13e80828f7f0544631432584fa366a08fc1010f7d045e08f8325022d3a0633586969cff00bc0408d7d1ca11e5e0b687969cfb056c3fc4e7b825e142a719c7d70a05350e1278d430cc90c2e185872b0fba38ca73ccc551b59) (ReplayFast.packedGroup 6 0x127409143fd9e0236aa1dcc1591ebe358a157c17f0a61050e0978cd0818b050c0628c9683af059479541b589da14c20d7c3f507721e820d6c2f50edd064e09581750a6207cc76780f2818f031c27f418d825613b47ac414189423c72062c0a9018a050c62440c588aa09f40a1803318c61b7436a86d90aaa1d740da80c51e3206340a084550066050c13e8c630dba1b5436c875d036a031478c818d024e04bc2aa8059087200fc1358adb0222318c36d87030db21bac36e87c50daa01cc2d281ad035e2ffc5fd8f490b5a16942c785390e4e04440c985a90bee033c27f85d90a8e14f42a4897c835f057405f41ad80f606b42cd8cdb03fa2ff20d6c44303fe00b20c9c0730b5217dc0c98bff17f62f0c2898f48832714e43938d0900e605742748c35185e16b47a485d90a7a15240ec418d825e04dc29c8d0900b2339c157806f138e113426b8be31e42180c2d38e6f0bd610d436041418c6214e4393803318c61b6c38186dd0f8a155436a827d00fe01cc21c857f0af615dc6468c8514f629fc2d685fb1e9216cc3f88f1d0a1e1b4c60787a50fb61fb46d38bd702ba0634343866307060a544b740e389fe141a062c1b508aa00cc63186db0e061b643ae86d51a121b742aa827d028606140a08111025e0314071844d1a1e135c5ff815d09d2075c0c98c3481c706d429c84550286050406287270066318c36d8703030a044409786dd0aaa1b5403984390afe15ec2bb80e3191a321453d8a7f17ae16b47a485b302ba1fc428786d303ae1fb4208868681c704bc22a814301c605745f140e380b211540198c630db61c0c0c28111024e04bc29c86d90dd6050c03d81d70812104465081ad035e038c5f141ad8376101c34886bc818b00cc63186db0e0604bc36c875d018a113426b81ad02c205740aa8ca11cde2f0a0d6c1850222075c204841119421a446ca40c58aea3d840624141836a14e462940c58066318c36a8d090dba361413e8059087215fc2bd857714fa321453d8a8114fe12840d68bd71a5e04b412582610e7a303c0aa8d0702823c7406285b10b761d2c16882d50e820fa4208836e835b15fc0198c630daa34242748c0f138e06bc0d6859083271044536418d832606342a4853f0bba0a6c3638413022a077a0dac4550066318c36e8555028606d45238a8707fa322c25984b9052e384c25143fd88aa050c0da8a47150e00cc63186dd0aaa0ff46594bfd9e1212e21fec27d00fe12cc25c83fd15b715d4318cd0f19690ff6135803f024e04bc02c807b0b4a197c1228cdb0c6218cc22181ff1bca00b4115822d07fa034414983d11c752a1e02c8ce7055e0ab43ab8add15b63792523c03318c61b643ae86dd0aaa01646688a47191612cc25c82971c0a128e64684a31909291e3ab8cb2948713f428441b588aa00cc63186db0e06050c0c28f19022204bc5fe81d719be10242088cb30286328409784550066318c36e85550daa09f402c8073087201ec0d881b51baa2fec5218a4717fe2f0c2d68d0f1e921fc42bd8577150d37560198c630db21bac6ea80e30afe31b2071c575007e09ac79680e29bab00cc63186d90eba113426b8dd481c709ac01f81110aea169405f865f1bca07f4116822b005a0c041e88827088e038a5fec15d02aa2ff40d88bc299bf04440c281d70812289c56e8adb0c061b0479986a71bc9322e66f8de719153c6622a805919a2050c636803318c61b643ae8e05984e37ca2c8ca7d15021bda251c03318c61b743e28d850aaa09f42d685fb0946379c2ee87f11d4e0b4c2ed82d11d6e164475782528b6716cc28887369bab1a4479b85029b4b13fc2814d998a42053a683c1551ba929b67378ca08287050c22e8a6d1929321e324858c94db17fc5364c7b8cce1fdc34c4c538a12142c61fc10b17db133c27f4a6d815229b25eac49d1eb92b5e097894c950f145c28a8e0a94db050c22e8c4714da11540198c6318aa1de40a1845d1d1e32ba536c4550066318c36e855504fa29b42bf8de70b961a0c0a1845d037a32c2536c53908aa00cc6318c550ef21b742aa86d504fa050c22e8073087229b45438a7914ea30fc64485ad0fe2391c6878e870c82111c2bb8ad717aa2b6609784ed0a152b5e2d68c630dba15543f8866f0db21bac6c2827d02ba146406f81d5022a044c16982d5053e0a6c79e4a8782861174623805919a204bc0888455028611740198c630dba155453685390066318c36c86eb0dba155436a827d08ba01cc21c8cb115222a545f085ad0fe2391c68786410cde111c2bb815d01be146606180c10a3129b613e8c6b04d606f434185cb138f15d473847d983ca142a3b8ce051ca112d62178f5288c70d6c1a241a9850631920a1c0a900b211540a181a90fa6118c6288cc318ee17e424e84bf0ef231546688d83025e2fa2231c7d308c612d42fc85bf18a631f46da815d19a204bc5f644b58fa631947828575007e09ac2d28e7903fa07fc2cd44638fa600cc04186cb18aa15d43bc8e510bee17e463e832584d616a20d4cc950fa606a463284b504d6304c5428a871a0d06a60d48c410bee1f4c01980730872055404087d91b6a1b5426b85750b763c7c7b08a6d14d631ec3ab8f330a1606d46f241a9893201cc3dd81551881050e22a80330fa617fc13e8c630d96394c62a85750af615dc26b8779138e394425f8463064a)))) (q (q (ReplayFast.packedGroup 6 0xdde04b818714990b867008a2880d32a146718a59142a35441bb806880d7342c71e4069949635440aa8187010a1b543708df100d2006436f8abc80d335445258155010a127c0c386d50dc2025c000804f001637c436d87030db21d74720870d066a0ce409c81b705c20104170806b0c66189c170803f0b1a0be4034896b12ca25641048a7680d30b84034803f007a0b9441d8a77157a28fc2bf8df301b2084a41dc1d9097624c2170c2fd05fe20ec17282e100e204440ec84bb10aa215c016483b907a20ec6c74a4b9b362a4c02a8d51093e292c36a86e11592025a525ca4b010a05446814ac99aa22a4c5be86df1591366e6a8837784e60a0c1bb8a689497386c5258377051209cc529816101092a7e0c2814f0a4e2a7a53ec03514f935460588335065a0ce419b89be9a070cd419c82fb05fe051c6fc8f1a988737f436a4ac985f60bfc0c28187032229546218ac886d30bf417c836886ef09941bb4ce381562a12665c16d180d310e293814e9873191476b4c078a423c6a5fec28317bb386c354cd0512f90d963548364800f001c0068e468b7318b42dc4bd38ca218d25e6c209040a25f25bec45d00312dae61c897c962b1154587470f8e1e084a57dc35f1ea91f363e686d8954b18342c585a889ab183426a4a9d8d4218d226ecdd109b9093e1ab824e9517193418f4a81910e082444940dd806a057c18280dc94fb0c141094a5d942e2bec01a8b14942f00c40178bd2938f058c1828d03010d1ed63da897c88ab115468b49bf93fe27f41a24377807e0dda3e6c75d08991efe08181ba8f0f1a4478947838cbe18843148bfc89cf082469e40f183fe0ec2065c4e7019603c2342cdf90299098e24686850daa1d643df425984c609641a2437583460dd40eb478182ca0332365c4991c691a162568a808bcb146c0ba852e8ba306245b544498066020c36c875d089631543bc86d50ec21b847298a6d089226fa2ddc6e10ec211262e88448875b1a142e341b3832237c200cc0bb01560eb401980b7003206cc5e68ca1050a021c36c875d153a112a224c459138637c467b823d0f861f3477443ad980e06cc00c80b7050a2f745c78e3f188506ce05581b285e707fc02e83b083670bcc22485e5007e06cc0198e5309ae0bcc05d83ad025e2e546e28ce31835112605d8cac88270fec2f943ad85e602dc05d8c4885e706cc2f2826f003211240558033010631543bc86d50ec21b8436e87490d9615dc2bd8e5301a6080421c8073138e058420984990ee238d42dd85bd0e6e13243c184df0f021e1c36883ad05e619dc50b86d288271b2c2ba80d31ce200cc209820114ba127c5db4a5d8066104c55086cb0106058436a86dd0e9215dc2bd8e53087201cc09185bb0b7a1cdc26484df0f021e1c36883ad0cee2a9436949c78066020c62a87790daa1d8437086cb0af615d42098e53087201cc4e384990ee238d42dd87370f0639c45d449c79ce2332a224c0ab089206cc13789c70d951e0e6f889c30a7e1e0a224c1b304de02dc01986cb082615d452e8b7c8367006414281b3017632820d9c0ab1aa206cc3bc86e3050a1794137801914fa36d45c78c9f137e071c6f841b39aa2179401f826f04e60ddc1428019006631543ad8081089611240a881550aea135c0d9822b01f204840fe8a8b182a0d14290814d07fe052253ec2850aea16fc72f8a7c9aa30a1400c80b7188533c60ae816116a530e62ba8dd4979b2f3465045e58bca301a154c2a9187117962f280198032301e3658a9d8aea09bc6ea4a5d94da17dc2d44a3399ee0a5c702437785f20bf4113401981560062189c1851be107fe32f85a6803302ec6038d9b14ba099401f8273006635441bb8a9d15322f8c0ae8d831b6a1b642ba86eb002608ac00c80f919a207f40ff830106260444777851d01ba030460d816f06ea05321bbc0331b9605440ae8155146628c45df837708961d743bd8e5f0bee13562168f5286ef1484132803f04e600cc2ba85bf1e1a08ac07c8cf11cbe07f40a683ff1e0e1de41bb875b1d06112426b84d49aa32d3c5ca815d1b6a16fc73f8b9294bb366c603826504e602dc0198d51178a31246e5815102b2300452e87590dc2381414b8cf7188d29762908265007e112c2ba8013045603e46788cd103fa05341ff8a5c9b37301c132827318db366c010814298730aac1a24c07980e30e4705828318da2f4471fc15d1b95382e1418b4d02ba360c6da8c550b7e1de47054dcb806602046da8c550b7e1de472f4c07850605fc61c8e3f02aa372c6034e3f850600cc0408db518aa16fc3bc8e0b1cbe3b12705cb871ca22e122e8ccf70ba21162266c4cd1c15384e7648710987302dc1418c3888c70be42314cf1851205bc07c8cf09c0b18346d54dd39ada1a6a030c0611ba5375630685a89b5710b41764d6389fa35726a8c0b716e1350e2c685a287b31a0c1ec4cdf86ae350a645c57f0b89314e2548736986b0a241764bff9e821b725fec58d0b492f0e3288de295b73cc43cb4a87825605d42768f4e9503146c29b4a7f8066363253ecb8f05123c0a53dc65d0d8129b624f8122948f16b42fc85c692fb16b42fc85c492df38fc25f476f8e7a19242d4473d8b52169c2b6858c8c631a0c29685eb89d635422eec6570cb21762251c60b0b5105a61888168894312346eb44558bf2127472e44138bf2) (q (ReplayFast.packedGroup 6 0xbec17c835f071220ea1afc2fb05f224f41c2893e8623015425282a11aa108961c18335065a0bec17c86b50d6e10d44dc89a7133e26d44d9838f1cae250c3ed81e31ada3ad44b0421b85f60be41c5839d133103466318df9006629c2067c0691531023636e86210aaa135c7a385ca80cf0fbc07d873480c704cc04683c700ce018c23a84851d71019e237847f1d71018e031835f011a13441888067044a086c5a18423085a0f141e383b307920e0c016821b044208042c585851a96118c35c81ff0b4e39742cc86b90ca20be429480d1015a06dc0df80cf153903460f6853109c2034431a81390cd2337c6d889bd131a27144e983e91c26051a231c5750b3a182c301846303da2b126a5ce530b4e182c05e809d0a62138479580d099bf324c13e8b20958b28245318a3b15562b14568827d02ba08525a1c08d078a03e257dc15d17bd18860198d67089914a629480d109c214c2294c0cf029614a40ff865105f237d4231451f88de14ca268c06706be04bc69a446385f2118c5a1824887d71a0457e43b1887e163212dce3506ae352a10bc63d0cc507b651f80bc81d703ac2d440f980761be2075ccfd0b45019e04683c7079214c473283c5007e019c12d8e2680cf02341e383c90a62399401f80eb078a138407c848508fe148428f80d100ce085a07cc08d078e0f2429880eb09c2397473283c5076614cc239868103da053403780f883db00fc04683c501a207b410bc6211c1507b6237847500cf00fc0338216820f041c06884d10a0502361af83b1011a0cec21a81ed0256353a0f6c35f0762023419d843503da337a09dc3eb0275067e29c819e904f15141f98ec2904b0e5c76b467f8cc635a42b041e7904a209c016408d811a04bc6a740e58ba638da046c08d01ca337c0f68eca81cb3b9c24a80e51c5236043128dd71b49051e1ab823504a5039603c8ee706be2bec0728530811b079c1fc83b10cfe051c238814b029e360407386511d2e02341498e10811b0234708c26b01f1051e77381471c52148429641478cfe079c1fc8147019e38ec27f8e109cbf1fdc7184e119dce140a10cc06f0b4903967668e0d19da086403180e483cf0d7c1d884351c22118a0ddc1e707f206ea713c1fd045533b6237847f0a5d337e773853087630ec477384751c4e121429746f5846a337a310c65f0b490ec630683b088db1bd4650411f8a96047a1d8c3b10ca2188417c85a9084a33921d8c35f1a62099c16d8ee71b02083c23681ff06be0c6c69882f90b52169c2c2851d0a5e11bc6768e5d0be60ec272ec65d07f6118a729c3f70cbe091423146858d0a06da708c62102560c6a6cccd99030534961428c9c8d0b1a140a34ced8486091c072467f87ea0d7c33f84350f422d1c30686b899bf18f466f467f83ce07b470883f50cfe33b4692467f88f211fc33f4e1186be0fd418d862306f536c66d88cbf0bf232ea6d8c5ff0bf63352074c27b04fa2cd2072c0e901c9100e11f809d080536be0188d8c8cff11c433f4d0b9a1637326d6c0331b623732131c51b04c51dee0c88dec8453180c51385091e6608a225ec49f0eb21d7437087610ef637c44e185430979107610e841c97bb15bc01649cd84d604cc6688dad00251ffe2bf89cc8d9b15fc5ee46a985ea0bdc36642158d52021200fc017003e0fd437b8070841f11cc7084005842a0014107462b8c4618ac2c646018cea1a6200ec5d30d32180400e87fe8cff34941bd80c90a5219fa2ddcef71b6a1eec62a85bb1b5d38fe6f88e070d9536be3bc86ca8bcb13b42f24d3b8e7e285a3dac7b51d0d30e62418dae97fb15fc5fe49cd8506021a2ddc5bb0da91f361048f3e8c5b18ac31684ff0682166a20ec35d1d99106611f87cc864310741908418932734ec72b497187c60f844c94969939a25a42a08970939b150c2a289cc8fdf17bc7038dcc892737347038e8e84bb0e4461c406184ba01820a0c43b028103d602480f4835309f40d4419389da064a053c4ab0fdd029605380a486d30324249404d809a0da250bc3ed1db50c560198a16835706ac18a41b582ea06d271ac3571da915ae081856a9a1b15ec686467f80fa19fa705cf2d1d0502fe00b80be9c0b1b846714e01895201d43708737001a37325eac5f917a9362621d8f48875f12c41d7444988ba11223b8c03308ba1dc2052c0a5018935e66878d7916051fc62d687f089df10246c4404b809613ba6f6c4ab1bd937f62468d929bf300c40414d599ab2270a6e8cc1f197a065c5cd4dcb9e8608aa201c40305711f362018f06810f00cc3e680869b370a0c13e8c748ebf00cc3af844c9aa33a7c04c44ef89de317269cc15d1a72360a691c2a105a506960d28e449a2b146c6ae86a509f63a7435c4d038bfa12742604ce780b23c3a671c1871be11cbe183872f04a5178632c85670bc12d2e0ad8163169533861648414820f134c08380d0958701a456140f382ea04ac0794ac9807a3452079c4ed01e52af62588d2282e30be417f804302e12a7e0b28c06952713fc2844a7789ae2966099850a949b04cc2824a4b815e01a251fc0ab018925963bc877718aa1b84670485595460a8450a406d80da019c016437780b2339a034c6df151a01a415e84b7018a285452c837700d120f622e846486ef2a4c24f82fb05fe01542ff8f170eee1b846e68097153e0dda41dc39b1331) (ReplayFast.packedGroup 6 0x78e1978331013a137c15c85390b9a3a020cdc3f903c610d206cc0d9033510761fb82db06510ffe1ac85ca865307c462b43098bf6001e0038a468233035c1cd83090e621cac367874f065204621c0c145070105c60a283ff02e10f4e1e9841c85bf0d8416f84348c870f8c20a462f86b60f1421a4613846e0952112c1010a8608941aa87510fbe1e3430946199cd60212309c4f70c2619920cdc34d1da503fe04980ff0335181632382090e5d17b632c823d00cd172e31f80d71325162e6b88f248b0f17b412285f284b30d1412c8d290486089a2c1c6070d4a289c1d7847b084a10c424185991ac60d120ddc103037514761508caa8083010462e44f98b5a32c2272c6610a11113e2c581591836113c0ae8159016e3002227c159089e13942ff827d0ee23062272c1590c0912466318d7d0c11113e0ac815d1802058c648844f0bf2308c34884f8889f05740ac8c01005e162c02685cb16c605440b18c91093e113c60f849118aa1de478b8c208923386c60489cd0aea3c14610444f94a212440208c03089e160c2c384e50a3a1a2c29945cb947e172a302c6df182d172e36f8c1e8b1705740ac80b91801003637085ad0e6e003468945319bb61a4c270868a8a53123430244f9885e365226fc333065e06fa268c495011d131e11a82c5049d12160738e9688eb0fe40df44638f422d1c35e43db87c6388a188c4b10eb230e418843d984fa343c3d987bd0dc23594689800118c50f5e0b585211b4e0da40df43c984ee32421e1c35119c104ee338813a86bf02746a2431188ba14dc3ac42ff8bfa0c4217ec5ff000d0bbe03a8c528567035c08c8d471cad04f61d280db027908be31c8eba844b0d5410dc1c51c5506860e987551c5905de1aa81d31c42251a0b9c645073a0c1a08dc1d5082d04360868e6881fb03f426380d909f21bb408d4171878637da09ec64306121cc436887850fea137c30c8686819f16b42558774809b2a1405d80cf016e2a12022c0450c1a2a12022c045009a09dc5344045809a09f40268273066e0cd419682fd06720be409e85a1008a08ba09ec04d04e60cdc19a832d05fa0ce417c8227008b01144df404d8c1a182c0264089854212ac6a8404d9532013430185f70b4202243f4824b04d62a8c0348a4b015204f45358a010d9a2a9a09ec2ef02e200dc09e817313e904f62d682ef1c06363436e86d50aaa36143e2813c82e3287c5388ef1140d02261358aa300d21fa4054808902e228c2044c2ef011228044fa8a0702e727e4068c0071bcd0226177808901a21b7436a85551b0a1f14523813d84360682044c06914d628d455380890afe054410a404d8c0617dc0268a85027a2a645518069015201a419b8335057205cc3de8d6502ed001e24e85ad0f661e542ee87bd0e521b8415080a71a26026c1698ea707ce001c2a487070ce63a120bbc337066a0cb419c80af1c0626fa0b9c2ef12fa291c2ba8173149605dc70186dd0daa36143e28a15043712742d685dd0dc20a840538d1301360b4c753866b07ce001c2a487071d0906865098de7143d05de17c89f5054227e45e68291137505ce01f8f2c827b2a6454286030bee0bf417c80691cda05cc0a8817502f2292451b89f70b5a04f410a85750fd228e47938e67145d05ce03486030bee39b417c80f300d2292451b85ad027a171c3418945015e0a4a09ec069153e28b43de8d651c7202bc4fb408985f20bfc564404d950a180c2fb8a9900d204f40b98383009a080404481790529022617d82f91312261c1c28391044a262a026c15100d20224541804d159e03140bb8179142105de42a81a081130e0c0a88069066e0cd424e85ad04360d7c0bc89f9009a281c0bb80c51aa20ae4027898510c621840448d8e8437021436e85551b0a171c10d82d482ef27d40628a0682e70acc0b9817706bf0a8450a8a69018a013454641779506013456780c510a905ce0348a89085e0f24100806902e605dc17d82f913fa28c4148802f07b23632159c151066e0cd41af82b3157229bc0268ab5018a0ae450d89851a32022c50142b386be01a40e18337066a10bc15982fb05f226544c2897113220d241eb8417132e1d44322872d060d0d7e0348337066a08041af817705660a444c2435f9a3a01a40bc8a02827b180c1af813d079316b4551435f85f60be41af8941044a0f241c8839712790f2617d82f913320e9449f413d85f60be409e83c91346266435a86b7135226944d3866b0c7e386472b43c9827a118c24283c90bee1a0c35b86b10b8e21ac43489af13561ecc6e38e571e3e397a1e4c13d00d2118c24282fb05f211d41a78e570fba1cac268898b135a0f6c1e444d1885e1ad450b89b90792263a23ac9ab08ea1ad43f68d3b136d12163a087430fbe1fd472b847593561adc12e89b488c70be44cd86b50d6e26844ce899f0cea0fb431c836f1caa1a1a09ec06903860bec17c813d13320f844ce835507673b7c20b413d881201a40e185f706920ecc1f084170ea21d343a787df0e7e35b43cc8e57027a1a0c35885c710f221ec4db87b31b8e3c7c718413d8c060bec17c83db1572127412e8c0710fe22044a18a53027a37021e4c645060e080414743b38c060bec4c4840905f601a40e183b305f60be41ed862f066a269435e8d3d0d5e0804690849505290ece1a486b1135226946f58e2c86bf))) (q (ReplayFast.packedGroup 6 0x110c22087ed0d161934458862f1cae1f9c69b83850f4e32842328d3c81cb019c46a88ef11e2110c21f82f905f6189c02688b1118a0b1c1c288a119e634f41008d4280cf04ec359813b0d6e06bc09d846f0056006c01184770052131447883cd00ce0be4196833511620ca421a834f1016070c0f481ef1092079c07d82b280cf04ec47a88ef11e2120423b806703c622842f985d3058a0b04437888d04820f4c47588b1047a395c3ed87a91ada164c30b80e483c704ec0d7847708de131447488ef079a0b6412d836103c50f36237801b079e0f342178371811e07b212dc13b0886006c220802306e1019e09d88f511d223bc0d7844300361104011806705b2096c1b8c1ff0d16107403842d9888617342e78cdb11d5096e1b084810886110423b81e30d16393455941e387ee23c420e8435101607a41ac866710921f6c2a28d6d1d15019e09d88f511de11dc32b81af0902110c21f8441114217cc2e98ab315621a2c03382410b461924135858c80cf23c4477843f10de03c43b7823506ae0cc419d8201086a0ca426381e910161c440338848835f04ec15e82eb05b60b9c47788a110de08d40d788c507d21acc47a85d30cea38dc39082a6827723cc0f188f102760b6c17382d910de1d043ef8e348277096c47981e311e218e435a83fb06e20ca440589910fb61cfc09d843506c20ffc2d3413b88fe00ac00d8023005207a40f7884903ce052409d8bbb11890ffe221844106660cc427f86a50b350dc647981e311e21ad447783fb085e0dc440583ff0b8222321b8c25b08de11fc1b8425b91e6078c47886b511de110c20288eb19e62284284806f10de0b1411a825a85b32284171842d111a0b64317cb4711891016202841980de14221ffc3830056006c01180290c5e0f2c45883ff03cd10162c781e30d6a169a0f1c8f308fe006c011847711ea19ac20c886f03c61544473840511d623c431c86630fb635b42ea89bb114221242b58070880b078c47a88e911ce1504479866b11e21ae41ab82510cce22843ed83f11ba5078e47988f50cd623a40f188eb11e21ae41ab82510cce22843ed83f11ada1a6c4138539132621220f1c8f311ea19ac47488f10d7218e417586630fb61f746b687990baa209c4508849080a07a40f1843507060ae220cc8f311ea19ac474824b06c226f4477804510d223c431c89bf138e1f6c6b685d5104e228420c8848938f395c4c888b11016041403149bf91e218e4473854108c219ac2ea89bb1d02228442485cd055926f62fb86b893770fcc2a58ec28b33169c1588599056926e647f89b791e2111c48e49b59016111c40949b385f2193431a46019242180446549af8a56395c332863d1165234e4698387113526b61f383e111a526ae22183b093531f9c333482d8c961fb206dc0db1059269e111883a934b03145d149a38bf22cca13fc27f11051c1e39a87069343247c45b839d11b5267e4cf85bd123a34f445b43a3912a0e8c45d499f917634f4493499d910e34f444b483b888610fc41d499b8886110417c8bd28e6b250439a4999992e0a845ca4997843e1632120c4430481203e4268ef9101d2656211829286170d3c18549938882042c27f499186b219921a9c35906a6237a4c7c6450c7222f22eac5d51c6d263621f8ba508ba2e9a1b7c67107c20e2c1b7498b8afe32ea4c4c35508361d443ef86650c7218ec48f4987973611745cf49858882042c79b84fe92e310fc63c8c7708ba31d22f1c91f11b6247479f88b684af095c44c85e31129095e12b85c10b7e247a4b0c443087e18dc32086390b1a247223ac10308e9242e2a1890a928b18e4772866b07e6152c6e987da928708042c64941873a0e2c456493f87c20e2c20a427f90ca0e74436401d87e2007201ac03504fd16ce03985b287d70fec1f5440382f63ae207fc3ef01fd0d7e16e835e872f0d346ab43958066112a09dc39702750b661ca8d2a855b0b642014061855a01823e0c5f90f8124f622e8e78920709c47a843b9805e0ee228cc2f70a3111c62388f228f7716b4686427f84fe271a2c8c26b0b2116ce24c87ba894f129c2d9452399963ca2106c43b0a450816102887510ca083442f486190c223da0cbc197180123f623f8477034e3baa440c1ef10590fae240847f067e0fd41f5487f9202111c48f487b91ea2484223890290f3229c22388a290d72144223884a90d323ac2cf886e90c3111c48648559236111c47e40db916a036c47b483b8ca216321c6cb470719104e240847707ee104a2f1c5bd11250c8e1fb82b084af246c2e1892884a3110c2f18cda840f095c1918250840b2a041028207116d20c65a388ce9057006c01186f08a3b2e4428e8c928fdb197433c8afc82e70d240b9478d887e3112366c47f0d991e1623f84770aad07260e4884f03aa211a3bac7af0b251d56418845310551d0e02a8dac848309042cd4735915e0e4446147319bc2235a397c72f070e0e2c44c472f91160e5447041c98396072446c438d871a22241d188d0871b0e341c888988b7717f478b436788ba129403985bb1c7904d609a83668e0f238445f838511a11bce2528dc28ddb208c461839711c1045e37981168d9b00a40a483bf029d1a4e198831b1d2118462218bdc8b97184434d432f8bf609f404482a10002346a11dcd0b1b0508e611d82390d910ae631c866b0d0d) (q (ReplayFast.packedGroup 6 0x247c2238901013e22fc3298d330c6a234433486a10d4604f41c183891dce20dc076831b028b0ccc549413d87c235cc20b8139038607340ea885b0f7e206204fc3550d62332444c809f1da20824441813d082e0f8c1f088ab01ca234209ec1d500de206204fc2f10f520d540118477070610441cd8385106e234433e80e506fa22ac42d809f0586220c2cf8925047a17b43e18819054207ac5b8413b808a019c09d88e1105a0894398413b91b2019c46f80db0d0618e409d88db088e1e8c46b87dd0fca1cac3cc86cf027a230c0d785c30ca63b5c44583830dda08146c08144827b236c22388d70886110433e8d330802194c45782b702ed04ee31c86830cba110c22086630fba1cac3cc823f0cfa34cc200899b0c9e22bc46b834f027a208c09d82b787060dea09dc2bd1da2080413b888b077e33a206dc04508fe11bc221844101b6237c09d822511c218e433187dd0f3208fc699825b8c9e14b211fc8e10c72230c11f8ed7134e1cba11fc8af04ba230a09dc0db11b2019c46f80450886110446d84470c76235c41688e10c061e8c3ee87e50f321b3c09d8653047e34cc4618ed707061bb4773814583c220244238353023904ee46c8045088e235c41687a30fca1e7c3ee872b11c2197445781af028a0d3c77184011abe222c172813a847f011441688e111be18ec22184410ca634cc46185c311163b5c102c02907061bb477380ed011636644c28508828b011441688e111b211fc23b88af035e19f42008d5f02ee0e0c1d28bb91046051442385530396140440441af915e1cd40bbc57f1da1039633e8b471d820d7c36640db80ce110c22080e503861ac40bb8913122a0d5431c80db0c06243433284470fce23dc69b893f119234cc32988b5073a1f343218873114a0ba411f8f3881b7244c35889150c720d54022865d035e199447b87dd0fce1cac69b893f119219f4200899b116a0e747698e2f082a190c06d881107ca2294427809d028a3b1a0bbc17701ca073442c81d5102e040c0e988350386101c306860b018a07b40b681b682ef03940ea81cd03a6019c02286b103861974221844106aa199c3f187e70e2e34dc0bb81e704b6101c15b86a10c6a194c327860d0c1607b4015801b0a1237940378233045a09544b8881b0116081215bc4070c1a182c06281bf0206142212dc3550d6211fc23b885b0aa624fc42286031abd079e4c28501100905de03383550cce1f9c69b87e50f3e1f743cc87db0f5203940e686b1088205dc2ce81e70ca2140c4c287d710b6212c42988430a720e742af84151a02117419386170b29079e022865d0886110431a86a11c6505de03386b101ca073412d886a81cb011403380e512260d540bb81af11ee18f433287e71a6e079a112c6490fd9079e190841b07060f845a388c8835f244c1aa8443088220b432789151a6618e446486651a9224fa0bbc91306aa011448684470c7623dc41689890cca0c9c1f283e30fb6213c45287a9130a094448282b7121d039635880e506a20d541a9834910fa24ac40b88bd01f6233c338838b06421d3c3cc8d0111fe399410e8221112e170c48e40fb8cba110c220867d1a66266c32989b881cb1ac4072832119ea106c1c183e307c203ec4558841113e0e8433e837d103903ee03386b101ca0c8420d83e101f6199c3f2879f07be33d4022865d0bce0b7409d8d5f108a26142b58508827714e42b1845d18a2047e47e86f7105503ee1c1883081cb1d443d687df0e2a199c0728067123a110c07d89230b3e33cc43e87c9115103ee309887d05d210fc30580c5057622a411e8e8908ba262c135897081cb1d443ef86670e2a167449185a10c2621f2033c8e900ce2354072811f11e20d5407d86b111e604ec76f802b0036008c014893f064233d446283830742212433e837d03cd04ee47988d511e20d54015801b004600a40e981cd03ce212420386670fce34dc49f88c50cfa0e0207dc8d511d223c41aa802b0036008c01486bd01f6074c0e681d503ce21244058e2902e222c44d788c51a921e9a07dc8f507ce23a44788355008a110c220841b0ea21f7c4a388e501f604ec330868b0c1a324209dc74d1ada1d443ef88f111ce15042e5866481f704ec07d411f80ce039408f88d511d223c41aa86b111e606bc11286670fce34dc1608177109238ac1c1839d1dce22c20bbc06711aa039408f8177035d0b060e6884902ef01bc43782c302ed089647888d506aa23a447289470fca1e7c11281cd1092096e4c28502844b23a4220856103c714e471941af8a16235435888f3088611040d7839d071622c446286531a6506be47488f111aa1ac4479880b03aa38941ed884902ef0d7c450411f808a235447488f507ce23c435e8355023e05dc40581d5076505de47488f508fe110c015801b0882008c23b802902ee2394295850103ce154447381d30a82089465188490d160794533417786aa0f9c015801b004600a44a381770fb61f9c0f38d371c5a073442481711a76231208fc8f511e20d54022847f088211dc07d813b11ca251c3ed878919da38a44588385118a05c42ab88490fae047c473413b870600ac00d8023005214ac77381e7073622c207dc4430056006c22080230052142c32584e50c6a19ec46283890a56079a072c0670d82039403386c281cb039403388d511e229ec23b846f098a) (ReplayFast.packedGroup 6 0x36e033809f011e11bc23b82fb0d66131446c88c311ba1cc425d80e6811f027c04780e501b61acc46e40db811e089417d809f01ca233432e8679133622ec06d838501d9039604f80db011e0894026865d0cf2266c324846f088610fc23b80e5059e0b3426285ff01fe221c4cb886481ff2b6419a833905f629140768385060a164443340ed8c92110c21f89431a7903960728067013e036c047822505f6197433c899b08de110423b88af1186395c3f284c511b21e7c25d80e70a061f5c29c855e81cf14ac3488823071e3282072c6b3011d036e0478225009a027c4938649088610fc35988df059e0b3443e8997112d027604e8d54811f036c04f806708fe11bc23b84c50d86023c49489150976039c09e892b0c7e395c3ee872b069e0e0c18388991a7e220c03780e481cf0fec650838d035e036617183290036008c09d408f813e1b0c1fd847708de131406d80670036008c04789131222395c3ee872b01da039c1718329102203641d288810271036613985751942036422e81af0c42022c59b40e781ce2442076c1af0796039e2e08890811f036c04f86c308ee11bc26280e7124e0d3c33387dd0f3203b4216842f01fe11bc00d81ed011e0edc12e88cc81db027c073892701b60d3c33387e50d9e1b0c18080ed112a0e8c69f8d3d10ee09dc1378c9081db027c1fd82e30652205408e885703d210d416f85a707fe1422073c09f08ee11bc26280db00ce12ec07380ed19420e4441840ed8d8611fc237842d085e03b409ec3cb0a6503b600d86f903d9039e03384bb013e1b0c23b846f098a006c073842d085e03b41da83b706e103b606d809f00ce395c3ee84bb01ce1e6436180ed01ff0f2c0d740ed84ba170444440e58402110c07283b081cf027c36183fb08ee11bc26280db0036008c65083a507220e34171832901ce04ec41040e78886110469980e58c9e142a06dc09f00ce039407383fb01b622ec4c788b5117a12ec33187dd0fca1e643cf80ff01da006c01182e30652201c08d881f027707bc09cc2df00e1046e0e8856481ff03fc1e583b5103e209445640ff917603b62e0888681b711dc04f846f01ce131432e801b13361a8434f80db06b61944698822101da03c4316834100c6142207dc33106ba03c2073c09f0d85039604f865d088624a449588bf13360394470869f06aa039c1c180ed19e609044558883058e190c6a48ee081cf039c076c65108860ec411085a681cf19744cd869f11c219f44688929088633cc2cd824111560cc41638def05da1cbc64840e58cba266c33e88d10ca2027c494892b08860d6c07283831a6237bc10082211132220c2d38393059633cc41b88ab1d621bd448040e5813e24a4033846f003611dc48a84c50976328406dc42d085e0f141e38370813f1ad409d809f01ce0e741c580db117a03ec46740db80ce027c09d80e7073a0e2c1d0811b073e036c208840b081a0e0c35885f701da2504443823f0cfa10045dd837d01ca1f6c09c8843113a1ea437d82c301fe09fc2cf88b9047a04f43e185a1134104f62e68089033e1aba076c639008a1974221844102e619943ed8789027a194c0768ee70c6a0c6c350814482e7197421f899b0cfa18ac1118888827b18e4033844110c208bc33e837d10d604f4223867f1dd214e43eb8906827b223c07288a3058621c410e8cea823719742218441103e208433e8d331336194c0bb40e7840a027c073898f027619742218441027a0aec48988bd0692046c467867d1a661004327891d04120b243a8872d0afe05ca104c4010cfa04ec1f282088593105c0e682098702216208dc3e10592247476b87f30fea1cb469b81730236082440b806f10f90b260228443087e110432786350c5608040b986d10fea3b5a15dc09f01ce263c09d83550cca04f404f80e7131e011432e844308821f743cc82bb0c9e18d4334868685771f7409d813d09ae027c07380db0f321cac4c786b10bee1a1c76b86690cda0adc2f181730b8622b44ce83bf01ca0df444e8843116a07341ed42b79be6347c793423f9db222f209ec46f08fe0ea2073c09f00ce011409d80db01ce081409e8861056e23fc1aa86390cca1f6c3f3873f1a6e0dbc117867d047d0ade03389b70c7a0d5433287db0fba1f9c39f87991a6e0dbc680822f0cd208fe1de837d10d60734715422f918e111c465413d8cba110c22086531a6618d433486a30d3e04f432982bd0056006c48988cf123a0f8432086870fea34dc08d88171b0239941e88dcb112e2c2c15f88a882370d4c08d42058d6206be23f851e82ef20a4223882e81cf1ac423f846f0a6604ec32e899b0d3e19f435086690ca2027c06d8177035e039c6f1831d07a221f41648896835f233c1f08913057a110440b835303aa105c3a787991a0223fc076831d0a1221f427f82c31bd222a20bbc65d133619a409ec355045d027e033813b0d62036c495891506aa199c3f187dd0fce1dac3958d37013e1674492813d02ee23441f084170386074c0e681d5106e216c40c89851212114c15e806f11060b2444c845f011612dc0f641778d62197422184410cfa34cc4cd86370c9e22fc4808397103201bc44182c90586226407288aa827b1ac41c1813d11a21004231413d870a1cbc4d388be813f019c02286b1125624541aa86670fce34dc3ee872b0fb61cfc32e84430882))))) (q (q (q (ReplayFast.packedGroup 6 0x2f0a033c01d0b42027200ec08f0d72036c2408067013a192409e8f110b4e007409c808f004611dc0a285f301f634bc18d414588de11dc6c980c5048a0ac41fb86c0827b019c21f876e80cf09ac04e808f088610fc64386b8803b0af402680db013a023c2218441028e00740a28651107607fc2d382010c6a19a403386bb05da19ec66d85cd027a0d5c4d48d370e32093c0a6832711c6226c46983c2829b0d5c127832718f504f649688df112e233c4d683870d3235bc1e14067813a00740a28443011e051c2d384810036008c23b82db0be6166c1a0806300e10076047809d028e0af402680db00ce110c220813d10be21f444288770ca207fc2d38635003a1704441401d8cd221dc15e867b10ce053416d887310c612ec00e414d87da217c15e844305da21b466d8355070e173475f8414828f110c21f82e70d761924133858c827b10fc015801b044e1dbc09e414581b6023c21f802b0036092c113876f0d71036e04786c1013a110c06d8649087e163410f81ff011e1204237847705c61314062814501e217cc2098598828b110c22083371d3104e604781390d7104f6441885f0b8221da09cc08f02721b0208dc46f03da3a6c146826b023504e62378477085a13141e6411b87aa3c42076c2a1006636ea04ec09d0c1611dc04e846f0989027609c809c813f192c22184411d31027604f80ed0c96110c2208e99011e120423b80450b52039c03785f3009a0af419b8339011e11fc2208477013a046a09cc65f04321392076c0ed011e027c23f84430056006c23b86b90d7a0bac30180c5027a04e4280806f0aa2169423a859b068208cc031822d028a05340a3891d120e247c43a894510a1053645f88bd116a21944218961104e1fdc77241478c8e051c441887d10e620e42308826828f0d2c3024145925a248446084e7110904ee09d89171216217209dc13b109e1504426413b8a8a152c48241398272023c35e86b905d603b409e847f088211dc09d826b067a0fe4211855719463244633828f09fe25a4448413d88fe11bc6bd413b811e1af435c82eb06c211fc0f684350302147a09cc01b004601c2076c0ed0706023c04f847f0036110401184770d721af402282eb035e04740388361086a066c19e811a823b0ca427583ea8237155c54940ed811e039623f846f1af61af204fc11d00ce023c43d80e50236183443f89b90036008c076860b018a07b404f873110c21e8c3ed87dd1ada1e64413886b07f20ae41c18c571a9a10d204fc067088e18e423f802906aa0f9c33287db0fce35b469b8eb70b8614e4447808b02ee0e8410d841710d6073c0dc809f1df60532076c9b900ce046c43f8639088203b425b88610a06198c3eb87e50a723cd2076c9b900ce023c43d80e501da046c306887f0c7219ac06286630fb635b409d85a504a221e471b808f023626e4033887f0c72039443d80ed0c1a198c06287db1ada04e409dc66b0b3e24642ea82b510f104e6047811b1372019c43f86390cc61f8c38b87db1ada200c43d866b01da0394221801b0882008c43a85a500e20d5c128859b022221e41a0823306760fc42eb814704aa1a6c39c85390a92151c27f880e8237039408e860d0235047604784411c6611fc23b87d90aad046e4dc806701ca1adc398835510c21a0c0768045011e21ec23f844108ee046c28585030fae14e42ab811d03a605dc7148171135e397c117411d830a0f9c1aa802b003604ec09e8139023a09cc15f827710f230f4156822a827b106c628875308ba3af208ec5f704f6047209dc69d1dba1ff209cc5f7023b37643d986e11bda2dc430580c48237110c220868b01ff198428140ed823626e403380ff11f218f42e680e5011e21ec22086b701da1cc208dc9b901fe23e431e8461011e019c43d887f0cd603fc2e686991c6e1a5c1f988a70a7221ac2b5850a81ff1734072808f10f626e4033844701fe21fc33587a30fb61ea46b686991c6e0c9c45187c304a223ea07fc06701ca023c43d89b901fe1adc39840ff8c76173422080ed86aa0f9c33287db1ada078c34e40e5811e21ec4dc8067090211dc42a80db01da1cc41aa83e701ce173472685f301fe111c72587db0fba35b439586990cd219d4072822f11660f04664888e81ff0f9c1aa88f9042e1f6c6b686990c0219a41e080e5112622dc16683991c1d03b606d808f08ee11bc262848101ce17cc16d83cd083a142a073c5a90482168a06dc08f0d71027e4da880c811f023c073806f0a15023e32e80db013e03b4221844101ce023c2d182410d3e18d431b86c307f601bc033825701fe246c48e8813121a264425d87e50f3e046c41783cb01b103fe07f808f013e036c12b865d01da110c22080e70b46090434f86350ca61b0c1fd857f0b7a267c45d8383074a036441940ff811e027c06d82570cba03b4221844101ce168c120869f0c6a194c31b86c307f601bc495891f103222fc2bf830b1a7a035c1c180d9106d039e047809f0b51036e06d808f013e1974033846f0886110423b84c501ce03b4416868b10aa218425d8ca1070a2d1c11740ed813e023c221844106720cdc2d485a30b361a9427f841881cf036c32e867901ca023c04f8067088622dc45d8447116620b402682c70b4633cc44e40db8cba19e407280db0d6622ba072c443088226ca06dc08f00ce036c41686b30e61) (q (ReplayFast.packedGroup 6 0x1de43bb8d770eb61b843b08df119ee116452d8a57030a0a646d38bc5006e396c26c8eff09ae1eec29a4167980217fc02a8f150eee1b846f88d97030a1d5c62541558b1e16920a6c45d09323bb42bf8039062217dc77f4149860a0c7c4e04145828a2dc2087c145021e2dc46268c45188e31040a3cb031c0e16ea0a2c0ab0dbe12dc0628c44827b0a2c37c413b8dc228ca09cc48708e63452092c51b1a2a12c46ce411f89061a3a08ec51b1ab9039e28580e70a11042617a82f70d8903be36f8bae81d703ac4ae8973058a25e2075c0eb12b60b1c4af40eb85860b3c4bb40e78c9e1f3a064c17d1c1a01e429080c881b303145d040c9800e0324021816702920da40df84df020604246dc831901dd027e36f8c6880ef12e405e4067800e090c123802c80570554014cd6b19c5007602e824880370a041e440078052019c02285f7000e10fc00e860b0c1a180c3938077159a333c6698cbd19ae006c59e80a1175e0a8458186e71b0a28a404f81811945006e003843f00ce180c66b85ad0c1a32f45658acd008a17dc23f846f088610dc039827d0036320c6de80310dba1b5436c8d8d092215546c28e470dd61a0c4b08d0f0cde15e456c852d1bb62fdc26b81510a32008e06f80e103aa2f3416a401b800e11fc237843f0056006c011826b19a2050c5fb815d005e15646c685750d0608b411585330a5a0f447734077800e10fc65280670052182c00380e7087e329c03385f71d1e1ddc37081b301b2047403385f7000e10fc747877918aa1ddc301860d008a01dc6c180eb15b22fba075c00708fe11bc21f86910a6605440bf808504fa2f9a03bc00708de110c21f8437088203ac5048b3f0d163c4c2d680771601047623f846f00fe03ac07fc1811d71036603385f7000e10fc747877f0e0a1de462a855d0c1a110c07480d901422e6c5108a650a462d9a06cc0670c1a0362074c161050a021206cc383000e10fc033804514122cac04f80e90822224446c899501b103ae003843f166a02844c640e780ce182c00e802900ce17dc003843f01ce18343018727097e1de43bb8c550dc203ac6678cbd19ae2b645818bf7175e360c0508b3c81d7157447440e7803a019c003843f19a6183465d801d005223a4073806f0a12202c4c981cb1091039e474801d0052019c00d8441004601c409384ff11ce150447a86b50582235200ec02908fe11dc6ce8067008a03ac00e80e70aae140407f411b8b5a0bf42e240ff80ce1ad4358854f0a1607240f38811039a2022073c46f01fe375a014c067008a039c014847f08ee3674756811e8053039c0338007087e00a43068603197a335c003843f015e02a44158b3d175e0416125832e8053039c0828067008a006c014818d02360594722809f03ca139208dc60d023a046c003843f0c0630b208ec007087e180c65f411b800e11fc2378403008a10fc3018cc717f22b4413d809f02f22cfc3ea80a91761027e23f846f0a66027c6764105820a019c02284410052391408d866109fe049408e809f0a15047622084ff024a0ccc330847f08de100c00d8029031a17340338045088614b46ed84eb02f207bc18d86bd1abe1c1c2d68007087e10dc0118bef184a2cd405b8cd11b360ee208dc067008a11bc221813b0cba1ac428481eb1bb504160f289930a1103ae033804508fe11bc00e854f01d614b407fc6890d1a2bf2075c067008a120423f84430036008c2f58501013e1a04038898507ea240a00ec067008a110c281801d0bd5039e003878c80cf019c23f846f01fe11dc26280eb01ce14b2075c067000e10fc52c8ac281cf019c22080e715fa1924281850b0fae04141b2847f08ee1b042ab836307f203aa073c44108861a2c311867900ce10fc00d84410046140c28586c10fae04143c2836303e2018c20e83f9086a0b9c17182590e79019e237847700ce1314003843f0272039c4158ac281cf16a43278501023611fc221802b0036110457e801d01ce03c41a0833b1ac2018c097809f0a3e1ae4699813d023a0f2c11383b0823b07c4014811d0162366209ec1f108de06ec23a8f130156047209cc06f00cd039e221844108ee1a7c09c87d10d1610743604067888610fc00d802300e21424668827109d61634003846f08ee131408d847f087e110407385a300ce04f427f8a270d4a155c1fc81e9158633f209ec339013d019e2208139037a019c57e41398d3e02d208dc11b087e001c560865d0cbe19842768a7b0d7213942958a3b0d2207c43aa8ab702be298a08dc8ef000e120421f84770cbe197472688eb11ea173c56840fb87420682072c0c51729036e1ac81d1056502761998da0811f0cb402682bd0869019e19c84fe803b11fc23b86a10aa1001e237801b0046027400e860d00ce16843058007134e01c40478e2906e1001e003808f803a02742d0882a800f007404e860d00ce110c32485a1135600ac00d822704e6182c06286030b3a011423f8441004600a40f6811b011636fc15a837f1a52001c19f8e98800f007404e860d00ce168400d80230c1601c406286030d0601142fb808f08fe11dc0148de5024e19846ce8685027627cc5158add15be001c557406788de11dc6c9808f013a036c0728067003607b423f846f088610fc01580fb044e096c2c640fb811606ba06dc067013a006c01189a700e220ac69781ed01f2) (ReplayFast.packedGroup 6 0x2d445d186df17361e5c2d685f902cd052e02180a1006e051c0578a1900fe05cc00d4147808605b4050819d006e148424a801109322d3c29784d70bfe39645c840e38dbe32a201bc0af021a01543f78495008605b4116803b09a209cc0088499096e052c071814715ee3264228826b040617dc6d880371a421a0c5bb8f4c8407024470f84bf0a3a059e3bc803712de35dc3b940e38086332c290849500f2059c25880e309323aac25f4167815e043402a87ef1932052e057810d00aa1fbc021816d045a3a9429084990bfe059c70f84bf052e1ddc3708761012e11644e181850b1e13d40a58b4704060eec65b42038c0611ea0cec04302da30120a3c05517b6059c5f240cb8eb212f437087610195010e0588043182602c4021814702fb12dc36f822282ef1b7c5f341478202126467186e50dc21d8c3bb8459097e163c2fb81c300fe087c00d4101815e0432021c047045a3a940218101182a12dc0a38a3f182d051e60b85ff093212fc3be8d85015e04345148e43046a1de43ad80371cb6136c26c8b61093217fc25f87790eb6112c13d87770ec235dc3bf843b00ea01540a384590d52293c3dd83ad0bc1040605784990bfe12fc3bb86e1045a043467181011d4a0af425b8202820312642ff84bf0eee1b84057810d19c61de4233804309d235dc3ad80a104f617fc5c8849500f2396c26b8b971bae1a0c6ec85c7045e2e62021c101014217fc24c84bf015e04343bb86e119c6010a095c5af0ee904060088bbe819737c467b845913860fbc11e8101033a187437e40c780aa05da021cb4f002301fc02180111c1a05f4276812f1eb60872021c17d092a010c2f284ed0256063428280cb018d08be2d581e2845b02bc03f801a8457064c0e08a86844b12dc111cc93018a2e320dbc4b1036d088622e8b20843f09ac2d34209896e03145904203993a03145c741b78a4a16dc0dd412586860cfc0db855a80370434008801b024a04820d7c73d02bf18942758e32829b080c0de412580d2057c2ae81af107a0814092814d04122bca0a6c83d0a3612c40a68d9d15d2082e513811d0b0610c427e82a8835f27ec58d86a5037a180c08e84b10d1a1a2427d8f4b0c69057e22e86cb0ef21ddc3ad87611dda049457280550fde38fc4e18b1b030a13d45784125896e28fa00dc011021a006c090c6df1641036625981ae8037117400d8b1504422c7200dc45d096e006c51f845515c9006e25b8a3f15e900460088069021a0364105812100361254092816d0a423ae41058069021a0364090801b024a02c404880c90a4205b40238055092a087c2ae84930bee17fc5f38c9102be0c144a885331d2a1dba10fc04719510496023810d014a02c402a8ca90366124c37185ff08ce307c2748be6814b05f402184ed0149006e24a807903c616d4258851b1b3a16dc2f58dd70d0617d479785ab008e049400d8c930bfe171c60b8e050f65082e08680d90445080e137876e8243089406cc0d90442117406c80550fde01a4637845d092a01e409040d988ba01a425b820b007215fc41e82051afe080c06c80ab172d080e2fb82028417082c0558b7e841712dc10541258c0e0492105c0c516fd080e24a80790249048628d84b10a6e1ddc78a80e38bee0492052c12f0242032c071408984e61be400d4011814a011c0868223043e08940588c930b5a17e402a8075087609dc1508b03025a02246bc87470dc6082c2bc857d0406195c6bb820d0022291c33982f7099908960238c688447011c07bc0a11721029624c810d08ba029403a80550fde03dc2fc85ad028e1e5c22a8e1f0ef21df43bb82a5054635dc3a2820d0f8a1b843b085dd19c6062c4e184cb09ee1e3c3c587910e361cec30d866f0cee1b5c2e38273050e38342078bd10606057c1d540f781ee088641e8209040903de22e80550fde323c6db8bd9006e03dc2ff80b118f903de22e84991e2a25bc3bb84d70dc217d46718c10814b117424a8499087612dc11085f90b5a1e5c22a87790eee35dc233875b014a28fc5a68e5b0076135c29a8b5f09d22e247978dd717061a0c2e3827b01622e02052c4ed1b6e03dc0528b891e3a2d7a110c4b718e220f44d280ab173103fe24a80fe843f011c655421d82fa372210dc5ff134508666418a3f1711085e5af8a3f181508262fc80550932117477687ef0eb21b843b08df119ee062c22c89c3031e08f4677861d0e3d081624c845d1b0d003e0078a7c83e312c47278d9c825b2c0c15082e0821f005c6fd405f80b234bc096826100d2017c08741eb8aea0f62086c10d188d01de2598069096e092c138826105a2377414b807683cf0a246d5411f823e0eba087cddf037d043636f810e800f001c086406d800e01b20f2c0071b1d078e0038e1c83ab001c68841c9800e0de20ddc007091100b6003802c835f1f0414b8ce6821f043c0d781ba837f01a46ee83768377043c62281bb04fa31020ddc4b7018a1dc422485ff16e506be5be8c44824717fc09140638682018c74841a1896e066e0cd80bc833f0084187419b80b2050a087c10f160d05e613585a482cf17f40b341778f96365a002c24b0009051e24f8146821f02c40878c4082e3376c23886890bd614ba0b3c2a11c3d043e36f810f188d051618f848509d6142a087cc45021e051401d81670bfe05c20b9c5730a4505c622e84991e2a))) (q (ReplayFast.packedGroup 6 0x362c08e8d0f0aea02fc01681fd021232a208ec27d010a31543bc8609007e016413580710aba049c09b8cab029a198408e8acc829b01840348ddf037e32a20a3c00304d600fc00e8499096e0534542814717ce2e6c0178e7f010236c462a80a900c21de408685ef021232f20a3c01d000609ac0a3414d8bfe09f430c414b826a04320a3c5b31b6a17dc5bb414182c205745f9413586ea0356135803f02663344724805d08520c3409a405f81522e4200fc01d006611740398003093210ec728896f127a1de406a8e08803b000c118801f00220504001826504420af400e805f00aa17e424980750006080424c843b0f2e2b6c3bb86e10ec2062c4e184cb09ee1e3c38b82070c1a26c20a0c01d00be02440e180110281017e077805e828312dc05e410980b201c409b851b096636746ee83fd1ddd007e0088b2901de0044110801f00be004400e80550fde2c9a00fc0110442007c02fc1090156017a084c01104122b9a00ec01d0006043400889fd13fe03ee01f826b026601c402d813314b2048c5f68508803b0044594810d016e043400880fb04362c7c07780110212117466f801c8213004424c84bf0eee1b843b08b0315da000c135803f002212640998cd1021e013c0c6845715c213d472c84d7149903ee25b80c5028d03be1188002813f1b7c576401f8eae04740c284f51ab237c200dcc1f1dfa2f9a001c003003e02dc00d401f80062df400f809e81c702dc08640c78cb6116a05ac1df0222392203bccf90be100c613781ff05da0fd47774023951e160c654401f85061b7c01880830daa1d840018499003e0154137860d0b52169c39e858f0c9e3cec22d401f803e01a408680030062020c36e8555004602ac03b80ef176218340a6407784de2daa011c031010631543bc85391d1e17dc2fc80ab04de28845d885a90b4e18ac2cb873d0bd61894719401f816e000e001801f00460044588845d002212dc06282051a2e2ba42fb821b097a0c4459840238046000c00f84b7018a2e040d484488047000c22e87d2803f01dc011801e813303040634077907a000a02fc01115cd015e27e850480471264001845d006600da001c6df1926051c04f86df000636f462a87791a0609d424c85fd0daa1b8458186dd0f8a36142aa8073002210ec2d68e4712fa291c2ee850d0af215f404c80b5021a038c01184b31b3a01dc13a8dbd0dba1554523868312fa15f42ba843b0daa01cc723866f0a1a17f424c87c50b5a17743b087491b0a16942c78bd50bb20a7c14d86950d36154435e87fb100213d4204879908b60b543438057049a3a4c36b402384ea36f436e855512fa15f42bc8a470cde287402f802315b22d52071c2751b7a1b742aa897d0afa15e4523866f158e017c0118ad917ed02d613a80a90d0606d45aa8a1d038619bc2b0879d0f361f7c3a587990f4614543438b670706058c0b282951295026604f81471b7a000c21d86d500e6391c28685fd0b5a1b7c62a87790dc22c0c29c8e8f02820434054813316ce142c0a58508804709d46de86dd0aaa25f42be8579148e19bc2fe8c550ef23a3c68186d90dd63614018815d0a32008a02fc4c909b9008e2fe802280071b7c0018caa808716b413e85fd00e6126402a8b03054235e437186e70e8e259462a8d77041a36143048085148e19cc1698ea70c8203ea00ec5ad0bfa0044502849915da2c0c08d82a105fe1b9c2ba824b0f8a05542ed40038dbe026400e8225002212645c880a9021a000c02f8603016a17fc02140b583e22b32021cad90c0636f436e8d8504ea01a405a80e300862fda05ac6031e661a4405a8d950d4e10242158de505a60d14284829702160dda02fc0310aba1242001c4b714e6366c2ff80030432017c52e8c630dba361430180e3837a01dc3b740038bfe12dc2ae8e8f09221de4001831508ce341c77e82168133006c00e80110dbe02a4576401f80222c3a00ec6df1926024400884b7017a051c24c801f0dbe015403a85cd087604cc272809f1b7a00c436a86e10ec2042404c8df1052e0a6414e81850326038c28d84b103561fac5788eeb0d5613d422d858f0cb205cc09580450dee2f7c08781a5182e065406086c503ea07e400e8593068a1ec41a386d682e713942da8a8d02cf17ac2854043852a328c0b18305129205144e0401f828e1b7c6cd80910a72010c5428aab18ea386c36a86e11be206cc0c28dd1021a14840b28e4503ae0334099801f1aa5010e36f805500ea173424c843b0bfe124c086809f1b7a00c436e86d5092236143708761021202646f88d9705320a740c2854308b61964021824d05aa10242068d5302ca05ec612414b89c21e0427f414780220482095c4b100aa1b843b080991be20a5c0c285f119fe2bc207bc60301ed049630180f71951048e099822881ef1a3c2418abc80871d8402a843b0a7e150c0cc82ef0256116a01bc27d024500460588037008e004422e8c92806f0044023845d01ee004422e8037008e02bc086807f00363a942ff8cab025a327201bc0a1002202bc36f845d172217fc03f801b1d4a01a4086845d092a01e402a8493006e32a428d81e3096206dc2d585b500861b8c6bb8147024a18c20a3c5c704f63272021cce3182d00de2ff8055092611740b68521092a17d4299864b09c22a3c0ea8ca88023004424c8043006e051c0a5803b0142) (q (ReplayFast.packedGroup 6 0x68c4a481e9139201c40608b8280db0554036407b82ca39140f984ef021d01b6011811d018a1b7c036807b02f61a4421786bf052233ec1ee407b852a17fc5898133126602644b681c103c207a4543894913920c5c06089c101ae01ec57c857b0c8a03a204cc1331266273c0c281990a8a064c4eb8bbb138a036c0f789c90dde0e2c1c2809881b704cc49989cf1292354c219831713a6036c4e0406d896a059429080cd153e17fc14a8b1300da25b40d181e9052a2c4c2ff89c9129229ec0388b13000617fc77e8c7f01830e841cd809993aa2a2c4e04071962617fc14a857f13a2398c2c6856d0dee169a036c1851c8a01f44e78543002e272a011c11d0dbe051c011401d8182054c2bf830514fa03741d381f703f20454089836d06d60074363402380460392032c26b0b0a16a202cc4a90a26055c02c8eb280bf16b415b4023818a017c01f81ed025609ac2d481ff0b0a148c0dc8071004601942fd8cb51e66022c4ac82c5059e258c191896680473a9424a8171066a0cdc01182b101d50196045813680bf03140f6812b007601e456c815f0e7a01940a8816d00da017c2bf8c8517ae0264607406d8c56163431486330ade039c0368127020d019624a803b00f201bc03284e50a12052c0f2801702e218442b885a280bf05b40dc807100bd051e0a3815584d600fc0998cd1002a00840a54147815e047459280af024a031401980830db21d740a38033015e049404186d90eba1b5425a813314b2142465084d709c239f46f984ff181e05947ab414f8dbe038a0a5c50b02961422077c43901de1dea0a6c575064904ee36183fb0d71039e284850b01ce133c09d414b899e001a0a3c0fb170d003600680a70a9237b209fc003164504ee2b78006826f3a8c03881b912d904ae139827b01f23282094c27d1649009e09489ee802f009c00b41298f46199c72b89ed068e34d44ee412584ee09f458c40398afe00e40688de705e20bd4387400f801e037208ec109196503462ff827701a104661508bd48213000c65740fd8d220f2c361405184fa17ec2d682a109560f641978d13014e2c0c6f68ea70bb608dc746805107e61eba07dca771be503de226845b09ae3cea077c6e9015503a6019827d17fe318a071c003194903860018cb8803b00e418280c1003a038206cc2b5129d032e4f889810a9627aa008c011192901ee0e780ca802f005c03d40d5824e290a067c4ed055d003603a800c81970d3408c40bf869a03f2055c075019d00b60168cd909522eca009c03f00261bc405e408f821a316a040c427086604cc724406380c6379203dc4d3000f001c27f4071803e17445bc40678b0e0ac42f9405f811625aa02cc7010dfe119c370813e8063127c0c8855d0a9900b624d849f176900a62278b4b16a5008e19a808e803f06440cb401d89b2136c3d24011992e000e56c8003003e00441328aa48023007c0718059003a00a46c186d50dc233dc14b849902ba01540178dc3031e08ec0e1805f003e2df40018265002200b46ea827302ba0af40268575004500b614b818504ca00b40c185211baa16243068693057a0134132803f05da35041138027004200c40a74023842a008c655402d84ca349415e82011276081c38887190e3a1f9c01687a3129500b649d8235057a0854153402980b2017c00e801f16fa000c1328bef050a058407480290daa2f043708df1036606145fb85270d1e18342d4802d17f1017e00f80e3000608c402c8003003e0a2400e8b7d04ca2f7c6c1813b0da901660018231003e00745be80ab1721010e6ba8d82803f007c0218129000609ac01f810f0319010e001801f0022068200fc0ef003d00de033859a805b15d410a401f803a000c016801f006e2a145f38aab008500de00f8059005a0074001827d00be09ac5ef844f1c061b543708df1030a04cc0878e44803f016402a802d000600fc00e849908ba00cc224803700e2070c135807b02b2007c2fc85bf01960e5203dc49908ba0074019803717b501c6086815d17b5016602c802d003a000c03880a914422d5450f844f02c604d45d24071805a016400e805f95f6043202cc02d003a000c24c84b708ba00cc0628037150a2d4450c8043889e058c0ae814b192100b6001801d00e6080424c843b04d600b4048805506ce010c5428be715522aac01780811b861b7436a86d9030a15543708cf700b204cc0878e45183e374406086c50472017c65f8e470a2a145c0308c91050a25f452385690c8206b2030c13300c2035202fc5730fd61aac0b34059852e0614048810d032232f407b851c808700b400e83670932010c13e80850daa3154370877919ee37c4304829700b2017c655406182f610840f9405f800615cc24c801d04fa021436a86e11be206141b3826b0266043c2728e4500be32a43fc8a5501f5017e27286e11be206143f586ab02e604ac022816680b30614086855d024a32aa016c00304d600fc00e8073093212dc21d814708ba017c542898717ce2aac03d8059015200bc038810d0102049c09b86d518aa1de40308db1197e3a3c7238cbd0a1a042406c81fd0362041c016406180b209ac01f80610c06377c77783770d4e0fe4360405f828e117402f8499003a051c22e8003021a2f7c5c8802f04fa021462a87790c12157403486d90dd61b746c285550bfe09ac01f807b00b2) (ReplayFast.packedGroup 6 0x6440018091096e011464f81db00b22f840648c188027038c04c4001801e038c03d80010026053c25b8045021a000c51f801d1d1e1de46bb803900c22eda01cc4b7147e379c5bf401d801e12dc000814f147e000c5da40138002038c0be4001801e038c03d8013006215740c884931d1e000c00580010ef21ddc3bf8d770e121d6c37087930e0a398404c814f011609dc00e4031896e036a00ec57f1e4e084c1088df308d20b0c01880bf03b9004e084800f802601a400784b101c604fc03c849503c616d400e81810a363674298401d896e053c06280d900d202640868079092a078c2da85ab0a3612c40db8d9d0bd602046eb852f0d0605442ff8003193e306413d8411030e171c28587b902222c12007c01301c604fc0338099001e007425b80c5000600e45c9826b021a039c2c780030bf22a4408d85750b4900e60018ea51b510076001800f1d4a1b7c0868e77197200740508baa803b1b7c0018abb0bf2039c08d858f0aea05e2007c00f029e03e413984950302028404c80030bf23cbc69084d70d06017c5238a7505fa2e12007c4b701ca031400185f90b5a00ec28d810d011236dc0078039174e2e145118a2516ae1044046805f0f6e1ee426b86eb0e16367c2fa801d16d100e601c82a1000617e424e849518fe29d420882fd1d52291c0c38683181a05b4299400f800617e42d6849d192231dc5ce8be90afe02343da87b30f6e1b84375870b14fa003c00581cb012d039e2fc849d054204643e387c50e521ba43be82d31bda073430440e5800617e424e849500761b7c0868089198a32e455d841101422eac15082fd1d52291c0c38683185205b469040e3816204fa070c4eb1e89004e36f84b7016e004a06dc045021903562e2849f0f7a15546b2877d1c8202140e384c08113022463b827b18fd02d62048425086202d2006c6e1001903462dc81ba815311ac28680fe814709cc6ec408d8502322a045c00318d5020e0b08bf08103125403c81e3036e16d42f585f480f712dc2fb802280cf000c65840618c06008a028c5fb0259011636f8012805301b40144013802628fc0418c928027020c04680af00f6020c0018b2d00f6004c001813309ca014404180450066019c6688ad700c204d40278be9030a113c04080a280cf05ec02885f718ee0a0c033407b8026020c5cf8b2f02f600cc0418aad00a201142fb813300f631e46688ad700c204d40278beb030a113c3798cc080f7262c03d4013802602a404180510bee022c0198003173a34b45364013815211740418b2d010603446968293002503466398e750db21d74099850b09ae37cc63240a98106325a03dc28300f5020e04180e3194e020e04180a9015e04fa054c0db010702a407080d901a2038406a826b000600fc066827d0066020c36a86e11ce6013c378401384d604cc0098575184e1882070cb9501a202bc65a8cad025203b206ac0d501bb038c65340d581aa02bc09f80d501b702bc59240d5818a014406a860301b50356028860301a9036e001803304fa020c06d86d90eba03ea06dca7914ea2e140368c8881ab296426b80af024a18842bf80d481b3000c5c940d784fa020c036c6dd00da1b5206acc85170e03b464640d18c060142066c2a11961028e51f80031739019e2bf807a80a302bc033809900a1019e36f802300a202a400180a3141e2ce45058a0d15de12d406a8123166e2d1413d80d106122c5c341803f00cd028e0288003194a12d413e803300a2008c2ff85390386028c24885610f3a1f7c52c84d70c4215d43d185a913a609ac14a40878b0e3642040c49f1b850146057805080cf1b0c09d86f7010101460288b2f096a1b7c65d8ca11a5a296456c84d717d6058c04387ff0aea0c9463c405180ce033425a8050819b1b7c59d8b490b5a17ec0998a5909ae0adc0668b1880a3008c0548ca104f2035c0998539038617ec2d680a300a21b7c5d68a5909ae0adc5c380cd99a209ac17940518b5a17ec13c80cd02a2021436e86d51b0a1f1437085dd16062b4c02840cd854217ec066816301b103362fd80cd02b6036c5818bfb1dfa30ba06dc2a10bf609e437186e71aee36143f883a105a5035e36f8cd51cea1b643ae8a5909ae37cc310814d191903364aa80cd125d019e01180a9096207c454c86a5035604e403340cd822e158a060cc430109008e01180108133000c64a408d81c2325a045c003165901ee0468e7480e3151449c406d9b0a1f143708050805309f470140238052008c0a740298dbe008c65340279cfa1b5471c402380da008c01480af00d217fc08e80c5004e01c42ae826b1d4a02bc24a806503fe148c0b881b9011626044e7818904f62d92038c0af16e1009e0368023005217fc08e80c50202157474780030ef235dc3ad8ad9004e27bc3ed8655170a288c5ab8f271be6136c26c85b10b5e1b4a036c11d018a008c01480af000617fc0368ea5020215740c8898116b2278c2088c9e80db02bc01d84950bfe04042ae8191130206e4290816d1d463ae41474029818a02f425a806d0046031436f811d02aa2c4c14a85ff00522b94575857f13a2296456c864f02922b82014c0331626020c36e8d850bfe0a544e78133126601c41158029129207840f7814512da27244e085450dde0e144eb8bbb138901c609984e50bfe2c4c14a8a9f02ca14840668efd00f6)))) (q (q (ReplayFast.packedGroup 6 0xe6004808c805f00245f24029888a001c6264019891a14b2004c0290012006436f803d01a601fc01780eb188200c613e80ec805f00ac01e8c4c805300f40048c468017001c6554009803200ac00480d3001600bc01886df005100c61508042805f002436f8caa80170024048800b0dbe1474021400b80121b7c65c40098032002c64a80190016015411d8c99001200962568dfc803302ec004400b80620a7414c8445000e002c5508d830db21b543b086e108720574004807504fa006425280550e8637c40c5818500721d7c6ad85770af6009432c80c6804b09f43b0815d005e015c0618cb7095a3bcc28d85530bee13d422d87c3009a009201cc01904fa1d0c2228007001632dc00c8039001101362d785b11c2900e626b84a104c61a0c2238ef30bee03a201ac26b094500c66c186d50dc233dc00cc445000e32c4005cd830daa1b84581802f152a2a4406b40098092002436f803d00d2057406e803100f500260158063001200f403440098dbe03740ae803d005e01fc21c8d830dba1b5436c86db1aca15543e2875d0e06013400580550b5a02ac01a80390032016402a80bf0ed21e743b287a90eda1d9c004804f00161bac21c80911b9e0994088805d0106037c30685a709b2136c223858f00a610f43d2405380aa014c25586e1031601d430b86150c3619cc2538595018a177c15280930dae04540ec40358b5a0a0c6ad857f1a2e02fc26d80350b921d9c33787e0809b360c36c875d09561b543b0803d00fe01340f640578dd61b2406f81fb022a0caa026c26f005e01ec30680611ba901260158062807b02dc011403180d62c0a016c5fb05a63adc586402b8dbe001a012c7ab1b1a1cdc33787a4800f180c003402381720112010c27d050631da003c529000d00560978508800f0094003801503e205d407984ed05f2083c03c4007800e021c03f8091017900560118007816e00b40438007012e00c40508e1b00aa1b543708dcd1be233dc04c8185052e047a003c087000e005406d82851cea1b5415e804d03e200ac03d4015804a001c15e804d004209b412f84e30962146c276817f019e3674107868b0b2e17c4399801480430094016876f019d0056154813100ad001e016802504de34bc010812f002a00f46ea85a7023615b42c6800709e2141a016c0b7005a0af4026802504ce07fc27184b10ae604bc0a1810f00b603d431a8b410d5617cc15582d7009100b6043802501ba0294019802d0286013c77e807f0112038c6e1402d8122129401640a584ce0a246364087810e02d40524049825e01241348d2f033e392205acdb700490296294800e810f14a401280a5001d00ae28d86e1062600aa03cc4b10eae1a943018a27034e021a03bc48f1b2500ae25880770d5a3bac672402580f2009401580dd01723112015c0b501ba12bc6d18ca5091a01fc06a851b19be2f7c015815d0182061475081c900fa305a06ac05517be08ec65440b581ba02cc5904079804a02ec06e40778c0e01da012c529011a009403c807f008a07b203cc02500f202dc034407980f6360c36a860704de015411d811d00ef1b846f881850962146c2ab80770bd2169a012c529004901de02a84a50dc21d846f88cf7030a0a5c03b40618b4e15d42c780f6804b02d4007802500c2125403c84b10a36048c79781b71b3a16d406a4025808a024403084b10a3636740128113144d035606a85ea816b02c40074089811202d2091c079092a078a002c281060a001208dc6251a4d0466246852102d6317c1eb83690f42348208bc48d0f0d044e2c5875681d72f24584802f01d504362fd85ad054212ac208827b00a228a475487250e4606440c78d770dc21e542e38d0f1a260204053857700a63b0c6d985948003000404d41098f2a0032044c187011104062938c2b1e1502062d68ef4801b12ac00640259996020200bc025002d03fe022819a80532afc55d802917e903ee30f837281d7298452f80d7189d02d600f80b48113064404440e78c1e3bca02fc5fb00bd03961508b1e800300044cc40e3800211b206dc001194103660008ad481ab000454c40c980022b4a062c0010abd02fe000845e816b000463040a18002333204cc00119a5025e0008c58811b00045f1408b80023352044c0011865020e0008a9680f70004656406980023122033c0011729018e0008cb480bb000454d40598002321201cc001198100c60008c80803b0004646400f80022c92001c1b90d8605bc5ac4001829e12dc51f80d90002000c048807f057a12dc00940038132003c026800100060994018814f016e043400e8e750daa3154370877900720a2465781911b5a3a3c730804f0bee0a5c66881ff186a107c0314039800602dc0868e750db61c0c65781910aba36b4027814319a204440ec8d390105007600e80008063003c132804d0002053c00e80310c0e07fc10540318006006473a86dd0aaa02dc08686db0e0613e4132803f0c1a37542d3806503fe03c42ba8cdb00ba25f42e480d503ce050c34184bb028202d4361401d80060a1426a8c9e801f0004048807f096e003c009c0450179003e000826f0026053c00780670c0e1b7c0d7401384de013400086df029e1e0c007820b00cd003e0018bfd18d5000600084b7029e28fc06c40018026000400780e300f604fc752803102123a3c3bf87050aba) (q (ReplayFast.packedGroup 5 0x2e058800a801b12b403b800b800e2c7c00580e7002a000600080b30019000600f8069001a00ec0118439095201d40c88021027a01242d6800101521b8a010c02b00c6036c006802101620042010c4110041008e006804701b9007e057800d801602ec011802b000e2ca40038b07017600342fd801f0a4201f400380e5012200ac15a848d032237fc37387c5014e009c07780070241009e29c802b0a8e14f44ec897513b6042c26180d109fd007e00380e5012200ac15a85390372007c4ba80910a7206e400f883f0952001c04d86e70dd21f1405585130a7a029c57f402184f617ec69181090e45000604884ab0001006e305847d007e09ac56c8065003603c401b83410676043c0838d61022e0ca200ec48f095a364a00dc60b0b4d00560038b26801b001c58f400b800e003a004c0851a0a1fc2003c0090176001a004cad90071001e004812f000e34b44a68009000e0054141800d0046002c0198c091876371401040159a5a04bc0b481a8801b09f4003c0070012002c0068e750daa1b84689804f020a34ba006c007001600342558009025e39d436a87610c16005428584f509ae356c3108575006a168c63b858f00aa116a006c007001600340088e7501da032406c806c801b09f400840078046003413e800b088a001c64d400d801600a4004800b00661114003801b001a33746e28efd186d00360058445000e00240068e750daa1b840168cc31912050c027801d1862061c017401d801200340058445000e00b46448143009e330c03f801d1cea1b543708027030a00be0668094805b002c03f8445000e0024006801d18e2002c73a86d50dc237c40c280331b8a00242228007183a009e09784ad02d2040200ec0ff0039006e73a86d50dc2111400387431bfe0334661400d801615fc004800b0c42135c73d4009801600245ed80330012006c018800c80371114003802e801b28f452080d680170024009800b00962f6c0058013091615d41ec800c801700245ef8c93003634bc027800d0016344c37186e718aa35dc6c287c5054212ac197827d0bf6386c3f88081046e3a9c1298eaf0059006e125800d065e324a009c6df01b90036015800d0dbe022a006c02b195600ac004804b17c9002e048800b00fe004a005c0b90952006c13e8027032239042aa8d850f8a00f400582a10bf60cbc1ec87f1001a020475386410daa08dc2b38e1b04a61c4c2c0400b8096002a01ec0090dbe2f7a013c02b0012009c5e48bcf03d6122a013c04b1889006e004801b178e012c627401b805600f4025801b197e144c01385ad1c02324436a8e1b15ae31d201ec00902ed006e004804b0035) (ReplayFast.packedGroup 4 0x277c51180fa803f133c27f8333067a1b0c07e8434800714ec0014017800216b46c4873708722eaa001c0b301723bcc2e6853f0a7a000c4b6897f1306005c6af8ad901fa366200ec8ed13d21cdc29f853b12f630fc4f34015891a131423c8ef3017202cc006800f0032135c0a88011001309f400440118002173404f805f00362b92007cef30b9a14ac020801b0a1601bc3b7400d891a14cc29786890d221a0c2e6800d001e004400a81c703a200745ac8e1713ca24d42a0850113c100764bc89310d6614044c1854112fd00564f186b316b202745f680ca8023000420881d3038a073c5758981126e33c40dc81030231003e0008ae304fa003c2d68daf16dd00363488955001a254c000801115c6104457540118b9a09f44a4801b0529003e00082310b5a29fc5ba400d8d662d640388956801717ec003c0ad171a00060058007001e00940008007164e002e059800b0022003428d80db03022f2c06e400b80160af405980450166004400a80470016025c02880a08023003400e80af002a0034005801f011e004406d8ea51e5e135c02f8058803f005400f80db002201a200fc00b002a17ec00684950302348458186830dc635dc05180f8802b00ac0318025001b02cc0064011821a002a006c0010239002e000800d00163262006c00d0022))) (q (ReplayFast.packedGroup 3 0x45c8401380022b9a008c00116b9003e0008bbc801b00045b8400b80022e2a004c007147e004a003c00100cd000e05d80090016000c0034009800202cc05c8ef30016001c5798b7b001a1a0c2d6827d001236340ae803316b613cc5d7400d8002123426284790a66054400c84d71de602cc579827d010a1b742aa8d0f0aea1fa45d78d5b064a2e22001c48d098a11e405980b91de60034007801909ae00540088001091a131423c80191de602e40598497001a05442e680730b5a09f404286dd0daa15543e28d0f0bba15d432087e9003a005c28785130a22000c4e7801f13d6151c58689f10bb20a7c6af856708a6) (q (ReplayFast.packedGroup 2 0x600a801f0002007400940018042001c0008023001d00060ae8e3d0daa3424010800709d200040118016800314840ae8e3d0dba1c340108007091a182c00d811701c2000c005873d000215fc00240238c16000a010c529000d007e0128006803b02cc00340198172001a000c0011751005e0008b6c802b) (ReplayFast.packedGroup 1 0x1202b456c86df0002006400640018002001c01080230021000600080bb000d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21644 : (runProg 6 (evenMask 217) (s21644,get4 s21644 0) p21644).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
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
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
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
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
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
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3950 := (m.poolC true [49] [4, 32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [19, 61] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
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
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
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
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5934 := (m.poolC false [46] [24, 58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 20] [58] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [58] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [58] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [58] 0 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6243 := (m.poolC false [12, 20] [58] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6297 := (m.poolC false [15, 20] [24] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 20] [58] 0 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [58] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6408 := (m.poolC false [20, 29] [58] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6413 := (m.poolC false [20, 34] [24] 0 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6415 := (m.poolC false [20, 34] [58] 0 0 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6443 := (m.poolC false [20, 54] [58] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 46] [58] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 54] [58] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h8 h21 h38 h46 h52 h54 h68 h72 h85 h99 h108 h110 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u116 (R u108 (R u68 Z1864 68) 108) 116)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u112 := (R u128 (R u110 (R u108 Z2473 108) 110) 128)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have good : Claims4 f s21644 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3886,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z883,Z6054,Z883,Z883⟩,⟨(R u91 Z1592 91),(R (R Z7294 u21 21) u85 85),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z4307,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u54 Z1113 54),Z6372,(R u54 Z1113 54),(R u54 Z1113 54)⟩,⟨(R u101 Z1899 101),Z7523,(R u101 Z1899 101),(R u101 Z1899 101)⟩,Z3155⟩,⟨⟨(R u27 Z531 27),Z4616,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1307,Z6922,Z1307,Z1307⟩,(R u108 Z2253 108),Z3470⟩,⟨⟨(R u110 Z717 110),(R Z5294 u112 112),(R u110 Z717 110),(R u110 Z717 110)⟩,⟨(R Z1499 u85 85),Z7083,(R Z1499 u85 85),(R Z1499 u85 85)⟩,(R Z2565 u52 52),Z3707⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4144,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z924,Z6132,Z924,Z924⟩,⟨Z1635,(R Z7334 u99 99),Z1635,Z1635⟩,(R u121 Z2930 121)⟩,⟨⟨(R u72 (R u68 Z380 68) 72),(R Z4384 u100 100),(R u72 (R u68 Z380 68) 72),(R u72 (R u68 Z380 68) 72)⟩,⟨Z1158,(R (R Z6441 u21 21) u85 85),Z1158,Z1158⟩,⟨(R u37 Z1969 37),(R (R Z7580 u21 21) u85 85),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u128 Z3240 128)⟩,⟨⟨(R u68 Z593 68),Z4692,(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R u27 Z1363 27),(R (R Z6961 u21 21) u85 85),(R u27 Z1363 27),(R u27 Z1363 27)⟩,(R u110 (R u101 Z2311 101) 110),Z3540⟩,⟨⟨Z751,Z5351,Z751,Z751⟩,⟨Z1516,Z7113,Z1516,Z1516⟩,(R u116 Z2686 116),Z3763⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4200,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u91 Z971 91),(R Z6199 u99 99),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z7411 u21 21) u85 85),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u1 Z411 1),Z4468,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1205,(R Z6536 u99 99),Z1205,Z1205⟩,⟨(R (R Z2035 u8 8) u38 38),(R Z7652 u99 99),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,(R u128 (R (R Z3315 u112 112) u124 124) 128)⟩,⟨⟨Z642,Z5077,Z642,Z642⟩,⟨(R u91 Z1390 91),(R Z7001 u99 99),(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2388,Z3593⟩,⟨⟨Z776,Z5439,Z776,Z776⟩,⟨Z1535,Z7178,Z1535,Z1535⟩,(R u54 Z2768 54),Z3820⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4258,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u116 (R u68 Z1025 68) 116),Z6311,(R u116 (R u68 Z1025 68) 116),(R u116 (R u68 Z1025 68) 116)⟩,⟨(R u37 Z1878 37),Z7463,(R u37 Z1878 37),(R u37 Z1878 37)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z484,Z4548,Z484,Z484⟩,⟨(R u72 Z1239 72),Z6884,(R u72 Z1239 72),(R u72 Z1239 72)⟩,(R u110 (R u108 Z2144 108) 110),Z3382⟩,⟨⟨Z685,Z5206,Z685,Z685⟩,⟨(R u91 Z1425 91),(R (R Z7055 u21 21) u85 85),(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R (R (R Z2458 u44 44) u46 46) u64 64),Z3642⟩,⟨⟨(R u72 Z805 72),Z5728,(R u72 Z805 72),(R u72 Z805 72)⟩,⟨(R u27 Z1554 27),(R (R (R Z7218 u21 21) u85 85) u99 99),(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2834,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4080,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z898,Z6064,Z898,Z898⟩,⟨Z1606,Z7308,Z1606,Z1606⟩,(R u128 Z2894 128)⟩,⟨⟨(R u72 Z285 72),Z4324,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1132,(R (R Z6406 u21 21) u85 85),Z1132,Z1132⟩,⟨(R u101 Z1904 101),(R Z7537 u99 99),(R u101 Z1904 101),(R u101 Z1904 101)⟩,(R u128 (R u110 Z3187 110) 128)⟩,⟨⟨(R u91 Z555 91),Z4644,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1330,Z6936,Z1330,Z1330⟩,(R (R (R u108 (R Z2274 u100 100) 108) u112 112) u124 124),Z3489⟩,⟨⟨Z728,Z5315,Z728,Z728⟩,⟨Z1503,Z7090,Z1503,Z1503⟩,(R u116 Z2582 116),Z3716⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4156,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z931,Z6140,Z931,Z931⟩,⟨Z1644,(R Z7353 u99 99),Z1644,Z1644⟩,(R u121 Z2936 121)⟩,⟨⟨(R u72 (R u68 Z384 68) 72),(R Z4412 u124 124),(R u72 (R u68 Z384 68) 72),(R u72 (R u68 Z384 68) 72)⟩,⟨Z1181,Z6455,Z1181,Z1181⟩,⟨(R u37 Z1973 37),(R (R Z7592 u21 21) u85 85),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u128 Z3247 128)⟩,⟨⟨(R u68 Z602 68),Z4716,(R u68 Z602 68),(R u68 Z602 68)⟩,⟨(R u27 Z1372 27),(R (R Z6969 u21 21) u85 85),(R u27 Z1372 27),(R u27 Z1372 27)⟩,(R u101 Z2322 101),Z3551⟩,⟨⟨Z759,Z5362,Z759,Z759⟩,⟨Z1522,Z7126,Z1522,Z1522⟩,(R (R u116 (R Z2699 u100 100) 116) u124 124),Z3784⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4216 u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z985,Z6226,Z985,Z985⟩,⟨(R Z1734 u38 38),(R (R Z7415 u21 21) u85 85),(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u65 Z437 65),(R Z4488 u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1212,Z6550,Z1212,Z1212⟩,⟨(R u57 Z2070 57),(R Z7700 u99 99),(R u57 Z2070 57),(R u57 Z2070 57)⟩,Z3321⟩,⟨⟨Z666,Z5098,Z666,Z666⟩,⟨(R u27 Z1395 27),Z7014,(R u27 Z1395 27),(R u27 Z1395 27)⟩,Z2398,Z3603⟩,⟨⟨Z783,Z5460,Z783,Z783⟩,⟨Z1539,Z7192,Z1539,Z1539⟩,(R u54 (R Z2778 u38 38) 54),Z3829⟩⟩,⟨⟨⟨(R u72 (R u68 Z178 68) 72),Z4269,(R u72 (R u68 Z178 68) 72),(R u72 (R u68 Z178 68) 72)⟩,⟨(R u68 Z1029 68),(R (R Z6350 u21 21) u85 85),(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R u37 Z1885 37),(R (R Z7491 u21 21) u85 85),(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z3105⟩,⟨⟨Z499,(R (R Z4564 u100 100) u112 112),Z499,Z499⟩,⟨(R u72 Z1246 72),Z6889,(R u72 Z1246 72),(R u72 Z1246 72)⟩,(R u110 (R u108 Z2154 108) 110),Z3390⟩,⟨⟨Z703,Z5214,Z703,Z703⟩,⟨Z1447,(R Z7059 u99 99),Z1447,Z1447⟩,(R u57 Z2497 57),Z3654⟩,⟨⟨(R u72 Z811 72),(R (R Z5770 u100 100) u112 112),(R u72 Z811 72),(R u72 Z811 72)⟩,⟨(R u27 Z1564 27),(R Z7229 u99 99),(R u27 Z1564 27),(R u27 Z1564 27)⟩,Z2843,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4096 u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z906,Z6094,Z906,Z906⟩,⟨Z1620,Z7318,Z1620,Z1620⟩,(R u57 Z2915 57)⟩,⟨⟨Z300,(R Z4344 u112 112),Z300,Z300⟩,⟨(R (R Z1144 u85 85) u118 118),(R (R (R Z6413 u21 21) u85 85) u99 99),(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨(R u110 (R u101 Z1936 101) 110),(R (R Z7567 u21 21) u85 85),(R u110 (R u101 Z1936 101) 110),(R u110 (R u101 Z1936 101) 110)⟩,(R u128 (R u110 Z3200 110) 128)⟩,⟨⟨Z565,(R Z4660 u112 112),Z565,Z565⟩,⟨Z1350,Z6947,Z1350,Z1350⟩,(R u37 Z2290 37),Z3508⟩,⟨⟨Z733,Z5327,Z733,Z733⟩,⟨Z1507,(R (R Z7097 u21 21) u85 85),Z1507,Z1507⟩,Z2613,Z3724⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4172,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z935,(R (R Z6182 u21 21) u85 85),Z935,Z935⟩,⟨(R u128 Z1650 128),(R Z7368 u99 99),(R u128 Z1650 128),(R u128 Z1650 128)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u72 (R u68 Z391 68) 72),(R Z4432 u100 100),(R u72 (R u68 Z391 68) 72),(R u72 (R u68 Z391 68) 72)⟩,⟨(R Z1195 u85 85),Z6485,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u101 Z1998 101),(R (R (R Z7603 u21 21) u85 85) u99 99),(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u128 Z3292 128)⟩,⟨⟨(R u108 Z607 108),Z4933,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u91 Z1380 91),Z6977,(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R (R u110 Z2378 110) u112 112),Z3569⟩,⟨⟨Z765,(R Z5378 u100 100),Z765,Z765⟩,⟨Z1526,Z7135,Z1526,Z1526⟩,(R u54 (R u37 Z2708 37) 54),Z3792⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4232,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R Z1012 u4 4) u52 52),Z6248,(R (R Z1012 u4 4) u52 52),(R (R Z1012 u4 4) u52 52)⟩,⟨(R Z1761 u100 100),(R Z7425 u99 99),(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R u121 Z2981 121)⟩,⟨⟨Z455,Z4508,Z455,Z455⟩,⟨(R Z1224 u8 8),Z6564,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u121 Z2100 121),(R Z7739 u99 99),(R u121 Z2100 121),(R u121 Z2100 121)⟩,Z3339⟩,⟨⟨Z671,(R Z5120 u112 112),Z671,Z671⟩,⟨(R u27 Z1399 27),Z7041,(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R Z2429 u112 112),Z3616⟩,⟨⟨Z790,Z5495,Z790,Z790⟩,⟨Z1543,(R (R Z7202 u21 21) u85 85),Z1543,Z1543⟩,Z2813,Z3837⟩⟩,⟨⟨⟨(R (R u68 Z191 68) u100 100),Z4280,(R (R u68 Z191 68) u100 100),(R (R u68 Z191 68) u100 100)⟩,⟨(R u116 (R u68 Z1035 68) 116),Z6362,(R u116 (R u68 Z1035 68) 116),(R u116 (R u68 Z1035 68) 116)⟩,⟨(R u101 Z1891 101),(R (R Z7499 u21 21) u85 85),(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u57 Z3112 57)⟩,⟨⟨Z507,(R (R Z4580 u100 100) u124 124),Z507,Z507⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6893,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,(R u108 Z2159 108),Z3437⟩,⟨⟨Z708,Z5221,Z708,Z708⟩,⟨Z1470,(R (R Z7069 u21 21) u85 85),Z1470,Z1470⟩,(R u121 Z2529 121),Z3663⟩,⟨⟨(R u72 Z820 72),(R Z5849 u112 112),(R u72 Z820 72),(R u72 Z820 72)⟩,⟨(R u27 Z1571 27),(R Z7239 u99 99),(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2855,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4116,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z914,Z6124,Z914,Z914⟩,⟨(R Z1630 u64 64),(R (R (R Z7323 u21 21) u85 85) u99 99),(R Z1630 u64 64),(R Z1630 u64 64)⟩,(R u57 Z2924 57)⟩,⟨⟨(R Z323 u8 8),Z4364,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1154,(R (R Z6418 u21 21) u85 85),Z1154,Z1154⟩,⟨(R u37 Z1959 37),(R (R Z7573 u21 21) u85 85),(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R Z3233 u64 64)⟩,⟨⟨(R Z588 u44 44),Z4676,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1355,Z6951,Z1355,Z1355⟩,(R Z2299 u46 46),Z3515⟩,⟨⟨Z742,Z5340,Z742,Z742⟩,⟨Z1511,(R (R Z7105 u21 21) u85 85),Z1511,Z1511⟩,(R u116 Z2627 116),Z3756⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4192,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u27 Z947 27),Z6194,(R u27 Z947 27),(R u27 Z947 27)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z7398 u21 21) u85 85),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u72 (R u68 Z397 68) 72),Z4452,(R u72 (R u68 Z397 68) 72),(R u72 (R u68 Z397 68) 72)⟩,⟨Z1199,Z6526,Z1199,Z1199⟩,⟨Z2016,(R Z7643 u99 99),Z2016,Z2016⟩,(R u128 (R (R Z3311 u112 112) u124 124) 128)⟩,⟨⟨Z618,Z5069,Z618,Z618⟩,⟨(R u91 Z1385 91),(R Z6992 u99 99),(R u91 Z1385 91),(R u91 Z1385 91)⟩,Z2382,Z3575⟩,⟨⟨Z772,Z5417,Z772,Z772⟩,⟨Z1530,Z7147,Z1530,Z1530⟩,(R (R Z2748 u85 85) u118 118),Z3814⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4244 u124 124),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1016,(R (R Z6298 u21 21) u85 85),Z1016,Z1016⟩,⟨Z1788,Z7445,Z1788,Z1788⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z475,(R Z4528 u112 112),Z475,Z475⟩,⟨(R u72 Z1233 72),(R Z6595 u99 99),(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨Z2126,(R Z7771 u99 99),Z2126,Z2126⟩,Z3375⟩,⟨⟨Z676,Z5193,Z676,Z676⟩,⟨(R u27 Z1404 27),Z7045,(R u27 Z1404 27),(R u27 Z1404 27)⟩,(R Z2433 u112 112),Z3632⟩,⟨⟨(R Z799 u8 8),(R Z5559 u112 112),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1548,Z7213,Z1548,Z1548⟩,Z2827,Z3854⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),(R Z4301 u124 124),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1109,(R Z6367 u99 99),Z1109,Z1109⟩,⟨(R u101 Z1895 101),Z7504,(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u121 Z3132 121)⟩,⟨⟨Z511,Z4600,Z511,Z511⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6906,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,(R Z2194 u44 44),Z3446⟩,⟨⟨(R u110 Z712 110),Z5264,(R u110 Z712 110),(R u110 Z712 110)⟩,⟨(R Z1494 u85 85),Z7074,(R Z1494 u85 85),(R Z1494 u85 85)⟩,(R u54 Z2548 54),Z3690⟩,⟨⟨(R u1 Z840 1),Z6046,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R u91 Z1585 91),Z7255,(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u54 Z2862 54),Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3950,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z887,Z6058,Z887,Z887⟩,⟨(R u91 Z1596 91),(R Z7298 u99 99),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u128 (R u116 Z2890 116) 128)⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z4308,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u54 Z1114 54),Z6394,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨(R u101 Z1901 101),Z7526,(R u101 Z1901 101),(R u101 Z1901 101)⟩,Z3158⟩,⟨⟨(R u91 Z544 91),Z4620,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1319,(R Z6923 u99 99),Z1319,Z1319⟩,(R (R (R u108 (R Z2270 u100 100) 108) u112 112) u124 124),Z3472⟩,⟨⟨Z718,Z5309,Z718,Z718⟩,⟨Z1500,Z7084,Z1500,Z1500⟩,(R u116 Z2570 116),Z3708⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4148,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z927,(R Z6133 u99 99),Z927,Z927⟩,⟨(R u128 Z1636 128),Z7341,(R u128 Z1636 128),(R u128 Z1636 128)⟩,(R u121 Z2931 121)⟩,⟨⟨(R u72 Z381 72),Z4388,(R u72 Z381 72),(R u72 Z381 72)⟩,⟨Z1167,(R (R Z6442 u21 21) u85 85),Z1167,Z1167⟩,⟨(R u37 Z1970 37),(R (R Z7583 u21 21) u85 85),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u128 Z3241 128)⟩,⟨⟨(R u108 Z595 108),(R Z4700 u124 124),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u27 Z1364 27),(R (R (R Z6962 u21 21) u85 85) u99 99),(R u27 Z1364 27),(R u27 Z1364 27)⟩,(R u101 Z2313 101),Z3545⟩,⟨⟨Z753,Z5352,Z753,Z753⟩,⟨Z1518,Z7116,Z1518,Z1518⟩,(R (R u116 (R Z2694 u100 100) 116) u124 124),Z3764⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4204,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u91 Z977 91),Z6201,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z7412 u21 21) u85 85),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R u57 Z2952 57)⟩,⟨⟨(R u1 Z415 1),Z4472,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1206,Z6538,Z1206,Z1206⟩,⟨(R u72 Z2047 72),(R Z7658 u99 99),(R u72 Z2047 72),(R u72 Z2047 72)⟩,(R u128 (R (R Z3316 u112 112) u124 124) 128)⟩,⟨⟨Z643,Z5086,Z643,Z643⟩,⟨(R u91 Z1392 91),(R Z7004 u99 99),(R u91 Z1392 91),(R u91 Z1392 91)⟩,Z2389,Z3596⟩,⟨⟨Z777,Z5441,Z777,Z777⟩,⟨Z1536,Z7180,Z1536,Z1536⟩,(R u54 Z2771 54),Z3823⟩⟩,⟨⟨⟨(R u72 (R u68 Z172 68) 72),Z4260,(R u72 (R u68 Z172 68) 72),(R u72 (R u68 Z172 68) 72)⟩,⟨Z1026,Z6312,Z1026,Z1026⟩,⟨(R u37 Z1879 37),Z7466,(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R (R (R Z3073 u44 44) u52 52) u64 64)⟩,⟨⟨Z485,Z4552,Z485,Z485⟩,⟨(R u72 Z1241 72),Z6886,(R u72 Z1241 72),(R u72 Z1241 72)⟩,(R u108 Z2147 108),Z3384⟩,⟨⟨Z688,Z5208,Z688,Z688⟩,⟨(R u91 Z1426 91),Z7056,(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R (R Z2460 u44 44) u64 64),Z3645⟩,⟨⟨Z806,(R Z5734 u112 112),Z806,Z806⟩,⟨(R u27 Z1558 27),(R (R Z7219 u21 21) u85 85),(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2839,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4084 u100 100),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z899,(R Z6065 u99 99),Z899,Z899⟩,⟨Z1608,Z7310,Z1608,Z1608⟩,(R u128 (R u116 Z2902 116) 128)⟩,⟨⟨(R u72 Z287 72),Z4328,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1135,(R (R Z6408 u21 21) u85 85),Z1135,Z1135⟩,⟨(R u101 Z1932 101),Z7541,(R u101 Z1932 101),(R u101 Z1932 101)⟩,(R u128 Z3188 128)⟩,⟨⟨(R u91 Z557 91),Z4648,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1331,(R Z6937 u99 99),Z1331,Z1331⟩,(R (R (R u108 (R Z2275 u100 100) 108) u112 112) u124 124),Z3491⟩,⟨⟨Z729,Z5316,Z729,Z729⟩,⟨Z1504,Z7093,Z1504,Z1504⟩,(R u116 Z2583 116),Z3718⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4160,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z932,Z6152,Z932,Z932⟩,⟨(R u128 Z1645 128),Z7354,(R u128 Z1645 128),(R u128 Z1645 128)⟩,(R u121 Z2939 121)⟩,⟨⟨(R u72 (R u68 Z385 68) 72),Z4416,(R u72 (R u68 Z385 68) 72),(R u72 (R u68 Z385 68) 72)⟩,⟨Z1183,Z6456,Z1183,Z1183⟩,⟨(R u37 Z1974 37),(R (R Z7595 u21 21) u85 85),(R u37 Z1974 37),(R u37 Z1974 37)⟩,Z3251⟩,⟨⟨(R u108 Z604 108),(R Z4724 u124 124),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u27 Z1377 27),Z6972,(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u110 Z2374 110),Z3564⟩,⟨⟨Z760,(R Z5370 u124 124),Z760,Z760⟩,⟨Z1523,(R Z7128 u99 99),Z1523,Z1523⟩,Z2700,Z3786⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4220,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z989,Z6238,Z989,Z989⟩,⟨(R Z1735 u38 38),(R (R Z7418 u21 21) u85 85),(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u121 Z2978 121)⟩,⟨⟨(R u65 Z441 65),Z4492,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1214,Z6551,Z1214,Z1214⟩,⟨(R u57 Z2076 57),(R Z7703 u99 99),(R u57 Z2076 57),(R u57 Z2076 57)⟩,Z3322⟩,⟨⟨Z668,(R Z5099 u124 124),Z668,Z668⟩,⟨(R u27 Z1396 27),Z7037,(R u27 Z1396 27),(R u27 Z1396 27)⟩,Z2401,Z3613⟩,⟨⟨Z784,Z5484,Z784,Z784⟩,⟨Z1540,(R Z7193 u99 99),Z1540,Z1540⟩,(R u54 (R Z2779 u38 38) 54),Z3830⟩⟩,⟨⟨⟨(R u72 (R u68 Z179 68) 72),Z4271,(R u72 (R u68 Z179 68) 72),(R u72 (R u68 Z179 68) 72)⟩,⟨(R u116 (R u68 Z1031 68) 116),Z6354,(R u116 (R u68 Z1031 68) 116),(R u116 (R u68 Z1031 68) 116)⟩,⟨(R (R u37 Z1888 37) u38 38),(R (R (R Z7492 u21 21) u85 85) u99 99),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,(R u57 Z3106 57)⟩,⟨⟨Z501,(R Z4572 u100 100),Z501,Z501⟩,⟨(R u72 Z1247 72),Z6890,(R u72 Z1247 72),(R u72 Z1247 72)⟩,(R u110 (R u108 Z2155 108) 110),Z3415⟩,⟨⟨(R u110 Z704 110),Z5216,(R u110 Z704 110),(R u110 Z704 110)⟩,⟨Z1450,Z7060,Z1450,Z1450⟩,Z2511,Z3656⟩,⟨⟨(R u72 Z814 72),(R Z5819 u112 112),(R u72 Z814 72),(R u72 Z814 72)⟩,⟨(R u27 Z1565 27),Z7230,(R u27 Z1565 27),(R u27 Z1565 27)⟩,Z2850,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4100,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z908,Z6114,Z908,Z908⟩,⟨Z1623,(R (R Z7320 u21 21) u85 85),Z1623,Z1623⟩,(R u57 Z2917 57)⟩,⟨⟨Z317,Z4348,Z317,Z317⟩,⟨(R (R Z1145 u85 85) u118 118),(R (R (R Z6414 u21 21) u85 85) u99 99),(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R u101 Z1938 101),(R (R Z7568 u21 21) u85 85),(R u101 Z1938 101),(R u101 Z1938 101)⟩,(R u110 Z3203 110)⟩,⟨⟨Z566,(R (R Z4664 u112 112) u124 124),Z566,Z566⟩,⟨Z1351,Z6948,Z1351,Z1351⟩,(R u37 Z2291 37),Z3509⟩,⟨⟨Z734,Z5328,Z734,Z734⟩,⟨Z1508,(R (R (R Z7098 u21 21) u85 85) u99 99),Z1508,Z1508⟩,(R Z2616 u52 52),Z3735⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4176,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z936,(R (R Z6184 u21 21) u85 85),Z936,Z936⟩,⟨(R u128 Z1651 128),Z7372,(R u128 Z1651 128),(R u128 Z1651 128)⟩,(R u121 Z2943 121)⟩,⟨⟨(R u72 (R u68 Z392 68) 72),Z4436,(R u72 (R u68 Z392 68) 72),(R u72 (R u68 Z392 68) 72)⟩,⟨(R Z1196 u85 85),Z6488,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u101 Z1999 101),(R (R Z7607 u21 21) u85 85),(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u128 Z3294 128)⟩,⟨⟨(R u108 (R u68 Z609 68) 108),Z4962,(R u108 (R u68 Z609 68) 108),(R u108 (R u68 Z609 68) 108)⟩,⟨(R u91 Z1381 91),Z6980,(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R (R u110 Z2379 110) u112 112),Z3570⟩,⟨⟨Z768,(R Z5401 u112 112),Z768,Z768⟩,⟨Z1527,(R Z7137 u99 99),Z1527,Z1527⟩,(R u37 Z2714 37),Z3810⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4236,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1013 u4 4) u52 52),Z6250,(R (R Z1013 u4 4) u52 52),(R (R Z1013 u4 4) u52 52)⟩,⟨Z1773,Z7432,Z1773,Z1773⟩,(R u121 Z2982 121)⟩,⟨⟨Z459,Z4512,Z459,Z459⟩,⟨(R Z1225 u8 8),(R Z6569 u99 99),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u121 Z2106 121),Z7743,(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z3341⟩,⟨⟨Z672,Z5144,Z672,Z672⟩,⟨(R u27 Z1400 27),Z7042,(R u27 Z1400 27),(R u27 Z1400 27)⟩,(R Z2430 u112 112),Z3618⟩,⟨⟨Z793,(R Z5503 u124 124),Z793,Z793⟩,⟨Z1544,Z7205,Z1544,Z1544⟩,Z2815,Z3839⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R Z4288 u112 112),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1095,Z6364,Z1095,Z1095⟩,⟨(R u101 Z1892 101),Z7501,(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u57 Z3117 57)⟩,⟨⟨Z508,(R Z4584 u100 100),Z508,Z508⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6896,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,(R u110 Z2161 110),Z3439⟩,⟨⟨Z709,Z5224,Z709,Z709⟩,⟨(R Z1473 u21 21),Z7070,(R Z1473 u21 21),(R Z1473 u21 21)⟩,Z2537,Z3668⟩,⟨⟨(R Z826 u112 112),Z5934,(R Z826 u112 112),(R Z826 u112 112)⟩,⟨(R u27 Z1572 27),Z7246,(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z2856,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4128,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z918,Z6126,Z918,Z918⟩,⟨(R Z1631 u64 64),(R (R Z7324 u21 21) u85 85),(R Z1631 u64 64),(R Z1631 u64 64)⟩,(R u57 Z2925 57)⟩,⟨⟨(R Z324 u8 8),Z4368,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1155,(R (R Z6419 u21 21) u85 85),Z1155,Z1155⟩,⟨(R u37 Z1960 37),(R (R Z7576 u21 21) u85 85),(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R Z3234 u64 64)⟩,⟨⟨(R (R Z589 u4 4) u44 44),Z4680,(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,⟨Z1356,Z6954,Z1356,Z1356⟩,(R u110 (R u101 Z2304 101) 110),Z3531⟩,⟨⟨Z745,Z5341,Z745,Z745⟩,⟨Z1512,Z7108,Z1512,Z1512⟩,(R Z2646 u99 99),Z3759⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4194,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u27 Z953 27),Z6196,(R u27 Z953 27),(R u27 Z953 27)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z7399,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u72 (R u68 Z398 68) 72),Z4456,(R u72 (R u68 Z398 68) 72),(R u72 (R u68 Z398 68) 72)⟩,⟨(R Z1200 u85 85),(R Z6533 u99 99),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2028,Z7644,Z2028,Z2028⟩,(R u128 (R Z3312 u124 124) 128)⟩,⟨⟨Z621,Z5073,Z621,Z621⟩,⟨(R u91 Z1387 91),Z6993,(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2383,Z3577⟩,⟨⟨Z773,Z5418,Z773,Z773⟩,⟨Z1531,Z7150,Z1531,Z1531⟩,(R u54 Z2754 54),Z3816⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4248,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1018 68),(R (R Z6299 u21 21) u85 85),(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨Z1791,(R Z7453 u99 99),Z1791,Z1791⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z478,Z4532,Z478,Z478⟩,⟨(R u72 Z1235 72),Z6610,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨Z2137,(R Z7774 u99 99),Z2137,Z2137⟩,Z3376⟩,⟨⟨Z679,Z5194,Z679,Z679⟩,⟨(R u91 Z1421 91),Z7048,(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2434,Z3633⟩,⟨⟨(R Z801 u8 8),(R Z5568 u112 112),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1549,(R (R Z7215 u21 21) u85 85),Z1549,Z1549⟩,Z2829,Z3858⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),(R Z4303 u124 124),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u54 Z1110 54),Z6369,(R u54 Z1110 54),(R u54 Z1110 54)⟩,⟨(R u101 Z1896 101),Z7507,(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u121 Z3138 121)⟩,⟨⟨(R u27 Z518 27),Z4604,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6907,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,(R u108 Z2197 108),Z3460⟩,⟨⟨(R u110 Z713 110),(R Z5273 u100 100),(R u110 Z713 110),(R u110 Z713 110)⟩,⟨(R Z1495 u85 85),Z7077,(R Z1495 u85 85),(R Z1495 u85 85)⟩,(R u54 Z2558 54),Z3691⟩,⟨⟨(R Z852 u21 21),Z6048,(R Z852 u21 21),(R Z852 u21 21)⟩,⟨(R u91 Z1586 91),(R Z7257 u99 99),(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u54 Z2863 54),Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4056,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z894,Z6061,Z894,Z894⟩,⟨(R u91 Z1597 91),Z7299,(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u116 Z2891 116)⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z4312,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u54 Z1115 54),(R (R Z6402 u21 21) u85 85),(R u54 Z1115 54),(R u54 Z1115 54)⟩,⟨(R u101 Z1902 101),(R Z7531 u99 99),(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R u54 Z3167 54)⟩,⟨⟨(R u91 Z548 91),(R Z4624 u112 112),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1324,Z6924,Z1324,Z1324⟩,(R (R u108 (R Z2271 u100 100) 108) u112 112),Z3475⟩,⟨⟨Z724,Z5313,Z724,Z724⟩,⟨Z1501,(R Z7086 u99 99),Z1501,Z1501⟩,(R u116 Z2571 116),Z3713⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4150 u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z929,(R Z6135 u99 99),Z929,Z929⟩,⟨(R u128 Z1641 128),Z7343,(R u128 Z1641 128),(R u128 Z1641 128)⟩,(R u121 Z2933 121)⟩,⟨⟨(R u72 Z382 72),(R Z4396 u112 112),(R u72 Z382 72),(R u72 Z382 72)⟩,⟨Z1168,(R (R Z6443 u21 21) u85 85),Z1168,Z1168⟩,⟨(R u37 Z1971 37),(R (R (R Z7588 u21 21) u85 85) u99 99),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u128 Z3245 128)⟩,⟨⟨(R u108 Z598 108),Z4704,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u27 Z1365 27),(R (R Z6963 u21 21) u85 85),(R u27 Z1365 27),(R u27 Z1365 27)⟩,(R u101 Z2316 101),Z3546⟩,⟨⟨Z754,(R Z5360 u124 124),Z754,Z754⟩,⟨Z1519,Z7118,Z1519,Z1519⟩,(R (R u116 (R Z2697 u100 100) 116) u124 124),Z3769⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4208,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u91 Z980 91),Z6202,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1712,(R (R Z7413 u21 21) u85 85),Z1712,Z1712⟩,(R u57 Z2953 57)⟩,⟨⟨(R u1 Z424 1),(R Z4476 u100 100),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1208,Z6540,Z1208,Z1208⟩,⟨(R (R Z2058 u100 100) u112 112),(R Z7688 u99 99),(R (R Z2058 u100 100) u112 112),(R (R Z2058 u100 100) u112 112)⟩,Z3317⟩,⟨⟨Z647,Z5089,Z647,Z647⟩,⟨(R u91 Z1393 91),(R Z7007 u99 99),(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2392,Z3599⟩,⟨⟨Z780,Z5450,Z780,Z780⟩,⟨Z1537,(R (R Z7189 u21 21) u85 85),Z1537,Z1537⟩,(R u54 (R Z2776 u38 38) 54),Z3824⟩⟩,⟨⟨⟨(R u72 (R u68 Z173 68) 72),Z4264,(R u72 (R u68 Z173 68) 72),(R u72 (R u68 Z173 68) 72)⟩,⟨(R u68 Z1027 68),Z6318,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R u37 Z1880 37),(R (R Z7489 u21 21) u85 85),(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R (R Z3076 u44 44) u52 52)⟩,⟨⟨Z488,(R Z4556 u100 100),Z488,Z488⟩,⟨(R u72 Z1243 72),Z6887,(R u72 Z1243 72),(R u72 Z1243 72)⟩,(R u110 Z2148 110),Z3385⟩,⟨⟨(R u110 Z701 110),Z5209,(R u110 Z701 110),(R u110 Z701 110)⟩,⟨(R u91 Z1428 91),Z7057,(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R (R (R Z2461 u44 44) u46 46) u64 64),Z3652⟩,⟨⟨(R u72 Z808 72),Z5749,(R u72 Z808 72),(R u72 Z808 72)⟩,⟨(R u27 Z1559 27),(R (R Z7225 u21 21) u85 85),(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2840,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4088,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z901,(R Z6066 u99 99),Z901,Z901⟩,⟨Z1617,(R Z7311 u99 99),Z1617,Z1617⟩,(R u128 (R u116 Z2903 116) 128)⟩,⟨⟨Z293,(R Z4332 u100 100),Z293,Z293⟩,⟨Z1138,(R (R Z6410 u21 21) u85 85),Z1138,Z1138⟩,⟨(R u110 (R u101 Z1933 101) 110),Z7544,(R u110 (R u101 Z1933 101) 110),(R u110 (R u101 Z1933 101) 110)⟩,(R u128 (R u110 Z3196 110) 128)⟩,⟨⟨(R u91 Z558 91),(R Z4652 u112 112),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1344,Z6938,Z1344,Z1344⟩,Z2276,Z3495⟩,⟨⟨Z731,Z5323,Z731,Z731⟩,⟨Z1505,(R (R Z7095 u21 21) u85 85),Z1505,Z1505⟩,(R Z2592 u118 118),Z3719⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4164 u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z933,Z6170,Z933,Z933⟩,⟨(R u128 Z1647 128),Z7360,(R u128 Z1647 128),(R u128 Z1647 128)⟩,(R u121 Z2940 121)⟩,⟨⟨(R u72 (R u68 Z386 68) 72),Z4424,(R u72 (R u68 Z386 68) 72),(R u72 (R u68 Z386 68) 72)⟩,⟨Z1193,Z6464,Z1193,Z1193⟩,⟨(R u101 Z1986 101),(R (R (R Z7597 u21 21) u85 85) u99 99),(R u101 Z1986 101),(R u101 Z1986 101)⟩,Z3257⟩,⟨⟨(R u68 Z605 68),(R Z4728 u124 124),(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u91 Z1378 91),(R Z6973 u99 99),(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R (R u110 Z2376 110) u112 112),Z3566⟩,⟨⟨Z761,Z5371,Z761,Z761⟩,⟨Z1524,Z7129,Z1524,Z1524⟩,(R u54 (R u37 Z2703 37) 54),Z3787⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4224,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1000,(R (R Z6242 u21 21) u85 85),Z1000,Z1000⟩,⟨(R Z1737 u38 38),(R (R Z7421 u21 21) u85 85),(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u65 Z443 65),Z4500,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1216,Z6552,Z1216,Z1216⟩,⟨(R u57 Z2083 57),(R Z7733 u99 99),(R u57 Z2083 57),(R u57 Z2083 57)⟩,Z3327⟩,⟨⟨Z669,Z5100,Z669,Z669⟩,⟨(R u27 Z1397 27),Z7039,(R u27 Z1397 27),(R u27 Z1397 27)⟩,Z2404,Z3614⟩,⟨⟨Z787,Z5487,Z787,Z787⟩,⟨Z1541,Z7194,Z1541,Z1541⟩,Z2806,Z3833⟩⟩,⟨⟨⟨(R u68 Z181 68),Z4272,(R u68 Z181 68),(R u68 Z181 68)⟩,⟨(R u116 Z1033 116),Z6356,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u101 Z1889 101),(R (R Z7493 u21 21) u85 85),(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u57 Z3110 57)⟩,⟨⟨Z504,(R Z4575 u100 100),Z504,Z504⟩,⟨Z1249,Z6891,Z1249,Z1249⟩,(R u110 (R u108 Z2156 108) 110),Z3432⟩,⟨⟨(R u110 Z706 110),Z5218,(R u110 Z706 110),(R u110 Z706 110)⟩,⟨Z1457,Z7066,Z1457,Z1457⟩,(R u121 Z2516 121),Z3660⟩,⟨⟨Z815,(R Z5839 u112 112),Z815,Z815⟩,⟨(R u27 Z1566 27),Z7236,(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2853,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4108,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z909,(R (R Z6118 u21 21) u85 85),Z909,Z909⟩,⟨(R Z1628 u64 64),(R (R Z7321 u21 21) u85 85),(R Z1628 u64 64),(R Z1628 u64 64)⟩,(R u57 Z2919 57)⟩,⟨⟨(R Z321 u8 8),Z4356,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R Z1147 u118 118),(R (R (R Z6415 u21 21) u85 85) u99 99),(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u110 (R u101 Z1940 101) 110),(R (R (R Z7569 u21 21) u85 85) u99 99),(R u110 (R u101 Z1940 101) 110),(R u110 (R u101 Z1940 101) 110)⟩,Z3211⟩,⟨⟨Z577,(R Z4668 u112 112),Z577,Z577⟩,⟨Z1353,Z6949,Z1353,Z1353⟩,(R u37 Z2294 37),Z3510⟩,⟨⟨Z735,Z5329,Z735,Z735⟩,⟨Z1509,(R (R Z7099 u21 21) u85 85),Z1509,Z1509⟩,(R Z2618 u52 52),Z3739⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4180 u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u27 Z941 27),Z6186,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1653,Z7375,Z1653,Z1653⟩,(R u121 Z2945 121)⟩,⟨⟨(R u72 Z394 72),(R Z4444 u112 112),(R u72 Z394 72),(R u72 Z394 72)⟩,⟨(R Z1197 u85 85),Z6494,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u101 Z2000 101),(R (R Z7610 u21 21) u85 85),(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u128 Z3299 128)⟩,⟨⟨(R u108 Z610 108),Z5008,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u91 Z1383 91),Z6982,(R u91 Z1383 91),(R u91 Z1383 91)⟩,(R u110 Z2380 110),Z3572⟩,⟨⟨Z770,(R Z5415 u124 124),Z770,Z770⟩,⟨Z1528,(R Z7140 u99 99),Z1528,Z1528⟩,(R u101 Z2738 101),Z3811⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4238,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z1014 u4 4) u52 52),Z6254,(R (R Z1014 u4 4) u52 52),(R (R Z1014 u4 4) u52 52)⟩,⟨Z1786,(R Z7435 u99 99),Z1786,Z1786⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z466,(R Z4516 u100 100),Z466,Z466⟩,⟨(R Z1227 u8 8),(R Z6571 u99 99),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2112,Z7746,Z2112,Z2112⟩,Z3372⟩,⟨⟨Z673,(R Z5174 u112 112),Z673,Z673⟩,⟨(R u27 Z1401 27),Z7043,(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R Z2431 u112 112),Z3619⟩,⟨⟨Z796,Z5504,Z796,Z796⟩,⟨Z1545,(R Z7206 u99 99),Z1545,Z1545⟩,Z2824,Z3840⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z4292,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1107,(R Z6365 u99 99),Z1107,Z1107⟩,⟨(R u101 Z1893 101),Z7502,(R u101 Z1893 101),(R u101 Z1893 101)⟩,(R u57 Z3118 57)⟩,⟨⟨Z509,(R Z4588 u100 100),Z509,Z509⟩,⟨(R u57 (R u27 Z1269 27) 57),Z6899,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,Z2170,Z3441⟩,⟨⟨(R u110 Z710 110),(R Z5228 u112 112),(R u110 Z710 110),(R u110 Z710 110)⟩,⟨Z1476,Z7072,Z1476,Z1476⟩,Z2541,Z3670⟩,⟨⟨Z830,Z6030,Z830,Z830⟩,⟨(R u91 Z1580 91),(R Z7248 u99 99),(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2857,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4136,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z920,Z6129,Z920,Z920⟩,⟨(R Z1632 u64 64),(R (R Z7330 u21 21) u85 85),(R Z1632 u64 64),(R Z1632 u64 64)⟩,(R u57 Z2926 57)⟩,⟨⟨(R u72 Z334 72),Z4372,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1156,(R (R Z6420 u21 21) u85 85),Z1156,Z1156⟩,⟨(R u37 Z1961 37),(R (R Z7578 u21 21) u85 85),(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R Z3236 u64 64)⟩,⟨⟨(R (R Z590 u4 4) u44 44),(R Z4684 u124 124),(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,⟨Z1357,Z6957,Z1357,Z1357⟩,(R u110 (R u101 Z2307 101) 110),Z3536⟩,⟨⟨Z747,(R Z5349 u124 124),Z747,Z747⟩,⟨Z1513,(R Z7109 u99 99),Z1513,Z1513⟩,(R u116 Z2674 116),Z3760⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4196,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u27 Z954 27),(R Z6197 u99 99),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z7400,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,(R u57 Z2949 57)⟩,⟨⟨(R u72 Z403 72),(R Z4460 u124 124),(R u72 Z403 72),(R u72 Z403 72)⟩,⟨Z1201,(R Z6534 u99 99),Z1201,Z1201⟩,⟨(R (R Z2033 u8 8) u38 38),Z7647,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,(R u128 (R (R Z3313 u112 112) u124 124) 128)⟩,⟨⟨Z628,Z5075,Z628,Z628⟩,⟨(R u91 Z1388 91),Z6996,(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2385,Z3579⟩,⟨⟨Z774,Z5427,Z774,Z774⟩,⟨Z1532,Z7165,Z1532,Z1532⟩,(R u54 Z2764 54),Z3817⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4252,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u116 Z1019 116),(R (R Z6300 u21 21) u85 85),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1819,(R Z7456 u99 99),Z1819,Z1819⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z480,Z4540,Z480,Z480⟩,⟨(R u72 Z1237 72),Z6612,(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨(R (R Z2138 u44 44) u46 46),(R Z7789 u99 99),(R (R Z2138 u44 44) u46 46),(R (R Z2138 u44 44) u46 46)⟩,Z3378⟩,⟨⟨Z682,Z5197,Z682,Z682⟩,⟨(R u91 Z1422 91),Z7051,(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2444,Z3635⟩,⟨⟨(R Z802 u8 8),(R Z5634 u112 112),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1550,(R (R Z7216 u21 21) u85 85),Z1550,Z1550⟩,Z2830,Z3859⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),(R Z4304 u124 124),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u54 Z1111 54),Z6370,(R u54 Z1111 54),(R u54 Z1111 54)⟩,⟨(R u101 Z1897 101),Z7510,(R u101 Z1897 101),(R u101 Z1897 101)⟩,(R u121 Z3144 121)⟩,⟨⟨(R u27 Z522 27),Z4608,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z6908 u99 99),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,(R u108 Z2203 108),Z3463⟩,⟨⟨(R u110 Z715 110),(R Z5285 u112 112),(R u110 Z715 110),(R u110 Z715 110)⟩,⟨Z1496,Z7080,Z1496,Z1496⟩,(R u54 Z2559 54),Z3694⟩,⟨⟨(R u65 Z859 65),(R (R Z6050 u21 21) u85 85),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u91 Z1590 91),Z7267,(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2869,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4072,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z896,Z6062,Z896,Z896⟩,⟨(R u91 Z1598 91),(R (R Z7307 u21 21) u85 85),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u116 Z2892 116)⟩,⟨⟨(R Z272 u38 38),Z4320,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1116 u21 21),(R (R Z6404 u21 21) u85 85),(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R u101 Z1903 101),(R Z7534 u99 99),(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R (R Z3181 u46 46) u64 64)⟩,⟨⟨(R u91 Z554 91),Z4628,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1329,(R (R Z6933 u21 21) u85 85),Z1329,Z1329⟩,(R (R u108 (R Z2273 u100 100) 108) u124 124),Z3483⟩,⟨⟨Z726,Z5314,Z726,Z726⟩,⟨Z1502,Z7087,Z1502,Z1502⟩,(R u116 Z2581 116),Z3715⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4152 u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z930,Z6138,Z930,Z930⟩,⟨(R u128 Z1642 128),(R Z7344 u99 99),(R u128 Z1642 128),(R u128 Z1642 128)⟩,(R u121 Z2934 121)⟩,⟨⟨(R u72 Z383 72),Z4400,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R Z1170 u21 21),Z6454,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u37 Z1972 37),(R (R Z7589 u21 21) u85 85),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u128 Z3246 128)⟩,⟨⟨(R u108 (R u68 Z600 68) 108),(R Z4712 u124 124),(R u108 (R u68 Z600 68) 108),(R u108 (R u68 Z600 68) 108)⟩,⟨(R u27 Z1371 27),(R (R Z6966 u21 21) u85 85),(R u27 Z1371 27),(R u27 Z1371 27)⟩,(R u101 Z2317 101),Z3550⟩,⟨⟨Z757,Z5361,Z757,Z757⟩,⟨Z1521,(R Z7119 u99 99),Z1521,Z1521⟩,(R (R u116 (R Z2698 u100 100) 116) u124 124),Z3776⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4212,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u91 Z982 91),Z6203,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1726,(R (R (R Z7414 u21 21) u85 85) u99 99),Z1726,Z1726⟩,(R u57 Z2955 57)⟩,⟨⟨(R u65 Z434 65),Z4480,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1210,Z6549,Z1210,Z1210⟩,⟨(R u57 Z2067 57),Z7695,(R u57 Z2067 57),(R u57 Z2067 57)⟩,Z3319⟩,⟨⟨Z665,Z5090,Z665,Z665⟩,⟨Z1394,Z7011,Z1394,Z1394⟩,Z2394,Z3602⟩,⟨⟨Z781,Z5452,Z781,Z781⟩,⟨Z1538,Z7190,Z1538,Z1538⟩,(R u54 (R Z2777 u38 38) 54),Z3825⟩⟩,⟨⟨⟨(R u68 Z175 68),Z4268,(R u68 Z175 68),(R u68 Z175 68)⟩,⟨(R u116 Z1028 116),Z6332,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u37 Z1881 37),(R (R Z7490 u21 21) u85 85),(R u37 Z1881 37),(R u37 Z1881 37)⟩,(R (R (R Z3077 u44 44) u52 52) u64 64)⟩,⟨⟨Z497,(R Z4560 u100 100),Z497,Z497⟩,⟨(R u72 Z1244 72),(R (R Z6888 u21 21) u85 85),(R u72 Z1244 72),(R u72 Z1244 72)⟩,(R u110 Z2150 110),Z3388⟩,⟨⟨Z702,Z5211,Z702,Z702⟩,⟨(R Z1446 u124 124),Z7058,(R Z1446 u124 124),(R Z1446 u124 124)⟩,(R u57 Z2490 57),Z3653⟩,⟨⟨Z809,(R Z5764 u100 100),Z809,Z809⟩,⟨(R u27 Z1560 27),Z7228,(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2841,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4092,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z905,(R Z6068 u99 99),Z905,Z905⟩,⟨Z1618,Z7312,Z1618,Z1618⟩,(R u116 Z2904 116)⟩,⟨⟨Z298,Z4336,Z298,Z298⟩,⟨(R (R Z1143 u85 85) u118 118),(R (R Z6412 u21 21) u85 85),(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨(R u101 Z1935 101),Z7559,(R u101 Z1935 101),(R u101 Z1935 101)⟩,(R u128 Z3197 128)⟩,⟨⟨Z560,(R Z4656 u112 112),Z560,Z560⟩,⟨Z1347,(R (R Z6946 u21 21) u85 85),Z1347,Z1347⟩,(R u37 Z2287 37),Z3496⟩,⟨⟨Z732,Z5326,Z732,Z732⟩,⟨Z1506,(R (R Z7096 u21 21) u85 85),Z1506,Z1506⟩,Z2594,Z3721⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4168,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z934,Z6178,Z934,Z934⟩,⟨(R u128 Z1648 128),(R Z7362 u99 99),(R u128 Z1648 128),(R u128 Z1648 128)⟩,(R u121 Z2941 121)⟩,⟨⟨(R u72 (R u68 Z390 68) 72),Z4428,(R u72 (R u68 Z390 68) 72),(R u72 (R u68 Z390 68) 72)⟩,⟨Z1194,Z6476,Z1194,Z1194⟩,⟨(R u101 Z1987 101),(R (R (R Z7600 u21 21) u85 85) u99 99),(R u101 Z1987 101),(R u101 Z1987 101)⟩,Z3263⟩,⟨⟨(R u108 (R u68 Z606 68) 108),Z4917,(R u108 (R u68 Z606 68) 108),(R u108 (R u68 Z606 68) 108)⟩,⟨(R u91 Z1379 91),Z6974,(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R (R u110 Z2377 110) u112 112),Z3568⟩,⟨⟨Z764,Z5372,Z764,Z764⟩,⟨Z1525,Z7132,Z1525,Z1525⟩,(R u54 (R u37 Z2706 37) 54),Z3789⟩⟩,⟨⟨⟨Z88,(R Z4228 u112 112),Z88,Z88⟩,⟨(R Z1011 u52 52),(R (R Z6243 u21 21) u85 85),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R Z1760 u100 100),Z7424,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u121 Z2980 121)⟩,⟨⟨(R u65 Z450 65),(R Z4504 u124 124),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1219,Z6562,Z1219,Z1219⟩,⟨(R u121 Z2093 121),(R Z7736 u99 99),(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z3337⟩,⟨⟨Z670,Z5111,Z670,Z670⟩,⟨(R u27 Z1398 27),(R (R Z7040 u21 21) u85 85),(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2427,Z3615⟩,⟨⟨Z789,(R Z5490 u112 112),Z789,Z789⟩,⟨Z1542,Z7200,Z1542,Z1542⟩,Z2811,Z3835⟩⟩,⟨⟨⟨(R u72 (R u68 Z184 68) 72),(R Z4276 u100 100),(R u72 (R u68 Z184 68) 72),(R u72 (R u68 Z184 68) 72)⟩,⟨(R u116 (R u68 Z1034 68) 116),Z6358,(R u116 (R u68 Z1034 68) 116),(R u116 (R u68 Z1034 68) 116)⟩,⟨(R u101 Z1890 101),(R (R Z7496 u21 21) u85 85),(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u57 Z3111 57)⟩,⟨⟨Z506,(R Z4576 u100 100),Z506,Z506⟩,⟨Z1254,(R Z6892 u99 99),Z1254,Z1254⟩,(R u108 Z2158 108),Z3434⟩,⟨⟨(R u110 Z707 110),(R Z5219 u124 124),(R u110 Z707 110),(R u110 Z707 110)⟩,⟨(R Z1469 u21 21),Z7068,(R Z1469 u21 21),(R Z1469 u21 21)⟩,(R u121 Z2523 121),Z3661⟩,⟨⟨(R u72 Z817 72),(R (R Z5847 u112 112) u124 124),(R u72 Z817 72),(R u72 Z817 72)⟩,⟨(R u27 Z1570 27),Z7238,(R u27 Z1570 27),(R u27 Z1570 27)⟩,Z2854,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4112 u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z911,(R (R Z6119 u21 21) u85 85),Z911,Z911⟩,⟨(R Z1629 u64 64),(R (R Z7322 u21 21) u85 85),(R Z1629 u64 64),(R Z1629 u64 64)⟩,(R u57 Z2923 57)⟩,⟨⟨(R Z322 u8 8),(R Z4360 u124 124),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1148,(R (R Z6417 u21 21) u85 85),Z1148,Z1148⟩,⟨Z1958,(R (R Z7570 u21 21) u85 85),Z1958,Z1958⟩,(R Z3232 u64 64)⟩,⟨⟨(R (R Z587 u4 4) u44 44),(R Z4672 u112 112),(R (R Z587 u4 4) u44 44),(R (R Z587 u4 4) u44 44)⟩,⟨Z1354,(R Z6950 u99 99),Z1354,Z1354⟩,(R u37 Z2296 37),Z3512⟩,⟨⟨Z739,Z5338,Z739,Z739⟩,⟨Z1510,(R (R Z7102 u21 21) u85 85),Z1510,Z1510⟩,(R u116 Z2621 116),Z3750⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4184,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u27 Z945 27),Z6190,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1659,Z7390,Z1659,Z1659⟩,Z2946⟩,⟨⟨(R u72 (R u68 Z396 68) 72),Z4448,(R u72 (R u68 Z396 68) 72),(R u72 (R u68 Z396 68) 72)⟩,⟨(R Z1198 u85 85),Z6496,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2011,(R (R Z7625 u21 21) u85 85),Z2011,Z2011⟩,(R u128 Z3305 128)⟩,⟨⟨(R u108 (R u68 Z611 68) 108),(R Z5038 u112 112),(R u108 (R u68 Z611 68) 108),(R u108 (R u68 Z611 68) 108)⟩,⟨(R u91 Z1384 91),(R Z6983 u99 99),(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R (R u110 Z2381 110) u112 112),Z3574⟩,⟨⟨Z771,(R Z5416 u124 124),Z771,Z771⟩,⟨Z1529,(R Z7143 u99 99),Z1529,Z1529⟩,(R u101 Z2740 101),Z3813⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4240,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R Z1015 u4 4) u52 52),(R (R Z6297 u21 21) u85 85),(R (R Z1015 u4 4) u52 52),(R (R Z1015 u4 4) u52 52)⟩,⟨Z1787,(R Z7444 u99 99),Z1787,Z1787⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z471,Z4520,Z471,Z471⟩,⟨(R u72 Z1230 72),(R Z6593 u99 99),(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨Z2117,Z7761,Z2117,Z2117⟩,Z3373⟩,⟨⟨Z674,Z5189,Z674,Z674⟩,⟨(R u27 Z1403 27),(R Z7044 u99 99),(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R Z2432 u112 112),Z3620⟩,⟨⟨(R Z798 u8 8),Z5505,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1546,Z7207,Z1546,Z1546⟩,Z2826,Z3841⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z4300,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u54 Z1108 54),(R Z6366 u99 99),(R u54 Z1108 54),(R u54 Z1108 54)⟩,⟨(R u101 Z1894 101),(R Z7503 u99 99),(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u57 Z3124 57)⟩,⟨⟨Z510,(R Z4596 u112 112),Z510,Z510⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z6904 u21 21) u85 85),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,(R Z2193 u44 44),Z3443⟩,⟨⟨Z711,Z5231,Z711,Z711⟩,⟨Z1483,(R Z7073 u99 99),Z1483,Z1483⟩,(R u54 Z2547 54),Z3689⟩,⟨⟨(R u1 Z833 1),Z6034,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R u91 Z1584 91),Z7252,(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2859,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4140,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z922,Z6130,Z922,Z922⟩,⟨Z1634,Z7333,Z1634,Z1634⟩,(R u57 Z2929 57)⟩,⟨⟨Z352,Z4376,Z352,Z352⟩,⟨Z1157,(R (R Z6430 u21 21) u85 85),Z1157,Z1157⟩,⟨(R u37 Z1962 37),(R (R (R Z7579 u21 21) u85 85) u99 99),(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u128 Z3239 128)⟩,⟨⟨(R (R Z591 u4 4) u44 44),Z4688,(R (R Z591 u4 4) u44 44),(R (R Z591 u4 4) u44 44)⟩,⟨Z1358,(R (R Z6959 u21 21) u85 85),Z1358,Z1358⟩,(R u110 (R u101 Z2310 101) 110),Z3539⟩,⟨⟨Z748,Z5350,Z748,Z748⟩,⟨Z1515,Z7110,Z1515,Z1515⟩,(R u116 Z2680 116),Z3762⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4199,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u91 Z967 91),(R Z6198 u99 99),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z7402 u99 99),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,(R u57 Z2950 57)⟩,⟨⟨Z406,Z4464,Z406,Z406⟩,⟨Z1203,(R Z6535 u99 99),Z1203,Z1203⟩,⟨(R (R Z2034 u8 8) u38 38),Z7650,(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,(R u128 (R Z3314 u112 112) 128)⟩,⟨⟨Z640,Z5076,Z640,Z640⟩,⟨(R u91 Z1389 91),Z6999,(R u91 Z1389 91),(R u91 Z1389 91)⟩,Z2386,Z3589⟩,⟨⟨Z775,Z5431,Z775,Z775⟩,⟨Z1534,(R (R Z7175 u21 21) u85 85),Z1534,Z1534⟩,(R u54 Z2766 54),Z3818⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4256,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u116 Z1022 116),Z6309,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R (R (R Z1843 u4 4) u44 44) u52 52),(R Z7459 u99 99),(R (R (R Z1843 u4 4) u44 44) u52 52),(R (R (R Z1843 u4 4) u44 44) u52 52)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z481,(R Z4544 u124 124),Z481,Z481⟩,⟨Z1238,Z6684,Z1238,Z1238⟩,⟨(R (R Z2140 u44 44) u46 46),Z7810,(R (R Z2140 u44 44) u46 46),(R (R Z2140 u44 44) u46 46)⟩,Z3380⟩,⟨⟨Z683,Z5204,Z683,Z683⟩,⟨(R u91 Z1423 91),Z7054,(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R (R (R Z2456 u44 44) u46 46) u64 64),Z3641⟩,⟨⟨(R Z803 u8 8),(R Z5689 u112 112),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1553,(R (R Z7217 u21 21) u85 85),Z1553,Z1553⟩,Z2832,Z3860⟩⟩,⟨⟨⟨Z247,Z4305,Z247,Z247⟩,⟨Z1112,Z6371,Z1112,Z1112⟩,⟨(R u101 Z1898 101),(R Z7513 u99 99),(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u121 Z3149 121)⟩,⟨⟨(R u27 Z529 27),(R Z4612 u124 124),(R u27 Z529 27),(R u27 Z529 27)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6920,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,(R Z2222 u99 99),Z3469⟩,⟨⟨(R u110 Z716 110),Z5288,(R u110 Z716 110),(R u110 Z716 110)⟩,⟨(R Z1498 u85 85),(R (R Z7082 u21 21) u85 85),(R Z1498 u85 85),(R Z1498 u85 85)⟩,(R u54 Z2560 54),Z3696⟩,⟨⟨(R u65 Z866 65),(R (R Z6052 u21 21) u85 85),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1591 91),Z7270,(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u54 Z2875 54),Z3884⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21644 ok21644)
