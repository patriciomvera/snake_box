import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s38605 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141303956250817) (lf 8560280126788628873242) (lf 57349)) (node (lf 53330676293663) (lf 131954483036212) (lf 53330676293663) (lf 53330676293663)) (node (lf 12819325087) (lf 1080969475765305396) (lf 12819325087) (lf 12819325087)) (node (lf 61029942616135) (lf 8559982879317617229832) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 81605370723245044522893318) (lf 3506485) (lf 990888681219424304) (lf 81605370723245044522893318)) (node (lf 128104447402121) (lf 864774701003046936) (lf 128104447402121) (lf 128104447402121)) (node (lf 1695939) (lf 1153057303420731400) (lf 1695939) (lf 1695939)) (node (lf 139104396091565) (lf 693631313126834188) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 2080563207) (lf 3162479) (lf 1071978764487606342) (lf 2080563207)) (node (lf 106114751783085) (lf 1080949682676662296) (lf 106114751783085) (lf 106114751783085)) (node (lf 12618104419007622332438) (lf 882793492458659872) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2056371) (lf 693632412638461966) (lf 2056371) (lf 2056371))) (node (node (lf 6241361947) (lf 878296495806578716) (lf 6241361947) (lf 6241361947)) (node (lf 4362543129) (lf 9150593952646429409308) (lf 4362543129) (lf 4362543129)) (node (lf 140202833862871) (lf 1466448) (lf 140202833862871) (lf 140202833862871)) (node (lf 8658067565) (lf 107762072190996) (lf 8658067565) (lf 8658067565)))) (node (node (node (lf 4630618117) (lf 3195149) (lf 8117450185926272122912) (lf 4630618117)) (node (lf 123708011454623) (lf 1008913531800387648) (lf 123708011454623) (lf 123708011454623)) (node (lf 141300197744801) (lf 9298167925027583557696) (lf 141300197744801) (lf 141300197744801)) (node (lf 8121032807) (lf 8781532959386884407304) (lf 8121032807) (lf 8121032807))) (node (node (lf 88520417976457) (lf 3227973) (lf 13153910852) (lf 88520417976457)) (node (lf 1417261) (lf 837756401773658142) (lf 1417261) (lf 1417261)) (node (lf 6376005711) (lf 990890333708189708) (lf 6376005711) (lf 6376005711)) (node (lf 132507192090855) (lf 96766418878476) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 31338296188949) (lf 3187075) (lf 1153042459476590672) (lf 31338296188949)) (node (lf 132504104607889) (lf 9150296715071022415900) (lf 132504104607889) (lf 132504104607889)) (node (lf 14832853147) (lf 98418102501424) (lf 14832853147) (lf 14832853147)) (node (lf 16712114405) (lf 8707655914397899292686) (lf 16712114405) (lf 16712114405))) (node (node (lf 121506572230797) (lf 878300893987373086) (lf 121506572230797) (lf 121506572230797)) (node (lf 4228341787) (lf 7895981169550786134046) (lf 4228341787) (lf 4228341787)) (node (lf 53332690051105) (lf 130849266335795) (lf 53332690051105) (lf 53332690051105)) (node (lf 1153060609204256988) (lf 1062930883168305172) (lf 1153060609204256988) (lf 1153060609204256988)))) (node (node (node (lf 9740061028098481635332) (lf 3424537) (lf 1044923081460154400) (lf 9740061028098481635332)) (node (lf 12148121769) (lf 1026938375871692886) (lf 12148121769) (lf 12148121769)) (node (lf 1859779) (lf 9372081019704308629600) (lf 1859779) (lf 1859779)) (node (lf 136905372803241) (lf 120955406614536) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 10403111059) (lf 3473749) (lf 127556503011396) (lf 10403111059)) (node (lf 26941189316623) (lf 131953073455150) (lf 26941189316623) (lf 26941189316623)) (node (lf 102157552558725185994768402) (lf 12013649934) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 9372026984762097385646) (lf 1062926485121712140) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 828750302635278484) (lf 107212585435160) (lf 127558247841886) (lf 828750302635278484)) (node (lf 11363716797751741530132) (lf 1080958479038251036) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 12839492372788973043740) (lf 1044942877702815812) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 2023655) (lf 990869989521752078) (lf 2023655) (lf 2023655))) (node (node (lf 52229017165839) (lf 1008913530189774888) (lf 52229017165839) (lf 52229017165839)) (node (lf 8389091357) (lf 1080990365681238056) (lf 8389091357) (lf 8389091357)) (node (lf 1153045214564941984) (lf 15972810803) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 9445881518900173848766) (lf 7231916395095520575514) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 1206988891270258698) (lf 3375401) (lf 8707908125872637149216) (lf 1206988891270258698)) (node (lf 15503581351) (lf 1144039662764933220) (lf 15503581351) (lf 15503581351)) (node (lf 7047094343) (lf 1112485874110955528) (lf 7047094343) (lf 7047094343)) (node (lf 16846282987) (lf 8559928838321111941132) (lf 16846282987) (lf 16846282987))) (node (node (lf 99516339626131) (lf 3539297) (lf 129749620490310) (lf 99516339626131)) (node (lf 12819226767) (lf 1144031962760986710) (lf 12819226767) (lf 12819226767)) (node (lf 12544308438262509764628) (lf 1044933529773604884) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 1153054011597586608) (lf 8560280119092047478796) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 120409073901723) (lf 16107724944) (lf 120409073901723) (lf 120409073901723)) (node (lf 1564851) (lf 7896071240443822080028) (lf 1564851) (lf 1564851)) (node (lf 9298167940976811344028) (lf 120958292295750) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 2056315) (lf 8781713106670514438158) (lf 2056315) (lf 2056315))) (node (node (lf 122608365609119) (lf 1144021519279570988) (lf 122608365609119) (lf 122608365609119)) (node (lf 1564735) (lf 9371909854331165917228) (lf 1564735) (lf 1564735)) (node (lf 128108474425541) (lf 630578719320277000) (lf 128108474425541) (lf 128108474425541)) (node (lf 141304359002353) (lf 1062934181703106586) (lf 141304359002353) (lf 141304359002353))))) (node (node (node (node (lf 90119) (lf 9482770506747171700928) (lf 8560289133987883630618) (lf 90119)) (node (lf 10625756950164884652056) (lf 878307492936286266) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 17114325151) (lf 9298167918430513791028) (lf 17114325151) (lf 17114325151)) (node (lf 131407277777123) (lf 8707583853505326350344) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 113811198713999) (lf 3506487) (lf 120958090969136) (lf 113811198713999)) (node (lf 12416524425) (lf 711654512695427100) (lf 12416524425) (lf 12416524425)) (node (lf 1925315) (lf 806229005090111500) (lf 1925315) (lf 1925315)) (node (lf 8855504637150434525356) (lf 8559982881516640485388) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10268893319) (lf 3342703) (lf 1153051255569743942) (lf 10268893319)) (node (lf 132503030849705) (lf 7822284261949826400280) (lf 132503030849705) (lf 132503030849705)) (node (lf 135254360342678) (lf 87966299349024) (lf 135254360342678) (lf 135254360342678)) (node (lf 9224480056518695862450) (lf 8559982882616152113166) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 2214830093) (lf 954870333855924252) (lf 2214830093) (lf 2214830093)) (node (lf 8120639513) (lf 9150611967044938924060) (lf 8120639513) (lf 8120639513)) (node (lf 140202699612319) (lf 120958292295760) (lf 140202699612319) (lf 140202699612319)) (node (lf 141304224768237) (lf 8781532965983954173972) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 4764803079) (lf 3326221) (lf 8781532972581023940640) (lf 4764803079)) (node (lf 106113677893777) (lf 1116999922857476160) (lf 106113677893777) (lf 106113677893777)) (node (lf 869299194036617376) (lf 1135039060378615872) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 66527500738601) (lf 999873890375745544) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 720655664502898824) (lf 3162443) (lf 1062957271447289924) (lf 720655664502898824)) (node (lf 7315234829) (lf 131951999713310) (lf 7315234829) (lf 7315234829)) (node (lf 7449731143) (lf 1044933529236733964) (lf 7449731143) (lf 7449731143)) (node (lf 132507192058063) (lf 882782497476739084) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10330428896601853558792) (lf 3359103) (lf 1153043558988234832) (lf 10330428896601853558792)) (node (lf 8855301943827497287824) (lf 7084306414808068325404) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 14698569883) (lf 1112511165563125808) (lf 14698569883) (lf 14698569883)) (node (lf 16980549845) (lf 8117450176030667472910) (lf 16980549845) (lf 16980549845))) (node (node (lf 121506572181645) (lf 1008913529518686238) (lf 121506572181645) (lf 121506572181645)) (node (lf 16845889723) (lf 1080959578684112926) (lf 16845889723) (lf 16845889723)) (node (lf 70925010313297) (lf 140746078945331) (lf 70925010313297) (lf 70925010313297)) (node (lf 115457138711704186634616894) (lf 122055723565076) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 92919001391241) (lf 3162395) (lf 120957017227296) (lf 92919001391241)) (node (lf 12081004712) (lf 1144031966183538774) (lf 12081004712) (lf 12081004712)) (node (lf 11953940565910645915652) (lf 1117024664419237990) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1117020816129425576) (lf 140746616209416) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 29139004497941) (lf 3490139) (lf 8191345268403510935620) (lf 29139004497941)) (node (lf 61026184060943) (lf 954865385248292922) (lf 61026184060943) (lf 61026184060943)) (node (lf 14698602707) (lf 1112518859862933518) (lf 14698602707) (lf 14698602707)) (node (lf 132507192107185) (lf 990868890010124300) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1269787) (lf 107213927612460) (lf 129757942218856) (lf 1269787)) (node (lf 1098979476296319124) (lf 1080959578549895196) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 139103053766869) (lf 1112519962998456388) (lf 139103053766869) (lf 139103053766869)) (node (lf 113643749955258445950943288) (lf 1071934784022380558) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 86440483642843358226989070) (lf 1116999921246863400) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 4362444829) (lf 7084360466799689891884) (lf 4362444829) (lf 4362444829)) (node (lf 15504023779) (lf 1044956071842349148) (lf 15504023779) (lf 15504023779)) (node (lf 70927023841377) (lf 882790194058133530) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 112711552868493) (lf 3359023) (lf 8117450194722365145136) (lf 112711552868493)) (node (lf 26940786663433) (lf 1144040762276560998) (lf 26940786663433) (lf 26940786663433)) (node (lf 5436383241) (lf 74774777217032) (lf 5436383241) (lf 5436383241)) (node (lf 1941613) (lf 5903624713299868942348) (lf 1941613) (lf 1941613))) (node (node (lf 117110136316053) (lf 3457381) (lf 14898937926) (lf 117110136316053)) (node (lf 131404458745999) (lf 1144037460319125600) (lf 131404458745999) (lf 131404458745999)) (node (lf 134705007206597) (lf 1112496870435356698) (lf 134705007206597) (lf 134705007206597)) (node (lf 811091) (lf 8707863078881247084556) (lf 811091) (lf 811091))) (node (node (lf 981886983818403986) (lf 878287699444989976) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1564823) (lf 9371810766343270563868) (lf 1564823) (lf 1564823)) (node (lf 1826911) (lf 127555362160710) (lf 1826911) (lf 1826911)) (node (lf 8523833435) (lf 84672327663636) (lf 8523833435) (lf 8523833435))) (node (node (lf 122606218043535) (lf 1008913530592428078) (lf 122606218043535) (lf 122606218043535)) (node (lf 8523358271) (lf 9371954890327439704108) (lf 8523358271) (lf 8523358271)) (node (lf 134706081112293) (lf 8559919828922833928200) (lf 134706081112293) (lf 134706081112293)) (node (lf 141304358969569) (lf 990876586591518746) (lf 141304358969569) (lf 141304358969569))))) (node (node (node (node (lf 77978150488493595035746308) (lf 9482761497348356702400) (lf 792721500716531744) (lf 77978150488493595035746308)) (node (lf 88521357631641) (lf 1026927929907249210) (lf 88521357631641) (lf 88521357631641)) (node (lf 4362543137) (lf 1080969476167958586) (lf 4362543137) (lf 4362543137)) (node (lf 9076870068535266394278) (lf 8191147077034557440008) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 927837191354318991) (lf 3440955) (lf 130853695766576) (lf 927837191354318991)) (node (lf 8560118009301034123400) (lf 954848892573876252) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 15906480325) (lf 882803942651101196) (lf 15906480325) (lf 15906480325)) (node (lf 1957999) (lf 7231844329804901122060) (lf 1957999) (lf 1957999))) (node (node (lf 10671546503) (lf 3252619) (lf 15570108496) (lf 10671546503)) (node (lf 106114751766697) (lf 6641539521041959993372) (lf 106114751766697) (lf 106114751766697)) (node (lf 6241869851) (lf 12013797408) (lf 6241869851) (lf 6241869851)) (node (lf 8121131093) (lf 87970459942926) (lf 8121131093) (lf 8121131093))) (node (node (lf 51129237020685) (lf 1035935127148740636) (lf 51129237020685) (lf 51129237020685)) (node (lf 16711622837) (lf 9150620974244193681436) (lf 16711622837) (lf 16711622837)) (node (lf 8265145767599913156766) (lf 122053777408080) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 141304224719069) (lf 999880487445512212) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 9597689991) (lf 3293455) (lf 999887084515278880) (lf 9597689991)) (node (lf 123705863905425) (lf 1008922877850550356) (lf 123705863905425) (lf 123705863905425)) (node (lf 9445602264933327044768) (lf 9372081002112122585152) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 136904835916005) (lf 1152996279988043784) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 792721505079361672) (lf 3342667) (lf 990899676335702084) (lf 792721505079361672)) (node (lf 1417357) (lf 837761899331797032) (lf 1417357) (lf 1417357)) (node (lf 7449731087) (lf 806225706689396750) (lf 7449731087) (lf 7449731087)) (node (lf 132507191861423) (lf 8560172032700990390284) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 84122774184073) (lf 3473791) (lf 1071986461069115472) (lf 84122774184073)) (node (lf 483379) (lf 1080956280014962716) (lf 483379) (lf 483379)) (node (lf 68725718605909) (lf 13153894451) (lf 68725718605909) (lf 68725718605909)) (node (lf 16443416757) (lf 9530032142) (lf 16443416757) (lf 16443416757))) (node (node (lf 990879889489084556) (lf 1116999920575774750) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 4362559533) (lf 1080969474288910366) (lf 4362559533) (lf 4362559533)) (node (lf 12987084341976450695200) (lf 14765416540) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 141304358985951) (lf 8707854076080038838292) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 92369178402950) (lf 3359007) (lf 130852622024736) (lf 92369178402950)) (node (lf 15302295724) (lf 131956429316192) (lf 15302295724) (lf 15302295724)) (node (lf 125358554259650) (lf 9372081032898448162936) (lf 125358554259650) (lf 125358554259650)) (node (lf 7449976939) (lf 8781695088973470040072) (lf 7449976939) (lf 7449976939))) (node (node (lf 83417800140907063963435012) (lf 3293533) (lf 8707863109667572662340) (lf 83417800140907063963435012)) (node (lf 11879702695) (lf 1135009370343440442) (lf 11879702695) (lf 11879702695)) (node (lf 1744981) (lf 882803943187972116) (lf 1744981) (lf 1744981)) (node (lf 141303419347177) (lf 1071933684510752780) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 85232590831888008332066826) (lf 107215269789760) (lf 140753327095916) (lf 85232590831888008332066826)) (node (lf 516135) (lf 1080962877084827676) (lf 516135) (lf 516135)) (node (lf 139103322218709) (lf 12013142086) (lf 139103322218709) (lf 139103322218709)) (node (lf 141303956283625) (lf 127552879132686) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 88521357615255) (lf 878304193461829676) (lf 88521357615255) (lf 88521357615255)) (node (lf 8389042221) (lf 8265006130714777223212) (lf 8389042221) (lf 8389042221)) (node (lf 59930430971973) (lf 1044957171353976926) (lf 59930430971973) (lf 59930430971973)) (node (lf 70927023611969) (lf 8560172040397571784730) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 918828892453732493) (lf 3211569) (lf 8781532981377116962864) (lf 918828892453732493)) (node (lf 10920940896786848227366) (lf 138554572824700) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 876623) (lf 12013600776) (lf 876623) (lf 876623)) (node (lf 1639378441399517284) (lf 666609716033650700) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 7822230220957885309074) (lf 3457383) (lf 17180917830) (lf 7822230220957885309074)) (node (lf 35737416622125) (lf 1135033559599251558) (lf 35737416622125) (lf 35737416622125)) (node (lf 1098999269653364932) (lf 12013748250) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2056437) (lf 8781713105571002810380) (lf 2056437) (lf 2056437))) (node (node (lf 18143888236557) (lf 878304192119652376) (lf 18143888236557) (lf 18143888236557)) (node (lf 2023575) (lf 9150539909450900865052) (lf 2023575) (lf 2023575)) (node (lf 69825498701911) (lf 129750358917190) (lf 69825498701911) (lf 69825498701911)) (node (lf 16980598971) (lf 720657309608706068) (lf 16980598971) (lf 16980598971))) (node (node (lf 8191210140627843104918) (lf 1135014320159031342) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4228243487) (lf 1135039059036438572) (lf 4228243487) (lf 4228243487)) (node (lf 16443580645) (lf 78074452492296) (lf 16443580645) (lf 16443580645)) (node (lf 141304358772929) (lf 1071941381092147226) (lf 141304358772929) (lf 141304358772929))))) (node (node (node (node (lf 13020315782) (lf 3383707) (lf 8707655924293503942688) (lf 13020315782)) (node (lf 106113677910169) (lf 1135014320964337722) (lf 106113677910169) (lf 106113677910169)) (node (lf 70922862469153) (lf 1080989267377553466) (lf 70922862469153) (lf 70922862469153)) (node (lf 1908841) (lf 107761266884616) (lf 1908841) (lf 1908841))) (node (node (lf 97316511015053) (lf 3309885) (lf 8560289146082511536176) (lf 97316511015053)) (node (lf 15704899756) (lf 1116978479159509020) (lf 15704899756) (lf 15704899756)) (node (lf 15906480269) (lf 76973800554508) (lf 15906480269) (lf 15906480269)) (node (lf 69826438291503) (lf 8117288045344570212364) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1253401) (lf 3449251) (lf 999920069864292432) (lf 1253401)) (node (lf 132503030833297) (lf 7895918118056491204636) (lf 132503030833297) (lf 132503030833297)) (node (lf 104576584825608357357961242) (lf 1112511164489383968) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 7852564565) (lf 792711605111881742) (lf 7852564565) (lf 7852564565))) (node (node (lf 88521223397517) (lf 1144021518205829148) (lf 88521223397517) (lf 88521223397517)) (node (lf 12416524441) (lf 9298275991627431346204) (lf 12416524441) (lf 12416524441)) (node (lf 9371950412022486253726) (lf 129749620490291) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 1153060609606975724) (lf 9932767252) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 11208351879) (lf 3227925) (lf 1153009474127577120) (lf 11208351879)) (node (lf 8265006124671624773784) (lf 1117009268907638868) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 581699) (lf 1135039062526099552) (lf 581699) (lf 581699)) (node (lf 136904835915945) (lf 1044909887320621064) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1812127763) (lf 3293521) (lf 1071964470836330564) (lf 1812127763)) (node (lf 15906250925) (lf 864785696119324716) (lf 15906250925) (lf 15906250925)) (node (lf 130856783569038) (lf 98415820718094) (lf 130856783569038) (lf 130856783569038)) (node (lf 9372026984762366017742) (lf 9395814412) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 101715094446217) (lf 107214463729675) (lf 127558113624156) (lf 101715094446217)) (node (lf 1532083) (lf 6862963500321660567580) (lf 1532083) (lf 1532083)) (node (lf 68725718556701) (lf 990899682174271556) (lf 68725718556701) (lf 68725718556701)) (node (lf 974951) (lf 1062927584633339918) (lf 974951) (lf 974951))) (node (node (lf 18144022454287) (lf 878304193193394216) (lf 18144022454287) (lf 18144022454287)) (node (lf 3959857181) (lf 8486276985408123666472) (lf 3959857181) (lf 3959857181)) (node (lf 141302345490593) (lf 15570722920) (lf 141302345490593) (lf 141302345490593)) (node (lf 140203773386943) (lf 720660608143589402) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 221195) (lf 3244321) (lf 8707854082677108604960) (lf 221195)) (node (lf 6912598055) (lf 1035953271707844708) (lf 6912598055) (lf 6912598055)) (node (lf 98531217821735768159698950) (lf 806229004821676040) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906726115) (lf 639588117598289932) (lf 15906726115) (lf 15906726115))) (node (node (lf 83418980840616371656237060) (lf 3375457) (lf 655430) (lf 83418980840616371656237060)) (node (lf 131404458762415) (lf 131955623592020) (lf 131404458762415) (lf 131404458762415)) (node (lf 12544308438262509879364) (lf 12013699092) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 9445818464107210014896) (lf 129751768203276) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 87421711769747) (lf 125357412974692) (lf 9445777921807710224476) (lf 87421711769747)) (node (lf 1564857) (lf 1080966175619760156) (lf 1564857) (lf 1564857)) (node (lf 121510330736797) (lf 1466438) (lf 121510330736797) (lf 121510330736797)) (node (lf 9445854497302812360888) (lf 8560280120191559106574) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 88521357582479) (lf 1026927928967725100) (lf 88521357582479) (lf 88521357582479)) (node (lf 11658900736126495391788) (lf 1080980470344876076) (lf 11658900736126495391788) (lf 11658900736126495391788)) (node (lf 13134568226422340206660) (lf 1153057309863182440) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 70926620958785) (lf 10335338522) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 9961448981879698046982) (lf 3375413) (lf 1044931877553094704) (lf 9961448981879698046982)) (node (lf 10920940896786848227336) (lf 1144052856904466556) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 1695949) (lf 1044933528968298504) (lf 1695949) (lf 1695949)) (node (lf 1639378441399468076) (lf 8781316788803793485836) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 1237015) (lf 3244397) (lf 1071977664975962182) (lf 1237015)) (node (lf 1369121227842879528) (lf 1135043455203901560) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 9003002017000365523092) (lf 1044933530176258074) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2056439) (lf 8117234003248553295886) (lf 2056439) (lf 2056439))) (node (node (lf 1946378261) (lf 1026927927625547800) (lf 1946378261) (lf 1946378261)) (node (lf 3825639465) (lf 1080981568782778396) (lf 3825639465) (lf 3825639465)) (node (lf 69825364451415) (lf 140749501890630) (lf 69825364451415) (lf 69825364451415)) (node (lf 16846119099) (lf 96766955749396) (lf 16846119099) (lf 16846119099))) (node (node (lf 1318945) (lf 963877534721294388) (lf 1318945) (lf 1318945)) (node (lf 12953575599) (lf 8264979113515059462196) (lf 12953575599) (lf 12953575599)) (node (lf 15906676933) (lf 6493947543058389352456) (lf 15906676933) (lf 15906676933)) (node (lf 141304224686305) (lf 127553684439066) (lf 141304224686305) (lf 141304224686305)))))) (node (node (node (node (node (lf 90117) (lf 141303956119745) (lf 8707854079378573721626) (lf 90117)) (node (lf 53330676293661) (lf 1116999922052169780) (lf 53330676293661) (lf 53330676293661)) (node (lf 17114325179) (lf 9298023803242437673012) (lf 17114325179) (lf 17114325179)) (node (lf 108203214782563847118798886) (lf 720650711867850760) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 87420906365063) (lf 3359031) (lf 999895880608383024) (lf 87420906365063)) (node (lf 12416589993) (lf 1008889889079164952) (lf 12416589993) (lf 12416589993)) (node (lf 1794255) (lf 806222408020246540) (lf 1794255) (lf 1794255)) (node (lf 139104127590573) (lf 693631313797922828) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 5838725143) (lf 3211631) (lf 1062977062656868422) (lf 5838725143)) (node (lf 97318524526737) (lf 9297861658262689251352) (lf 97318524526737) (lf 97318524526737)) (node (lf 12618104422856248573974) (lf 882803943993278496) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1859795) (lf 693632413309550606) (lf 1859795) (lf 1859795))) (node (node (lf 18143888187405) (lf 878300893853155356) (lf 18143888187405) (lf 18143888187405)) (node (lf 8120705081) (lf 9298167905236374257692) (lf 8120705081) (lf 8120705081)) (node (lf 123710025162911) (lf 974928) (lf 123710025162911) (lf 123710025162911)) (node (lf 8658067549) (lf 8117450179329202356244) (lf 8658067549) (lf 8658067549)))) (node (node (node (lf 4630683653) (lf 3244301) (lf 8191237162221244547104) (lf 4630683653)) (node (lf 88521223381137) (lf 1026927930309902400) (lf 88521223381137) (lf 88521223381137)) (node (lf 106115288670369) (lf 9371954901322555981888) (lf 106115288670369) (lf 106115288670369)) (node (lf 66527500754985) (lf 74772159971336) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 97316510998665) (lf 3260741) (lf 990899676335620164) (lf 97316510998665)) (node (lf 3288702989) (lf 954849992085504030) (lf 3288702989) (lf 3288702989)) (node (lf 7449747535) (lf 1112510063635562508) (lf 7449747535) (lf 7449747535)) (node (lf 140203907735787) (lf 8191147079233580695564) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 84626873552489231146975240) (lf 3219847) (lf 1044957166320730192) (lf 84626873552489231146975240)) (node (lf 8855301943827497320616) (lf 9297870667660967264284) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 14967070931) (lf 12013928496) (lf 14967070931) (lf 14967070931)) (node (lf 16712114389) (lf 882783596988366862) (lf 16712114389) (lf 16712114389))) (node (node (lf 88521223348365) (lf 878307491057238046) (lf 88521223348365) (lf 88521223348365)) (node (lf 8254873627) (lf 8264916051025648255006) (lf 8254873627) (lf 8254873627)) (node (lf 70925010329681) (lf 130853897093200) (lf 70925010329681) (lf 70925010329681)) (node (lf 2089087) (lf 1071938082557263892) (lf 2089087) (lf 2089087)))) (node (node (node (lf 84122371432583) (lf 3473689) (lf 1062937480238071840) (lf 84122371432583)) (node (lf 15369347241) (lf 131955758227542) (lf 15369347241) (lf 15369347241)) (node (lf 1613893) (lf 1080990369707769956) (lf 1613893) (lf 1613893)) (node (lf 1117024664621465828) (lf 127552476479496) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 14161240211) (lf 3359063) (lf 129755526299716) (lf 14161240211)) (node (lf 61026184060967) (lf 131953476108340) (lf 61026184060967) (lf 61026184060967)) (node (lf 14430150867) (lf 16577052686) (lf 14430150867) (lf 14430150867)) (node (lf 9372022478413690945710) (lf 1071933684510670860) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 828746454143238280) (lf 107212853870620) (lf 129757271130206) (lf 828746454143238280)) (node (lf 12416622741) (lf 9150359765465805717532) (lf 12416622741) (lf 12416622741)) (node (lf 12839492374438441811996) (lf 1112516664463523908) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 2023639) (lf 999877188910710798) (lf 2023639) (lf 2023639))) (node (node (lf 52228882915351) (lf 1026927928699289640) (lf 52228882915351) (lf 52228882915351)) (node (lf 4362510381) (lf 1117024660258488360) (lf 4362510381) (lf 4362510381)) (node (lf 140752589668512) (lf 15973376110) (lf 140752589668512) (lf 140752589668512)) (node (lf 9408965512754617893054) (lf 792718202181648410) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 9887652997285959254020) (lf 3424553) (lf 882802288686039088) (lf 9887652997285959254020)) (node (lf 15503515783) (lf 131956831969382) (lf 15503515783) (lf 15503515783)) (node (lf 5436399625) (lf 882803942382665736) (lf 5436399625) (lf 5436399625)) (node (lf 1958123) (lf 8707502790911056789516) (lf 1958123) (lf 1958123))) (node (node (lf 117110136283283) (lf 3375461) (lf 130849266335814) (lf 117110136283283)) (node (lf 16040583343) (lf 1035951069262037088) (lf 16040583343) (lf 16040583343)) (node (lf 121510330785989) (lf 1071955127537877012) (lf 121510330785989) (lf 121510330785989)) (node (lf 974965) (lf 8707854071681992327180) (lf 974965) (lf 974965))) (node (node (lf 837756402579759250) (lf 136352529252472) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1466535) (lf 8486367050803601473564) (lf 1466535) (lf 1466535)) (node (lf 9298167940976811278492) (lf 120954265763910) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 8523849851) (lf 7231817312605183361044) (lf 8523849851) (lf 8523849851))) (node (node (lf 122606218076311) (lf 878300895061114926) (lf 122606218076311) (lf 122606218076311)) (node (lf 4362592315) (lf 1080987067414741036) (lf 4362592315) (lf 4362592315)) (node (lf 15638241507) (lf 630578719991365640) (lf 15638241507) (lf 15638241507)) (node (lf 141304359002337) (lf 1071941381092065306) (lf 141304359002337) (lf 141304359002337))))) (node (node (node (node (lf 155655) (lf 9482770506747171569856) (lf 8707908122574102265882) (lf 155655)) (node (lf 10625756967207516225564) (lf 954870335869190202) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1581121) (lf 1080989266974900276) (lf 1581121) (lf 1581121)) (node (lf 131407277777063) (lf 7231916385199915925512) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 783713206245908614) (lf 3522871) (lf 122057602613296) (lf 783713206245908614)) (node (lf 15637749897) (lf 756690508969213980) (lf 15637749897) (lf 15637749897)) (node (lf 1925339) (lf 1112473779751305228) (lf 1925339) (lf 1925339)) (node (lf 9298240007368015970476) (lf 8707556834106585333772) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 14429659287) (lf 3482023) (lf 1153052355081388102) (lf 14429659287)) (node (lf 106114751783057) (lf 1135039057694261272) (lf 106114751783057) (lf 106114751783057)) (node (lf 135254830145686) (lf 98417028759584) (lf 135254830145686) (lf 135254830145686)) (node (lf 2007157) (lf 7231844330904412749838) (lf 2007157) (lf 2007157))) (node (node (lf 51129505521677) (lf 963877533110681628) (lf 51129505521677) (lf 51129505521677)) (node (lf 12953526453) (lf 9298185919634883772444) (lf 12953526453) (lf 12953526453)) (node (lf 140202699579599) (lf 120954265763920) (lf 140202699579599) (lf 140202699579599)) (node (lf 141304224768221) (lf 81369229738004) (lf 141304224768221) (lf 141304224768221)))) (node (node (node (lf 1543626759) (lf 3162383) (lf 87966299504672) (lf 1543626759)) (node (lf 123705863938193) (lf 1135014321366990912) (lf 123705863938193) (lf 123705863938193)) (node (lf 1153027620231119024) (lf 1144046259633373248) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7047258153) (lf 1044909887320539144) (lf 7047258153) (lf 7047258153))) (node (node (lf 792713258540826760) (lf 3195211) (lf 1071964470836248644) (lf 792713258540826760)) (node (lf 1450157) (lf 1116979578671136798) (lf 1450157) (lf 1450157)) (node (lf 5302181903) (lf 1112516660705427468) (lf 5302181903) (lf 5302181903)) (node (lf 132507192058031) (lf 882782498147827724) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10330428900450345598984) (lf 3383707) (lf 1062977062656868432) (lf 10330428900450345598984)) (node (lf 8855301943827363070096) (lf 8264898035527627112476) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 16846119067) (lf 107764152582212) (lf 16846119067) (lf 16846119067)) (node (lf 16980549813) (lf 8191237152325639897102) (lf 16980549813) (lf 16980549813))) (node (node (lf 720662262378037388) (lf 1026927928028200990) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 16845856923) (lf 8412526032412612132894) (lf 16845856923) (lf 16845856923)) (node (lf 53332555735073) (lf 140749501890640) (lf 53332555735073) (lf 53332555735073)) (node (lf 115457138711701987074490430) (lf 127553281785876) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 756688309946753158) (lf 3195163) (lf 122056528871456) (lf 756688309946753158)) (node (lf 125356406571176) (lf 1026943873429831776) (lf 125356406571176) (lf 125356406571176)) (node (lf 125908377247941) (lf 1135043461646352504) (lf 125908377247941) (lf 125908377247941)) (node (lf 1117024664621465768) (lf 8560280116893024223240) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 46731190542357) (lf 3178845) (lf 8560280149878373056580) (lf 46731190542357)) (node (lf 61026049777679) (lf 1008908580776837178) (lf 61026049777679) (lf 61026049777679)) (node (lf 14430134419) (lf 806229005626982420) (lf 14430134419) (lf 14430134419)) (node (lf 141303419363561) (lf 999876089399083020) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 32437673631771) (lf 107214061830190) (lf 130857453863016) (lf 32437673631771)) (node (lf 466995) (lf 6862999529118679597084) (lf 466995) (lf 466995)) (node (lf 121510733455517) (lf 1153029268759904324) (lf 121510733455517) (lf 121510733455517)) (node (lf 13872528070710259515448) (lf 1152999578523009038) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 86441664369572614550798358) (lf 1135014319756378152) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 8389140525) (lf 9297969755648862617644) (lf 8389140525) (lf 8389140525)) (node (lf 1053968771944571074) (lf 1112516666074136668) (lf 1053968771944571074) (lf 1053968771944571074)) (node (lf 70927023841345) (lf 882790194729222170) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 94568470151309) (lf 3440943) (lf 8191237171017337569328) (lf 94568470151309)) (node (lf 57727112241161) (lf 136355549569144) (lf 57727112241161) (lf 57727112241161)) (node (lf 7046995977) (lf 135798813409288) (lf 7046995977) (lf 7046995977)) (node (lf 68726792478821) (lf 6493920523659648335884) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 117110136348821) (lf 3359079) (lf 15570108486) (lf 117110136348821)) (node (lf 8781505959783715618958) (lf 131956697333860) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 121510330671253) (lf 98416626024474) (lf 121510330671253) (lf 121510330671253)) (node (lf 679987) (lf 8781650055176219508748) (lf 679987) (lf 679987))) (node (node (lf 981886983952621714) (lf 878288798956634136) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 2023615) (lf 8265096193911231774748) (lf 2023615) (lf 2023615)) (node (lf 53332690034775) (lf 135805256138822) (lf 53332690034775) (lf 53332690034775)) (node (lf 8523833403) (lf 8117261028144852451348) (lf 8523833403) (lf 8523833403))) (node (node (lf 122608365592719) (lf 1026927929101942830) (lf 122608365592719) (lf 122608365592719)) (node (lf 4228341807) (lf 1080990365949673516) (lf 4228341807) (lf 4228341807)) (node (lf 130307766132933) (lf 8707493781512778776584) (lf 130307766132933) (lf 130307766132933)) (node (lf 141304358969537) (lf 999883785980477466) (lf 141304358969537) (lf 141304358969537))))) (node (node (node (node (lf 1204359) (lf 3162371) (lf 96767761055776) (lf 1204359)) (node (lf 88521357631633) (lf 1035935129162006586) (lf 88521357631633) (lf 88521357631633)) (node (lf 4362477601) (lf 9298023806540972556346) (lf 4362477601) (lf 4362477601)) (node (lf 1108013067185963174) (lf 8560081958509419560968) (lf 1108013067185963174) (lf 1108013067185963174))) (node (node (lf 927837191354310790) (lf 3178813) (lf 140749300564016) (lf 927837191354310790)) (node (lf 12550791341) (lf 1008892088102420508) (lf 12550791341) (lf 12550791341)) (node (lf 13758931085) (lf 98415686500364) (lf 13758931085) (lf 13758931085)) (node (lf 69826438324327) (lf 720652910891106316) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 14429708439) (lf 3375481) (lf 15838576720) (lf 14429708439)) (node (lf 132503030833321) (lf 6862900449926877265948) (lf 132503030833321) (lf 132503030833321)) (node (lf 6376087635) (lf 16577200160) (lf 6376087635) (lf 6376087635)) (node (lf 8121131061) (lf 8117288046444081840142) (lf 8121131061) (lf 8121131061))) (node (node (lf 6241361941) (lf 131954482839580) (lf 6241361941) (lf 6241361941)) (node (lf 12953526441) (lf 1117024659453181980) (lf 12953526441) (lf 12953526441)) (node (lf 9371954918371161194654) (lf 135804584968272) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 141304224653533) (lf 1062930883168223252) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 10134560903) (lf 3326223) (lf 1044923081460072480) (lf 10134560903)) (node (lf 123708011454617) (lf 1026937276360065108) (lf 123708011454617) (lf 123708011454617)) (node (lf 1153027619828400288) (lf 1135039061720793172) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 128108608659625) (lf 9127460872) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 1204243) (lf 3178833) (lf 999906875724660804) (lf 1204243)) (node (lf 1941677) (lf 131952670801960) (lf 1941677) (lf 1941677)) (node (lf 16040845519) (lf 806241099852414990) (lf 16040845519) (lf 16040845519)) (node (lf 140203773485287) (lf 8707745985290935238668) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 88520954929289) (lf 3506559) (lf 1153051255569743952) (lf 88520954929289)) (node (lf 417827) (lf 9150341751067296202780) (lf 417827) (lf 417827)) (node (lf 68725987057749) (lf 13154803780) (lf 68725987057749) (lf 68725987057749)) (node (lf 9298276040562678857908) (lf 990869989521670158) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 990878240020267148) (lf 1135014319085289502) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4362559517) (lf 9298185920734395400222) (lf 4362559517) (lf 4362559517)) (node (lf 12987084341976450596896) (lf 16577691740) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 141304358887647) (lf 8707908119275567382548) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 92369178460297) (lf 3440927) (lf 140748226822176) (lf 92369178460297)) (node (lf 1368103) (lf 1117015865977405536) (lf 1368103) (lf 1368103)) (node (lf 1026937276964839618) (lf 806221308240166920) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 7315742819) (lf 9445777875628221857800) (lf 7315742819) (lf 7315742819))) (node (node (lf 83418980732527781374738436) (lf 3342685) (lf 8707908145663846449220) (lf 83418980732527781374738436)) (node (lf 12819243183) (lf 1144016569598197818) (lf 12819243183) (lf 12819243183)) (node (lf 51132995625029) (lf 98416223371284) (lf 51132995625029) (lf 51132995625029)) (node (lf 132507057856689) (lf 1152998479011381260) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 85232590957989897477251082) (lf 116561319952468) (lf 8560289170271767347292) (lf 85232590957989897477251082)) (node (lf 319511) (lf 7084387479601361141788) (lf 319511) (lf 319511)) (node (lf 123709890928797) (lf 7986610246) (lf 123709890928797) (lf 123709890928797)) (node (lf 136905641238713) (lf 129751902421006) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 88521357615247) (lf 878307491996762156) (lf 88521357615247) (lf 88521357615247)) (node (lf 8389042205) (lf 1080969475228434476) (lf 8389042205) (lf 8389042205)) (node (lf 64328745918533) (lf 1112516666208354398) (lf 64328745918533) (lf 64328745918533)) (node (lf 70926889590881) (lf 8707745992987516633114) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 112161730035853) (lf 3260721) (lf 96762392526896) (lf 112161730035853)) (node (lf 10920940892388331929608) (lf 139654084452478) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 647179) (lf 9127780360) (lf 647179) (lf 647179)) (node (lf 1639370194860933164) (lf 8117234002149041668108) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 954862087250813074) (lf 3539303) (lf 999920069864292422) (lf 954862087250813074)) (node (lf 35737416622121) (lf 136355549151352) (lf 35737416622121) (lf 35737416622121)) (node (lf 990909030104334484) (lf 16577151002) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2007267) (lf 666610814874189838) (lf 2007267) (lf 2007267))) (node (node (lf 2214830107) (lf 878307490654584856) (lf 2214830107) (lf 2214830107)) (node (lf 9076653869361316282518) (lf 9298113862040845713436) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 53332690001951) (lf 135805524607046) (lf 53332690001951) (lf 53332690001951)) (node (lf 17114816747) (lf 87970862596116) (lf 17114816747) (lf 17114816747))) (node (node (lf 8191210140627843104910) (lf 878304193998700596) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8523341871) (lf 1144046258291195948) (lf 8523341871) (lf 8523341871)) (node (lf 15638241477) (lf 666607516339306504) (lf 15638241477) (lf 15638241477)) (node (lf 141304224751857) (lf 1153006175592775706) (lf 141304224751857) (lf 141304224751857))))) (node (node (node (node (lf 872488965) (lf 3211529) (lf 882793492593016864) (lf 872488965)) (node (lf 123705863954585) (lf 1144021520219095098) (lf 123705863954585) (lf 123705863954585)) (node (lf 96718788228421268019740704) (lf 9298122889031309770816) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 66527500755045) (lf 8117450172732132589576) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 88520417992841) (lf 3350935) (lf 8707908134668730171440) (lf 88520417992841)) (node (lf 128655344124076) (lf 1134992877669023772) (lf 128655344124076) (lf 128655344124076)) (node (lf 1062970472097415308) (lf 135799081926668) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 13503584176538450182222) (lf 7231916387398939181068) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 18143619768341) (lf 3473785) (lf 1044956066809086032) (lf 18143619768341)) (node (lf 106114751733905) (lf 8264852999531353325596) (lf 106114751733905) (lf 106114751733905)) (node (lf 14967087323) (lf 1112518861070893088) (lf 14967087323) (lf 14967087323)) (node (lf 7852564533) (lf 96766553096206) (lf 7852564533) (lf 7852564533))) (node (node (lf 121506840682651) (lf 878294296917508126) (lf 121506840682651) (lf 121506840682651)) (node (lf 16711622825) (lf 9372062967922403770396) (lf 16711622825) (lf 16711622825)) (node (lf 1843297) (lf 129754385449040) (lf 1843297) (lf 1843297)) (node (lf 1153060609606975708) (lf 990873288056635412) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 747680011046158471) (lf 3277077) (lf 10738073632) (lf 747680011046158471)) (node (lf 8265006124671624773776) (lf 1135023667417153620) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 680003) (lf 1144046261780856928) (lf 680003) (lf 680003)) (node (lf 136905372803301) (lf 1062924286098538504) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 10134659219) (lf 3342673) (lf 1153029265336959044) (lf 10134659219)) (node (lf 130304007577741) (lf 1026915282704957484) (lf 130304007577741) (lf 130304007577741)) (node (lf 6510223439) (lf 135799216062478) (lf 6510223439) (lf 6510223439)) (node (lf 9372026984762366017710) (lf 990868890010042380) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 101715631349897) (lf 117660831105035) (lf 129757136912476) (lf 101715631349897)) (node (lf 1466515) (lf 7084324429206577840156) (lf 1466515) (lf 1466515)) (node (lf 12839492374438441861204) (lf 1112510067393658948) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 974935) (lf 1071934784022298638) (lf 974935) (lf 974935))) (node (node (lf 52229017165851) (lf 878307491728326696) (lf 52229017165851) (lf 52229017165851)) (node (lf 8389091381) (lf 8264925063722461151272) (lf 8389091381) (lf 8389091381)) (node (lf 141302345474209) (lf 15570231400) (lf 141302345474209) (lf 141302345474209)) (node (lf 9445881521099734106334) (lf 87971265249306) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1155085) (lf 3277089) (lf 8781641058972081029152) (lf 1155085)) (node (lf 11745435815) (lf 131956697751652) (lf 11745435815) (lf 11745435815)) (node (lf 5436399685) (lf 1112473779482869768) (lf 5436399685) (lf 5436399685)) (node (lf 16846266603) (lf 639588118269378572) (lf 16846266603) (lf 16846266603))) (node (node (lf 86321931657363) (lf 3440993) (lf 120952453726278) (lf 86321931657363)) (node (lf 131403519221903) (lf 1135023663994601556) (lf 131403519221903) (lf 131403519221903)) (node (lf 12544200348022960848916) (lf 16577101844) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1085498367919587504) (lf 130851279847436) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 102815008792731) (lf 126456924602470) (lf 8707908159957497610334) (lf 102815008792731)) (node (lf 1515687) (lf 9150422815860589019164) (lf 1515687) (lf 1515687)) (node (lf 139103053717661) (lf 974918) (lf 139103053717661) (lf 139103053717661)) (node (lf 1153058410315284664) (lf 8707854072781503954958) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 122606352326807) (lf 131954482970668) (lf 122606352326807) (lf 122606352326807)) (node (lf 11658900736126495326236) (lf 9298113870836938735660) (lf 11658900736126495326236) (lf 11658900736126495326236)) (node (lf 13134604255219359170628) (lf 5239505895649074839560) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 14167680482238421467200) (lf 990876586591436826) (lf 14167680482238421467200) (lf 14167680482238421467200)))) (node (node (node (lf 9961593097067773902854) (lf 3391797) (lf 1062946276331012144) (lf 9961593097067773902854)) (node (lf 11879653543) (lf 702645114417414168) (lf 11879653543) (lf 11879653543)) (node (lf 1679555) (lf 1112516660436992008) (lf 1679555) (lf 1679555)) (node (lf 139104396091627) (lf 5903651734897633214476) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 2080579607) (lf 3260781) (lf 1153042459476590662) (lf 2080579607)) (node (lf 1369129474381430828) (lf 1144052853481914492) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1098999269653250196) (lf 1112516661644951578) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2023635) (lf 8559955861018387841038) (lf 2023635) (lf 2023635))) (node (node (lf 51129237069845) (lf 131954482806808) (lf 51129237069845) (lf 51129237069845)) (node (lf 3825639449) (lf 9371909845535072895004) (lf 3825639449) (lf 3825639449)) (node (lf 69825364451359) (lf 140746079264838) (lf 69825364451359) (lf 69825364451359)) (node (lf 9372081034554964132026) (lf 8560081965106489327636) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 53328528793629) (lf 1008913530995081268) (lf 53328528793629) (lf 53328528793629)) (node (lf 12953575583) (lf 9297996781644673400884) (lf 12953575583) (lf 12953575583)) (node (lf 16443547845) (lf 693629114103578632) (lf 16443547845) (lf 16443547845)) (node (lf 141304224686273) (lf 129752707727386) (lf 141304224686273) (lf 141304224686273)))))) (node (node (node (node (node (lf 155653) (lf 141303419248833) (lf 8781641055673546145818) (lf 155653)) (node (lf 53330676293657) (lf 1135014320561684532) (lf 53330676293657) (lf 53330676293657)) (node (lf 12819226783) (lf 9371909858729212428340) (lf 12819226783) (lf 12819226783)) (node (lf 108203214755541699262988326) (lf 720650712538939400) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 96216999387271) (lf 3424567) (lf 1044931877553176624) (lf 96216999387271)) (node (lf 11879653513) (lf 131951597060120) (lf 11879653513) (lf 11879653513)) (node (lf 1925327) (lf 1112467182681440268) (lf 1925327) (lf 1925327)) (node (lf 9298240007368016167116) (lf 8117261023746805940236) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10268893331) (lf 3285391) (lf 1071984262045827142) (lf 10268893331)) (node (lf 106114751783081) (lf 1080958478769815576) (lf 106114751783081) (lf 106114751783081)) (node (lf 135254830145746) (lf 87965628260384) (lf 135254830145746) (lf 135254830145746)) (node (lf 1859763) (lf 84671925010446) (lf 1859763) (lf 1859763))) (node (node (lf 2214830101) (lf 878304192388087836) (lf 2214830101) (lf 2214830101)) (node (lf 3825541145) (lf 9371954881531346681884) (lf 3825541145) (lf 3825541145)) (node (lf 140202833862815) (lf 2023504) (lf 140202833862815) (lf 140202833862815)) (node (lf 8389501021) (lf 8191237155624174780436) (lf 8389501021) (lf 8389501021)))) (node (node (node (lf 1105927) (lf 3260685) (lf 8560172043696106668064) (lf 1105927)) (node (lf 106113677893785) (lf 1035935129564659776) (lf 106113677893785) (lf 106113677893785)) (node (lf 141300197695649) (lf 9298194946625347829824) (lf 141300197695649) (lf 141300197695649)) (node (lf 7047274537) (lf 9127378952) (lf 7047274537) (lf 7047274537))) (node (node (lf 97317584773261) (lf 3342661) (lf 999906875724578884) (lf 97317584773261)) (node (lf 7315267629) (lf 963857191340261406) (lf 7315267629) (lf 7315267629)) (node (lf 5436465167) (lf 999897532962947084) (lf 5436465167) (lf 5436465167)) (node (lf 132507192090799) (lf 8560081960708442816524) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10330320810210796666888) (lf 3391869) (lf 1062971565098647632) (lf 10330320810210796666888)) (node (lf 8855234388183685070992) (lf 9371657643955939688476) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 16846151899) (lf 16577331248) (lf 16846151899) (lf 16846151899)) (node (lf 16712114357) (lf 882783597659455502) (lf 16712114357) (lf 16712114357))) (node (node (lf 121506840682645) (lf 954870333990141982) (lf 121506840682645) (lf 121506840682645)) (node (lf 11585104751532957909018) (lf 1080958479172468766) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 53332689952801) (lf 130849870561360) (lf 53332689952801) (lf 53332689952801)) (node (lf 70927023726687) (lf 1153002877057892372) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 92918464454791) (lf 3490073) (lf 1071944679627030560) (lf 92918464454791)) (node (lf 15369412777) (lf 1117010368419266646) (lf 15369412777) (lf 15369412777)) (node (lf 6778691653) (lf 1117024664285020260) (lf 6778691653) (lf 6778691653)) (node (lf 9150666052579048063144) (lf 129751499767816) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 7748434236364146507923) (lf 3424599) (lf 130855037943876) (lf 7748434236364146507923)) (node (lf 34637904994319) (lf 1135006071808557108) (lf 34637904994319) (lf 34637904994319)) (node (lf 14698586323) (lf 1112510063769780238) (lf 14698586323) (lf 14698586323)) (node (lf 132507192107241) (lf 1152998479011299340) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 828750302635278472) (lf 107212988088350) (lf 130856782774366) (lf 828750302635278472)) (node (lf 16443187381) (lf 9297933718055750565916) (lf 16443187381) (lf 16443187381)) (node (lf 123709890978005) (lf 1062957276212330564) (lf 123709890978005) (lf 123709890978005)) (node (lf 2039929) (lf 1044913185855504398) (lf 2039929) (lf 2039929))) (node (node (lf 52228882915343) (lf 1035935127954047016) (lf 52228882915343) (lf 52228882915343)) (node (lf 4362510365) (lf 8264925065921484406828) (lf 4362510365) (lf 4362510365)) (node (lf 140752589652128) (lf 999920075568562268) (lf 140752589652128) (lf 140752589652128)) (node (lf 2105473) (lf 96767358402586) (lf 2105473) (lf 2105473)))) (node (node (node (lf 95118293082253) (lf 3457321) (lf 882802289357127728) (lf 95118293082253)) (node (lf 1035923583082487942) (lf 1117019164512288870) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 7047012361) (lf 74771488727048) (lf 7047012361) (lf 7047012361)) (node (lf 1925347) (lf 8781289767206029213708) (lf 1925347) (lf 1925347))) (node (node (lf 99516339658901) (lf 3391845) (lf 140746078945350) (lf 99516339658901)) (node (lf 16040452239) (lf 131956428898400) (lf 16040452239) (lf 16040452239)) (node (lf 121510330785941) (lf 1112485875318915098) (lf 121510330785941) (lf 121510330785941)) (node (lf 958563) (lf 9445723834631716569100) (lf 958563) (lf 958563))) (node (node (lf 981871590655615122) (lf 138551552508028) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1466519) (lf 1080969474154692636) (lf 1466519) (lf 1466519)) (node (lf 9298154428528259072156) (lf 135804450734150) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 8389615707) (lf 693635711173345300) (lf 8389615707) (lf 8389615707))) (node (node (lf 122606218076303) (lf 878307492130979886) (lf 122606218076303) (lf 122606218076303)) (node (lf 4362592303) (lf 9150593961442522431532) (lf 4362592303) (lf 4362592303)) (node (lf 15906676963) (lf 76974940848136) (lf 15906676963) (lf 15906676963)) (node (lf 141304359002305) (lf 1153006175592693786) (lf 141304359002305) (lf 141304359002305))))) (node (node (node (node (lf 548871) (lf 9482770506746634698944) (lf 9445777885523826507802) (lf 548871)) (node (lf 10625756967207516225560) (lf 963877535123947578) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 4362592305) (lf 1144046258828066868) (lf 4362592305) (lf 4362592305)) (node (lf 131407143526567) (lf 96766150443016) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 927828394321764486) (lf 3359035) (lf 127555160834096) (lf 927828394321764486)) (node (lf 128104984289417) (lf 837755302262030364) (lf 128104984289417) (lf 128104984289417)) (node (lf 1053962173398220994) (lf 1112477078286237708) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 9298226494919463764140) (lf 9445426597056309575692) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10671546515) (lf 3391859) (lf 14764703824) (lf 10671546515)) (node (lf 132504104607919) (lf 1144046256949018648) (lf 132504104607919) (lf 132504104607919)) (node (lf 1794139) (lf 87968916832288) (lf 1794139) (lf 1794139)) (node (lf 8389599349) (lf 720654010402734094) (lf 8389599349) (lf 8389599349))) (node (node (lf 6241394717) (lf 1008913529384468508) (lf 6241394717) (lf 6241394717)) (node (lf 12416622761) (lf 9371972895929856196636) (lf 12416622761) (lf 12416622761)) (node (lf 140202699579551) (lf 122052099571763) (lf 140202699579551) (lf 140202699579551)) (node (lf 139105067180253) (lf 9932685332) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 2617368583) (lf 3211535) (lf 10737991712) (lf 2617368583)) (node (lf 123708011454621) (lf 1144021520621748288) (lf 123708011454621) (lf 123708011454621)) (node (lf 1153027620231119008) (lf 9298276011418640646208) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 8121032745) (lf 1062924286098456584) (lf 8121032745) (lf 8121032745))) (node (node (lf 792721505079378060) (lf 3260747) (lf 1153029265336877124) (lf 792721505079378060)) (node (lf 11879686285) (lf 1134993977180651550) (lf 11879686285) (lf 11879686285)) (node (lf 7449862223) (lf 1112518859728715788) (lf 7449862223) (lf 7449862223)) (node (lf 140203907735759) (lf 107761535320076) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10330428900450345582600) (lf 3408255) (lf 1071984262045827152) (lf 10330428900450345582600)) (node (lf 1466419) (lf 8412471988117571960860) (lf 1466419) (lf 1466419)) (node (lf 1810525) (lf 135802839941188) (lf 1810525) (lf 1810525)) (node (lf 16443547861) (lf 8560172033800502018062) (lf 16443547861) (lf 16443547861))) (node (node (lf 8117288054694580748428) (lf 1035935127282958366) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1126004372998078618) (lf 1080962877219045406) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 70925010313249) (lf 140746079264848) (lf 70925010313249) (lf 70925010313249)) (node (lf 115457101795695841518534718) (lf 129752305074196) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 83572548509830) (lf 3277083) (lf 127554087092256) (lf 83572548509830)) (node (lf 15302230184) (lf 1035951072684589152) (lf 15302230184) (lf 15302230184)) (node (lf 116561924366530) (lf 1144050660901109880) (lf 116561924366530) (lf 116561924366530)) (node (lf 1117024664621449384) (lf 8707854069482969071624) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 46732801155093) (lf 3195229) (lf 8707854102468317904964) (lf 46732801155093)) (node (lf 11142328850567662002214) (lf 131953878761530) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 14698569875) (lf 1112473780288176148) (lf 14698569875) (lf 14698569875)) (node (lf 132507192074417) (lf 1044912086343876620) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 32437539397651) (lf 107214464483380) (lf 140753058660456) (lf 32437539397651)) (node (lf 466983) (lf 7084360458003596869660) (lf 466983) (lf 466983)) (node (lf 139103053766813) (lf 1153057307447263300) (lf 139103053766813) (lf 139103053766813)) (node (lf 13872496543863466164280) (lf 120955809267726) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 86441664369572614550798350) (lf 1144021519011135528) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 8389140509) (lf 7084387488397454164012) (lf 8389140509) (lf 8389140509)) (node (lf 1876069) (lf 1112518865097424988) (lf 1876069) (lf 1876069)) (node (lf 70927023808609) (lf 107762474844186) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 112160656195725) (lf 3457327) (lf 8560172052492199690288) (lf 112160656195725)) (node (lf 31339370061833) (lf 138554572242955) (lf 31339370061833) (lf 31339370061833)) (node (lf 7047094281) (lf 98415418146824) (lf 7047094281) (lf 7047094281)) (node (lf 68726792478765) (lf 7231790286609372577804) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 810733705035423890) (lf 3408231) (lf 15838576710) (lf 810733705035423890)) (node (lf 1450033) (lf 1135032460087623780) (lf 1450033) (lf 1450033)) (node (lf 134705007206549) (lf 135800021368858) (lf 134705007206549) (lf 134705007206549)) (node (lf 111830139851395718072385586) (lf 8707908114877520871436) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1286173) (lf 878296495538143256) (lf 1286173) (lf 1286173)) (node (lf 1368215) (lf 8412670146501176623132) (lf 1368215) (lf 1368215)) (node (lf 69825498701915) (lf 129749620408371) (lf 69825498701915) (lf 69825498701915)) (node (lf 17114833147) (lf 7231844334202947633172) (lf 17114833147) (lf 17114833147))) (node (node (lf 7010483411371519295630) (lf 131954482987054) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 4228341791) (lf 9150620983040286703660) (lf 4228341791) (lf 4228341791)) (node (lf 15906709733) (lf 8781280757807751200776) (lf 15906709733) (lf 15906709733)) (node (lf 141304358904033) (lf 1044919782925271066) (lf 141304358904033) (lf 141304358904033))))) (node (node (node (node (lf 1597575) (lf 3514795) (lf 8117360113933724549152) (lf 1597575)) (node (lf 106113677910173) (lf 131954483085370) (lf 106113677910173) (lf 106113677910173)) (node (lf 8657575985) (lf 1080987068354265146) (lf 8657575985) (lf 8657575985)) (node (lf 1108016365787996326) (lf 882780298453483528) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 79724190736521) (lf 3195197) (lf 8191345257408394657840) (lf 79724190736521)) (node (lf 15772115117) (lf 1026906486611935260) (lf 15772115117) (lf 15772115117)) (node (lf 15906611405) (lf 135799081844748) (lf 15906611405) (lf 15906611405)) (node (lf 69826438324271) (lf 720652911562194956) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 14429642887) (lf 3408249) (lf 15972810832) (lf 14429642887)) (node (lf 106114751766673) (lf 7084261378811794538524) (lf 106114751766673) (lf 106114751766673)) (node (lf 6376087579) (lf 990879885126164512) (lf 6376087579) (lf 6376087579)) (node (lf 8389566565) (lf 7231916388498450808846) (lf 8389566565) (lf 8389566565))) (node (node (lf 6241361933) (lf 1116999920441557020) (lf 6241361933) (lf 6241361933)) (node (lf 12953526425) (lf 1135039057962696732) (lf 12953526425) (lf 12953526425)) (node (lf 9371954918371161129118) (lf 127555362160720) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 139104664527069) (lf 1071938082557181972) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 11208302727) (lf 3178773) (lf 1062937480237989920) (lf 11208302727)) (node (lf 123708011454609) (lf 1035944475614822484) (lf 123708011454609) (lf 123708011454609)) (node (lf 1597507) (lf 1135039061855010902) (lf 1597507) (lf 1597507)) (node (lf 136905372803303) (lf 990866690986868744) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1812111379) (lf 3211601) (lf 1044942872669454404) (lf 1812111379)) (node (lf 15906218125) (lf 1116985076229275688) (lf 15906218125) (lf 15906218125)) (node (lf 14966972559) (lf 1112485874513608718) (lf 14966972559) (lf 14966972559)) (node (lf 140203773485231) (lf 8781532961585907662860) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 88520954912905) (lf 3211649) (lf 1153052355081388112) (lf 88520954912905)) (node (lf 417811) (lf 9297915703657241051164) (lf 417811) (lf 417811)) (node (lf 53332555767837) (lf 13154312260) (lf 53332555767837) (lf 53332555767837)) (node (lf 991351) (lf 999877188910628878) (lf 991351) (lf 991351))) (node (node (lf 990879889489035404) (lf 1144021518340046878) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 8389140539) (lf 1135039058096914462) (lf 8389140539) (lf 8389140539)) (node (lf 141302345490653) (lf 14899634270) (lf 141302345490653) (lf 141302345490653)) (node (lf 141304358887615) (lf 7231844337501482516506) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 106507) (lf 3178785) (lf 8191345248612301635616) (lf 106507)) (node (lf 3154452519) (lf 1135030264486920288) (lf 3154452519) (lf 3154452519)) (node (lf 6912925767) (lf 806222407751811080) (lf 6912925767) (lf 6912925767)) (node (lf 8255283307) (lf 6493893502061884063756) (lf 8255283307) (lf 8255283307))) (node (node (lf 83418980840616371656237074) (lf 3162463) (lf 8781695121958818873412) (lf 83418980840616371656237074)) (node (lf 11879702671) (lf 131954281414720) (lf 11879702671) (lf 11879702671)) (node (lf 64327672045637) (lf 98416223453204) (lf 64327672045637) (lf 64327672045637)) (node (lf 141303419347121) (lf 120955675049996) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 85232590957988797898440714) (lf 117660831580246) (lf 9445732885811436437596) (lf 85232590957988797898440714)) (node (lf 93696104730989123072213014) (lf 8264979100320919928860) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 123709890863261) (lf 16576544838) (lf 123709890863261) (lf 123709890863261)) (node (lf 141303956185273) (lf 130851414065166) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 105014166282395) (lf 954870334929666092) (lf 105014166282395) (lf 105014166282395)) (node (lf 8388976669) (lf 9298023798844391161900) (lf 8388976669) (lf 8388976669)) (node (lf 107598678076773038304280644) (lf 1112518865231642718) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 70926889590849) (lf 9445615755937240875034) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 1171471) (lf 3309873) (lf 11811733552) (lf 1171471)) (node (lf 10920940896786378440712) (lf 1135043458626453624) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 876635) (lf 990890333439754248) (lf 876635) (lf 876635)) (node (lf 1639378441399517228) (lf 8559955859918876213260) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 954862087519248530) (lf 3178861) (lf 1044956066809086022) (lf 954862087519248530)) (node (lf 35737416605737) (lf 138554572406908) (lf 35737416605737) (lf 35737416605737)) (node (lf 1098999269653364884) (lf 990890334647713818) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2007251) (lf 666610815545278478) (lf 2007251) (lf 2007251))) (node (node (lf 51129505521691) (lf 954870333587488792) (lf 51129505521691) (lf 51129505521691)) (node (lf 1515577) (lf 9371900838335818137628) (lf 1515577) (lf 1515577)) (node (lf 69825498701903) (lf 130853897093190) (lf 69825498701903) (lf 69825498701903)) (node (lf 17114816731) (lf 8117288049742616723476) (lf 17114816731) (lf 17114816731))) (node (node (lf 8191210140627843072142) (lf 878307492533633076) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8523341855) (lf 8265006131814288850990) (lf 8523341855) (lf 8523341855)) (node (lf 134706081079493) (lf 666607517010395144) (lf 134706081079493) (lf 134706081079493)) (node (lf 141304224751841) (lf 120956614574106) (lf 141304224751841) (lf 141304224751841))))) (node (node (node (node (lf 1409359877) (lf 3227913) (lf 882793493264105504) (lf 1409359877)) (node (lf 106113677910161) (lf 954870336271843392) (lf 106113677910161) (lf 106113677910161)) (node (lf 106115691323553) (lf 1080987068756918336) (lf 106115691323553) (lf 106115691323553)) (node (lf 7047274597) (lf 8191237149027105013768) (lf 7047274597) (lf 7047274597))) (node (node (lf 97316511015049) (lf 3522881) (lf 8781695110963702595632) (lf 97316511015049)) (node (lf 15704998060) (lf 1144000076923781148) (lf 15704998060) (lf 15704998060)) (node (lf 1695823) (lf 12013633548) (lf 1695823) (lf 1695823)) (node (lf 13503516619794991923246) (lf 792710504929165324) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 18143619768329) (lf 3506553) (lf 1062970465587003472) (lf 18143619768329)) (node (lf 132504104607913) (lf 8412426952121298173980) (lf 132504104607913) (lf 132504104607913)) (node (lf 14832853203) (lf 882803945067020336) (lf 14832853203) (lf 14832853203)) (node (lf 7852433461) (lf 8191147080333092323342) (lf 7852433461) (lf 7852433461))) (node (node (lf 86322065875085) (lf 878296495940796446) (lf 86322065875085) (lf 86322065875085)) (node (lf 16711622809) (lf 9372080982320913285148) (lf 16711622809) (lf 16711622809)) (node (lf 53332690051153) (lf 129750358917200) (lf 53332690051153) (lf 53332690051153)) (node (lf 1153060609606910172) (lf 999880487445594132) (lf 1153060609606910172) (lf 1153060609606910172)))) (node (node (node (lf 1122313) (lf 3375385) (lf 990879885126402080) (lf 1122313)) (node (lf 8265006124671624741008) (lf 1144030866671910996) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 1614019) (lf 9298276029010826690656) (lf 1614019) (lf 1614019)) (node (lf 132506789388457) (lf 1071931485487497224) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 10403094675) (lf 3277139) (lf 120959433146436) (lf 10403094675)) (node (lf 15906218125) (lf 131952939237420) (lf 15906218125) (lf 15906218125)) (node (lf 184724396580942) (lf 98415820800014) (lf 184724396580942) (lf 184724396580942)) (node (lf 8855513644349823500462) (lf 999876089399001100) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 6789122479188201341064) (lf 123158389325835) (lf 130856648556636) (lf 6789122479188201341064)) (node (lf 1482805) (lf 7822194192156302082076) (lf 1482805) (lf 1482805)) (node (lf 12839366271999406669852) (lf 999906881429028932) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 2040055) (lf 1152999578522927118) (lf 2040055) (lf 2040055))) (node (node (lf 18144022421519) (lf 954870334661230632) (lf 18144022421519) (lf 18144022421519)) (node (lf 3959791645) (lf 8265006128515753967656) (lf 3959791645) (lf 3959791645)) (node (lf 140752589668572) (lf 16577790056) (lf 140752589668572) (lf 140752589668572)) (node (lf 9445881521099734106302) (lf 8117288053041151606810) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1206980094170578948) (lf 3293473) (lf 9445723845626832846880) (lf 1206980094170578948)) (node (lf 15503532199) (lf 1117018065000661092) (lf 15503532199) (lf 15503532199)) (node (lf 7047012421) (lf 806232303356608520) (lf 7047012421) (lf 7047012421)) (node (lf 1941739) (lf 78074720927756) (lf 1941739) (lf 1941739))) (node (node (lf 99516071190675) (lf 3490145) (lf 122052099571782) (lf 99516071190675)) (node (lf 11745419407) (lf 1008923973939626070) (lf 11745419407) (lf 11745419407)) (node (lf 12544308438262509879316) (lf 990890334245060628) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1153054011731837104) (lf 140746884644876) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 102814874558611) (lf 16107307019) (lf 9445777922907221852254) (lf 102814874558611)) (node (lf 1515671) (lf 9371783744745506291740) (lf 1515671) (lf 1515671)) (node (lf 9298167940976811344076) (lf 2023494) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 1121531563521933496) (lf 9445723835731228196878) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 105014166282383) (lf 1116999921515298860) (lf 105014166282383) (lf 105014166282383)) (node (lf 11658900732827557789724) (lf 8265105209906579554348) (lf 11658900732827557789724) (lf 11658900732827557789724)) (node (lf 13134604257418583777348) (lf 6493884492663606050824) (lf 13134604257418583777348) (lf 13134604257418583777348)) (node (lf 14167680482238421270592) (lf 999883785980395546) (lf 14167680482238421270592) (lf 14167680482238421270592)))) (node (node (node (lf 9961593105863866925062) (lf 3424565) (lf 1071953475719970864) (lf 9961593105863866925062)) (node (lf 11342766217) (lf 711652313672171544) (lf 11342766217) (lf 11342766217)) (node (lf 1794253) (lf 1062947927477813256) (lf 1794253) (lf 1794253)) (node (lf 139104396091621) (lf 6493947545257412608012) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 5838675991) (lf 3309933) (lf 1044957166320730182) (lf 5838675991)) (node (lf 1369129474381430824) (lf 7084252369413516525592) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 1761367) (lf 1112518860668239898) (lf 1761367) (lf 1761367)) (node (lf 2056419) (lf 6493947546356924235790) (lf 2056419) (lf 2056419))) (node (node (lf 1946378253) (lf 1135014318682636312) (lf 1946378253) (lf 1946378253)) (node (lf 8120639541) (lf 8412724189696705167388) (lf 8120639541) (lf 8120639541)) (node (lf 69825364418591) (lf 140754065293382) (lf 69825364418591) (lf 69825364418591)) (node (lf 2072701) (lf 882786895523250196) (lf 2072701) (lf 2072701))) (node (node (lf 35736342749209) (lf 1026927929504596020) (lf 35736342749209) (lf 35736342749209)) (node (lf 17114341567) (lf 7822284277342989189172) (lf 17114341567) (lf 17114341567)) (node (lf 9003074085041039229124) (lf 693629114774667272) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 141304224555201) (lf 140747824168986) (lf 141304224555201) (lf 141304224555201)))))) (node (node (node (node (node (lf 548869) (lf 9482770506747171700960) (lf 9445723842328297963546) (lf 548869)) (node (lf 10625612834976808796184) (lf 1144021519816441908) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 17114325167) (lf 1080987067951611956) (lf 17114325167) (lf 17114325167)) (node (lf 108203214782563847118569510) (lf 87970057289736) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 96217938927759) (lf 3473719) (lf 1062946276331094064) (lf 96217938927759)) (node (lf 15637815465) (lf 1134990678645768216) (lf 15637815465) (lf 15637815465)) (node (lf 1794243) (lf 806225706555179020) (lf 1794243) (lf 1794243)) (node (lf 9298240007368016167084) (lf 8191048000041778364428) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10671562903) (lf 3309935) (lf 1071986461069115462) (lf 10671562903)) (node (lf 97318524493969) (lf 7084360455804573614104) (lf 97318524493969) (lf 97318524493969)) (node (lf 1108007568553951382) (lf 98417028677664) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1728691) (lf 8117261024846317568014) (lf 1728691) (lf 1728691))) (node (node (lf 51129505521685) (lf 878307490923020316) (lf 51129505521685) (lf 51129505521685)) (node (lf 8120639529) (lf 1080989265364287516) (lf 8120639529) (lf 8120639529)) (node (lf 140202699612375) (lf 120952453726259) (lf 140202699612375) (lf 140202699612375)) (node (lf 114852675792889672658419804) (lf 8560172037099036901396) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 1006706695) (lf 3293453) (lf 8707745996286051516448) (lf 1006706695)) (node (lf 123705863938201) (lf 131954483134528) (lf 123705863938201) (lf 123705863938201)) (node (lf 141300197630113) (lf 1117024661869101120) (lf 141300197630113) (lf 141300197630113)) (node (lf 8121032805) (lf 990866690986786824) (lf 8121032805) (lf 8121032805))) (node (node (lf 97317584773257) (lf 3162439) (lf 1044942872669372484) (lf 97317584773257)) (node (lf 59926672416781) (lf 1008893187614048286) (lf 59926672416781) (lf 59926672416781)) (node (lf 6375989319) (lf 1112511163147206668) (lf 6375989319) (lf 6375989319)) (node (lf 140203907735783) (lf 8707655913298387664908) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10330428900450345598996) (lf 3416479) (lf 1071978764487606352) (lf 10330428900450345598996)) (node (lf 8855301943827497320592) (lf 6346436651858344083484) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14967070875) (lf 999897535378866224) (lf 14967070875) (lf 14967070875)) (node (lf 16980549861) (lf 107761669537806) (lf 16980549861) (lf 16980549861))) (node (node (lf 121506840682637) (lf 963877533244899358) (lf 121506840682637) (lf 121506840682637)) (node (lf 12819325083) (lf 9371720695450234617886) (lf 12819325083) (lf 12819325083)) (node (lf 70925010329633) (lf 135805658841168) (lf 70925010329633) (lf 70925010329633)) (node (lf 115457138711704186634747966) (lf 120956211920916) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 92919001325703) (lf 3522841) (lf 1153009474127659040) (lf 92919001325703)) (node (lf 15369412781) (lf 1135024766928781398) (lf 15369412781) (lf 15369412781)) (node (lf 6778560517) (lf 1135039062794535012) (lf 6778560517) (lf 6778560517)) (node (lf 1080992019110461608) (lf 130851011411976) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 1220629) (lf 3490135) (lf 140750642741316) (lf 1220629)) (node (lf 61027123601455) (lf 1144013271063314484) (lf 61027123601455) (lf 61027123601455)) (node (lf 14295916691) (lf 1044933529370951694) (lf 14295916691) (lf 14295916691)) (node (lf 141303419363565) (lf 9395896332) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 828750302635262088) (lf 107213659177000) (lf 140752387571806) (lf 828750302635262088)) (node (lf 16443154581) (lf 9371720694350722990108) (lf 16443154581) (lf 16443154581)) (node (lf 139103322218715) (lf 1071964475467087940) (lf 139103322218715) (lf 139103322218715)) (node (lf 13872528070710259515496) (lf 1062927584633421838) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 52228882882575) (lf 131954482937896) (lf 52228882882575) (lf 52228882882575)) (node (lf 8389140533) (lf 6862999537914772619308) (lf 8389140533) (lf 8389140533)) (node (lf 6913040483) (lf 1112511168515915868) (lf 6913040483) (lf 6913040483)) (node (lf 70927023841401) (lf 8560081968405024210970) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 112710479126669) (lf 3522857) (lf 107763951239216) (lf 112710479126669)) (node (lf 1384489) (lf 1135033563021803622) (lf 1384489) (lf 1384489)) (node (lf 7047094341) (lf 98415418064904) (lf 7047094341) (lf 7047094341)) (node (lf 2056427) (lf 5682263784414951669772) (lf 2056427) (lf 2056427))) (node (node (lf 117108525703317) (lf 3424613) (lf 14764703814) (lf 117108525703317)) (node (lf 131403384938639) (lf 1135030261064368224) (lf 131403384938639) (lf 131403384938639)) (node (lf 117112149942421) (lf 882803943590625306) (lf 117112149942421) (lf 117112149942421)) (node (lf 958547) (lf 8560289126291302236172) (lf 958547) (lf 958547))) (node (node (lf 981886983952629915) (lf 139651064135806) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1564839) (lf 9298023790048298139676) (lf 1564839) (lf 1564839)) (node (lf 9298167940976408625308) (lf 122057803939910) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 8389615675) (lf 693635711844433940) (lf 8389615675) (lf 8389615675))) (node (node (lf 122608365592731) (lf 954870335063883822) (lf 122608365592731) (lf 122608365592731)) (node (lf 4362592287) (lf 9298167914032467279916) (lf 4362592287) (lf 4362592287)) (node (lf 15369789637) (lf 8117197971152999383048) (lf 15369789637) (lf 15369789637)) (node (lf 141304358969585) (lf 10335420442) (lf 141304358969585) (lf 141304358969585))))) (node (node (node (node (lf 548883) (lf 9482770504547611443392) (lf 7231916398394055458848) (lf 548883)) (node (lf 10625756967207516209176) (lf 1008913531397734458) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 4362543153) (lf 8265006138411358617658) (lf 4362543153) (lf 4362543153)) (node (lf 1108016365787996386) (lf 8117360100739585015816) (lf 1108016365787996386) (lf 1108016365787996386))) (node (node (lf 927837190414786694) (lf 3391803) (lf 129754184122416) (lf 927837190414786694)) (node (lf 128105521160329) (lf 864776900026302492) (lf 128105521160329) (lf 128105521160329)) (node (lf 14832738501) (lf 1112485874379390988) (lf 14832738501) (lf 14832738501)) (node (lf 9298240007367613317292) (lf 6493974566855176880140) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 14429642899) (lf 3506547) (lf 14898937936) (lf 14429642899)) (node (lf 132503030849681) (lf 6346391615862070296604) (lf 132503030849681) (lf 132503030849681)) (node (lf 6376104027) (lf 135800424103968) (lf 6376104027) (lf 6376104027)) (node (lf 8121131109) (lf 720654011073822734) (lf 8121131109) (lf 8121131109))) (node (node (lf 1946329101) (lf 1026927927893983260) (lf 1946329101) (lf 1946329101)) (node (lf 12416622745) (lf 1080990364875931676) (lf 12416622745) (lf 12416622745)) (node (lf 9371954918371161194702) (lf 122057803939920) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 141304224719085) (lf 990873288056553492) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 4764852231) (lf 3260687) (lf 990879885126320160) (lf 4764852231)) (node (lf 106113677861009) (lf 963886881576763476) (lf 106113677861009) (lf 106113677861009)) (node (lf 1153027620231053472) (lf 9372062987713613070400) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 132506789404901) (lf 1071931485487415304) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 792721505079378056) (lf 3293515) (lf 13153992772) (lf 792721505079378056)) (node (lf 15906250925) (lf 1144001176435408926) (lf 15906250925) (lf 15906250925)) (node (lf 6375989263) (lf 1071955127001006092) (lf 6375989263) (lf 6375989263)) (node (lf 140203907735727) (lf 8117450174931155845132) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 88520954929301) (lf 3441023) (lf 1153049056546455632) (lf 88520954929301)) (node (lf 434227) (lf 8486258964412544385052) (lf 434227) (lf 434227)) (node (lf 68725987057755) (lf 107764152664132) (lf 68725987057755) (lf 68725987057755)) (node (lf 16443547829) (lf 78070694854670) (lf 16443547829) (lf 16443547829))) (node (node (lf 990879889489084564) (lf 131954482855966) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 4362559541) (lf 1080966175753977886) (lf 4362559541) (lf 4362559541)) (node (lf 70925010214945) (lf 140754065293392) (lf 70925010214945) (lf 70925010214945)) (node (lf 141304358985967) (lf 140747421515796) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 92368641532038) (lf 3326235) (lf 129753110380576) (lf 92368641532038)) (node (lf 15302295720) (lf 131956428505155) (lf 15302295720) (lf 15302295720)) (node (lf 125358017388738) (lf 1144052859924365436) (lf 125358017388738) (lf 125358017388738)) (node (lf 1925227) (lf 8707908112678497615880) (lf 1925227) (lf 1925227))) (node (node (lf 46732801187861) (lf 3277149) (lf 8560289157077627813956) (lf 46732801187861)) (node (lf 11142328850567594819598) (lf 1116994971833925690) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8043744303020015894674) (lf 1112485874916261908) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 141303419363505) (lf 1062926485121794060) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 85231410240267290920763402) (lf 107214867136570) (lf 130857722298476) (lf 85231410240267290920763402)) (node (lf 466967) (lf 8412526031313100505116) (lf 466967) (lf 466967)) (node (lf 123709890928845) (lf 5369282611) (lf 123709890928845) (lf 123709890928845)) (node (lf 13872528070710259417144) (lf 122055320911886) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 86441664369572614550765582) (lf 878300894926897196) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 3557138461) (lf 9297996777246626889772) (lf 3557138461) (lf 3557138461)) (node (lf 59930162520133) (lf 1071977669606621276) (lf 59930162520133) (lf 59930162520133)) (node (lf 70927023808577) (lf 8191237158922709663770) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 112161729937549) (lf 3178801) (lf 8707746005082144538672) (lf 112161729937549)) (node (lf 57727649128457) (lf 138554572243011) (lf 57727649128457) (lf 57727649128457)) (node (lf 745551) (lf 9127223304) (lf 745551) (lf 745551)) (node (lf 68726792429613) (lf 666609715362562060) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 954848893111279762) (lf 3424615) (lf 15972810822) (lf 954848893111279762)) (node (lf 26941189365801) (lf 131956831551590) (lf 26941189365801) (lf 26941189365801)) (node (lf 134704470204565) (lf 135800021450778) (lf 134704470204565) (lf 134704470204565)) (node (lf 2023669) (lf 8781695091172493295628) (lf 2023669) (lf 2023669))) (node (node (lf 18143888236565) (lf 878300893584719896) (lf 18143888236565) (lf 18143888236565)) (node (lf 2023591) (lf 1080980469271134236) (lf 2023591) (lf 2023591)) (node (lf 53332690034719) (lf 129754385449030) (lf 53332690034719) (lf 53332690034719)) (node (lf 16980599019) (lf 720657308937617428) (lf 16980599019) (lf 16980599019))) (node (node (lf 8191075032088930599054) (lf 1116999921649516590) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8523341883) (lf 1117024660526923820) (lf 8523341883) (lf 8523341883)) (node (lf 134705812644037) (lf 6493893499862860808200) (lf 134705812644037) (lf 134705812644037)) (node (lf 141304358904001) (lf 1062934181703188506) (lf 141304358904001) (lf 141304358904001))))) (node (node (node (node (lf 1597587) (lf 3547567) (lf 8191147090228696973344) (lf 1597587)) (node (lf 88521357598865) (lf 1116999922454822970) (lf 88521357598865) (lf 88521357598865)) (node (lf 8657575969) (lf 9298167921729048674362) (lf 8657575969) (lf 8657575969)) (node (lf 1108016365720846502) (lf 882780299124572168) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 88520417992845) (lf 3277117) (lf 8560280138883256778800) (lf 88520417992845)) (node (lf 12483674284) (lf 131951865495580) (lf 12483674284) (lf 12483674284)) (node (lf 14832738445) (lf 98415686582284) (lf 14832738445) (lf 14832738445)) (node (lf 69826438291535) (lf 87970325725196) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 7895918115861830975622) (lf 3424633) (lf 17180917840) (lf 7895918115861830975622)) (node (lf 132504104607917) (lf 7822131141761518780444) (lf 132504104607917) (lf 132504104607917)) (node (lf 6107586587) (lf 1112510064977739808) (lf 6107586587) (lf 6107586587)) (node (lf 8389566549) (lf 792711604440793102) (lf 8389566549) (lf 8389566549))) (node (node (lf 88521223397525) (lf 1135014318951071772) (lf 88521223397525) (lf 88521223397525)) (node (lf 16711688377) (lf 1144046257217454108) (lf 16711688377) (lf 16711688377)) (node (lf 9371954918370892693662) (lf 135805256138832) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 9445872513900345131228) (lf 1153002877057810452) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 10134610055) (lf 3195157) (lf 1071944679626948640) (lf 10134610055)) (node (lf 8264866511433774596240) (lf 131955624009812) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 565315) (lf 1117024664016584800) (lf 565315) (lf 565315)) (node (lf 132506789404841) (lf 999873890375827464) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 5570207763) (lf 3260753) (lf 1062957271447371844) (lf 5570207763)) (node (lf 11879686285) (lf 1134999474738790440) (lf 11879686285) (lf 11879686285)) (node (lf 16040714383) (lf 882803942785318926) (lf 16040714383) (lf 16040714383)) (node (lf 140203773452463) (lf 76971183226892) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 101715631349909) (lf 3309953) (lf 122060555403356) (lf 101715631349909)) (node (lf 1482931) (lf 6641602571436743295004) (lf 1482931) (lf 1482931)) (node (lf 68725987057693) (lf 16577495108) (lf 68725987057693) (lf 68725987057693)) (node (lf 1040503) (lf 1044913185855422478) (lf 1040503) (lf 1040503))) (node (node (lf 1302559) (lf 878300894658461736) (lf 1302559) (lf 1302559)) (node (lf 3959857197) (lf 8264916056523206393896) (lf 3959857197) (lf 3959857197)) (node (lf 123710025212065) (lf 16577708126) (lf 123710025212065) (lf 123710025212065)) (node (lf 141304358756543) (lf 720660607472500762) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 122891) (lf 3211553) (lf 8560280130087163756576) (lf 122891)) (node (lf 6912548903) (lf 1144037463741677664) (lf 6912548903) (lf 6912548903)) (node (lf 56630687948871) (lf 806225706286743560) (lf 56630687948871) (lf 56630687948871)) (node (lf 16040960235) (lf 7231763265011608305676) (lf 16040960235) (lf 16040960235))) (node (node (lf 83418980840616371454885892) (lf 3318163) (lf 9445777908613570691140) (lf 83418980840616371454885892)) (node (lf 16040468655) (lf 1135012668878323776) (lf 16040468655) (lf 16040468655)) (node (lf 51132995510293) (lf 135799618797588) (lf 51132995510293) (lf 51132995510293)) (node (lf 141303419314353) (lf 127552744914956) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 85232590957989897410068490) (lf 123158389719136) (lf 8707908158857985982556) (lf 85232590957989897410068490)) (node (lf 1515699) (lf 8412553052910864777244) (lf 1515699) (lf 1515699)) (node (lf 139103322218653) (lf 573491) (lf 139103322218653) (lf 139103322218653)) (node (lf 1153058410315284712) (lf 140747018862606) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 122606352326811) (lf 1008913530458210348) (lf 122606352326811) (lf 122606352326811)) (node (lf 11658630516849915559964) (lf 8265096202707324796972) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 13134604257418583777378) (lf 1112518865902731368) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 70926889394241) (lf 84667764621338) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 25840603750407) (lf 3326257) (lf 990888681219342384) (lf 25840603750407)) (node (lf 89464347826477860678582280) (lf 1144050657881211000) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 12175328519692063621130) (lf 999897532694511624) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 13429788191944845590572) (lf 8707529812508821061644) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 954862087519273109) (lf 3195245) (lf 1062970465587003462) (lf 954862087519273109)) (node (lf 11215908654132681343016) (lf 139654084034686) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1098995421161226388) (lf 1112510064575086618) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2007219) (lf 81373390077966) (lf 2007219) (lf 2007219))) (node (node (lf 15944730714125) (lf 1008913529116033048) (lf 15944730714125) (lf 15944730714125)) (node (lf 4362543157) (lf 8265105201110486532124) (lf 4362543157) (lf 4362543157)) (node (lf 69825498701855) (lf 135805658841158) (lf 69825498701855) (lf 69825498701855)) (node (lf 17114816699) (lf 7231916391796985692180) (lf 17114816699) (lf 17114816699))) (node (node (lf 8191210140077751713934) (lf 954870335466537012) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953575611) (lf 7084387492795500675124) (lf 12953575611) (lf 12953575611)) (node (lf 16443613413) (lf 81372987424776) (lf 16443613413) (lf 16443613413)) (node (lf 141304224751809) (lf 122056126218266) (lf 141304224751809) (lf 141304224751809))))) (node (node (node (node (lf 1409392645) (lf 3178765) (lf 107762877497376) (lf 1409392645)) (node (lf 123705863954577) (lf 963877535526600768) (lf 123705863954577) (lf 123705863954577)) (node (lf 141300197744817) (lf 9150593972437638709312) (lf 141300197744817) (lf 141300197744817)) (node (lf 57731273498665) (lf 8560172030501967134728) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 97317584773263) (lf 3547567) (lf 107757508804676) (lf 97317584773263)) (node (lf 15704998062) (lf 810734804009386014) (lf 15704998062) (lf 15704998062)) (node (lf 5436465223) (lf 16577036300) (lf 5436465223) (lf 5436465223)) (node (lf 13503584176538449985582) (lf 792710505600253964) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 18143619751945) (lf 3539321) (lf 1071977664975962192) (lf 18143619751945)) (node (lf 132503030800529) (lf 1080950782456741916) (lf 132503030800529) (lf 132503030800529)) (node (lf 16846135515) (lf 98418102419504) (lf 16846135515) (lf 16846135515)) (node (lf 16980582645) (lf 8560081961807954444302) (lf 16980582645) (lf 16980582645))) (node (node (lf 121506572230805) (lf 878297595452440606) (lf 121506572230805) (lf 121506572230805)) (node (lf 1531963) (lf 1080956280149180446) (lf 1531963) (lf 1531963)) (node (lf 70925010329693) (lf 135805524607056) (lf 70925010329693) (lf 70925010329693)) (node (lf 1139548161054703836) (lf 1044916484390387732) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 2751668233) (lf 3408153) (lf 999887084515360800) (lf 2751668233)) (node (lf 8265006124671490523280) (lf 1008923977362178134) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 1728707) (lf 9372063005305799114848) (lf 1728707) (lf 1728707)) (node (lf 136904835899561) (lf 1152996279988125704) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 14161191059) (lf 3391829) (lf 122058944790596) (lf 14161191059)) (node (lf 1433647) (lf 1116987275252531244) (lf 1433647) (lf 1433647)) (node (lf 5839167571) (lf 135799216144398) (lf 5839167571) (lf 5839167571)) (node (lf 9372026984762365821102) (lf 1044912086343794700) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 720660063086346376) (lf 125357412614155) (lf 140752253354076) (lf 720660063086346376)) (node (lf 3825639445) (lf 7895981168451274506268) (lf 3825639445) (lf 3825639445)) (node (lf 12839492374438441861148) (lf 1112511166905303108) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2089207) (lf 9530114062) (lf 2089207) (lf 2089207))) (node (node (lf 34636831121423) (lf 963877533915988008) (lf 34636831121423) (lf 34636831121423)) (node (lf 8389091373) (lf 1080989266169593896) (lf 8389091373) (lf 8389091373)) (node (lf 123709958095008) (lf 15839158380) (lf 123709958095008) (lf 123709958095008)) (node (lf 9445881521099733975230) (lf 8560009910810986151962) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1206988890263601156) (lf 3326241) (lf 9445732852826087604256) (lf 1206988890263601156)) (node (lf 11745419399) (lf 1135032463510175844) (lf 11745419399) (lf 11745419399)) (node (lf 4765294601) (lf 806241099449761800) (lf 4765294601) (lf 4765294601)) (node (lf 16040943843) (lf 8117206980551277395980) (lf 16040943843) (lf 16040943843))) (node (node (lf 117108257235091) (lf 3514795) (lf 127550328799302) (lf 117108257235091)) (node (lf 16040452263) (lf 131955757809750) (lf 16040452263) (lf 16040452263)) (node (lf 12544308434414017740820) (lf 999897533499818004) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1153054011731804336) (lf 8191345237617185357836) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 102815008776339) (lf 16107307075) (lf 8781713156148537688168) (lf 102815008776339)) (node (lf 2023609) (lf 7822284264148849655836) (lf 2023609) (lf 2023609)) (node (lf 8265136760400524181660) (lf 120952453644339) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 1153058410315186360) (lf 8707908115977032499214) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 122606352326799) (lf 1135014320024813612) (lf 122606352326799) (lf 122606352326799)) (node (lf 11658900736126092673052) (lf 1080981569856520236) (lf 11658900736126092673052) (lf 11658900736126092673052)) (node (lf 130307766132963) (lf 7231754255613330292744) (lf 130307766132963) (lf 130307766132963)) (node (lf 141304359002361) (lf 1044919782925189146) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 9961593105864873598986) (lf 3473717) (lf 11811815472) (lf 9961593105864873598986)) (node (lf 15637749927) (lf 774702708455473176) (lf 15637749927) (lf 15637749927)) (node (lf 1925325) (lf 1071955126732570632) (lf 1925325) (lf 1925325)) (node (lf 132507057823917) (lf 7231817308207136849932) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 2080563219) (lf 3342701) (lf 1062971565098647622) (lf 2080563219)) (node (lf 1369129474381414440) (lf 8264843990133075312664) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 12618104422856248672278) (lf 1112485875721568288) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2056403) (lf 7231817309306648477710) (lf 2056403) (lf 2056403))) (node (node (lf 51129237069837) (lf 878288799225069596) (lf 51129237069837) (lf 51129237069837)) (node (lf 4362543145) (lf 1080987066340999196) (lf 4362543145) (lf 4362543145)) (node (lf 105785658228184424664121374) (lf 655411) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 70926889492573) (lf 882786896194338836) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 53328528793625) (lf 1035935128759353396) (lf 53328528793625) (lf 53328528793625)) (node (lf 12819325103) (lf 8265006135112823734324) (lf 12819325103) (lf 12819325103)) (node (lf 1892455) (lf 8191047997842755108872) (lf 1892455) (lf 1892455)) (node (lf 141303956250849) (lf 8191345245313766752282) (lf 141303956250849) (lf 141303956250849)))))))
set_option maxRecDepth 524288 in
private def p38605 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23dc4918871093a11cc97892e925da37849618061253e05f400f816d1c4e37ec6f992f3817a1e82976c03101360232974d2ed00624ba404952f1a1da3ae4977c01b25854bb617680b125d70244974c2bf25cf105417d52e587b64b8e1cf92e18cc60a7a96fcec1093a11cc41092c900c200c40c4808d013640d296ec18900c1234625090ff11a205b40c081931fc23e4c96dc0bd25b3149c0b248d1a33a3b042528f39093a11bc29f88d1119a235c49188fd10ea215c17d82ff057e024404a80971c5a4b4401f820ea33b11cc237819523394b5e33a90eca5ab155c5ea806515ad4b3e23892cf21fd4b4e24b809723994b462389035259f0a9433a52cd8b2a3074965c6ad0db94b2641088f708e219d47168ec1258f006c02f52c588d23892961c47125414b063a1873f0b314afe23e8479257b1d0c39f858ea57711fc16e8298a57311cc237847b25494ade1448050a56b077c94452b3867a093a958d035253e3a4a957c1df03ca3eda956c17124de02d491b484d920a2132955cea9215211fc95551b982a6055407f91b9039d4aae1548061103e2484954c84902a60e7c172829ea54f1ecc2ca52a582a202cc00c52a385ae0a6291dc8f511fa248446b8849104e48ea950d29300bd4a7e3c282a9032a4a7633a917500c14a6e93388d0a53310842128372a52f11ec94ac33b00314a4e8ba8674a52307648b7528fa26e16ac825528d82760132945c4a121d14a261728092a50f04641028051250b099c17f52838efa19d2940c8110d5e202a93fc2e5011d49f646b8874a4f7074c0b2527983be164293bc45b21e149d624c8072a4e70a3c09c8050a4e3123c275844ca32f12548cb526f80aa007c0c1805ca4db013c0268399028107660ec81dd06e549ae12b9160a4d3007c03191750ce5499e46b88fca4cb124c0394597873205122c9c5970906164a356c6ad0d461232931c10f0a0d21e639f840310f11efe39f87bea4c31dc43cc525f87360a4292ec33701ca0e3c1a4525b8b6e158a458c8b108ed4966414889b1175495e1fe842a903b244440e475f8e7a1d7a92ac39300a148369068928a4a720b4928c92311ed462639e9188a49f0e748c4524d8c82491a925c3fd0fde10c2924c92b1251491e39e839b0eb1491628a81c502a1490e116842ea48308a4217523f816a054291ec8a500bd48ee02e800502a148e602880aaa46f054491ad179103d48ce089923189861422452c8291136229246ac8d5124222ca917c91910f92236495888ca45b0c7c0564f6382fe3d8a31bc637245141e684290792457116c836522984ba184a913c5df0e11479e39e839b23cd489639e863f0eb1488e39e91e6a4431cf41cd871f0c821d6290fc4070d7947d639391f4a43b0e4c1fe831d0855486e074855ea4331cd438891730e9a230e90688c2a3730d548dc8852a42f064c74252158e7e1db43dd5213924e22fa908d1ff0251483e19b838b0e560d22906c92b122547ee1c3873523f521964858864a4170e2c12752098d021e72903c0cf0a6a052c7b552059232245a901c7270f35480609591ff902a24728fec76d0f3147ee13b874d23f32194485891aa3ef0cdc1c58348a3eb19f43cc41f390f624520f7c1ef06d207ca8f9c3190dc147c64918856913b1cac3cd4817902e2272420c919108123c648588f0a3df1cf4390888306b61d628f6c73d0e4a0e443ac483f924e20fa8f5c83d024d47a643d883e91071724309487b924e21ea43cc7770f7d09ae1bc832f04d621e41a048199032220c1aa48639232218a475c92b11d5479e38f8758908b1c041b94843870a09dc09588651216210a40ac8151089479619c873f0eee1c228f1c92b118547863b687bca3bf378c6ef845b1bc1477632e8298a3b704140a1483b920a20ea3d0c52102c91e763d086f10f3947663a1810b0986141a8ebc73d0e4246ca8eac73d23a946b6394879e88671cf48d641478de21bfc27a413f828e0d7409f442f88660d6421751d587361c8c3ae4c4b984e312c3e58c4ca3a70694275855ea3a3075c8e7c0bd02c947360d3806ca3971cb42fe51c987320a428e3c1a300d947161ca82190289470e15e849900dd228648888a0a3830d9c21545038e76140a8dfc497035201b28dec3970ebd46ee43591b99232221227dc73d09f546de249806e89f70e6c3af44f389e61bd427d51b58de21bfc2784931856e01ba436c931121621b230ac25d0c2946ce1cd875ca36303a427b51af873a1d7a8d6c39d0eb946ae13085c90c2146a63908756a34f0be48d2c821124621c28d1c16d0ac9468616b86bca33f1744339519d80c214fc8cdc8252333241446744c5898a1c228cbc65d0919465609a80eca327148c3845191859201f28c7c2b50d154636293848ca3171e1433b405f80aa017a8c4c71f0eb501f602b807ca30f0e5421848a79242229a43cc35510f224ac4415185850a013a8c1c11f04114606017807ca2ff0a2c02747e388121db43f1517d903e20ae490882aa2f704cc1b95179924221228bbc84b124620b28bac8fd11ae209a46ec8df11b945ce25f84fe8fc71cfc2c287e30f7d036e06d8018a2e3100c3bb83aca2df12dc049516d8926113a8b5c395044a050220dc3e70402106a8b4c73f0d6e459e1308616a2cb312430f8bc2a2c7042c28351618b8e180a3a3c7350e8d2fb639a873917d9) (ReplayFast.packedGroup 6 0x43cc8df8f9098d70b94970485b88e611bc0b8923a90831ecc28d8497035216d42af92e90b1d047608e928a8dc70ac4039426d8d961ebc35f411d91a206dc25284a3260611c40f28c6b10824b2408e902d082609b40b98fe11fca19d42d788f71246215c438820d007e0bfa136c41308e209b47f08fe50cea16bc47d820b0747241442d426d882611cc238846f04da19d447a88f71242248c424887102a60bec1cf82bf0743198c158829a84db104c25084a308e611bc8848d711ada16bc105885710ba248c46b884b112a21d449b815302a20f7c17d82ff0fba0e841d180b50172095413687ad233a1b8a420c4a509464c0c46881b703ca31ac701841325ae4cac0b98840a65712742388fe11bf619d4018809511ee023c49182bf265321c417d4841893a11c442086751c5a4c9e018809524fd4c96490886e9083104c25184a508e611bc47a88f711f6248449189051092215c438889702a6054410382fb05fe0f7c1d080b5017209541bc82cf0252210443552d791a206dc25284a326064b5c990c18902e63a0296bc47308e24b5c740929d1fc14b5e23892d7263f11cc23792d1a63a23d2701c8d1036e31ac24e847308de4b4470192af00620b9404780951d262bc60be923a823b31ac3d9811d263e104c25284a32606127423893210cea43dc97e8af110e24c8e49188cca643198c990531f91a206dc635847308de4b44957902f11ea060498ec92110924c6e0a9887385ca4b8a08ec8d103ca4b2425284a3260606dc63587b3093a11cc238846f023a19d49688fe1082605cc97e887110e6248c482884b112a216c0a883df040e02cc05a833d02323e4c989c1a901d94bf617d82ff057e09bc88192f78d9621f633186be823b125c3d9849d0a3616d42c7874303d207940db88f511ee23ec4908923120a215c438889702ae104c17d82ff04aa09b408e816d02e606142af92e91ec9047610383db07be047c08e833107d61b8c48c886b059d1b8e442887d06aa1b8c1a0415790921d0c28d81e9036e11cc23792af05ca4b8c0ab8153016a05b47b7855f25d3139428452c9807a1294251930318d611cc964892310e24ba481a8ec10826062417d8061057e209c46b889925c94ba6238867525de23ec7498e81120a104c0b992df912e35de17292e498d7128c87748d1894a23447984af188de4c7a468c4a509464c0c97484a1093a11cc23888d125da2bc47168e291c5e31ac71893090b721ecc71385950b264a7c2918de1012e023401b850895e3234425284a32606128424e8af11aee43fc88092ef1d7a025c6bdc2e501212bc625184a1094a4c0c97492fd05da1274238910b221235ec3ce92f70cea025c47b809115ea248c15f86e10d561abc438861915e22bec17d82f904ae181c1f487ab11df23bc8cec919125d35de25184a1094a4c0c97488d125fa12742dc919d012e02340488039006e0afc172847308e211bc6bb91071aea4a6433a823d047623d447b88f9023205b40d181991242248c4888f951fc621244388839016a007406882fb075e05528cec4a3093a4b7c3d985950a4e4c4c76090f709764672989c47108de19d497788fb1d763a044828181119e12ec29f52fd893a4b4c96f92f7260a43fc9778ebca5ef44249778ec4a5bf441c9778ec291a31294251930325d2128424e847108de4b7c02d92fb11a24bf471693090cea4c6c71348d1a51640b420984a509464c0c974847108de4c4c468867511f6241446792f7263e43ea97bc471094a128c981841311a219d498e849d25ee1ecc2ca848b2641234687b85ab11a14c86209849d08de23dc47d8923120a21c446782fb05fe0afc13786bf0d9643d498fc5ab25f14bde20984a509464c0c238859b11a219d447b892310ae21c417f803f25ee083a468c4a509464c0c46890f6a63b128c238846f220e43e433a931b8b56063498cc8fb233214fa989d02d08261294251930325d24b7c24e8471092e146c989910b221219d447b892310e20bec15f93178126005498ac66309194c4e24e851b2582104c23893070f661edc8838d750cea23dc47d8923120a21c444b82fb05fe0afc1338093007200dc1b99311067a0d0c1ef81851f294c461588248a5bf0bb424e903108264b7c491887105f60afc987c091261b024c985c03101614b7e23888f70cea4b7a984ce291c5e38c4982c51b0f664c12818c4a1094612742398471207240c481b92b10f6640bc983c51b260b16d42ca5303a6060a9479c530385420a94883930185ca4bfe3318298a5fb3c3474992fb1c054ba625292e91e614bd62528f30a5d71ca43cc52e9a5d211c4876867511f6241446788f7124621c424e92eb082a0bec15f8091012e4bd297dc031012a023297ac871093a11bc20a82fb057e02440498095002a00dc70185af25ea389c97cc18d0a7d4bd649a8e030b5e1f743d18c6b094238a424e84970a364b142cc8e150a12138c22652eba5d211c4876867511ee248c438849d25ea025c97552f1887a124c97852f585da1f14217847121da19d447b892325d221c424e841505fe0bec13782bf0122024c00a92f50f3a2f540328b6725ef439c0c6902ca5eb125c01e90eb258a4284978c5f3089d4ba623890ed0cea23f446b8827094a11cc9748e592586018494f817d003e05b47998f0125e63bca974c47121da19d447e88d7104e)) (q (ReplayFast.packedGroup 6 0x127403a81df25da02340488e23007200dc15f805f2532209c40f88230476235c490891102da21d442488390ab135ee3c090e5091e427c01085b708fa1df424e847100be209c40f882311ae248448888fd10ea212441c919f21be35ec79784b121c64a9c3d986cb043a20326bdc5b70ad211f424e807503be026c2ca8e231af60bec1e685589af7354423f847d057e024c009829f22e2066c0b245599aa6353c23e81f90a5a1df4239846f05f60be420783b5081a0f1c13491b91fae066c2b092c902ca134405980d683b7127425284a303b6156479c910703be35ea2acc1db09461294247847d1ada047424e847308e211bc3c085591cb23cec79e8f23254e00840db81d700be3c0440f817d247624848cf88491e6e48fc3658ef31d27069454b4559893a077c976855883b7129424781db1e7242a404d84691c59076e25184a50b6e4afc23e811d0efa12743c08e931e763cf495387b30426076c2c792310ac13a4e04d85589d033b149538ec28ab312742518569023a1e040ef85592611380e23f824f067a4ce41eb4559893a077c08e8781091e1564982846921591566251848f08d242aa0abc15726c515561c5842882af436487684a50946146c2aa811d0efa12743c0855902ae32ec79d8d759e7a16d445fd3050f661574919858e82af12946ba84a31ada04743be849d02ae380c20988d1104e208446b892310ea215c17d82bf117e02422acc11d0f02128c2aa8d6d0efa0bb424e80ad016200c40ab85591c07146c64a8ec51d8616d498287b30ac615740f281e90b1e4ba40d54559882612946ba849d255623420abc4a30a3612748188e93207240dc9578af10b6a1ecc40f858f1242055a2aacd6d023a1274238847f091e155425284b1095e438475b902b213e438c86e878111a2104c87288270f66235c47e8875233e0bec2ac90de8aab4a24247847f1ada0474176849d08e215549b0928b21c23adc815909f0f02234420990e5104e235c47e88750ce6467c17d82ff0b9a437c15f82670d961afc56a87b5241610a22aad2891ada1274239847108de35d42aa8d5521c23adc8158f2f00c2104c41388d711fa21d433982fb05fe173415f82670122023c0db81eb03ca07a401c8fd7049e4ab495c8f8a8aab35d423f8d6d093a11cc23784a30aaa3ce4760910700c235ec40f81b703ca24849548fe09aeb380c78681891cb1155608e8781091e11fc6b68555152e35d49528f0c9aeb0bb42098a8f085e201425d8a928aab04743c084a3091e11fc6b6849d08e611c42aa8f0d1cb23c8c79d8f3d082601843d9882711ae23f443a919f05f63cdc2acc2bf26b115562aa92bf0ab204743c084a3091e11fc6b6849d08e24a942098d751af606dc0f581e503d206ac74086730b9a0b94047801300724ae40798119040e217446b887505fe4c7e133824ea5730cdc95c4d75893a11cc2388ec31aea018441388d711fa21d433982fb05fe173415f82670122023c0f581e503d200e40d5824f25730d0c1b952a5894640c481b92af036e4c7c172935aa5134d8c17680ad091e11fc6b6811d093a11cc2388e032512438475b909f0f024d5c95c806121ca209c3d9930511ae021c47e86bf233e1b2c86f528985da02b470180b1006235b424e847326ba128c17680ad1c0602c4018848f1ada04743c092b9251206dc04381e51d0200c423f8d6d093a11c49525363a51643629b0d35f21c612b486e535f89461284880535da06a3b0420980612557209c41088d7124621d442b82fb057e024c45fc1b70976082a41fc83f117d4a9687887b3254a1afc7e486cb233e3f7a952c47108fe11ec24e847308de1ecc95586bf233e1b2c75f8061103e248442492a4a6b71274238901b2072467c3d9903326b31b2c35f5289893a4a229abc2ed015a02c4018849d08e611bc2518eb7205601842098827103e235c490887510920bec15f8093036e07947eb829f073e054a95cc2ed015a02c4018849d206e3b0c20988d1104e207c46b892110ea212417d82bf012606dc0f292b91fc54d5628d930523fa16529a9c52702cd4a9e2dc92a6a6a31ee42ca534fa1fe4a7c879534d88e611c47629109253e43ea6f0c47308e23784716929f1c4d4d2e3d986bea6931c7c3cf51d3891e474a9a3c4410e114d1615f933ea68704640205341a20e4cfe331933d85620a6299dc923120a198c438889705f60f6c15f9339873e0a7a99bc849247d4cb60cc932d00d92256438892311294cd61ca8428a667167c29f5331872610aa997c47308de23d447e892111ae21244138151000a018a996c47d02c948fe239846f247d4cae09a804ca6430afc98ec40b05f54bd6030931d103d3a0623988fd263e235c740882700c14b762398471220e3b0c94f90f8823b047486c4f919f2219d296bd2e302a54b3e245829ea5933f5c7c592f321b5467626885409f6f149c0b54f9191ee23ec491890510e2225c17d83db057e0e7c7b7c2b1052d39be0f292f29c07380c0f293211f6e05f47494e0382da380c7499321030a149c8e78e6e9c0705b40c4819502fa063c8178fb725e63dba6b8c905112d35b615282a31d8120a644d8828823b047497a4af188e605f403048d188e64b7208ec8d1036e1284251847308de04740ef81d322024b3c7ee88f5124221246b68af11d7935b6239846f012e21cc0a9818102f2) (q (ReplayFast.packedGroup 6 0xa9423888bf0cea23f446b8827207223dc4918871093e127442d93050f1606dc0f581e52562104c46882fb192e0afc1d692e081e311cc23788d11d0605cc91f815107be081c73880b3067a046407852b19d2a3ee40be932ea07312a424f904511a23b4242dc11d0952127c42d92b0917f047425484ab094e127c24e877d2072125c45f90390efa04746bd92b8a57f05b40b985630a423faa6bdc497054a12a424f849d0a363cf42b1855d208a05b40d481a108263e8c7f8851b0952127c24e92bf1c7a055c22f81b7217213a42718d7aa57f127497d8f97036e0afc91f82fb264a212281cc77d023a12a425584a7093e127481c92bf117f32fc7a18f490a3622fa95fc11d20721df4254849f25624ae6253849f221d4ac624e8f3d222940e63be82a5095212ac253849f093a11cc23f848f25623d0c72d8f491e1e3c943d9818900c240e44138f4511ae1b2c43a925aa5631df4253849f221e216e24784a9093e0bb424e885b1da23aac94486cb255f1174766485b891e12a424f82ed093a4ac49829289036e079436582a5093e11c4957901d1f9642d420988d110b6209c33988d710ea18ac17f52af854a11c4010805f104e235c47e8875113219cc8cf85cd2082104c0c482fb255e0bfa944c7b325114ac61528471208a104c0c488d1104e235c47e8875113219cc17d82ff0b9a4abe15f82671c054ab6083926ca55714f4954d32311694a960f292daa52323dc49188b4a51320344038397085207ac174859509161afa92dc80d26421afa91dc2bf05f53cf698281e91e7948ce1728663053e4c3c35f81e522e148c61a28708a417123c8184837924620da8e2c3690851440e87484af1e6140c621e90310ab943d627484e31bc142b608391c4a15320941d1820ea07311cc2388021233e45d4031503189d2138c7184ef38e8648ca6bdd2c10b22142408792c10b22165428487b106ca04546bd4e81922220e2716d20511b5231648c88c49afb1104332848c8977199c25d4d7b8e122176220801889771994384411d823a43620abc11f247e081c424892110a904760ab811d093a129425184a109763a046bd885d1de61df404b81df0122023401c80371c5a1e146b98d6f220e35f48844e2d83be35846b290f921f635f694c82e90b721ecc405823d073a0dca6bdd0f30f0a43fa42ec11d094a12ec7408ef309464c0c0ab849d1afa06dc6bd903521ee441c88484130b5606343d982e503b63e5c42e8e2d11ae21d497e4f97806202540474d7d823a129425d8e811de6128c0ab849d25f635ec88391091c5a1ecc23691030d96127443ec2e510f935ee3c290e6897712842528157023a1df424b84bb034e35d49698f349aeb146c92d44bb89764a2a65dc031012a013a578c8bb10bf226c42f44bb82ae125c25184a5023a1df424e851b09763ce465d8f3b0f0235d225dc4a509464c0c0ab811d0efa12ec0db81e503d22bc43c0910705ca4d02578c51b092e0bb424e8d7b1e7a10bc81c8d791afa3f94209817315e23e5c0d48565130e13b42728e319bc21232578d23f10922484437885505fe081c1338119023e2bc47184f3d8a3616d43d9855d0b1e3a4e3a192309bc3198432f87089af7146c24b910b206e3f8c2da841302e6158c0d48f95247e2124490886f10aa0bfc10382670232047c7178af18062025402544bb823a1df40ab84a309761e04883851b15e112ee28d84bb15e3125c24e82e5262d12ee24e84a309424bec984851b092e442c81b85b50826158c2ae816d035206842688f951fc6047c05a801d01a620e448888590976083a0abc11d093a11cc23881571af63a4c25284a309422bc474092dd1de64d3479e81df0f663c04976848b1bc240c494f82e50d7e1b2c2369102a063127417286bf0d9611b487a4f3d88e611c49a74f0183be4a9a779c7810f0643da749d0e10f0a436a578c11d02ae35ec6b682ed093a11cc23784a509464b74578841303122344413881f1042235c490892310ea212442b82fb057e3a04945930f036e07940ed85ab25ae3f6a740cf390f0a3cca6bdcec10f0a3aea578c47308e24ac481741db8826082a0abcd6d023a055c0ed8e8126c24a2c8708eb721ba12bc797878121ca16ec2388e93091614846bd8fd7213e2bc441388d711fa19cc2e68487089d3a4e3be847308de158c2ae816d034a066c2688e929d0335b43be847308de146c2db85630aba05b40d2819b09a23a0475b8e939f163a4c7eb4e818a3635b424e8473094a128c7408f391cb23cec7808ef30f02018479e881f254e24840db93369d03128c6b6847308de3a043c08ec11f263f84749c061003e02d440f88231242244442488391d253a0624e81df25da146c2b4847308de3a0498480610036207c41189211222212441c90a9260a3e5c8188fe4a15311cc2378f951fc640c605a8e9382aa0eec06b41db82ae35b408e847f091e076c9b0928b21c23adc86e909f0f0212bc8728f2f0b7635ee3c090e5004235446aa877d093a11c402f882711ae23f48cf90df0d960b9435f86bd0f6a182c2ac835d006e4a422acd29906e61d5440841db891e11f40ab8d6d023a127423881db21c23adc84f8781004243946bd85591e5e12c402f90e3104e207c95388d7124206dc0eb88fd10923f5c8cf817d247e437c7c586cb1d251566247909f004235442db92bf0ad2) (ReplayFast.packedGroup 6 0x3fa21f5c11d093e12a405c83eb05da1274172930e8d4b06240c68ec887d711cc238911f253e3b420fdc47308e2410c81e929f1d2902e605c83eb0b86047424f9113023a12ac24f8f3f023a02e41f58c990b36127c0fd81730d4a07947f346a5830a05cc0b682a50826146c08e84a9093e127423892c108ae1a843c0867511ee23ec491890510e224d444b87dd0f46166435292d70f42030c06085088d4b234419e887307b11a867d292f31fe5115e7f892f31f4507ee08e80b903f60fac176842f1932104c28d84970952127c24e86b50d4a160c60d898716ca2d8424684570d422d8a60dc497093e12742ab91170f0230a45158c1b091a115c3508c248d4b104c28d82ed085e125c9608da9130e2d9424692cb0d4a19842cc8093006e142437a84c30f3215926d4c2a50826445c3c092d49933127c81d48d185f60afc0498013006e4ba407a43eb823a02e4253849f0b6a443a0fdc59b0956127c17683eb0b6a10bc0fd8e5b1e8e3c3c0568f4b0312104c54787810aae2b5a0fdc59b07d616d424f82ed093a39bc2098c991d9e0a8c0c481fb11a1326624f84a90b360fac2da8e6f082612ac176849d08e20a9464c81b703ca36a43c0867511ee23f449188d710ae209c46881db1b5b05cc7414c99885e4c3c64c816d031205cc0c28e8325e639c264cc2e50d6b44d436e878116ca155c61443eb8956129c24f82ed093a3b2c8928f43207e0a9c0c48413207207ee413882111ae248c43a885705f6082c0abc2bf036e4c3a05cc11d095212ac253849f05da12742388157085e0fac24b80b91e863d247a38f0f1e96146c15284130f0219d447a88fb1242241442488970d6a06dc0fd816d02e606142b1855f1e063bd439480bd0f321dc40b441fb894e127c2558f430a3612a47a48cbd197e125c24e83db073e32640fd8f029933129c24f84ab1e86146c2548f49092e127491f8ef50cc606a44c3848c8d6b146c24b85950d6a0f6c0b685630abe1ca49aa46b5892e0e7c33192e1091a1abc51340b987d6125c253849f08e202e48949125207e1e0420a82a50cea23ec48288970d6a05b40b98185257e3fac7ce8521017a157c0b4872924c11ad625384a9093e35dc89341fb83422d9c4c381690abe123406187291bc102e61f582ed085e12a424f80b92262410c20981fb0d670a8498041fb893e12a4898851b092e1274239846f03f606dc0f28fef02e61acc3be887307b6054c8bc88928d67127c25491311b3e366c24b849d206242dc22f93271c7507ee2ca81fb0d5e1ad4513848c8173146c1f5849705da10bc24f849d08e20a9405c84130d6619d447b88fb1246241443888971b5a079464c816d02e64b5c2af91bf09d602547e5845f1bf9326624f8c989e7b12a424f8ff1247e3e8a64cc413092e0bb424e8c990dba4b740d48b67130e157c24687290cc21e6264ccc9915a936b6176923b03f716540488093002a4b3496581fa99334b245e946b3892e12a424f849d0efa1e046d791351b5640c485d845f264e38fa05cc2a50a360fac176842f0952127c24e8471208e41143c084150cea23d447b88fb1242248c482884910e224d444b86b3036e07947dc849f1a1a125c24e82ff05f60afc05c8f9702da05e4702855f1ee213ac22f901c8d67146c24b92fb0b2a38143d187db0e8a146c2ca82ff05f6099c13782bf2082024c00a848d0d5a1acc61486450e4e4d521f5c4ab093e11c464c83eb1cb63d1c7878f4b054e1e0494988d09933129c24f84711d9644a489282a70f024a4c81c43eb895212ac24f82ed093a146c737841307d621066cc8d9d1d9e0a8c468882711ae21d417d82bf261e06dc0f283851fdd0fae20984a90956127c23882a51e7a06dc0f28da90f0219d447a88f711f623f44908923120a235c4248871112e209c46882ff05f6326474181730173095425484ab08e611bc1ed83df06620de41f58151017221026d4ced31b5a36a41c28ff29e7b0a9420982ed0952127c24e8471261e165415f8f3d0f0219d48ddc8f712464ca279ed1351b561abc9194e6f88e2410c8238e95054a1e0433a88fd11ae209c79e816d02fa063c7dc8e6f1ee13cf62398060917f10f49384157823a12a425584a7093e12740ab8d991b3644946ce8f472262410c98281b703d607947f783851d9e125c79e878b10b70eb4635438582e6104c239846f05462344413881f1042235c490892310ea212442b82fb05fe05440a9820704aa0fac05c838510830d548dd82ce82af047425484ab094e127c24e8471054a22fc33a88f511f624844828849112e216c24b8157197e32f47a18f491e1e146c3d993050826163c0db811310823bd40c2923f07b63c0c1cf81a102d2158c00b80c30f2238c20abc157257135ee6be870882af11c4152867511f6241444b88f7124621c442b88f512422124254849f093a146c6bd92b102ae1ecc982858f03ca07a43a1884125bb4b5c20982fb057e4b9296bc173030a3d9a0abc413093a11cc23782fb057e3e5c71e92d7036e07947f8817302ae05441ef82071f4602cc19e811926254b5e98380910fc21f9460e81fb97622f4c0fd92c980ca2d92958c4a9093e12746879045260a06dc0f281e91f7221047b88179247d216e23882a5117e19d447e88d7104e0474255849f2072216c72d88d11e1d40e6253849f1d96234481f485b823a)))) (q (q (ReplayFast.packedGroup 6 0x4bcc7ce4559903612742db851b260a16543508558903705b4767817d031e3fbc9798fa08d431acc24e84710f0219d497788ff0d421a9644d88768d43325c0b686b305f60afc049801302ca45c4635455982da3b4c0be818f0d41115e24e92ed082a115c6f18e371c7e06549828e3488af0f3420a86b3093a156422b86a525de065488e46a59d923b4c0c08f010a4e3a0a2accecb25de449222bc49d260a3b4c977913283f7127405c92ed023a127c1a286b3094e11cc23881fb1bc638dc71d8457253e38d222bc49d25da11cc23893051c7e1e0494e41fb83f6047424f80b9068a1acc25384570ab2446476591250f0a4bba2acc11d017207ec22b849f068a1acc24e84730ab2366c6cf911d1d9e018441388d710ea226417d82bf012600e401b92e50f0644cc94c881a8ab3047405c81fb08ae0d1435984710d4a127c24e87810f0a206c6c4912108423c04293852510b5115e24f83450d66129c24e847308ae3b2c6c78d93224a4bbc030877d0f02209c89488d70b7621d417d82ff057e09bc0499123007200dc3659299101a1ed42ac4457893e0d14359849d08e616dc28d93052582115c6cd8ecf00c2209c46b887511320bec15f92e50efa482c22f90b688af1acc23884570d4b19d447b933b11f5115e24f849d0efa1e046d5845683f7127405c92ed023a127c1a286b308e611c435281fb1bc638d494f8e3a83f7047405c8345093e1acc24e92ed0d4a129c239847103f6047405c8345093e1acc24e92ed0d4a10342078415081607e425584a708e611bc40d88391b32367476791330f663c04030848b0a4e209c40f8fef11ae24844398875109246e413482f908ca0afc9ac912a907302e408e849f093a4bbc76985b90f663c0429288410f3e1c7c41c880e9083203441cc6cb08ca3b3240dc49f0efa206c3c291330b721ecc40686cb08ca44aa40dc49f224216e43d9880d0d96119488d46a5882a129c24f849d0d4a38dc9828e3e8d4b103420784150816129c24f84730d4a3b2c892912925de006c2dd80610efa0ed440f88211046248449189111092206c41c88411fd6066c29085610f4208e426880b3017a04640698f9c9083127c2538d911b1a00a40fc84ab08e611bc8dc815504d202d402088411f391a9620a849f093a16dc28d9305258244cc7698dab25de1df422bd20b08be42ea1a2c4a9094e127c239847122623b4489381df253e447c1a2816d02fa063c22b434588e2127c2549131054a3b4424e84a7224e077c9768e3d0036017c41388d711fa19cc2e68823122220e441089231036207c4908849113221d49778781226a11cc94f911f260e1ec43db851b0b6e16443be8da71b461a9417d82ff057e099c0498039006e093c7018373068a15746be84c30e111a9625384a9093e449c2db80291b4236940fc84ab08e611bc205840f076a10341e386a52372055413480b500823e8c420c119034a08e2352cff103361e8411c84570166046406843eba63219d21d0c065155103c648686ec8173047425484ab094e127c23880b901e2446489391251e8640fc3c2818d054a104c35240f1823a03c424f9112870b1ecc97b40f181e202e408e84ab093e11c423782a5070a104c1f581b707423d043c2818d0cea23d447b88fb1242248c482884910ae225c46783df07b6150419e84d11082234477a80cd040d23460ce80bd01e921061cf84a90956127c7a481b708e611bc7818151247e02cc77a866301e60a7c083840503d90e861f5849f03ca0e840b9818d1fd10e861f581e5036e104c152849f08e22104468867511f6241444b83db073e0b941d048d188260a94176849d08e611bc3be87810f0a44847f4887302a62124490886f10aa234488d86cb2512166c10548d1893a0bec17f82bf04de3e5c71a484188260a94254849f08e611c4237911f1fe21e1433a88f511ee23ec4908923120a212442b8897119e3cf40a883df0a8202cc19e84d101e6046410343eb88260a9425484ab093e1274238846f10820fac7a08f490f0a19d447b88fb124624144388897119e0f6c29f839f0b3616b47a587b30b2a122c91d829e908305b40b98185031a1ad67f492db1f350fae20982a50952127c23883eb08260a94238911f0f0a3e421f5c3eb0d4b19d447d890525bd0fae3c2849f22190e1615280b9023a12a4255849f08e611c4237903d1e1e41143c2867511ea23dc47d892112462414424881b112e233c1c281b703ca3ee40c0931a870b047424f84a9208a12ac78780b9207a0fac1c28d7687d705b40c081931f724b6c7b84385823a127c2549045082a411c3d9840d081e343405c903d01e2129c24e846f0a8214fc268859b0b2a122c2938525070a16cc46d88d9123224ac48b89290f562e745cb87f30f3e2e6c385874a870b127c7dc840d081e12742558f0f25f6381401484a9208a342468684a708e611bc0d7838507ba46e40aa833d04d202cc002934301e50e161cf82e50536019404840f181720474253849f08e611c407881fba2323b2c94f912481e302e408e84ab093e11cc23880f11cb63d0494f8f4681e3047424f84ab017207ec20984a905da1274420811d093e02e425581fb0d4a104c254847108de0a941f581b703ca06c41c287850cea23d447b88fb11fa2484491890511ae212442b8897119e209c8ce80f0870b362c6c38ec9070a) (q (ReplayFast.packedGroup 6 0x1aa977c49300d94ba615691b6a5cb009c8c852df81e223b296ec197239d4b6e37f85088653029c1468328a5af1b0c2c985ff25ab13f422c52d1857e44ca966c51102a54b2e2738708a593064400f8062a57f19d495cc4750a7d46760cb919ca563179c2fd8708a54f149c48c52a389ae112294ec7b310194a26483869ca4e345e4288927102a149e68bc851102aa49c60078886a4d717fc934c7a30d35498e00d805ca49f123c2758452a48b009c03d523b854e4b1a09bc12f026e0dca91bc5e3246718242e542db813e0b6c25b8090a363009c03e519d817a03ba8b9c51d0a3e179c384517186e609963058264a2c3017c000807c96f32dfc2b98b789e030a2c0284da38592460260dc1c5121624de005807a92571944164869e924f009c40f882b00f9210637c8840924b01549344923803e45c2490c2ab2339234625b88d084db1984136491989664a9a48bc4b71e01243e25993509217016492249058e7249aa480c731236123a639c91608c0b1ce430246078e72181a301c7390c05112621b8448874b0cc41d244ff8e7613fa473c73b22e51d2e39a874a8e9f1cd43a747498e6a1d223a6c7350e99140639d85008f531cdc3d447ab8e6e1eaa3d6c7370f591e9e39b87a688b310e422c414f80b2053a0aac05902a9054e02c815282a301640a8407f80ae01fa1a0c32f068101e602b80788103015c040407b80ae01ea02ec05500b9018602a806080c7015403148e5832e245a46bc8d71b4521f625b887c91bf12d460d48d7893e4d7a44fc4b32609219e44f8866908f227c42348139232204a44dc91911cd213e44d884e9067226c41948a9924622a228cc8df0a31231e46f88c69193242c47440f1924e03c245ec927124922be49388e4911f249c4474869925621a2428c92b10a122b646b89369133235c44c44c1920a1302443c921110d004649080109157248448046ed921e1bb228cc8c90a31130645e84c088ef22b423b48a9915611da444c8af08ed221e454847686ab22241aa4885910e0d52409c88506a900464098010a30312ac02b9180a4531cf492752258e8248a231bc7410c6d48862659262a3c31cfc8f0521d873648928f7c63123dd220e3a08882a3e31fbc90e51af8e7a46ba8d4c73d235146f639e91bca3671cf48d951ab8e8246aa30ac7410c291eee39f87ba8f871cfc3e147bd8e7e1ef2267c43f099d1d7639e875c8eb31cf43ac47578e7a1d5a226c43d08991f0639f87c0818b0cec062475b8e7a1d6a1a4c3370691184e3a08612a2cf1d048b346178e82185a307c7410c1d18463a086108b9711042e54453887a114a228c43d08a1458e3a191628a0b1d0c28245078e86141a285c7430a153ffe21e8ffe9b5312dc6d451d78fe648828e6c2b323b946e631f91d6a2db10f48b6519d813e0b540e98091090a0a628b8c05502ee02d491b8062a2670aac14c512586e604dc821c34301d940e6155824ca063092439791f6a03b0a1c1264fff891e13a42fd84529b4f147c6d34feb8b9a09327dec3ab0e113ee623c84830abd241e46b89069f4317842f787089f23123c2274f5d85560b5414b8299090a199c1d680909e7b12d428d85b724f138ee09a8e3a9d0f1dc414e4e6f806639ba16cc41d05b20ca2742c5ff0c8d39ee142824c9c6f028471b4e6f806a0dca71dce3b01dd38fe0528e369c7b194434f486b86aa221448c886b059938ee009804a9c6f125c8e64e05891e4732701c19b0f4137f615f82989beb0a340294de38cc64a8a6d6c7850a7d36a601c82e7011d369e28e87089b4b45c443e4da3a6c2129c25491269b430a3c1b94d9f9b3e06246d64d9f9d2a05f47dc488b86aa227c4454d9d901a4d24407484b9246212a6cdc2b1260136666cc8181031a3ee26ccd03d02e63fa26c8c3930851363e332829e919b47c44664d8d8c9a192c2e486169b130a2c1274c1b8a4e079460d4821924620826bec43f0919113e21e844e9aef1afc686c29f1a130ce48b848cf944228b43e68a289147233c48288a299331abc9704c25857e4b8260dc16516c7004c046492992523b7c0c08e86925305f40ca8ffe922f074c97949118f0a19d2486c01b04de017c47ed1a505fd23de8d282fa91b70b841b948d98062012a468c7b505d21afa35ac3fb0d6a07d243ac8d7057e21d417d43ad867210041d6487790ee06240b9818d1d09225e172916e90ef21dc0ca81811cf521de74c817d1f7921ce3c1913a87d711c4237878507d5216e3c28ad69093101420092e090831bf433086130d8520e62d6853e90370ce41d646b586ba10a2350c7810f0a3d72284c7430a1115663848de10882123224ec41305f50476333870881730474255849f01723cfa239c2b1236d0d1620a83da83f70ac414e40b981720474253849f03f611cc1a281df03a63fac9698181223111ce05c81fb023a12a4253849f08e611c42378345036e077c0e99127224a3fac96986b322321e149688674868b02e40fd8097023a12a424f849d01220b9488a41fb81720474253849f068a07ec0db81df03a63fac3598ecb02fa11cc23792f488af198c14d41fb823a02e41a284a7093e127497681fb02da156422b8de302fa063c6fe92f31be915662ac9119032a3b2a2acc16d0ab23b240c081931d064b6c738455982da05f40c781950d69115e22b816d0ab23b2c0be818f1fd6) (ReplayFast.packedGroup 6 0x356422d8d32a9b7122c23e86191106114c0fd8ec708ce3ab2a6bd4d70c32220ca6cd4d9178618ac62254d98c5a189c5df54d78e8211f4a6a93cb1dae32743048da6a9ab1b8c05554d39cde0142a68c2a10539533e0fd8ed69ebb147c29082e51eba08e4a458c6aa99b19442518886a64f009c993881ea99719cca64c5cd08a1531e3e285c4a98b0a9c33a54c3926e0542a60d19b0a79159e28784a1115115862b0847d0acd01e617d887110de2084415805f000201e2a5fc171054e0182a55c821105652ac02e41118222041c02654bd8ee20eb2a5dc02128cd52e64148908a5274a4c03154b78a4e075c2c854b58f0a150299dc511267552ce15a94b18cba0a72451c8a30a8152be24c806ca95b496425e54ab800201eaa54c01f03220172a53c17f247f008402e4835823e05bc05a80d3106a20ac8bc923ea83f1264a0f54a5896e3e5aa51c249049a18ec8f654a18de21d6a347c70f0e8d1a1e343847f0d1d527e22d845f1c65527601f862d23f5526e09585b311c3211c470549981f607fc0955497842e021c0fa549587e61e9aa49c61b11d1524617481dd0121475621e848f091946e68dc91d508a1523e3319132a91b1c4c3a6548b87ee206aa44c7e1080e1abc8f054878e22049c8ff874aa90b1dc440d83ff2399520e37786fb09ed52060668126875b056c1d6547f8cae1a2aa3ec76d0f7d4cce2879332a8f7146c259848ca03b17cc80e42db85aa198c25b82db091a074c7aed33725c124864908f5ca8f30aac24585210a3e0a6414e82d310354b7e96f8602a8ef221c47a867490ff219443f5423a846473a375c6eb09fd51d62458688a8e7066c290855ea8e30afc8c0546f8916157aa36c1a900e54b2e27792caa8d7149c0ce91cea8d3006ca33c18b00b951962908168a68312cc9a051d1832e4742a31c73d0c8917ae2f5924ea8c312d40ef808c8cb3196c32c84e928bf138c384545d906622eaa2dc1b900f551663c9855ca8af17e47c85455896a1642a29c01b28a319cca27d17500bd513628888a8a897077c16d5449803e017aa23d3b90e11511617c807f288720ac43752b782724adaa20c82b286950fe0098050a87b149c0fa543b81464bd2944c28904fa006405d837291134a2444454398ee2206a0f4c1e9011950de23f8298a82b1494a0a5435805e12ac03d5433a5f610147cb5431859201faa17c48903f546462589190a85b125c0d0806ca857158c2af87290ede1c22a14c0b527e1509e3bb84030f79509629081f5284710040b44ae395ba11545715421896a079497d541f8146507615d806ea837130c27a54198926504aa0bc83311a55056333848ca47f009c91f52ada55a0132a09c0991261504624986e2a81f17cc127540d855a01caa05c4932813028c4985407892a1a22a02c1130a15500e3288672a80304640284da1850236829ffc51b232d4ff62568886a7f70e3c1a453f9888a288a9fbc0b3049e0cf406848db85ba236a9fac1e903d60dca265c4cb0a114d762d0935c976f0bcc5db53f3833e02f40b453f1837614540a853ef806e00e41b9452b88fa14ac29493eda562114a460c8c911814fa602693e900a14fae28881b9264a05429f4c28d01594f9e09c8e6ea7cb20644308276a7c71afc31786c2a7c34f6410493df874620ba9eec04d00a20a1405653d9895e4f6291fc1b9247e01ea9edc0b501a54f660e0807aa7af00bc25581b902e24f5603d917d00b94f4e32b918ca7a30e3c0a253cf8cc646329e6c299053a096c1ff82eaa797028403653c989320ad403953c7914a4a8a41dc83b10494e5e3929396a78b071449153c3892217ac22753c1a75a46026fac0a71be94efe150824ca77b12bc0e2807ea77702f400c53b981da1cc407753b78ee20eb2976c1df096a4bb29dac09b096e36a40ec92eca767026c018927f896e49fa9d8c5bb0ac54ebe3008beaa75b20b4410805ea757196c32c8708a73f12549cf53a9816a05dc48553a7849209342fb8348a74b17e415c8e7aa74702fc38453a18c4e2cca9cfc6890d1a1e4c36f539d8a560eac0b4539b895e46c29ccc2af0d114e162579384a72f0e443ad5395a6ae01f29c9c82b26ae46029c8c2b304994e3e28f852110354e3615f938b8cba0abc14c53898a521c229c3c2e5239935f63ca878d1b4e35f4384532182ee4c829b3c65705724d9a9c2c1c500f54e0e24c80a1056a01ba9c0c4b725f54d861599360a6ff2084031537d892217e4227537b905a20840305379871a0d229bbc45326eb0e343988348a6e717e42295371a2fa018a9b7c08f0426024a9b6c4030eee1f0a913c5e9244d4dae4788884a6d3023401b8372a6cf1b2434452e589624b9223bc84d08ed4d9632b86c50d114d8e16a91cca6c312442fc84530cba17d4128824d071a4d429afc51102a94d76287853ca2f704ec8bd535b905201729acc6d30bda1a229abc2bf23994d561ff881a8beb12442fa868d0e52114a9a8c0eb06914d3e394879aa69b17e49a4c68d0ab6114a9a1c28b00954d063d9858ea67702d40bd8150a66f1de41d6532f86e64ca6086811100314c9e415807aa64b2134417807aa64302d40a8531b8e5a13e298cc77f0cf119ae3358540a62f004c0265313855a378a8c6c4b323194c3e40d8d8ea613122c48c53058efe19d2981c0a525d14bf6737804aa5ef0ac403552f5855a))) (q (ReplayFast.packedGroup 6 0x102c12182a105c60afc0b6851d0a36398495885210a3601e603c8fb29cc3109428685fd0e0a4bf47304fed821e0062730cfcf199a398477dc469222136d66d292e10d6e069c245829d0a9a06947ae8483090e11f4290851f05b63bec6da824e9f67322479bcc87194a3cdc6414fa980c6207c415917929c633026dac2a10a42146c286848b1b6a0b5c16f92370b96497ca734efb9b4a4b8435b854d034a3d7477d824e9ebb47dc1a4839125013bee1458483090e11f424585210a3e1adc0d281a705b6369414e82a125c2153477d85cb2366539a77dc5210a3614346dacda719e2330466c8c9d278a36d26d2c5210a3e1adc2a68d091036522c406880b06b21b2c3ae42db85ca4dbc16d803100724b8419c8d091036369436183590d96220c3098291049e1bcc1a446b79eba1ada773c84d104a018a744c48b09061d0439f86c28d6f148435b93371ceb148428d848718324ca40fb4e6b8f221cb42b04baf9d122ebc05a8e749cc3387c71c845b1c55306620292e09767129403f4bad88ce11746724bab86ae1d72040c02f095602025c5c46b08ca427a5a7c46708c211b470a4b1388fa1b8a588c80b1932204235bc51b299e158458984ed09d21cb43988d290d6e1b2c5d68e6116223eb47d48ef71f0217440e28b1d17660f4c5d54b1184722eb473085210a3e522c28d8b11217e30647934b1182f22c4473585d117162d3c1dd8b569cd7450c0e28f529cc314847e684671fcd2eb611c85210a3e522c28d91411ff22eb40bc8faa975b2c440e28f5096f33ecc805915b18323d7a35bd4cf0ac22c4c39182390a42147ca45880716f21adc9704b7988fa1b8ca67856116261cb4398872309d213b437b86ef0472148428f948b084e1084212840b046e122c14e82a109061af415f8d290a42146c2868643015639845d68b789cc3122c14e82a109061af416f8373057e121c7378019021e2d426e8cfc11fda02d47bb4b7996f2402a694c48b08fa1b1c3424b13a99e11f45898d278d8e0acca3f4cf98c462e3a676ce7d1caa39ac05a94ec999b3f447968eb1219e4f147c34baf9cea3a247308baf1dcd2eb66668ce508ce3c8c8528bad1f9133967eb8eb71f1643749e28f2e999b118422e8fcb21662eb47924cb59ab211846c04cb38916120c623c7410e7e1ae2589d4cf0ac208e4290851f2916109c11b851b091611f424384831626311c36587ef0d860afc16f8cb309d633349e5829d054232d400c80ed00660cdc94c8ce19b7a357466fc46129c132d6213840b01660cec05d92991b7a337c6728c8f1a5232d40be917699bf0bec438882119be33b467e8c9499bf0bec437882b2302118465f4ccd884e3382659c5610472148428f948b081608dc23e8cb319be535423e93cb0a3a147c28d850d091633e46668ccf999e0bec438886f104220ac67e8c85277a329a67ec17d00c1333e6948ccf196a4f146474cf989165342677ccef05f63c7c84c8f7b278a3a92677c87110de20844158cef23024ef487e4cef9cc2512477d4ce188fa535266fc51d0a3e14842458cdf19f6333266fc51d0a3e1484245847d18b633366d385cb256213da62dcce5199a33f462d82a527960bec6458cd590e22084a244c5b98b611b46774cb38472148428f948b0816146c286848b08fa121c14e86e30542331c94a802519e2335405a8cb3194a2ebc6414cd599aa11846694cb3a9d6248c65981c51a4d311e11c8b13188e533c2b085210a3e522c28e848b08fa120c40386bd0e7e0b7c14e81fb19be172c6d3833b066e03b422784f6998f33e46638dd11816338266fc239188e109421088070e7e0a84290851f2916109c205851d0a36091c66f8373256253c405d80eca9e3158428e84f6a9df49f417d54ed9d462ebc7354cdf8916120c35e82bf090e0cec94a80ed004a348c67894eb19622eb466f54eb81720bec438886f104220aca24807d190553a6243836500764a527f6d06b22ee3c527efc4631c853f3e7e78fdf08ca38ca7efd0d91f9f11842368e249c0338047ef84631fd9311e24584830fd6200435c4b138e8208e421285210a3e522ca678b131b4e3f3c6238cf09f9f0cdc19d80ec988f146c3a08da7198233640bc8c469e6f02d48bb4c47866e2c440e28db4983307140bc8b1096274b84a7386090eb92c465918b1107762c4a5bccfb322b6302c7af4b518a42146c5a88b78981702d45d7c17922ed2de65bc8baf1f8e3f7c17d944323012ebe83c82fb10de2ebc4159180975f43f45d6c1c517592de67968f3708b63d125a8c5210a36122c5bc8b51175e119c2308f22975f3c942e88c0a96f32ebc5d68c0b0ba23f3c0fd8b79031e39fa605cc4718320eec6054baf9eca11847b34b518a362d445d681c51f0a119c7ce4bad976a2eb41dd8bae96a305e45ca8b5107762d628bbd3bd121745dc48554e78d6e1aac40354e3a302334c6b393a919d5533e11c85490ff6122c24187e50d721afc16f8793299e109c2058791057e538aa72cf5322863eb49e28ffaa9c71d04290851b08fa01e46d386090b92535c22994db21b2538622e90aea9b7119c23090a080f336fc6918db519e2330415481c500f1535e441911121d6114c22d90c0a99f08e43fb8549046e109c290851f29161e443fd848b09061f9435c86bf05be1d0423e94d729b6533c30486331b4e114ca6fcd8129bb) (q (ReplayFast.packedGroup 6 0x4de23e8b13025e1e442a486c70d6e01e4290851b0a1a122c24184210fca1fec28f8cb30d7221f435f82a11b4e18345d581371716535a5a8c51d0a42120c62d80ab05ca024c23e8cc704c62d4262dc1350266010c0628da49817365c22d8d6a96f31484245848305ae1b3c6bb451f8a3e1484245948b05392c4e097854d16252d467e794d69623041c0fb412f88fa302c2a586e308fa349c03c812f19ca148428f8d251622086463584210816146c60591d90a961b1c35b851d25c20afc16f94e718ee316c6598bab026e13dc39686432392536476b8b7920f20a9c5a84c7781d21cc47ae4c5b8d9604bc290851f1a4a339403c8b110842102c60586c70d6e4b8416f8c5b026a520c8bd4c5b9f9e146c97082df0a3a14842868c7709ee1cb462d4c779b7a04da62dd2e1057e31ac7008ced19dd1b1e62d84eb0a921b1c0978079199e4a042128c770285333e62d812f0a92147c2908cce9a5311548754cf38ae64502667cd2525c1316e605847d0a9a1b8c62d4cc78a42122c2418ca5a5c234243614c77890e041608481050031316e35b854d0d8e147428f85210a3611f4229947925620dc41b58cb31d121fec17280ab03ee08ea62cccb31b4d1b1e23e86c70899302e09780790a3e14842b08d25044a2c42363c5210a3a01e409a8133018a04ec35b812f0a96152462c88070d8e302a62cc4870e7e1ed47378018981704bc6728079026a11f471b86b70a3e148428d850d0916349497082bf05ca2eac9408cb308161b2c14e82a11b7a333c62d46b78a42146c23e833b066e0ce497082bf05ca1adc468844f0be632d466348d1834a13ac07a46b78d6e36042348d328d6f122c19c829d05424b8417282bf00f2148428d86b711a238dc63b8ca518b2302c63b8cf3190531666488c5919a1329663b8ca519e705f47304c779912332c62cc18f1cc1302e9de882d104232745d6c02100bd234663b8c5518b2302c62b46b7826a31c2305c4a500f90b6e19b824e825f01e4243873d073a0b6c35b81a5026a04bc3ae86cb175a158406f80190c1600ec24582e511a24b8419c83728c17122c241860b05be1af25d6c6cb0e7a122c24187df10fa1afc16f94e919b52e2e5d68b4f969e2e2c70b4cdb85be0b8c1b94ccd856617f2399c5e124651ade16d8079073a121c35b8e370286476c08480188d6f0e743ae86cb0e7a148424584830d6e18c435e86b91a120a7417282a10d96122c24186310d721f7c35e82bf0e7a14742f98e7509ee05b42b046b78692122c9198da706760d94399814285b7147c290851b091611f424384830f221c8c3a887250e4215840b681a5034e0b6c7ff850d0d6d2eae16f82e322f51cce6d28047049d1ade12882a11a5233cc35b8f811f9a3c9c9e290be8d6f018440f84671ff2450460d8f5080f301e437984830916148428f86b70a9a333435b816d17561ccc66d82a700c2209c93e80790a9a0afc6da931d250136d61538061104e49f43928721263e0be266dcbab0a42120c243847d0916147c35b81a505b6336c6da851b05c6206c286829d054253926dac0790de6120c24585210a3e1adc2a68ccda5c2342440d8d250d860d9c3a88612975701e424585210a3e1adc0d3854d0a962eac7ff8d28975707e43e286cb0ea220446928bab04524b84a738ccd0e5e1914120829c9b4b121c00c4d299d5a2ebe7638ac788ce3b5a399c0790906121c23e848b0a42147c35b81a5034e0b6c28d850d158e1ccc3929479175d33ce79f8061103e3f9c8878c1ba2f220ac2578c1a975f3c6c7508baf19db0a841284bafa1163de49e28fc48e672b1c03c86f70dde120c243847d0916148428f86b7034a069c16d854d0a9605b428d873319ca349497082bf05c64a046768229084a3ffc14e8dd10542090491f92fd103e20ac6798baf08d237ba5d7c4a5236238445d78df899e73c648418baf1f852b1e66d80790906121c23e848b0a42147c35b81a5034e0b6c2a6816d0a361c846728d2525c20afc6768ac71e32420c7e1908705522eba563c51b0a42120c243847d0916147c35b81a5034e0b6c2a680790e42339466d8d2525c20afc676928104522eac39785cd0a9605b428681f90f8a33cc56386af19992b1e00f805d104222d440f91791056209c9338d291dfa3c7479082a9016a4c840aa84a10cf20eec25e8577158d34a68c090749a4b3424a45880a99e73ffc2f88f7708ce3dea672c4270d9e204266dc0790d6e15342fb8d28999b2b0c5428ad915522bcc1bd80cd01f6521a5d5c215075a2c4203cc483090e11f424585210a3e1adc0d281a705b6146c6d292e105ae2eac03c8cc385660a725d7d3bd22ee20b4002937e975714346798cc31a4a327c66d8db7038a0a8c49140799b4a4b8416b86b7034e122c14e8db504860a8417182bf0906121c23e85210a3e069416d854d02da147428d850d00f208a405592811cea2eac95894d306ba031400c8025199a2ebc66f8bad1d513336290851b0a1a018440f882b199a01f48c084a519c933366668bad1ea133366668cdf1e4539d6290851b091648dc2f98da719e23cdc730cfa90042007c66840798906121c23e848b0a42147c35b81a5034e0b6c6d292e105ae39d415f816d0a3608f42058e61246e01e46d34e618906121c23e848b0a42147c35b81a5034e0b6c6d2829d25c20b5c6da8e75047a) (ReplayFast.packedGroup 6 0x55de0ca818f1ee955d6251849f1c5d236609a88d8a73319749cc505f8b3a16a482f55738a2a221aab8d11108d638ca0a9c5150376054aab7c33b067205a28aac5a50b5e4552ab6d347003155ae32e8684aad3134427054f780c653dc1eb556780624cae04d932aaacb0a749aa8298a90b5214346500b8b4a402aab1c8b521315586a56805caabf12d40ef8090aabb12d40495369817a05aa0ecc1d926d1542e3a1811306e5518e3a09462a92f22ac45953eb820e05022bfc4710afd4c7e0cb931e9f670aa47d9527982ea4faa938c05924f1476602c9270a2c312948b046b782fe47621dec3bd0d6d18360bb860ca53f015494f483b855220ea5fec70f17f93f7e2308fde906b007441a4cfd855233f203cc5bb00f1248604f8920a6b31014a4b44c185724d6221dc43b09814a8e01192a2a55b025c956550587d2542a7e2c3ef2a093dee30f8f7a8e671c4c7e246658cca1cca80ec2ab203952361be948ca92312dca4852a783ae4a9a482c61f120951b624b946c99871974661555b8926114aaacc6650b95555e395925ca46f042c749465f8cbe48da910c74324414876390921caa7f0acca9f5555a6ae46c291ad235029d554e290819b0ac555461fc82eaaa9f19743454dfd8516014a46ac6510d391a561508dfc8aff143c2ce8695213223542bf554d904222d4a1b554b87ee08e2aa4c72f0bf9551e09a919ca43f487c35c54a98b6e157a9e3c021278e52a2aa2c5a90979550e2f98450a5e7067c979483b86620cbc0ca878507b9034641d80d0aa831fd4914553f851654f62f6824caa77185c3235539873a1d6a92cd43724b25342a9bc60115dd54d606e8018a80f1974a035533891a4d1e21f9346aa63125c158946ca85305bca14552f857a1a32a96c19d25494f6e0b793daaa571c8c3ab4e31a68a46022a2c43d09c6151471855298872143c2538886aa4f16143df51d18a4e4742a92c50f0a814dce2489372a66f0cf40b680d082c3058499b5523895e01ea9fec4c30a094f8628793fc8d8307049f046bb8d82121435d5521817a058aa8fc0a52385523e16b948eaa3b15cc096551b8e6203a49fd55198e1e18a4a8bc3870e9154561c48b12aa030fbca80551381fa049aa88c03f04ed13ee32084faaa1f1fdc1cb9188835703940d54d278e26349aa86c4070f81542e3e595098ec61ea2a83c4a5264f4c9c931528189624a029ded45d2779476628891d9246a0182a82c76b0f51540e0e08ff6aa031dac2bb87a8a9f31c94a7c4813805600b440954ff87f610b2a7ec0b501ad53ee1c88348a9f30e443ae54f79ae22092a7ac73101d647daa79c17d03123eea7b4cf6902e205dc7b94f699ed2060c7dd54f1903a0102a76d4ed1e2206ec7a754ed838a06e482554eb887e2f32a74c9570031539e3ef9188a9cb0e5c3f59256a55b074c0cc932d00da004c23c808c82231014026804f02224ab409c825b06e5469617d91a500c5538e17f91a500c153861cc8372a9af01fca2182faa9ab10543c187dca9a3062c03054a585ca5292a67c59b0b29530617c837f05f5521e1518eb2a9070684039548185460654030547f9a12164a5e3cbc70ba951d60ce806c96a312bc5a85459a8860be2a1bc5ab09794f1624486c2a307061c8c15233882a48ca9bfc2a105314dbe33186c2a5034a0403e5365874e0a5a954c39f03f514fe954853ea6b7122400c4ee7855a3b9a998c02b037a01ea990c72524b94c7e05e92dd0a521e8498ed3b909e203ba940c831120e1a7a92fc5c90c1d48ce3c183da9247144449151f9905a2084a5441d1818207440b251db84fa09228ecc17f02a146ce8cd806086570a14053832aa2ef17dc2f28708a2b752b4a5450998b3a402e25084bc9ff311f4a3a4fc586fa0d027d9c7850ca24a4a7d4c33107da222a7bdc2571eb93dde1fa87aa9ebb171c3024f37837e4912790c4a309793c6649787a89dfb17b424c82bd26c93b9e04c806f05aa50da744c51102ea054273ac18d0b42143c6d64e61a52219ca708c031012a4ab497d4e01854e017a6fcc2a7258537be2f6868691a714fc9ad88d29ba3030c2674db5a46a01726d2c51b0b6a5162270d4c100c1136e27086e709b5365e1bd9480825b040c4734125825a0d3c0924d2786fa1d2a692c84903e933be249844c99db01241cc813c99cb306c40f490f921e185a667c4970dc5331e18d933098ef05f460d4c5b84e231668fc874c983301241274bfd8c4e1d325bcc321085d137625f84dc90ff21fc1a04b0986160a62583cb79160e032c0648bfc960f2bf458380cf16112f560b8923e979f0e542164bcd821614225e5c36906b205125e4c307052d2f1e3a68bab915e24520f9c1f30681081e10381b722dd2e2e18a842e96f32bf45a680cd16bd2d460e2924496730ac40374b37891e114a589c7110e952c462a887290f2d1b1e2c284090f81037e06f8018879f121c01a8018877b0f241e783bd17ed15362a686b7166e0ebc59d46b78a9a0ecc1dc8bc88c1b02d400f8ee702a9153659c8bc7078a2f322a4d0ed2186116c889451f8a3e2f545e583af179d147e28f8bcd07762f2228fc3b5078e2f1a09bc12f21b211a4850412f88be118c857407989161adc097879100f21b2c91b8c5880f301e4097860d16f22c4c2a68549026e147a306c5210a364cdc60c92e105ca2c4228fcb510475))))) (q (q (q (ReplayFast.packedGroup 6 0x2bd2acec2ab0539560e32892929c77069471d5579826a37d2949c781031e4a4a968c5cd20714b0e3c092c72586209c40f926710564b4433a4e479c8e55d6aba846728a155d6ac19450a96b500c8a55451a222117486c544f8e7a1cfc40753f18042513a742d10d09ae3e62723c6d7084e4fc49da8df12b42109ca4782a9094a1b5c010805f104e499c48382871c8e0aac32883230ce60afc2e68e850d3950ae79f845b1e61500623c85909f6706547d953f185560caa940c65125013d0e9f08f42a76b110c09b52d18c9e4b448d853a385560c8a8d3c18b10731dfc41c4e498e6e1ce434d4d8f8f02392208ec29f1b1e04728cfc65128a102de05b8c69a0fe0b1e22d9074821b342463540b7821a02dcad0410d821a02dc86c845d254a4442103c5ff0c91043605b95a1021a008405b903b22263804413889924fa499c1538031040e44543289403233e1734888828b058e01447cc811918d1081e05b903b0062043401080b72226380441283a3104e49f41538413040e500417f42078312104c103849c98d3444c0108e0110463a040c18c68858f444c1538d811b0a093c19e83470312104c24e83d7057e0e7c14f8d8f0912199c9d18018816f561430c80b7021a110c234845b234e152416392a58062026c8bf51a79c4a35746ac81578062026c94693b4816f116c816810d2b0a469c0ab80211c02208445a900b08b611a44139267103e0a9c30c8055086e355c6ad90ef1c4a128c3288f21299a500c018828b286e53142cd85cd0ba6173c2228051049e439c3be80b71f1a03a4072856082af116c2348e25006200847008821116a402c87484b7104a0e8c413927d054e016c14580510232055cacf90f0a52f067c95251a78886152271ec651233d38be0cd95709c53135c28794b49bf706942b04db583361484abc4c698b9a1114ace824e8d3f1a7c896451782e236d428b4765866e03ca34fc45d21c51466290816a8a2f05c49f845138e9e48343d342c78042380441088b5104e241c933881f054e31a46328055086e55d471784bd0ca25334a01859b0cea1d942e985cf0a5e389c1638e290ada144c71e869b01e20b0c4768f5c858f14343288c6918ca12d40ef869f0b2a0afc16187a3252e1a6c0098f5d2bb623b46fd851701e104868d38e008237128c46a40b78ca238044139267298a1d944118e8124fa0a9c0c180b701a60814090811b05f60bfc16382c32b5d02de05b80b50a31055e20c95b302ae0bea715c66705311376093883f09b904ee1c58372821b04ecad08e2b021a04ec763532b895a50aa94bc4b503be024a09dce2b2b2611a422d95e90276110c95692d30a923894018932b086e43a487390ef1fb23e342ce95bf1196579a09dc45b08d2389404b80312702013409d821100da4a5c6ae93b4abd34bb4712529ba53619e2af3c51109ae05ec29e55e58a121662086d2ad012e0432af1c7430e7e164aaf0c2a52bbf1e1433c410d821a0ac437c806f08fe5592300c60114c557766d0917b00a532961728ca4a56b12d495a51e18fca4782aedc1d31c055766a8d83490e561582aebc3f9085557563be8560aba71cb427855d1823e3e62954c64f2551573e1cf8154ab9b19442548886ab97194425488a8ab93201421755c7854a1e14a3b46ed87fa1f0228cc5190dd950ce2d59088a50751b4a1982a12505571623f933c840f0afc10355bf80b256faae1c2a50f0a57063288674ab771734adbc2b104994afe1528785031a4afaad8c26d0e1150ce24b81a90ac94dbe478891aa57712dc39f874120870b949b7410d812a00c4158806f257611e423d943325f63e5c00c810d2b6256ecadb804a827304e482155bf8a225332aded2670cf156ee12d82892b6156e63d985b5101d56de1c79310ab630dcc15895b0ab6b030400c55b3883216bc10650958b564252ad8d29700dd2eee09880bb01dd225e018889684fb0a2413e837287b310543c083d885eb0bd41788bbaab5f20644308274ab5b041c1b9449d854a127246dc0190176236a08bc1310176045aad5c08f0902121425a8019053e022c0afc10d02bd56a60dd95a2ab4f1e8c71e540184ce5002ad2c5a5251d56461449590ab4705cc0ed4e2b9c56361422d8d5cab43110cad05597854a24425b1c4b503ca2d8c0b555959aa211746ca4e2b9c563604234846708b631c464995951ad138ae22195971c56568609b8e23a93e388aacfc7b30d9621f2a3bc65128ed520e24b94829c5738acaca95971d8d0ba617481eb22dd567619e80d8ab3701642889437299a22caa67d43723b222ca34fc651116a240c79094cf0d3d566629381e5096a0b940498091002600540b280672629533e3d194ceab2f116c2348e251c56564cacac28b1975564e22d8eb8ab230d0c124558f892e56360d086e2ab170bfcac4d25110e14d760c3935caae702f40ce80eea6bb135c9ae55718a42059aa15c0592ae54da629393689d7f50ac2464e2b9c5611e4ac28ebf2ae2561e04a8b38ab0b119cac1c45b21d507c61fd842882bf10040af81f09c5738ac75f81112ae13afe766845d1d6d38ae234846708b638ac75f81118062025497d81111f2d3986730900aab0306342d08e75119a076a9f9c52127e555fe0189294aafb06d49b481b0a337466c03141e9806e07a2abdc47d09161a2aabcc1d302cd40160be81952009) (ReplayFast.packedGroup 6 0x18440f8821105622d428c807a99a32a7c23182a12d1a0d8c1b2833b00765a1cb388c62953f33c454f816f287a05b4668881f104220ac45a8c71094a009ca838519a7b206dc28c943719e933460b6926300c20aa463e4a9f82de2a7c40f8cd099a70a84b464cd1ad1a0a84b31451986720cec28c4bc9857e2b161558296953f20ac252833906762a7c03d93d9036e2b1254fc0252c9e53720b7cc9d153e05ba562cceb1f6e359a54fc2b72d1905be54f84a502de2b14017802718cd2b164158339067601ec03e81b7057e4b3c0b5416f82de33c254fca9f193a05bc42a88cb158a2f24a1e8cf097932f2463a846908da34e49788dc8979333c437b8707033a2f2427a8cee97932f246698cd108d2315a669c5ab19ba34f48c18c62979335142348c7c958b2a7c64e816f0e021bdc0518cf1287a05b40ce879f28162f246698ac51ade116c6a24cd399a6116c6684ac58b56232c42a833719ba34f410487852b5603345624cdd8b56135cad54bc99ac2116c69c4a9f993a05bcb418cf08a7b125ca04416f979232741b08365029207b40dc84a50a7a02d40b78e89109a22dca1b416f82de031c0dc8149153e31d405181af15112a7e41a846909a233bc69c453d83721c0437b8339066e14f40518aa1153e1e7cb4b4765894a50da29ec53d19ba5a6c62b453d837212946d88c750b5605d4288969510aa232c104853d023213443b24db19b625a6e25281b9248a5a6641588b3286d5a5e1dd8aac9793327424b893106720adc5e49602ad235a446915695905645e449b543d86c20d9419c833b02c650f4ab75441a882207a6e2c3370bf2094269ec339067606dc0dc81c119ce3edc69e4cf586720cec67a8fb71b895a4e1439602ad230ce415794b0ad1f0aacb46540f866e503ab46c2852c055a16691968508c63562b45c4631a555a26699968788d231c2b42c09d025e319ab41c1a11c4d2d8e2938b62ad0300c4b27567f85622ae2b3bc14501d9553605a92789c4f1484ab74667825e199cb3b8eb90ca20274b3f954d117e4a7c713554dacfe128caa688bf21cd45d68ba9402acff02749f8567d86b60d9c21654cf82ea533a004c009001a5332b3dc8b5104259e60c482a900c159de09790d8aceb1734b39c4d108a156ae0c695aaaccb204440687550f6e0dcab30c2a92bdd199e097809d1c4a199cb32812f1d72128caa6846d21d65956b3490e6aa9b5534a3446679f325954b32812f003a3adc3338fb321b5199e6a88d55091e3e4416a91330cce5982b33d667221d59c621e8018acdf1cbc384566d9b021c22b35d1210b4244a2b34c5f31f21599e2d0910caccb027409b8e19013a5142b31c18900c1597e22d8e18acb3185492f824cabb313446774e39871e5762097d659025e597c71c5661a562138c2264e39813a3f3c71c565f825e59642329110825f597c097563fac7e208ab2fc09d293d04beb2c809d025e407470b412facba17cc097565d850e40e2b2cc45b2cb1515629381e528a9596e2318de4acb302742318fdf013a407470c565786b6185a9ffc4b527fd595604e8e32a83b1264a0e565383ca4da241cc51102ea20e223bc477267559461c38270ab571e142a1409d924200c404e82d52b55593e21e9294ac9b4bbc02680e719dd592e2d784bcac93123c2b156478dfe1e62b22c10b0a15590e9489402ac83116c233910483d312d40f44c8b991632241b9563f914211227d8c1b502c93dae0c78fb0911305f40ca8f6a8ad715ac44451558b56455288cc5ad223158f60c58f9a908b1be4422563ba95a017a975c48308f23ee49758562ac73135c7c6563782d606cab1ac4e5017e03ba801c17d032a400a818c2852062573a8d0c5ff23410a0e141827b06e54d961699364926f06e449b8e88ac6706240ca9058a9fb0cf4a7e5631818613dab17c01904be0dca9ccc4950bda4e627d8c1951f6158b60bf8c1aac573a1cab256298b5e43c2b13c71f0f35589605e819702d1588e157868aa953146c0d294a8a33700840ca919b26671e0c99941bb83763c0ab10c48b0ac9587e1898309053138ee0538e3aac3b1e0c2a1561b817a065c076561983723a22b0bc0a7050a585609a8052a5fb04c497e4ff99ff214a491356138f121c22b08c6fb09e1583e2e695ceac1b0704a1a5601905658029f3c04f27ce014ab05d3970eb61c84127560985560b4c192560787fa1afa3b2c33b0ec958163a0873d0c95580e19b8248ac034bcc0db9434a343198c8d055af85aa56baaffd1890eb61c8c2b2413b866e04eaafec75527e9099601c8264abf71fd49cb55f987fa0e5c21655f7820e04f2acad59508ce116c6b455f588b63e32194c4270dae0ca2af9c339053d57c60ca817d1fd157be3c095c098b70e1c62d55ed88b643baaf5d10f08b643a2a28d49f08864fc609b8e249df70d9c30b4d8f9242363a452d2c9114a4a8a721cefb1c8611747124e439c863bee2358efaa5874fc433c519f895e221a723c77f2b81388e8f6824e9b1f523c6c794511b1e391c71185f1050e0aac7198df52af24fec1244e239c8e363cae78e229c8f363c1548e4700423cfc96191169b1f116c87782a90042467c2e695cf08d20aa4723802100be209c9338d8f2b8156f6ade8826abd31cbc9fd55cf850a40e263ccc7b18f20dcaad9c0b52b9d14ee23a853aab5f0aac19255a18f02)) (q (ReplayFast.packedGroup 6 0x1a2434585e90bbe584ab21c7792ac9302660483af184150162c19404aa670e5c3ae4bbfaa662efc30d8bc0aa6718a43118c428c7318e491247959c8643023c6d2510cf119ee3c6867b0f2a54caa85c1711836207c5ea54b3ac863c825fbcf6f02fe33925f4c25505de09c25f0c25b2a152f7619b838d06e521ce3c08872974f0f441df8bf6974708d42144ba197422f745d1857d17d12e865f08ba10ae22e9a5f0c5730aee2f825fdc3b107960f0c5fd4c4ba966312cb498c2aad7346dc0d380aead2b4f64a2e900aad1b124cb18c09500d956962479630a9671e8cb4a53b18f9e5a3213fc4952761099613f826483e308540f8542383f2569282fc5ab20bd24ae258892aa6b30e5ca594c75814231d296bc0bd284533468e18cd096971c745a541178066045a46cc09b11b1132e0839358821f043c2654d0b82de342a2a7c4b325ad15162a78544ad6f21bc17c56b58e56093ab4cc0bd284615328cec49f2d32368a10dc52109d64bcc8e9821b23395a8e05296a2ad6712bc02b882b110e00349ec55cd9b5252440ec5467887257328ecc17f096206e48ec881f28ce00040029278ad63079c1d39368a997138441384d124ce532ab57c2e503ca548a2fac65d23ba00c421e934b0bf24dcc2fa801905124e7c26388db09e95ab604a8472ad5731e4b54c095238524de45a893711655a9e24b96a5834e1b8a04cc099016d5a8e0d192f4ad430afc99e569d896e5a72929d2531b45531632894c4a50b102c94246f38e061bcc27a569f873e330ab4ed27f0cc60b9400a848d012205849705431896250c2b4dc6af080e1ef2b4bc0cd1f015a5662596952d271f3cb4956958f8e30a2b49c7d5189d542e202950aad1b1f1c3e68c20ad0f0c141c995d6ac7f0084b1f8062a8b3516403e4e05812e3812b42c09528595a0e25b91d4a7631e4c9d853cb83324f2ab3fc5cd2ab538a60c98e28acef0aa40c78924ace312cc36186bd0f661b82b31c0b701554d4eabe9352926f212c4158936ac23008421b80550a225842b18c4eb29515846443881f1edd5656149809094fb04fc53e556d83ae380a94ec5b9253943d687a943ca57f16aca1b88b52646494495f51a7854e5344413882524ce46649828475234d55762c486beaa9b006c0314da5892a3692a91c0312ab94ae60dc94348cef0184413882524ce466495c86769c7713ac71d5507834652fe05092eea8371c8ca0d54b3900218ec3ac4b5381921cca5a6c3970e42200c3ad4b4b86f603341a0454d89e602f409c8b4b0a9a46d47378b4d01d204c413e824f00321cb49a34b4d89e602f45a5854d236a4ee4ab64b4b8dde58422a6c7070dee13c21dec54d077a2d4c5a583b116992d4e1e183b716a504260838109011952aea55913f0b3a445aa55c59f0b4644328a3d147221e16a489b5443903631aa9a0ce0325e658c2779c51b26823bcc44f543d887a123ca3d542f811e1014046534b8bf20932985c24d071a09f473795b4a38f068c0574f6f82fe01726e1c17d0546018a6b7c0272a4535a6391875a9acf05bc6974d619a8a05bc62e8d8f1a6535166958cb5996a36e269ec339158934ae143940e9a0f212c0a84d038dee1c1c19b833b09e203d2675c4a52361339e259934a9983126404b91c69953066c7134c7d8cae1254a3d4c79813a02da63ac493033201b262ecdb11b7d2d8e2368ca882df36c45b18cc102de0bb405b8d452d0231f42318d6e96c73dbc0b782ed1b62330405b8337054e2d8cb408d2b18ba209c9338c790516093c2e694031a22351a62eccc116c605bc1768db1016e5a04abf84871a063dbc1538061297e05b4ab78ce696c705bc7b782a706ae0d9419b833b16c622d4410806128924b1c0b6967718ad2d8e69e816f05da02c47b782a719820ce4b448c5d1a0e319c805846d1ace35a45b196690be633ac6b0845102e216ac288956898bb330424f8c7908c612f462e85ab2cd231d2688c33918d533066608d11057e05bc19c82c925c2370a8c1c8b51166208441591609a2334447b7816f05da37241508cc1094a460c8b0807f104e208493e88b505f6080425e5183905a20c4415882124fa22cc03082fb040612f27b7cd3d1939371625b916f2616024263cc46106c60d841ab83652b2a35a46a084632d0231e26d8c339198534f667a8dc51b6205bc8c18d031a8a34ac24f8f6f196e34f4017807b106249f424e8339057e0b249708d469edf340c176836106ae00c404a8f6f2529498e017954c9edf10a420989509b8b3dbc94a926305623712931c16f05da0d841ab84291b62470c9318d031a8a104c152967ea4c7470c8c1c16f05da02dc7dbc2b11b913dbe19c942e9d1301bc23f81fa9b8b05bc17683391b8937261b1836106720a5c14e866305d536c60b782ed06c2593c1b183391b62198c6e4803105d63dba6e4c16f05da0ac4b278339236e371614b8085015d36c619c81fa9a73510c24e4cf5867252ca678c0af08e5337615e8dc499a711d42a04cd18e0a1bdc19b82b725d22a7c2fe825082df348cb428d112d2205bc6604a9f856e5a4a0b7c16f19a62a7a28cc8b5295622ca0b7c16f0a3205c403084a50372207c415807b004a0d841b2814903da0cec6688cdd063226bc00c4cdd928a4a52668c99d25292a7e28c81b902de05c4a838c708a3305bc54f8cd1005e33c4252943d02da) (q (ReplayFast.packedGroup 6 0xe3c20f822f0692109c9cb8ae90286497410c952125ea107406e8ab5195a1e741928301060a329c09d8dcb19f632ac0bf8b44994f097c126885d194e0062192c143158909ee13d83250f2a091c2284cad883e050c92e82332a3632b2574c2870c9a192c1238c4906492b765748add0afa2a9a656d46f2b392f3e7e8817d1d612f0e39e873f100d2f062f6864c977f1e0c3c090cc883f107c5df4b8f971e3efc0c09056977f2efc5e783f902862f04b044bbf979e0fe40a18bbe883f0e3c20f82850289107e55a841f2c0a36f220fc38f066e107c1a4814327a22f0c9f34b8f831a05cc8004ab58c3253e455a416193262cc40b08625171d329e21e85fc8b931864a8d94d915de17242fe843d089a058423c847f15d61afc3084ab582862ad45e1c30b17830c5414b4aef978618843168bc0956b050c5778ab5062e0a5a597c6210c5a2cba642c5650b89310e267877b0e112bae39f83fd02752ad65778c43064a2ad41238aea972321743094aef9722310c1868c491566188c5774c4987f21d04130813a97232e441868af2988b29ac00c4bc3989218945e14b918286311414b4b33966618945c84c45956a091c18b8c449887091418d831d15d62ad60a18ab5060a2efe188829696ab18745aa452b8a5629aa5d0c38f02812ad62e694d906422ad2444c8891742399c0c08e72974305e490b4889831e222255ac62b0c4e2ad25bbc3490dea03125aecc430c4231125aac62718912c965aa8b5b0f9a2d722cbc489053d14ae31489c685ab2efc8b28c44852b14e429b8a3082c3098ca9a4143871e0fdc0a184290556058442282d11c5505861c783f7028610a415596c5164a0a545e78597048a2ddc0b088050a5607d416a95af2266020c24495348a570fdc0a18bcf16ee0584402838f08522c942cb82450b6a0514a1d852b0e7a1d043258dbd16f72cc467c8b92968b372c6558b451bad2dde1c783f7028610a415596c5068e2c9414a8337268e54d473790ac82c3546c1fb8143071e165c0b093730bda33820b0d51b07ee050c1c78429164a0a540b08b770e7e1cf415596c5068e2f3c3cf8807028a0c3404e913303ea121495e4b779f7251bc95e913305aa07d22cbc42905560934ae78596964b0e3c92e80e50e5e14a6ae7813c852b0a541c783f7028610a415582d12d8a38ac294948a852b0e3c1fb814308522f3ca8d811902762114377948b0692497497991cf0556121c23e848b0a4e0a64a9a940d061a0b5418280252072173429582950b361ff4abd8b2516ee32346518c85195a07043c28b2296ef2ddc68b86c119892dde5bb86c1168a346a5bbccc9168b0aa43c28b44964b14ac6538dc71baa224e15487850ced0a56a06852b0e7e1cf43778743100e2c643cf937309820a52295c52b191a0634651452b832a062468b42959b2634fc2338dd282870fdc119822f043208940a183470a56224c592829516ee2c645bd813b25ee329a5bdd51b046608646fd8225045e14a4a45877125ee3b7c5bd96d12d992dee4c68b832a6a1e1412f91cd1dd12dde295821902860374117838f07ee2ddc09d884529164cb464f4b778a56546c1198219028637ec09a8225045e14a4a45877125ee2ddc715825f2a6a10f409b91de96ef4bdc1598ed503025b3c745452986de0d1c19b91cf090e1de429492ff2a6a1c2412382632ab114aea8d82330432050c6fd822500b62dec5d088930a5606540be8929239e121c97f8b772a69224e8e8889325b6522a295c1432a3608cc10c8dfb16f614ac89b4893a3a251fa295d51b046608641128143026a2dec5d0836f073e102c19e833727120f5ca7b8893000a008400d91791c3a4d7c6ff852b239d4e26119822f043208940a18b7b17420a8497f91cf291638ac12f89432a694bfe243848b2a6a097c14c4ba187ee04ecaf18db696f7546c1198219028637ec1a38225045e0fdc2b48b25052a2c640ca8b7b1b6604ea5bdcb1902fa06541a38b7b04be5b4c5bb8ba107aa2b9c556857715f52dde1a38337048e2dda5bdd535090e2dea5bbc36f04c62ddc3bc8b7ba39e3fd25bbd48b239e55649c4429587ee0cdc39f88791a121ddc3f792ff02764d1c14982952d9654d2592c143044a0864b634b1996322c6e58d8b770afa2e1258dc5770ae62dea58ccb1b163215c459256d38ee247343cf4dfba5e637ec3b8948aada314cc54856cf8f0a5b3654d8adb0a6a2b9ab65c01304c6059424185270d7a4db21e7c651253d050e1c783490dde0cdc1fb822f079e09040a18e6f009d5b2656c8ab315522b7c5798103070e48621e7c3f7071e0d2437886ef29161cbc19b83cf002e4c2c0a15487854a521a1e7c219044a0e3c1a483f70dde04ec378948b02ca0f3c0a14b738f0a064c26b8b72ad8f141c37f84c9239e522ab62c38f069204f43978e7aa5ff0e2c19b873f26da336c97f56c3826a4c7ab60c7711c5d5afe8be93d8a75b00849d693d8ad7b19741598cc30d121a2c2fb85e52c561dc49a387090a5212323abc75723521c7c34256bba8d2062c8544765894a06e403d882b11661d92b49c09500dd53860e09430821312dc0188da9009a013ca17810929c1115e16b84569d130ac474447738ee61eea2efc6d10bbd584e12d82eaaa071cc412854eda2ea0182a37c47f28dd4eaea768fbb2a063c122efc5df27561e3c2f486868bbf) (ReplayFast.packedGroup 6 0x8941b781432a361cbc1a494f902c21fbc3fd8c4304c62a52021c0430c3253e4021853701ca06ac5bb829b027a011c30c8b2d11062a52023c6192392011c12281450c4e265400c4145931e0062068c4812789010e29b80e503560a6c32283fb06d60b54575813d071e0cdc068872b07c20514021842125321fec5c9951b0992070c1c78711162e2dd42bb876689932dac3888b8088430e3c09e80d10e560514021853701ca06ac14d951b085e08bc0e1ca910e222a620a2c7f70eb5010e09e80d107c20e3c29b80e503562ddc14d864507f60dac16a8aeb02860cdc0e184c925321fec210888d1632051402194eb003122361c78767828a546c021804916fe02b4a918dc5012636347dc928f2245022e018808a899304f406883e1038614dc07281ab053619141fd8aeb028610bc11784219526107e54484c915190f8611987fd085d070e14d853701ca06ac5c0829b0c8a0fec29b80e503562bac0a182d501a22d6c14b8b21173615dc3b3822f17161fec5c940d1aa36050c575864507f60a6c29b80e50356107c12381c307c203445ab8b1d171a2db45c48b7d0aee165c38b40d187c2070c29b80e503560a6c32283fb15d6050ca8d8a9d01a22c94210888d170a2e0254ec70f0e322dc2487ca8d15121d9e54c84c98e2e2a72068c14315d60b54322853703862ddc26480d088431d9c5ce40d18a6e03940d5951b0386158420f82a1053619141c78119067a050421080d08ecf2c8c5c18717173103467fe8edd1f5e44fc05a801f01a24b22264c3472a360dac19b84c9053e047424584ce89930fec5e6964509922ad42ca43e183860e3c20f82470a6e03940d5829b0c8a0fec575951b0e4a09043ad880129f21d9cb228b1907c11d9e1fd8593179a1c0c264890f0c8d0f8622895eb217d070e20f853701ca06ac14d864507f60b54575813d028608cc57d842f0f8a200c5a48247170e0f845ca871517262d6458f8b970386090459841c38ece0cc40e147178f9a2b8220fc2d5083d165e3888717173106ae11281aa81cb165c24b8c49044a4974072872f157d2cce1c3825504e92cbe1c38be88b930e1c58945978536546c2cb955727921e743fd8b6f0b2e1cacaab93c90f3e1bfc3ce87fb0fee1ff419b864506d64a643e2920f05360fec16a8aeb027a050c5998b59165e17245e58b930e222d725e5c56922c62c622e4c2d50b912d763a3891324923f145cb4b2f8e56555c1c793c90f3e1bfc3ce951b191609040248073052211e4555826d015e02dc28388d716322cba599d557152d165e14d8aeb027a165c2178225045e546c548842f044a08bc1198a9b272e2a4c299913f111b1f4c3e48b9a8b2f14dc19b864506d64a645ae859725ed070e12a8737070e545c489888d249220641d281c32a11165e29b8b3302860b545bb80430b2e00625d0c241052d2cce19b864506d64a649e84b2397062c8c2bb8b9c965f2e848594a95965e2cca545ca95153218a45454b2d965a18ac9d04b2d971218b45964b5d81ca06ba29bc64507f6050c1c785370916059c11280e502812afe5ae95b695772afc3138aba971f16842ce901096bb0904676806e96ab14842ae4afb84665722544ca93151215dc54e4ae18e8e2abe9068fc48a6f0b540a1829e853719141fd82d5028605b457d829a864b2d545ae429b8a6e04f4119842f0ffa05b416a81432a360c9414d847f155e01ca14dc14305aa0a6c557d51b028604f416a8537046610bc3fe83250c8a2abc123813d0a6e08cc2178805100609045c74aaf871e546c0b684970aca2f2c0a0848700da010ca9a432582da21dc192829e8a6f05b432283fb05aa050ca8d8537155e548462c8ae110ed329ea1190489917556c123926498b305b4624c14305aa0ac462c807298870d1c06e83372a6a2174243848929d6310a5d0d06b2046434495f90c8971f53643268b8e955f2e8429bc16d0c8a0fec16a8143045e14dc5578afba59e059a557c16d1c723a244444aa3832606047b3479b831e3be229bc14315d60b5432283fb045e1084624939702da5484a8d879b0b262abc551853715ba4b6c44e4add82da2b44b66814b1fe914de29b83c1159e1f4c89f4aaf95962ad42ca8525113a2aba55ac485053d2aae23c847d0b291e6e0b695210f3624a4a57879d19462ad23cdcaa522c61bd437f879b15562ad65658aaf87822b9a555caa30aee2b4c1e08afa95472a8c5558aaf0a6a1f3489f4aa595ba2ad45578571154931260b6951b15c351bc14f4ab58ae615dc570464585aa2bac09e81432a360e3c214813b046608bc10c82250dde0d24a908e89053e322ca378ab485ab04f40a1951b071e0fe42148233045e086411283f902761bbc1a495210e7a575c6248aeb19863a246458ab50ac251bc7dc962b0ff6091c1208645188e0b549278bcf016e0baa5bbc38f01ba2dda651d4ab228d2e163e38b8499171d0caf18b191b6d316623f829a968b05b471c888895d306240be8fb4956b2ad40ca817d19ed2ad61b7836b19460604645452988f6121c2af442784aa59441c3871118b104f609e830d062e107e0a18296864b11fcb10427b8afa04b209ec38f2a362ad419286ef0e4a1cbc1a3813d15d214a420e813b083e0b448c2827a883f0e3c0a183250dde1cbc1a38529083a04ec12f8ac4827b0e3c1178315206204f2192c1431986)))) (q (q (ReplayFast.packedGroup 6 0x2a646914ab1ad1e348a552d17d1add2a7e3d98d9c952708a46144a8b9a8a348a41ac16f1b01204eaec8834865b2a4c409832d05420cdc545863d04a12a2e19682a12c05204e409832d05420d8c1ab8a8a95270cb415096030516204c19682a106c60d5c19c8dc9053a580c244957f05212a2e1489602924f0a1c1244813865a0a8419c8a9e865b2a2c196478d924e4b1a196c8131526325c636832d06720cdc1558d3d2b3a0c2462e864f0f1a092a54fd60306120a5a549ca93065a0ab41968339236e0c3c14b4a9390260cb454f8d2f18da11ac6ca4813865a05bc54c8a9315160cb46b08813154311a46294a93865a34ac545832d1ac205bc5498a99814a3342545d68f06592a26928940291a314bca3348139ac232423c6c5cd28a51da68ba92c68def0b242589458865b360419682670f1a317433486db0c7a0a2c37b88130ed231c2409c669016e2a223b4c33925e22a2c227847f053e0afc17c887110424b1c2318c928def0d8c1b082eb0ed211a440986f7089d204e68e8d47196e128c164802728b11da663f8c5f18aa0b2455096b68def11fcaf9432d8f1a348c4688d8118ba19a436e87c515320cb437b80b72d02351a37bcc5d018e0d8c1b0833905d61bdc657801f00be209c933829f0c9e2a9433946f782de1bdca6e432d865a5a04a6e432d98ba05bc1968ab111ea23fc4158829156a002465b845b19710026251865111ea22ac72488ff0d4a20ac164892b232201fc17d94c107d200242bd88130ed23c6255ac0c70dee51246419191004a593a558cc5d154a500a550c82b1b46319a476c5c711da22bc2ed4a998f1a360462e86690db6503cb4446f78dee33ba468cd811a461e3419b816f18ba19a436d8a9911a205b40d281a719c6321c55894ec91a305bc3c68c5d0cd2348c36d8a99066e0cec55088d1153a5a22550cc5d066e338c3288aa10ce62ac62e6824e954305bc6548ccb18ba23d447f882b105233f46438e3718ae4b949698cb095332a6466c4a9d866e0cec8ca4a9982de2a645508c5d1b9e1e14657819500c2209c9338aa50cf12a6662e816f153a2a846508a9902da53b4552c5cd05b52a860d18a98953b3174328959711ea4a7c54c8c5d02de068c0cb8c892b7e10dca078c909533503c6814707a8ce207a2bac56d0aea51da37bc6f70e0e38dc27a4a958f9e258a3c6c78d19692a4e5b18c52951b188452e478d8d9a1b2c3c68a8d1a223eda546cc5d1a222a346908c971b5631b465e801b258e009c40f882b15261e046fc4a938672309403e4a8d993a348c19c92e1057e31c49638469104e207c93e882b05f2099c675940f196d2a2e68f846318bd2a26631968b1a5d1e363628c5d0d961b34145940f0f1a31e49528d668f1b0a2c16d85cd281e0ce45448c250f192a2668f8d2108b634723c6ca890f1a32f2544ca891af2116c6a54a898f0210548dd86788f1b35446d591810f021e34416490fa52212f23dfc58d0812044c3df86ff0a0d22361f880fb1031200601a804e8f372e4c3168b308eeb405c5c790148893008491e84488ecf1dec9a346fb87f20c2c21846e987f20c342184645870e18b43a645978e221c34619453787fa1fac21844c98eea464a0bdce7f1d5e05ec73644218ae62b7a20fc6fb09e90fb63ca8e43169d0f860588c7901590b561fd83f90115073648d89151192484c2ed86e909b1058e0b1825f052d058e9ad829c828755d4860413d975e3ac2072c30d27150376b1e8f70808f11ec244868c8087050c021804704b62e82023c38f027a010ca8d80470e56483c06e8367085204d410c842b0ff61fdc3f2822f0466258400c826301ca058c2c98aab0a1252a437f879f26e62f04577879482c7591457796c881cb15a4b228aa4808f011c1c7813d00860d9c214822f0856050c072880102c60f045664163871e04f4021836701ca10ac400838f027a010c1b38429045e2bd2072c38f027a010c1b38429045e050c072816315a20e3c09e804306ce10a41178143159e011c1c7813d00860d9c214822f02862ac41c7813d00860d9c214822f0466050c5658143027a0e3c0218367085610a40fc822f043214e455087c50b92247446e85b10aee0e3c09e804306ce10ac214822f02862b4c3f78acc82c7011c1e0838f027a010c1b38429045e08cc0b18ae6835715a40e64163871e04f40218367085208641178aad008e0394198838f027a010c1b38429045e0fb455b8143027a0e3c0218367085208bc10c82250466546c2b081632a422b720b1c143027a0e3c0218367085208bc10c82250466546c2b081f90856094c1a4870b0e5e058c97b8b4482c714d43e2816302ce004c241847d011a01b45768af90c52546439a829b070e244c40c81c70f36397a072c38f027a010c1b38429045e546c56d8047071e04f402183670852050ca8d822f01c905862bb83f52a1103961e08ac8808f0e3c09e804306ce10a4112822f2a362a441c7813d00860d9c214822504660584072804708560864117814303561fbc54b429b8e8e070e71685b083572a4c54c877d0b2e107a0b0c0e5008e04f40218143071e0d9c214822f043210ac11282332a362a6c3f28a930386243a072c38f027a010c1b3842b085208941178801152d011e30c94f9008e0e3c09e804306ce10a4112822f1515011e30c838f027a010c1b3842b0852) (q (ReplayFast.packedGroup 6 0x2b26184938a8d930bb4564847b1c3a1b243008d4989025af2300c4410c1e10f46968d430c0235223abc623138d1b2670e848908f610f424086c9188e1d5c74c8d411d7e346c74596228eaf1224364847b0ead3b7e244847b24461d6439086849d33120436491a11d313afe23d93669d333874364844114d6298c912862d138d3a2e244847b088212046be876d240539ee73d8a669d0f1f2c5144e8593761f544e44e7b94ca1f545124e7394e629ac3e78a269cdb0c544b04e6994e229ac3ea8a269c9339245284211890e005c10896369ccf25941158a549c9329c43e98a6a9c5b29cc3e78a6a9c3b122423d84c09c231224157829c9bff29cc3e58a709bf707049ea4dd58a0a25526e9d5e727b607fc99d4dcf802a4fa26e4c62312c536fe243848129d616626bccd79135208144d14db7a6d6180a4c8c99108aa262a6d5c02f2759367612e861682a70e7c0a94d9793ea36561dd8a089b274fe450e4d7b9af60ec41da89de9af7274c1df8a2a9af307fc0fe8a209acf359c4e883d11431359e1db83bb13bd24de2d589369ac3099c08c804a9a97445c21e8d47a4ee431a6a2d4db2aea435a69fc43d07d934f638887469a5f10f421f8017026a4c72695c98714120f04515406b81460674035412381f607f40914d2381fa0e24908874a91c3508cb33438589660e1237ac51b087a13a42718c668b631bd4b2341258b62238409244a7894e00bc0e0807b27be076a690c55d01d6158a68fc5ed1dad0cee19d80c322ed34761ad834923b505de0bb8f631f052bb65768189031a06147394d1b98da220c35c4d178e821cf457748a391464a8a683c7f71645340e74290ae99f7098c3094cf999de45b426885cd253615020e4c4b705ca0722090c2a70dee0b24000812099ef5afc937453ba4a24c8c2d4877f0a764c1258fc6810fe61e721ccc399163d33b63b6871f0fbe1e62671c55b269d2cbe3148b2e99b31fec1c5830d2bad33461fc830b199708bc99a400980125702576d5771cd2064c74c48818ee21e7a38dc9f10faa27ba1bdc28900a60e3c1244353806656d2085c10b020e16621a0c37b0e3618ac1a0887f11020d4c40a8aec99930fec1fc8090998b1c443a6483f81f60f9c40c4129897e04a441f84de997b1c343e9874a99730fe41828430996f155c3fc9208996b156c8d64cb187260c442154caf88560abc9304cad87260c442144ca18e424d62423c2570c4a09d2373c235100a2e2a27fc3890f9a03f4a89883d108e478c48f84ff0dce1d2a64cc73b06aa231c28141c9a7de024a080c6ff0de2051cb2484f680ef01dc08081c892df033c065896e99233f347ec845b1fcd322ea158f2699133da4756488d8e722232641c0cb1f4d223612c888c8d4708bc8c3406986420ff43f791f108560d6c35186fd190649045c5822f043a01a4a728c990dba1b7c33f8648990f03ec7d44c838d4e185a63fd2010e99049ea4691ff024d1a8e19087ef07fa47c49208b8b045e5a6c3de821d00d21a8c14f40698eee21e4684969b0f7a4b642938013002e1ab4034916f247131c61c5842a98db1ae413086be892312442fc868898cf50546bd4937894a24dc25e43e587ca09541bf93e498871dfc2d48c428ab316b4b0e44e589ca13b42ac4c638da21e243424c5f84860a622eec4130312538a2ecc5d90dca177262cc5a9121e4c6262bd3bd21312c7e12d8b1e98ab493c8e98fff22e5314e0108e0098931294b1d4c439bf2308a620cc3718721f5460e4c3f84620142619d1a92a562cda611d4ad1c012fa64158651110e00348c84bcb89c6369c75f4bc19c0245f48c84ba1987e31043ea8c2282ef05dc0c88ff4973b0d741ac81f4877b49841de4b5985622d64adb4b9b87ee0fe49704b9987160e4c1274b8f87ee0fe414f4b8d8c7a013a5c4c89d04a12e1e74387088f1f1e243c79346871b11d433842dd85ba4772170c2b50932197434693c9239a330cadb82e1287209440ce838d170b1cac1a44b8184b21a644744b7d87f607d2138c25505e609c25bbc50f11851b36051943b056e0a1473d805304921cbc92e42d98d9a0a3405382d915952dd62938fb096e30a9ca0188f511fe20ac4149191000238025b7c59d22b52db624996a496d758ac3454b4f8cba126424647eb8fd61ef2148c25b169e0a425b1d2ab09792d765a881c50a2a02d4683882c96b7045408b4b59a6f209425abc65d0922330c2fc9484969f0d641754b49896a38422a5c4b70a952d1629794c4966356eca014b2d859223d447f9267001222ac35288b912560bec3e88f20964b028c5924105820a05022a5c5530a96156c9054b25835e4bba2a2c4e90a89234e3c288d29187015c8cf44dd81fa170c2de81f90a5a137210cc21927d509ee388827b11861d2a591c3970eb12c86202932e963f1014ad64b1d8e4654e258ccb4b23d2365a58bc0fd025524ce2be83f504f65424463893295f31f942154aed807e048a575c72529f52b86387874c822b04547f64add8fee10aa56dc0fb03fe365a094c0fd025121fe38d887f04e92b4e3b992150d152b4625195448cb34f2424b85f926e619642ad952e959f1344b3f4acb959600d401995dc95970134027828122f52b265458d3315332a64b488dbe957f154c2784ab78aa213c255ac651096222c2550c28704952a666c08d2302de363c5588aa102de) (ReplayFast.packedGroup 6 0x93c14f85f123c91d5e21e90c3046a1e044b246018b0a21e2068c0d10c02187e18b8489061b0c3414c461388823ba2300c0e50dc203422eacdc912b503464b0843d0baa2e2c06880a107d9034622085d5062a3d8c30980e5087a034453192411326005c2438b8b043a05942448bcf0c025a1c3148cc68c03187c3ab8a5b0e422c8a068c441062a3d8c3098b8b046a352c21e80690db2034465c83f92bae31c41cb824f0d561c9c66645d581ca175419086e08bab122458480e508f610f492089db00e6521c74d82a920dd160e52d866f14e114ae2958a5a82f71bec14c417782ee05ea1a6c30b226503966a58601087a1754072834d178e0fe42c186a31336121c00b842f2bae490410e8235072e0e2c07681651f0e3f440bc8993132a263435787cd1331160e2ea858304ce29a25e3c34d01ca10bc2ea834d0b06099c0728015171229a4114822f00a24f240554a69887a00544d8c04f07d9266e2ea80e50dbe3502355c6ab1336295c3e38a5493371f343e98a788d5729d453b87c914a517561a680e5091217541c58c468bab17542c145e994e228041e98992869b17a42c182b313a6289c1338d4b0912528c126829d145219f41cf8e9884f31104355916684e709e41a6827291c7095c8fd489b913629e43e88a5491371f5c3e58a5690a725943e589668ebf4e5c50245d584ce1752362c7d70fb229d233dcedf14ea1f6452a45e981ca352c20a85d9887a419a2eac5ed049d17161208fb08b07238c2c185d523124e5c1ab839b136e3ff41d789b88b07175447191cd0c02352c21e843f0b065224203947d0ad229ac1c187d914a21f8c2c089af1486040c90c8ab7146d160e6a586690c021d7c2ea85e91c5a11048e686c522ce29a453285c514ba160c429889b0bb1171621e87431a5a115452245839a9619a4300875f0baa17a471688e308824734362916714d229dc3e88a5313920fa412d8a65065a0394243847b087e120433d85c50b7a266c0fc856908aa2914284858301f20da44d882eb00ea073a534c3830f9e2984534870f0b8e2f1a716c48908f61a247f68a6a8bd317544718d4b0cfa38b447186830ebe17a47dac489088210fc3ded1e50539175647187bd0ebe18044dd8fb51f6228a43348441087a10fc513867d0c6e288c512870f0b8e1754457891515c225cc5e68a1f08aa4282570c38915c13ed63de88e30d02289a745c39b23112ade3948ab6937f29dc3e58a7491c74734471875f1f6a0a4c661499b887a105483148e3a39a1ef43af86010cd2352c22089bb13963a1474587d722d2271c4e089c50d8a18ec363950d1386266c2b485810e2a171c4df85d508aa040c47191e30a053ff639e848908f6110424087711afa589a7f6c7d50f9e29e43408a729f7f122423d86410c7e1a127dcc415082e403a3dec0e509121ef41c98c469f6b122423d868b0c7a011a7d8c48908f6190431f86888f7b1ef44e386810cfa09323dec75f01ca352c4e589c70d8a3ec44e487c7139a0ff43de87771372495c1c583bb136d3ec60728397194135264e38393144d3506300843d1a82350c6a44faf8456258a78cc7d314413b7e3ea87d714a533663b8889c99431224623d5d70c5210aa5c4c0150902023c10e80928ebf180421e90c08c530fdc14f46018c321804623875f19421a0433e862908822994912824c8c53311c650867d0d020cb4300861901ca122423d844109023b7c3148cd90e7e1db46be8b889dd31a9c3074cd98cfa1a046a58f190f9e3ba47d78cd901a21b7a66cccd904a13ebe22086131ec70d6c8e04f19888229a491289cc9dd31104512922513753b7e33e8d4b0882296430786130d4e0d6c1b38a6108561f3c5114ca18ebe328476f862b8c5618b452e4edf891218642208601188e1d7c6508edf0c1e1aac33f82989dbf18b45324ca18ebe311c300861901ca352c6508a651cf6299c4e287c70fa60e4c5348a4d249608d44ad4ca1888232843074ebf8882296491289c29943110491286a71392272c3e389cc8ebf18642208ca10c260d6c3af4e8b93961f2c4e64ca18c32311c65086810cfa479c1264ca18c3218046a58a67194229a43e591bd144932863008a67188e1864244847b1d162894650868d00d2256a745d1ed078e27fa743c5810a09311e30c860101ca110453192250c260d6c1b38edf0a563a1c2158a268c4708d44b046018c32188c300843d1a663522300c4890902311c3004d4988f635223abc75714d5187e30f89c69d0f29ac2058d4b087a10fc3a287cf1cd2296c539873f0eda34cc8bb4e1d8e7e1c6e3b693468c471c6c3118a8c99735a1c8f880d0951b1874546462389f6188a564c61d1465188e38d86191592187c3118e2314b92b2630e89c28e37186407286df239a1c6c33f8249294619f40728d4b0d5e2b241c595d695933a143118a751d0e29da38dc71b243a19f42ff8d4b0912120456486c31972259c4b287c712c532e630c8d4b087a0fb4310828914ea29dc3e587c91452294c11a8cb895931abc8e6471b8c32039436f46c98e362792072c6c915921b2470e867d0cfe352ca5180e51af63a2c74c89d30faa277a74cc441087e3afc50c8a2b07861f3c5028e9914f13afe220843f07a20f2c3e389f5141228b474cc72f23c93a2e74589dc9d0b3a144e54e8b94ea0f2c5144dc99b92251a70ec6c92072))) (q (ReplayFast.packedGroup 6 0x13c2623c0ab01ca23044fa8b098f3a1f8e6a580ab042a29a43f18a2d0f9a28842a88a1d019e10f47c04a69865a289a3f1c76d0e7e05b4243847b002e4d1c394855f0fc605941dc8d09141123066a5843d087e1f3c5848623042a05b46a5848708f610f42af88c1082e0f141d98f6d140e27cc2db8878918305b42438017115e1f8c0b28d09076627cc0678a0a915f28f40678a068bd308540558a290bd21c661e28a028bd308540558a2901ca0c4c2edc3b3142d136e39593fa86271cac9304215815603946a5848908f610f410a85e909b61c6453483130bb6155c2ad8e990e7e1db44578a531dd20cb4a4493470eae0a1c7dc48af9a96039405582150bd2136c38c8a690626176c2ab8e990eda156c30c852d07061f645288a310e2247d473381cd0e99176e30c843d1cd219ec86185530bb63a14127862f1cf6095c45787d514761c4420a8c5a915f1e0453a45db9cd21864220863d0c6e39ec2ed88af122a3b7c3ea948d1409176e46087d51476297c2e387110bb5230652e8a750e2a2302189ca690e32136c0728441087a0c4c2fe8727188e3b7e50183c714e9311e072843d1a961c640558313088217f43938e6909b61f5462391f312c90c4e534871909b617a410a80ab01ca352c12782511fda3ec43ec8441244a10f42ab8e6714a22934189861b1dbd3fb65348251049e1c6426d85e9042a352c244847b087a3fb42ab855b1d32294c3b68ee92d360c4c7dccfb928e634327f6ca69049e1c6412880ab01ca352c7d8ce6906261b82534c0e51a9610f4861878114d133a6220843d2a9129a66a587190156039410a85e909b63ec47f6867b1cd210f46748a6912c93fb6072843d1a961c6410a85e909b63ec486182450482311c3ea8a5d0cde2772745c3b1142d29a611583191f711c660728e8b14d21c647e9c441087a1c8431d85fc94d3136c2f4821501ca352c534855719da39b2534c4db14d2352c26d8dff0bd208542448441087a10fc3928aeb23ca0694ace8fb89d17136c6a58489088210fc13384fb1d1637fc7e982410e4a1ef27e9c4fb09b6099c7458a6994d20f1c5004fb19a96155c39591fd1d313e165288ee98fb229aa76fc41520d93a6674c8a570f9e294a74cc7d90fa229da745ce8b138d39b653987d114a1399e52587d914b91b1620386af2c25136e05580e51a9610f426d86c5145523062e385da8e334e5c12744db9cce17a429682150156155c2ad8a21143a289c0558a2309b61c6451491e71c451c6638c80ab01ca352c3e68a2d0eda184c3cc8a250e56186c4fa81cd2919136e0558a230e3203946a5861909b628a43e68a2d039a1db4a4687990e5627d226dc61914461c648eb8635049e289457585c7018e176c46084da9ccf17a410a80ab01ca352c220843d1cce155c3938799144217f43b68a2d0f9a289c31d8a289ccf02ac0728d4b145638b621e86c58f02430a2f4c6c5015617a43118a2a8d8b10f46a580e5177e1b126a0c45514c52e6e21f8e868d8b188c5cd82150156352c7348c470d8a2f1c21e8fb8988f352c53a87cf14f202ac7348489188d33a66a58a750f9e29e40558441087e0934124872f23ca33366bd8a18988f0a645e7c4892d361ddc14e46c58d8a399a5e3c31912c92e6e3118a6897131c8c2784a6981ca110421e8a690e4217f431d8a7094d310f400b9397140a093c1cd8d69147629a44be80f32d2d29a68d7864114e1188e072879c869b110421e85fd0c7e092210ac21501ca0d3410a85e981ca352c21e8bbe869b1e744cb42158156261c6a58487002e052c10a89950fb21f3c4c6899913261cfc3f1876d065a05949a38d090e5626141d78982842b02ac4c3814b01ca352c10a898d0fa233b44cc42158156261c0a5954112d215444c4801701de10f49cb96971305052e6a5848708f610f421f8017132e15943ea8995163a4e5c39180d181da13da055c0ab14d2188c068412794d629cc3e38a7081a302ac6a5814b01a20d3410a812714a229cc2ad87c914e1085605580e51a9610f43ce8bbf14e1049e534814b042a121c24080d1069a165411280ab087a06945758a51135e25ec51b8a0114e603342bb8f8481a302ac534814b044a08540fc80d10c3203946a58e490f3a06942ad920f135e25ec5358a37140203ec1be80cd024d0d3653480e519da0e5c23d814b0452352c243843d1ad215745df8964829702ac4b085e914d202ac0728d4b0912121c21e8017043a08bc96e80ed27720cdc1c5834d14a2264c50a89af02963f4c67493470f0229c43b6939714e62c663e68a6a869b0fdc1a6842a8bd30394243847b087a10fc2f4879d0abe2c2639484f695f70f4c50045e99a9602ac7248aeb0bd129a62448a69053202ac217830b12c129a621780ab1cd91d5e39396b4862f122424083f92c0d0c3621e90c4815702ac30f842e81570c340558397062e3282186c489061a02ac1cb84892bae0a62055c0ab09120c3405587572d0e575c4cdc38b04911d5e0558489053102ae07283170dba02ac5c4829318d502ae0688757045e0ac418b80151e0202aa3abc31701ca1b743ab879d1336352c00a80171736258ca74842b0f9a2e644b3876d23e9266e18b81f9002e08d465b8afb04421544077920f128225344a2895301f62c623abc31701a203946a586dd0eae1aac1fe91f10d5e31c42448441087e) (q (ReplayFast.packedGroup 6 0x21e44d98c8714310f9631e8441087a10fc39691cb23ca19fc666414b808e052c39d8a7081a310f421f8017163a1c8c6b489ab072203420a5c04714f2297c0558441087e111451d872323ca28641d7875e828b1c8c0a540479a961f5c02381451136136cb4d8777076a283a0a5c39126a1051602383cd12de02ac0a5814507ca09e43118b9b080e1abcb4d86c70f821bc43bb85692a72493442183e70bb626f451a8975145e140450545db888a270c52c897914822844280c37f04ae03f422a833119310f960a28313015505166a58441087e487439091ef2a721cec6ff8a37138e25ec5318b9b23ca0dfc39c82571486285425f80fd06620f8c1aa88c708aa1402023c3cd12de352c0558047028a052c2ed83e51bfe1cec31143e5815612242408b9b0c021b1c38c86f12a720f948f7873b0d790f9618986a70c7611144f589c314b225e45208a1105e61ce431283e48c77279c4de8a3512ea2b245178a0b05e61ce41f2c03f01fa0f922edc0ab243a188c38c86f10bb6491a311ca61088a28f20a2cd4b0fae226c26d89e90f7e28fc27d8d4b09b627040a2837f04aa0bcc30c86350c762934525862308aa2c747ae897711e6219ca884047879a25bc6a587d7008e136c4f489a909f627044d28145828a292c39dc9bf0e7526961798d4b09b6226c220843f0c3218d452687390c462c74391897723ca03ec01f8a0f07cb0cc41f241458b9a388a023c3cd028a0f2c023414b887a10fc39189ab029613c239dd21d294505164b78d4b088210fc4c98dff135628dc0a28a5b0e4247941da8a14828b11140554047879a25bc055843d087e005400b8047029626044df8145088a2e244c44047879a25bc00a8481012602ac39d89ab134a4874320804714bb254c2228958808f48b418f8065008e1b824d2c9ab015626944a48953088a25644dfc67f1fa526ae21e843f0aa62e224d2c0ab002a26ac18c89a528a126ae0558015015a02bc03289a580a22c74a9c89d50e4211144ec485393d611144f34843935611144d2473b8456252c1158945079a25bc00a8227045601340fc80ab1a96214c4a08b9b070203ec4aa873b09f6251c01f825505e62c5c421883d08ba319441f496f9a961f54205801509022654734867b09ba25bc1da8a170eee5a6c04989bf13ba3ebc4b1831900ca02b24dfc48926fd25be6a584dd0cf61f5430083b5142d1c6620495268c4702ac6a584db146218ec2f4c4451495176e055921d0c820c4e52d8445146d08562228a5c839b1cc427c40e589f6582a067c96f13ee03244ba40ab9a9610f4072821502da07342f483130e32188c38d90c3015629e43bf8f8309e622ba055cd4b0c4602ac10a83130f96176a055c21502da073431187190e360c4c05580e51a9610f451589f521861dfc7c180c9019e25cc58e8a1c9183226c5168a2b0f922882311c3130bd2073405580e51a96188c3f191d71fa6093a3f1ce6d144d188e31181cd0e3e1c64189873d042a05b4055848708f610f4aa085512bfe0d5c9a387711f0205b458383b313e603244b847198626073410a816d002e1c622f4c313039a08540b680170bd21c6607a8b1d01d917a605587190bd228ac0e6821502da03946a5843d0e362efa38cc1cd042a05b4072848708f61c7c3b68e1d0f2e0d5caff45e98e3217a238dc48708f610f421f85650e4613da38cc3cd042917a610a83130bb70f1450244db94e21f5c5284313a72e073610a83130bd2176c2f481cd0e32136c46083370e56387238cc5e91a961f542f48215062626fa2f4c21502da0c4c0558d2b015628a40e68a691c3a1cac38d44db839a08540b6843d002e2ba407a87291a6638720e6c017042a05b4243831302d207340558d4b087a17a45148a27145a1f1c515871909b61f8c7b681768fc702ac2f484db13ea28a46a58a2d0f8e28ac467821502da005c2a880f50fc5136e0e68d4b015617a45138719145228b43e38a2b15d2136a38cc21502da039423d807323e601b22f4cd4b042a0c4c62382150bb60c4e10a816d015603946a580170bd2233c58484dd0ee20c4c58880f511821c62584cd4b015617a4467821502da039400b8a29145a1f1c515877106262c444fa80f51611233e74c88ce8bd302ac6a58441087e47942f48c890cf628a478c8a2a991308540b680e5090e11ec394855f0f3917a610a816d0bd234220e6c0ab1912352c0e68a2b01ca38b2644c21502da352c0e6867b09ba17a468482151a9607344df87d50bb526fe1d98a188bd3121c00b81690c02059226ec9bf0faa1f3c53c41cd8c3208540728d4b0bd21c6c19b872b062638745748c47066e1cac70e821502da02ac0728d4b08f628b43e68a2109b601cc12089bb0f3a0e1c2968551048e28745118cc50e22073226dc0ab1a960cdc3958e1d145a1f345108017042a05b424380e5062605a421e843f02ee322426d85510b6e25cc50e850507121c4406584dd143d2ba60728313042a02ac6a5879d066e1cac70e801702da121c0b48fed145a1f34510855101de28840b6847b0dc610f47fe8ae91d2205cc73f4ffd846225427f6c3370e563874623c7cf0766286a38dc21502da02ac6a58017188e03d43948f6d0aa21c6c3ec8e991f7329447d8c73f0eda0cb49a3471b887a28843e68d331a6e1c6c5164f6d842a05b400b80f51dbf1ca462dc43d087e) (ReplayFast.packedGroup 6 0x17a618486c48bb74c042fa4585866e4c2a2c0d44f2cc9136e00f9292883b58146c643c18b6a3bca1aac2ab20610d0615495828663590434f43118872572a116c4410c7104ae0728964820702dc05740e581ca08b45358103024e08b453983fd0256011c386831105da10b422083951a9225eca4e825504ae27b48b48a62845b08b4188c103025610ba116c61f020505162f48a3081cb040c1cb812b024e039453983fd085903960728103824e011c0558441087e28b40a289f50206289c39d8a23088a287439191e51b2907360e28fba8207011c0818d4b14521f4c510812b0b85040e0238d4b14521f4c510814513ea0df41978127145a15a42c08585143e268c6ca8103008e28a439a8d4b1cd2049c5168441087e1ddc8f294272d361a4435386c91cf60fc412c888506aa23c4463949311ce288c3968a1c828b049c0238a2d1a96110421f939714521c343e98a21028a07348f28d2a839b011c095939714521c346a587d314420514243847b0e6232120a2c047039a287405581452ae9073621e843f01d6154c0e64145808e28a46a58e6901561114511872f0c7a3a14322891b10ca051492e8972828b352c734863d1d0a136c0238a29070e186401f82748257011c243847b03f204ac11683111442289c20e81450ac64e5c1a04145808e08b40958a270e76288c0558331028a0f02198c047025608b41888a21144e10740fc89f506620d0220ec73b144602ac58e83c1888a28721a0c9f5144e005c4b98341143a03cc29980cd1f4d0d0639d8a23087a10fc39184f9249a031c4dd803f06810cc6023822d024e28b40cd8d091b290c46023822d0bb608b4023812b01a22874243847b130e159429c8ffd130e287400b897301de320a116c12b024e08b41b083fd07ee101c50d87250776281a116c22d02560e5c2154301887a10fc39184f885af005c243816914a2280450a8993146e481c4d7422d824e187c539841d02560e5c11694a10fd508b62448de306020a7c6a581270c3e29cc0558487002a005c6848879284e0b5cab681d71bc64e2c0b283150622089402587830f02393422f90f68257352c19887d303f2049c023822d1cd228b451083c10eee21e4a1386012d3615a42c086a713461b2450f8e7b07e2040c12c860302563ff44b9412b8e6a0e24095883d23c61bac40c4603887a04da1e0c047045a352c19887d314420f042edc22b12a10f060238d2a845b352c19887d3024e005400b822d07821aac72494e900d20f544eb43c19a961f4c116816d090e005c110823502ca259c1e08d09129d08b62ed822d046a250a2edc015002e263411494e889bb0fdc6384331824e011c5148a7707fa0cc41c5842b008e28a46a584dd0c063922198ca03008e28a41e989950452258a0a5d69b0531049e0238d4b0f460cc4355812702961f1c51485db0c0708d44b145db9a961f1c21784dd8642258a1f2c38b07ee10b20a5cd4b06621e8c3558047090e11ec00b8a2b02960f942ed84dd046a0884116806d02ca15944cb80ef111113766a583310f46049c35580471456180c26e92428c07352c19887a30d560f94243847b1909176e24384810466010c08585c287cb0cc40238a2b1a961e8c09383e509bb0c844b243e58f46352c1988127065a011c515814b0e62101c355838b07ca10c2203c489090e0dac1fb876687cf10f421f890087cb08d44b2414b866229d40238a2b1a961e8c0938441140a0df40a5863714ce0f9430c863d14be2ff448988eb17025a1c4f843e5aaea02aa0a5c0ab2aea0cc450280471456352c3d181270296272c52f8a7506fa1aac3248bfd04f2246c4f88865165e277c37389648297052c51d8331008e28ac6a587a3024e1aac244843d087e120400b862f0e5a299c27b84f10aa603b41ca8233246e1ba452389f10d860f9a0a5c3311a961e8c09380ab02960f94317957487cb110431b824e829702ac1f2814b0662352c3d18127015618f4aba43e594ce281421e89cb026e0cc453a87130c8a246c432837d108d0cc66a583e5080e034419880ab169a0c4a203ca710f9229421f3c69908aa43ba1f2c33101cb0e5c07243318f46011c0558d4b118203445138a1d0e764fe2023c0ab1a96102c02387a30f96230426e8dff01a21cec13bca3b0297111452f4047808e29e46a5814b0cf6102c53a838304ee297c53a8d4b087e189c5fe8913123e23ac8f183310d8e26cca138a1907ca3a1c52343e58e6a040c7d48d4b0882094c30b8e7b04b2115436485030ad25432198ce690d221abc35386c91cf60964474427784ee352c205814b008e29e473485011cf619ec53a838307ca3a1426d84070d5e5a6c3e086c70eee15a42c089b31432291c1f3833108aa040c64c42779a96102c0a5804714f239a42808e7b0cf629d41c183e51d0a136c31680ab0d920bcc31289df0c7609dc30186910bb5180e433891f10c223ac30186e50e9918ee234845f12ca0c6483946258c5a0e0c138862d0706219c48f874d088210fc38583b123ca28622edc67f178e1b72280c62f0c25136e734825704aa39ec13c86c887cb352c73484410c7a18dc73d83e504b21b243578bcf061219fc36c43e594ea352c73484410c6e39ec31e83e50c4253ac28043e594ea352c73484410c6e39ec310863d0e6a25f41f28a3b198a247c26d85019a52291a26dc5810f7e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x52f41d7894e846707cc4fa40ef811a1c7c077896312ae352c0e187d912a103be06680ef011a1cac4a640ef811a06d438f8963018e1f1438581f2819b070c0468017046608fc07787c50c8a1c2c394871f0e564ee45768969131226544c180cd03e5191607781c304660bc411f8d0b011a121c2408e1d12ae250c4b385f50db24af468c45f5888210fc482870881df255c6a581c3046608fc178808d002e1c643ec87fd01de1ba43e88d0b011a17d470e8aeb133228f445786448ffb352c046872909fd1c660e189508c8b14d47ba463b838602347dc88ce8c0f1c3c30d87488beb070c0468ee91f62233a27fc1c312a202343e8896107173ec44b3423b8fb2258a119c1c3090e005c119956f273a25444a1823b05cf0f144a6423b802e0054a74808d090e110421f84812a361cac4a98e1d0e1214d44b392bd0db2371a119c2330386023411d93b7129e25441d98942846f287c2b88a2c846721dc4a141c385ce08cc0468015002e254c47181f90386546c907838b0c8a25040638967046e18ec21589630ffa53a436c84ff0dd6255211bc2e7011a070c1c5864512ce483c11989532a36238c303894308f601b4243843f09020da41fd92d72bca08dc4a285070aa21c644aa41c3811a08cc4a9872905ce005400b8c5b0aa253a40e1894706b232820e1c017002a023411989530e52238c62d855129d214b44a681f90f8a1f944b386d9038617d24a3c08d0466254c39482e71a9610ac1ab83971c3a258c3e6896691c7023411989530e52181c4a182e708f601b4220843f085e24143f5870906ae238a3f5c35f06d610a2173c08d0fd60b9a482c487002e1dc43c5816910ed0b9e176808d01562a6448287291c3a259c4a3808d1a961f341734947928e255a4d2cb1914a125be38f8e1c92cb02344a5c43d087e2ada4a3c08d087a10fc55b89049253039c47949058466254a479c7290639231e3948e1c8c0f0234119843d087e254c394855b09e117d60468d4b1a4e1fdc4b1431d887a10fc2ad84f884670c7404682330bea181c4b046e98e3e258a303c691011a1db439f8267088210fc19686a70e12256c393871f0e5637244ac8963129a24149b7948c8467259c119896085cf543c4b1423389a2231c494895701560c740468441087a23c44b1838711e61c9c33e85fd0c3218bc4ad82e704ae244c48d88eb10ca09d422f803f0c0e250434c839504661ba44a548f389a2231c47948f191e202aa494c0ab1a961f344b1896111e31cec52e48c7811a1fae3fd89608db3231c3f5431d89a2251c4788961011a0c743fd86d911e7297405548f1928e023422089610c6e1fec65c48e794e61a6453146d98c7a19f436c48e386c210a2046c08d002a1f1a454c9f104f2299a297c52f1151231e2b4857107322552460c43d087e1cc4278489b891211ec34282470d1522165388a01078e289a32cc6591395211e52f89fd078e288a3f5c57712891f1e02786c48f7f276c1e88a008ecf110421f83372cdd1d7e4e983c7139d1d3634f8d968e3315f449446e58c7e1b92389c4411b3902364b0808d12c91bae243843f0902141428481130b2907ce1be81f31a4d0e6621f81130a0d04ae243801702d607c40b4408d811a04ac2208637065a0e620a1c43d02851b1e1ff8cc287331e8c244843d002a12044ad8d3f009a1b1c37583990d86252c34c833121aa42ac23090b88dd7256c3d1843d087e25146df916312aa11542be90a521ba119c87e46c78e861cf44aa896308aa18846b545e9951a3afc3138a6484b71a64a4a41d984b65542046c0e503b20232178c015002e1baa046c08d12ce17a407287e70256110431b86c7087a256c4b189511296188483c82f1078e2524120894c811b04ac1968481002a0234047843d07da013467083988dd72544a748205128119be22a90de825719bc4b2812b01ca07663f78966825719bc4b280e50d961f1409583f70c7a186422086370d8e1d8c0ec961312b625644a58b810d3223bca4a41d98cde04ac1fb8393065a1b1c00a8481011e023412d842903b2074c37c948a825719bc1c9863d0c8218642208637065a04ac3e288050fde259c3758a6714ea297c50c8a550d1e244c475924917023f14a8089f10ae226cc5f08a468dd71864320863d0cde0e4c09588050fde259c3e28763088218dc1968015002e256c4b18959129e53a41f7868f122623ac9248b810f5205844a58571128a2f844aa466f8cde09044a88965078e2532337c63d0c8218642208637008e1f144b2895b12c625644a889490e1a0e0c33785c70e922eac2eb4047808e0394515412781ca049c53c46e799be427a372c48908f6110421e872104861a2c2fe45838b06276a363c6c70dca0a3436246e59a7e0a1436346c98912587a363c43d002a259407289610dae26c2362c43d0cb704dc32d45d58e8a251c17684410d9e183c69f895b0baa00f447146bd820e2df2357c57314911aae1bc887e8d3f0f1c1da89f28cb7514470c4659936e0f1c4dd44db8552136a203c3fd080d0d36390834c86ff196c631407787e201da138c37f04e119161fe8af88c770e4456e463999ba1962264c73f099118961e58ba68683007c1a0461f8c4e2b820b0c7c902c108661ca82188c070acc5ab4537872e14da173c7110c89099617382648c031c7c68345f587fa4782072c77d01c9) (ReplayFast.packedGroup 6 0xf141d7899714321ddc14983ad13e226cc04982f3139618dc5338259111a524c4be82c904463c4207fc32d01fe28ac46383e31b2503fe5108a2906ee1df43e9841b14460d7c222868f143a244c48f80ff0a521d3207fca23088a28743e98441087e1ddc8f284030e6227d41e889d3052627944fa8a23088e111438683d31036261c0ad89a307e227d41be832f0e6a1104119824f04ce18dc17f8a2510e209644468837111603fc069441b94421f4c386877d0e6a1cfc036848708f6110421f80150902140451286210e8e247448f881508621ddc8f287670e5a27d450e855d065e0df429983d3130e0f441d689d30526268c4f2809307e22b6c12c89730be2222c1119057037a3d621bbc32d0e7e121c23d8441087e106c5108a2906ee1404512862107c628ac218877723ca1d9c39689f5143a1574299806d07a2274c18c85f1212d10c65158a090e9a0fbe1238d7a86ef106c514832d14460d7c2228a1d118e011c1f7855f14420cb42228a1d118e011c3e2868f123a2374515806d13ea1d3421883d126da274c18c83768abf0cb44638441087e1cc48f285298e6210f421f8d2b09ff03ac27b4431865a231c5158a21090e12044fa874d0eee100c9b683d31036261c0ad89a30b2207fc91b897288370cb41f48d4b2aea1b5c634435f8c3218b41af43ef887a1b2c36786a720f218b42f443e98cf6387446387271cce111451887d914710f8e3938e1c87171cfc220843f0eee47943b3873104290dde2b482c70b650d7e30985e8863b352c3f08bfd197a1d3c52f86210a02299a178c32d0fce25bc02342e7865a01a470e87270e56094213dc07307c108fe82685a5222108f654c82ed086108ee21e843f0e5a2afa066c06d0642023611a842e80db03344b0806d11e2023210ac2151471023603680cd011a02aa036c96500d9023652e8719019a352c54a8961011a1c9c1c54237888a25e2108c7270e5627f20e1c71f1c3a0d5ca7341b1866e1cac38440cd811a01b43fc896080db070c4a88015002e53a4036808d09fe1f64374406d80da02340d8855b12a6110421f8d4b0f221e2c066894d06ee0ebc4a78339297a4794384894512ce1d0c39e895504f6258a0d8c06d011a121c23d89430abe1ca411b8d4b05ce0336046806d0f161e440e18441087e0cdc384835f170a033417881b10ab608fc68941b18a52069468940cd890e11ecaab921a80db023423d80cd00de01b4243843f002a120400b94e912c21a0458f920912c61f143f081b1129a0fbc6938771297a244c65a89450b2a478c4a9951d1ba906c60668961011a11ec036806f24121f844b381c312a22c7c4b187c50d02005c00a94e90e56555c18e879f1282254c3b0823b2a29033604680cd03621c7c11b8d4b0fe625820d8c017002a53a40e1895105da0234220843d12c61f646a581b1129a0cdc3958e1d101e1b5436b85fd12b21b2438785d48363070c4a8896307061f640468d27123e205c20d83af128a253ca5e83c5128503be4c5955713f103364b081b11a9603bc066808d08821fcc3f08719042218dc1f481c3011a121c21f848107de52f411e85951252458c4b18967128a254c1f1895487df005400b94e912c6259c4a786d9129a2abc69343e983860234aab823d048a52f41f443b194360ec44f043e9802a005ca74896312ce253c36c895912b61c3c30d87168423084404680ef019a070c24483e92aae08f4a5e829c87d3084412443e3870609ea108c0150422090c3e34211811a033434087190362352c3f087f3091208443ab824f11021e7c14f876104f20c744b1838312ae0fa41f1823b12cd0fa653089c3146608ec2e4431d81d60c721f1d5190c0e271211dc3e91226492436c87a88423023438c81b11a961f843f984410c6e09041088a5314ae292c4fd8a4d0706186c3038913075e23ac5078b81052627a2108c08d0482110431b80cd0d020a8438c81b11a961f843f980ef038608443b883ad11020a4c8d6823d0e16258c240843f090e16548b183830e96244c924895512ce0e0c1f4857104761eac51a869913cd08ee2b8827b0f5626b434c899e842308ec10889fd075e284211dca03075e285a108c21113fe0ebc50942118e1e0e0c3be861b0b8e181c489891b122a4924464887b0bae08ec4f98733018e23cc1088a0b169625c211dc43507c60ebc49c8a070ed63f142ba87a68363070c0d889510476255a1cccf85144d06c6046871f046d03be07781b1046f13fc4ab41b19a9606c404689610fe6258a0d8c0ef019a070c04684890e8a18ec6a586451a16387440781b1036a21dc11b8149018e275c5108a570d020e0c1f488810f3e283c3b0829f074a09e44488a4d245e4814399860713f6091c525423781de18ec6a586451a16023443b8949019a06d40d8814901de18ec6a586451a16070c3a2808d1c3a203c11b84870d0222043cf957d0ec20e64447894f07c60e921ccc383125a245458983ef14360fa43d485690ae20e6450643ef925a0ebc1f786d91f890fbe50380eb147908de0468e1d1a96070c2438a2d0362052443b89d30d0222043cf957d14121d841f783a5111e24b47e28569073208da43bc87719fe3a3c3c782a9203121de1518c8d0f1e1ff6152904e8c771d140e1808d119e18ec70e87d914d1191604680cd03860bc4aab895712a20234100894d128a)) (q (ReplayFast.packedGroup 6 0x4aa03bc07728a102366a5808d06d32694539408d80da121c21f8481064210bc10e85950a0e0d741b4842a80ef55d403b87410516192203bc1b1011a01dc3948069088210fc384837d0716233c6a5878b1dbd0e2e03b957500da0e2c024822f0c9a1fec5bc438baaea0054780437d811a252c03b43778732203c6a5435f8ae257aa198c4410c3218ac54685e91d7e489431389c8842b163c0b0c6bd025757ac066c0cd14ae1abc4da40cd819a26a42b889a6819b15dc2be8a3e80ef01a4093806d019a01dc404812b042a0c7c0b0825b851655d210ac015065d04ae046806d07ce3064a28407782560334034812700da122423d88050d0a096c05b8215015e012403b425b891211ec0348127100a1a14036831b062a14ac326858322910856034806d0882005405b80af00a20e4c214836707f20c5c18e86170662239c4f6412b819a01a4093808d00da121c00a8481100e202c1908161042a53d412d8051072610a40f883f907ee1654049812b245a01949d58d671341096e0368ccb01ce0da48b5421580d2049c066880700da202c1908161011a122410a8cd10c52332a10ac48708f6158c093880700da202c190832d087a005400b8051072610a420393b909e50586036843d07da02c405786d1013103360348127011a01b4243847b02c2202c1148563087a03320b0c06d087a08ac2dd80cd89e634bca28408d80d201b418980cd024e09dc046835f100a08ac12d8d92811b01a43118313019a049c1bb87c504ee08540368015011a189caba86d1016e0f84057837d1b2620140a2868f122649240b0884307f64cd492a842886fb111403683cb13aa019412dc3cd0765023610a8a33127e033413b870d00d2188c3b181270f8a0234189806d091211ec220843504b619a434686d10542183c1988a590c421a5c3498747122a22f43c385310a72221c1d9881f00ca2eb45d7425b80d2033409387c5042a09dc38683130c4602341bb86db0c321d1c05b806d015e244c924837d0ec6110431b828114b2096c42982eb2aa20ffc6c983b508350df603480cd024e1f1410a82770e1a18643a3891b10ca00f418989c30c9209e4599885286ef0ddc03640cd862603346a587f906bd0dde18c831f04990d7e0a280690c4610fc11b85052bd615c45208445145d08de24384810dd6163a102c1450efa188c243843509021bac2c7820520a2404c827904b054a12b42b8856d127651da102cd9300da12241028203040208dc1d98843297a132c14f40cd862601a431182150f8a1f3c3e68d93019a0512046c31300d202341af8126811b0c4c0348623042a01b41bb8d9306421fec6a587cd011a05121bbc7cf1a960d7e3659574863b19343898642846f08dc4ba40778c9a55d2034c06900ee55d4a2882e78516193214dc43d0a9107ce53a81f3140906c621e94de8357110421f81b080ef01a403b83e306ae0d8454c82ed03562be451341ab80ee0f8c19c8069142a1cfc3b6876702930ebc50040ff8882186431686210356271a03bc06901fe0524513806900ee0f1c5384233887a10fcae94211867a0f443af41aba44a298a0a5c307053105263f880e514e103fe0348a7100d229440348a6b00ee0df465e891d102a39246a58811067a03fc3df846900d20ff40368015062a332c4bd9499135e0874656832e81ff01a47248d4b10220ff403b806d002a0f4c1dd83d102920c54665814b01fe26120a5c06908f639246a588110e7e110421e843f06721ddc8f2948b0e5a2d54aba910d244e1e142a4414980da1224220843f1ace26043bb91e5075a1cb414c899d13aa334456d896c80ef01a403b8a0081ff08a40328cad00a202c203bc06900ee039407f873f0ece1ebc3978441087a005444d82450bfa10741b68043065d03fe39f80ff13ea1d9c3bb83ef141103fe03480771402091c39f87670eee0f2c1da89d080ef29c4034c06d065a01dc1fe87ef0642039407f83e300d231c4502406980da1fbc19683e300d212240a487770295052603680691acd03fe03b87ef01ca01b419083fd0d4603fc4be8a7514be187c48a887b029228145a99241132d052603680690fde0c8424484dd053903fe03682e700ef0cb403b87ed008e387446383e31b261cac0a4844513ee0f0c1e280ff13a9052610883c3078a276407fccb7076501de07f8233078e0ed403b8a030716285a03bc23301fe0f1c1da83cd08620f2c1bb8413081a103c19683e91a961f84220829b0d3e273c18e8777080634241d68293122605244d089e311d6214417980770cb218dc4ff862104b206ac4748243108d06ae34886f703561f0a14dc70d065a0fa421e843f088e0d7c3a4891323c60fc414d44478e7e1d9c3bb824713a10a6e386832d07d210fc0a2835f08361ddc1d68843088e1114299829b2a3a15a42828a40888f275414989e705e609044de44318e7e110421f8983130a1ddc8f287670e620eca18ec9fb14060e0c18e441b9416111450843f18e6213fa1d9c989088a263a197c05128a108ce19680ff07d2352c1bb82330fc21cfc244832f14321ddc3b38a050786277c14989f105e6317c4e5432f875e35ec1238a0484670cb41f48d4b0fc229d452a8383063a244c220843d087e297c2228a3b0466281439891e514320ecc27f89968467352c3f083c313be0cbc475838300da110400a84810826) (q (ReplayFast.packedGroup 6 0x180421786fb06420c6c5c5842d0d7e0d341b3953a81a3005c243807300d21cf438f8441087e1c243b881691c3a01dc6a58043002a041c3f189932a72034407680cf062604c490e8050826301b423d8103281a367c22d84691be5041e039807700d21c7c021806d002a49341de8319020648a4028407780d201cc38f80431b6201dc926867d049d01de6a5806900e61c7c021873d0912121c23d8441087e120400b87091c3a35f43b8816900ee1f8ca9c80d101da264c6cc80cf08b63d940c08f8e80ef1cf438f8441087e1c243b88e11085d01ce034807300ee1224243847b2aea1b44345868505421734083856509a2112409895931d8d04c623d84892aea01dc368918e820f55d4034848900ee11ec36886850c62173434582a128a200547df805129d61d44021843d087e005c27880f5056a2bb44c88eb921ce22947c64077aaea010c03b80690e7a01b4220843f0ea2514463c814905da028c36b8a991b9e1c2408391e5026253ac24384810b1e0584406414980d2010c03b945118f21d443aa873d090e11ec220843d087e00542408017106a1c2408387770292158c375858f236a57ac07a80cd0d6a4fac406864100a105263ff813190062212083c04300d21224243847b087a005c0b4877b0fd21f9c3d8856303de46d407a82d681df163caf581ef019901de0348073824e57e40234043a8a201cc03b8c7900d2005457593dd026203a402180ef020e091c1d98277079a364a083c07300d20054036807718f21c941c893dd01de0f843ad84330dae264c53883d513b503bea7580690e4a0e443ad873d066e110421f8709067a121c240876d2bf617d42c7899901de0d7c4c6407780d21cf419b8441087e1c94384848908f601dc08385c5048a47b43c4868c820f0054028953d086501de03b8068811b262c4c6857312fd01de39e8337088210fc3928709072211ec00a8241048e01443ad837f086501ce23d8073002a01dc120805080ef11ec039824700d22bac3928391090e120409880e900860ecc3ad94eb1b2601dc13b856506261ffc17881450b1e0a546538203207901de03487f3062501a6036847b088210f400a8077011a05240a581070e4e19f42fe863d042a091ca28805100d2555c13d4215842a5144034c149011a01dc083867d088210f439385fd0c7a1fe4034806d002a014410b86eb1b7e04aa10ac14900ee02340a581070cfa110421e87270bfa18f4036931107c1052e0368319063e1b5c36a8ce90491041e03b814b020e090c03b814b020e052433f808d00d20054a2880b700a208541d6880a860757d47cc4215a9d601b42438481100a08bc10a414b8292023436b9574820f01b4244814b020e334414c4107829653ac0a4808d00ee01a4036848708f6120440582312aea514431e86d1073231e403981070b3216fc0d481edabd20922083c06d04621224083830303da101414c430388f601cc244815b0539052e0a48077002a55d4a28863d00a10526046806900da11040a4814b2aea0c0c32583151012201c1e28617062e266c5d1431582921224aba83032c0a01dc3938441087e580c5c34303aaea0a2ca28425380da20244038ba306c2101a0a5c08d05da2a6423d81490912094c345878f00da052c68b96051815094e1768a99029202343e2807700d2110421f831506d20c0c3978ce90c32581432587090ec2094c40483230ee2459c34883af070e0ddc4338351076228b21a8c3872ca20d4428943af94523a2c4ee425380ee0da418182ed088201a4046831519d2192c30c87c500da122400a8481002e0c2c35f861704a631141c3965110ce0dde48f874e86d301a403b808d138e0c560368441087a0c6c4048727050e17f2181c14904ce09220a4c08d00ee110421e843f06d21c9c34185fd048658141bb82ed15321c243c591b500ee0da43938441087a1a0c2fe831506ee090c03683032c0a10fc1768a990e121dc430c8247029226e44dd83af136d05260a48a29143a109c4f24149829228521bbc069062a0ddc03b83690d06090c1d6c2b107310c5603b844106d21c9c21e8683048617f4034806d091200542408315016e0eb420e86bf19a20ac491c43ad80da0c5400a836719960cba1b4c08d00d201b42448809100e08d41b48b8f19590da60368069011a20244038315078a0da411a80150c960eb4028841d10fa02ba1e2c35b06ce2e8a1d6c06d091211042408cd1266a1afc77d436980d2023403b8e43048601b44048315100e08d4244801500a233443149334811b01a40368d4b011a39cc1b48235075a0c6c21743ad80d2352c0468e7306d201b411a8077024e1c9c220843d075a17f4341824907ca330a1d6cd4b06d201b4739823509121204217830b27c659f420e423d86ae0d8411e408d80ee01a4093867d011a1e721ccc06d002a0f8461f9662811b01dc03481270e4e110421e867d0bfa18f4046839900da0054118832e873301dc03481270cfa12241cc91f50ee201b40fd83e0873301a4093808d0aae005c03b867d0e4e110421e85fd0c5e18f48fa877128ca352c036847b06420c64a068927075a5144036843f002a014405393fb02621424a798398875b26644ca87cf130d0e66ac98d9f13223ada046c0691a9601b4467832101190e2e164837d80424f02046c0691a96233c0368487090202342c7842f043a) (ReplayFast.packedGroup 6 0x2ac036843f0ff220141158505148e262c1e68a1e8013032c21f80090a0a28fa004c073008602ac21e80cd2186002486086cb2189033602180ab087a1b4486040098d2216740398009008602ac21f8505019a1fbc9b687e1143e28341da8a46801319a4039804301561f14036848708f610f410990c11a6242f436286d70ac6028404d9067290e1df40048f2681a3194425488b51172241c34d85710af224f418840cb887a010c80f4077831637ea039c0730086032c07c843d214200543628051045a039a039c043015601dc06587f50fd203e421e90a11a6634dc072806d0912121c240839d0462407c362804900e63ab40518cbb025642bc0a1906719161d4407e93470b6a1664085877b217a10048ce837318da049a039c6c5087a010c0368231203e046405587e91a6634dc2cd848708f612040c480730b6a166485e812b028606dc3a88209268e215c41094d10552034414d4073887a010c0368231203e062408c80ab0fea200c2cd848708f616fc2b280fd26423c9c039809d0542419c03084132151032e21e8043215e10f4021807700da032c118901f023203e4850859b01ca02ac3e28461093e28dc5358a430e2234f425f8913122a478c90984d909be14b4a1b81870b7e22ec2b4885f025a082207ec43d00864284017806d0462407c08c859b090e11ec85f85bf23461b02065c0f900ee039406540ed887a010c85740cb808602ac3e2806d146e29ac521897b01fe1c4469e84bf071203f448a9219242615a426c84df0a5a032c076899281f310f402190a100ee166c0558489087e00542828bcd280a16e4362812b215e407c0288143093e099c1469067135e12f445c927d12f607f417f869505f901de08984810362010c0558487087a42bc07c80770fbe1e2c375858f217a42fc2ce8a5081f310f402190af022604ac09b80e501561f1421f8a6b146e29443888d3d122624548f192130262290c2848bcd0dd6011c07c897b0fca0e246bc8c7e8263010c036843d097e547426c89af0b5614d480f82131325044e07281128257010c21e94db0dcd044e243847b0aba010c21e8a3714a2044c538412780860c32089c5332179039e6a08a4281cb010c21e81b11a6e04c421f843d025613dc06386c5024e010c0558015268e1e2c08980e70476264c5388a4301ca01444808afa81cb29c401e804301561f1403686e5009229ac072897a81cf010c055812702564d1c3c58131087e10f427b86c500da121c23d80150ac6039c0d280510dca2044203831b1b2104c6093812b008610f46998d37268e044c36280ab0f16428485784610286005421f84f724e604c4521845514c608b40288901049d044e02180ab087e1204282850902261ec49834131808602ac18e864d0f5e0a34129412b8d8a1cb4391833105ce050a093c043091211ec21e843f1dbe08cc27884f311821a1439190c3018e1c2c021843d024e1e1485e4127808602ac3e281f2820f00bc94040ef87061d24906950481db08ac2df40e58e1a348a023c43f0b1a1412021c043008d033e1ae91c4811b0664b1540778e7a1c7c9a3404380ee010ca284069aaa20472021c069002a010c028839b0e3e0a2c3ae4043808601a40368487087e1204aa0821702661654284812a80ef01a40e18047808601b400a9451008e088c12d8050808f55d4a2880151e0201a4023804328a204d45754047808601b4a2880a100d2121c2408017008e04d410b823129d61c6c0b285912bd622240464047aaea0054a28805100d2005c076871b060218fc1d980cf0605010e034806d00ee03940218127008e14dc1908a70808701dc021806900da12240778107072e05ea083c04300ee03bc034871f091211ec0a281310eda0bc434481070ab61e5a098c14500d21c7c09880771a96010c00a8149249a0cba0a4c069062626ac3f1414580ee04c40348015243a0cba077cd4b00d201b45c5814501de1a0c39d879d19da155c3f141459a9626ac671855b0eda2c7c3f140ef80da2e2c034871f1a96364c0a28e1d01de32dc1894145882a2a62098c07701ca01a41ce8b1d0eb601a438f872104ed041e034873d008e0bc40d5834d062503be6a5806d0c4605143e8831316f2364a03bc04300d21cf4036848708f6110421f8015090220d4aba875128a21c2407785df0536041c02894eb0262028c36b8fb500ee1fdc3fa87710f160c8c2c784cb2af904c60349575106a03bc21f873d08f6177c03684410ea212241f081310f7a01de034957528a2005441a80ef087e1cf423d85df0536041c02894eb08821d4438480430912121c3bd80770ffe160c990834c80ef121c240858f00ee57ac0ad80cc826301a4aba9451002a20d4077843f0e7a11ec2ef829b020e014422087510e121d540218487002e1f7c3fa877100ee05ac0ce93ea820f10fc034873d08f6177c22087510e121224240822d0c7e0a3432085830fee1f7c3fa878b0d723b7c10240efaaea01a4036804300ca11ec39e8835088210fc3a8870901a20aac1f040d18bda0dfa039c073145608444fa407380e628141e189de80e70f2c3af404380d21cf42438441087e005c039871f00861f7c3fa88350e121e3c3b8816900ef121c24094510dd631e407740439a96010c1968a99047a342c20c8a26808701a4039871f1c3a01dc021806d0912110424080d1072e)))) (q (q (ReplayFast.packedGroup 6 0x127c611904918861674829959f20950a6e0b4820502c20a6c19bc0ad08c2381c14a904c801300241a943358012319a199c00926510cc60048b20865f0024b17411580120452082c00902090c8e0049534864300249e9431f80124ffa18ec0090b090c6e00488da86330024abf40df8012037a18bc00926290c5600493ce8627002494a4311801251ea186c00928290c0e0049288860300248c642fd8012465a173c0090d590b5e004848c81b7002406d40198012006214dd01304b60a6c116816102d2381c01885f3051659a4228805120a2194416b801f253e0b9a178c009051601442f980df08a10b9e00480df1ee90b5e15190490ca2015424f8c231c024a84468881e853705a49be904e852b00242f9828b1bfa114412780e9071e0412147c8b321310a06723929115a109ee9e182b30bb50206a0b808084c7417c82e425da726207a11bc00900620acc8e6959111b508ce0048c7c845b3a5c102c205092e08dc59c420d92164e12102c237045a4ba4116820504ba08cc8249013041a098a119c25d040a08b482c90190466098a102d01304f619a4102427b846e470c102901884f30adc0354277ab8a502212ed1c3046f08dc0518088846f404c8168009046e08b424b825d04ee3ffc9788663267e0ac40fd943d05c60b7ca369483271e206c5ac87fd262a1bfc44186b10a0a2fac22a8bde84ef125c32b82bd269a4f2212ec237045a09ec13c87fd1ffe4bc415886db28da59645ac85cd20a2368c9d7882d1512418211ec7810b46243c33c4237a026097413b8205045a08ce824904f041b124c8b685cd0ffa1e1433c92671172426400493cf20950816106827b040a341481b8237205d081613d8493040a08cc3fe8493089e173411e882d1b46414211ed2512bbe413a106c205041a08f41408d05206e08de11b90348503081411e845b2052340411b902684f70814788427784ee09e69b093c884ef081405782772036119ca9f903284ef116c230953f204908f611e8f0c84bb08b4809825d2092098e7dd81810a22413c152878519f1097681693c304b711848264253916620ac718423d88b63c2a106c20d205d08ee00491cd2b220b7c66d8b2116b508deae182a5165908ce68a8f1320b64164152844f0b9a005a116c16920590856b21829c84234c94966420d88b64082102cee7040a11cc1068669016e407a106c20508e60834b548c79204d0836102816123863822102c0950113058470340858012473466182e1011202145a780190ef213348bb420380123ffc24784b7089e11342f3854b0a8a2f2a0f9c65d16d5078e0bc8b5c8387227cafe95b88363119c82641ab85760a1ca9e417b8a3a138c6e841779ffe17cc9278b5882d3116c80f41659b3633c20b0c4632059052e2f682e0829306546d641438bda050c8e141458c9e5a820a1c2e1015d04ce00493ba8263065ca90412d8136022a008c333066a0042095c25d0c66220a093c09d1e4d044e39891f682170a8c5d6410797622e7c1798ba881ff06a429080f881fb41ac05b8f1c81f3002405e816525ae4ca40fa40d99fce3e6479f910f27523b1a06ac0d9000a0352077d45d29c103b65668a9707722b0a073d30d015903963fb83970e3e0fdc65740d18012098c00c40cd95de46aca6c40cb870220fc8f540ab891e12d437a4073a9b2220c577406d80aa2d14a66404782e2010e9bd92b8802b12ac9989435230206fc435400982561b14021843d002a42fc0398009002a010c05581430d96235c21e86d121861b5c0368047213e418c85585a5097a22d445988211056538479180952cf23aa2023c009028603b480588b310565834039806d008610f405586d12186402c45a88212cf2011c04a8c8a808f010c21e8eac802f19445968672802b010c21e80730156050c36890c30d961b5c0048015002e049c7808043046e166c2b4806d087a04640248dbf036e011c10683a3214242bc45b84a90979011e21f8bcd008602ac3ff87f90b36011c52289c9008610f4850906708aa0bcc532827913dd011e02180ab0f8a10f402380cd1492273485090af20ce12a422a84bd05e6525c08d4047808610f452389cb2142419c22a82f31151005e240848700e6010c05587ed0fde011c2c881b7065a1cfc3d893470fc21f9c21e86d121861b2c36b81f9002a049c32890a1215e419c254801700a2032c85e94cf233a3f340f28c8a819701cc02180ab0d96121c23d84410aba1cb427686492cae4faa00bc43d0086428405587b70fda1cfc36890c30d960cb414782811b424fd40f1801701a1011e21f8047179a35e4065896a819b1c3407740cb92ee08044b9400981961b14004806d014e010c2ec400980da032c362809b00e6010c055843d0012050c3658c8b0592049a004c0cd0d8a002402180cb00e610f4860806d0136010c05585b9087a1b4436590c301a310f411b8c8b024e1e8c08340cd808610f4850401789120afc686400981da032c02180ab00da121c00b800909fa0334115821f0b7608c40b28073008601b4220843d002a1b140508d2f00a205dc31b89912141033600480cb01ca010c21e90c100e6010c055806d087a1b5c36886cb21861b1409380a10136419c021843d214219442508043087a10d422a8ead1e4e034402a82c90ad612f2004c0cb019a0024072c43d008642fa066c0730086) (q (ReplayFast.packedGroup 6 0x127c25e40d5a91e022409e80d50296127c97892bf1b363c7a0a5c089027a035422d814b1b363c52104c8bb10be22e493e84b7041104f6044816f027a00bc1cd849325e245b467785e70bf6372cb4a830d22a504f609e92f1047504f60b7813c8477366c7ac413d88b6118c7948d3b0212386a06ac37f07060dfc170837f011204f406a85ab00ea127c0b78499279205b41f6941f08b641e411d83610642129c867423b9a860af411d437fa5e23bf40d540d581aa455c22d937d219504f66cd837f027a4df47af437f9b360ebc09ecefd1ea5035677e913a8133022404c80d5027a0dfc72e802f071a16ac3b28edb233a5a5479088b511664c8c928882b286a06dc1de827702de02b47528ea3191e39f48bf828b040a004c5ba43bda33a3a8480e84631bd10e361bf8ee10be6118c2288de705164074056816900a50dfe1de83e71db60dfc1f7828b07e216ac79088b524a24c8c1c643f1a33a116c74d43ef88c6116c6ef438da5a20e321f3c45b1d5d0ef672f8e651cae16ac79088b52646494422f8ddb029639542d58277ac1e0e320a5c49f257d04f6044813d029644e42d583bd04ee3c821dec49f257e427497480a308c6394213bc8b5264649440f4c38d159e56aa0a5c3af029616ac0f4919d1e4222cc4159181057e0ef413b922a877b116c2318e1e875f116c796413d81124bc413d839b0b560eb48ce8f21116a4c8c928845b075e0a2c09e43af8b560ebc2318e0a875f0a1c09e43ad88b643121cdc45b217909ee22d8f26827b56ec1c640d58132035409e827b26fa3bb213dc08926fa3bc47718e63233a4074753413d813203541cd827b02790e6e22d8eb284f7026406a80891daa3974a9f8d1f07ce4674b2e84631bb9035604480d504f64bc49be915f1ebe467484d92e90146118c727427b81aa04be978913881ab04bc06a827b05c3116c869427b811207a41f6941f08b63cb48ce906c83d3116c86a40d581aa06ae22d90c2825f04bc0a5c45b219504be89d80d5aa7e470c0d580ae8133127c044809901aa052c2d581e907e2118c170812f1e4222d49918e7504f50b862d58eef1dd637b42f9850f05e2114473c84d1030e2d8a13dd2bf1d4507a604c80d502de07a4231812f05c23bb4655827b1bd10b862f993c3074637aa0f4c09901aa0b8423181e906ff116c75841e988b607a2170c3bd1d65052e04c8ed501ab127c04480d50b56052c170839b1e4222d49918e7506fd0e6e04480d502960b84a0c849f25e24afc84e437fa8324afc84542e18cd216ac24f82e1025e3c841de88b5264639d41bf42e19dce19a424f80b705c10dfe95f906a8297052c249846325e24df4ac38e4e829705bc231814b07d25aac1f7414b82960ef486140d581aa118c24992f1075d03561cd80d522ae470c04a84631c950356978814b06fe433204cc49f0112026406a83ad07f23bbc33392bf1d490fe604483ad0b56035404c84b5093e10e41f885f31db6199cacd8f211172241c23183fb1bba39f4018828b03ca149c22880512a4648dc1fc43fba57e02221fcc599057e569a178c03105e10fc6334849f07ce0ef433392bf1d350f9e22d8eb4875b026476a43a380620466145845102d2014206ac09902de3b541d1846301aa3bb46558de9025e09ea06ac0890b5617cc9be8ef11bd600c4145845100a20bc479084d1023239dc45a88bb030e4c8c41b885f041e150c1e380d487470264231845b1d663ac40f4d53f1bbd026604481e90132124c23183e71dce16ac3348569093e02dca1b88b526464afc1d18e0b075a14447e043e78132124c0f4839b825e19a405b90bc813307a4044809908c60e6c1d7d5871c950e6e04c9413093e0e6c1f892bf1c250e6ea098075093e54b495f83af1c250e363c2838d0745026697894130cd2026423190bd07ce0e6c1f8d631284206ba1cdc49f07350f9e3348099093e10e4a9682e12b364afc7e042e1a57e41c204cc0b7013224c20f4c3e702de07a417043e9a1a65aa470f42e185c20e0e9be914885c3434c6a183e883d302240f485ab05c2126424990cc85c302240f485af0b56166c0b790bd0be6114c89d8db3227e0af49e485df09ce130c1c141e988c60fc42f981e905c239121f8c14b21850f9e1f396ab02de118c1f7c3bd18f60fa604291c286ff01d41bf80b687cf052c1de43e5896e0c5a1e8c48f07a10bf629082fc87c70ccc69243d38b4a12f457895a887a3146c18b43c58cc60c421dec12f016d0ece209841721250ec66129180875f127c21c94091e3e3f1c04a80312b3649fc84e43ad813a50848354209812a00c47cb92fb057e06dc17c8d61041107a66778493089e02540188cbb009a5934095923715c616fc0f4926c861b12cc18b830d09890e8e3c292f887374afc7054399896632cc95e43879b460b2469c4383a8aa06ba1bfc12f1eb50dde75693c31dad0da60c6855886c3432c7c38f2d24c63f421afc5a5094d042604a810880b30164a264353889e1144323847909ce13bc30495b084b712cc1864089a05a022412d4337851a17cc0b48450840b5ac49f34169aa36093a044c169203a02220b0c5a92ac10226044820502d2058419b434d8e821cf4324429b836e0afc2a7422d8f66153a044d01304b602240188169045a0a6c9e1828b0be659a40288451209e0d3400f8f7305160d46074824e869b) (ReplayFast.packedGroup 6 0xafc1eb91490be60a2c32f811908a20d34127803500664b2c1a1884507524b821ebc0c50546018440f882b23020afc4138899080e17cc145824f067a2bac32692e10d960e7c1eb841522a1129e23d937d211e11ec9be84a71ec200c423d937d023211848af44a788f64df42539669080d129e62e847b26fa031425384bf098b04640188f52894f58cc0ca84a6897f03141518c5d093e018441088b508c2455c6eb8f5f02ae50dc04444a79eb637340ab4489832a4222243c1951e9911ee22d90c3080354fc1aac45b08c2430211dc35527450316062823b090d0cce96b8332818b03140fc840082bf00c444b801902be31aa18ec31d04a1031622d80c508f5106e7ff8b370b96517a062c0c504770264b34848c818b026411d846301890dde331841a818b0ddc25380c50be6026424f8ed5193e32746f2828b049e093408c82a1006608cc76e86cb0c9a1d545758cdb06a50dde2538619088602641bb441b896e3292062c099018a3b6a207c1150a15031604484a7018a0264231845b1bca3ab419bc3371be90316253848901120314b348486818b026422d8ead01323a8404c8ed5097e118c20780c5051617cc328849f0872106c02b8da3105a20ac92888b3097a14bc9df95c0897f026423192a51bc912a62dc8590894f0264246c4611dad122622d809926fa3ab2243c099047510960688b9082ab1ebc403880d084a1d72002c51102aa00147b744818b76123c0cd852128e6158c271878b0cca1c2223dc0991d5905e605a817888e7207ca68445583161e14ad596750ced05de23182ed151600bc24f805f1c82209c40f88211b664f0c1469267120e20ac45388b522764604a1a960d2c960afc0db9137227e1b5c0bb913d28063c8432885cd0b36113c323926b15550cce19981f48893123c02f8827103e45246de926710563e44b06844d0b9a450487a94b4888f02747a8444187520472086c10d10f910fe2b39562884f00c404d8426887b16ac0c59560886b0a9c6d182c9105a20c4410925124fa0184ae08431879a0bea216c78519a64a7a213d42f15950dde1bb8ed8847f4f0c24f8f4d1e9e3d4caa284b318463d5c92c859b0d961ecc04492a70cc63c1492d817f0a221df411f8540883b42647a6441b81323972207c0991db1100e66d8e6f22e10fe60618e0284db168c624417789661b2c3d9826d0d7605dc2ff92d50b310fc60ca933287d3167424f915a87a71ecc331829a878b4c24673437f8cc6339a1afc51126721832177c3ab2595081e1038458853700bc41588a700fa0a6ca1a423facea19e2119c5a9097a22d462c96750a75071e16f929882ef11f42918fa1089d053e453802f087215bc2b981c711860dfc22c40c59bca026604c8497029e05dc4988e3f01460fb4a4780c482ef053c04c84971262028c1fc414f88b6053c833814f08c24bc4846414f88c2116c2318099092e053c1198177047e0bbc1e286e303420d7c04a803122fe0fa21e2c2ef0132118411f8e37011205dc119845b092e053c371816d034201d414b90d521a63e1c7e88da3198606e405a882d02970e7c0a542ef8132118411f81770466116c24b814f05de563cac3835f852e3cb2177c2ef08b611841198177013208fc71b808906be01d40a781a1052d0d7e1c390d4852f0ac4145824d262217c41a48d1d06b20bac715881b052d0bbe6678098847f0bbc0bbc23308c202640a7916d0b9a0fe471b808902ee4bc48a4914b0ca20a941c38e611ea22d248a0423388c2116c04c814f07e238dc044816f047e0f4c1e282331dfa4f2479690cf02da0d7a1e9c095006204248bf8d42878b053c04c846107e238dc044816f047e152404c808908b6125c24f84032b1e3bfc1e983c51e55100e044849f005e4cfc15f8d3900f908fe71b8cef25e236f47d590f5021206148a08f51047e129a1f8c46307f2597a0aed1cd198605741d3812f803200d417540998132116c230812f21790a56052819925e9026620786cd081e100c02d829508c2026405091c30a910a5602d84010cd2103c201814f08b63e041f88075052a066405082b11f6e3a24037847f267a55941ff86f90de21bf456584178bfa2d62207c40305dd101e23091488807016c1fc83610803118404c43f9a5e23f7a1f8cf2725da064c3c290bf07df143c2ce853f21310f9e1d583b0877b47dc5e9420d82062ce20bbc49727924dcc2fc82bd0c72154c2ad93490e7a1cfc3f586870cae202c0bb86de82f305e4106438d8562124c1c643af84b62a7a1d1c09723850e3625983170cc608521c1c5ab01110dfe3298db686c30284239435d812e11ca198c49906610836017820c829f54c40a74331856a07ca0a7c05b029e116c23080991fbe541c8604117a67e0ac417182df2b220dcc19881168643068c14a4209ac625a4c0b682a10411053e02d86190132068c14a814f05df118cb2f429581424bda129d5c50dc5053e02d86190132050e0d19410818b050c24b9413056e520ca368931050e40e498885f10bc62bac1a4835d06b60d6401d86170032031437f881b158a0c3c325414b9096053a0a1c4970286052c0578b38829702dc2318e1881ab0bbc5fa4099813203540a582531dae523c14a80ad05c317cc1d141198be60462129c09901aa08ee22d8eac8297026406a965a827b126c18a40d5827a022406a82530b56))) (q (ReplayFast.packedGroup 6 0x11fc1459669002202ac0d580c5049e093419e82a100c2209c40f88991056460415f829f073e0f743c2908881cf02ac22d9066802301b414580ab0022026407381c30be6114414581190062093c05680e91bf9070e46c8f1a81cf02ac0d586691e3631e4833406d815601b206fd06d016e3c7a055c0110356031415381c30516037c09a80ab086a039cb3485f3281e01442278451069a093c019847d09ce13bc1a180eb1cde4b5c1028061200a197c66d84412595081624f881f104220ac45a9181286a12f415f81b70b36552c08e40e78356031421a813508b6039c0d28a9d040a58d469b90c502fa197c7e693f3017a0eaca2342058356031421a845b0689039e062845b01ce065485e40e7818a127c21a802f054e116c030881f1042431485e882b114e22d43319181286a12f4aa29099057e06dc2cd90c7045a42fa055c1c30516004406f88d9018a0814b3484870356070c00880df040a17cc22884d1018a0a9c03088250156039a102c28b11b209ea06fc1c30516004404c80df00ea02b410285f31bfa0d442284205811203140b78189035603140179695054e116c0218c911a6e081485f40df8386127c06281ab054e022492c80df01cf59a41708f4c81bf022406281890022070c1af809902de022414580c503560a9c22d849f00c220847938d37116a00c425e900b00a2013c95b859b217e4a5c25a83ad0636037c073856128de4edc14f43ad8516036c028435f893e03140d582a7011249641cd41c38386116c008846104cb44e445f90c0838703140088195093e03140d582a724b2022422d806108c2207c410956721823d4445a8233086a12f484c914d2296166c1e9914080230044062818f03860994b3480111f4e06540624265818a00440b0c18f02c1081e958841a82c311847d540118386031424f801104ca59a414585f3089e114423c847d080200bc1d6835f003e017440f88a7040e4224062801f093e00bc9ea81b707d2058484584a9212510061328011075a4a9478d43ad84ca070c2f9828b2cd20044062849f011212fc41088b5286612f21afc0111ef10996008806d88c24232008c1c30356031424f82a700c2207c410882b114e22d425e859b00da00bc21a9435036e0044b34828b0be6113c228847908fa081c2c88265227a328c365824f15d61932132c0c5035617cc22884d1054e08fe030814f904a02ae8cc842c802303140d582a700c2207c415806d286a06dc8c082c1058a0afc21a802f093e208445a84bd0b36209c44c84610386015421c80ab1f56007c0088dbb2296198c9708299073e0c048a6823f22723ffc2478f91113e11342f38247228233cc27193fd23ca053c2bb833f180908fe8a680c507d24504953882b286a06dc8c082bf018a127c132823f12321ecc178c48b053508fe11f900884cb403411fc66306bd02ae0d58669018a02240b785ab1f56007c224913880db03140d582a700c2208445a88252332209c93e9267103e070c0558265254a0bc400f96690356127c25e80c5054e10e47a6841d047e01b47aa420789fa506c10342f1a54a3bda132c49f018a06ac0e180ab0be61144268828b2cd20a9c0308821116a12f44118e81104e49f404485ab04ca007c17883ad250e4f6c7fa43ad8062093ca7e8f0685e302242d585f308a20a2cb34859b1e9a508c0189455246e0142132d66905c23be2055c1ab093e031415384611f5602ac1328f911ea236e46de85cd02ae53b48a54265818a3d44018809b28c244e41f4914081570a9c0308821116a12f4044816f20160994247844d1ea236f4055914084cb16ac89c41c388b6070c062818f1f01070e22d90670356070c062845b06aa127c21a82a700c2207c410882b116a50d425e826505e20d1686280c503560a9c030881f105650d40db918105820b1415f849f104222d425e8827113210d422d828b0c3234c4a6e8d371a6a4b841cf8301218e01e444f90bf1836053c6488375033607441d3840286031e041a242f1836e02242d2964b218a42fc44f90c684cb06ac06281c3086a116c8628099035619a424d849f018a0a9c0308821116a12f42cd81c3103e20ac8c082bf08b642f484c866325c242fc1808d090535070e22d906708b60d541d681ab093e031422d82f106aa02247c08f27003e0a9c0308821116a12f44118e81104e49f4933828b00624a1c0e194030b9a4fdc00c41c3851600c402882a700c2208445a964b097a16940b790c51a6e42fc8638265113e1b2c10c81c285e30d5422d82f1075b4a9479342f188b606ac062849f0112419c15392592179086e2f9824c835711ec200901d04360eb420396690355086e1d6821b18ba031423d8401051617cc1a6844f08a211f425382f1049a093c15083432a3603aca6992d72006018440f882b211e368c7a944a7875a03142628f6b094d13161d6908e894f11ec20085f30516086c06284a71b4620b441084bfa77e0182253c47b08020eb42624401880e0eb69be840084bb097402e421b84360eb48a7948f04350f5ea3886be875b0ae4142934b07590ea61d48088875b523c1d643a9814e585210dc21b08f64df48a7421b875211ec9be80c507ae129c0be81890112086c7fd44a7818a063c7d643d7875211ec9be80c5032a44ea1d4c47b26fa423c06284a718ba11ec9be82a300c2207c415918108c2) (q (ReplayFast.packedGroup 6 0x2e5a0fbc48903ed0bce5598ad505e62b020fbc1f7092a129e32e82b30d1507de0fb84a70a250eee5668af507762b0a289cf63005255448e644a7805207dc37682b90d0e17dc59184a700520ae4343925f0bf2144c6a290e5226a54dc89745138b7a142a253c0a7095107de29482b30a5600a40fb91cd080f1b1cb0941f7805207dc9b694b083ef14ac253851300521a1c92f85f71896092466191cd07fe0bac1b6836f06b600d468e832f0266488407080e3030207dc5bd8407225e45741f791588a571a1c2fc852a8a271a1c2fc852b00521a1c2fb875906b20d6c289452b86560fb2294c499057a553a28fcdaf1a9a11a4640451d8f821eec1ac86f10eb1129e25386868a270bac8e6450b95ca141e57987cd15ed14061fe947c89ff12dcae644fd807a3f3a27bc2a305990c061528300838705d40e141f3856607ca262c49503e501ce30c8072819b186406643d9854a0f6211bc319046d021667a808486730ce426243818ad2238210dc28b043508562458214839334440e441238702048a182c31902ad076618281d88047008c6e944f180ae2fa2276c48f0de9139e15185dc86070c0cb3844df86064e7a0e4d2bb039112fe02b8ab480534df4181953f0051089e115822700a500a601493f086074df425f42f59986336420d40d585ea03545de4289851239bc18144d9811240aa266caeb072204d4a694441885e110471783f71961132e74e819520ed0f2e20a83ca898b1de42668708897f00a4198c3312aea427a254d37d07d9129e2fc83ec893f47b459183b689130acc6f74487845208d42b1447b975a01840be8fd488c742fc230c46722810dae1b586f91036330a131c26308c2118c88c903e837707340dd8f0e84c7098cb35904688c7169c2cf903c88c316bc82f85a320a911563ba85a52129112661d8c390f963072070c0e104910ed656a8acd076a2bd21e1c3c315a90e3e144838f00950f0e1e18ac2888f2b5457987cf15ed11060b384dd049d0f2e6088c01077630a21dfc3bf0796303a21acbe717ca1f545e8441d97424ec461e87cb183d0dd61ba8ff2878f0f1c6048c16878f10741e383bb181d10765fc83b517fd106e15982508303106c0c08ee4883706540be90068327106c76481931ce1106e0ca818f1f350316af880c51d91096676482591d95100661d8c370f9e30720c0c1811d190ede200851f0c4a300c1db8c128833394c23490d6880f101c1e58b5f16c22da44998b14880f2cfc5a38b3d12662c3a200c40b17f6147a07ac0bd2d3203d2131d15504c50fa684985a9211101be24c9275238e01ba1e9d28f0b3a329a1d6c19d24e9032e0fe80ca87531f142de439b966a1f5c59543759e96306c894435f9f963c9483290b302fa33946e14351804e01da1a6c26711b10d168878f3f2a163f9a19bc85710aa212c41594c28663536caba90a68653135c451431d857e06dc5d942d9832a5582136c02104da43c216bc5a321d109ee2888f02842304d4aa38197263e07542a6407189320ad4198819900e1070e255802f042100a60148efd038503160c08e82805300a406241cd8382073211fc021047d09ce0c7817d1ecd00a61398028847f4d5c9e04029802238cc22f8029047e515c13d405d9b0a59b2014d49f270e4df40088e171e4a00a400d84ab032a017440f882b272904c60e98130859b0654919427b802242ba139d53f0385099620c85ad041509662cf8ed2847f0044886422d803e060c9b893d8842306e4108420580223e620e1d37d0022337c88841ab8d62085416b4177867a0f7a0b0d1ed0491049e2fc86030566330c1d3831c818b0044763409986ce220c90f4015812a46da008c4630022005404c96691fbd026600880151c82026406281270be6114426882a9032a08fa093c0111fbd026600a937d00223912021c379031e21fa00ac46308b63864008c011002a407404c80150022010cabc8088808703140c48099018a06ac22d8161024e0aa4b3c8043103e58047e641618022573c1cd85cd018a06ac2d58892813300540088285035603140b080992cd2086c19b82a10112070c00f80ab02ed070eb3480ab1f4d026606281c3031e03140e1801f0022005404c808902c2116c02e881f1056460415f8329218e031400f805d104e499c008801505da2ac40d5845b1a6e598416c90c48133058401780c50356004422d849f0386007c937818319ee4f5441081b7116a592c04c90bf218e0aa444f90c52c1e53b204cc49f018a06ac0e1926f104222d4b258161103e20ac8c08183005e007c9ea81bf03f200540088099036a0aac142803d055218641768b2704e621844338869123e08142e6868f15422bac5a14205964e095417694ed0599070e22d8f8082c300540088127066e02240088015024e59a404e81ab018a02ac7a641278022116c093401580220a14062801502c206241d44161802a0584062401580220a1400a83a9002a1184062845b093e070c92c8264838706ac15480c481cf0bb455893651cde04ca055d679104a466415485ab08a900560088285002a01b605382ab2b9e0924af48052802b0d54008828505da06ac062808900da523c15595cf049259642e685fb15d60d241ba82a92cf253b45f6881f1b8220ac00a918104b209545dc406d88c2111c008c0c5015601b407396690912039c03685f3089e) (ReplayFast.packedGroup 6 0x4442095d1b9048604ac11082a71d8d08865f58bef17be18843374045a372013411084511f22113c23c847f22223cfc7638325054e1d0491286150e0a1bcc14480e3048221740228aba851312bc88b82672c360a247f387b5038a1afc15f9444844346e4121812b22223b1c153822117d50db6a6c9110845b33ec912805080cb03a4032839c840b1ebc68d4065845a03a40968cef27fa0194977836d15be156c2a9942d15ca15cc2b88aa915ee342420483bb0aaa0ed2032d03b012a33bc1dc82a5076e019427584e922da44441028243082606143cd953316c90ee688681691e7d0db62df836c876f520c0dd81ef174908161028f8a845b03a4116839d9f9e4442116c12d073a0edc76382a709d60ee479f90d920763e64017822c87730a9c275903b1f3251240c18827103e499c8bc94291fce14841dc83c38b9a3e421dcc9252806193cb419114876f0e741d1c48f08990e7609685bf073a02b41b6c36d15c90e762df812d221a0db4763815f054e0154527839d09b20e8c871439d8a1e40ec1538055073a53421d1c65127c211ca1cec70722290e46287818b0b4213821c0c88302562002074d2f101d10d4e40f882b104e241c93e837285c319444af93e081d33b1c09680e906a638cc1c090d9091e48ec40f9179104e499c21c91170b760b8432894c526561df4aa98fe685c336046c28fff0be6493c88a820305c10e060748e33247620948cc85f3025a44343c281952ce654921a9c0e9025a02c481d8353117e16fc1c08ae486a704fcb3485bf07022a0c1a4d5d11c6503a697880e882d30704ac040eb8be60a2c32682db28c6093c9cb8aeb099a0b8c1a9404d8062026c02640e9825a03a476385f308a20a2c0b485f308a2113c23f84790516193416d9463254a59a4028824f00660e4402a87231e7e436488684af0872143c1a487852b8e06540758b95222a33b466d86be86e735fc6c18f3f04ae4452170d1171b0a03642409114820b443476390d9222a3e64287805528ce207c96440e98be60a2c228864d05c202b46fe824f073a03a4082436d870240ea1b3d5e12cea10b21a6c2a505622af2193c6631aed0c1e98d950309f10486090826705920a9c5b885cd0c8e17fc08d8903121220844199160825b04b488742d38b7e0f4c15282b117c5095e1538651059212c45b88121232224ac6d1943129821a7412b8f7b00560fd49b542d180f20c5a141c833097d096601082a72b7a3802125caef222107762e187c518761bb490a851d188104c62e1842f0766307204fc09f221e027c096c01121d1042e41388992d3e13da066c4a301930084168409f849604c424a810b025a0bb404f87a5019a1f14014819b255a23946da9427172e105461584dd07ee10ac606839503ba2c340648e7083bb00a415182b303b9092e098849503e504c6096809f082a04c408587a5019a1f14014824b255a09642de830684971e9412583731d91092e2cf94d5126a4c8c99980c519822a8a098c10b025a027c3d280cd0f8a00a412582830f824db437687bb242a0d6409886f106920f2a141c2a305662fca125c4150f4a00a4125936d1985092e02d80c5172e30ac1148af6825b027c066936320fd027e06687c50052027c125808b28a1027e04f87c5005204b424a824b26da1dcc376921515a61a1412383ca8497027c08585a30f4a30ec57b8235082a30aa096c09f0b46042c25687a50022428caa288b9115a5352045c09b0115027e04f80cd07460ee4750409f813e04b20eecad317e5027e01480cd02161e943e2809f069a1e9425685a3064e318415984951986501c0f984a70ee20cecaed412d85a600a4066810b0f4a12b42d183270f8a027c09682a12336383c04d808b049504b608580cd0f8a00a414187c126da1bb43dd92152a1a0d9c0ee86f10dfa37bc34383b70c2204b424f8e13048a2bba04fc10b0f4a03343e280290572027a169c029019a042c3d284ad0b460c9c3e282d326c6382c1a6c09b05660d32045c7c12a1a0774045434d892a2b4c57b4327803612f4ab088b511722084456805f07aa0f243ee42d380521f14066810b0f4a168c9b190690f060b4a04fc09f15ee1bb4a86832682170b5c1b680cd005212842d1810b06990b5616a842a8217168c250810b07463b6a085c4bd116a2084085434d882a0e8c75a82a3097a22d445c882124fa4b1ca2482ff1c420d347c443b9a6c603321b9c09700e10db6066802926c64242195c2a3065503363e2866918ba0332195c8f717590c2e3e887c907bd0c1e61d86ed18390bd655292c685af00a488a42d38b7a30e490a8c3a85a316a416c42838f8a168c3d2824b8b7a30ea110c62117dd07de00882d683b32dfc60a83b9180d058620081610fb21f446264161880230ac3e68c26819b033401481f719860acc8e6877107fe0bac1b6836f06b60584a0384c506760cba0b0ccc30ee2480c17a40cd819a4e6412540cd83ee092ca2b81d9092a0ae401491cd05a20b4ca3c81f302c2066c0e880cd08460dcc6a68dd908ce36ba066c19b28f20744169832b0442033428f82828443106489741d983ee092c24a82b9005248548e681f302c20c1c211830b03b24e9c285822125e50c1e15c91cd00520cac2238307019a1e520b0d1e702c1092e15c81f7198647343b8889d2406092cb43830707862af2244cb930f9a))))) (q (q (q (ReplayFast.packedGroup 6 0x20ac02480c1036e075410c8bb3289e0afc0a240c19c062aa49108420809316ec0cd82170092093c2e68e6b04b24d04aea407b80221284075846700f637f4875407b8b76066c29081d11952008402f8827103e49f44158103036e075410e807b289e0302081c19b1c0608e4942943e818309f4012805080bb444c095812d00ba030405b810302d204b4046805d0182040c0b980b7173a040c81d86b5082606ec1a495f7150106ee290819f066505ce81d81c125e60d2453e40c1825a023402e812b016e030424b82a503761b8a0a0c4af0a2a05cc19b95a2818302dc10480b707c20304aba828b207607045548009173a07c40fa840505e503060b495751c4e148414580c1173a05049f59343002600cca124141973a4b5c0fa837125f903061458521239e1e84ab8801301824d0c0a0838f072a092414982f284133b1c1a2903a83b7473c96b8bbb03e906ee0d081bb03de0e841db416983de06ec554414584fa0bca02ec145222e55d4046812d021a02dc79f8021054e017c40f882b104e241c93e8c7700b904560cd81352c6a5894b0d83471f79017686c8d8506e63f9c08a94350cbe0f9c2f881b707f2017208ac28b05b643641b98fe7286a197c03c824f03360f9c0e883b1036e0e9c7018403018648c2086ce371d8d03be0778f20811b04340468106821b444c046c007011a42f408a812d021a05a2094c355066104360968115011a001c09481db213222cc28784a11056004470a810d004e13c403e93452155076e050895f03b5052600890a0821b004479192ad012e04347e4895f2b7e42aa046c115025a04a405b808d029200447998011094240bc80581c1116620aca70807f268a43e20a4c08d022a04a40a484691c810816233913883b7257421f82b125ee2af40b6866d07dd023608a812d011a04a405b90991166143c21b81db08d237c20edc82b0022230c327933d057e182c0138e24811b04540968129011a05a625083fa811b426445980a112ba0b8400890ef054a1e1404641638f3a2bd2086d2ad0219045600390af022a5142095c0b71e7d04560038115215d045e3c282a528ee42e4046c66305624bdc0468bf0822b443486c812d016e04a40b18f3f086e143c0958169208a343c685933f05620afc8c0882d264638a47b881172b22045466d416382520526050834c825304a4003812d0292058c0088ea882c70a9c00890a30b3a0556287804c829304a409680eb09420084008803b184504a60948ec682570a0c6d14129a21a04a4096812b21b20a9c05b8f3f005e4eb481d412b800e04a409682a7175a10dc05b8055103e20a409581450a1e0a9c5d68825233202640a482a70ca6195432884710a1e01341538bad08ba143c4129199103e229c4158827113206543c2883b0a8213542698f3f06fa00bca1a82c10ae6116439c92de82930a9c5d6881f1e5e3e2cb1682111fad0516a2881288257143ca949103116104a600390ae81ef03dc278409983224f1c26b866a808b12bc04c4007800e0114083c01121d9026600d8350800f011409680070132041c0948e370112402c45d885f002216942498f3103821b8c0b681da825338dc044900b1176217c00885a509260254b4696932d0a082457282a10aa6556c2e694b32b523f8a083c099008a001c1b082d2820b1bbc20f400781320114096800722da17345b68089201622e493e82a5093a051473041018022439a01dc59d21cd001e0968045013200ec04485a5201622d4928816522da173415281008007000c003843e82030044a5986790f0a43e201dc2a5007503de495857b286103461ad82ea813301140758045013204b4044967b20150266096804501a20264075c0111d710266008810101ee59a495280991e66048407590f881ef128408084bd116a308c00f82a7104201840b69251007a110c0828107026a493c27596350b9a03dc282867929f2091c3be8bd917de2c145ef8597071204a2083c0111f19041608080110132439a080c011054e166c2ce90f11ab23574873848f1ffe59a462a8f8d2892209c9338f91089a1734271867928064ac43be815521dd03a600890f081a30344022812d00223ae40088e250942006c611859d2ca9034602280111f9e43aa04cc4a1097a01ce45a88212901011602291128077124c15886e300e646dc5f181990426025c5d285730aee2f7c5f99221022a34240b1803b003101ce24982b10dc608ac8db404581d201141ce4065832a0d9a026c195009901160328361008901368d98148808b0194074812d008a013412794f906d9013609680e900ca01142fd804d026a10cc04c80730bf610cc2f384e3049604d43a0925f0702220c1828223045e08c410b836304c23cfc3848da7020e04040e2878b0ee238bc7f9407389ea44442638aef01a201ca04cc5fb0bce113423c847f08664444577925f110633ec21280991a36098414f91e50eee030c40d404d8bf6179c2e6804d00a250fc11680350066092c79f873d29f246a43ae839704920d5c1ac8105040a04ac763420589c6369c2dd87090f1612ec40691d50f5e12e2095c2a102564494b0d816d00c2209c40f9267183657847f4412b8542064c030882724ce578488641058542103c2f385fb089a03cc23c847d08fe123c2678709040a0412022d1b9008a591409a812b08a23e443799225064a) (q (ReplayFast.packedGroup 6 0x2d945a0821d0a0255c4072848880e32e541158c3880672a4c5ca402b80660d8401580331c6e0c8405084f300222b648739639214100ce019937d006654fc0384125804a4642091d5ed215501c6094802a806701c40158107005600cc07540f3a4a2570a019c1f5005600cc079812300224bb4798412381d2004401a81250092209c40f927d120e20ac09141359ac6071a091c0111ab6355c8738257024504967c7848f024a3e541e18b70824b12cc16840f38056041c0158d47005603ac015801103ea03cc85092ed02020a9c5d6881f10560044198942b0242048e877811789661ecc44f8663063a1afa079c02b020e00ac6a381f5006600ac008852d09363ae415285b90a5a4a7c07986512bda045a079c4b3254e222403083af104e0c9c2058874806700cc038c145005500ce0fa803300e2569489f9151006a3b72038c03322a203cc29680710f0a058a079c0331dba00cc01581f523a204d42b4803d054a11ec41088b50022031c0fc8fe5017243ec0be84bd034a04945804071805607d4019852d093645448e8852d03021e740088135018e15a40fc803d0f0a29bc5ca8b0b14da084c1148bb5185203ec091840d107a492442891e3039e072c28184a50a2230d4ae38f77189e162c2c38317221500ce0fa80330056004403895a521cd01c60158107005603ac01980358f0a52040ca929f104e209423a926723321504b3a95e0806700d401981f50b7215a409a80c703f200f4542812515c900d60158107006604d401580eb0f0a0a94a408195253e2af4412847523321504268931700a6090407940338056041c01580110066564c754403383ea00ac8e88011054a3f642dc813519fa05f4413926711325374198828b00a2581401a8033253216043be86750cf2193c2e6824f0c9a191c19e84cd0fbe0f740f08593073e08e45558509053e0694038870322cd071e12b90f8822f4a7c32890c480e316e48e884b30732088c19383af153a071a015d07f00560284038911700560d840fa802b1c6e44341908e3709e616e4976822d022e42bc2dc822d15460284130877d04fe35446aa8fd71f16144419485cd15960d641458b85049d09fe2dc822d014210dc976942b1fce015c2558511222636146c095c715964454171837e84c343649768f991bfa10dca158fe700ae12ac28891132b8e2dcc88a82252539045eaba8116845b06649e5852703ae0bc496c4117814242dc7928fcb213e015c25585110872045a015d07f1d8e0b1c0fa802b02da08b428d827f05c108b6015833303e9035e88f817f064900ae16381f50056445c2db87931786049c97684950f26369426885b72aa6146c13f81a5054600a4130822d003e370c014881f10560b6cb1f85cd2ad5034e87190b908ba44b2015d117058e07d4976834500560a8c16b8f992892207c4158f3f1b463554093402b83ea0b1c1a292ed1e7e00a488a84f30546018440f882310563a048c88001001600ac88681f50b7215a40fc803d068e3e6406b80d3067e526c1598bd6868f3e6426b90ae868b07d4163937d215e443415183450042018c0149115103e45e441592ed1e7e4644005969f26bd0d168e88fe6866f43641c58f3e858f41fc1638ec6866703148e88192858f0b1c88b42e182fa063c7f991d11f490b1e88981f525da3cfc0fa82c7054e0b840be818f064a194416484b104da01f40008e012542209c1e694ee864b3fc48e88fa285e7146c0eb956d2aa60bc6087940085c30a9c976835300c10b6640f882b104e241c93e82d885b742e40ed909e85b3438c6a78d5304ad0b4e976822f832a0a9c030822f22290b1e88981f525da0a22141c2a709660a0c1e890da85130a9c95390d91fce3cfc0be82838f6616e425581d500c206dc40f82f1123109b616482a3105a20c4928927d08625312130cff11fae3c0c1c58fca849708bc0304231a4a6570a117c81f1056209c93395c31e8e368c870422d9f463e2c77a838b1efd088e11483ae844342ec8728ed306fa3d2a0fac12b03ea08660508070841b00447614209802243ba102c01121d507d6095937d041a07d475681f5158e3b1c0fac1f5254a04a410441f5825654fc09582052aea12540fa90c6840b08240a2820902560814a9f8462840b08240958205043212847c08b6f217908660148f27217a43141648c5704223f32102c12b2a7e082410280210942167416c420984120836a9f812a841355d485741f58f26129a0f8cf491fe231dc89341dba0ca368c79241d5a88201820cfc19f03b5073645a93231ce906ee16390668007062c2d284a124b255841f7866d000505ce0a2907e8257001c0958145802241d2095c00720fd03be93e89071056095a024c2a72891001e00380490292001c02490ae80bb31dc40f8cfc809301740248106811b16940774049811a012424b812b2d4e0832095c12b025a023405b8145009105a699f9104828b0a941588e37290607bc0e68ba48093017405b8049025a051472e84a10042308c2d28f10828b04b402e804901d60a9c0108c490b4a0222024c0490257017405b810380223cc2024c05d0092030600892c480930174096804901d60044153802100be207c03dcc771fb1012602e812d011a001c15280491dba0a94008826c809316ec0cd807b026a38e407581350b76066c29081d11952008402f8c49103e) (ReplayFast.packedGroup 6 0x45f4a1840998132034ea9f95748133010c00890e70086041c0088d6d01d606543c29481029e11149614043808602848e1910d2226026402180a105160a943c283211a0613cc066d5b71d120ac42f8888117b5026600286db008602843318e89267a4bdc1ff81a30332206c038c6f10dfa105a021d0af000a01c43e280c9008654fc05b40439d8e001403887c5019254fc010800500e21f140648619007a1b7404c911d1e82436c1538e0106fa198c41382bf058249f444c829f073e10543c083d906020bfc02182588133444c0388f3f054e00843bf92a100be20948cc8475013200f40f040c98dc200a436f407180e242ba04fc82701de207a038c0052aea01c404f80b680e33b1c151807081170b648704071800a55d4038808b013f1b4488b408b975a207c4158827120e49f41b9911280e31b2c88b40698a1e12ac01782a7032a013403081d5104e207c2b99267114e116430e95e080bb499caf04033882a0caa002c005028a001483f402b8546007c0c791a4800b00cc9be8033005200ac04f800500ba4bb40088f311c6e01a407582c9002201c420a82a306560bec66a8f7c80e312548e881f280d30044091405d805600cc04f80051c6e4bb4014805d1cb63c947a482a325da0cda02ec02b0066001420a8e3700d20b24038805d213d01c61648da3106249f417d82a10546501c755845d1a3d01a601490b91da2438c151823e80bb0cac75b400580560014019809f25da00a4008821900ba3c8c72c8f33019a3cea02ec033005200ac002801104323ae4252801100ba439c1648ad10546460a02ec0112156032487c4005806600ac04f92ed1e7e00cc9c1802b013e001402e92ed011601c4034909f03b647e47bf4069805201a47c591cd05664f1c2038fea811700a4a9f80d2800b00cc9c1800500bb3aac75b953f255d0016019802b013e474406392ed00ba0014038d0b121b654fc22e911a800b01c484f81db1f9620b40bf8cc31042212c1cf800480e301a47eb810b294d01a6151838a80bb00a485c90e301ae008412e403380ba00cc083405da22600ce072836100ba00cc0a2405da0fe00ce01587810066026c018928d00561f14976808b01ca01c4b348c3305aa111a019c05d006600ac07280710f8a59a46198fff15ea1f1405c87990ede1dc43b68507053e0a7415f82a101d6004425e91831e610176019802b01ca01c43e2966918663ffc24780b900ba16c43cc86f90e021dc43b680eb01da166c0fb816104b63d8c03440ed891e017425e88b524a2123c3e282a70cf217342298551082a055a02ec41500ba30a40fb851b090d00ce01587810065022e39f8305011500ce072807100561f140198af51ffe1e643b8876f02ce2b942ab8551166e0a7412380ec82cf00cc072807100561f14b348c331ffe166c0b387990eda142a0b3caf5006700ac3c0802b01ca01c404d80b9006643620abcc1d18aa483c92081d880bb072c61c4033882a3ffc3e28f3f1d8e00cc2db822b043e08d48878c2900ba151c93081671fcd00ce20a8fff0f8a360479f8ec71b0a00bc62a8f990092007c0c784db0682207c9ea80330c9e44548bc81b70f3250f4b6080d880e300ac0ab81d100561f140b18157005601c40e8c77f211101c60e8801102ae00ac3e283e900561f143ce84cb00e1074683f8157805621cc0ab4181891a3ae20abc02b0f8a1e7457a802b02ae1f143ce814d187208d420a8c2882af055c01587c50f3a1e0420a8c29006608d41998ca31871055e0c0802a829b16a408040f180223aec6498c95050203c40ab8ec281e3004411984a51cb1039601580e51c6e1f14050879d10e62bd2072c0f1028a0392090c0111e2d03c6078810701c903c6072814901ca0744152802b01d605340088021007a31242d1812101e10746ac280e4829b2eb441388ad24fa499c01084150f02598417f82fb1bf24b0c950826704aa308c2e686550b4619343a287db07e60b3c43687ac81e32eb441388ad113249f441280210c3210543c0832b05fe4b0c9508255058a099c2e685cf0ba6111423a86550c9a1d143ed87370f5a24b4497888f10c6231413a834b069e0de4078850307b20c2c21d814d0749072e11a8c2881cb41fc88980e5014200ac71b81818f8a1e74ad040e5a22603948578c791e7d03960728ec6821f066c0eb95712ada14842db82f3021e1dc4975859081cb00ac3c082a5082a07c4072827300c2209c933927d113219e417f83df0b9a099c95940e580561e0420a81cb03e242bc0158781054a10543e282590b9a07d42d8819b0a4207443e2850901ca075c2db94b72ae2164c3bb92ea81cb066c3c084150f8a3e640c7818101ca08d45b241f5833614845f88af51852087422041f1805600f406390af03c31e04152841500420cac12c8bad25420afc16085d1104e193c93e889905fe1aac99c83d8839700ac3e2879d03962bd401982110189073e63c80211e5e018c4139267113219e41ef845d0b9a0cf46c48f4481cb1e043e2818f01ca06020e5c79d032600cc57a4181831e2bd454b819b0f3905e603a818102f2007c0e5835e82f33a0c76581791d6d072e0c0841500ea01241a0832b04e6209c40f81f1057e226497081c7873e0c020c0cf9d1ce201747b340e583361f145bf80e5172a1f5c3e48b65172e087443c957081cb066c3e28415054a))) (q (ReplayFast.packedGroup 6 0x5e4227419b818201ec0b08c4321e105e6060807b02c2006c008847d122e43c462190e682cf05242f980c100f60584153801b00be208445a86190022059c8778f21070659520b3c0c100f60584153801b00be208445a8827120e499c008820903be1944a0194c51e42046c25187150b360b0c227816724d22aaa08dc2a70ed248ec4139267298a1c54483927d0022046c17c826902cf23b47ae4161802238940b08106829303040a44161a6fa04da0aecbb717a1034606893a6822f1b2c08b4157892e0c5a06bcbd50372035a0aac4150055053e1598cc3239a4e4420d82dd07fe2f720a6c65d092a0694b158d7481f30674a3a847d01f103f625284a101f904d68e6841b06860c6a097d1cd061e07ca042c085238504a637193372621045615984de821f124c37182b12d7104361549448820b129467581052489042e74993ec80f701ec0a24105857e06dc1e240f182560ea457240efa39a17e41598291049901ee03d80b8813320ac04c40b98022389204cc1c1013215fc5d9407b817201ea076c6fd261d0386157865d0bf2473424883092071036640f882b2aa90336415938d236102e680e80b8818b4df408340b9802211b4875404d8552013204cc50f2d65022e00d8fb280f7004409b8e1480f349c440f407389e60674b4c4069ab860b2447f86a50939019e59d8067157101963e286cb0255013e0f2804f0526548a02ac2a3054a3b3a029ccc30756002419d827d2721013e293935280930af49e491cd02ba101c36381af01c204ba002c033000a012404d8031009e123c0298b8d089d013e0248031013600cc002832d00a6559c027863d089e114423c8105084d014e02980050db64df40194053a7660126024814520fe012601980692cd200cc034804900a60154978807280ab59a49e192f1002235b408380111d72004401a80ef21f203b4000806104da4642029c03300d2014c02a96691e81015601980692786014c7a382a50f0a0154a5f8c7502da01e202ac03300d24f0c0298f4700923d24ae188f51e5e10e43288e5b00aa0b4c7a1405380d2014cb34803280a700cc03492f1009200cc03493c300ca00cc029806880cb438486d822f1d6d014e02493c300a63b4476482311d9d014e1518053223a44c40ca824a80a70a8c1178d8b1b0e447c6d1809f04da0182024c005006601a43658065009259a49e1879d278601cc05094bf22da3d4c31e80e90d42014c113814d082a08946104073a78639740088f39006a3cca024c06500d200ccb3480050d9600cc9e1879d065a02e40398011011601248848d731d8243dc0a680a1092645b4677878315ce17bc2f0830d0b79012600893c3054a0124249916d19de03a42e685ef0bc204141868233047a43ca039c8bf2786541c0088d6d009201ec88490f700e6551203dc8bf2786541c0088d6d009200d487d8d65029a199425e88b52306208415f8cfd25c202647ed407984f633e2032c03300d259a4034806500664bc47634065806601e403d806927860a8c03240798066541c03c8ec681330bbcaa34079806601a49e188bf0546541c00286cb00f20314032c061104a46644139267221a01948894079a3a2328c886911302aa443a034c005006601a49be86da80d301a403c8099006600a40348079002203aca5f8c7502da43b400890e70f0a0fbc1c690e880f705b4a5f819280f300cc03483611d8d01a60028029019200cc1518069011601e4083801100f6063c7c6407b8b76123c0088061104e207c79892671f2211342e683c10cf21df4aa9807b21d1022e00890ed002200d48734069800a0324019806900f200a488985bb091e0a8c196808b031e09cc66b94732aa6198c16884e30f161aa4103408b9e7e018440f9179105616ec247852d00b60a0c06c90d9221e14840cd9473286a0b9c9fe8b1a80f316ec03c91d280d3443400280c9019a444479f90d9051201a4887404980223b140788ec08087027c0244033808600cc0dd4043a0fe00ce02180330291010e85780338066010c04580999c6e03aa045c043021a00ce01980d3016d00ce04580430066001404c942b2a7e0084151805f002257b40838d5b1aae027a019d42b0052022c0088021008638dc002810f0d9635b402f8c49104e226493b81f721da00cc08582bf19224b840be81c6821f04a40454099865a032436d85bb01310336014911281173cfc15180cd2aea54fc5d6808b07164452066c0432aea54fc002832d0cbe1b2c15180cd1e963d1c65f84150f02073c0c7817d1dea3c0c2908114819b2eb4413927d000a010caba86cb1c6e033415f92e704410336aba953f2226198c14f839f008655d4a9f800501722eb44138899103e1b2c06685b70216342414d8fd721ca05f4180410b800a1b2c08740cd8cc60a7c1cf8bad103e20ac4138899000a010caba86cb0cbe0cb4066810b1f32445c0c7830082171484b618115036e50d46aa40cd808638dc066817904e60dd2066c03d018e078488b4099892a197415991cd0f26137c9e686c705d617dc2f2824906de0d6c6d38d21274d010e0218149013202848e1804302020264050810b00860c842798011051615247c684d7054a1e140664123894a426428784f11165026604c81490085042e094804281df43dc70080ed903e20ac413890724fa357c09a90f681cb0a9c04f805e81af) (q (ReplayFast.packedGroup 6 0x1ee164943104020bea036c099022e57b2035c145002e04741548bad104e499c01d948f2b9e1734a0195ec802f037c00b808d007601b4035800501d601f40448c79002201ec7994017817203ac046803b002e01b4035800500fa022463c80111e6a402c45c927d01fa127205cc0eb00d6023424b82b100765a4c090408d807601ac002806d01d6037c073808d011203c40e0900b116620ac5d982bf00224cfc05c40f182060222046c0f1011a040e008807b21e503c601d800501e2048c82440f18076001482540e781be01d4036806b007603ac00b80e7020603c40e0900b116620ac5d980fd857e0ac499f946d028103c6081801100760a2c152841322020ac4adb9311020251b42f883bc81cf03ac06f803b002e0a2c16480e7054a127443892511661039e035810281bf01ac0a240b98076001404490f900f641f2035c06b01ce00ea035c0eb002e01b406f80b9011216940e0803b0146502424b809d0b7e2a9c03581ee81bf01b400b80eb0076502424b80a30172022400890f300d63f743b28025230901ae01d82b700d6055a05cc03b002e55e408a401780da000401d801718f202e40a4846101e2119c07e80df021201ec7ac4109a01622ec42f85a5092e56a4ac68f0881fb03c403680170172119c0a48461201622cc41581c117660afc008908d011a05a2078c017017205240b340b9958e005a03ec03b05da001400080890022429403e807b023501f601d82ed000a022480588bb10be22e493e85a50022000424e95a9057e3f240d08252802f01b4000803b00fa0bb4002816f0172004400b83d301fa025469680f102121b6a07ec017000203f40b090bc802f0bb407e80170db6040624b82b1267e198ca4181aa81fb00ec176813080fb01b4000803b017201f40a4800508aa41ac80780fd20d2073425e407d8002419c29e803a80f716ac03d406d82ba01b408880b7024a05e4080807d28550406036810082f305740a2412582ba040e081803a822300ec002816f0002046c09284b5002234b408880b8824b00ec002812502c202220b3c03b000a06c20b0c00100fa3c9a098c005026105760a480ea82af00ec062c0a301890526366803a8237000485e406d8a3601b4259815701d501b608d806d023a02dc008803b00020ac4a36833102830ac4a4182968263000480f41258002419a08ec01100024282036c11b00da000401d8089041a004474e8ea9016e0f8472c82c9093a2ebc437917f1056049208dc03b0a7a03aa062c0c51bf904566fa80c5850a573c15581ec81730004756409988b6439a000c0c50076046c05c80050112047404c801121ce000408a80b9002200ec002816f1aba080a08dc03b000203aca52811580223cc408a80c481d32aac0744115822a129408d92bf023b004405c90748237004405c90750236045400884a5015643a420984bd03825a5445d8141004a217c7ec820b026606147c6411b80020044331943d21cd045601d80b90207001404440e7813a040a05cd48f000101b600880e6800308240088000802f00ec00280b88003005c03693c3000217e432e811481571694874406d81c2005e8768001015600ec036848f0236173483a82b12d260a947988d57002d046e8b680ab800201b408d9075007659a400280891ada02ac0c0411b8786000205cc12b0f8a16bc098406d81720224000803b050a38ec03640e7807638dc75c40b9a1da00eca058eb90076573c2e682a901570624a7640018022439c008800121dd026615380b8800300449be803b000202742518005011202ac04c92591ada0aa483d40ab80025ab401d4099807600140448e9d257e3b02000c0010201000e9d2800480034df410481070002022401d8005014e4ba400883cf1d7100060008011000641f479d910700fb129495f4003802243b42d58f21116a4c8c92881e90002128c00182a924b1000e2518011257e3a72000c209000201f4008800321fe3ce404c828e800700442d58f211166000c04c80ab1d79000e0088f3500063962000c00100fb502c01d40018022000479c80ab1cb1000625185ab097a22cc4158011007624dc08d915b0316496428c843d054206dc000807d057e0a141249133090a122c96083cf1f263f841a180e68237128c2d584bd116a49449918011007609dc76040b9a9a2208445a85ab097a11bc23880b88217112c3968334817353440c594ca807700ec05c40e98b2a164c29180e881ef20ac07b41058efa13b42ae40e98a4a042a03dc2a500f500ee27e803b040903060ae8bc480f74afc0c683ea807700ec0088eb925e2052202fc4b305620c5c18a8214807700ec08280e9018201ec0b082a70036017c40f882b0022040c97290ee820b12cc0a483d101d2030403d8161054e006c02f881f105600440818c4921ce066c1c186cb020903a60b3803b818201ec0b082a70036017c41088b5103e45e441392670292186400882ed0cd205e42cd81f702560cb407486cb21de35748749403298a046c2d2803b0b9a1df415f8089117e123c59b95531f1a138c274818f1fb2047428a95b282f3004494584bc82cf030403d8161054e006c02f8821116a052400885f302ce05e426c816f1aba080c87385ab286e062c237956908a105e60b381490be6077c0bc85b71ffe3cf4a1e8b372bc63a4c26183651bc105e60b381490be6) (ReplayFast.packedGroup 6 0x75c18f8cc3239a01b41ff94bb103e208c41291791d02466432d8031046e00640a28053004500ae07a806b02c200840e5812d005600c40f681d7198647341ff80190166014c28b81ee805705cc03580b9019e01ac2f681ed03ae473405682bf028a104c015410189fa03aa07ac0050cb502b609a8037029d017e07c8035a91e00d4002820d00be00eca478173006a001405c923b103e20ac413889924ce0a9c3318067020250f403680ad01ea0afc14f839f059902b6259811d0f6602b2080c65f00be00eca478173006a001405c923b104a466440f882b03da075c0338669025a01945a8811d01aa103c0f783e702f60fc40364035a91e05cc02f803b0cc6019c03580350172009c91d881f10564f6409684b3287a01b48d3811d0f6602b4067c0eb04de139a056c11d0cc61b2c1eb80d4806b017ca478075015a05cc01d82a700ce198c067943d006a01b2067c06b00ea04b40e080cf0b7e23841f18aa6819f01ac06a802f008e05d40f7405fa91e019c24986e30202001402f81a3033202e409680cf0289040699f82bf291e05cc035810101a905d6290806b00ce01d40968cf7028a13ac0cf40f5854e03d43c6413d854a0bfa09dc39f04020f6a07fc175022101168278e452286011489d40f98052072a039c301057e4b8a033c02902c2072c03380f900ce0584989807281f300ec6c78073800a5142033c0d501f201cc03581610076008401493d703de00bc255813d00ce4bcc0db818927a901ce07c806b01aa00bc2558161086e019c03981ef257220b492880ff00da04ec0e140ff896607b40eb80290396085424b851b0c9e1984272928280e7019c0b081ed03ae01d4a3580ff0a4e079c22f8073017104e60b08279293d03e603580d5005e00a40e58161025a03e401d82a9275903e601481cb02c2019c09c817301f2514209cc06b025a0704a98958100d903e6096806b0052072c0338075014646fc07c806d041207bc09c8e74809b51a441291991046207440f882b104e22640c5801b004e0aa43c2929f08e211d49938f37266201342a0820103fe0f7c020871d04d505fe0c4932682774aa402c40678052019c0b040f588e24c12033d3b500cd033e0f181ee80cf02e4033816080e310bc3ce8b6680cf05140338071291e0014035948f000a016c03a8183042213cc0da80f480e3019ca478005039605cc06a806b18a60a9c0c188271b560df40ea8899025a0afc0db889f25c2071c08e4067a91e00ec03881cb00ce0512040c4130f0a0f6a033c00500d6020406a800505624cfc15f82e305be05cc8c0883124fa017c0c282a508260bdc03382670fd6033c09d93108247015c28881b908ed020606a933f057e0204080cd392301020609181bb038202049ae40718076040433182b1267e07eca41807126a9040601d849700be0a2c0028065085e198c15881fb02024c44a41962b02fe04ac5758c4a8047008c0f74219aa5646a4aad4215892e0c420e7c7810f0a066a0bdcfff02f61c220bfc16710f10596a47816482a705d441c88cd04c903fe24b831501fd04e646582ad08ae45e40a940f5815a2a42016c651059212c420982a5070e1274a6b887110de07040df9251105622ac33a95ef2806464446a892b0b9e00b4a8488ef0c0901ce05e819d00e604e407a95731cde0c8a07bc8ab01ed016602c882d28b50536151954c81a319741598cc3239a4f341ff80d081f714440a640f7896203da065c0fb0195059e0148064800f0bb4003402389ae008a0a6c4b109e100ceb0b8032829709349ba825080f305fc03c8f6e821f19441548910820747440a640d382ce363c0e8405580fa034c02a83ec81a703ac24b940900aa05cc164816101a6072c9e4816d034206a40f78145037202d4a18882d0296330a069c2a5093a562471e405581a6043c0698497281a06840d4805481a70854069838703ae18e40e540d3859212c424b80d3082618e40e782a529ae06e4ac68102842b125ca04817280ab05140f7881301710006000805484230004681420d80020e72105c0010691064e0008192841300046cc40dd80020372103c0011b3d08160008aa283ef0004ae841f5800244b20f9c001192d07c60008ece83df00047f341ed800236020f4c0011d2907860008e8283b7000476941d980023e7a0ebc0011b090746000912a839f000487041cd8002421a0e5c001222506ee00090808363000476441ab800244720d2c0012235066e0009120830300047654179800240fa0b7c001216d05a600090b082cf000485a4161800242ba0aec0011f35055e0008e70829300047b8414580023e620a0c001217104c60009114824b000488f41238002420a090c001207904760009116823700046bf41178002360a08ac0011f9504460008f66821300047f7410780023fa2081c0011fad03f60008fc281e3000484240eb80024442073c0012245037e000904081ab000486c40d380023552060c0011c6902e60008e3281570004755409980023a7a046c0011d9902260008c9a80fb000479f407b80024434000903b2d4e00ea036c001221901ae000903a80770004763401781aa0302000c11d0002034c01d401183724f52000c107023a00ec63c942b002e129403582a7023a00846298c23104e207c93e882b00760bb400284a50112496403d8011000258a4055806d0661)))) (q (q (ReplayFast.packedGroup 6 0x122005c5110ca212c402c84bf0016213cb0c4033806a00cc0b981cb019e01a403540338066072c01ac05f00ea0342019c173005f001406795c311ea20ac97280b8801f003c93c40219d1256dc988815b0e5e57a48fb8881150e2b5c0fe8aac8023044495181148013507c0244003819e002401a8003028a02e400d801102e64b94416882100423dbca3481ef23a201aa010c0090172000c0a2802100da035423280eb0bd6196a008c04103de002405c80270006051401080cf096200d4157802f00da040c0358011006500be02081ef001202e400d802f0041010600480b90006051401080cf096200d48e8806b008201b406c9468808300240018145017222fc09b402f819e12c47b780cd103d00860e580c3005e008406784b1001202e40b98027117e05846c7806b002207bc97981b702fd00460b88010806722fc0b0402f819e12c400480030592072c153878d1bee072c0678b710b9a008492780cf09620b24153878d05da002470c802f18a5008606784b1001200d400181170236072c03680b9028a1944013801b006601ac0c5946923b24c9c413881f104607bc0db81bd037e2264415881d26d246c41cf82cb0f0a0aa402680208067033c08b811b001202e400d80e502e619440018145096200d48e881ef1ede01e440f839f10562f248d8402f819e00246378c73013e3832010c3db0822032c40c804110c209c2004c0cf008a000c0a29617001205840eb80210552049c0e5402181aa00840e5806b0006051402381ef031201840ea8827036e499c9798076804300249be81608023008400840098012035400181450042110c9eb803300d5002606a957503de000c0a2802f004212c4022957900d6062491f93d5104e06dc93392f300da00240e5960f011500260018145008a07bc0eb82ed15620022022c00300ea015c2218067014e0514098800502e601ac06b81ef017a0112053c0cf00ae05cc0e582c909620084053873902360392053cc532972235202bc0cf02e600140018145022e046c0b0806b26fa072c5b882a7013e1734a68924f00d901168e686c70032097c17540358172033c34880450186015c01a88bf004e42fc963881f1056029c9c281b725e63f3201ac057006a033c0e592c7104e499c03bc10f00d9015e01a82a9039500d602280352786058201ac035008a058201ac0cf0d2201d401a40458186033c25880d302e604b40548045003601b45fb81ee808b015c02282ed153202a422180cf096202f40cb806d055e4e740eb8195264e06dc1f692dd0da63fe202bc0450152033c02b80770312412203bc01b004e12c403b80c680af48fc40f882b271a4e6a022c0451b1e072a022c0cf0152015c25880450ca202b40c480c7832a4122056c437247e4c9c40f81c116ee412202bc443086e12c402b9137228602b4328904b2c2251a40c58ff7104e207c4129327017a499c44c8887233206dc286808b05521e140b584450276150a054c12d015206dc0e280c325e607ba061c003028902a606784b1264e0bd4067869100ea0aa40be81cb03de12e417e408b8ca20aa48c540438db604aa001c08b00be000c063805b00ea01ac08d8117026205849378827103e499c41580e10396010c0b980c305520d0471e811d01d61b5c077803d023e02a409f82ab14fd03be07582bf018e02e4146823a81c3000c035926f103e20ac9ab80c3a3020352045d37d0396017c001806b0236045c098926f013e03ba001c0cf0006009c06181732322022c41640c381c2407406140e1826e000a069c2c905461e32061c0cf01c20b2406980c301df007c063817303960aac32896771f661734036814b166d034e070935701c2017c0018027003e034c077846b028103be00182c902e603bc235816e81df363c0b040d380be074406981f5178203c2070c003019e12c48d8882d1042030c08681ca819f017c098408b9042022a061c003007a12a2056d1431b1e42fa053d2451ade12c48a2408b831e053201ac0e101dd000e05c80350116000c0b04035811600d40e581610ca2007c7d99677078601b201ac1cb006a04c2045c0b9000a0a146c781cb018e0ae4053837b274d02160ca88d2801302f41578cc3239a0e9c0049591065d014e0c380fe805701f40038131005601ac02981cb1dce199a029d363000d00ae4908007800e00ec01180b702c2124c0158e052b0e01ac0b981cb054a0ac4042946d011500ae036805300d6001c01d8023016e05840b9813103960a9424986e302da00aa045c13f04162c12042d2f10db500aeae18785082600ac47d82671ae205dc9884053804602dc0b0800706ba00ea015d5c30826562a011c0070076075c042400782e607b40eb8131004619a415380b702c2001c25a802b0116014c018851b1ffe123c27683350032114c06180bf0b9a3da4a76408b8a36123c0b982a70ca207b40eb80050b6e02e400d8105254100ae01181310ca24a7c0364007804619a405b816102e604c4096802b00d6022c03696690db6001c3e287a50b4e0772029c2a700a602e2045c173005601ac09680230cd202dc0b082a7234e0e4409584d12a861b6a015c0230cd202dc0b08005017200ac0368173054e04c4029d23b104e499c1e194028057008c0458130804707b40eb81cb00464dcc2fc82b3015a052a011c1cb01ea00ac035816103da) (q (ReplayFast.packedGroup 6 0xd60018156805f000c0a44027802601447dd402184de018200dc0b9006201fa006c0950125001e03f800a8007000c06a4005854607a2001c0610142000c002806b000200f40b2800a8007006c0528007002207c400581b1000a01ac000803d00d2000c032800c800f002c002806b0036023405281b1005207c4022800104de01cc1cf80350826020444a813c8007006c052801103e206c4002806b000200f4034805d0cc60a640478385000606dc003401b814222fc0058061000a01ac00084650052008403680eb234e009c08e40058036001405c8013001600a4032846501d5006e01780a5000a02e40098ca302c20084036812d0286143c01d801b0109029645f80a08147027c00540a1801600a4021c08702c1009e01386cb00e900be0088086804f00bc0134015805e010a001c015000501c6017807080cb00bc032409f805e059a04ec02f0255026e27f80028133080c00140978392000a04accc90005024e017933481235a74001408f800600bc6e2408b9a22000a043c003005e02da041d599000501fe93f800280fb366c001407ba55a000a03cd491000501de6d4800280eb21f4001407398d6000a037c08f000501a601780b080cf12dc0014063805e0322030c02f02e5017e01786dc80bb0b940014059805e10ba018c0310005015e04d800280ab025c00140538122000a028c1e50005013e0e98002809b020c001404b810e000a024c0950005011e8218002808b1acc0014041800655740494039a602000a01bc41d006e1f4c3e687d9186100de01b87d10fae314201bcc2d0f9230ba019c003002606d446f402fa91e002a011c3e5000500660c7807302a9004e001800b00464ad401b81df096a4aec68880130b720062009c2e52abe4ad40ef8023006e00e4009944b096a00bc293927b0456164417286631d26550c2288883060500be95a82e503be31ac0118037289612d41bb83271a120324317844f2a8611f47498598804700a4a2580b702c100663d980e88013047cb5d400580120012007c4b50005002604e8002800f07840a981da800302e4001809d0002003c003800903f2000c63c816125760c6487a815e801f000c04e8022800300040fc8003006204cc007816118f20dac11b400f800600c400c80bf017600240718133062613bc00584b702be4aec44b82e518d6212413e80ed0672042c1274001800600c4000927f001500060018031013a002404a800f0542052c01985f9000207341548098801f000c04a803b000602740b981f9000602540da8035001213442098047104a4664017800f1676044c020816118f258fc2e6841a808307e4001809d082600d459d842f0f8a086c008815f0085003e001803100820464008800909a2000c04e81f902be003c1b4804280830104001402f8006025401a8047104e49f420981f9036a0114001802f1675011e03194d1003e0572022c00300620024005814705d2013ca21404182c20acc63c402f896a00c404e804100a233440179334808312d4133839305ee010421440238052008a020c2bf005d00d60c4818d036100ce00c84c7060d00be0f580928013000c005802918f20584001809d000a00c41d1800b00120254b46955b236e4e0412180190096056406d81ae801353240059373074600bc0d88003013a06ec00280090062057c17288972d5e4b841038019036e041c1cf8061016648d2017c00300164dcc04e80050062057c98088972d5e081c1508019036e02cc01d80610d6e209c07e805d021100b60c880dc805707a42d08180804f1ecc0324003800601f2007c00f0249008607c800a802b12d40f295952ca5004600180290055003e348800b800600aa004c2a105da02dc0d58169054e00540d84003801601b400880090016000c067807b001e1864010802d25e20582010c1730016000c067807b0022003c25884970a7a503414380b903520684013814503ee07bc00e80b528b620b441b81288023000c01d40098396000c01d80112792470c02f8075001202940d180d08013017c00591c300ea002406093c926c205a432e8499015e130423581a48013470c050800880230af4a36805f00ea004429e80d080230af4a4193c9034e470c24c8075025e02ba007c00b000601d402a807a801b19a417681f90a5a1e7421783b310b5002e001803b001a00bca8f800a801b072c0678651005e002c05284b126065a8c14a8785126211fc10282b72b3a0e7cab286f116b2173433888f511f249c44508010801701ac007800d0016033c2588053004200cc28880b503720544426882f248a02e2019c00d03dd0086006800b001e00bc06784b10a5a507c59281cb0ca2008409181ee804310dc0b0400f80160512006c02f001e502c006820c801f0034035800b005e0084007800d07d900863c28669005e14b41f6943b01460a14010400d8016003405c80c5005d003601e800d0cb5003ea0f81ca801b4074017400b80d6033c007800b03de0034017940d092604e406a400f8066072a006c19d03de00cc06781cb0017002c00684b1001e002a019c02f283a0aec1d68499025d00be0678173059200cc2588041006a00bca3581b700fe03cc416402f806a05cc06795c3005e01a447a80f702f101060b980cf006a570c017806911ea03ec7dd40358066017c296807503960ad49e4806f0346) (ReplayFast.packedGroup 5 0x3c1148235000a331c04a83f707fa01cc01c40178f8a0164007c099001e0014133800300c2105400b809503662d9c3c180510362041c00f82a311fa370a00bc09900c2105400180070f8a01540088209035e01c402f87810355003e00b80b7001d005e00780990026531a007c019002e001c007803d0106002a00cc099002e00143e2801910f2000c029801104c6010c1e38493048a4dda00cc0050f8a006200bc0050f8a004c00b8879003300dc27d80b2802f02640038055012a018400b801905460064003805700c21054002826711fa553200cc099000e015400981810b3e06c200bc061082a000c0028c21078e0efc1208aeb0869001604c87c5000a005c009800b0b7a00640578036803302640038017045201b404c8007002e004c3e28ca30b7a015404a87831705005e0078007014200f2007c0070092014a002c0070f8a011c002821d0031001604c8007008e001402b821700aa087c109804f0126003c01f839b1651003e5818afd0fae2bfa002c0990022001c023804b00c21f1400280530b82098c1588016800b010c0038047009601343e2800b000a00f424980230cc608642c480410c6a0202002c099036e00040248121005e009c0028923001d011e3e2804700c621e4039800a80a7001c01e805280c7011c00987c5001600a402180630f72086424980230116025c33287530991018e02e808e80bf02643e281af0f0601c2029c00700ae02a2023c7c5001601d4023863500c500e63e2805f16fe2e543e48b9680330e5ca7f4007800e00e4005400780324bdc05c8019152e0a8400380b9010e553441388990566014c03087c500be01cc1cf9232810f026405c82b3010e006403087c5011207cc05a80ab0f3a10545ca807116ce017c031809b0be62e6205cc0990129014e008809900a200643e28087035605a497781b10132063c0e7879d1535006604c8007054201840b682b100a606c4028954d104e226415981ab0032026402982b103620acc0d5805106820492029c2b301320ac400180b900ce06cc0da804f00ba014a05cc78301321f1402f8162816f02641d440b5813206c43bf81f0816702cc22487d70fa2313a059c44918561f2461440b1854e2432057c87900e50216042806a814301f400540998142002c0f681d7013102b602b801a800f00c400340a9800201aa034c03d001f00040f4400d8026003c53d800d151d00f601e806880af015c05c4049809202e2018c031017101062418040814f019c42040a5921a0182016c52d005900160028060812b000c0c9409380062222042c00303ed020603386c2808f019c023406580060762028c00302b9))) (q (ReplayFast.packedGroup 3 0x8400e811f030e083c0378859004a53c2004c0050032003c00d800b002a007c02280a501be019407385a10011008e002801b00160054007807d0079003e00280190036002c00a800f008a0294075401b8002006c02b806a80370014005801b0029002e002809d00161b2c08e401f800a02640cd80a30032026403081a5001600a40d5801f016201f40d8401f813200c4000807f00ae048200cc0070826018200bc0990065003e0028013002a00ec02a807b00ee01cc03c805d1a12029c40d4007800a01ac00980070016027c08e4007801601ac08080ac800b026400287c500221e72002c0990f8a005c00380550022) (q (ReplayFast.packedGroup 2 0x400280130109002600280130152026402d80050026000c01e800d024200b400b81ad010a0022006c0050026021404c800303120014009805b007a002e00b81ad0013006400680058022001400580150086008c0048493012100260028019001e008c00d800b002a019c00f8009011a00d40f4802b00ba) (ReplayFast.packedGroup 0 0x99000600140098009000e000405081b100d206340054001800e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38605 : (runProg 6 (evenMask 217) (s38605,get4 s38605 0) p38605).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3922 := (m.poolC true [25] [4, 32] 0 1 (by decide))
  have Z3942 := (m.poolC true [42] [4, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [47] [4, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [4, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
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
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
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
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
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
  have Z4713 := (m.poolC true [55, 61] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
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
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 43] [24] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [58] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 12] [58] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [24] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [58] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [24] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [58] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [58] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [24] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [58] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 46] [24] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6639 := (m.poolC false [43, 51] [58] 0 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6645 := (m.poolC false [43, 54] [24] 0 0 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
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
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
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
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h30 h36 h38 h44 h56 h66 h82 h85 h94 h99 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u81 := (R u85 (R u82 (R u65 Z862 65) 82) 85)
  have u18 := (R u82 Z883 82)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s38605 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3308,Z7384,(R u1 Z3 1)⟩,⟨Z787,(R Z4456 u56 56),Z787,Z787⟩,⟨(R u91 Z1591 91),(R Z5604 u56 56),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2600,Z6775,Z2600,Z2600⟩⟩,⟨⟨Z326,Z3569,(R Z7661 u104 104),Z326⟩,⟨Z1025,(R Z4740 u8 8),Z1025,Z1025⟩,⟨(R u101 Z1894 101),Z6028,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2794,(R Z6923 u99 99),Z2794,Z2794⟩⟩,⟨⟨(R u27 Z529 27),Z3818,(R Z7789 u99 99),(R u27 Z529 27)⟩,⟨Z1229,(R Z4917 u56 56),Z1229,Z1229⟩,⟨(R Z2194 u44 44),Z6309,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z2941 121),(R Z7059 u99 99),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u30 Z681 30),Z4132,(R u30 Z681 30),(R u30 Z681 30)⟩,⟨(R u27 Z1400 27),Z5175,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2414,(R (R (R Z6602 u44 44) u104 104) u108 108),Z2414,Z2414⟩,⟨(R u30 Z3173 30),(R (R Z7250 u44 44) u108 108),(R u30 Z3173 30),(R u30 Z3173 30)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3373,Z7447,(R u1 Z42 1)⟩,⟨Z813,Z4528,Z813,Z813⟩,⟨Z1642,Z5736,Z1642,Z1642⟩,⟨(R u36 Z2655 36),Z6846,(R u36 Z2655 36),(R u36 Z2655 36)⟩⟩,⟨⟨Z390,Z3635,(R (R (R Z7734 u44 44) u99 99) u108 108),Z390⟩,⟨Z1095,(R Z4772 u8 8),Z1095,Z1095⟩,⟨(R u37 Z1960 37),Z6078,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2833,(R (R Z6975 u44 44) u108 108),Z2833,Z2833⟩⟩,⟨⟨Z577,Z3866,(R Z7807 u104 104),Z577⟩,⟨Z1247,Z5070,Z1247,Z1247⟩,⟨(R u101 Z2311 101),(R Z6462 u104 104),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z2974 121),Z7115,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z706,Z4204,Z706,Z706⟩,⟨(R u30 Z1450 30),Z5214,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2439,(R Z6621 u104 104),Z2439,Z2439⟩,⟨(R Z3210 u94 94),(R Z7269 u104 104),(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3434,(R Z7464 u104 104),(R Z162 u8 8)⟩,⟨(R u82 Z920 82),Z4628,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5852,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2691,(R (R Z6863 u44 44) u108 108),Z2691,Z2691⟩⟩,⟨⟨(R u65 Z443 65),Z3712,(R (R Z7750 u44 44) u108 108),(R u65 Z443 65)⟩,⟨Z1154,(R (R Z4822 u8 8) u56 56),Z1154,Z1154⟩,⟨Z2086,(R (R Z6142 u44 44) u108 108),Z2086,Z2086⟩,⟨Z2857,(R Z7006 u99 99),Z2857,Z2857⟩⟩,⟨⟨(R Z614 u108 108),(R Z3976 u8 8),(R (R Z7823 u44 44) u108 108),(R Z614 u108 108)⟩,⟨(R Z1331 u18 18),(R Z5098 u56 56),(R Z1331 u18 18),(R Z1331 u18 18)⟩,⟨(R Z2354 u38 38),Z6554,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7146 u104 104),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z733,Z4288,Z733,Z733⟩,⟨(R u30 Z1510 30),(R Z5408 u56 56),(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R Z2485 u104 104),(R (R Z6645 u44 44) u108 108),(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨Z3262,Z7333,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),Z3508,Z7483,(R (R Z271 u8 8) u38 38)⟩,⟨(R u91 Z980 91),Z4692,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u36 Z1824 36),Z5984,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u101 Z2740 101),Z6897,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z491,Z3764,(R (R Z7773 u99 99) u104 104),Z491⟩,⟨(R u85 Z1188 85),(R Z4882 u8 8),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R Z2143 u44 44),Z6218,(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨(R Z2911 u104 104),Z7023,(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨Z660,(R (R Z4036 u8 8) u56 56),Z660,Z660⟩,⟨(R u91 Z1383 91),Z5140,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2378,(R Z6578 u99 99),Z2378,Z2378⟩,⟨Z3105,Z7170,Z3105,Z3105⟩⟩,⟨⟨Z760,Z4368,Z760,Z760⟩,⟨Z1553,Z5487,Z1553,Z1553⟩,⟨Z2570,(R Z6722 u99 99),Z2570,Z2570⟩,⟨Z3292,(R Z7367 u99 99),Z3292,Z3292⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3312,Z7388,(R u1 Z8 1)⟩,⟨(R Z799 u8 8),Z4472,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u91 Z1598 91),Z5636,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2621,Z6790,Z2621,Z2621⟩⟩,⟨⟨Z336,Z3578,(R (R Z7667 u44 44) u108 108),Z336⟩,⟨(R u82 Z1029 82),(R Z4751 u8 8),(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R u101 Z1899 101),Z6038,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2802,Z6928,Z2802,Z2802⟩⟩,⟨⟨(R u91 Z546 91),Z3825,(R Z7795 u99 99),(R u91 Z546 91)⟩,⟨Z1234,Z5003,Z1234,Z1234⟩,⟨(R (R Z2220 u99 99) u108 108),(R Z6317 u104 104),(R (R Z2220 u99 99) u108 108),(R (R Z2220 u99 99) u108 108)⟩,⟨(R u121 Z2945 121),Z7064,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u30 Z685 30),Z4156,(R u30 Z685 30),(R u30 Z685 30)⟩,⟨(R u27 Z1404 27),Z5180,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2424,(R Z6606 u104 104),Z2424,Z2424⟩,⟨Z3186,Z7255,Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3380,Z7451,(R u1 Z92 1)⟩,⟨Z817,Z4544,Z817,Z817⟩,⟨(R Z1653 u94 94),(R Z5748 u56 56),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2662,(R Z6851 u99 99),Z2662,Z2662⟩⟩,⟨⟨(R Z401 u104 104),Z3661,(R Z7738 u99 99),(R Z401 u104 104)⟩,⟨(R u30 Z1115 30),(R (R Z4780 u8 8) u56 56),(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨(R u37 Z1970 37),Z6086,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2838,(R Z6992 u99 99),Z2838,Z2838⟩⟩,⟨⟨(R Z589 u44 44),Z3880,(R Z7811 u104 104),(R Z589 u44 44)⟩,⟨Z1252,Z5077,Z1252,Z1252⟩,⟨(R u101 Z2320 101),Z6476,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z2978 121),Z7131,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z715,Z4228,Z715,Z715⟩,⟨(R u85 Z1488 85),(R Z5231 u56 56),(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨Z2449,(R Z6625 u104 104),Z2449,Z2449⟩,⟨Z3234,(R (R Z7273 u44 44) u108 108),Z3234,Z3234⟩⟩⟩,⟨⟨⟨Z184,Z3441,(R (R Z7468 u44 44) u108 108),Z184⟩,⟨(R u82 (R (R Z930 u66 66) u81 81) 82),Z4648,(R u82 (R (R Z930 u66 66) u81 81) 82),(R u82 (R (R Z930 u66 66) u81 81) 82)⟩,⟨(R Z1737 u38 38),(R Z5863 u56 56),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2697 u100 100),(R (R Z6868 u44 44) u108 108),(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨Z471,Z3739,Z7754,Z471⟩,⟨Z1158,(R Z4840 u8 8),Z1158,Z1158⟩,⟨(R u121 Z2102 121),Z6160,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2889,(R Z7010 u104 104),Z2889,Z2889⟩⟩,⟨⟨Z618,(R Z3992 u8 8),(R (R Z7827 u44 44) u108 108),Z618⟩,⟨(R Z1356 u94 94),(R Z5111 u56 56),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2361,Z6564,Z2361,Z2361⟩,⟨Z3074,(R Z7150 u104 104),Z3074,Z3074⟩⟩,⟨⟨Z745,Z4304,Z745,Z745⟩,⟨(R u30 Z1514 30),Z5432,(R u30 Z1514 30),(R u30 Z1514 30)⟩,⟨(R u121 Z2516 121),Z6658,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3267,(R Z7353 u99 99),Z3267,Z3267⟩⟩⟩,⟨⟨⟨Z289,Z3536,Z7646,Z289⟩,⟨Z995,Z4708,Z995,Z995⟩,⟨(R u36 Z1831 36),(R Z5995 u99 99),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2753,Z6902,Z2753,Z2753⟩⟩,⟨⟨Z501,Z3780,(R (R (R Z7777 u44 44) u99 99) u108 108),Z501⟩,⟨Z1194,(R Z4888 u8 8),Z1194,Z1194⟩,⟨Z2160,Z6256,Z2160,Z2160⟩,⟨(R u57 Z2926 57),Z7028,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z669 u69 69),Z4052,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1388 91),Z5147,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2382,(R Z6586 u99 99),Z2382,Z2382⟩,⟨(R u57 Z3117 57),(R (R Z7181 u44 44) u108 108),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z768,Z4396,Z768,Z768⟩,⟨(R u27 Z1560 27),Z5493,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2578,Z6727,Z2578,Z2578⟩,⟨Z3296,(R Z7371 u104 104),Z3296,Z3296⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3316,(R Z7426 u104 104),(R u1 Z18 1)⟩,⟨Z804,Z4492,Z804,Z804⟩,⟨(R u30 Z1618 30),(R Z5659 u56 56),(R u30 Z1618 30),(R u30 Z1618 30)⟩,⟨Z2642,Z6824,Z2642,Z2642⟩⟩,⟨⟨(R Z350 u69 69),Z3593,(R (R Z7671 u44 44) u108 108),(R Z350 u69 69)⟩,⟨Z1040,(R Z4759 u8 8),Z1040,Z1040⟩,⟨(R u101 Z1937 101),Z6062,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2806,Z6936,Z2806,Z2806⟩⟩,⟨⟨(R u91 Z555 91),Z3854,(R (R (R Z7799 u44 44) u104 104) u108 108),(R u91 Z555 91)⟩,⟨Z1238,Z5060,Z1238,Z1238⟩,⟨(R u37 Z2285 37),(R (R Z6322 u44 44) u108 108),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 Z2949 57),(R (R Z7075 u44 44) u108 108),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z689,Z4172,Z689,Z689⟩,⟨(R u91 Z1424 91),Z5184,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2430,(R Z6611 u104 104),Z2430,Z2430⟩,⟨Z3196,(R Z7260 u99 99),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3388,(R Z7456 u99 99),(R u65 Z115 65)⟩,⟨Z821,Z4596,Z821,Z821⟩,⟨Z1657,Z5752,Z1657,Z1657⟩,⟨Z2675,(R Z6855 u99 99),Z2675,Z2675⟩⟩,⟨⟨(R Z405 u104 104),Z3670,(R Z7742 u104 104),(R Z405 u104 104)⟩,⟨(R u85 (R u82 Z1127 82) 85),(R Z4787 u8 8),(R u85 (R u82 Z1127 82) 85),(R u85 (R u82 Z1127 82) 85)⟩,⟨(R u37 Z1974 37),Z6102,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2842,Z6997,Z2842,Z2842⟩⟩,⟨⟨Z593,Z3884,(R Z7815 u104 104),Z593⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5084 u56 56),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2335,(R (R Z6541 u44 44) u108 108),Z2335,Z2335⟩,⟨(R u121 Z2982 121),(R (R (R Z7138 u44 44) u99 99) u108 108),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z721 u94 94),Z4244,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u30 Z1502 30),(R Z5264 u56 56),(R u30 Z1502 30),(R u30 Z1502 30)⟩,⟨(R Z2458 u44 44),(R (R Z6630 u44 44) u108 108),(R Z2458 u44 44),(R Z2458 u44 44)⟩,⟨Z3240,Z7280,Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u100 100),Z3460,(R (R Z7472 u44 44) u108 108),(R (R Z191 u66 66) u100 100)⟩,⟨(R u82 (R (R Z934 u66 66) u81 81) 82),(R Z4660 u56 56),(R u82 (R (R Z934 u66 66) u81 81) 82),(R u82 (R (R Z934 u66 66) u81 81) 82)⟩,⟨(R (R Z1762 u66 66) u100 100),Z5872,(R (R Z1762 u66 66) u100 100),(R (R Z1762 u66 66) u100 100)⟩,⟨(R u37 Z2703 37),Z6879,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z480,Z3747,Z7760,Z480⟩,⟨(R u85 Z1175 85),(R Z4847 u8 8),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z2117,Z6194,Z2117,Z2117⟩,⟨Z2896,(R Z7014 u104 104),Z2896,Z2896⟩⟩,⟨⟨Z640,(R Z4008 u8 8),(R (R Z7831 u44 44) u108 108),Z640⟩,⟨(R u27 Z1371 27),(R Z5123 u56 56),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2367,(R (R Z6570 u99 99) u104 104),Z2367,Z2367⟩,⟨Z3089,(R (R Z7154 u44 44) u108 108),Z3089,Z3089⟩⟩,⟨⟨Z751,Z4324,Z751,Z751⟩,⟨(R u30 Z1518 30),Z5457,(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨Z2553,Z6674,Z2553,Z2553⟩,⟨Z3274,Z7358,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3546,Z7650,(R Z297 u69 69)⟩,⟨(R Z1011 u18 18),(R Z4716 u56 56),(R Z1011 u18 18),(R Z1011 u18 18)⟩,⟨(R u37 Z1880 37),(R (R Z6002 u44 44) u108 108),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R (R Z2774 u38 38) u56 56),(R Z6909 u104 104),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨Z508,Z3789,(R (R (R Z7781 u44 44) u99 99) u108 108),Z508⟩,⟨Z1203,(R Z4896 u8 8),Z1203,Z1203⟩,⟨(R Z2164 u108 108),(R (R Z6266 u44 44) u108 108),(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u121 Z2931 121),Z7034,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z673,Z4076,Z673,Z673⟩,⟨(R u91 Z1392 91),Z5162,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2388,(R Z6591 u99 99),Z2388,Z2388⟩,⟨(R u121 Z3138 121),(R Z7194 u104 104),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z773,Z4416,Z773,Z773⟩,⟨(R u27 Z1570 27),(R Z5504 u56 56),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u82 Z2582 82),(R (R Z6741 u44 44) u108 108),(R u82 Z2582 82),(R u82 Z2582 82)⟩,⟨Z3300,(R Z7375 u104 104),Z3300,Z3300⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),Z3341,Z7431,(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81)⟩,⟨Z809,Z4508,Z809,Z809⟩,⟨Z1626,(R Z5694 u56 56),Z1626,Z1626⟩,⟨Z2647,(R (R Z6841 u44 44) u108 108),Z2647,Z2647⟩⟩,⟨⟨Z382,Z3603,Z7678,Z382⟩,⟨(R u85 (R (R Z1091 u69 69) u81 81) 85),(R Z4765 u8 8),(R u85 (R (R Z1091 u69 69) u81 81) 85),(R u85 (R (R Z1091 u69 69) u81 81) 85)⟩,⟨(R u101 Z1941 101),(R Z6071 u104 104),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2824,Z6940,Z2824,Z2824⟩⟩,⟨⟨Z565,Z3861,(R Z7803 u104 104),Z565⟩,⟨Z1243,Z5065,Z1243,Z1243⟩,⟨Z2299,Z6332,Z2299,Z2299⟩,⟨(R u57 Z2954 57),(R Z7110 u104 104),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z699,Z4188,Z699,Z699⟩,⟨(R u91 Z1428 91),Z5190,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2434,(R Z6617 u104 104),Z2434,Z2434⟩,⟨(R Z3206 u94 94),(R (R (R Z7265 u44 44) u104 104) u108 108),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3415,(R Z7460 u99 99),(R u65 Z126 65)⟩,⟨Z826,Z4612,Z826,Z826⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5848 u56 56),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2682,(R Z6859 u104 104),Z2682,Z2682⟩⟩,⟨⟨(R u1 Z417 1),Z3694,(R Z7746 u104 104),(R u1 Z417 1)⟩,⟨(R u82 Z1134 82),(R Z4802 u8 8),(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨(R (R Z2009 u99 99) u104 104),(R Z6134 u99 99),(R (R Z2009 u99 99) u104 104),(R (R Z2009 u99 99) u104 104)⟩,⟨Z2853,(R (R (R Z7002 u44 44) u99 99) u108 108),Z2853,Z2853⟩⟩,⟨⟨Z605,Z3922,(R (R Z7819 u44 44) u108 108),Z605⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5090,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2348,Z6546,Z2348,Z2348⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7142 u99 99),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z726,Z4268,Z726,Z726⟩,⟨(R u30 Z1506 30),Z5322,(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨Z2471,(R (R Z6638 u44 44) u108 108),Z2471,Z2471⟩,⟨Z3257,(R Z7299 u104 104),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3471,Z7476,(R u37 (R u1 Z212 1) 37)⟩,⟨(R u27 Z954 27),Z4676,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1791,Z5966,Z1791,Z1791⟩,⟨(R u101 Z2732 101),(R Z6892 u99 99),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z485,Z3758,(R (R (R (R Z7769 u44 44) u99 99) u104 104) u108 108),Z485⟩,⟨Z1183,(R (R Z4872 u8 8) u56 56),Z1183,Z1183⟩,⟨(R Z2138 u44 44),(R (R Z6206 u44 44) u108 108),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨Z2907,(R (R Z7019 u44 44) u108 108),Z2907,Z2907⟩⟩,⟨⟨Z645,(R Z4028 u8 8),Z7839,Z645⟩,⟨(R u91 Z1379 91),(R Z5134 u56 56),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2373,(R (R (R Z6574 u44 44) u99 99) u108 108),Z2373,Z2373⟩,⟨Z3100,Z7159,Z3100,Z3100⟩⟩,⟨⟨Z755,Z4348,Z755,Z755⟩,⟨(R u30 Z1522 30),(R Z5477 u56 56),(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨(R Z2564 u18 18),Z6700,(R Z2564 u18 18),(R Z2564 u18 18)⟩,⟨Z3283,(R (R (R Z7363 u44 44) u99 99) u108 108),Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R Z321 u8 8),Z3563,(R Z7656 u99 99),(R Z321 u8 8)⟩,⟨(R Z1015 u18 18),Z4732,(R Z1015 u18 18),(R Z1015 u18 18)⟩,⟨(R u101 Z1889 101),Z6014,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R (R Z2779 u38 38) u56 56),Z6915,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨Z512,Z3813,(R Z7785 u99 99),Z512⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z4901 u8 8),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨Z2168,Z6278,Z2168,Z2168⟩,⟨(R u121 Z2935 121),Z7047,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u30 Z677 30),Z4100,(R u30 Z677 30),(R u30 Z677 30)⟩,⟨(R u27 Z1396 27),(R Z5168 u56 56),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2394,(R Z6598 u99 99),Z2394,Z2394⟩,⟨(R u121 Z3150 121),(R (R Z7231 u44 44) u108 108),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z777,Z4440,Z777,Z777⟩,⟨(R u91 Z1584 91),Z5591,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u82 Z2586 82),Z6767,(R u82 Z2586 82),(R u82 Z2586 82)⟩,⟨Z3304,(R (R Z7379 u44 44) u108 108),Z3304,Z3304⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3309,Z7385,(R u1 Z4 1)⟩,⟨Z793,Z4460,Z793,Z793⟩,⟨(R u91 Z1592 91),Z5606,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2616,(R Z6784 u99 99),Z2616,Z2616⟩⟩,⟨⟨Z331,Z3572,(R Z7662 u104 104),Z331⟩,⟨(R u82 Z1026 82),(R Z4744 u8 8),(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨(R u101 Z1895 101),Z6030,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2797,(R Z6924 u104 104),Z2797,Z2797⟩⟩,⟨⟨(R u27 Z531 27),Z3820,(R Z7791 u99 99),(R u27 Z531 27)⟩,⟨Z1230,Z4919,Z1230,Z1230⟩,⟨(R Z2195 u44 44),Z6310,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u121 Z2942 121),(R Z7060 u104 104),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z682,Z4140,Z682,Z682⟩,⟨(R u27 Z1401 27),Z5176,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2415,(R (R (R Z6603 u44 44) u104 104) u108 108),Z2415,Z2415⟩,⟨(R u30 Z3174 30),Z7251,(R u30 Z3174 30),(R u30 Z3174 30)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3375,Z7448,(R u1 Z44 1)⟩,⟨Z814,Z4532,Z814,Z814⟩,⟨Z1649,Z5737,Z1649,Z1649⟩,⟨Z2656,(R (R Z6848 u99 99) u104 104),Z2656,Z2656⟩⟩,⟨⟨Z391,Z3637,(R Z7735 u99 99),Z391⟩,⟨(R u30 Z1109 30),(R Z4775 u8 8),(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨(R u37 Z1961 37),Z6080,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2834,Z6977,Z2834,Z2834⟩⟩,⟨⟨Z586,Z3868,(R Z7808 u104 104),Z586⟩,⟨Z1249,Z5071,Z1249,Z1249⟩,⟨(R u101 Z2313 101),(R (R Z6466 u44 44) u108 108),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2975 121),(R Z7128 u99 99),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z708,Z4212,Z708,Z708⟩,⟨(R u30 Z1457 30),Z5215,(R u30 Z1457 30),(R u30 Z1457 30)⟩,⟨Z2443,(R Z6622 u104 104),Z2443,Z2443⟩,⟨Z3211,(R Z7270 u104 104),Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z172,Z3436,(R Z7465 u104 104),Z172⟩,⟨(R u82 Z922 82),(R Z4636 u56 56),(R u82 Z922 82),(R u82 Z922 82)⟩,⟨Z1712,(R Z5853 u56 56),Z1712,Z1712⟩,⟨(R Z2694 u100 100),(R (R Z6865 u44 44) u108 108),(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R u65 Z450 65),Z3716,(R (R Z7751 u44 44) u108 108),(R u65 Z450 65)⟩,⟨Z1155,(R (R Z4834 u8 8) u56 56),Z1155,Z1155⟩,⟨(R u121 Z2093 121),(R (R Z6144 u44 44) u108 108),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2858,(R Z7007 u99 99),Z2858,Z2858⟩⟩,⟨⟨(R Z615 u108 108),(R Z3980 u8 8),(R (R Z7824 u44 44) u108 108),(R Z615 u108 108)⟩,⟨(R u82 Z1347 82),Z5099,(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨(R Z2355 u38 38),Z6556,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7147 u104 104),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z737,Z4292,Z737,Z737⟩,⟨(R u30 Z1511 30),(R Z5412 u56 56),(R u30 Z1511 30),(R u30 Z1511 30)⟩,⟨(R (R Z2486 u104 104) u108 108),(R (R Z6646 u44 44) u108 108),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,⟨Z3263,(R Z7335 u104 104),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R Z272 u38 38),Z3510,(R Z7643 u99 99),(R Z272 u38 38)⟩,⟨(R u91 Z982 91),(R Z4696 u56 56),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u36 Z1825 36),Z5990,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u101 (R u85 Z2742 85) 101),Z6898,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨Z495,Z3775,(R (R Z7774 u99 99) u104 104),Z495⟩,⟨(R u85 Z1189 85),(R Z4884 u8 8),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨Z2148,Z6226,Z2148,Z2148⟩,⟨(R u57 Z2914 57),Z7024,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z665 u69 69),(R Z4040 u8 8),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1384 91),Z5143,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2379,(R Z6579 u99 99),Z2379,Z2379⟩,⟨(R u57 Z3106 57),Z7178,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z763,Z4372,Z763,Z763⟩,⟨(R u27 Z1554 27),(R Z5490 u56 56),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u82 Z2571 82),(R Z6723 u104 104),(R u82 Z2571 82),(R u82 Z2571 82)⟩,⟨Z3293,(R Z7368 u99 99),Z3293,Z3293⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3313,Z7392,(R u1 Z9 1)⟩,⟨(R Z801 u8 8),Z4480,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1606,(R Z5639 u56 56),Z1606,Z1606⟩,⟨Z2627,Z6819,Z2627,Z2627⟩⟩,⟨⟨(R Z347 u69 69),Z3579,(R (R Z7668 u44 44) u108 108),(R Z347 u69 69)⟩,⟨(R u82 Z1031 82),(R Z4752 u8 8),(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨(R u101 Z1901 101),Z6040,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2803,Z6929,Z2803,Z2803⟩⟩,⟨⟨(R u91 Z548 91),Z3830,(R Z7796 u99 99),(R u91 Z548 91)⟩,⟨Z1235,(R Z5052 u56 56),Z1235,Z1235⟩,⟨(R (R Z2221 u99 99) u108 108),(R Z6318 u104 104),(R (R Z2221 u99 99) u108 108),(R (R Z2221 u99 99) u108 108)⟩,⟨Z2946,Z7072,Z2946,Z2946⟩⟩,⟨⟨Z686,Z4160,Z686,Z686⟩,⟨(R u91 Z1421 91),Z5181,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2425,(R Z6607 u104 104),Z2425,Z2425⟩,⟨Z3187,(R (R Z7257 u99 99) u104 104),Z3187,Z3187⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3382,(R (R Z7453 u99 99) u104 104),(R u1 Z99 1)⟩,⟨Z818,Z4548,Z818,Z818⟩,⟨(R Z1654 u94 94),(R Z5749 u56 56),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u36 Z2663 36),(R Z6852 u99 99),(R u36 Z2663 36),(R u36 Z2663 36)⟩⟩,⟨⟨(R Z402 u104 104),Z3663,(R Z7739 u99 99),(R Z402 u104 104)⟩,⟨(R u85 (R u82 Z1122 82) 85),(R Z4781 u8 8),(R u85 (R u82 Z1122 82) 85),(R u85 (R u82 Z1122 82) 85)⟩,⟨(R u37 Z1971 37),Z6088,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2839,(R Z6993 u104 104),Z2839,Z2839⟩⟩,⟨⟨(R Z590 u44 44),Z3881,(R Z7812 u104 104),(R Z590 u44 44)⟩,⟨Z1253,Z5081,Z1253,Z1253⟩,⟨(R u101 Z2322 101),(R Z6534 u99 99),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z2979 121),Z7132,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z718 u94 94),Z4232,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u85 Z1493 85),Z5241,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2450,(R Z6626 u104 104),Z2450,Z2450⟩,⟨Z3236,(R (R Z7274 u44 44) u108 108),Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3443,(R (R Z7469 u44 44) u108 108),(R Z188 u66 66)⟩,⟨(R u82 (R Z931 u81 81) 82),Z4652,(R u82 (R Z931 u81 81) 82),(R u82 (R Z931 u81 81) 82)⟩,⟨Z1755,(R Z5869 u56 56),Z1755,Z1755⟩,⟨(R Z2698 u100 100),Z6870,(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨Z472,Z3742,Z7755,Z472⟩,⟨Z1167,(R Z4842 u8 8),Z1167,Z1167⟩,⟨(R u121 Z2106 121),Z6170,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2890,(R Z7011 u104 104),Z2890,Z2890⟩⟩,⟨⟨Z621,(R Z3996 u8 8),(R (R Z7828 u44 44) u108 108),Z621⟩,⟨(R u27 Z1362 27),Z5115,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨Z2362,Z6566,Z2362,Z2362⟩,⟨(R Z3075 u44 44),(R Z7151 u104 104),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z747,Z4308,Z747,Z747⟩,⟨(R u30 Z1515 30),Z5441,(R u30 Z1515 30),(R u30 Z1515 30)⟩,⟨(R Z2537 u81 81),Z6660,(R Z2537 u81 81),(R Z2537 u81 81)⟩,⟨Z3268,(R Z7354 u104 104),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3539,Z7647,(R (R Z294 u66 66) u69 69)⟩,⟨Z999,(R Z4712 u56 56),Z999,Z999⟩,⟨(R u36 Z1834 36),(R Z5996 u99 99),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2758,Z6905,Z2758,Z2758⟩⟩,⟨⟨Z504,Z3784,(R (R (R Z7778 u44 44) u99 99) u108 108),Z504⟩,⟨Z1199,(R (R Z4890 u8 8) u56 56),Z1199,Z1199⟩,⟨Z2161,(R Z6258 u99 99),Z2161,Z2161⟩,⟨(R u57 Z2928 57),Z7029,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z670 u69 69),Z4056,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1389 91),Z5158,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2383,(R Z6588 u99 99),Z2383,Z2383⟩,⟨(R u57 Z3118 57),Z7182,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z770,Z4400,Z770,Z770⟩,⟨(R u27 Z1564 27),(R Z5499 u56 56),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2579,Z6728,Z2579,Z2579⟩,⟨Z3297,(R Z7372 u104 104),Z3297,Z3297⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3317,(R (R Z7427 u44 44) u108 108),(R u65 Z25 65)⟩,⟨Z805,Z4496,Z805,Z805⟩,⟨(R u30 Z1620 30),Z5661,(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R Z2644 u99 99),Z6825,(R Z2644 u99 99),(R Z2644 u99 99)⟩⟩,⟨⟨(R Z352 u69 69),Z3598,(R (R Z7672 u44 44) u108 108),(R Z352 u69 69)⟩,⟨(R u85 Z1070 85),(R Z4761 u8 8),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u101 Z1938 101),(R Z6066 u99 99),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2817,(R Z6937 u99 99),Z2817,Z2817⟩⟩,⟨⟨(R u91 Z557 91),Z3858,(R (R (R Z7800 u44 44) u104 104) u108 108),(R u91 Z557 91)⟩,⟨Z1240,Z5061,Z1240,Z1240⟩,⟨(R u37 Z2287 37),(R (R Z6324 u44 44) u108 108),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u57 Z2950 57),Z7076,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u30 Z690 30),(R Z4176 u56 56),(R u30 Z690 30),(R u30 Z690 30)⟩,⟨(R u91 Z1425 91),(R Z5187 u56 56),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2431,(R Z6612 u104 104),Z2431,Z2431⟩,⟨Z3198,(R Z7262 u99 99),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3390,(R Z7457 u99 99),(R u65 Z116 65)⟩,⟨Z822,Z4600,Z822,Z822⟩,⟨(R Z1658 u94 94),(R Z5812 u56 56),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2677,(R (R (R Z6856 u44 44) u104 104) u108 108),Z2677,Z2677⟩⟩,⟨⟨Z406,Z3689,(R Z7743 u104 104),Z406⟩,⟨(R u85 (R u82 Z1128 82) 85),(R (R Z4795 u8 8) u56 56),(R u85 (R u82 Z1128 82) 85),(R u85 (R u82 Z1128 82) 85)⟩,⟨(R u101 Z1998 101),Z6122,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2843,Z6998,Z2843,Z2843⟩⟩,⟨⟨Z596,Z3885,(R Z7816 u104 104),Z596⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5085,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2341,(R (R Z6542 u44 44) u108 108),Z2341,Z2341⟩,⟨Z2998,(R Z7139 u99 99),Z2998,Z2998⟩⟩,⟨⟨(R Z722 u94 94),Z4248,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u30 Z1503 30),Z5301,(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨(R Z2460 u44 44),(R (R Z6632 u44 44) u108 108),(R Z2460 u44 44),(R Z2460 u44 44)⟩,⟨Z3245,Z7287,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u100 100),Z3463,(R (R Z7473 u44 44) u108 108),(R (R Z193 u66 66) u100 100)⟩,⟨Z936,Z4664,Z936,Z936⟩,⟨(R Z1763 u66 66),Z5954,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R u37 Z2706 37),Z6880,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨Z481,Z3749,Z7763,Z481⟩,⟨(R u85 Z1176 85),(R Z4848 u8 8),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨Z2122,(R Z6198 u99 99),Z2122,Z2122⟩,⟨Z2898,(R Z7015 u104 104),Z2898,Z2898⟩⟩,⟨⟨Z642,(R Z4016 u8 8),Z7833,Z642⟩,⟨(R u27 Z1374 27),Z5127,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2368,(R (R Z6571 u99 99) u104 104),Z2368,Z2368⟩,⟨Z3093,(R (R Z7155 u44 44) u108 108),Z3093,Z3093⟩⟩,⟨⟨Z752,Z4328,Z752,Z752⟩,⟨(R u30 Z1519 30),(R Z5460 u56 56),(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨Z2558,Z6676,Z2558,Z2558⟩,⟨Z3276,Z7359,Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3548,(R (R Z7652 u99 99) u104 104),(R (R Z298 u66 66) u69 69)⟩,⟨(R Z1012 u18 18),(R Z4720 u56 56),(R Z1012 u18 18),(R Z1012 u18 18)⟩,⟨(R u37 Z1881 37),(R (R Z6003 u44 44) u108 108),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R (R Z2776 u38 38) u56 56),Z6911,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨(R Z509 u66 66),Z3792,(R Z7782 u99 99),(R Z509 u66 66)⟩,⟨Z1206,(R (R Z4898 u8 8) u56 56),Z1206,Z1206⟩,⟨(R Z2165 u108 108),(R (R Z6268 u44 44) u108 108),(R Z2165 u108 108),(R Z2165 u108 108)⟩,⟨(R u121 Z2932 121),(R Z7044 u99 99),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u30 Z674 30),Z4080,(R u30 Z674 30),(R u30 Z674 30)⟩,⟨(R u91 Z1393 91),Z5163,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2389,(R Z6592 u99 99),Z2389,Z2389⟩,⟨(R u121 Z3142 121),(R (R Z7195 u44 44) u108 108),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z774,Z4424,Z774,Z774⟩,⟨(R u27 Z1571 27),(R Z5505 u56 56),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u82 Z2583 82),(R Z6755 u99 99),(R u82 Z2583 82),(R u82 Z2583 82)⟩,⟨Z3301,(R Z7376 u104 104),Z3301,Z3301⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3352,(R Z7444 u99 99),(R u1 Z36 1)⟩,⟨Z810,Z4512,Z810,Z810⟩,⟨Z1631,Z5730,Z1631,Z1631⟩,⟨Z2649,Z6842,Z2649,Z2649⟩⟩,⟨⟨Z384,Z3613,Z7682,Z384⟩,⟨(R u85 (R Z1092 u69 69) 85),(R Z4766 u8 8),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R Z1957 u104 104),(R Z6072 u104 104),(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨(R Z2827 u56 56),Z6972,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z566,Z3862,(R Z7804 u104 104),Z566⟩,⟨Z1244,Z5066,Z1244,Z1244⟩,⟨(R u101 Z2304 101),Z6340,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z2955 57),(R (R Z7111 u44 44) u108 108),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z701,Z4192,Z701,Z701⟩,⟨(R u91 Z1429 91),Z5191,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2435,(R Z6618 u104 104),Z2435,Z2435⟩,⟨(R Z3207 u94 94),(R Z7266 u104 104),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3417,(R (R (R Z7461 u44 44) u104 104) u108 108),(R Z139 u99 99)⟩,⟨Z827,Z4616,Z827,Z827⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z5849 u56 56),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2684,(R Z6860 u104 104),Z2684,Z2684⟩⟩,⟨⟨(R u65 Z434 65),Z3696,(R Z7747 u104 104),(R u65 Z434 65)⟩,⟨Z1137,(R Z4807 u8 8),Z1137,Z1137⟩,⟨(R u36 Z2016 36),(R Z6136 u99 99),(R u36 Z2016 36),(R u36 Z2016 36)⟩,⟨Z2854,(R Z7003 u99 99),Z2854,Z2854⟩⟩,⟨⟨Z608,Z3942,(R (R Z7820 u44 44) u108 108),Z608⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5091,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2350 u38 38),Z6548,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7143 u99 99),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z728,Z4272,Z728,Z728⟩,⟨(R u30 Z1507 30),Z5333,(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨Z2477,(R (R Z6639 u44 44) u108 108),Z2477,Z2477⟩,⟨Z3258,(R (R Z7300 u44 44) u108 108),Z3258,Z3258⟩⟩⟩,⟨⟨⟨Z247,Z3472,Z7477,Z247⟩,⟨(R u91 Z967 91),(R Z4680 u56 56),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u36 Z1819 36),Z5968,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u101 Z2734 101),(R Z6893 u104 104),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z486,Z3760,(R (R Z7770 u99 99) u104 104),Z486⟩,⟨Z1184,(R Z4874 u8 8),Z1184,Z1184⟩,⟨(R Z2139 u44 44),(R (R Z6208 u44 44) u108 108),(R Z2139 u44 44),(R Z2139 u44 44)⟩,⟨(R Z2908 u104 104),(R (R Z7020 u44 44) u108 108),(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨Z647,(R Z4032 u8 8),Z7843,Z647⟩,⟨(R u91 Z1380 91),Z5135,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2374,(R (R (R Z6575 u44 44) u99 99) u108 108),Z2374,Z2374⟩,⟨(R Z3101 u108 108),Z7160,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z757,(R Z4356 u56 56),Z757,Z757⟩,⟨(R u30 Z1524 30),Z5479,(R u30 Z1524 30),(R u30 Z1524 30)⟩,⟨(R Z2565 u18 18),Z6713,(R Z2565 u18 18),(R Z2565 u18 18)⟩,⟨(R Z3286 u56 56),(R Z7364 u99 99),(R Z3286 u56 56),(R Z3286 u56 56)⟩⟩⟩,⟨⟨⟨(R Z322 u8 8),Z3564,(R Z7657 u99 99),(R Z322 u8 8)⟩,⟨(R u82 Z1016 82),(R Z4733 u8 8),(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨(R u101 Z1890 101),Z6016,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2781,Z6917,Z2781,Z2781⟩⟩,⟨⟨(R u27 Z518 27),Z3814,(R Z7786 u99 99),(R u27 Z518 27)⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z4903 u8 8),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R Z2169 u108 108),Z6280,(R Z2169 u108 108),(R Z2169 u108 108)⟩,⟨(R u121 Z2937 121),Z7049,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z678,(R Z4108 u56 56),Z678,Z678⟩,⟨(R u27 Z1397 27),Z5171,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2398,(R Z6599 u99 99),Z2398,Z2398⟩,⟨Z3155,Z7234,Z3155,Z3155⟩⟩,⟨⟨Z781,Z4444,Z781,Z781⟩,⟨(R u91 Z1585 91),Z5596,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u82 Z2587 82),(R Z6770 u99 99),(R u82 Z2587 82),(R u82 Z2587 82)⟩,⟨Z3305,(R (R Z7380 u44 44) u108 108),Z3305,Z3305⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3310,Z7386,(R u1 Z5 1)⟩,⟨Z796,Z4464,Z796,Z796⟩,⟨(R u91 Z1596 91),Z5631,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2618,(R Z6785 u104 104),Z2618,Z2618⟩⟩,⟨⟨Z332,Z3575,(R Z7663 u104 104),Z332⟩,⟨(R u82 Z1027 82),(R (R Z4747 u8 8) u56 56),(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨(R u101 Z1896 101),Z6032,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2800,Z6926,Z2800,Z2800⟩⟩,⟨⟨(R u91 Z541 91),Z3823,(R Z7792 u99 99),(R u91 Z541 91)⟩,⟨Z1232,(R Z4962 u56 56),Z1232,Z1232⟩,⟨(R (R Z2217 u99 99) u108 108),(R Z6313 u99 99),(R (R Z2217 u99 99) u108 108),(R (R Z2217 u99 99) u108 108)⟩,⟨(R u121 Z2943 121),(R (R Z7061 u44 44) u108 108),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u30 Z683 30),Z4144,(R u30 Z683 30),(R u30 Z683 30)⟩,⟨(R u27 Z1402 27),Z5177,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2418,(R (R (R Z6604 u44 44) u104 104) u108 108),Z2418,Z2418⟩,⟨(R u30 Z3178 30),Z7252,(R u30 Z3178 30),(R u30 Z3178 30)⟩⟩⟩,⟨⟨⟨Z88,Z3376,Z7449,Z88⟩,⟨Z815,Z4536,Z815,Z815⟩,⟨Z1651,Z5745,Z1651,Z1651⟩,⟨(R u36 Z2657 36),(R (R (R Z6849 u44 44) u99 99) u108 108),(R u36 Z2657 36),(R u36 Z2657 36)⟩⟩,⟨⟨Z393,Z3641,(R Z7736 u99 99),Z393⟩,⟨(R u30 Z1110 30),(R Z4776 u8 8),(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨(R u37 Z1962 37),Z6082,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2836,Z6978,Z2836,Z2836⟩⟩,⟨⟨(R Z587 u44 44),Z3874,(R Z7809 u104 104),(R Z587 u44 44)⟩,⟨Z1250,Z5072,Z1250,Z1250⟩,⟨(R u101 Z2316 101),(R (R Z6468 u44 44) u108 108),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2976 121),(R Z7129 u104 104),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z710,Z4220,Z710,Z710⟩,⟨(R Z1473 u21 21),(R Z5218 u56 56),(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2444,(R Z6623 u104 104),Z2444,Z2444⟩,⟨Z3219,(R Z7271 u104 104),Z3219,Z3219⟩⟩⟩,⟨⟨⟨Z173,Z3437,(R Z7466 u104 104),Z173⟩,⟨(R u82 Z924 82),Z4640,(R u82 Z924 82),(R u82 Z924 82)⟩,⟨(R u36 Z1726 36),(R Z5857 u56 56),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2695,(R (R Z6866 u44 44) u108 108),Z2695,Z2695⟩⟩,⟨⟨Z455,Z3719,(R (R Z7752 u44 44) u108 108),Z455⟩,⟨Z1156,(R Z4836 u8 8),Z1156,Z1156⟩,⟨(R u121 Z2096 121),Z6148,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2886,(R Z7008 u99 99),Z2886,Z2886⟩⟩,⟨⟨(R Z616 u108 108),(R Z3984 u8 8),(R (R Z7825 u44 44) u108 108),(R Z616 u108 108)⟩,⟨(R u82 Z1348 82),Z5100,(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨Z2356,Z6558,Z2356,Z2356⟩,⟨Z3052,(R Z7148 u104 104),Z3052,Z3052⟩⟩,⟨⟨Z739,Z4296,Z739,Z739⟩,⟨(R u30 Z1512 30),Z5424,(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨(R (R Z2487 u104 104) u108 108),Z6654,(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,⟨Z3264,(R (R Z7336 u44 44) u108 108),Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z287,Z3512,(R Z7644 u104 104),Z287⟩,⟨(R Z985 u81 81),Z4700,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u36 Z1828 36),(R Z5993 u99 99),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u101 (R u85 Z2745 85) 101),Z6899,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨Z497,Z3776,(R (R Z7775 u99 99) u104 104),Z497⟩,⟨(R u85 Z1190 85),(R (R Z4885 u8 8) u56 56),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨Z2150,Z6248,Z2150,Z2150⟩,⟨(R u57 Z2916 57),Z7026,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z666 u69 69),(R Z4044 u8 8),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1385 91),(R Z5144 u56 56),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2380,(R Z6580 u99 99),Z2380,Z2380⟩,⟨(R u57 Z3111 57),(R Z7179 u99 99),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z765,Z4380,Z765,Z765⟩,⟨(R u27 Z1558 27),Z5491,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u82 Z2574 82),(R (R Z6724 u44 44) u108 108),(R u82 Z2574 82),(R u82 Z2574 82)⟩,⟨Z3294,(R Z7369 u99 99),Z3294,Z3294⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3314,Z7394,(R u1 Z11 1)⟩,⟨(R Z802 u8 8),Z4484,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u30 Z1608 30),(R Z5649 u56 56),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨Z2633,(R (R Z6822 u44 44) u108 108),Z2633,Z2633⟩⟩,⟨⟨(R Z348 u69 69),Z3589,(R (R Z7669 u44 44) u108 108),(R Z348 u69 69)⟩,⟨Z1034,(R Z4756 u8 8),Z1034,Z1034⟩,⟨(R u101 (R Z1904 u69 69) 101),Z6044,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2804,Z6931,Z2804,Z2804⟩⟩,⟨⟨(R u91 Z550 91),Z3835,(R (R (R Z7797 u44 44) u104 104) u108 108),(R u91 Z550 91)⟩,⟨Z1236,(R Z5053 u56 56),Z1236,Z1236⟩,⟨Z2276,(R Z6319 u104 104),Z2276,Z2276⟩,⟨(R u57 Z2947 57),(R Z7073 u99 99),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u30 Z687 30),Z4164,(R u30 Z687 30),(R u30 Z687 30)⟩,⟨(R u91 Z1422 91),Z5182,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2427,(R Z6609 u104 104),Z2427,Z2427⟩,⟨Z3192,(R (R (R Z7258 u44 44) u99 99) u108 108),Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3384,(R (R (R Z7454 u44 44) u99 99) u108 108),(R u1 Z100 1)⟩,⟨Z819,Z4552,Z819,Z819⟩,⟨(R Z1655 u94 94),Z5750,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u36 Z2667 36),(R Z6853 u99 99),(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨(R Z403 u104 104),Z3666,(R Z7740 u99 99),(R Z403 u104 104)⟩,⟨(R u85 Z1124 85),(R Z4782 u8 8),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u37 Z1972 37),Z6092,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2840,(R (R Z6994 u44 44) u108 108),Z2840,Z2840⟩⟩,⟨⟨(R Z591 u44 44),Z3882,(R Z7813 u104 104),(R Z591 u44 44)⟩,⟨Z1254,Z5082,Z1254,Z1254⟩,⟨Z2329,(R Z6536 u99 99),Z2329,Z2329⟩,⟨(R u121 Z2980 121),Z7133,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z719,Z4236,Z719,Z719⟩,⟨(R Z1496 u94 94),(R Z5243 u56 56),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2451,(R Z6627 u104 104),Z2451,Z2451⟩,⟨Z3237,(R (R Z7275 u44 44) u108 108),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),Z3446,(R (R Z7470 u44 44) u108 108),(R (R Z189 u66 66) u100 100)⟩,⟨(R u82 (R (R Z932 u66 66) u81 81) 82),Z4656,(R u82 (R (R Z932 u66 66) u81 81) 82),(R u82 (R (R Z932 u66 66) u81 81) 82)⟩,⟨(R (R Z1760 u66 66) u100 100),(R Z5870 u56 56),(R (R Z1760 u66 66) u100 100),(R (R Z1760 u66 66) u100 100)⟩,⟨(R Z2699 u100 100),Z6871,(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨Z475,Z3743,Z7756,Z475⟩,⟨(R Z1170 u21 21),(R (R Z4845 u8 8) u56 56),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u121 Z2109 121),Z6172,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2892,(R Z7012 u104 104),Z2892,Z2892⟩⟩,⟨⟨Z624,(R Z4000 u8 8),(R (R Z7829 u44 44) u108 108),Z624⟩,⟨(R u27 Z1364 27),Z5116,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2365,Z6568,Z2365,Z2365⟩,⟨(R Z3076 u44 44),(R (R Z7152 u44 44) u108 108),(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨Z748,Z4312,Z748,Z748⟩,⟨(R u30 Z1516 30),Z5443,(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨Z2541,Z6664,Z2541,Z2541⟩,⟨Z3270,(R (R Z7355 u44 44) u108 108),Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3540,Z7648,(R (R Z295 u66 66) u69 69)⟩,⟨Z1006,(R Z4713 u56 56),Z1006,Z1006⟩,⟨(R u36 Z1837 36),(R Z5998 u104 104),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2762,Z6907,Z2762,Z2762⟩⟩,⟨⟨(R Z506 u66 66),Z3786,(R (R (R Z7779 u44 44) u99 99) u108 108),(R Z506 u66 66)⟩,⟨Z1201,(R Z4892 u8 8),Z1201,Z1201⟩,⟨Z2162,(R Z6260 u99 99),Z2162,Z2162⟩,⟨(R u57 Z2929 57),Z7031,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z671,Z4064,Z671,Z671⟩,⟨(R u91 Z1390 91),Z5159,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2385,(R Z6589 u99 99),Z2385,Z2385⟩,⟨(R u121 Z3132 121),Z7192,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z771,(R Z4408 u56 56),Z771,Z771⟩,⟨(R u27 Z1565 27),Z5500,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u82 Z2580 82),Z6729,(R u82 Z2580 82),(R u82 Z2580 82)⟩,⟨Z3298,(R Z7373 u104 104),Z3298,Z3298⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3337,Z7428,(R u65 Z27 65)⟩,⟨Z806,(R Z4500 u56 56),Z806,Z806⟩,⟨(R u30 Z1621 30),(R Z5689 u56 56),(R u30 Z1621 30),(R u30 Z1621 30)⟩,⟨(R Z2645 u99 99),(R Z6839 u99 99),(R Z2645 u99 99),(R Z2645 u99 99)⟩⟩,⟨⟨Z380,Z3599,Z7673,Z380⟩,⟨(R u85 Z1077 85),(R Z4762 u8 8),(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u101 Z1939 101),(R Z6068 u99 99),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2821,(R Z6938 u104 104),Z2821,Z2821⟩⟩,⟨⟨(R u91 Z558 91),Z3859,(R (R (R Z7801 u44 44) u104 104) u108 108),(R u91 Z558 91)⟩,⟨Z1241,Z5062,Z1241,Z1241⟩,⟨(R u37 Z2291 37),Z6325,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 Z2951 57),Z7108,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u30 Z691 30),Z4180,(R u30 Z691 30),(R u30 Z691 30)⟩,⟨(R u91 Z1426 91),(R Z5188 u56 56),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2432,(R Z6614 u104 104),Z2432,Z2432⟩,⟨Z3201,(R Z7263 u99 99),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3412,(R Z7458 u99 99),(R u65 Z117 65)⟩,⟨Z823,Z4604,Z823,Z823⟩,⟨Z1659,(R Z5833 u56 56),Z1659,Z1659⟩,⟨Z2678,(R Z6857 u104 104),Z2678,Z2678⟩⟩,⟨⟨(R u1 Z411 1),Z3690,(R Z7744 u104 104),(R u1 Z411 1)⟩,⟨(R u85 Z1131 85),(R Z4796 u8 8),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u101 Z1999 101),Z6124,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2847,Z6999,Z2847,Z2847⟩⟩,⟨⟨Z602,Z3888,(R Z7817 u104 104),Z602⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5086,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2342,(R (R Z6543 u44 44) u108 108),Z2342,Z2342⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7140 u99 99),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R Z723 u94 94),Z4252,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u30 Z1504 30),(R Z5308 u56 56),(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨Z2464,(R (R Z6634 u44 44) u108 108),Z2464,Z2464⟩,⟨Z3246,Z7297,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3469,Z7474,(R u37 (R u1 Z201 1) 37)⟩,⟨(R u27 Z941 27),Z4668,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u36 Z1773 36),Z5958,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u37 Z2708 37),Z6889,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z482,Z3750,Z7764,Z482⟩,⟨(R u85 Z1177 85),(R (R Z4855 u8 8) u56 56),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z2134,(R Z6202 u104 104),Z2134,Z2134⟩,⟨Z2900,(R (R Z7016 u44 44) u108 108),Z2900,Z2900⟩⟩,⟨⟨Z643,(R Z4020 u8 8),Z7836,Z643⟩,⟨(R u27 Z1377 27),Z5131,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2370,(R (R Z6572 u99 99) u104 104),Z2370,Z2370⟩,⟨Z3096,(R (R Z7156 u44 44) u108 108),Z3096,Z3096⟩⟩,⟨⟨Z753,Z4336,Z753,Z753⟩,⟨(R u30 Z1520 30),Z5462,(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨Z2562,Z6680,Z2562,Z2562⟩,⟨Z3277,Z7361,Z3277,Z3277⟩⟩⟩,⟨⟨⟨Z300,Z3550,(R (R (R Z7653 u44 44) u99 99) u108 108),Z300⟩,⟨(R Z1013 u18 18),Z4724,(R Z1013 u18 18),(R Z1013 u18 18)⟩,⟨(R u37 Z1885 37),Z6006,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R (R Z2777 u38 38) u56 56),Z6913,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨(R Z510 u66 66),Z3810,(R Z7783 u99 99),(R Z510 u66 66)⟩,⟨Z1212,(R (R Z4899 u8 8) u56 56),Z1212,Z1212⟩,⟨(R Z2166 u108 108),Z6270,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u121 Z2933 121),(R Z7045 u104 104),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z675,Z4088,Z675,Z675⟩,⟨Z1394,Z5164,Z1394,Z1394⟩,⟨Z2390,(R Z6594 u99 99),Z2390,Z2390⟩,⟨(R u121 Z3143 121),Z7196,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z775,Z4428,Z775,Z775⟩,⟨(R u27 Z1572 27),Z5535,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2584,(R Z6756 u104 104),Z2584,Z2584⟩,⟨Z3302,(R (R Z7377 u44 44) u108 108),Z3302,Z3302⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3353,(R Z7445 u104 104),(R u1 Z37 1)⟩,⟨Z811,Z4520,Z811,Z811⟩,⟨Z1640,(R Z5734 u56 56),Z1640,Z1640⟩,⟨(R u36 Z2650 36),Z6843,(R u36 Z2650 36),(R u36 Z2650 36)⟩⟩,⟨⟨Z385,Z3619,Z7683,Z385⟩,⟨(R u85 (R (R Z1093 u69 69) u81 81) 85),(R Z4767 u8 8),(R u85 (R (R Z1093 u69 69) u81 81) 85),(R u85 (R (R Z1093 u69 69) u81 81) 85)⟩,⟨Z1958,(R (R Z6074 u44 44) u108 108),Z1958,Z1958⟩,⟨(R Z2829 u56 56),(R Z6973 u99 99),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨Z570,Z3863,(R Z7805 u104 104),Z570⟩,⟨Z1245,Z5067,Z1245,Z1245⟩,⟨(R u101 Z2307 101),Z6454,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 Z2956 57),Z7113,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z702,Z4196,Z702,Z702⟩,⟨(R u91 Z1430 91),Z5192,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2437,(R Z6619 u104 104),Z2437,Z2437⟩,⟨(R Z3208 u94 94),(R Z7267 u104 104),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩⟩,⟨⟨⟨Z141,Z3432,(R Z7462 u104 104),Z141⟩,⟨Z828,Z4620,Z828,Z828⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5850,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2686,(R Z6861 u104 104),Z2686,Z2686⟩⟩,⟨⟨(R u65 Z437 65),Z3703,(R (R Z7748 u44 44) u108 108),(R u65 Z437 65)⟩,⟨(R u82 Z1140 82),(R (R Z4809 u8 8) u56 56),(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R Z6138 u104 104),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨Z2855,(R Z7004 u99 99),Z2855,Z2855⟩⟩,⟨⟨Z612,Z3946,(R (R Z7821 u44 44) u108 108),Z612⟩,⟨Z1307,Z5093,Z1307,Z1307⟩,⟨(R Z2351 u38 38),Z6550,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7144 u99 99),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z729,Z4280,Z729,Z729⟩,⟨(R u30 Z1508 30),Z5366,(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨(R (R Z2482 u104 104) u108 108),(R (R Z6640 u44 44) u108 108),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3259,Z7301,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),Z3473,Z7478,(R (R Z269 u8 8) u38 38)⟩,⟨(R u91 Z971 91),Z4684,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u36 Z1821 36),Z5970,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u101 (R u85 Z2736 85) 101),(R (R Z6894 u44 44) u108 108),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨Z488,Z3762,(R (R Z7771 u99 99) u104 104),Z488⟩,⟨(R u85 Z1186 85),(R Z4876 u8 8),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R Z2140 u44 44),Z6210,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R Z2909 u104 104),(R (R Z7021 u44 44) u108 108),(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨Z650,(R (R Z4033 u8 8) u56 56),Z7845,Z650⟩,⟨(R u91 Z1381 91),Z5137,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2376,(R (R (R Z6576 u44 44) u99 99) u108 108),Z2376,Z2376⟩,⟨(R Z3102 u108 108),Z7162,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z758,Z4360,Z758,Z758⟩,⟨(R u30 Z1525 30),Z5481,(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R Z2567 u18 18),Z6719,(R Z2567 u18 18),(R Z2567 u18 18)⟩,⟨(R Z3288 u56 56),(R Z7365 u99 99),(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩⟩,⟨⟨⟨(R Z323 u8 8),Z3566,(R Z7658 u99 99),(R Z323 u8 8)⟩,⟨(R u82 Z1018 82),(R Z4734 u8 8),(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R u101 Z1891 101),Z6018,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2790,Z6920,Z2790,Z2790⟩⟩,⟨⟨(R u27 Z522 27),Z3816,(R Z7787 u99 99),(R u27 Z522 27)⟩,⟨(R (R Z1226 u8 8) u56 56),Z4910,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨Z2170,Z6284,Z2170,Z2170⟩,⟨(R u121 Z2939 121),Z7056,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u30 Z679 30),Z4116,(R u30 Z679 30),(R u30 Z679 30)⟩,⟨(R u27 Z1398 27),Z5172,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2401,(R Z6600 u99 99),Z2401,Z2401⟩,⟨Z3158,(R Z7248 u99 99),Z3158,Z3158⟩⟩,⟨⟨Z783,Z4448,Z783,Z783⟩,⟨(R u91 Z1586 91),Z5599,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2588,(R Z6771 u104 104),Z2588,Z2588⟩,⟨Z3306,(R (R Z7382 u44 44) u108 108),Z3306,Z3306⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3311,Z7387,(R u1 Z7 1)⟩,⟨(R Z798 u8 8),Z4468,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u91 Z1597 91),(R Z5634 u56 56),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2619,(R (R Z6786 u44 44) u108 108),Z2619,Z2619⟩⟩,⟨⟨Z334,Z3577,(R Z7664 u104 104),Z334⟩,⟨(R u82 Z1028 82),(R Z4749 u8 8),(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨(R u101 Z1898 101),Z6034,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2801,Z6927,Z2801,Z2801⟩⟩,⟨⟨(R u91 Z544 91),Z3824,(R Z7794 u99 99),(R u91 Z544 91)⟩,⟨Z1233,Z4980,Z1233,Z1233⟩,⟨(R Z2219 u108 108),(R Z6314 u99 99),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2944 121),Z7062,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z684,Z4148,Z684,Z684⟩,⟨(R u27 Z1403 27),(R Z5179 u56 56),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2420,(R Z6605 u104 104),Z2420,Z2420⟩,⟨Z3179,Z7253,Z3179,Z3179⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3378,Z7450,(R u1 Z89 1)⟩,⟨Z816,(R Z4540 u56 56),Z816,Z816⟩,⟨Z1652,(R Z5747 u56 56),Z1652,Z1652⟩,⟨(R u36 Z2661 36),(R Z6850 u99 99),(R u36 Z2661 36),(R u36 Z2661 36)⟩⟩,⟨⟨Z396,Z3642,(R Z7737 u99 99),Z396⟩,⟨Z1111,(R Z4777 u8 8),Z1111,Z1111⟩,⟨(R u37 Z1969 37),Z6084,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2837,Z6979,Z2837,Z2837⟩⟩,⟨⟨(R Z588 u44 44),Z3875,(R Z7810 u104 104),(R Z588 u44 44)⟩,⟨Z1251,Z5073,Z1251,Z1251⟩,⟨(R u101 Z2317 101),Z6474,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z2977 121),(R (R Z7130 u44 44) u108 108),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z712,Z4224,Z712,Z712⟩,⟨(R u85 Z1487 85),Z5221,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2445,(R Z6624 u104 104),Z2445,Z2445⟩,⟨Z3233,(R (R Z7272 u44 44) u108 108),Z3233,Z3233⟩⟩⟩,⟨⟨⟨Z175,Z3439,(R Z7467 u104 104),Z175⟩,⟨(R u82 Z927 82),Z4644,(R u82 Z927 82),(R u82 Z927 82)⟩,⟨(R u36 Z1728 36),(R Z5858 u56 56),(R u36 Z1728 36),(R u36 Z1728 36)⟩,⟨(R Z2696 u100 100),(R (R Z6867 u44 44) u108 108),(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨Z459,Z3722,(R (R Z7753 u44 44) u108 108),Z459⟩,⟨Z1157,(R Z4837 u8 8),Z1157,Z1157⟩,⟨(R u121 Z2100 121),Z6154,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2887,(R (R (R Z7009 u44 44) u104 104) u108 108),Z2887,Z2887⟩⟩,⟨⟨(R Z617 u108 108),(R Z3988 u8 8),(R (R Z7826 u44 44) u108 108),(R Z617 u108 108)⟩,⟨(R u82 Z1353 82),Z5101,(R u82 Z1353 82),(R u82 Z1353 82)⟩,⟨Z2358,Z6562,Z2358,Z2358⟩,⟨(R Z3073 u44 44),(R Z7149 u104 104),(R Z3073 u44 44),(R Z3073 u44 44)⟩⟩,⟨⟨Z742,(R Z4300 u56 56),Z742,Z742⟩,⟨(R u30 Z1513 30),Z5431,(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨(R u57 Z2490 57),Z6656,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3265,Z7339,Z3265,Z3265⟩⟩⟩,⟨⟨⟨Z288,Z3515,(R (R Z7645 u44 44) u108 108),Z288⟩,⟨Z989,Z4704,Z989,Z989⟩,⟨(R u36 Z1830 36),(R Z5994 u99 99),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u101 (R u85 Z2746 85) 101),Z6901,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨Z498,Z3778,(R (R (R Z7776 u44 44) u99 99) u108 108),Z498⟩,⟨Z1193,(R Z4887 u8 8),Z1193,Z1193⟩,⟨Z2152,Z6254,Z2152,Z2152⟩,⟨(R u57 Z2917 57),Z7027,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z668 u69 69),(R Z4048 u8 8),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1387 91),Z5146,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2381,(R Z6582 u99 99),Z2381,Z2381⟩,⟨(R u57 Z3112 57),(R Z7180 u104 104),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z766,Z4388,Z766,Z766⟩,⟨(R u27 Z1559 27),Z5492,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u82 Z2577 82),Z6725,(R u82 Z2577 82),(R u82 Z2577 82)⟩,⟨Z3295,(R (R (R Z7370 u44 44) u104 104) u108 108),Z3295,Z3295⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3315,Z7424,(R u1 Z16 1)⟩,⟨(R Z803 u8 8),Z4488,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u30 Z1617 30),Z5656,(R u30 Z1617 30),(R u30 Z1617 30)⟩,⟨(R Z2641 u99 99),Z6823,(R Z2641 u99 99),(R Z2641 u99 99)⟩⟩,⟨⟨(R Z349 u69 69),Z3591,(R (R Z7670 u44 44) u108 108),(R Z349 u69 69)⟩,⟨Z1035,(R Z4757 u8 8),Z1035,Z1035⟩,⟨(R u101 Z1936 101),Z6056,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2805,Z6934,Z2805,Z2805⟩⟩,⟨⟨(R u91 Z554 91),Z3840,(R (R (R Z7798 u44 44) u104 104) u108 108),(R u91 Z554 91)⟩,⟨Z1237,Z5058,Z1237,Z1237⟩,⟨(R u37 Z2278 37),(R Z6320 u104 104),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 Z2948 57),(R Z7074 u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u30 Z688 30),Z4168,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u91 Z1423 91),(R Z5183 u56 56),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2429,(R Z6610 u104 104),Z2429,Z2429⟩,⟨Z3195,(R Z7259 u99 99),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3386,(R Z7455 u99 99),(R u1 Z101 1)⟩,⟨Z820,Z4592,Z820,Z820⟩,⟨(R Z1656 u94 94),Z5751,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2674,(R Z6854 u99 99),Z2674,Z2674⟩⟩,⟨⟨(R Z404 u104 104),Z3668,(R (R (R Z7741 u44 44) u104 104) u108 108),(R Z404 u104 104)⟩,⟨(R u85 Z1125 85),(R Z4783 u8 8),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u37 Z1973 37),Z6094,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2841,Z6995,Z2841,Z2841⟩⟩,⟨⟨Z592,Z3883,(R Z7814 u104 104),Z592⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5083,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2332,(R Z6538 u104 104),Z2332,Z2332⟩,⟨(R u121 Z2981 121),(R (R Z7137 u99 99) u104 104),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z720 u94 94),(R Z4240 u56 56),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u30 Z1501 30),(R Z5254 u56 56),(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨Z2455,(R Z6628 u104 104),Z2455,Z2455⟩,⟨Z3239,(R (R Z7277 u44 44) u108 108),Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u100 100),Z3449,(R (R Z7471 u44 44) u108 108),(R (R Z190 u66 66) u100 100)⟩,⟨(R u82 (R (R Z933 u66 66) u81 81) 82),(R Z4659 u56 56),(R u82 (R (R Z933 u66 66) u81 81) 82),(R u82 (R (R Z933 u66 66) u81 81) 82)⟩,⟨(R (R Z1761 u66 66) u100 100),(R Z5871 u56 56),(R (R Z1761 u66 66) u100 100),(R (R Z1761 u66 66) u100 100)⟩,⟨Z2700,Z6878,Z2700,Z2700⟩⟩,⟨⟨Z478,Z3746,Z7759,Z478⟩,⟨(R Z1174 u21 21),(R Z4846 u8 8),(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨Z2112,Z6188,Z2112,Z2112⟩,⟨Z2894,(R Z7013 u104 104),Z2894,Z2894⟩⟩,⟨⟨Z639,(R Z4004 u8 8),(R (R Z7830 u44 44) u108 108),Z639⟩,⟨(R u27 Z1365 27),Z5121,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2366,(R (R Z6569 u99 99) u104 104),Z2366,Z2366⟩,⟨(R Z3077 u44 44),(R (R Z7153 u44 44) u108 108),(R Z3077 u44 44),(R Z3077 u44 44)⟩⟩,⟨⟨Z749,Z4320,Z749,Z749⟩,⟨(R u30 Z1517 30),Z5452,(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨Z2547,Z6666,Z2547,Z2547⟩,⟨Z3271,Z7357,Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3545,Z7649,(R (R Z296 u66 66) u69 69)⟩,⟨Z1008,(R Z4715 u56 56),Z1008,Z1008⟩,⟨(R u37 Z1879 37),(R (R Z6001 u44 44) u108 108),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2771,(R Z6908 u99 99),Z2771,Z2771⟩⟩,⟨⟨(R Z507 u66 66),Z3787,(R (R (R Z7780 u44 44) u99 99) u108 108),(R Z507 u66 66)⟩,⟨Z1202,(R (R Z4894 u8 8) u56 56),Z1202,Z1202⟩,⟨Z2163,(R Z6264 u104 104),Z2163,Z2163⟩,⟨(R u121 Z2930 121),Z7032,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z672,Z4072,Z672,Z672⟩,⟨(R u91 Z1391 91),(R Z5161 u56 56),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2386,(R Z6590 u99 99),Z2386,Z2386⟩,⟨(R u121 Z3136 121),(R Z7193 u99 99),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z772,Z4412,Z772,Z772⟩,⟨(R u27 Z1566 27),(R Z5503 u56 56),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2581,Z6736,Z2581,Z2581⟩,⟨Z3299,(R Z7374 u104 104),Z3299,Z3299⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3339,Z7429,(R u65 Z32 65)⟩,⟨Z808,Z4504,Z808,Z808⟩,⟨(R u30 Z1622 30),Z5691,(R u30 Z1622 30),(R u30 Z1622 30)⟩,⟨(R Z2646 u99 99),(R Z6840 u104 104),(R Z2646 u99 99),(R Z2646 u99 99)⟩⟩,⟨⟨Z381,Z3602,Z7674,Z381⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),(R (R Z4764 u8 8) u56 56),(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R u101 Z1940 101),(R Z6070 u104 104),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2823,(R (R Z6939 u44 44) u108 108),Z2823,Z2823⟩⟩,⟨⟨Z560,Z3860,(R (R (R Z7802 u44 44) u104 104) u108 108),Z560⟩,⟨Z1242,Z5064,Z1242,Z1242⟩,⟨(R u37 Z2294 37),Z6328,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u57 Z2952 57),(R Z7109 u99 99),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z698,Z4184,Z698,Z698⟩,⟨(R u91 Z1427 91),(R Z5189 u56 56),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2433,(R Z6616 u104 104),Z2433,Z2433⟩,⟨Z3205,(R Z7264 u99 99),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3413,(R Z7459 u99 99),(R u65 Z125 65)⟩,⟨Z825,(R Z4608 u56 56),Z825,Z825⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5847 u56 56),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2680,(R Z6858 u104 104),Z2680,Z2680⟩⟩,⟨⟨(R u1 Z415 1),Z3692,(R Z7745 u104 104),(R u1 Z415 1)⟩,⟨(R u82 Z1133 82),(R Z4797 u8 8),(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨(R u101 Z2000 101),Z6130,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2850,(R (R Z7001 u99 99) u104 104),Z2850,Z2850⟩⟩,⟨⟨Z603,Z3891,(R (R Z7818 u44 44) u108 108),Z603⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5089,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2345,(R (R Z6544 u44 44) u108 108),Z2345,Z2345⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7141 u99 99),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z724,Z4264,Z724,Z724⟩,⟨(R u30 Z1505 30),Z5320,(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨Z2465,(R (R Z6636 u44 44) u108 108),Z2465,Z2465⟩,⟨Z3247,(R Z7298 u99 99),Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3470,Z7475,(R u37 (R u1 Z207 1) 37)⟩,⟨(R u27 Z945 27),Z4672,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1782,Z5962,Z1782,Z1782⟩,⟨(R u101 Z2729 101),Z6891,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z484,Z3756,Z7765,Z484⟩,⟨(R u85 Z1178 85),(R Z4857 u8 8),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨Z2135,(R Z6204 u104 104),Z2135,Z2135⟩,⟨Z2903,(R (R Z7018 u44 44) u108 108),Z2903,Z2903⟩⟩,⟨⟨Z644,(R Z4024 u8 8),Z7837,Z644⟩,⟨(R u91 Z1378 91),Z5132,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2371,(R (R (R Z6573 u44 44) u99 99) u108 108),Z2371,Z2371⟩,⟨(R Z3099 u108 108),(R (R Z7157 u44 44) u108 108),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z754,Z4344,Z754,Z754⟩,⟨(R u30 Z1521 30),Z5474,(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨(R Z2563 u18 18),Z6692,(R Z2563 u18 18),(R Z2563 u18 18)⟩,⟨Z3280,(R (R Z7362 u99 99) u104 104),Z3280,Z3280⟩⟩⟩,⟨⟨⟨Z317,Z3551,(R Z7654 u99 99),Z317⟩,⟨Z1014,Z4728,Z1014,Z1014⟩,⟨(R (R u37 Z1888 37) u38 38),Z6010,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R Z2778 u38 38),Z6914,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R Z511 u66 66),Z3811,(R Z7784 u99 99),(R Z511 u66 66)⟩,⟨(R Z1222 u8 8),(R (R Z4900 u8 8) u56 56),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R Z2167 u108 108),Z6272,(R Z2167 u108 108),(R Z2167 u108 108)⟩,⟨(R u121 Z2934 121),(R (R Z7046 u44 44) u108 108),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z676,Z4096,Z676,Z676⟩,⟨(R u27 Z1395 27),Z5165,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2392,(R Z6596 u99 99),Z2392,Z2392⟩,⟨(R u121 Z3144 121),Z7228,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z776,Z4436,Z776,Z776⟩,⟨(R u91 Z1580 91),Z5587,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u82 Z2585 82),(R (R Z6757 u44 44) u108 108),(R u82 Z2585 82),(R u82 Z2585 82)⟩,⟨Z3303,(R (R Z7378 u44 44) u108 108),Z3303,Z3303⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3372,(R (R Z7446 u44 44) u108 108),(R u1 Z40 1)⟩,⟨Z812,Z4524,Z812,Z812⟩,⟨Z1641,Z5735,Z1641,Z1641⟩,⟨Z2651,Z6844,Z2651,Z2651⟩⟩,⟨⟨Z387,Z3620,(R (R Z7733 u99 99) u104 104),Z387⟩,⟨(R u85 (R (R Z1094 u69 69) u81 81) 85),(R Z4771 u8 8),(R u85 (R (R Z1094 u69 69) u81 81) 85),(R u85 (R (R Z1094 u69 69) u81 81) 85)⟩,⟨(R u37 Z1959 37),(R (R Z6076 u44 44) u108 108),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R Z2830 u56 56),(R Z6974 u104 104),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨Z576,Z3864,(R Z7806 u104 104),Z576⟩,⟨Z1246,(R Z5069 u56 56),Z1246,Z1246⟩,⟨(R u101 Z2310 101),(R Z6458 u99 99),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2973 121),Z7114,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z704,Z4200,Z704,Z704⟩,⟨Z1447,(R Z5204 u56 56),Z1447,Z1447⟩,⟨Z2438,(R Z6620 u104 104),Z2438,Z2438⟩,⟨(R Z3209 u94 94),(R Z7268 u104 104),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3433,(R Z7463 u104 104),(R u36 Z161 36)⟩,⟨Z829,Z4624,Z829,Z829⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5851,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2688,(R Z6862 u104 104),Z2688,Z2688⟩⟩,⟨⟨(R u65 Z441 65),Z3708,(R (R Z7749 u44 44) u108 108),(R u65 Z441 65)⟩,⟨Z1148,(R Z4810 u8 8),Z1148,Z1148⟩,⟨(R u57 Z2067 57),(R Z6140 u104 104),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2856,(R Z7005 u99 99),Z2856,Z2856⟩⟩,⟨⟨(R Z613 u108 108),Z3950,(R (R Z7822 u44 44) u108 108),(R Z613 u108 108)⟩,⟨(R u30 Z1319 30),Z5094,(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨(R Z2353 u38 38),Z6552,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R (R Z7145 u44 44) u104 104) u108 108),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z732,Z4284,Z732,Z732⟩,⟨(R u30 Z1509 30),(R Z5404 u56 56),(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨(R (R Z2483 u104 104) u108 108),(R (R Z6642 u44 44) u108 108),(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,⟨Z3260,Z7303,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z3475,Z7482,(R (R Z270 u8 8) u38 38)⟩,⟨(R u91 Z979 91),Z4688,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u36 Z1822 36),Z5982,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u101 Z2738 101),Z6895,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z489,Z3763,(R (R Z7772 u99 99) u104 104),Z489⟩,⟨(R u85 Z1187 85),(R (R Z4879 u8 8) u56 56),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R Z2141 u44 44),Z6214,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R Z2910 u104 104),Z7022,(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨Z656,(R (R Z4035 u8 8) u56 56),Z7849,Z656⟩,⟨(R u91 Z1382 91),Z5139,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2377,(R Z6577 u99 99),Z2377,Z2377⟩,⟨(R Z3103 u108 108),Z7167,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z759,Z4364,Z759,Z759⟩,⟨(R u30 Z1526 30),(R Z5484 u56 56),(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨Z2568,Z6721,Z2568,Z2568⟩,⟨Z3291,(R Z7366 u99 99),Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R Z324 u8 8),Z3568,(R (R (R Z7660 u44 44) u104 104) u108 108),(R Z324 u8 8)⟩,⟨(R u82 Z1019 82),(R Z4736 u8 8),(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨(R u101 Z1892 101),Z6022,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2792,Z6922,Z2792,Z2792⟩⟩,⟨⟨(R u27 Z524 27),Z3817,(R Z7788 u99 99),(R u27 Z524 27)⟩,⟨(R (R Z1227 u8 8) u56 56),Z4914,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R Z2193 u44 44),Z6304,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2940 121),Z7058,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z680,Z4124,Z680,Z680⟩,⟨(R u27 Z1399 27),(R Z5174 u56 56),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2406,(R (R (R Z6601 u44 44) u104 104) u108 108),Z2406,Z2406⟩,⟨Z3172,(R Z7249 u104 104),Z3172,Z3172⟩⟩,⟨⟨Z784,Z4452,Z784,Z784⟩,⟨(R u91 Z1590 91),Z5601,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2594,Z6774,Z2594,Z2594⟩,⟨Z3307,Z7383,Z3307,Z3307⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38605 ok38605)
