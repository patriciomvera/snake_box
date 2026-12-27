import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s32649 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293515) (lf 140750776959046) (lf 57349)) (node (lf 98967590576290) (lf 8264852999531353325596) (lf 98967590576290) (lf 98967590576290)) (node (lf 15906480269) (lf 135800424005664) (lf 15906480269) (lf 15906480269)) (node (lf 110016824868412175078228012) (lf 9530114062) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 927837190347636870) (lf 3391869) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 855780697969049742) (lf 7822257243650597011486) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 6510256201) (lf 135804450734148) (lf 6510256201) (lf 6510256201)) (node (lf 7852564533) (lf 122055723565076) (lf 7852564533) (lf 7852564533))) (node (node (lf 10805780629) (lf 116561319460904) (lf 10805780629) (lf 10805780629)) (node (lf 16711622837) (lf 9371972905825460846638) (lf 16711622837) (lf 16711622837)) (node (lf 69825364451415) (lf 9445399575458545303564) (lf 69825364451415) (lf 69825364451415)) (node (lf 115457138711704186634747966) (lf 738678304382681120) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 122606352326811) (lf 1026926277485690944) (lf 122606352326811) (lf 122606352326811)) (node (lf 97926681115941660810297348) (lf 806222408020246540) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 130307497681061) (lf 8191246158425383026700) (lf 130307497681061) (lf 130307497681061)) (node (lf 3195163) (lf 130852890460196) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1597579) (lf 3244381) (lf 140753058660456) (lf 1597579)) (node (lf 10920724719606218145828) (lf 8264916049926136627228) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 16040845519) (lf 990890335318802468) (lf 16040845519) (lf 16040845519)) (node (lf 16040943847) (lf 8191246159524894654478) (lf 16040943847) (lf 16040943847))) (node (node (lf 1543675923) (lf 954870333587488792) (lf 1543675923) (lf 1543675923)) (node (lf 12953460911) (lf 1035923578652311592) (lf 12953460911) (lf 12953460911)) (node (lf 6241869907) (lf 127555362160720) (lf 6241869907) (lf 6241869907)) (node (lf 974951) (lf 8191345242015231868948) (lf 974951) (lf 974951))) (node (node (lf 8043492070650799079562) (lf 954870334929666092) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4228341807) (lf 9150611983537613340730) (lf 4228341807) (lf 4228341807)) (node (lf 9371950412022486253726) (lf 87970325725196) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 70926889590881) (lf 8781442900588476366880) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 8191210140077751713934) (lf 1026937272601968724) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 44535120453701) (lf 1112497969007476748) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407277777063) (lf 8781650055176219508748) (lf 131407277777063) (lf 131407277777063)) (node (lf 3457321) (lf 8191345250811324891172) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1368199) (lf 3457383) (lf 1044957166320730180) (lf 1368199)) (node (lf 3020201997) (lf 7822284264148849655836) (lf 3020201997) (lf 3020201997)) (node (lf 6241820693) (lf 990890336124108848) (lf 6241820693) (lf 6241820693)) (node (lf 17248919729) (lf 8191048004439824875540) (lf 17248919729) (lf 17248919729))) (node (node (lf 86321931657363) (lf 954848892238331932) (lf 86321931657363) (lf 86321931657363)) (node (lf 1098979476296319140) (lf 1117010363385823272) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1810525) (lf 1112519964743286878) (lf 1810525) (lf 1810525)) (node (lf 2056315) (lf 738675006653104154) (lf 2056315) (lf 2056315))) (node (node (lf 10478164982626875818004) (lf 1026927929101942830) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1581121) (lf 9298194951023394340936) (lf 1581121) (lf 1581121)) (node (lf 70925010313249) (lf 8560027917512914272268) (lf 70925010313249) (lf 70925010313249)) (node (lf 17249050849) (lf 1071944679626932256) (lf 17249050849) (lf 17249050849))) (node (node (lf 106113677910173) (lf 1026943873429831776) (lf 106113677910173) (lf 106113677910173)) (node (lf 745551) (lf 98415820800014) (lf 745551) (lf 745551)) (node (lf 66527500738601) (lf 8191020979543525720078) (lf 66527500738601) (lf 66527500738601)) (node (lf 3359031) (lf 96762392510512) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1155085) (lf 3482023) (lf 1153042459476590672) (lf 1155085)) (node (lf 1433647) (lf 9150593952646429409308) (lf 1433647) (lf 1433647)) (node (lf 122609976533143) (lf 16577691740) (lf 122609976533143) (lf 122609976533143)) (node (lf 2056419) (lf 8117306064141126238228) (lf 2056419) (lf 2056419))) (node (node (lf 5838725143) (lf 954870333990141982) (lf 5838725143) (lf 5838725143)) (node (lf 1368215) (lf 8412724198492798189612) (lf 1368215) (lf 1368215)) (node (lf 139103322218709) (lf 8707502790911056789516) (lf 139103322218709) (lf 139103322218709)) (node (lf 14020102025499227619436) (lf 129752707727386) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 990879889489035404) (lf 1144021519816441908) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1153027620231119008) (lf 9298167937122211463254) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15772459235) (lf 120955675049996) (lf 15772459235) (lf 15772459235)) (node (lf 3178765) (lf 8707908125872637149216) (lf 3178765) (lf 3178765))) (node (node (lf 811043) (lf 1144040762276560998) (lf 811043) (lf 811043)) (node (lf 1794187) (lf 12013748250) (lf 1794187) (lf 1794187)) (node (lf 8255299691) (lf 738668408778031118) (lf 8255299691) (lf 8255299691)) (node (lf 3547567) (lf 8707908134668730171440) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 155655) (lf 3244369) (lf 15838576720) (lf 155655)) (node (lf 125356406571173) (lf 783712100156768284) (lf 125356406571173) (lf 125356406571173)) (node (lf 6376005711) (lf 1112510064977739808) (lf 6376005711) (lf 6376005711)) (node (lf 139104127639725) (lf 129751902421006) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 3288457229) (lf 3359103) (lf 3288457229) (lf 3288457229)) (node (lf 1071961176664227982) (lf 9298113863140357341214) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8120868889) (lf 135805524607044) (lf 8120868889) (lf 8120868889)) (node (lf 16712114389) (lf 891794094777991188) (lf 16712114389) (lf 16712114389))) (node (node (lf 828750302635278484) (lf 125353654517800) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1116998273120764056) (lf 9371846811632964010042) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 105785658228184424664121374) (lf 84671790792716) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 140204578824415) (lf 8191093047033168429088) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 122606352326799) (lf 1135014321366990912) (lf 122606352326799) (lf 122606352326799)) (node (lf 56630687948871) (lf 1112477078286237708) (lf 56630687948871) (lf 56630687948871)) (node (lf 134706081079461) (lf 990868890010124300) (lf 134706081079461) (lf 134706081079461)) (node (lf 3326235) (lf 990882084149559332) (lf 3326235) (lf 3326235)))) (node (node (node (lf 873787397950750854) (lf 3211615) (lf 108857020432452) (lf 873787397950750854)) (node (lf 10920940896786848227366) (lf 9371720694350722990108) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 5436465225) (lf 1062947929356861476) (lf 5436465225) (lf 5436465225)) (node (lf 17114718383) (lf 1044913185855504398) (lf 17114718383) (lf 17114718383))) (node (node (lf 14161191059) (lf 1035935126880305176) (lf 14161191059) (lf 14161191059)) (node (lf 483379) (lf 1035930175722176552) (lf 483379) (lf 483379)) (node (lf 8255168603) (lf 135805658841168) (lf 8255168603) (lf 8255168603)) (node (lf 2023655) (lf 8707908119275567382548) (lf 2023655) (lf 2023655))) (node (node (lf 1286173) (lf 1026927928967725100) (lf 1286173) (lf 1286173)) (node (lf 8523341871) (lf 9298113881832055013440) (lf 8523341871) (lf 8523341871)) (node (lf 70925010329693) (lf 8191075021639542636556) (lf 70925010329693) (lf 70925010329693)) (node (lf 14167680482238421467232) (lf 120957017227296) (lf 14167680482238421467232) (lf 14167680482238421467232))) (node (node (lf 35736342749213) (lf 1117009268907638868) (lf 35736342749213) (lf 35736342749213)) (node (lf 57729796874311) (lf 1112511163147206668) (lf 57729796874311) (lf 57729796874311)) (node (lf 9076870068535266394310) (lf 9445777877827245113356) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3244331) (lf 8707863092075386617892) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13355835527) (lf 3195245) (lf 999907975236288582) (lf 13355835527)) (node (lf 59926672416805) (lf 8412616103305648078876) (lf 59926672416805) (lf 59926672416805)) (node (lf 121510330785941) (lf 1044933531652653104) (lf 121510330785941) (lf 121510330785941)) (node (lf 140753462198448) (lf 87970862596116) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 117108525703317) (lf 1008913529384468508) (lf 117108525703317) (lf 117108525703317)) (node (lf 93696104730989123072213014) (lf 1135030259721961512) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 51133398294557) (lf 5460875833932270125068) (lf 51133398294557) (lf 51133398294557)) (node (lf 8523833403) (lf 8707601877799440515098) (lf 8523833403) (lf 8523833403))) (node (node (lf 121506840682651) (lf 1135014320159031342) (lf 121506840682651) (lf 121506840682651)) (node (lf 11806492703664705568800) (lf 8412679184486756958292) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 141302345490653) (lf 96766418878476) (lf 141302345490653) (lf 141302345490653)) (node (lf 17249018049) (lf 8707755003485306273824) (lf 17249018049) (lf 17249018049))) (node (node (lf 123708011454623) (lf 1135030260728823904) (lf 123708011454623) (lf 123708011454623)) (node (lf 1695949) (lf 1062947927880466446) (lf 1695949) (lf 1695949)) (node (lf 13282196222757233557544) (lf 6493947546356924235790) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3506487) (lf 1071953475719954480) (lf 3506487) (lf 3506487)))) (node (node (node (lf 112711552966797) (lf 3506547) (lf 1071986461069115472) (lf 112711552966797)) (node (lf 61026184060943) (lf 9150611967044938924060) (lf 61026184060943) (lf 61026184060943)) (node (lf 1108007568553853078) (lf 15839158380) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1859763) (lf 8781388850795878055956) (lf 1859763) (lf 1859763))) (node (node (lf 14429659287) (lf 1035935127282958366) (lf 14429659287) (lf 14429659287)) (node (lf 4362543157) (lf 9150611975841031946284) (lf 4362543157) (lf 4362543157)) (node (lf 9298167940976811344076) (lf 5903624713299868942348) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 141304224719085) (lf 990876586591420442) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 52229017165851) (lf 1008908580441292858) (lf 52229017165851) (lf 52229017165851)) (node (lf 1597507) (lf 9298185957018279116896) (lf 1597507) (lf 1597507)) (node (lf 1876069) (lf 130851279847436) (lf 1876069) (lf 1876069)) (node (lf 3293453) (lf 7305703376888051138596) (lf 3293453) (lf 3293453))) (node (node (lf 1351717) (lf 8264843990133075312664) (lf 1351717) (lf 1351717)) (node (lf 5436448837) (lf 990890334647713818) (lf 5436448837) (lf 5436448837)) (node (lf 15906726115) (lf 8707601871202370748430) (lf 15906726115) (lf 15906726115)) (node (lf 3260741) (lf 14764703812) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 548883) (lf 3408215) (lf 127558113624156) (lf 548883)) (node (lf 6912598055) (lf 1026906483658653724) (lf 6912598055) (lf 6912598055)) (node (lf 7449731143) (lf 1062947929088426016) (lf 7449731143) (lf 7449731143)) (node (lf 16980484269) (lf 78070694838286) (lf 16980484269) (lf 16980484269))) (node (node (lf 5436219407) (lf 3309953) (lf 5436219407) (lf 5436219407)) (node (lf 35737416622121) (lf 9372062969021915398174) (lf 35737416622121) (lf 35737416622121)) (node (lf 8120770585) (lf 108863664291910) (lf 8120770585) (lf 8120770585)) (node (lf 16980549813) (lf 1044916484390289428) (lf 16980549813) (lf 16980549813))) (node (node (lf 50031738707987) (lf 136352529055784) (lf 50031738707987) (lf 50031738707987)) (node (lf 137451705688242) (lf 9371900854828492554298) (lf 137451705688242) (lf 137451705688242)) (node (lf 140202833862815) (lf 8117261023746805940236) (lf 140202833862815) (lf 140202833862815)) (node (lf 9445881518900173848766) (lf 9445471644047699640352) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 122606218076303) (lf 1026930679290298440) (lf 122606218076303) (lf 122606218076303)) (node (lf 98531217821735768159698950) (lf 1112485874379390988) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1099008066820260004) (lf 1071933684510752780) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3490079) (lf 891802891542118436) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2483200005) (lf 3514795) (lf 120952453726276) (lf 2483200005)) (node (lf 1342130966160048162) (lf 8412499009715336232988) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 6107603027) (lf 1153057305299779620) (lf 6107603027) (lf 6107603027)) (node (lf 16040960233) (lf 9445723835731228196878) (lf 16040960233) (lf 16040960233))) (node (node (lf 1220629) (lf 711654507528044572) (lf 1220629) (lf 1220629)) (node (lf 1466515) (lf 1135017065582231592) (lf 1466515) (lf 1466515)) (node (lf 14832853203) (lf 1044956071842349148) (lf 14832853203) (lf 14832853203)) (node (lf 8658034793) (lf 6493974574551758274586) (lf 8658034793) (lf 8658034793))) (node (node (lf 15944730714125) (lf 1135014320024813612) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953575583) (lf 9371954901322555981888) (lf 12953575583) (lf 12953575583)) (node (lf 6510338081) (lf 9445453618654073847820) (lf 6510338081) (lf 6510338081)) (node (lf 141304359002305) (lf 130852622024736) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 6509830175) (lf 1026938372113596502) (lf 6509830175) (lf 6509830175)) (node (lf 7047028805) (lf 1112519959240359948) (lf 7047028805) (lf 7047028805)) (node (lf 1908841) (lf 5682263785514463297550) (lf 1908841) (lf 1908841)) (node (lf 3359023) (lf 108863462883376) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1245318) (lf 3342701) (lf 8560280150977884684358) (lf 1245318)) (node (lf 130304007577765) (lf 8412670146501176623132) (lf 130304007577765) (lf 130304007577765)) (node (lf 134154714497172) (lf 974916) (lf 134154714497172) (lf 134154714497172)) (node (lf 111830139851395718072385586) (lf 8191075026037589147668) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 954848893111279762) (lf 1116999920441557020) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 1515671) (lf 8264979109117012951084) (lf 1515671) (lf 1515671)) (node (lf 68725987057693) (lf 6493893502061884063756) (lf 68725987057693) (lf 68725987057693)) (node (lf 17114816699) (lf 8117360110635189665818) (lf 17114816699) (lf 17114816699))) (node (node (lf 88521223348365) (lf 900827139937992756) (lf 88521223348365) (lf 88521223348365)) (node (lf 141300197744817) (lf 9150593983432754987092) (lf 141300197744817) (lf 141300197744817)) (node (lf 140752589668572) (lf 8117360102938608271372) (lf 140752589668572) (lf 140752589668572)) (node (lf 3195139) (lf 1062937480238071840) (lf 3195139) (lf 3195139))) (node (node (lf 123708011454617) (lf 1117018061242564708) (lf 123708011454617) (lf 123708011454617)) (node (lf 1679499) (lf 12013699092) (lf 1679499) (lf 1679499)) (node (lf 16712016101) (lf 6493974567954688507918) (lf 16712016101) (lf 16712016101)) (node (lf 3506491) (lf 8781541988576371720240) (lf 3506491) (lf 3506491)))) (node (node (node (lf 918828892453707914) (lf 3408249) (lf 8707908158857985982556) (lf 918828892453707914)) (node (lf 91277957943850287122137102) (lf 9372062967922403770396) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8120885333) (lf 17181335680) (lf 8120885333) (lf 8120885333)) (node (lf 8389599349) (lf 8117360107336654782484) (lf 8389599349) (lf 8389599349))) (node (node (lf 14429708439) (lf 1144021518340046878) (lf 14429708439) (lf 14429708439)) (node (lf 4362543145) (lf 8264979110216524578862) (lf 4362543145) (lf 4362543145)) (node (lf 9298154428528259072156) (lf 666609715228344332) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 9445872513900345131228) (lf 8191345245313766752282) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 52228882915343) (lf 1116994971498381370) (lf 52228882915343) (lf 52228882915343)) (node (lf 811075) (lf 9372063005305799114848) (lf 811075) (lf 811075)) (node (lf 57731139018789) (lf 990868890010025996) (lf 57731139018789) (lf 57731139018789)) (node (lf 3457297) (lf 8707655926492527198244) (lf 3457297) (lf 3457297))) (node (node (lf 55528894341157) (lf 9150539907251877609496) (lf 55528894341157) (lf 55528894341157)) (node (lf 6241755205) (lf 1062947928685772826) (lf 6241755205) (lf 6241755205)) (node (lf 1941613) (lf 792711605111881742) (lf 1941613) (lf 1941613)) (node (lf 3211591) (lf 15972810820) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1204359) (lf 3277145) (lf 127558247841886) (lf 1204359)) (node (lf 15503581351) (lf 6420241642551826022428) (lf 15503581351) (lf 15503581351)) (node (lf 7449731087) (lf 12013830180) (lf 7449731087) (lf 7449731087)) (node (lf 69826438291503) (lf 1062927584633323534) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 5436219425) (lf 878297595049787416) (lf 5436219425) (lf 5436219425)) (node (lf 3288703017) (lf 1035922479140667432) (lf 3288703017) (lf 3288703017)) (node (lf 12691900407449786056728) (lf 1044943977214443590) (lf 12691900407449786056728) (lf 12691900407449786056728)) (node (lf 9298276040562678857908) (lf 8781541973183208931348) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 102815008792731) (lf 810742500255236140) (lf 102815008792731) (lf 102815008792731)) (node (lf 4362592315) (lf 8486511182484352008250) (lf 4362592315) (lf 4362592315)) (node (lf 8265145767599913156766) (lf 8781343810401557757964) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 70927023841345) (lf 8117360113933724549152) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 8191075032088930599054) (lf 1135017070347386952) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 7896134315035445444742) (lf 98415686483980) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 61029808365639) (lf 8781641047976964751372) (lf 61029808365639) (lf 61029808365639)) (node (lf 3326245) (lf 990882084149657636) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4764852231) (lf 3457381) (lf 130849266335812) (lf 4764852231)) (node (lf 1417261) (lf 7822257242551085383708) (lf 1417261) (lf 1417261)) (node (lf 14698569875) (lf 135801497747504) (lf 14698569875) (lf 14698569875)) (node (lf 16040927409) (lf 6493947549655459119124) (lf 16040927409) (lf 16040927409))) (node (node (lf 46732801187861) (lf 878296495806578716) (lf 46732801187861) (lf 46732801187861)) (node (lf 93091568007182266614972436) (lf 1026937269984591912) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14967070875) (lf 1112519964609069148) (lf 14967070875) (lf 14967070875)) (node (lf 9445854497302812360888) (lf 8781370839695903424538) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 51129505521685) (lf 900827139535339566) (lf 51129505521685) (lf 51129505521685)) (node (lf 17114325179) (lf 9150539933640156676168) (lf 17114325179) (lf 17114325179)) (node (lf 8657838173) (lf 7305649320498383061004) (lf 8657838173) (lf 8657838173)) (node (lf 17249067201) (lf 990879885126303776) (lf 17249067201) (lf 17249067201))) (node (node (lf 4362346521) (lf 1117010368419266646) (lf 4362346521) (lf 4362346521)) (node (lf 647245) (lf 806241099852414990) (lf 647245) (lf 647245)) (node (lf 66527500755017) (lf 81373390077966) (lf 66527500755017) (lf 66527500755017)) (node (lf 3424565) (lf 127555160834096) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1638552) (lf 3260783) (lf 8781650087062056714310) (lf 1638552)) (node (lf 129754184655012) (lf 8265105201110486532124) (lf 129754184655012) (lf 129754184655012)) (node (lf 6376054855) (lf 1466448) (lf 6376054855) (lf 6376054855)) (node (lf 2007251) (lf 6493992585651732906004) (lf 2007251) (lf 2007251))) (node (node (lf 1237015) (lf 878296495940796446) (lf 1237015) (lf 1237015)) (node (lf 1466519) (lf 9371846803936382615596) (lf 1466519) (lf 1466519)) (node (lf 105181121517887267174711324) (lf 639588118269378572) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 70926889607277) (lf 10335420442) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 720662262378037388) (lf 1026927929504596020) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 141300197695649) (lf 9298276022413756923988) (lf 141300197695649) (lf 141300197695649)) (node (lf 140752589652128) (lf 8781442889593360089100) (lf 140752589652128) (lf 140752589652128)) (node (lf 3326211) (lf 8781641058972081029152) (lf 3326211) (lf 3326211))) (node (node (lf 1008911880453079192) (lf 1144039659006836836) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1695883) (lf 1112518860265586708) (lf 1695883) (lf 1695883)) (node (lf 1117020816129425608) (lf 8117288046444081840142) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3408193) (lf 8707854091473201627184) (lf 3408193) (lf 3408193)))) (node (node (node (lf 5301854223) (lf 3539321) (lf 8781713150650979549278) (lf 5301854223)) (node (lf 131404458762415) (lf 7895981169550786134046) (lf 131404458762415) (lf 131404458762415)) (node (lf 6510272537) (lf 5369266227) (lf 6510272537) (lf 6510272537)) (node (lf 8389566565) (lf 9932668948) (lf 8389566565) (lf 8389566565))) (node (node (lf 10330428900450345598996) (lf 107214866432040) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 8120639529) (lf 8265096203806836424750) (lf 8120639529) (lf 8120639529)) (node (lf 69825498701915) (lf 8191020978444014092300) (lf 69825498701915) (lf 69825498701915)) (node (lf 1139548161054703836) (lf 8781713113267584204826) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 86441664369572614550765582) (lf 900827140743299136) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 55531042054213) (lf 9371981942711529554020) (lf 55531042054213) (lf 55531042054213)) (node (lf 107598382910851810972958756) (lf 1071933684510654476) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3293461) (lf 120957285662756) (lf 3293461) (lf 3293461))) (node (node (lf 99517413499043) (lf 711654505716105244) (lf 99517413499043) (lf 99517413499043)) (node (lf 6241755149) (lf 10737836064) (lf 6241755149) (lf 6241755149)) (node (lf 13429788191944845590604) (lf 8707655914397899292686) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3162443) (lf 122059079008326) (lf 3162443) (lf 3162443)))))) (node (node (node (node (node (lf 155653) (lf 3342667) (lf 14764703824) (lf 155653)) (node (lf 125355869642914) (lf 8412426952121298173980) (lf 125355869642914) (lf 125355869642914)) (node (lf 129757137707148) (lf 98417028759584) (lf 129757137707148) (lf 129757137707148)) (node (lf 13429788191944442740780) (lf 120955809267726) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 927837191354310794) (lf 3416479) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 1071961176731410598) (lf 8264979101420431556638) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 8120967253) (lf 122057803939908) (lf 8120967253) (lf 8120967253)) (node (lf 7852433461) (lf 127553281785876) (lf 7852433461) (lf 7852433461))) (node (node (lf 101715631349909) (lf 117660831105064) (lf 101715631349909) (lf 101715631349909)) (node (lf 12953526425) (lf 8412670159695316156468) (lf 12953526425) (lf 12953526425)) (node (lf 69825364418591) (lf 5903651734897633214476) (lf 69825364418591) (lf 69825364418591)) (node (lf 115457138711704186634616894) (lf 7305649331493499338784) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 88521357582479) (lf 1026927930309902400) (lf 88521357582479) (lf 88521357582479)) (node (lf 97926681115943859833552900) (lf 806225706555179020) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 134706081112293) (lf 8560181039900245147660) (lf 134706081112293) (lf 134706081112293)) (node (lf 3244315) (lf 140748495257636) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1335443) (lf 3277149) (lf 130857722298476) (lf 1335443)) (node (lf 89464347826477860678582308) (lf 8486276978811053899804) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 14966972559) (lf 1112510065246175268) (lf 14966972559) (lf 14966972559)) (node (lf 16040943791) (lf 8560181040999756775438) (lf 16040943791) (lf 16040943791))) (node (node (lf 1812111379) (lf 963877532842246168) (lf 1812111379) (lf 1812111379)) (node (lf 12953460909) (lf 954865381221548072) (lf 12953460909) (lf 12953460909)) (node (lf 8255152219) (lf 135805256138832) (lf 8255152219) (lf 8255152219)) (node (lf 974935) (lf 8707854076080038838292) (lf 974935) (lf 974935))) (node (node (lf 8043618172539944263818) (lf 963877534184423468) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 4228341791) (lf 9371972912422530613306) (lf 4228341791) (lf 4228341791)) (node (lf 1843297) (lf 720652910756888588) (lf 1843297) (lf 1843297)) (node (lf 70926889590849) (lf 10737975328) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 1318945) (lf 1026937276360065108) (lf 1318945) (lf 1318945)) (node (lf 4899528773) (lf 98415686582284) (lf 4899528773) (lf 4899528773)) (node (lf 128108608413863) (lf 9445732841830971326476) (lf 128108608413863) (lf 128108608413863)) (node (lf 3522857) (lf 8707854084876131860516) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1630343) (lf 3539303) (lf 1071978764487606340) (lf 1630343)) (node (lf 7315234853) (lf 7822320292945868685340) (lf 7315234853) (lf 7315234853)) (node (lf 5704818709) (lf 1112510066051481648) (lf 5704818709) (lf 5704818709)) (node (lf 17248886961) (lf 8707556838504631844884) (lf 17248886961) (lf 17248886961))) (node (node (lf 99516071190675) (lf 954870333855924252) (lf 99516071190675) (lf 99516071190675)) (node (lf 1098979476296319124) (lf 1026943867054456872) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 53332555817045) (lf 1071986465699643500) (lf 53332555817045) (lf 53332555817045)) (node (lf 8523849851) (lf 8117306067439661121562) (lf 8523849851) (lf 8523849851))) (node (node (lf 10478164982626875817996) (lf 1035935128356700206) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 70922862469153) (lf 9298276015816687157320) (lf 70922862469153) (lf 70922862469153)) (node (lf 8657838161) (lf 8707601870102859120652) (lf 8657838161) (lf 8657838161)) (node (lf 17249050817) (lf 1153009474127560736) (lf 17249050817) (lf 17249050817))) (node (node (lf 123705863954589) (lf 1035951072684589152) (lf 123705863954589) (lf 123705863954589)) (node (lf 876623) (lf 990890333842407438) (lf 876623) (lf 876623)) (node (lf 57731139051561) (lf 8781316789903305113614) (lf 57731139051561) (lf 57731139051561)) (node (lf 3408183) (lf 990888681219326000) (lf 3408183) (lf 3408183)))) (node (node (node (lf 3020136461) (lf 3359091) (lf 1062971565098647632) (lf 3020136461)) (node (lf 3288719375) (lf 9298167905236374257692) (lf 3288719375) (lf 3288719375)) (node (lf 1108007568553951430) (lf 14899634270) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2056403) (lf 8191093040436098662420) (lf 2056403) (lf 2056403))) (node (node (lf 10268893331) (lf 1008913529518686238) (lf 10268893331) (lf 10268893331)) (node (lf 2023591) (lf 9150593961442522431532) (lf 2023591) (lf 2023591)) (node (lf 123709890928797) (lf 8781289767206029213708) (lf 123709890928797) (lf 123709890928797)) (node (lf 14020102025499227619420) (lf 140747824168986) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 1302559) (lf 878307492936286266) (lf 1302559) (lf 1302559)) (node (lf 1153027620231053472) (lf 9371954913417183887446) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 15772475619) (lf 122055186694156) (lf 15772475619) (lf 15772475619)) (node (lf 3195149) (lf 8781713116566119088160) (lf 3195149) (lf 3195149))) (node (node (lf 11208532131) (lf 1135043458626453624) (lf 11208532131) (lf 11208532131)) (node (lf 1925259) (lf 16577151002) (lf 1925259) (lf 1925259)) (node (lf 909419) (lf 7305649321597894688782) (lf 909419) (lf 909419)) (node (lf 3178821) (lf 8781713125362212110384) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 286727) (lf 3260753) (lf 15972810832) (lf 286727)) (node (lf 1368103) (lf 900805692213231644) (lf 1368103) (lf 1368103)) (node (lf 7449747535) (lf 999887084515123232) (lf 7449747535) (lf 7449747535)) (node (lf 16980484325) (lf 130851414065166) (lf 16980484325) (lf 16980484325))) (node (node (lf 5435940877) (lf 3383707) (lf 5435940877) (lf 5435940877)) (node (lf 1450033) (lf 8412724190796216795166) (lf 1450033) (lf 1450033)) (node (lf 8120967241) (lf 130853897093188) (lf 8120967241) (lf 8120967241)) (node (lf 16712114357) (lf 81369229721620) (lf 16712114357) (lf 16712114357))) (node (node (lf 1269787) (lf 125357412614184) (lf 1269787) (lf 1269787)) (node (lf 1531963) (lf 8265096210403906191418) (lf 1531963) (lf 1531963)) (node (lf 105785658228184424395685918) (lf 693631312992616460) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 140203773386943) (lf 8560027928508030550048) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 122608365609119) (lf 1144021520621748288) (lf 122608365609119) (lf 122608365609119)) (node (lf 98531217821735768226848834) (lf 806234502648332300) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1099008067021611234) (lf 999876089399083020) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 3490077) (lf 999889283538518052) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1409392645) (lf 3244383) (lf 999907975236206660) (lf 1409392645)) (node (lf 3959808045) (lf 7084333436405832597532) (lf 3959808045) (lf 3959808045)) (node (lf 6510223433) (lf 1112518861339328548) (lf 6510223433) (lf 6510223433)) (node (lf 131407411994799) (lf 1062927584633421838) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10403111059) (lf 1116999920173121560) (lf 10403111059) (lf 10403111059)) (node (lf 1482931) (lf 1116994970222805032) (lf 1482931) (lf 1482931)) (node (lf 6376087579) (lf 140754065293392) (lf 6376087579) (lf 6376087579)) (node (lf 2023639) (lf 8781695095570539806740) (lf 2023639) (lf 2023639))) (node (node (lf 18143888236565) (lf 1035935128222482476) (lf 18143888236565) (lf 18143888236565)) (node (lf 8523341855) (lf 8265105220901695832128) (lf 8523341855) (lf 8523341855)) (node (lf 53332690051105) (lf 8560009903114404757516) (lf 53332690051105) (lf 53332690051105)) (node (lf 141304359002361) (lf 122056528871456) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 2214846489) (lf 1135023667417153620) (lf 2214846489) (lf 2214846489)) (node (lf 7047028807) (lf 1044933529236733964) (lf 7047028807) (lf 7047028807)) (node (lf 9076870068535266394278) (lf 8781713105571002810380) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3260715) (lf 8781650068370359042084) (lf 3260715) (lf 3260715)))) (node (node (node (lf 13355901063) (lf 3244397) (lf 1044943972181082182) (lf 13355901063)) (node (lf 59926672416781) (lf 8486403079600620503068) (lf 59926672416781) (lf 59926672416781)) (node (lf 134705007206549) (lf 1062947930162167856) (lf 134705007206549) (lf 134705007206549)) (node (lf 140753462165680) (lf 720657308803399700) (lf 140753462165680) (lf 140753462165680))) (node (node (lf 117110136316053) (lf 1026906486276390940) (lf 117110136316053) (lf 117110136316053)) (node (lf 1515699) (lf 1117019159478976552) (lf 1515699) (lf 1515699)) (node (lf 68725718605853) (lf 5682236762817187397644) (lf 68725718605853) (lf 68725718605853)) (node (lf 8255135803) (lf 96767358402586) (lf 8255135803) (lf 8255135803))) (node (node (lf 86322065875085) (lf 1144021519413788718) (lf 86322065875085) (lf 86322065875085)) (node (lf 11806492703664705503264) (lf 9150548947436481200212) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 123710025212065) (lf 792710504794947596) (lf 123710025212065) (lf 123710025212065)) (node (lf 17248821441) (lf 8781541979780278698016) (lf 17248821441) (lf 17248821441))) (node (node (lf 106113677893785) (lf 1135030264486920288) (lf 106113677893785) (lf 106113677893785)) (node (lf 1679555) (lf 806234503185203220) (lf 1679555) (lf 1679555)) (node (lf 15638257893) (lf 84671925010446) (lf 15638257893) (lf 15638257893)) (node (lf 3359035) (lf 891809488611885104) (lf 3359035) (lf 3359035)))) (node (node (node (lf 94568470126730) (lf 3539315) (lf 8707863122861712195676) (lf 94568470126730)) (node (lf 3154436111) (lf 9298185919634883772444) (lf 3154436111) (lf 3154436111)) (node (lf 9076798001593970114710) (lf 16577822828) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1728691) (lf 96766955749396) (lf 1728691) (lf 1728691))) (node (node (lf 10671546515) (lf 1116999920575774750) (lf 10671546515) (lf 10671546515)) (node (lf 3825639465) (lf 9298185928430976794668) (lf 3825639465) (lf 3825639465)) (node (lf 8265136760400524181660) (lf 6051198665889813790732) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 141304224719069) (lf 999883785980379162) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 52229017165847) (lf 1008913531397734458) (lf 52229017165847) (lf 52229017165847)) (node (lf 565315) (lf 9150621011627589025888) (lf 565315) (lf 565315)) (node (lf 57731139264581) (lf 140746884644876) (lf 57731139264581) (lf 57731139264581)) (node (lf 3326221) (lf 8117360116132747804708) (lf 3326221) (lf 3326221))) (node (node (lf 29140078370853) (lf 7896161310237346398232) (lf 29140078370853) (lf 29140078370853)) (node (lf 6241787981) (lf 1112510064575086618) (lf 6241787981) (lf 6241787981)) (node (lf 16846266603) (lf 96766553096206) (lf 16846266603) (lf 16846266603)) (node (lf 3293509) (lf 14898937924) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 548899) (lf 3178841) (lf 129757136912476) (lf 548899)) (node (lf 11745419427) (lf 1035913683047612444) (lf 11745419427) (lf 11745419427)) (node (lf 5302181903) (lf 1112518861070893088) (lf 5302181903) (lf 5302181903)) (node (lf 139104127590573) (lf 990869989521653774) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 3288604685) (lf 878287699444989976) (lf 3288604685) (lf 3288604685)) (node (lf 3288719401) (lf 900814488306286632) (lf 3288719401) (lf 3288719401)) (node (lf 12691900407449786155080) (lf 990900781685899334) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 16443547861) (lf 1071938082557165588) (lf 16443547861) (lf 16443547861))) (node (node (lf 10404224882845128286226) (lf 138551552344104) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1126004372998078618) (lf 8265105217603160948794) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 122610245099679) (lf 8191048000041778364428) (lf 122610245099679) (lf 122610245099679)) (node (lf 2105473) (lf 96767761055776) (lf 2105473) (lf 2105473))) (node (node (lf 122606218043535) (lf 1035937878545055816) (lf 122606218043535) (lf 122606218043535)) (node (lf 127008023060679) (lf 12013633548) (lf 127008023060679) (lf 127008023060679)) (node (lf 1099008067021611172) (lf 1152998479011381260) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3178789) (lf 8117459195324550135844) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4630683653) (lf 3309923) (lf 122052099571780) (lf 4630683653)) (node (lf 1342130966965370924) (lf 9150368772665060474908) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 14430150867) (lf 12013928496) (lf 14430150867) (lf 14430150867)) (node (lf 17248936173) (lf 9445732842930482954254) (lf 17248936173) (lf 17248936173))) (node (node (lf 29139004497941) (lf 878288799225069596) (lf 29139004497941) (lf 29139004497941)) (node (lf 1482805) (lf 1144024264971190312) (lf 1482805) (lf 1482805)) (node (lf 16846135515) (lf 1062970470351863900) (lf 16846135515) (lf 16846135515)) (node (lf 113643749955258445950943288) (lf 87971265249306) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 51129237069845) (lf 1144021519279570988) (lf 51129237069845) (lf 51129237069845)) (node (lf 17114341567) (lf 7896161336625625464904) (lf 17114341567) (lf 17114341567)) (node (lf 70925010329681) (lf 6493992581253686394892) (lf 70925010329681) (lf 70925010329681)) (node (lf 17249067257) (lf 140748226822176) (lf 17249067257) (lf 17249067257))) (node (node (lf 35736342732825) (lf 1026938375871692886) (lf 35736342732825) (lf 35736342732825)) (node (lf 7047094345) (lf 1153057303689166860) (lf 7047094345) (lf 7047094345)) (node (lf 66527500755045) (lf 5903624714399380570126) (lf 66527500755045) (lf 66527500755045)) (node (lf 3440943) (lf 11811815472) (lf 3440943) (lf 3440943)))) (node (node (node (lf 13423018118) (lf 3162479) (lf 8707854103567829532742) (lf 13423018118)) (node (lf 130304007577741) (lf 9150539909450900865052) (lf 130304007577741) (lf 130304007577741)) (node (lf 1098999269653364884) (lf 2023492) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2023669) (lf 8560009907512451268628) (lf 2023669) (lf 2023669))) (node (node (lf 954862087250813074) (lf 1135014318951071772) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 2023609) (lf 8412616112101741101100) (lf 2023609) (lf 2023609)) (node (lf 68725718556701) (lf 78074720927756) (lf 68725718556701) (lf 68725718556701)) (node (lf 16846250171) (lf 8191147086930162090010) (lf 16846250171) (lf 16846250171))) (node (node (lf 121506840682645) (lf 954870335466537012) (lf 121506840682645) (lf 121506840682645)) (node (lf 141300197744801) (lf 9298167936022699835476) (lf 141300197744801) (lf 141300197744801)) (node (lf 123709958095008) (lf 8191147079233580695564) (lf 123709958095008) (lf 123709958095008)) (node (lf 3227907) (lf 8191345248612301635616) (lf 3227907) (lf 3227907))) (node (node (lf 864779649745649816) (lf 1117018065000661092) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 1695939) (lf 135799618699284) (lf 1695939) (lf 1695939)) (node (lf 15638241481) (lf 87970459942926) (lf 15638241481) (lf 15638241481)) (node (lf 3522875) (lf 1044931877553176624) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1171471) (lf 3424633) (lf 8781713149551467921500) (lf 1171471)) (node (lf 97318524477583) (lf 954849988058611742) (lf 97318524477583) (lf 97318524477583)) (node (lf 5839167513) (lf 17181892736) (lf 5839167513) (lf 5839167513)) (node (lf 8121131109) (lf 8191147083631627206676) (lf 8121131109) (lf 8121131109))) (node (node (lf 14429642887) (lf 107213926793256) (lf 14429642887) (lf 14429642887)) (node (lf 4362543129) (lf 9150422825756193669166) (lf 4362543129) (lf 4362543129)) (node (lf 9298167940976408625308) (lf 7305577262904345001996) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 1153060609606975724) (lf 8707854079378573721626) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 52231030431759) (lf 1116999922454822970) (lf 52231030431759) (lf 52231030431759)) (node (lf 1630403) (lf 9372081019704308629600) (lf 1630403) (lf 1630403)) (node (lf 59930162274341) (lf 999876089398984716) (lf 59930162274341) (lf 59930162274341)) (node (lf 3178773) (lf 8781442902787499622436) (lf 3178773) (lf 3178773))) (node (node (lf 88253503491431971867082756) (lf 8265105198911463276568) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7315497029) (lf 806234503990509600) (lf 7315497029) (lf 7315497029)) (node (lf 68726792478821) (lf 8117360104038119899150) (lf 68726792478821) (lf 68726792478821)) (node (lf 3227975) (lf 17180917828) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1335431) (lf 3490139) (lf 129757271130206) (lf 1335431)) (node (lf 15503515783) (lf 6862963500321660567580) (lf 15503515783) (lf 15503515783)) (node (lf 14966972615) (lf 98417297096740) (lf 14966972615) (lf 14966972615)) (node (lf 13503584176538450182222) (lf 1071934784022282254) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 1225005489071439884) (lf 878300893584719896) (lf 1225005489071439884) (lf 1225005489071439884)) (node (lf 4362477609) (lf 1116987273641295912) (lf 4362477609) (lf 4362477609)) (node (lf 12691900407449651839000) (lf 1112519963132674118) (lf 12691900407449651839000) (lf 12691900407449651839000)) (node (lf 2023543) (lf 999880487445594132) (lf 2023543) (lf 2023543))) (node (node (lf 120407194837147) (lf 878300894926897196) (lf 120407194837147) (lf 120407194837147)) (node (lf 4362592303) (lf 9150593969139103825978) (lf 4362592303) (lf 4362592303)) (node (lf 9371954918371161194654) (lf 9445426597056309575692) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 70927023808609) (lf 8191147090228696973344) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 8191210140627843104918) (lf 1144024269602144328) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8486430125394151096454) (lf 76973800456204) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 108203214782563847118798886) (lf 9445723834631716569100) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3375401) (lf 999889283538616356) (lf 3375401) (lf 3375401)))) (node (node (node (lf 4765048839) (lf 3539301) (lf 999920069864292420) (lf 4765048839)) (node (lf 3288703013) (lf 8264979100320919928860) (lf 3288703013) (lf 3288703013)) (node (lf 8043744303020015894674) (lf 891811144321777712) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 17248936113) (lf 84672327663636) (lf 17248936113) (lf 17248936113))) (node (node (lf 83418980732527781374738436) (lf 878297595318222876) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 101716973625493) (lf 1117009263874179112) (lf 101716973625493) (lf 101716973625493)) (node (lf 14698569883) (lf 1153042462899437660) (lf 14698569883) (lf 14698569883)) (node (lf 1153058410315284664) (lf 6493992588950267789338) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 51129505521677) (lf 954870335063883822) (lf 51129505521677) (lf 51129505521677)) (node (lf 12819226783) (lf 8265105225299742343240) (lf 12819226783) (lf 12819226783)) (node (lf 6510321697) (lf 738667310071709708) (lf 6510321697) (lf 6510321697)) (node (lf 17249050873) (lf 999887084515262496) (lf 17249050873) (lf 17249050873))) (node (node (lf 6509830169) (lf 1135024766928781398) (lf 6509830169) (lf 6509830169)) (node (lf 745549) (lf 12013649934) (lf 745549) (lf 745549)) (node (lf 66527500754985) (lf 666610814739972110) (lf 66527500754985) (lf 66527500754985)) (node (lf 3473717) (lf 129754184122416) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1155211) (lf 3285391) (lf 8781713137456840015942) (lf 1155211)) (node (lf 1062946280693858444) (lf 9298122869240100470812) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 52232641470535) (lf 974928) (lf 52232641470535) (lf 52232641470535)) (node (lf 2007219) (lf 90169885884436) (lf 2007219) (lf 2007219))) (node (node (lf 2080579607) (lf 878300893987373086) (lf 2080579607) (lf 2080579607)) (node (lf 1564839) (lf 8265096202707324796972) (lf 1564839) (lf 1564839)) (node (lf 105181121531399715324264476) (lf 8117206980551277395980) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 68727732019293) (lf 120956614574106) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 990879889489084564) (lf 1035935128759353396) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 141300197630113) (lf 9372081013107238862932) (lf 141300197630113) (lf 141300197630113)) (node (lf 6913040483) (lf 9395798028) (lf 6913040483) (lf 6913040483)) (node (lf 3514795) (lf 8560289137286418513952) (lf 3514795) (lf 3514795))) (node (node (lf 1008911880453062808) (lf 1144039662764933220) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 1794243) (lf 1112519959777230868) (lf 1794243) (lf 1794243)) (node (lf 1925227) (lf 8560009904213916385294) (lf 1925227) (lf 1925227)) (node (lf 3440961) (lf 8781641067768174051376) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9961593105864873598982) (lf 3187075) (lf 8781713156148537688168) (lf 9961593105864873598982)) (node (lf 131403519221903) (lf 8264916051025648255006) (lf 131403519221903) (lf 131403519221903)) (node (lf 8120885321) (lf 12013142084) (lf 8120885321) (lf 8120885321)) (node (lf 8389566549) (lf 108861583835156) (lf 8389566549) (lf 8389566549))) (node (node (lf 88520954929301) (lf 107215269134376) (lf 88520954929301) (lf 88520954929301)) (node (lf 8120639513) (lf 9298113871936450363438) (lf 8120639513) (lf 8120639513)) (node (lf 69825498701911) (lf 8559955859918876213260) (lf 69825498701911) (lf 69825498701911)) (node (lf 1153060609204256988) (lf 9445795899922336022554) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 88521357615255) (lf 954870336271843392) (lf 88521357615255) (lf 88521357615255)) (node (lf 97926681115943860034904130) (lf 9298276031209849946212) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 107598678058756990325784612) (lf 1152998479011282956) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3326229) (lf 122056797306916) (lf 3326229) (lf 3326229))) (node (node (lf 125905692565667) (lf 6420178592157042720796) (lf 125905692565667) (lf 125905692565667)) (node (lf 7315496973) (lf 12013797408) (lf 7315496973) (lf 7315496973)) (node (lf 13429788191944845590572) (lf 8781442890692871716878) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3195211) (lf 127556637229126) (lf 3195211) (lf 3195211)))))) (node (node (node (node (node (lf 286725) (lf 3178833) (lf 14898937936) (lf 286725)) (node (lf 125356406513826) (lf 9150296715071022415900) (lf 125356406513826) (lf 125356406513826)) (node (lf 1695823) (lf 135800424103968) (lf 1695823) (lf 1695823)) (node (lf 15906726117) (lf 122055320911886) (lf 15906726117) (lf 15906726117))) (node (node (lf 7600842271574514024582) (lf 3441021) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1071953480082833550) (lf 8265096195010743402526) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 6510256153) (lf 135804584968260) (lf 6510256153) (lf 6510256153)) (node (lf 16980582645) (lf 129752305074196) (lf 16980582645) (lf 16980582645))) (node (node (lf 12416393365) (lf 123154631229480) (lf 12416393365) (lf 12416393365)) (node (lf 16711688377) (lf 8265105214304626065460) (lf 16711688377) (lf 16711688377)) (node (lf 105785658228184424664186958) (lf 6051225687487578062860) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 141304358887647) (lf 738678305187987488) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 122606352326807) (lf 1035935129564659776) (lf 122606352326807) (lf 122606352326807)) (node (lf 1630279) (lf 1112470481216372748) (lf 1630279) (lf 1630279)) (node (lf 130307766132901) (lf 8707754992490189996044) (lf 130307766132901) (lf 130307766132901)) (node (lf 3277083) (lf 891802890871013412) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1597587) (lf 3342685) (lf 140753327095916) (lf 1597587)) (node (lf 10920940892388331929636) (lf 9150359765465805717532) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 16040714383) (lf 999897534573559844) (lf 16040714383) (lf 16040714383)) (node (lf 17114718439) (lf 8707754993589701623822) (lf 17114718439) (lf 17114718439))) (node (node (lf 5570207763) (lf 1008913529116033048) (lf 5570207763) (lf 5570207763)) (node (lf 105564995961004) (lf 1008908577555300392) (lf 105564995961004) (lf 105564995961004)) (node (lf 6241869851) (lf 129754385449040) (lf 6241869851) (lf 6241869851)) (node (lf 2040055) (lf 8781641052375011262484) (lf 2040055) (lf 2040055))) (node (node (lf 8043618171440365453450) (lf 1008913530458210348) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8523341883) (lf 9150620990736868098106) (lf 8523341883) (lf 8523341883)) (node (lf 6510338141) (lf 720652911562194956) (lf 6510338141) (lf 6510338141)) (node (lf 70926889394241) (lf 108862389141536) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 18144022470681) (lf 1035944475614822484) (lf 18144022470681) (lf 18144022470681)) (node (lf 57729259987013) (lf 135799081926668) (lf 57729259987013) (lf 57729259987013)) (node (lf 131407143526599) (lf 8707908114877520871436) (lf 131407143526599) (lf 131407143526599)) (node (lf 3162411) (lf 8781641061171104284708) (lf 3162411) (lf 3162411)))) (node (node (node (lf 10134610055) (lf 3309929) (lf 1062977062656868420) (lf 10134610055)) (node (lf 7315234829) (lf 7896107269240841109532) (lf 7315234829) (lf 7315234829)) (node (lf 7852433429) (lf 999897535378866224) (lf 7852433429) (lf 7852433429)) (node (lf 140753462198504) (lf 6051252713483388846100) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 99516339626131) (lf 963856091493089308) (lf 99516339626131) (lf 99516339626131)) (node (lf 9002839869819446395028) (lf 1035951066443415592) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 68725987057755) (lf 1112519965682810988) (lf 68725987057755) (lf 68725987057755)) (node (lf 8389615675) (lf 8191093043734633545754) (lf 8389615675) (lf 8389615675))) (node (node (lf 88521223397525) (lf 1116988374428614702) (lf 88521223397525) (lf 88521223397525)) (node (lf 11806208975238511067168) (lf 9372062992111659581512) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 6510223393) (lf 8781388846397831544844) (lf 6510223393) (lf 6510223393)) (node (lf 141304224555201) (lf 8117459193125526880288) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 106113677910169) (lf 1117015862219309152) (lf 106113677910169) (lf 106113677910169)) (node (lf 876635) (lf 1112511163281424398) (lf 876635) (lf 876635)) (node (lf 66527500509225) (lf 9445399576558056931342) (lf 66527500509225) (lf 66527500509225)) (node (lf 3424567) (lf 999895880608284720) (lf 3424567) (lf 3424567)))) (node (node (node (lf 5167620109) (lf 3391859) (lf 1071978764487606352) (lf 5167620109)) (node (lf 7449485359) (lf 9371954881531346681884) (lf 7449485359) (lf 7449485359)) (node (lf 1108007568553951382) (lf 16577708126) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2056371) (lf 8560027921910960783380) (lf 2056371) (lf 2056371))) (node (node (lf 10671562903) (lf 1026907585788018718) (lf 10671562903) (lf 10671562903)) (node (lf 2023575) (lf 9371954890327439704108) (lf 2023575) (lf 2023575)) (node (lf 139103322218653) (lf 9445372553860781031436) (lf 139103322218653) (lf 139103322218653)) (node (lf 141304224768221) (lf 891797393312874522) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 18144022454295) (lf 954870335869190202) (lf 18144022454295) (lf 18144022454295)) (node (lf 9445602264933327044768) (lf 9150621006130030886998) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 15504007331) (lf 127552744914956) (lf 15504007331) (lf 15504007331)) (node (lf 3244301) (lf 96768029491236) (lf 3244301) (lf 3244301))) (node (node (lf 15235063971) (lf 1144050657881211000) (lf 15235063971) (lf 15235063971)) (node (lf 8634058124478226382986) (lf 98416626008090) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 1007723) (lf 8117306060842591354894) (lf 1007723) (lf 1007723)) (node (lf 3195205) (lf 13288128580) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 548871) (lf 3293521) (lf 17180917840) (lf 548871)) (node (lf 3154452519) (lf 954848888546983964) (lf 3154452519) (lf 3154452519)) (node (lf 5436465167) (lf 1112511164489383968) (lf 5436465167) (lf 5436465167)) (node (lf 15906676941) (lf 140747018862606) (lf 15906676941) (lf 15906676941))) (node (node (lf 3288604687) (lf 3408255) (lf 3288604687) (lf 3288604687)) (node (lf 26941189365801) (lf 9298167906335885885470) (lf 26941189365801) (lf 26941189365801)) (node (lf 6510157849) (lf 135805658841156) (lf 6510157849) (lf 6510157849)) (node (lf 16980549861) (lf 990873288056537108) (lf 16980549861) (lf 16980549861))) (node (node (lf 32437673631771) (lf 126456924258344) (lf 32437673631771) (lf 32437673631771)) (node (lf 11585104751532957909018) (lf 9150539925943575281722) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 140202833862871) (lf 7305604284502109274124) (lf 140202833862871) (lf 140202833862871)) (node (lf 9445881521099734106302) (lf 8707601881097975398432) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 87421577519247) (lf 954873085252239432) (lf 87421577519247) (lf 87421577519247)) (node (lf 98530627489893313900199942) (lf 1112479277309526028) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1062977070778040484) (lf 1044912086343876620) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3359007) (lf 1044925280483311652) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2483134469) (lf 3277151) (lf 1044943972181000260) (lf 2483134469)) (node (lf 3959808035) (lf 7822203199355556839452) (lf 3959808035) (lf 3959808035)) (node (lf 12396644407632502292552) (lf 1071955128611618852) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 140203773452463) (lf 8560280120191559106574) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14161240211) (lf 1135014318682636312) (lf 14161240211) (lf 14161240211)) (node (lf 1532083) (lf 954873077803057192) (lf 1532083) (lf 1532083)) (node (lf 104576584825608357357961242) (lf 999920075568562268) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2039929) (lf 8781713109969049321492) (lf 2039929) (lf 2039929))) (node (node (lf 18143888236557) (lf 1116987274916986924) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953575611) (lf 9150593972437638709312) (lf 12953575611) (lf 12953575611)) (node (lf 6510338129) (lf 8707583855704349605900) (lf 6510338129) (lf 6510338129)) (node (lf 17249067261) (lf 127554087092256) (lf 17249067261) (lf 17249067261))) (node (node (lf 35736342749209) (lf 1144030866671910996) (lf 35736342749209) (lf 35736342749209)) (node (lf 5436416069) (lf 1062947927746248716) (lf 5436416069) (lf 5436416069)) (node (lf 9076843046387410583718) (lf 9445795892225754628108) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3309867) (lf 8781713118765142343716) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13356032135) (lf 3260781) (lf 1062958370958999622) (lf 13356032135)) (node (lf 59926403915789) (lf 9150485866255372320796) (lf 59926403915789) (lf 59926403915789)) (node (lf 134155184283858) (lf 557107) (lf 134155184283858) (lf 134155184283858)) (node (lf 140753327947952) (lf 720657309608706068) (lf 140753327947952) (lf 140753327947952))) (node (node (lf 117110136348821) (lf 1035913685531148316) (lf 117110136348821) (lf 117110136348821)) (node (lf 1564857) (lf 1135033558256893992) (lf 1564857) (lf 1564857)) (node (lf 68725987057749) (lf 5903597691702104670220) (lf 68725987057749) (lf 68725987057749)) (node (lf 17114833147) (lf 792718201376342042) (lf 17114833147) (lf 17114833147))) (node (node (lf 121506572230805) (lf 878304193998700596) (lf 121506572230805) (lf 121506572230805)) (node (lf 96718788228421268019740704) (lf 8412724220483030745172) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 141302345490593) (lf 7305703363693911605260) (lf 141302345490593) (lf 141302345490593)) (node (lf 9482770506747171569856) (lf 990879885126402080) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 123705863938201) (lf 1144037463741677664) (lf 123705863938201) (lf 123705863938201)) (node (lf 1794253) (lf 806241100255068180) (lf 1794253) (lf 1794253)) (node (lf 16712016103) (lf 9445426598155821203470) (lf 16712016103) (lf 16712016103)) (node (lf 3391803) (lf 8191246178216592326704) (lf 3391803) (lf 3391803)))) (node (node (node (lf 112160656171146) (lf 3252619) (lf 8781650099156684619868) (lf 112160656171146)) (node (lf 4228243471) (lf 9150620974244193681436) (lf 4228243471) (lf 4228243471)) (node (lf 6510272597) (lf 15973376110) (lf 6510272597) (lf 6510272597)) (node (lf 9224480056518695862450) (lf 792714902841458708) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14429642899) (lf 1135014319085289502) (lf 14429642899) (lf 14429642899)) (node (lf 3825639449) (lf 9371972904725949218860) (lf 3825639449) (lf 3825639449)) (node (lf 9298167940976811344028) (lf 6493920523659648335884) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 141304224653533) (lf 1044919782925172762) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 52229017165839) (lf 1026922978950807610) (lf 52229017165839) (lf 52229017165839)) (node (lf 581699) (lf 9298194964217533874272) (lf 581699) (lf 581699)) (node (lf 59930430971973) (lf 891789696731480076) (lf 59930430971973) (lf 59930430971973)) (node (lf 3162383) (lf 8191147092427720228900) (lf 3162383) (lf 3162383))) (node (node (lf 55528357437477) (lf 8265096191712208519192) (lf 55528357437477) (lf 55528357437477)) (node (lf 7315529805) (lf 999897533902471194) (lf 7315529805) (lf 7315529805)) (node (lf 16040943843) (lf 792711604306575374) (lf 16040943843) (lf 16040943843)) (node (lf 3342661) (lf 15570108484) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 9518817198302440767492) (lf 3211609) (lf 130856648556636) (lf 9518817198302440767492)) (node (lf 15503515811) (lf 1116978477548240924) (lf 15503515811) (lf 15503515811)) (node (lf 7449862223) (lf 1112519960582537248) (lf 7449862223) (lf 7449862223)) (node (lf 9298226494919463764140) (lf 999877188910612494) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 5436088333) (lf 107212584583192) (lf 5436088333) (lf 5436088333)) (node (lf 4362477615) (lf 1008900880973791272) (lf 4362477615) (lf 4362477615)) (node (lf 12691792315561036808216) (lf 999907980940656710) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 16443547829) (lf 8117459186528457113620) (lf 16443547829) (lf 16443547829))) (node (node (lf 10404368998033204142098) (lf 139651063988264) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 137451504287898) (lf 9150548933142830039098) (lf 137451504287898) (lf 137451504287898)) (node (lf 140202699579551) (lf 8559982881516640485388) (lf 140202699579551) (lf 140202699579551)) (node (lf 70927023841401) (lf 792721499911225376) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 122608365592719) (lf 1117002668079775816) (lf 122608365592719) (lf 122608365592719)) (node (lf 118210990497927) (lf 16577036300) (lf 118210990497927) (lf 118210990497927)) (node (lf 1892455) (lf 8191345237617185357836) (lf 1892455) (lf 1892455)) (node (lf 3227941) (lf 8707755005684329529380) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630814725) (lf 3375461) (lf 127550328799300) (lf 4630814725)) (node (lf 1342130966965354530) (lf 9371729701549977747484) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 14698602707) (lf 16577331248) (lf 14698602707) (lf 14698602707)) (node (lf 16040960177) (lf 8707908115977032499214) (lf 16040960177) (lf 16040960177))) (node (node (lf 46731190542357) (lf 85771235426332) (lf 46731190542357) (lf 46731190542357)) (node (lf 11363716797751741530148) (lf 963886874261880872) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 14832853147) (lf 1112518865097424988) (lf 14832853147) (lf 14832853147)) (node (lf 141303956185273) (lf 720660607338283034) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 51129237069837) (lf 878300895061114926) (lf 51129237069837) (lf 51129237069837)) (node (lf 12819325103) (lf 8265096218100487585864) (lf 12819325103) (lf 12819325103)) (node (lf 53332689952801) (lf 90169349013516) (lf 53332689952801) (lf 53332689952801)) (node (lf 141304358969537) (lf 891800691847757856) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 4362346525) (lf 1035945575126450262) (lf 4362346525) (lf 4362346525)) (node (lf 15638012103) (lf 806225706689396750) (lf 15638012103) (lf 15638012103)) (node (lf 57731273498697) (lf 6051198666989325418510) (lf 57731273498697) (lf 57731273498697)) (node (lf 3375413) (lf 120958090969136) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1638534) (lf 3211631) (lf 8560289158177139441734) (lf 1638534)) (node (lf 130303739076749) (lf 9298113862040845713436) (lf 130303739076749) (lf 130303739076749)) (node (lf 134155184283796) (lf 13289021510) (lf 134155184283796) (lf 134155184283796)) (node (lf 2056437) (lf 8707583860102396117012) (lf 2056437) (lf 2056437))) (node (node (lf 954862087519248530) (lf 1144021518205829148) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1564851) (lf 8486403088396713525292) (lf 1564851) (lf 1564851)) (node (lf 105181121531399715726983244) (lf 639588117464072204) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 9372081034554964132026) (lf 8707655920994969059354) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 121506840682637) (lf 1008913530995081268) (lf 121506840682637) (lf 121506840682637)) (node (lf 106115288670369) (lf 9371954912317672259668) (lf 106115288670369) (lf 106115288670369)) (node (lf 1153045214564941984) (lf 8560081960708442816524) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3293443) (lf 8560280130087163756576) (lf 3293443) (lf 3293443))) (node (node (lf 1008894837821505688) (lf 1135032459752079460) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 1794255) (lf 990890334245060628) (lf 1794255) (lf 1794255)) (node (lf 136904835899593) (lf 720654010268516366) (lf 136904835899593) (lf 136904835899593)) (node (lf 3350935) (lf 1062946276331094064) (lf 3350935) (lf 3350935)))) (node (node (node (lf 3154239495) (lf 3449251) (lf 8707908159957497610334) (lf 3154239495)) (node (lf 131403519221927) (lf 1008893184392364062) (lf 131403519221927) (lf 131403519221927)) (node (lf 6510272585) (lf 108863664209988) (lf 6510272585) (lf 6510272585)) (node (lf 8121131093) (lf 8707655917696434176020) (lf 8121131093) (lf 8121131093))) (node (node (lf 1253401) (lf 107214061027368) (lf 1253401) (lf 1253401)) (node (lf 8120705081) (lf 9150485876150976970798) (lf 8120705081) (lf 8120705081)) (node (lf 1826911) (lf 666609716033650700) (lf 1826911) (lf 1826911)) (node (lf 1153060609606975708) (lf 8707863086577828479002) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 86440483642843358226989070) (lf 1135014320964337722) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 1728707) (lf 9150621013826612281444) (lf 1728707) (lf 1728707)) (node (lf 64328208785445) (lf 1044912086343778316) (lf 64328208785445) (lf 64328208785445)) (node (lf 3227925) (lf 11006410788) (lf 3227925) (lf 3227925))) (node (node (lf 88255274378863047984037892) (lf 9150548914451132366872) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5167947789) (lf 1112479278651703328) (lf 5167947789) (lf 5167947789)) (node (lf 68726792429645) (lf 8191147080333092323342) (lf 68726792429645) (lf 68726792429645)) (node (lf 3260743) (lf 13288210502) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1597575) (lf 3178845) (lf 130856782774366) (lf 1597575)) (node (lf 1035923583015338118) (lf 7379472334386467536924) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16040714439) (lf 98417297195044) (lf 16040714439) (lf 16040714439)) (node (lf 13503516619794991923246) (lf 891790796914212878) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1225023082331373582) (lf 878304192119652376) (lf 1225023082331373582) (lf 1225023082331373582)) (node (lf 106114751783085) (lf 900815587817930792) (lf 106114751783085) (lf 106114751783085)) (node (lf 1794139) (lf 120958292295760) (lf 1794139) (lf 1794139)) (node (lf 991351) (lf 1062930883168305172) (lf 991351) (lf 991351))) (node (node (lf 102815008776339) (lf 878304193461829676) (lf 102815008776339) (lf 102815008776339)) (node (lf 4362592287) (lf 9298167921729048674362) (lf 4362592287) (lf 4362592287)) (node (lf 9371954918371161129118) (lf 6051252709085342334988) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 70927023808577) (lf 8560081971703559094304) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 8191210140627843104910) (lf 963886881576763476) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8486466157489704943750) (lf 135799081828364) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 108203214755541699262988326) (lf 8560289126291302236172) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3408169) (lf 1062939679261327396) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1171591) (lf 3359079) (lf 1044956066809086020) (lf 1171591)) (node (lf 3288702989) (lf 9150422815860589019164) (lf 3288702989) (lf 3288702989)) (node (lf 1744981) (lf 98418102501424) (lf 1744981) (lf 1744981)) (node (lf 17248919785) (lf 693635711039127572) (lf 17248919785) (lf 17248919785))) (node (node (lf 83418980840614172431630340) (lf 864776894858919964) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 134702322458773) (lf 1008923970718318632) (lf 134702322458773) (lf 134702322458773)) (node (lf 16846119067) (lf 1044957171353976926) (lf 16846119067) (lf 16846119067)) (node (lf 1121531563521933496) (lf 90170288537626) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 51129237020685) (lf 1008913530592428078) (lf 51129237020685) (lf 51129237020685)) (node (lf 17114325167) (lf 8486511190180933402696) (lf 17114325167) (lf 17114325167)) (node (lf 70925010313297) (lf 8117306059743079727116) (lf 70925010313297) (lf 70925010313297)) (node (lf 141304224751841) (lf 1044923081460056096) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 6510092321) (lf 1144031966183538774) (lf 6510092321) (lf 6510092321)) (node (lf 876621) (lf 98415820701710) (lf 876621) (lf 876621)) (node (lf 57731273269289) (lf 666610815545278478) (lf 57731273269289) (lf 57731273269289)) (node (lf 3506485) (lf 140749300564016) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1171595) (lf 3309935) (lf 999920069864292432) (lf 1171595)) (node (lf 129754184654988) (lf 9371909845535072895004) (lf 129754184654988) (lf 129754184654988)) (node (lf 103367511432038389123694614) (lf 2023504) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2056439) (lf 738671707312914452) (lf 2056439) (lf 2056439))) (node (node (lf 5838675991) (lf 837756401438113822) (lf 5838675991) (lf 5838675991)) (node (lf 1564823) (lf 8265105209906579554348) (lf 1564823) (lf 1564823)) (node (lf 123709890978005) (lf 8190993956846249820172) (lf 123709890978005) (lf 123709890978005)) (node (lf 70926889492573) (lf 122056126218266) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 990879889489084556) (lf 1116999922052169780) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 869299194036617376) (lf 8412724221582542372950) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 106993846205060452603936802) (lf 108861046964236) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3547567) (lf 8707863089876363362336) (lf 3547567) (lf 3547567))) (node (node (lf 1335331) (lf 1117019164512288870) (lf 1335331) (lf 1335331)) (node (lf 1925315) (lf 806241100657721370) (lf 1925315) (lf 1925315)) (node (lf 7449976939) (lf 8781370833098833657870) (lf 7449976939) (lf 7449976939)) (node (lf 3473729) (lf 8707863098672456384560) (lf 3473729) (lf 3473729)))) (node (node (node (lf 783713206178758790) (lf 3219847) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 131403384938639) (lf 9371720695450234617886) (lf 131403384938639) (lf 131403384938639)) (node (lf 5839069209) (lf 16576544836) (lf 5839069209) (lf 5839069209)) (node (lf 8389566517) (lf 9932767252) (lf 8389566517) (lf 8389566517))) (node (node (lf 10268893333) (lf 109964249595944) (lf 10268893333) (lf 10268893333)) (node (lf 12953526453) (lf 8412724199592309817390) (lf 12953526453) (lf 12953526453)) (node (lf 53332690001951) (lf 8707529812508821061644) (lf 53332690001951) (lf 53332690001951)) (node (lf 2089087) (lf 6493992592248802672672) (lf 2089087) (lf 2089087))) (node (node (lf 88521357615247) (lf 963877535526600768) (lf 88521357615247) (lf 88521357615247)) (node (lf 97926090784102505085681668) (lf 9372063007504822370404) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 107598678076773038304034852) (lf 891789697402585100) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3490073) (lf 127554355527716) (lf 3490073) (lf 3490073))) (node (node (lf 125906229436579) (lf 7822131141761518780444) (lf 125906229436579) (lf 125906229436579)) (node (lf 15906611405) (lf 10738393120) (lf 15906611405) (lf 15906611405)) (node (lf 13429720636300764741676) (lf 9530015758) (lf 13429720636300764741676) (lf 13429720636300764741676)) (node (lf 3244363) (lf 129755660517446) (lf 3244363) (lf 3244363)))))) (node (node (node (node (node (lf 548869) (lf 3211601) (lf 15570108496) (lf 548869)) (node (lf 1026919682631049378) (lf 9371657643955939688476) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 5436465223) (lf 990879885126164512) (lf 5436465223) (lf 5436465223)) (node (lf 16980484331) (lf 127552879132686) (lf 16980484331) (lf 16980484331))) (node (node (lf 2214715405) (lf 3539325) (lf 2214715405) (lf 2214715405)) (node (lf 1071961176731410574) (lf 9150539910550412492830) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 8120868937) (lf 127555362160708) (lf 8120868937) (lf 8120868937)) (node (lf 16712114405) (lf 140747421515796) (lf 16712114405) (lf 16712114405))) (node (node (lf 12416458905) (lf 123158389325864) (lf 12416458905) (lf 12416458905)) (node (lf 16711622809) (lf 9150485882748046737466) (lf 16711622809) (lf 16711622809)) (node (lf 105784551419033653416149022) (lf 6493947545257412608012) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 141304358756543) (lf 8117306070738196004896) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 105014166282383) (lf 1116999922857476160) (lf 105014166282383) (lf 105014166282383)) (node (lf 56630687899719) (lf 806232303625043980) (lf 56630687899719) (lf 56630687899719)) (node (lf 134705812644005) (lf 8781541968785162420236) (lf 134705812644005) (lf 134705812644005)) (node (lf 3293467) (lf 90165322743844) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1597603) (lf 3162463) (lf 140753461313646) (lf 1597603)) (node (lf 10920940896786378440740) (lf 9297933718055750565916) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1071978770998018190) (lf 1112511164757819428) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16040911023) (lf 8781541969884674048014) (lf 16040911023) (lf 16040911023))) (node (node (lf 10403094675) (lf 1026904287253135384) (lf 10403094675) (lf 10403094675)) (node (lf 434227) (lf 1026922976333217832) (lf 434227) (lf 434227)) (node (lf 6376087635) (lf 135805524607056) (lf 6376087635) (lf 6376087635)) (node (lf 2089207) (lf 8781650059574266019860) (lf 2089207) (lf 2089207))) (node (node (lf 8043618172539877081226) (lf 1026915282369413164) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 4228243487) (lf 9298276008120105762874) (lf 4228243487) (lf 4228243487)) (node (lf 53332690051153) (lf 8117288045344570212364) (lf 53332690051153) (lf 53332690051153)) (node (lf 70926620958785) (lf 10738073632) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 2214846493) (lf 1117009265149542484) (lf 2214846493) (lf 2214846493)) (node (lf 5436416071) (lf 999897532962947084) (lf 5436416071) (lf 5436416071)) (node (lf 131407143297191) (lf 8781695091172493295628) (lf 131407143297191) (lf 131407143297191)) (node (lf 3195179) (lf 8560289139485441769508) (lf 3195179) (lf 3195179)))) (node (node (node (lf 11208351879) (lf 3178861) (lf 1071984262045827140) (lf 11208351879)) (node (lf 26941055082509) (lf 8265042150715703230492) (lf 26941055082509) (lf 26941055082509)) (node (lf 51132995510293) (lf 1112511165563125808) (lf 51132995510293) (lf 51132995510293)) (node (lf 130857723297968) (lf 6493974571253223391252) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 99516339658901) (lf 963877533110681628) (lf 99516339658901) (lf 99516339658901)) (node (lf 319511) (lf 1117015860944044072) (lf 319511) (lf 319511)) (node (lf 68725718605909) (lf 1153057310131617900) (lf 68725718605909) (lf 68725718605909)) (node (lf 8523833435) (lf 8560027925209495666714) (lf 8523833435) (lf 8523833435))) (node (node (lf 88521223397517) (lf 1116999921649516590) (lf 88521223397517) (lf 88521223397517)) (node (lf 11806492703664705568816) (lf 8265105231896812109908) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 70925010214945) (lf 9445471633052583362572) (lf 70925010214945) (lf 70925010214945)) (node (lf 17249018081) (lf 8560181050895361425440) (lf 17249018081) (lf 17249018081))) (node (node (lf 123705863954585) (lf 1117015865977405536) (lf 123705863954585) (lf 123705863954585)) (node (lf 12175328519692063703106) (lf 1044933529370951694) (lf 12175328519692063703106) (lf 12175328519692063703106)) (node (lf 13282128667113555558440) (lf 6051225688587089690638) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3473719) (lf 1044931877553078320) (lf 3473719) (lf 3473719)))) (node (node (node (lf 9887797121271134789636) (lf 3473779) (lf 1153043558988234832) (lf 9887797121271134789636)) (node (lf 26941189316623) (lf 8486529180390187106332) (lf 26941189316623) (lf 26941189316623)) (node (lf 1108003719927611542) (lf 15838576691) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1859795) (lf 8707601874500905631764) (lf 1859795) (lf 1859795))) (node (node (lf 10268893319) (lf 1026927928028200990) (lf 10268893319) (lf 10268893319)) (node (lf 9076653869361316282518) (lf 8486529189186280128556) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 139103053717661) (lf 5682263784414951669772) (lf 139103053717661) (lf 139103053717661)) (node (lf 139105067180253) (lf 84667764604954) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 18144022454287) (lf 963877535123947578) (lf 18144022454287) (lf 18144022454287)) (node (lf 1153027619828400288) (lf 9150612004428334268512) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 15772442787) (lf 129751768203276) (lf 15772442787) (lf 15772442787)) (node (lf 3260685) (lf 792723698934480932) (lf 3260685) (lf 3260685))) (node (node (lf 1017911383462019235) (lf 1144052856904466556) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1679437) (lf 135800021352474) (lf 1679437) (lf 1679437)) (node (lf 16040960235) (lf 8560027918612425900046) (lf 16040960235) (lf 16040960235)) (node (lf 3227973) (lf 655428) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 286739) (lf 3342673) (lf 122060555403356) (lf 286739)) (node (lf 6912548903) (lf 1008892084880736284) (lf 6912548903) (lf 6912548903)) (node (lf 6375989319) (lf 1112516662047604768) (lf 6375989319) (lf 6375989319)) (node (lf 15906676909) (lf 891790796243107854) (lf 15906676909) (lf 15906676909))) (node (node (lf 5436088335) (lf 3539327) (lf 5436088335) (lf 5436088335)) (node (lf 3288719405) (lf 9298275992726942973982) (lf 3288719405) (lf 3288719405)) (node (lf 8120967193) (lf 140749501890628) (lf 8120967193) (lf 8120967193)) (node (lf 16980549845) (lf 999880487445495828) (lf 16980549845) (lf 16980549845))) (node (node (lf 50031738724379) (lf 136348770959400) (lf 50031738724379) (lf 50031738724379)) (node (lf 104466155454618) (lf 9298113878533520130106) (lf 104466155454618) (lf 104466155454618)) (node (lf 123710025162911) (lf 693631313797922828) (lf 123710025162911) (lf 123710025162911)) (node (lf 9445881521099733975230) (lf 8781388857392947822624) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 105014032031887) (lf 1008916280780783688) (lf 105014032031887) (lf 105014032031887)) (node (lf 98531217785703672605851654) (lf 806241099718197260) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1099005867797004452) (lf 1062926485121794060) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3440927) (lf 1062939679261229092) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4630618117) (lf 3318163) (lf 1071965570347876420) (lf 4630618117)) (node (lf 1342104577880981538) (lf 8264925057125391384604) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 1728595) (lf 1112519960850972708) (lf 1728595) (lf 1728595)) (node (lf 9372022478413690945710) (lf 8707854072781503954958) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 7748434236364146507923) (lf 1144021517937393688) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1466531) (lf 1008916274136809512) (lf 1466531) (lf 1466531)) (node (lf 14967087323) (lf 1112511168515915868) (lf 14967087323) (lf 14967087323)) (node (lf 8121131113) (lf 6051252716781923729434) (lf 8121131113) (lf 8121131113))) (node (node (lf 51129505521691) (lf 1116999921515298860) (lf 51129505521691) (lf 51129505521691)) (node (lf 12953575599) (lf 9298167925027583557696) (lf 12953575599) (lf 12953575599)) (node (lf 8657838175) (lf 8781370831999322030092) (lf 8657838175) (lf 8657838175)) (node (lf 141304359002337) (lf 129753110380576) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 4362346527) (lf 1008923977362178134) (lf 4362346527) (lf 4362346527)) (node (lf 57729796874309) (lf 1071955127001006092) (lf 57729796874309) (lf 57729796874309)) (node (lf 9076870067985174806694) (lf 9445804899425009385484) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3326251) (lf 11811717168) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13490135175) (lf 3309933) (lf 1071965570347958342) (lf 13490135175)) (node (lf 97318390243469) (lf 8265096193911231774748) (lf 97318390243469) (lf 97318390243469)) (node (lf 120960574963860) (lf 1466436) (lf 120960574963860) (lf 120960574963860)) (node (lf 958563) (lf 8117288049742616723476) (lf 958563) (lf 958563))) (node (node (lf 810733705035423890) (lf 1116978478823964700) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 1515687) (lf 1144040757645852712) (lf 1515687) (lf 1515687)) (node (lf 53332555767837) (lf 6051171644292049518604) (lf 53332555767837) (lf 53332555767837)) (node (lf 16980598971) (lf 7305703371390492999706) (lf 16980598971) (lf 16980598971))) (node (node (lf 121506572230797) (lf 878307492533633076) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115691323553) (lf 8486511196778003169364) (lf 106115691323553) (lf 106115691323553)) (node (lf 141302345474209) (lf 792710505600253964) (lf 141302345474209) (lf 141302345474209)) (node (lf 3162371) (lf 1044923081460154400) (lf 3162371) (lf 3162371))) (node (node (lf 123708011454621) (lf 1035953271707844708) (lf 123708011454621) (lf 123708011454621)) (node (lf 1925325) (lf 1112485874916261908) (lf 1925325) (lf 1925325)) (node (lf 15638257865) (lf 6051252710184853962766) (lf 15638257865) (lf 15638257865)) (node (lf 3440955) (lf 8707755012281399296048) (lf 3440955) (lf 3440955)))) (node (node (node (lf 112161729912970) (lf 3375481) (lf 9445732885811436437596) (lf 112161729912970)) (node (lf 7449468943) (lf 9298275991627431346204) (lf 7449468943) (lf 7449468943)) (node (lf 5839167561) (lf 16577839214) (lf 5839167561) (lf 5839167561)) (node (lf 2007157) (lf 7305703368091958116372) (lf 2007157) (lf 2007157))) (node (node (lf 10671546503) (lf 1144001176099864606) (lf 10671546503) (lf 10671546503)) (node (lf 8120639541) (lf 9150620983040286703660) (lf 8120639541) (lf 8120639541)) (node (lf 9298167940976811278492) (lf 81373255860236) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 139104664527069) (lf 1062934181703188506) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 52228882915351) (lf 1035935129162006586) (lf 52228882915351) (lf 52228882915351)) (node (lf 680003) (lf 9298276029010826690656) (lf 680003) (lf 680003)) (node (lf 59930430971941) (lf 76971183210508) (lf 59930430971941) (lf 59930430971941)) (node (lf 3211535) (lf 8560081973902582349860) (lf 3211535) (lf 3211535))) (node (node (lf 55528894308389) (lf 8412670144302153367576) (lf 55528894308389) (lf 55528894308389)) (node (lf 5436448781) (lf 1112511164086730778) (lf 5436448781) (lf 5436448781)) (node (lf 16846282987) (lf 7305703364793423233038) (lf 16846282987) (lf 16846282987)) (node (lf 3162439) (lf 15838576708) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1138823) (lf 3227993) (lf 140752253354076) (lf 1138823)) (node (lf 11745419399) (lf 1134992876326158364) (lf 11745419399) (lf 11745419399)) (node (lf 6375989263) (lf 1153057305031344160) (lf 6375989263) (lf 6375989263)) (node (lf 1957999) (lf 1044913185855406094) (lf 1957999) (lf 1957999))) (node (node (lf 5436219405) (lf 878296495538143256) (lf 5436219405) (lf 5436219405)) (node (lf 35737416605737) (lf 1026915279751708712) (lf 35737416605737) (lf 35737416605737)) (node (lf 12691900401952093700120) (lf 1112511167039520838) (lf 12691900401952093700120) (lf 12691900401952093700120)) (node (lf 16443416757) (lf 8707754996888236507156) (lf 16443416757) (lf 16443416757))) (node (node (lf 87421711769747) (lf 878297596391964716) (lf 87421711769747) (lf 87421711769747)) (node (lf 1564735) (lf 8412724206189379584058) (lf 1564735) (lf 1564735)) (node (lf 9371954918371161194702) (lf 8707556834106585333772) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 70927023841377) (lf 792721500716531744) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 7010483411371519295630) (lf 1117002671837872200) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 127007083520135) (lf 76970377764876) (lf 127007083520135) (lf 127007083520135)) (node (lf 61029942616135) (lf 8560280119092047478796) (lf 61029942616135) (lf 61029942616135)) (node (lf 3309861) (lf 8781541981979301953572) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1105927) (lf 3391845) (lf 129749620490308) (lf 1105927)) (node (lf 1342130966965370914) (lf 7822230220953321111580) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 14430134419) (lf 98418102403120) (lf 14430134419) (lf 14430134419)) (node (lf 17248936169) (lf 6051225691885624573972) (lf 17248936169) (lf 17248936169))) (node (node (lf 46732801155093) (lf 107212853018652) (lf 46732801155093) (lf 46732801155093)) (node (lf 11363716797751741530132) (lf 1008922871206674472) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 14967070931) (lf 1071977669606621276) (lf 14967070931) (lf 14967070931)) (node (lf 1153058410315284712) (lf 8707583863400931000346) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 18143888187405) (lf 878307492130979886) (lf 18143888187405) (lf 18143888187405)) (node (lf 12819325087) (lf 8412670170690432434248) (lf 12819325087) (lf 12819325087)) (node (lf 6510321745) (lf 738667309266403340) (lf 6510321745) (lf 6510321745)) (node (lf 17249067233) (lf 87966299488288) (lf 17249067233) (lf 17249067233))) (node (node (lf 6509830173) (lf 1117010364661170262) (lf 6509830173) (lf 6509830173)) (node (lf 15570903238) (lf 806234502782550030) (lf 15570903238) (lf 15570903238)) (node (lf 57731273498665) (lf 6493920524759159963662) (lf 57731273498665) (lf 57731273498665)) (node (lf 3391797) (lf 122057602613296) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13423018118) (lf 3244399) (lf 8707863110767084290118) (lf 13423018118)) (node (lf 96768634421388) (lf 9371900838335818137628) (lf 96768634421388) (lf 96768634421388)) (node (lf 1761367) (lf 655411) (lf 1761367) (lf 1761367)) (node (lf 2007267) (lf 8781370836397368541204) (lf 2007267) (lf 2007267))) (node (node (lf 954862087519273109) (lf 107212987236382) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 1466535) (lf 9150485875051465343020) (lf 1466535) (lf 1466535)) (node (lf 105180088500219139439820828) (lf 7305550241306580729868) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 2072701) (lf 10335322138) (lf 2072701) (lf 2072701))) (node (node (lf 121506572181645) (lf 1026919680415924276) (lf 121506572181645) (lf 121506572181645)) (node (lf 141300197695665) (lf 9298185950421209350228) (lf 141300197695665) (lf 141300197695665)) (node (lf 140752589668512) (lf 8707655913298387664908) (lf 140752589668512) (lf 140752589668512)) (node (lf 3318163) (lf 8707854082677108604960) (lf 3318163) (lf 3318163))) (node (node (lf 1008911880453079196) (lf 1135032463510175844) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1925327) (lf 1062947928283119636) (lf 1925327) (lf 1925327)) (node (lf 16712016073) (lf 720654011073822734) (lf 16712016073) (lf 16712016073)) (node (lf 3375425) (lf 8191345257408394657840) (lf 3375425) (lf 3375425)))) (node (node (node (lf 3154370575) (lf 3473785) (lf 8781695136252470034526) (lf 3154370575)) (node (lf 105015240155279) (lf 1116979577059868702) (lf 105015240155279) (lf 105015240155279)) (node (lf 8120967255) (lf 135802974158916) (lf 8120967255) (lf 8120967255)) (node (lf 8121131061) (lf 8781442893991406600212) (lf 8121131061) (lf 8121131061))) (node (node (lf 2214797333) (lf 107214463729704) (lf 2214797333) (lf 2214797333)) (node (lf 3825541145) (lf 9371846805035894243374) (lf 3825541145) (lf 3825541145)) (node (lf 53332690034775) (lf 8117234002149041668108) (lf 53332690034775) (lf 53332690034775)) (node (lf 1153060609606910172) (lf 8781650062872800903194) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 86441664369572614550798358) (lf 1144021520219095098) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1859779) (lf 9298194966416557129828) (lf 1859779) (lf 1859779)) (node (lf 107598678076773038304280612) (lf 1062926485121695756) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3277077) (lf 11006509092) (lf 3277077) (lf 3277077))) (node (node (lf 88255274414894044026257412) (lf 9150593950447406153752) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 7315628109) (lf 1112485875721568288) (lf 7315628109) (lf 7315628109)) (node (lf 68726792429613) (lf 8560081961807954444302) (lf 68726792429613) (lf 68726792429613)) (node (lf 3293511) (lf 120959567364166) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1335435) (lf 3195229) (lf 140752387571806) (lf 1335435)) (node (lf 57727649128485) (lf 7822194192156302082076) (lf 57727649128485) (lf 57727649128485)) (node (lf 13893165199) (lf 135800692539428) (lf 13893165199) (lf 13893165199)) (node (lf 13503584176538449985582) (lf 8117459183229922230286) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1204243) (lf 878307490654584856) (lf 1204243) (lf 1204243)) (node (lf 11879702701) (lf 1026916379263352872) (lf 11879702701) (lf 11879702701)) (node (lf 6376104027) (lf 135804450734160) (lf 6376104027) (lf 6376104027)) (node (lf 1040503) (lf 1071938082557263892) (lf 1040503) (lf 1040503))) (node (node (lf 6862900449933387776138) (lf 878307491996762156) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 8523358271) (lf 9371954898024021098554) (lf 8523358271) (lf 8523358271)) (node (lf 9371954918370892693662) (lf 6493974566855176880140) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 70927023611969) (lf 8707655924293503942688) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 8191210140627843072142) (lf 1008922877850550356) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1646665) (lf 891811141905858572) (lf 1646665) (lf 1646665)) (node (lf 131407277777095) (lf 8707863078881247084556) (lf 131407277777095) (lf 131407277777095)) (node (lf 3424553) (lf 1071946878650286116) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1237127) (lf 3408231) (lf 1062970465587003460) (lf 1237127)) (node (lf 7315267629) (lf 9371783744745506291740) (lf 7315267629) (lf 7315267629)) (node (lf 6241820741) (lf 135801497845808) (lf 6241820741) (lf 6241820741)) (node (lf 15906709681) (lf 8117261028144852451348) (lf 15906709681) (lf 15906709681))) (node (node (lf 83418980840616371656237060) (lf 878307490923020316) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 828761849185206420) (lf 1026938369496236072) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 9224371956933029675162) (lf 1112518865231642718) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153058410315186360) (lf 738675005847797786) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 10477894764999764770828) (lf 1026916381881040942) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 17114325151) (lf 9150593976835685220424) (lf 17114325151) (lf 17114325151)) (node (lf 53332555735073) (lf 8191093036038052151308) (lf 53332555735073) (lf 53332555735073)) (node (lf 141304224751809) (lf 1062937480237973536) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 88521357631641) (lf 1026943869671735392) (lf 88521357631641) (lf 88521357631641)) (node (lf 647235) (lf 891811142040076302) (lf 647235) (lf 647235)) (node (lf 66527500738633) (lf 8117234003248553295886) (lf 66527500738633) (lf 66527500738633)) (node (lf 3522869) (lf 891809487940780080) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1269899) (lf 3342703) (lf 1062970465587003472) (lf 1269899)) (node (lf 129753983254668) (lf 8412724189696705167388) (lf 129753983254668) (lf 129753983254668)) (node (lf 122609976631495) (lf 14765416540) (lf 122609976631495) (lf 122609976631495)) (node (lf 2023635) (lf 738671708118220820) (lf 2023635) (lf 2023635))) (node (node (lf 5838659603) (lf 878307491057238046) (lf 5838659603) (lf 5838659603)) (node (lf 2023615) (lf 9371909854331165917228) (lf 2023615) (lf 2023615)) (node (lf 123709890928845) (lf 8559928838321111941132) (lf 123709890928845) (lf 123709890928845)) (node (lf 68727329366109) (lf 127553684439066) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 990878240020267148) (lf 1135014320561684532) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1153027620231119024) (lf 9150593984532266614870) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15504023779) (lf 9395896332) (lf 15504023779) (lf 15504023779)) (node (lf 3383707) (lf 8781650066171335786528) (lf 3383707) (lf 3383707))) (node (node (lf 303139) (lf 1135033563021803622) (lf 303139) (lf 303139)) (node (lf 1925339) (lf 1112485875318915098) (lf 1925339) (lf 1925339)) (node (lf 893035) (lf 90169483231246) (lf 893035) (lf 893035)) (node (lf 3522881) (lf 8781650074967428808752) (lf 3522881) (lf 3522881)))) (node (node (node (lf 927828394254614662) (lf 3375485) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 131404458745999) (lf 8264925058224903012382) (lf 131404458745999) (lf 131404458745999)) (node (lf 8120885273) (lf 120958292295748) (lf 8120885273) (lf 8120885273)) (node (lf 7852564565) (lf 120956211920916) (lf 7852564565) (lf 7852564565))) (node (node (lf 10805780631) (lf 116557561364520) (lf 10805780631) (lf 10805780631)) (node (lf 12416622745) (lf 9150611976940543574062) (lf 12416622745) (lf 12416622745)) (node (lf 69825498701855) (lf 8781316788803793485836) (lf 69825498701855) (lf 69825498701855)) (node (lf 70927023726687) (lf 90170691190816) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 105014166282395) (lf 1008913531800387648) (lf 105014166282395) (lf 105014166282395)) (node (lf 97926681079912863791333380) (lf 16576446515) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 130307766132963) (lf 8117459182130410602508) (lf 130307766132963) (lf 130307766132963)) (node (lf 3162395) (lf 129753378816036) (lf 3162395) (lf 3162395))) (node (node (lf 125906229502117) (lf 7895918118056491204636) (lf 125906229502117) (lf 125906229502117)) (node (lf 14832738445) (lf 16577200160) (lf 14832738445) (lf 14832738445)) (node (lf 13429788191944845393964) (lf 108861181181966) (lf 13429788191944845393964) (lf 13429788191944845393964)) (node (lf 3260747) (lf 130855172161606) (lf 3260747) (lf 3260747)))))))
set_option maxRecDepth 524288 in
private def p32649 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x964173823100a2077417f8204a37346cc8bd91b7880e101420991b5a2e638028d9d17b080e3c9c0498d5e90cb219432851b181ca0cec0cb51af8036080a8d6c01900fd1e464188790a357016c4fb519587fe016c8ca51a98ad217f266cccd90126375a8d3c53b09ad469626b881f100d468e0c891709093212443e8806a343115c24a519f87860efc1dc90bf0ada211c425887b10da1e943f38231000a0dfa3bac86d0ee946763bf919b90f61f8a858c109059e0a0a427d0bf0ada213c858837aa33300f4864514d895e45328cbc03d00a946560ab84f1117e112c22485ed07c9449e25785490e0a13a428b85ef8d56449a2f6c5ef0bda19b2041c05d0105464e82c904f082a412282cc40b081241628bdd17b1fe946466be80891c39459e2a69166a31f1c2c28e518d820e01628c5c6cf062146261bb866ca30f0c0c1ae5185a186211a8c1c3c1225946060808052a2ff1f543b5517b881a37fc8bd840922fe06247fc517f81323c9240fc87d103d45f6257851ca2f710346ff840522e945e634786f2a2e7016c8b9517780be029c86b517580ba45ce01e807ea2e3029c25c8120a2df0ffc02e806d82aa01b28b6c3cd079245ae35586a70a2d171e2e3837ea2d30acc102478590b61e128b3c7050a39459629b8cdaa2c70d4c1ac82e6a2c30f2c1e8908f85620abc0145067a11e17fa7a9c5370a8a3d4a830c5371b29417682e90610a5a14dc8375061a0ba41842929066a0bb14bc2a1853920b9457e0828056a2bb060c0c382e6a2b7083c2cd515987f600ac033908f0bf9455e417884e8a3f147c1ea851aa2ab03b423250ed8d4e0ce4876470f8d4e1c3a8a9c2ab018e0bfc161430f855a0c3a8a8c1c700a1453e68f81351e3145362a584ee9007200c1e3514ba256201a187c337061d1aee35286baa2930ccc1af51478d4a175c40a46bf8d4a1afa8a2c05b00ba35246f5808b1f65450e00b91418606014289fc87d1091429e35290a6a1df43bc15b513d860e429a89dc05f00ba0cc40788196a2730ccc39c8364861b0aa4086830ca26f0aa418648ef80be017416882cd032d237618c831f11ba1efc47748899116222289accd1012a37c2899c5d700a944c62558171022944be0e78362a25b028c08a512b90fa1f92894c11521221d82893c43308cd44963b587d50fd9448e413887b10091ee643a87b88f97222c3e5512181163cda71ec1351c79447e6ba8e17011640d288ec05f0629446e7258cf1025a38f22bfc57f0cd9446602d8d8f04823e7287fc68d21fd445e06584eaa2230c6c1a2509b8592426c3cd47bf867244423aec75d0f7d0ade15382b6a22b017c02d81cf02b1444e15582fd0d220b0a3d0c8610f41444602f9085855a4212887c6110ded21ce43a8872a21b1b44386510b840a097a884c6290509441e02f90f3855a43ca882c6cd0de5440e3d0886110ed4406308825ca1ff182c37950fd821a3aca87dc7b710e106760728331032d06660cc82dd033943e671d81351cfd43de34886f48fbf1d743ef50f58abe162a879c32d061d2106430884090c71a9434583010d711d7e3af88630ca143c62af85aca1df1f643dbc8830f6d43b6368870e8f831d7c3e082c8a1d70d1411490e98fb61e7e43a879e907b222c41e477d8cca0b9a3adc75b0ef9439e15686a70da219b248cc91903da07ac4ab4919924e07bc48c42c185560b02162c2ab0589438e02d90e321cb09041218d56a1c7016c7b882451a650a1e366870c850b0a1416d8286a1c3054c0ed400d87ea00340048001088e04f41be90dfa1b602ea86ec1e30439436e3f490d990b61dda86bc4b502411bee15683110cba0b9a15fc2ab057d1bde37d86550ded0c5615686cf0629243e156830e920b1a3c37c48ff920a243c24188fe956b1a9455a45938d5208542b285aa8b1b163432b859286cf10fc2218dbe86c70d9c1668362a12f0f1c03390970ff14356349858aa1a7054442250d18192211602d806c86af0d5c1a882e68b8f1fac2e387578eae2112867c05b04aa100403750cd9096432e43687e695830b6c1af49f787fe055c0364815860a1afa3d9c7e510fa205222ac27105921ecc43a87c487370dcc1cd444f889e196422a49f58caa198c22649f1849e01ba4f6c9ed13e227d423689f6957b032c2284abb860e1afa55ac3070d7927ce4f98ac1158e11b455d49f393e62af42388ab693e711dc2418ab493db27ac4f9847113d927ae23b848313d5432602e8080a18f08642af85aaa18b1a1c35b50c390f61e92860c36b0ec21f8c1be843d00ce04a427850bf87e615b42fe50bd85fa0d8285dc85b104542e61b5857306fd42de1b583f30ae600d41bf50b58eae1eb2859c5e707c942c641787eaa15f040406750ad806a0dac1bf81f721571fac3cbc82f0f2d1e9e43e87a6a153178c1328230a14f1a1435d50a5806a087c2b881f4a1470c0c1b250a190f61fba84fc01b00a942762ef85fca137222c3e050998f4a425e43d87608e5f0cfc366872ea12b21ec3b6509381fe0b9a848c87b0efd423e427882f0ed11e564368794a11b15bc2fe508b899a19ec371472f8d4e1444397870ea11303040145087867242163688312a1070c0c0e581088c5b1a9c3168b49843216ba4f7c483091e11dc4f78b49210303a42324b658d421a8c5b2507f86320c6c579507d85d20d1a2cdc55b0b35) (ReplayFast.packedGroup 6 0x1ffe43486508ffb219c328455d90661572256c81b09590f1e3ff83c68ff71ff41e347f98ff60f1a3e4c801078d1f1e3fc83c685931f2416447c58f8e0b223e1c7c505911d463e182c8802b1d4400a47598eb200523aac75500291d4e3a980148e9f1d3c00a515580be01740cc514787e6476289ec147108a0f3409051298d4a44f2878c749228d435e21b9154850f1a9c14350c78d5243c2862c05f21ad420635290c4902b1a9440a4b658d52431a091c05f0245047e02f811e824b017c092412780be049a1cec373073901f602e807c810b0174042470d8d4e1c32090c05f024110ee1ba843a80e3016c038406b80b601aa35ec6a50d791ae635286b88d6f1a9435b47118d4e1c42057c2b1015d0b0e15582c28b5b1aa42d64b498d522d222d7c6a90b5d16a635485a88b571aa42d5439986e60e620f3c2af03cd01fe02e807e80df016c03748dd8d564202231c6ab08c511ae355846a88cb1aac23244698d5611a2040c4250101216618e88dc905b1a745b240ab8156476a284c61f0a1221643f3c85b1059044e09880a32252019a055d00901563fd408981290edb475c73e802b008601541cf83b51fce401c1b5876d0fce21b4425824523cb177c85f51e38d6217228f0c2e70206477e15d80ce896710741f244b1896612c28eec5690405044e021876b23ae044c73e51d78086474e0808050a21b010c089876b873e0152089cfe706d600ac80483fb0ed502ae7d98c5d18b201b46af81131c02017401e910d025245ec73e81311db205f486b807d015609dc13982e723a3041c028510da2f639f43f7910ca2f704048d1510da21a40240368d5f07f60db40158fe7048a019c892876ca21b1fbc804806d1abe054c73e8fe700560fec1b6876a948f0f241ea84ea93d309cc86e489184e60b9a42ec82f10b91dae12280670ed61f543f6917a8fcb177c12291588e531bfc30f41138226153c7d9835b00720db480483fb1fce00bc3f787e50252075c0ed81011cfa04c42218ed906fa06043f1900510f6116439447ef87463f9a3f2cfe72012475c32190068227476c7f380732012044c7d983a31fce00bc094803906da40243b687e310f61fbc1c68459030a152c802476d87e60df421e84431cfa146e080876c830b04a462e8c5908ae116480284af0a363b6409881851cf9146e02f818103ae146428d8123069e1084886477786aa1d8e01f89e88227044c706876300da334a3b1ce0107da37f41d0802f0a8610b4403887d0ec6474a089ca470eee0e7c01c836d02260fb4045806d1ab635ac5c98b9523a210b4403880510fa21ec3f287ef071a11646b1854b11220df40198cef02a6061608081d503b601440c5818506aa27a602082e69123110c2398cef02a604044f4476da3ba0342116c0f503a9044e3bb91db1fce0e7c01c836d045a21ec08987298fde0e32089c36d1fce08b443d876d007211640899004845b00bc1f9876123a5044e2a584af08ae3f9c01783f3201a214c8ef8077045a044c1e485170dfa474c3b4876b105e1f5444887ed06fa10f4238846d09da1b5c39451df80f6058c28c851b08421bf4805877f8bba187a116c54b095e3f9c01783f300ee044c275843d23aa0df2089c77f0e9e00bc0a481531db239f40518113045a00528eec01900a1291e7d9808b00da35223bbc777148e476e0368d5ea3b30dfc8cad0cd0bf9291e01c877706da0fb41d3806d1ab635ac8e8842d100e201443e887b0fca1fbc1c684591ac6152c5238153232a33ba036c05b07fe01b23bbc3fb06da022c7f3802f0746427c02c80f5020239f4221837d0fce1fa4436885b0eca1ddc03380bf0472093415982011eed475e01783fb06da15b41bf91d58fce21b43b291d3848a019a8e8c5431abd020602e804704fa02028e7c2fd0606033a8e6c18d05cd12c6258866ca327464c207841120c9472e18182fd01a51e0643e8780a337017425c8191233547268e38d211a1204bc6b051c7a38e04b409d8edaa38f3ca409a8eb2a38b21f43b14c5f98be318417351c386ea0f928e0c239217d46fe7f486dd1fe546e625a83e4a2e3017c8b85087855a421a8d6c97f13161c6c4c348239046216c3f4519ba35a04823d2d19b0f4946de1668282a36715a410251a3807a0142189c2ad066e0c4a55dc6a51575213e156831286230ab418843bf87860efc1dc884ea32b00cc8bdc44306f91eb68bd8413081e101c20287ad1c0240140c4917488cf1aac23349f783ae0754181835e8f5b45ec2039009047e46cc8bd840708263804793840f200a1eb48ca89f720054656094805d025e04e476c91a31cf927de20384131c020174793840f200a46dc0c88ed9025627da3d6d17b080e402420790050826380420283c307820ee48dc816303223b643d691950bfe211c43d877f0f4a045400791bca32b101c80184131c0210448059009080a1b74806919904c23f9c31b9195200d46f68cc91bb84c208c28cac3a5233d449e08280508f5b45ec203840f200a104c70091b903223b640b191b300ba40241e183b90f5a1b5c2ff884710f61dfc8c189f793ee39f23d6d1b307fe45ec2078407200a12bc2098e012372064476c8193032a058c02e8f270822402c8048c5d18b20a2c20283c30772449c80683630686465473e91830efe1e1c43d882f108e1eb42fe8569007a4664037826104fa)) (q (ReplayFast.packedGroup 6 0x1c70080ab200640241fd80131f66092c0bf90090156400c0038e010696479c805417b82f640321a5c7611c020fec2ee91750846107c8028ff5093e27c2009c3fb2316402c122801302ff22f48c940138bba315c62d876922fe455c42e90b50bfe17f436d86df02fe098430f861d0ab608c41198013064a200c2508651094a1f4c89b417f80fa020c02484231fea40141b6849f1005001e05590032012001c1e184190826402c7fa888b048a0fec1c885ff10962144865917f117a39f4080804300a60e7c7f3802f087e0df2003c007111505ce0f18028800f40240b9824507f6132c1a580ab200622f473e810118b231740038129026a3b640c0817f00a21d8c1aa81db0c761542003c3fb117a39f4080816318b231740338003000e00b47bb8051003203bc02083711db205fc0a291e086e312948608114869702ac804876120060fec1b881351db2177c1a5437187f6177c1b844cba01205cc05584cb11160fec1229003117a39f408091ed23ee04a48b8855103a947de1fd91f2911f1f4c44751ed87f6091445e8e7d020205ec1ad81d903a615340948145200a019c76c8003000e44c4860c7850bbe0f1a45ec13d0056019a265c4cb111522c62d390dc9107111c1c144cb82e602ac801900907f609142ef84ca8ecf148c8fe44cb8ed2455c2ff83918dba18ec806417b893a127c435900482e702ac8019009201605ec0b9436f899617fa0bdc5dd07f6316462e836f025204d409e8ed91cfa05fc0bd80a700c60d2c080884700a217f402091e111063dda1b7c36f07f647e21b8c16300220d2c76c436f82c617741fd876106963b6409a801086970604802849f2181004684884a5002204520b9c88b2012402c055900318b231741c8876702e60dbc09e834a86df0fec62c8c5d048a019c015834b9cfa04040e9834f23d905ce14585dd07f6068c62b8c5b0ed21d848ab90b5048a17f42ff86790dba1b6c806835b0a9a401424f87c700260dc41b786510fbe05cc09a813d1db239f405391f7023d05ce45888bd02e60d2a8fec44109ad004600887c68ecf40241fd81290ece47e612291f380ce00bc7f348758b2e0e3a3fbc38f0c3a21743fb47678252148c804900b0bba02ac80183fb0ed21d843b39157212242ec43a85ff0dba40342a69005093e1f1c26b8011088244c473e81451db10e460559003201247cc80583911fea40241fd812923f2010c1228067005647ee8e98e7ca3f304a480590090bba02ac80183fb00c21da43b0876522ae42d43ba88750bfe1b74806835b03b203d40808e7d02be00ac22080bb013e003c00887c7093a049c8fbc30b04690e4680480ab20060e448f9c1d503ae04041ad8e7d201a1bdc09e86dd0a72298a8b8c135027a3b648b88e7ca33f029c090439187f6316462e812907220914033802b1cfa04048f581d88eef0d3c3bb439180720db42ee83fb0ed21d848ab885d21421f1c24f90050722165c8038245110317fc36e864320190e4630d83910dfa115c28f476da3ae39f2055c0ab080a40241fd887523e61db4700818902fa401476c840f11023fd473e8049020243240298261073e0ed4803919f1fcd47d613d90c8a3e702ac202876d22cf45d4700487da2ce0df23b6c0ab08263fd443e876d201147ae1a791eaa3e31d8c02851ef8956044a8f6c1d323d71ddc02851e982623b62081c0fb02060b9a8f3c42522e9462e13d8425010502ae80483fb10ea462c70080ab23b305f476c8881232745ec73e40aba3163804055828b2326153c8ba84250c91466e0918ed8a327462c70080ab051621f40eb9175007a0f241ea807d09de0cbc3a189f6a31f107c0248084a317022405545a18b4208728c1c38306fa15b48b3c39f21ca401a8adc5df221b098c11950e58b3e0e6a860c7c720fb0dac7f350598462002c03d4abd876a01624f5c41f009201fa43ec1531cfa052476c802b025240241fd887500ce1d84848887d1f6627ac202918302c645d40448e0093d704a480483fb02a639f4015887500ce1d840a48ed913d6380444091750846109420f900520163fd425585dd13e30db43e349eb90fa222e0448fb2910715cc7f3488182c6062408984ab200921f6094900907f6054c73e802b10ea019c3b0909102923b6414580ab2306058c43d8e01082644347fa487b880a020c03f827b0092402c2088ff490eb0914804486d87ea43022e3c36b0b8d044e015811290d710848b348698842463a433c6a122b5219611d90e490c31a5c55e485b80b627c2381c48f13d5166e350859a8b3b1a842ce437d86d60df21c0c36b07010e0e1b5838286f70dac1bd437f86d60dfa22ec6a308b91ace34e86b28d3f1a7c38147018d3e1c021c8c36d07210e2e1b6838a871f0db41c742b5854e0ad215cc2a705710e361b6838c90a70c6483e4839855a462a418c7d523251f86211919a8fab101c82c47d38fc21f4a3d1c7e10f451f0e43a87c28eb31f543ac47af8faa1eba3ccc7d50f311e263ea87888ef71f543bd47f990fa1fe200ac87d002912b641884ac8f1720c43c5483790c220e23b8c8610ee120ce4418864905f220c4404827910620da3e6c8830f991ec644587b08f1b222c3c6455d905e157240cc85b10311d4e4368752902f21b440b47f390da1fca3e3c87b0f8d1d3e43d874e903721ec429480190f6209a328c86b0ca1) (ReplayFast.packedGroup 6 0x1a61208f76800f01a420280071abe07dc03c8e01069605fc0c4900b200a103c7fa804923ea035c15dc25900d5035e62e8c5900f23804034834b02fe402c040818720120ee41e084051102400c0fb8fe702c605f476c8189200a103c7fa8049091a39f408190c923ea3ecc11f826122ba0f0c15d80d7087a0c24423884b2186432c118800523050c26804806907720f04202888120063f9c03c8e010696058c0bf900b02fa3b640c49005081e3fd4024848d1cfa47d47d9823f01020f0c62c8c5d22ce42fc8068309200d123601984470ece05c43c1856d219621f20b8c1710ecd01e680480071abe07dc1b78069082e401403c81811db2058c2098ff50832402c7f3888120060f0c1e0848d108e42443b3876c891b459c85f900d0c6e401a1c8c24f00d501e603484131fea1db480480071abe07dc1b78069082e401420c900b1fce220480183c307820ee422380791f66098c42283cd10d6403436e9167108e213486190bb046613641858133233501e644090031fce111c05880690832402c80483910c761bdc03c844f15110d2e1a5806886e300cc51541f7800e357c0a38ed902a239f405181291102400c03483c1077207dc0b183550f0642443ba90cb13e107de03481f71c020d2e43d89eb0f5a3eca0fbc0071abe051c76c81511cfa028c0948881200601a41e083b91fce00cc22381f706aa1e0c84887752196207424641f780f201a2077c7050a2d01a61b890032012001c6af834b1c0203bc7f383f306d601a40c4900502fa3b6425585df06de200c3fd879921961ad40fb8f768d6b03bc0038d5f06963804034816302fa3b640c4900509560dc48018fe706d640241f985df078e1e143b38e7d00d621141e487c922ae1fec86587f910aa200c3d787e706de060c0c38c5918ba093c7d99167217e4034803876f022a0c2402380812192402c1308219215218742ff84d309a200141be8507073e0e1c1cd8ff48613060c0c3915d22c6040c15d86b506111dbe62c8c5d013e003c8f090a90102402a3b3c0a3026604521b8c0071abe0d2c8b78e0081df01a41a58e01031240140be8ed90956001c6af8163201205541aa900307ee1e142ef907d078d03ae07580ef00510d2e0038d5f00d2058c1a5822d20120fdc2ef8fe706d6200c3c483550ff6432c3d787990ff21dbc1b7806b03ee3ddc1278fb304c641620fbc3f7006a15cc0ef8883070607dc73e843d0566040406b436f847201aa1aac129028e054476c912d1cf908b6252849f1db20604802417b82aa0ffc0384069800e357c42883c900d246d20b8d19d110501a642883cd1fce0dac804834b07ee0dbc2ef837100d20d547d9826302f6456c118830b0016048c76c84a5045a1fe43e38e7d0ede211c080807b22ce07540b8900d0a9a4012116c36b0066111c099822c82f70fdc86190b5108e1f248b3817a845b0fdc25280a310061f1c3bd881d01761d9c1164355800e357c0358fe720120d2c1fb836f049e3ddc01a857323b6220c1c1837f1cfa10f41cf810101a200640294069800e357c80485df10a20f347f3836b06960fdc1b78129028e05440348ed91cfa0d5425280a3088e1e243e39131103a401426c886b0dba40328f3c1df0461476e1fb87eb22ae0e4430051d98fc612943e34851a012177c7f3836b06960fdc0038d5f21a6211473e8129028e00cc2238ed9094a028c42851bb8a4a135a8c9c043005145c60578028a2cf0fdc36e85fea19b42841c649fb879221121b7c0071abe0dbc70089fb025243324fdc36f1c02001c6af89fb219b21141e49172a183129424f8ed90fc240124fdc36f1c02001c6af89eb1fea0db4804888120060fdc80585dd028e054476c8e7d094a028c40187c70ef61f8c4f8c81d1fce00cc223848d8176135c246837c9103001c8ed46db8ca208c2250c81d09ad0dbe804900b069617740038d5f09423ecc36d888102523f9c1b58845079a27c476c81230616456c1fb90c3216a211c1b787c893e30dac09483f718b2317425281330f8e39f442381010bfe074c36e900d06b20d4c8f8488191021b6c80584a11f6609a4804834b098201cc0038d5f1fce27c476c913d014e39f422389fa945717f4866888293f70a142278a2c93e33f9c1b5900b1f6609a41fb80730bba12943fc87c710aa211c30f85ff0dfa1b74806884507920f341428a0913f60a6c0b88a2b200a1d2c28e4881a012402c1a580071abe051c76c81511cfa028c25283f70bba3f9c1b58033088e214640187c70ef61f8c05d837d01ea1b7e1cf80588db7402c1a590090bba0dc2250d0090bba0d2c0038d5f06e20fdc250806b1fce093c7bb826f03be15cc11891850bf912860038d5f20120fdc2ee81471db212947f3836b0f8e211c85f84a1200d19463d78802899715cc7bb44a1a0120fdc4404371800e357c11c8fe7094201ac0a88371006639f2250c12900d50dc61b5900907ee001c6af814702a23b6473e84a5088e1f1c3f1881d110617dc26c43559fce0dac40184a51db2051c035434b800e357c036900282ff105420c900503123802055c1271db1004e1378230800f02ac801900907f6001c700824500260f041e1840502fe06240be90051db2103c09a8ff5009247cc0be8ed902c61da43b090b52122045400791bb219105fe0098405000e459a009d009000e380412283fb23b2))) (q (q (ReplayFast.packedGroup 6 0xa28edc169095604528e6c26104f6402c8e1c5e3046146ee212807e90eb104443a51b9831e47328dac0a7233e13c4092818f1071466e6af8007010e3c9a8c1c3390da20c428b3c1050ec5456e00d8204a1cb1f043cd82288f330dcc3cc400b8886002a83ec04d05cd003605180ba801703dc05d4007800e002c0068a4388022112445c41d21c91d5685a87548feb100412a80708f33179c259400d9116380401e800d00a907863458798801b00346af800b000e0e7c1da8fe71fea00bc1fa888b1c024164802840f08b2290c07a810103c239f43f187e90886428486c8819092a0e3429185250a5e0024801900d01760ff437681310fea13ba521c88b23463802445cd5f01123ecc006863f000d01a622c85ea801b00348cb800d200e357c0058e011fce41f408083b1148601a44454a439fce39f42219003089e04f45214069801a01a47fa818580860152034c00707fa456c6af8e011fce0fd4017900720fa0ec40808e7d08860df43f6917f0fc64284005841300720e3422c8069200a019c8a6854b0dda06128adcd5f1c0241f400680071116041c08082512263015400d8588a127033c34b80d0a0fb003402c50598312108c8ba49f1884a02048ae9174801b00341cf8d5f1fce00bc1fa89f1020239f41db844313d60df40b1818902fa1f8c8028ed9212228ae255835493e3468c006488188ae16541ce487b884a47d22f5c4110b2e0e2a006cd5f1c02003444540aba24a0dfa00ac5eb0bd219b2006c39f200e0054801800d01560eda1ecc0cf01a20a2634b82c08157010c7f38d5f005e0fd48038f770ae20dfc3f6917f23f63f9c1fa8069117900368018d5f1fce0fd4017836b1c020e7c005800704a218d4805826f01563fd4021805101ea0404083843f1cfa113c2c4837d027a0034516802303ba078c3f1874f05120cec0518335023e3b62055cd5f07ea00bc0554015876e010c8e98e011abe3f9c01783f5076e0dcc1b5839f000e39f4221837d0fd61f8c3f487ed216a43648bf83d9002a3ddc440887b201522061fe8fe707ea00bc2f3806900ce04c476c805f2371005673e80431abe002c00382510c6a014480580f5020e106413788810bc61f1c24e858903ba005411b8009061602ec09291e88b130804101858905850f666af83f5005e0e7c221837d0fd243643f187eb216a0dac20e900b07b221ec7bb4015a12a1d3c03d80a300290f6620d9005083a402c1ec83d5080a010c1b9800b000e0944137805101ea220401481dd0bc61f1c11b84ab0616049476c48818046027c10082b3017921f622c838c90f70904009c5e303be004a435c4b10cda17ac1f245bf8b7e2852428c7f9105121362f187f88feb12d476c47f18cce11920fbc41103ed1e6618086ba8f27008c101401582c600523bdc1df1eed1de60be80848dcf1bbc37384b1238619b235ac33510710d56098912c802b431476c400b800e0054005840102aa05448018e7d219e01bc7bb82531f66077c1aa8ff500860154018839f076a3f9c80383f1088e4294855837c86ab002c00390cf1eee100403781df04a63ecc0a88e7d0062051c76c80a302aa400c00a81290d6a380401e835500a603d40df9173084a110480580bb215242d43bc43558d6a38041aa800b02a239f400390cf1eee00c40aa9003073e3f9c365c3f10d950d560058007219e3ddc200806f03be094c7d981552006051c76c84a5002a1fac3f190b5212242a41aa900b02c61d4e21291728d6b0db40058007219e3ddc200806f03be094c7d981511cfa00c40a38ed90146005401c874f0ea61e4c3d490a920163f9c8528631200d160e20f90c883c3040473e83a3006f110c1be400b9abe005409480371c0200f400589eb037e3f9c01783f500ce1d94865858300a5002e01b8e011abe00540948ff51fce00bc1fa80670ed21d843b2917f216a4284865800b201610948ba81bf2345002e7f3836d002a001c2f88c5718b6178c20888030ef60984118800b03be1ad47d983a308220db41be837f071e165c0f0477b807a432403e842302fa40142558ed88eeb06fc02840379abe00dc4454583873e0df421f8582806f001c31a80368edf0d2c028476d8ae20dfa01bc0150252001c80585e3083209bc7f3802f07ea019c3b490b5046207740ef80371eed1b2e223837c806f094401b4583888639f40a990028aff160c2bf42338abe16aa0f0c67f0bc6104413290a9100608cc0f084310d9615dc41b87fc8deb1cac37a44338866119200ac00704720054200806e8e0b18fc2c7417f8f0a0f1a00ac0071abe0054700817f0d6b00f40288055037e27ac26cc63f076d00566af8015000e18d444540159abe0054034448d893e135a1a5c10721250c2624f91ba83ef15c41d281f6845b42843f14037840608042b485850b12401c8a9805100b200dc021839f1fea07de1bf85970fc642841c74015a0163f9c1fa802f047204a4003823d1f6618fc80381f702a6052473e8ed9014600547fa804300aa01441cf80f50886437c1be41f7a00e3f9c003900301563fd40218051039a0404227843f0c82403455d85390d622d42055c03904de178c20c836b002a0e942cb809f001e0e3c3f887a70ff208dc24e84a5045a0c2c0554015883200e41b583a50b2e0e3c3f8912b002a0dfc0ee91dc82ff08f47d940d78fce1fd203cc0cd0585) (ReplayFast.packedGroup 6 0x2c2cf807b200a105c21f82688b3f063c1f891ab200501ee03d87871fe909a60038f2702ce063c046806f1f66093c6af877b1eee402400880350ae61f8c1c1407b8ad6400c25280071e4e059c021841b087e426440e8821212a42448658115000600241be839f07620e6c803859f20161064008807b0ef609a47d947878ad6400c0038f2702ce063c209808d00de3ecc11c824f1abe1dec7bb9009002215cc42385fc8ef7063c6af85df201115ae00591ab031d15760ff82c08997177c3fc44a3a2e60cec8cc40a1884606548b9400b81423fd4021876b001511762ef823f046105c62ef8230814b056c42240a19fce0e8c005c18f1cfa3f9c01980071e4e05c47fa800b099627ac422816308861dcc76c814f21b6400c802800f87e21e1c1be400b82e23fd40218e7d1fce00cc1b5818f000e3c9c62b8c5b07920f9c1ff9003088e1b2c8fa87eb0fd2436440c90bb01ee14ec00580bf09ae136c24a800f014a02841e284a30cfa115c22e839d073220442ca83b51066401c2b5855c8997001c7938e01031e3f9c26583f32012357c43644cb9c0205c47fa83731cfa3f9c0c7805b000e3c9c3bd9209200647d480284b908360f942ed886d1cfa063c019836b1abe216c03790091eee08e42655209a412063a909c00f04611dee73e8fe70066001c7938ed9014611220b8c18f1fce39f40038f2702e21dec70090db200a47d4801921187fe48260a78844a3eb0fc422386cb0f0f208c246477b82e2063c7f3877b07ce0fc4422814f20051dee7f38e7d031e001c793877b07fe10048019009088e1b2c3f490bb0f0e402c0468fb30c76403436e854109b51e1e0038f27031e1dec1ff90031fce39f422386cb0fd242ec24690050072104c3f190a1071a115c84a87eb10ba100480483cd07921e1a8a3c2ef0d651e1e2ee8413007209bc03d81630a421bf430f477b9fce39f40038f2710da063c037823900660dac6af885b20123ddc2ef84cb8ae6451a0b8c0071e4e39f47f38ed902e238040c791f507fe132c90491728997063c0378fe706d639f40038f27080a108c21290052016475425587870f0a42d42f183c707e6402412a877b099547d60c78e7d1db2028c7f380072006056c36584a5108a1f8c1e4909122e6058c08a51db8ada451a265c239031e357c8fa41719cfa3b640518fe70066063c0038f270072059c0468fb323b60f9c1ff84012006056c80484a502e20e4426551db831e0dac6af885b2012476c7bb520f8f4a0dfa904c1630ee7028c019800b08921dcc1dd9091022948161f9837ca3ef222c80351db87e6077c2b987590fda0dfa8eac0a323b5469e36883390e19466e19b81248d9700cc36550db884606448b94d5f84a601ba522d0bb078d21b60468fb2831f001c7938c5918ba357c8cd8e01031e107c43690db025204b409d8ed92006029c862818d04f629147d950dba33638040c7841f1abe001c8fb8f26a13310fc8d350978ae64732522d0db1abd21b66af80071e4e39f409b919b1c02063c20f91f6831f357c8cd8e01000e3c9c62c8c5d148a04a4096813b026e3b648018e7d014e43140c6818f240a09ee01e92091121063e6af80071e4e291409b8e7d025a3b64053919b1c02017401e83d300520774212900b07923fd409d9003025209ec7f383a3096a049418590c5031e00b441c82410bc608d4861886c948b357c84b8a451abe001c84c8f26948b357c522909787ea3f9a522d19b1c0210948058423200a10147fa836d1abe09ec5229003093e425a522cfe723363804211900507aa47547fa8d5f000e3c9c9078ed9029a467c0c68469074614c422c8a59148a155c1db80930c863eca907d19b1c0210948058423200a10141b68d5f04f612ac84bc02d0482178c84b520d831a063c905c2e7241304148d1520781e211a28eacd5f000e3c9c8ea91f79fce0fd484cd099240947362ee85fca13309ec0ef8d5f04f600b48cd8e01007a43241208067213247328ead19b1c02108c8028e7d1fea357c13d802d000e3c9c7f383f5074603dc2218531234311643d9c37d0f661252250c4a523b614ac84884a084f7357c62e8c59233638048ea841f04f647cc7d990db800e024c793427ba336380473e91971abe001c7938137005647dc8cd8e0123aa107c1b9803d00ba0e7c1da90db1fce027c07b844307ea00a41be87e9012620644f590c91f66064413d90050b2614c48d0839ca3ef466c70091d5083e357c0038f2718b231748fb91f3240b024c7d952038956480620a87c6a3e700f48f991a2a1b7357c01580071e4e0e7c86d51d59eee466c700803d00ba357c0038f2718b231747fa80931f66465c8d1839f23aa041407e8891080a0f4c21190050a6211644158ed923ff029c01481e305ce063c13b807c905704b425581690a0e20a441587810fe60454004838c912301fc44890c8a3ab357c0038f2701263ecc8cd8e01232e475426c9008a3ab357c7f383f5000e3c9c73e81370056466c7009197073e110c8ea837ca3f70edc8cb51f985fe0b0a8fbcd5f000e3c9c73e81370056466c7009197073e3b6405190db9fce0fd4224c4430016436c1be40ab8156019a00ac449002947d68548fb2a3e701fc864810501fa224619d8890a3db10dc233448d8a5612328f4c14d014e0492369c3e5024a1b4c18840a98152117c21d51dd83fa)) (q (ReplayFast.packedGroup 6 0x3f9c15c44b386e612ca935c049083e0e62934c30306c1499e0748466a4cb008c102515ba2b60142918c413246138d6270868f0de13866288833f0e21379e70c8de11bce15b46f44e199c3215c42b98e349c3338642b78e16a4c71a7417d80db0f8549862328702a4bf0fcc1f48d8e9c57032c715445584221152301c0e701c600a22fdc5fb077a180a5c7cb81171d49763c2880aa4b70fcc2b683af06fd49666b3808b1c11495e69a808b1bbd2e3e61e8bb901162e3a5c0cb810112025c5e04b81974602445c052558ed2019a2d2c5a5073938ae34b82c49bf337e46ab8ce10122363a6fcce2b1faa022c6fc4e2b812e02247155253849a3d92928cfbb048e3dfa6a0cd410ae63692927c0911aa9493604b8df6a497492c6c683e91ae9492e1fa83ef2069492636191270dc620bc44650e986360a4410690e8a48f02447db5245881214b421652438066488a920c24b049234d28a3c677228d27b63e5887e8e0727b4381924108f211cc5a85241969612145af470389121c0c23f8b46a47f177420587c689e7127c20487f8871f00e41c744ed89da0f34279523d8d9e0c4a91dd0bb09b520e60928839024148e640087e2a46f45fc42f506787f6419c033523582924312919c459246300e41c6522f882a178c3944767894a1d9a412c44106111e263c48824a45b1d84033522b887e48a61be882309ad489e21692258996201a8f5c10123d5488e1f4837ca4430edc02c521f8bbe08d24fdc9fb233143a617890e89abf10046af521d884a466290dc03d10f5486610785b7044d485e10082030ba2218a90ac627043216aa909c4b902454826014908f04260b9a874c22921d20d328fbc60d0ba6162a8f2c3290e01476e2d9859aa33709fc0c380828f93127c1f587c891170ed4021888aa3170ffc0aa84eaa2d31b2489b515f839e0d822c1c0490b05449e3618700a21b1cb419e8629050d430618f8348a173195432c850d08ca0b7438750ab8c4a1c4284ac69122a50c4e08c8312a0131b343875007895e10841f250058a4e10b2801c24f00e13ffe29e842c898b13142fc4ff589d613cc24e86d70f8e211c2ff4fe78f421eea7d9d19b233d20e619b88389e4f0f7c275415782ae01c276cc14b233d39f636b84ee81df108407743c7878e42ec26a4c5d828a06048cf4c598846062403f4811a2d202f23f7c7c710091e96402842c831f10340c7455d885a105e3f9880886df12943fc418f880e10242058f251ffe3ec46ff8ff90312462a005c095000f105c0218373031e002c094805b000e3c9c62c8c5d06de0e7c80283c9079a0ffc1cc839b200604e40978e7d1db2467c05380f10052049410a833722be0b9a1b7c41700860dcc0c7800b0252016c0038f2718b231742ae8fe7200a0f241e683ff0802400c804812f0bbe3b64053919f005204940ee830b066e0dbc7d9823f046a430c42391e5200e0ed48af8399073603c42d182e686df177c0058129031e0e441b78f77046a00d43d288108abb063c0058129000e3c9c2ae8e7c8ca30dac8ed44178ca23fd43f78416a00b063c0058e0182522112436c4b9033d19467fa836d031e002c094805b000e3c9c62c8c5d007a21141e483e707960ffc20091732332400c8048261027204bc8608e7d1db240140538fb300521eb40ee85df0ca21172408c3f32171105e70088111cfa21b47bb818f001604a40038f27108a46ac03583e7079a10047f390030472402401a812f0bbe15cc76c837f014e1fac09290b50616105a436c00b0252063c0038f27072221b2408c18f001604a40038f270abb04e4801816d87fe2112008c6950ab9002e008803d00a200440c7816d001621141e4917302c6128c8cc91ab20063f9c40883cb07ce00f402d80071e4e316462e810501fa0b9c84c8213103a00a4848809f014e045476c500584f603948d14811831e0ffc80183cd02da004400584a5093e3b648028191233d05b6008818f0016001c79381570296400c76c8811200a3f9c1f8816d232d316e42885069023063c005801100b6316462e8423007a02848b99199032620441b98c5a90230044005818f007a055c801814b1db212940038f271fce0fc484a9009219e3ddc01a8055073e10fc4085095831e002c0ab90031fce0fc47fa836d18ba3164008842322e6064c13d8fb3233209840b1814b1db212942f887ad212a08e42b5c5df10061e243d7856aa12b317462c80110016063c050842322e6064c8cc803d00b601bc1e58c5b98b6402e89382e698b700f410990892345315e85581f4909b08fc8f24811a132208c1be4787882221323bdc8910b3f064c03f456ba4260452250c42300fd0e0e01a85730705105e0c78235221a077c7d983911eed01ee2ef87c6802301ec1e6800b00223b64053818f029604948cf83371c0210048048fe707fe400c0038f27087e02347d9839106223ddc32a866113ea15cc2c88a5082db0e7c21f800f00061282008c18f00f60ffc80184a5001638040b68fe707ce001c79380110832104c8058ff5008610fc84c881d10424244865811500060df41cf83b123ed00460c7807b07fe400c252800b1c0205b47f3840120120f9c0038f270bbe004440e909882db001c793816702da3b6203dce01031e002c7f3807b1db209a60a5884482db063c0a580071e4e058c0b6919f0972401203dc56b2006) (ReplayFast.packedGroup 6 0x23944c082c50c664acc8a242c58f620b144e848e58f6227443a482c48f63019447289d510b24514477898100ba450c3d88633050a24fc14989088f630d7c19989d90e2a1ec2477c723256618cc3d848e590b201943088927255e4512453c08b1bd50b1600b8051058a015242cc06507c60f4442c86150c82229a465c6770569229e00f82031212016c02e88a71302214c48c92571eed229e00f82031212016c02e8341054a001c3d8910d24ae276448c871d254a274242cc06510b22754320863f0c6a0a8c4c088a70f631ec400348a78e321c8c4ec89d10d6e1afc32a82cd0e192166308806490a70bf43f2c69105811efe39f8305214d1ec602d805d1c1a022c6b546af89ca156217bc0771ba509c66708d2d011e363a0d5c0c702110676063815880cb019402f805b033a06ac4c0827111ca21640d782f70d5e02c40ac88cb1a421b860988eb28d5f06740d589810d5e27540d7890905e20a6c02d825f03d21b844b687bf253e276449f8719041a0d343ed879f04411b860d7805f25423acc724810d018e232a357c1af00be44744b692a1212a43f446542f780ca067402d801f22150b162eb8aba84e3019402f805d04e225b419b819701ca4a82138c065033a06ac4c0827112ae455427a88ef12120bc414d805f00ba0c6495080e50d5e065c084893f067e02c410689d9058a214c389871d0e32274489489d4858b1f6c3eb87b90f3e222415b8229255a19dc2d887130d7e2742138c8ef00b64a840728109018e232c0da8271254634820d5c90900be016c00f805d257607a4102910704ba25b4145829d055224fc10683210356239489d8331032e26c406c80e50d46229c17b909b24e506ae03b8271035606c40d387b1114d09c602e8dd2833b242402f801f00ba080c95082c504e206744724271924e017c02d805d0dc209c468e8ccf02ce3412370c9271232090437081b1034e1ec64df88cb018e4452162c927255e007c10190e32542260415282c50d5e23940d782410dc3016c1218d2c8d5f017c02e91b0858b249c00f820300b601741388d1d199e023c357427180ba09c404382451bd109c61228f0c80cb01944df801f002e09c40288205020e040416186970f6109c695d892704e20b14370824522311b8649382c500c6232c032827100ba022c48492a1020e040437089191b6a1f946f446e1937e0174715929d0a6e26841b38e12858b01944df8271124e1abc48492a1020e04043708e2b058a1ec64d0868b09062742370c05b00ba246492b46af80b634ec1218d8e84e3007c1014065802e019404ec1d100a101960d192b513024b0449f89090472005c0288055038e0734080839f11ca232c03b806512ae02740f089d104e21c7439189d913aa1b3434886f284e3017c02d805d1b9a33940988dc4813b0bc414a831b0346017c02e87130e8e1d0439b90e9069a27444ea89d90fba1f6435786c30ee220bc371809b026a04f46d84065841a0bc414a831b0a460d143ed87d70fba1f643cf87b10ee220bc1148271013602742d886170816178c0328645085a1c4c3a387410e6e201c4e889d513b244fc33b86c30bfa1b82960c05b053e097294fc05f253d4aee02d825ea56b249c9579145124e4abc0d1805b003e4ad44c0890904064a8415282f1038e073447288591196018c1a287d70f96222495d84f50a9a4b044ec92b913aa44a44e8871d1b5a090c6a352c18f7e44344b689d5021a4afe3629136a5774aec4ec87370c524af619e8710a5774aec4b686c906194aee02f8335109e198c36788dd13aa26c428192b98e324ade361869ea56b249c957805b003e017410192a121c6072c0e282a11196239449f806300ee334a959c05d05160a54142893ea563078410252af85322422466c5bb11994ab6364869ea5571b2427f869e8d7b1a2c35e52a986620d82953c30105851af618086bca54b0c0434582c0a547022c00352a1802e014294fc335121d4a7606383e107a20bfc16190950d2e13a294dc69105854a6686587fa872b0dcc1ba926681e703cc1ca85ee8e6b0c1439a9148a52f05f40a3913d108a006494ac3c900fd1c1e383818b0a394a4e1708282a5232aec028528f82fa1d4a946c1df21514a2e0248028a5130f74317528785fe0afa279c3eb09e54a1601c8874a50700f44fd81bf00f94a062a2842ca4ff174c2c6527d8fde10b293dc85d0c3d006e00d85930735217e30e87af10bd49e62af85a8a4ef03d429181d8a4eb078c100450980fe43240b182610a11410e205840920853ffe20583e90d96452c7ff527385ee0882938c55b0b393aae252812f02293a9e42485fc9d370fd4017837c87bf0ff41ef860709e1106620c8e9e9d27426440e88212122432c08a800306f939de19782829b8703c42324429831227aa20cc4191cee101c74c840d1b86102474d89eb0312026472b4419881a370c2148ea719fe101c74c9197076a357c7558e9308323ab2214c40d1b86101c74c84091d360f041dc82391d4e33fc4f581891d26395c2149197076a357c035806f1d563ab409483ff0ada3a9484c843f237b208483ed0cb06f53a9e2068dc308123a6c82c80951cad106620283c3077215b485f884710960ec486190cb06fe001420c840b081a46f46e14419880a0f0c74f8419237a36f274dce9b08163a9a025c04b20f949be1999268a4db)))) (q (q (q (ReplayFast.packedGroup 6 0x14970843f1ea9394e20f919904c2465c1da80991ca61fac8ab884d1e59394e87e8e5325c2001492d52e1909a461422e4e51883e45cc1b992c1232e0ed402e8e5125c24b9e053804d24194b8620f84a322e64b7e87d819a9eb714d47a94e5187d2026472887eb2196455c4049245109a3d6a728c3e921fa3944729924510922132968d2d11a9109fe13f8373258227ac0408192a5ab102429a842ca5a34b54968500b866a0a0a0c9c03d0326402a96ad2e10fd64b9496f925b000a213442390c325aa1172970d2e125cb0ed48cb52e38046080213fc19504fe463a970d157109a4b7e04c8d2aa567107c95952d78ae60fcc8dcd157192308fc84e43a599220e94650512d825644b26abcd2d0132355a7c1c7eb10ba3e0c6ac840b0bba4b5a7c1c7eb22ae02646978f831a393b66053805d07960f340148ed903c646e28bbc423007a45da96cc2490bbe4b6296dd0e310094b6696d92d8a5bb466c40252dba30a479a4ecc1690956141a0bfc4ab02fe2762246c139088e123262dc49f0a56316a8a2c4b922894b662b982490bf931ce4f58c730b054b5e30e92d584c2160a969d18521514b4604c8d2ca59f026468e52cd87623632965cd8d074a35f2964c39f232d08be1ff822ea58f206c42351e9896a47a2962c4431cbd4b0e2218e9ea583017401e908ea5770aac1578206a57301741b9804913d6160c1f28b650a260e722cfc161228a0572022c0450b3d4ad67cc8ee31f354ace35486ab00920e72957c17d02450f7e1fe83df0c294ab6794813d1c914aae20592a18a8610b271dc4431c754a7e0339125a24a0df294ec277030e01f28cec6cb233a1d9a939c40b081241b2214c58304ee09cc214841f00920ed41cd839900b21aa446e866b069541461d783a120a1497e1ad814e97ab10fc2218bd4a4bb1b2c89288bca4ab102c2038f4aa4a714dc72752439eb2149c7af523f83be268289dc58304ee09cc4f5841f06e600f402e90fb2346423c082827b227648ce354839ca4030edc02a51f59e0e3d648e1c1df238521ae1fe886aa3ab102c21651b18812466e25587c6a32b127c2f192008ef7108c01e877a8833102c20c5189884645de0c8807ea18b05240be90c5003201fa8b7c097000d45a601e9180a2bf1ac424d480f8f5e203a0c4c4230312020a8aac0270401451e2118084a28b029c09351438d2a0b0289dc6ab01e20b9a88ec80d0859446640d88048e5310543945115a16a4952885c41f076d43f62219242a1f703f48d150e981ca04224d0c0351341112601984489057103c415437187ee0dc2871c3ed247d1f2620487c883ef00d40fb477382561dca6b5c3f31ad50c261f8830891970bbc46547078a9a1c1a209c4132465435e1259252a1330bf48af4f8387e63e0a441c033110524fe198893ea12f0c7c95c438f88260e3a192c3252559169620e85a4a04f0fd492f438387e60e0a812c32522d14086212919a917b0fe445e48678b6e219a80fc3f3232a0dfa0abc3ff02ad1cf639e91288bdf03a42f750178d56435a11ac5e3046908be25a84b280eb01d411744c7898e17e2806c49f0a0d12ee25d8464a00310fc1d18e9a9fe71a542c54fbd829a45da7c1c249212d3cce8a5842c9dc704e48fa4e8780aa0104706c34b00b108de05187eb0fc61fa485a87c721b208dc08780ba8f0714c422c840f0a0d0d561aa84430f06432c74d4d6b88860e0a639c33b050531c62c28202829f053c8064155860e1aea0a7c14f1ad60fbc6398c7102aa3ccc04b808b1f7a383490d803d18b2409c80f840b1fe60dac7c190010a5a11647718e8700f93b8e90d902702c605f477184ab0a0e1e1c4144f8398e631c42c18e8784ee09cc4c0c34b234520862cb85c682ab053c04a8d6a829f3fcc80688211d0e00cc0a78ee3014626041cf83e902aa04ac224496d84720ffc037415587d22084743814f1dc626041cf8155202e1294365844702661fa485d853709ad20867f9814f1dc646ac80b84a513020e7c1f8843f000e14dc41084d7025204bc4b68f3322f63832410c981073e208485d90cb10160df41bd80351f06433c812856d20420ed48008407085938ae1f890989303260479991971c1a023c80649819c5626048cb8e0c9c5701b480b80070a6e0fac0a78ee3094a38ac09481511d0e110426b882121961b2c7f94f77a4ba2762715d00d074e0614800414f829e38347bb81471c553dde0a78e0d130238ae799808f000d37a61d090b6829f00f486d9297203e3ccc02a839f029e21141ff8007202e14d4204849f1fe60dac4228401204a001c1f3922699c3201c216414fa52e00f402a839f1e66436c80f8129029e052c80b8e8723ea3fca184c43f06113176061802898af0dd48c449d9825647520aacf3322de05544b68e0c93ab1a2435b49d186da127c20787c6937f144438749b1897231724d0cc5706fd260600381a312da0eb47f9496d9e663fcc1b58007081a02441f48fbd00da21146af839100d6405c1e690251f0608e42ef81df216e1fac3f190b50f8e08d424f84a50616407c77181810245255e24f920090eb0ea443a493f838a49a2465c8cb21f6451a493c0a7023d01361b9804d02e521f6207887c8dc71b1437149198d020ada484c05f00b64722477c697019647e2472c6730b82216617c86b28f630c9495542c58cfa0ada032c06510b2) (ReplayFast.packedGroup 6 0x3cc219bc0e524aa03d41f482cd020a066c90881171daa00a40ee90a91e963d7c92183371cad0f5e01e805107d2109490e875304c203947aa83d7148a042490882ff047e00142b4820503ba11743d68ed49ec314b419b4f558ea600f402880e5243a098404083e91eaa042496e8569047e00127aad21d084a00f4028805d020a0bfc3d682611eaa01bc10083ff03ba3b5422e4f5584c20fa411c8f5507fe12bc7b08f6d8ad20012648c7eb22ae17ea002c5df1922407c4238005218611727b0c205004e188c1f24f558bbe3b5422e800503ba46cc80f4ed587d21ea485a90cb101a43f4929842c934315cc4d04e59a5c2177c9798e451d5e4674783469986620d721ebc4250ea6020476a8a44866f11647f14171887e268a060d1a301320fa41b591fb1cb2433406092f902e20cdc82a8807100a44ac85b8f6d1ed63dcc24f90e2866f0ffc908806f0472437a0b8c03d00ba48743a980e503363d540a580a7020a4bba060d0cd007a4b4406082dd05c2039497b40c1a19a4b441f4803d00ba030413081fb021246ac82a8807227e1e9c19b84a307920f4c422806f02e2422219bc03d00ba4bc414185df1ec107ee16791b6818311a4866919707d200f402e89fb233201f41e483d307aa0f5c037908f0472177c7aa91ab0296031c06080c9211241540cd843b03f607944038337067e44fc2ff86d70daa19b42eb86989eab0fa41b58109059a3d540cd52d187d20dac21287530102128c072819b1daa3d569089055100e44ac87e8f549cb302648d191fb007a017421190db014201148b9919902c64bd49688e592356098414185df04264bf411c806b00de0f2c84452fd87d20dac97e80350ae6407a97ecf691d763dac20384a5025e15aa97dc5731ca14b4601e80811cb2041496882e69cb30fa42a292fd080e10b4403912b216e43f472c52f5a32e174c97d92eb0327108c8cc9173008a028401e805d21624bd40c950b18846466402280a121614bee8cb85d308464664130917302c6011486d83e90102151496e92fb100e10b420392fd9d9e1dcc73752fb8f4e4bea96ec423233245cc02280a1007a01740c992f125b94bee08482ff041208140b8c23903ba05c2968d16125a14be625183c925a14bde141807ca5eb4bc41098204a5e700d42b98249203d4bc608280c701864bbe42283cb24114bae15592dd855e081286fc3e906d6437c85b80350ae6432c80f88090bba4b547ef50df9eda3dcc75d92d50bba4b72866c40708123f3282ac42d25aa304629f8fd6845f10142038409233208bc82a4a458946066c8b940019d2600341f4803d259229147a48c111eba14b4000881381ea0142000c4591fc639548d58f57087e1ecc24a80011026428443e4c11880e30441f4803d06d6108c86d80a1008a45cc8cc8eb702c6014407a90cd1eae467429b84a51caa0414173827d1ec61e1c67050cd87fe46ac4228e55025200cc87e84430146437a522d2c9001a3a4c1f48a4501323f3c7ee84070a6a4332973c43f001d433601e805101ea11647f18e7523563f6421f84950f66204c00090cc9fc700cc22187b29dab00f4906814b22c22112522c3e9007a0dac21190db014201148b9919902c602647e78c4b1daa101c02885450ee639d48d581051fb20b9c21f84a5025e09f426b8fe30bc62912970c3ff25a309640374115822a0ffc70051c1806a1db28d4c2ab055e196c334858b04093dbe1308f829d273a4c6a44f6183c649d4102823923513a4e04c8d2090cb08e480f45c9a1fa33fa2e3ccf92336339a117c2611aad0036964841f045e21948cc9197076a3a4c7dd841f233245cc01e9197076a3a4c2c683e901323c347b08035043e15c42e3837f0b2a1fac3f490cb073a1d5c86c88090b9249147ae90db0a1e3adc7b78537091e120c7ab83ff2356211472a812900193dbe7b08f0d043e2b0a749c2611d263dbc8dc8efc9edf09847b791b90a8a15b41f492d10fd61fa486591572176202421683c125c20f0c8e052e180d601bc09483ff1c563daa968c3e921fa0dec72c843f23563daa7b7c2611ede46e685b87eb216a3e0e2ef824323cd3a4e04c826107d2355c7494f0b9e660dea6abc56d1aad3a4e13092d91e15355e2ef823f25c2001480f48659aae08bc20f803d25923a4c68f8d33216e21946aa888b076a0e6c2ca8f8290cb42dc86588090fd6455c1f48545085a0f0c43290be9d274b2411780991d2517b62f6862e9e3f452c85b4e9387d2347485b8573237139462ee901e8c57201c895827fa1fa42dc675422f883e0fa401e92c925a245cc8cc81631ca209fc78f822f1cea46ac9738fd91daa10fc252812f1d2508be2a28163083e0fa402e803321fa110c07b877321961ecc76a880908ae06448ea839d1fba3f8c3158ee3045e3f6213fce51232e0ed497592ef04fe191a977c41f22e6394497592e709464b7a973c3732582017497352eb883e45cc0b19197076a4bac86d92ef1e3a391c75885df0ada00cc8ce901f12da3c62977ce6b0ee63b2a976d245229643f2975c3e906d63d5487e92e9a19620249228fb69eab39cc92285df100e201427991b11ce2484471c4e519ca202647974e53a2964912728c41f233209841b992c1232e0ed48b984a307d201747288e532356064c16781e3009a47c406182050ad202647aa91b9a3721faa7aac37b06fe)) (q (ReplayFast.packedGroup 6 0x129489586cb22f63902002d29700da001482c927307d20dac9228807225643f45cf917b1c7d0016036905924e64a5c1f4836b20da3bc42ee92f31f42468c8bd80f51d4208fc1328033088643f40518005046e1fa42b481dd21b220423f7c22f252e01b43f74bef885a2fa68a592228fdf41641f4836b0fde2fa4293840907d210b41f4836b100e2014895919521fa45ec7564be99dea41e4252840b0a6e178c93e47efa0d641cc77992730956178c3f79244845f08bc5f48fba97db09848dc4beb87d20dac9134be9a042020401e85c900da13546218c410edd172682c803d188e31143b7422f845e2fc22b5cf1f248908be040902107d20dac01e806d251e08bc20484d50ad61dbc2e48be88ad710242e48bea845f1d4c0c1921d04c200f482c8081204215ac203822f1116325c64a876e845f416401e822f197a4acc8e88ed88ad74084040803d20b201b490e82610ea632fc0b1928f07d20dac5f7876f22c22fb411f8845094a04a42b54bef97de1294265853719c132fe6578cad0edd2fc601e806d0ea64a3c0b18bf1197d0aee0a882ba997f3d541f48cbf0a4e10242168807100a44ac40090fd201a11647b0888b22f63a5a7b0c3e9197e10247aa8527085a201c89590fd100a20048068459007a02048108f6125661dba7b0c03d1d2e0edc8c04cbf807a41640409021197e1dba7aac03d0102408465a876e9e971aac353851e997b355c65e4cb384ca178c0ef86da97e32fc46599161233a434c5eb4ba78ae208ec91f427f875a09fa2d1c41f073627ac2d181871c192e7e25584ca84ff09fc00090591aa60fa49228807225645ec87e8cec8c5747444f844d5887e14dc1f4836b248a201c26a84f28b93491425592248b8f1024802445d9012491213fc27f1ace000482c803d23a2468c07a810101fe3d542278f4b00aa0ed4234845d13e24b045d38bd5173e11644ce445d87d20dac3ea845d248a201c89585c921fa17742798cf688bb0fa46ca8cf90a6e0cd679986ca84ff00048bd8d670002416401e83e9066a117421290c904c209fc8658809248a4b6469f445d87d211743159244866b359c0009059007a0fa48d180f51e9601541da87ad066a2e9c5c18f61173d0cd601e805520b203d47aa80ff23a201744f88f7322ea01f41e9825d066a0d2c90492750f261a54161433587aa0fa41b5832f066a415429181cd085a4abc2e3505583ae4154848c5d3041141561ea83c911de42542744f73807a47448ae81c7037e3dbc12e92749edf23bc1618f6d8d2213b27a5c00120b2468c07a8f551ace3d2c335865b0cd24b045c18bab08a2162c221856d1345171e4038805225643f42e485dd0b8d3d561f492b317422e147b08ba89e9700048d180ff007a474482c92011db301741b9841f0b0627ac0c3915d2412086475cd01707393abe197835e88bb34fc22e8da09d5710f49024e938bba10443fc4e59a32a1f8a71cc74b06c538061998710995712942654ca38bba15cc121901e993f052c03547ff9ce6466c71c44ad895a1ffa61ad0b51ede160a184c4590611305e22b830882731b2c223813924761fa2607c5dd0bfd13561e2912b103e0dec2f984d497e715a41bd4a45906620fc4334001a59200045228bf31749302685b92d70fd52fce6078c3f194e197c32982d305ca00f490e82611aae328c02881092356327c226843f0c6e327c6028c3f194e197432982df05a632ac1b286f106861b745944a4580024b245228c3517e63024607c2e305be0b4c172803d050627ec8cc807d0846066c028814b0211302632f865d0ca60b4c172803d243a098404c8d57181e0144084863723561bc460b8c090ab211342a186dd087e2d4a5f9c099182529160008b8901322e424ecd0b70fd642d42118f6f233121468688b46909b04148ef4449895621444ec430981ee3f8a0fdc0a302561122001c00321223aaa08ac56d07e600cc1bf80c18fd6455c42640018002001a006c1690ee50006964800d1d26000406081151e25064e25290e2822b03041f4836b032607ec92a91a3061204545f98f091e1e291492285dd2422201c2798f0697e70fa485b92f32196177440492451ebd045613080f507d20dac21190db22e6058c08a91ab25b23c3c7578f070a6e129419bd2db0859045619b90b725e61f8c1e285dd21223ae472b919d014604547ac43379d5e391401990fd0886467405187e91e0e43641ff8e0101750c2692a83e9007a0dac4fd919900fa04a421180e5066e04248d5814b148a42dc97987e90bba42ec7af83091eb10cde07280f507d20b34082819b24220cdc85b92f30fd2177485d8f5f1eb2209472b433787d20cda522cf091e1e0f5c757445d8bba4bca1ebc5dd2336201492241fb832603041f48425243a1d4c04084a304c2058c8d180f501ca07ec17381051cb2064496c83379e063c247b08e4483f74b645f9419381820fa401e836b00a20f5c92a8337032607ec130803d00ba3b5408491ab148a0f241e9884500de422411c81dd0bbe1172522c03d09462914141814b05ae3b644224ed585ba4a4a0c9c261007a017421180a1008a42c4978828324ea0b5c11c8f6d03250cde92a83e9007a0dac02e89fb233201f41e483d3084603940378239066e04248d5908903ba177c76a845d88ba1b6c85a87a7101a215421692431ea613e430f4ed584ca) (ReplayFast.packedGroup 6 0x3a6664c80069cfb0c2c11a4e698f4a3822728c26123cd38ee1208dde99834a8c66048b18202016445880509983381c3d2863f1c1132f632f844c8fc301548b380588f4b32f400381850f4a091404a83f5005e392487e87ed219645fc4048067248a04a40988f2b0fc23aca65ec007030a326604a8c989937078435d868704091e960038095193643ec8d1810501ea44ec01e921b030a0fd4017836b17f62ffc7988f2511221dec2ee8e9b07923cac794852d248a116440287b3240610f43d28eb29937061464cc08b1ba52f6e89d91fa96ab0aac15782008ac7158c1f247f9a14e1aec34484f08a0b497478344dd855632f21d2c26123850b361d283af074232620c2c2cd030a190c0a744c9a406201225fc4bf07c910562cb87ee86ab12ac1aa4185830a0b3616683c7a32e0f168d183b701fe02f20c2c4c9078a0b3420a83c724360eb40c244158852416420a44c9878a0b3482c921b085245ec418824524ba132474f8e9b1d31132636e802f07ea0dac2ee8c0f20ce211c42587c72196132490244938dfe2d521e2c3c5073e465c1664415875a0e8c82443c5859a486c122802f04fe0f14166802f07ea15a401e9059232e10a48d1917b253a20c407a92eb0b9e10544f4876f17b6326c660844308b21ecc2a18ca8882b0b348bd91a3000e0b3401e84150bba0b3401783f506d632b4403880d100a44ac42e9203240a1ca4130807d02fa38ea20ac3c5048a0b3401e929d232e41642e78493233201f486e83c907aa071c0df84151cfa3aaa249c03d253a0a7c139820925760d2c32991f8878b0b3490d8245059a0fd482c842922f620c43fc8e510ae642dc3f590cb22ae202473490b7219620243f488190fc620042b9802f07ea137480f8cad078a413c96184590a5e124c38a85049cd341942a18fd49ca33e7c7d58e69195e32b23fcc2cd20b220c401783f51ca215cc80287f9195a001a3fcc6ff005e39442b985dd059a00f41fa836b100e203440291c5227e44ac3fc885d2406019c6079205093a187c09486d7087a09848cc807d079205f42788ec2a00b3e6c7318ff5a55632be8a58036995b14cc2164415995e32b41a543c7882a0f1a1d8c86304090b3600383ad059906160c28e750746413a0c2c39f030a0ec27efd1af00a902fe3f490d9017d255e34a91f8878f1b742ee83f506d614a424f8957078e211c1bc85f8859b00bc1fa8245059a15b41bf87eb22ae15b41fa909c859b0b349518e0688c34764365404b809611841ce4fdd81ea02fa2fcc5dd0bf13f6e36e85f89faf15cc2b68f7c9fab17f41e1842c9db3481485b92c49d5700bc1fa836b0bba17fc833884b0252432c7558ff4859b4a8c1664c9182a6146a26fc10100b113762b98c91216d109e2b9827e859b0b3476c81a307ea39d41458db9000e053c01b8543031e3cca166c10100a200fc00e8017003239d47eb8fd50c72054c06780d107b20b3417e81db03a6152c26e84df0342109c3694fd59cea3f527ebc10100a2006473a8059005e0fd431c85d3235e0a8c7ea81531ce60344291854b087a20c490290cb101210b40034fd5800e380c74d8dfe9fa3432c40492aa9db33b643218fd1073e0154021808b07630ec41d1904a9fa3190c76c83b1075a38a27e7d08f06953b6695182450c8600bc76c8e069163010c1db427584ea22c27b0c5dd098b475426290e29d37101c1d683f50a6e3ccc8004e1d875a0e8c70e4e75876a0612739c10121c1325e1a591f0992b01241cc4bdf805e13a4277843d02524a7a5e7c43f1c9d1e960a684b5236917268e0838da2964752000c38d192a17247ea83ad00020fd482c91a322f63f7407a80ff1cea14b47f180bd08b23f3a2e4c001048a3f447b08c95000217243d287ff93d6060c05e45c98102408421283f520b245d40b1817d0b92325c3158bdf23de2f3a3d2c007192a1e940008f611fa20eb41fa905925d2177c1d683f506d643f474d8e73087a10fc40388051ce244fc26587ff0bfe127486281490dae0f242784e73a48a39ca7e8c001192a001c7b08245075a0fd401780951c8e43f43f690cb22fe20240339245025204c478d87e11d613dce04a8efc9ec345ec1c6c007000202541c64ed98bbe19421c6cc951e25002682c9063194e32941fa802f03d2468c964862b22f603d407f90691d3a02f420a8443006e41343f187e908b2428486c88190bd600241c644978262480c91640bd807a474482c837325664b0476c40099fc6125c004852f119602f264acc95000d3d5618591e89deb152c8be462b807a18aa779c12d1e5d3bc62ee90be9da73a5c3f14ed1829212d49574e97881e466a2f0c37703ca00a2254c5e109521f1a720c4b5024d32fe34685908fdf102c3f74cbd85fa0b9a64bcc4517ba47bc5e64c95812e00025f8c049083e0e6c5f5c583043231ca5cfc42510d305f48ba40018002001a01bc033006d20462a584af10d11e2601e807c80034b240004767800a1e243b347ef8bba18723d2c40b080e3f421ebc527077f1b2c411800484ff177c80f422f8bbe46c2002c4a5088e04cc26b4001800209fc11787ef07d20dac82c806d252e00141df84d51da63f7c29b81930f490efe7eb92731da20f5c7ed4005a52e0efc00247a588161e921dfd05909aa10fc29b823f1022102c41883bf25ca41da408c4d520b20fa42168beb100e))) (q (q (ReplayFast.packedGroup 6 0xc242119189233200341308cc7219620248dc8d8f1a5a208e2a291d4861315ac1c080090612331c3f59157104636346c782431de1208e0048cc72196202490d8ae70dc233a496a8cf88ad70e0400483ad19ea363c6b583a30fd630d46be4309801215ac6928d8b19ea0c242988bde8ad70e04004882319f215ac67e4823a436002457386e1a1fa432c4049245085a1514694400d8702002490d800d0846466413086e123722092370d1b91a2d00360068ae70dc2339c68188230a8a2f7e20f83b5182e3252370c6e10bba209667e81fb1a591b861b58d1b0fc642dc5ef882502fe33f21c0c63f078e0e021c6c52d07190e0683d92c90702357c0048caf20ee1b82657c3811abe002490d84bb1a8920865aa8b8a8dc30e046af8009097633ac69d8d1d0a8a32ba1c0c0090c7e0e046af8ef6870320841f4803d070201fc370819102c6357c0048d2519ea1dcc68746078c0e3452410c03d070201fc37081911abe00244108d2519ea07ec68748219abe002490d8d6900120e0431f86e1007a01fc0c8864102c6357c90d840b198e2d9486588211012151c21646e19a261b840034d1b86d6480c67c81fb1a511b8631f8381233209846af8009243619041d68ae7213a369c370914b2381208668087731a350e0683d83808ecb15c441043819abe00241c0876520ef0fa425d8d3a8ecb00246af841f0c7e3b442118309070200246af841f0c7e3b4421184bb19d634e43b28d1c870318fc90d841f0012357c768842320ee0fa49258cf51b2235f41c08d8aa0ef00246af841f0c7e3b442119077061142763708807101a44ac42e91c11b3a48bc6d450778012107c211863f1abe3b442028cc72196202432086e0a0e32e945d1827aa0db2e345c5827aa0d700d490791c2a0cf14d42f18efb88b2112277bc3ad25993b4696583a1075e360a762c3ad1b213a7e21f8cf69c870fa41f88d88897718fc1289197076e12ec2c14d1387d2001a1c0c5710066110c22c906b070132be65791d48ecb1d9469f4cc7806a0df48e0844319f52f3e5e78d2e97bf00dc6744309861234925b2cd2f16ca33a2184ccf51afa362c2988308979f33fc6d087651b0d2d967fa8d3095cf102c2048da0904b00dc67c48239a1a340c6738d130ecb151418446e1885a1b8496a85471b451b866988cad1a51181e67d81fb1a5500366878d2519ea00346c543c595ce2a5c2dd8ae8822704c476d4009822645ec3b2811320b2465c82787a507ea486c30386e1104600241e24823a0d23ab4839907921fa208c4124009a09e1e943b286070dc22d9411c803d02264a741fa8bcf234600245aa90751d0a09cc7fa876f0c86331a5e7d04f0f4a1d9430386e11d862d961fa802f00ce3f7489246e19d0a04f480946078eca413c3d2921b2046413c3d287650226181c8cb91a301fe02f41db800907ea190c36dd0711d09181e3b2811320b2465c82787a52436001c30383b7083e160c76190c504c21b847424607a436044c82c9197076a20c43b2803d253a413c3d2806100a2041c07f825f20ea09cc3be83111da21b6c76186068db7330c66282e68c0f1e941fa806106d6097c30382a504c2190c5b28f7f0bc6077c36d84ab2035181e3d283f50c0e3a125b2cefb1c851d9608991970c7e0edc959803d00ba4a741b9858304e63f3c8d146e187ea00bc01b87eb0fda432c85a917f1012019c92281311d8a470c77b46079fea497a2b1c35b0a9e076a089c00b0226413c83b4505a1f6482a26ccf0d23863d8a25dd07b0c7e2d548d1827704e600f490d805d076e4acc20f89eb01ca0b9c17f820916ca1834302839d0c0e4ae421a84648227002c8cb81130a0a18fc25d842304722d548d1921b17fe1dec1db82ff0412181430692b88977141408984d9232e08e431f8b55234609dc139803d243601745ff83b706e6107c4f580e503360b9c17f820916ca1814306839d09760f92282ce9f0227044c128856320f601849568161089e14122b1c1130c7e2f6c1fe82512346465c02e8563084601142578607876e04241b982ff07ca181410445638c7e468c26c8277232e413c02e83b706e6107c4f580e50336190425a85570c0d14163b28a1e8227044c01e842300fe064426c827304c2465c82783f5005e018490d805d0c7e2f6c28281590dc20ff4257837d087a13ac28783b7073a0dcc2b185aa8a9312bc1fe83f50a92419a089c03d2436413c8cb84d90c7e2f6c885807f02c6098428283f500ba0edc1b986410aae181c24e84b51c92044c759460787fa0fd41f2860717bd1d962218bce8a0b0fd401792ad0a0a019c3b48765216a432c8fa86cb20d91b863f587ed216a45fc03386e120da391226cc4d9209e1e940058f2e89b3160c26c9196a0f718fc5ed45058a0a391283bc7a51e5d41d601e807d038a0a92838cff5029d41b68e18e56a0d71f8c85085eaa0cf1bb45ef4efb9df23fd477d5065849a17748ac477d8cba1df282ac3d50792291c8bc84ee9d870914761504f875a001a825c12702bd412683d9075232a41c2802c43f1f453bce7798ee090db21b40924fdd888610fc7514f078a86457a761c2411efd07de01c81f6817746bc104805105663f72002c6cb0fd242ec86c8447233a028c002816324ee02ea726c08b010e3932755d209042e0b9a74fc2411dfd39a69518e689d37053c2a385331e55) (ReplayFast.packedGroup 6 0x41c8d5838107d2102c6348237182632d429f843f17dd08de01a800d2346041487d91ab22760e0401e877b1122154c1e4884521a204a4063823720ae3d249739052846f003487d913b08d2465c8d583810bae406c1f48035046e4b5429a880722560dfc1c6c45913e607bc582423787d23d5c293849f2455041e964800d22f6486c0048107007a35141c08dab17da43242118da11b2242dc865880907e64b546974107820e45ec00641078702409c00692c9227600241b591a321f603d408281071a762e945d18d8f1afa41c469280350ef6177485b83c907aa362c3f1853108b23a5c3d98d0f087a10fc6c4814d2369041e00691a3020a03d487d8381204e4b2489d800906d6102c0838d43171a2e2c69c8d1d20da17743bd854507920f5469f842d08b2135440484491a7a205c6828495014e053421e80d50fca13c2083d2c906120e040048d66801b00348d181070722216c1e4856b037e45ca083d1a32592041c004803d2436364411b838d1a5e03fc05e9200871b4b24083921b001233fc01983811b5608dc6d3925b219620241f9803d25aa36848c481fb1a3108de90d92c9020e0e040048dab07e62ebc5d8800d234600f41c6929d0c0e0d2a006d21b001a4b247c08107807a041c2fc82370722216c8d181bf252908de0068e5b0702003408390590bf201b494b8237085200cc1f9836b09b23b647cc8e591f3513661f9836b21fa13643f587e321963e9c7d09157101215b47b0442980660e04006810720b217e40369297046e17741f9803d253a0dac2148051250609cc36d84d91f223b647698ec08db73094613834a846f3e747338fa91d9208dc7d145f9820e17e48d180ff017a00f494e90590702002481392010c0e1b8436d8b8517060d2a370cba517460d2a36dcff525da190c6d14607a32e00f42e789e88bf3041c006800919d634ec82c80091a7e0e046a184d987e64bb2083c00d0702041c26c856b1f3a3c1472f83f30bf207ec76045f9a1b6484495a456b8b9217e226cc107001a0dac01e83e90c0e13642ee85f90ad6391473286db1cc6462471b854523aa201c402913f032642fc4b68e608db74b54403880509e61b6a2fcc03d0722216c1ff86e110b60f248d1917301ca128c01e83cb049e0e4490d805d0336045c01485e10b26468c8cb8381007a0edc874839d05fe237410486590b1515ae01e856b23123bfc01983e90bf2496c8658809104517e60fd8ec68ad7102c2fc44d9820e0fa40068381007a13647338e5517b22f5c42d91a3049e0f241ff91731d46039429f889123aa0bfc40382091fba44ac5f944d9820e181c0068381007a486c02e84d90722216c8d183c907960ffc8b984a30ad61b868c4815a8ad70394094803307d215ac0cd81170052164c1f4836b089e43f422190e90aa63d6c3f18307169e2d4455b85bb2091136620583e9070200f478685e30dc23ea48c484d88dc30dac771817f1f4648447644607801a17243038e5a8db7480c73092111c6d181e2e4800d08160fa487e8ff52196202421685450c863c422fcc3e921fa432c404842d248a151478445c9a32e00f4028885b079245cc87482ff0a17093c84844d99e1a07ec7644107800e00240838cee87af0a7c1044107807a00241c09027020e0f5c130850b09b2462421180450066102c90d86072346496c2b681090fd6432c183830322ae217440485f90efe10b432286d70dfa148c3a6450b8012486c20590fd2196202421685450c862d9226cc40b0dc10f5e1c09027001200f4864842307ae33a467c92d5100a2004432803d2192108c67c8ce90a6a160c679807d02c6102c22c850b0c861bfc68043d7807a0e0481390c90846102c00486e0820f0e048138009007a363c67e8d2d081607ec68b91890dc100361c0921b006a003426c905900da4a5c964810707ae15cc121827e87af41a4756907320f23be411bc3e907ad041e1848107007a136494e805d10ca09cc8fd837325663f3c0284107801a136494b803d253a41641c0921b0852014441880f5020e03fc941826104e6172411b8ca5194e1dba2e4cbd917ae0b9a11bc3e9006a0dac87e84430bc6077c11b8ee089b300f43b584d917da177c36d44d989b20e0490d902289b300f43b5830909b115ae7ae8f570a4e111c24f922889b315ac0068381179e058c26c83e907e23a747a8905f0ee6484477744d9807a15ac4328bcf00a243a417f8261000e003401e805101ea07a41c0858d06d6486c20585c917be436c908844f21fa110c3f587e3219642d482488090ae210b45818ab91eb607ac26c4bdf97be17267548e550a8a17225efc1df0bc6102c01a836b21fa110c865823710124a0475b4bcf807a27ac90049d990ca09dc01e819b01ca0142432c03d0b0648022b5c56b0bba2fb436dc573001a00f401a90c907922194037456b9a260e0432186db000d0036006856b0012486c6c88ec52436002482c8da1070236ac1f9836b007a42dc3f18bed00fa05f41178d188ad7002490d800d1b220eb490d8009001a34bc1c08dab07e642dc865880925aa27646d0438d9a5e33fc01e80f70a8a07ec7f18d1908ae46245e7841f076a3252006c381204e15ac1848bdf001a41641c080091b1e367c6d2838d23812f7e18483810012363c67e8ff50c8636b2412c03525f50c2601a8ca2801b0e04004803d0ad6)) (q (ReplayFast.packedGroup 6 0xf494e817d00fa09cc706423782e200241d28d75001205c481a83ef1f1a003482c82371d2241048168eed13d609040b191ee874b0e1401e800d253a05c40fa4237807a4a740be807d04e61dba0fac3b71d0d00360fa800d1abe00247c783a503ea00346af8171001200f47c3858d23f621947808e5d08160fb420f89eb04c20ecc2a280f7085a2034404885d102e1fbc2ca839d08ae12642d985bb046e143c56143a583ea05c47be439ba05a3cf48229041207a0db420885e308b20fdc62d41f583ea00346af80091fdd07d60b8800d03ea357c01e921b00ba16348fd886506e627ac139805121d20394183823723120a7c1cd82430db50e6e2d585930cce45c211bc03d00a227ac072886504e6107c1b9921b00ba276411b8029022e17e211bc59303ce1fc41ce41f59abe00248228009206a102c2ee83ed00123cf4432919703be090c1308545073e1364118413787da4b52006c009001a356a06bc3a901ad0036004800d1f0e002411b400d8482003206bc0d700d30ea420a8068820f014416790e880d30eac034400d8012003469b802d9e0202547c3400d801200b40b8803d026e102c083841f0b0600346788d751a460e940ef87a909921e5440b859507360e741cf84570a8a03dc24c85b30b7607d2083c137081605c4004803d020e35d46918d6d0752165c26490c900fa108c0b18d7301ae002401e90c9084635cc6b6859707520db4691840b1046201c406880510ba42842f585e30f0e140430d4107826e0024083817107721d84370803d00fa058c864842307de00241d480951c963cfc79d91ef1d6a063479d83b708d214b422c86410aae2cea3b0c0090ee50ee6130877307721b8604a8f348773102c2cb845c826f0024016810702e200f490d805d206e35bc79b8e8b026e1b841b9841f13d6160c0b1826104e6470c3d590b50f0a1f9c3b488bd00ce40c41dc83bb07ce44b47739189096a40cc1f285e90b560e7422b85310a0d1b860048d6f1e6e3a2c0b8802d20521b84004803d2192108c819807d02c640d409b83ab0ec2035e1dd84590f06035c2f54761801240d40338761214201a2370c009206a40a42cb84110993098422ec5e310be470a20ac7f308b9041e00481070703090c1228d36820f00240b884c9020e1dcc41883ed0bba15bc8e6884721860e02083c00902e213241f688210846466413086e10ee615bc8e688472186206c20a810690430fb43b98821239a15bc418c2371a6d20861f6840b108e455c850880d1042208c79a836d0752438c8ea859709ee0e2a411d2d5075202546b648219ae6203e04a8f3a8ee735d404a8f3c8dc300b42ee8f8d1a6e3c0472e8f8507f604dc208859700ce48dc30e46db8ade0f1232fc91b03de24a2264d0351ade3cdc7c38e8b0ade04dc8324171807a05c402884c9253a15ae1a58273250513260b88d5f00123fbc01e81710992108c8c491990ad6056c2fcc29f00d515ae1ff829f00dd1366407842c899300f473a919700a24a1c0038009089213642648e7889b300247f544c987da17741cf8e750992484426c8f351dca142e7bb924489b30db4922880524063b5a264c3ed073e154c2279245100e3f941b686430ba6175c2798f89071b417422c838d16b911260748468885310a422483a71dc9125e77591c302624452224c429080a3afa214c131092e019c1b68769216a041a202d1c3101e49120b8c405007a4a740b885f123460d2c139825f20e9101613f8308870339442c143098012356a13fc00d000d08de04a8f0082e3002431f8fee820f470c7c2402d805a33c40188d36805b00b40158e5c820b0db40bf400d812a3c8c004c03d243600240838171020a31bc0064105975e458442d400d820e05c400691a3020a03f401e8009243622441e4885b1ad105c6006919722760edc00681072346465c0b88391018e142a0b8c107001a4b2401e91d3070200248138237172a05c211bc1e9175a2e8c5c3882125d6151420582390ad210b442491cc82e300348d1810523e61dec2028171000e0dac004800d007a474c9648381204e44ec11b85dd04fe0c240048d62861317741b592d5100a466c684427f9a52340c2649244846f36146968d8f1b3e419c68b4171801a041c8f983d32346041407e803d00ba47fa083c00d020e45ec9648237235644ec01e921b234643ec08281711f3e3c3c6178c2d1f2e3e9429f877b112210fc2148faa82e30c241f9800d020e45ec964823723560e0401e921b00ba15cc85b87eb2196455c404817104fe32a460a8cb90a7e090c7ea41718cd6196c3348cb7211e11342c8817084ff041c96483090ae600d400691a3020a43ec01e8891079201bc11c827e861300348d1810501ea041c8bd92c9046e46ac89d838124363d8c8348cc3198a41cc7d6905b0a7e0fa43bd8035087e468483c4237846e2f6c0064237846e003408391ab07020c2460c84490ca6197432f8c1f17ea308c226853f087e190c2ac86f118621b745a94449861200348d18105046e041c8d5877b000e3de426a8f7a86130c2411bc00d17b6003408391ab22760e0401e91a321f6041411b8c2b18523e548028fa31e1a3e743bd88910a7e3ea4214c4690aa60f2422c8850846f00348d1810501ea041c8d5913b070200d411b904d194a329c7a8905f0ef60fc421f853b2342418a11bc035001a) (q (ReplayFast.packedGroup 6 0x48e48064417882e104a303c181246917e601e91468bd708ec65945c9801233022c2c7490ba21ae22b5c0e9072647b42d6804f042a00a22a9c723119514c615a8fe7044d1426350855b1489091e7d782471ee913663298cbc899304d45f144bb9f5e356c0448dfc8953110c2208fe8894f0fa497640e781ca039c03f4497800e02446a444699ac233bc0998d0888cb001c0458e3a886f1ac46b2433ba1920cec03f40ed886e03b405744498d121aea222c27f18f5105619686d4880b0b5c13f818508090b5e16b808b082a2eea214c3d32191105600482d7012e30ca16bcb9305ae02446348d5f18650b5e13f82e7189e10542008429044a2114094814717a22f8401983e904fe0b5c16a82cb05b22eec62f8c5520b2111c25283a118c6149c914442980da09fa20acc4f071a2f22173d1ab02a20b9a202c08b17790b9e32d866b05560ac422680d4855b12e415682b105cd0fe610f8ba687af100486942af80ba0abc158837325150eee2f383fd200d0ee632d866b074b0404228439b8b0a08121c6c00900010e2e15682b1028e047a184c14710890b9e0c0812684ff09fc04c8bfa84ff09fc5dd808f17f509fe0048c32844b016c112427b875a39a213bc24f16a909ce1d683a718e908de1fe879883f70eb40fd422586e60abc158919283cb0fe41fa903082e714dc216417187421e9209bc3f51c85035e1f584f3100e171a05fc0bf06f902f617f8f6e808b460c290403b83224512006c2f90445002690d80090076323402280d7017a00ec00691972346002401e921b205e3d0420f89eb0b0644ec1da80e521d209cc17f80951af20e4442d824f07fe0824100823303ca056c8fb839d2312196423240d781ae02f601d80092436322c05e40d7808a0e1401d800d232e002490d8c8b1e8202546bc885b079247cc0b94045808a00ee00480d7256631dc01d80d72566002401e92010c7e322201dc17107da10441b6800d234604dc01e91d320b2035c959869b232e0e7c0f4800905162dfc6428bd3240214b49228807100a20242658817007505c606b800918f904de06b8009180205c46448d5f026e2e720b8c0d70012178c9598c7708220db4600800d232e0e7c01e8c7d07da02545ce885b07fe320429f842d100e20142798193190a46245f340d7801a035c8cb80bd25d6174c11b40bd801a468c07f80bd007a4a741a586072401035e0048f2304fe003400480d702e2433c7f74171801a00240b841738b920eda0b8c4bb1aed035e004800d04fe05c406b8173227647cc13b8d6c82e70024006827f02e2468c8cb803d24360c241c8885b049e17241e483ff233201fc251827301ca0b9c1db82ff040208240ad81e50b2647dc8c4839d0cb223720b8cb55049e2e6206bc27f001a00f402e822523e605c41e483d300fa216c06b81732419089620a836d000e0fb4205827f001a465c1cf91a303d2002414585c917362e5c6788545085a201c40288091d26205c01d8d7308461dec8cc82ff0ba60f5a01dd0a10b620db41c280f5073e13d422c84a9094e21f4224838b092a00ec2cc84450ffa20dc3d0857b044a174c55f42778792216a11bcb5504a246a211ac5b1076d05ce0538172801b00340048c52826f025463e40458012486c81c402d8486177c2b78ea708590036006921b00123fc2006c00d0012313a006c009001a44ec7f2800d005a357c8d5917b008a44ec004803d02e227ec03e8163240e08dc1cd91972346031c06486430ba6175c7f58553071a3dd2016c00d22f600b489d80091ada00348bd802d001a45ec89d80091e6a44ec004809520510116211804504f500b6004802d1a46003411a80d78012342c6b78d23007a05c41d390c900fa108c0b18d7301ae12ac6ba87830fce202c31f81371fdd08d60048d37001a002401e91891ae6029c6b7805d02e20e9c22c90c900fa0f4c0b1802901ae07746ba83a5046a0eec1f587831ae220a48f487a71cf908d62f1841106da316c13b8d711eaa08d21d2c2430c7e35da13bd0b5101a4b5211bc5b1240100b60068009005a0eec1f783f91e6e3e1c81881df048208dc77383ef001200f40b890c9084640cc22c8531259220aa11bc03d23123ef48f4903302c60c2c11a87ab0fce1e0a016c00d227600f40b890c9084601f49038411005a178c1d2833f0662002413b8009046e14b422c8009007a2f6c02a86430bae02542ab8b5f1e862d8c38e8b2a874b00f40b890c908464b7c03e423786da3cdc77385311df500b6004802d007a00340b890c907a60174053802900aa0e7c0ee84230012090413b8237000d09de4079032846f178c1b68095248a201c3d384f3046a3d5479c417184e609dc282400d807a003494e81710ad601420b8c3a5046e003400481711d16397467883ef00123a2c82c8e891d1e160c1d992450482098440387a7238505c61d28237001a00240b88f871a6e0fbc0048f8720b23e147c589eb076649140b1817d100e3afc3c08a2a82e30e94006800702e20eec1de83ed07de102c82c8009007a35cc6b68d77083e14b428486ff0c8235ea0b8c3a5000e0c2401e800d20b200240b8858300fa058c0be902b1dca09048f7417184c200c4006905902e2002420289eb076e40ac2f18241077210a2202c03d253a09cc1a5826120b200240be8059073e09040188405092d10561c291fa8773) (ReplayFast.packedGroup 6 0x1648c080f51cd63ebc29683b30a491a6e0078d49077e3ec400383ef008605ec0058f13076a01648c080f51cd63ebc29683ad0a4b3f8c045845710510efe0bd800f1a92002c78980070a5a022c6f5917b0f6639aa007cfaf00163c4c0368fb5001e37ac82c929702f63b2c292869b1cd64b241df469b82a22042007c00b1e2601b47da8007001e05ec29383ad0d361354002485f8d96432c40484b68d37002c789806d1f6a1a6c2008ecb21a60efc735400f800e0eb40058f1300da3ed4003840d001e201c1f88172801f0fc40058f1322561b2c73590d3136210047658005094a0dac265400b9f5e003c7da800b1a9248448d58ecb1cd607ec003400f800e003c7d74851902e1252007c08f1bd64b2421f80951a92023c6f580010802211409483831eca00d401e853f07d6003c914817b094a462476547b39f5e0e840458deb007a0fbc015844308b2204c3d94849888e48a2414d26b1bd5208e6608d6481df001c0778d5b0eef002427bc08b1bf903be0038823076620a41b684070ada2124428925b0fc642843d285f1071a334c9188457250a35a41f690cb101210b42918b93172a177c80f87c70472127427b817b2402108407785170eee1c243c182a490a31e9401988b119dd2126003882307661e942f8882b9a420e3441548319a4220ae0478cd290533f943d28d5c90473fb47fd81711ac920861b583f1232905fe908817f1b91206e02e842521650f3e1e78f269023290c000478789ca1bda209c413045a42da2b3c7871e59136e2879206897f0fc421f91bd09b5079e01381e70cce19842b384be8ffb03943cbc51103351e563c38f0d0ae23cfa3c3c56d0ade3c022b2c2150aca079a25ec1ef1ef9027e4878311014e12f404f47859bd21da62ef92988ecf0fcc4d0475993da44da369c2e921de430234cc4f520b9186e30d8add14f6140c572461b8c3629e427d8a7c8c3713f427f8ade8c03001476182431a69179600292410f0a35222e3c3f10ecd161638e876883f70fa40fd44a7875a129a26bc3ed239912e61f68c0e877f0fc41df44b787d6171a230c1c10d3110ce1b68786885f08ec946440f860a16121c7c0a71f6502a625b80a883cb0fbc0f2430983162042159c3ad21f9094e1f8888283e703c421941d384fe300a0abc2d71949027e02f86d2800714ec21f83f1094a38ac9148003103901d6207861a800b001c0028fee80c30fac29b91fc808b0c240c0814709720f240229212800b074c0bd83ad071a38241f4836b000a3dfc01a80611ace07cc797815700da0acc74290130fd61fb429b90b5077e3b840c08147242644f4035830b013e08e40ef80750eb107ce1c6808f1c11001612983ad071a38241f4808f012211847978fbb1d0a01b41c88147000a404c1df8ee083a70e3470481d301223eea0e9c1f3100e44ac1d6838d1c1239a46b381d305670eb40ab806d1d0a1b2c80941f3875a0e3470483e9011e3cbc92c806d0b8e404a0e9c08f1e5d055e159901302020e347048c6b18d201846b3815103e63eec0ab91eb093e12940e9817b03023b82030c06104a50ace1c6806d24b1094e1c6925883e70e34129415780e60eb47348d6702a20e447bf806b03be00d411c83ad081a0fa41b58c67020222c473a851b00a23ff421e80192446424c06787eb0fc611341598797216a42843e3842f03e642b4009838f0bca15d4284400582ae0fa41c8885b02520ffc809853f0a7a3cbc0a78151028e0d6c74280051dc1055e12780331d0a0e440ab8151202614fc7974461811e0244797880f1f750f9e27e817a84a7024470442318316074a0c9cecb0012372a0bdc00702f6358c0c98fb70012022c7024193800e05ec04b8d6282f705ec0c98e0500123edc129901b0802433c0378f7b0472077c13285e304621ea43ca83e71ff2465c7f583b5214a40621f3c1931c0a00247db817b04a6406c200806f04ca178c11c90cf1ef6077c11890b5101a1ea4865800708160db47f583e9006a0e842f58099085a488c79584c300da403a129c1931c0a17c41c68fea8327001c9238193047205ec003824f04a63dec80d83ed0026430c42386012399064e003817b0816023c037806b1e563fac1f383ff080204a40a3815106d6403c80d8edd1d02064c22385dd094a118440e842b09ad0e0e867838c82f70e0c80e8007219e406c1f685df10363edc127800907223fac702836b081a023c795814702a23b74740904f02f61ff240dc00718ca318c04880991c0a18ac7954383a03a001c7bd881b20363fac1c68e050122023c7db8f2b00da403c1c1806d087e403a40dc0071abe3edc40d80911c09206e0038d5f1f6e3194631803d084a020419d898101323caa407c1510721202e0a8806a8ffb118480747f3843e0fc45d346018ae63faa1c1c3830fd6455c85a857307e2177c121860100261fc431d901c8867143c21947f18dba053a3f3c0891b751eae0f080ce8f0718a419e870c89170bac29844758f0611d4599848b169511d623a847716711e6600c80548f0b435c9284783968e2cd423d8b508f030cec141424b84963fba3bdc7731ae21104678477388863a7a3b4c7150e362cba3b0cd6d0072335235cc6b91a81092e126824b1ecd09267f78d4b049234da370c6b91fde15bc69b46b98ada15c46a1469b88020c22246c3f10919186e22c85252002)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x74493482db0b62010c863832908ce198c333843521fe1564278860d0b150ca619982df0e9616c4194858b0c0a182c09d84b10ab10ca63a585b10cc215842c086f306520f241ea835789e2156209dc43b0daa19b2054c74b03a249a4199893f05fe1a5416180c322a616c447780550ab2155c25783b706e6106c1df852107a20f8c1c984f10c160ca2032c09f002e0a8415183ab027616c447782ab00ca46bc3c985ed018e0af410185e10722009c0f1869b0d520d5c0e8874b127e02a402a435785461b6c38d8357090629421abc14f06b60d5c3a184ed114d1b6e5708b1704562bf2354cb01164608ac576469b8d4e0ccc26e461b85fe0b0c32982ab127e0d5c0f1869a8bdb0bfc16186530546005c10181e309ba0d3c08443ab85420eaa2a0c32f0d52086426e43ab8276005c2d8809f05fe0a8c2a086950586030c1d5897112e62aac8ee804f160e16f430d8b2487570bfc04f801702760a8c2a086950586030c1d5892d153624bc2f691dc8c8b0c440cb462f86620d3c49391c88c37157c10a82330c6a162a2f6c5b10082013c0218ad7218e16f457743ab85fe027c00b813b09fa0a8c2a086950586030c1c8822b128a251c51991dd00c6013c0218af5075635722b5ca4d142a16f453641ab839606aa2a0cb2115fe08ac574432985420ccc1a8832882770a8c09d453b85fe042228fc51f1baa0254708451f810e44820b3cd231ade023c66a413b8ad2005c3c991af0db614ec09d85b111de0bfc15582030bc2009c0b38109057a1d2c9348333127e02a6150874b24d215642ab83b705be12c4054841b10d61484322856b0bd9059e00b85690406078c36d853b0276027c370893f24d20b7c199832f02ce13f60639082879f0584720815882cf15a48d7807d0f26178410188ef05560e4408f84fd02ce3db41e744fd804e16c42c9856b0c6a119427e8d5b0ada001227ec51f1de605ec122861a88cb147c27e817a879f16c40b38a47079e12c427583fd065318bc3224167a3920ca474c814f1ac234246698d2108ca15040b3822b14fd1b8636d839f002e0aac1ab865322a619041c88b9518a61e9400246db8ad2005c1518fde88570bfc15582c30ca610ac1a5453b802e0d3c2b482ff0546040429d45ab94161704526453b8586194c26e842b83c6080a1e2c2c30cb202ba09dc569002e007c1518202802f23bc17f82ab250e450c16092a510a6031c329813b002e007c1e883e100ca13c421583c512120a841a7821d020510ae477885302760f4494380c707c213c417f914300ca0b0432c92a5018e23bc1e2890903a223fc2e085c3138a269c4ca846d0f6626da1e2c8cf0b8222d209dc2ff0582195c3299287018e030c42992a5228616c404f82ab027613741ab833106660cbc08f83c5047210ac2d5863500d61802215c23900d610ac29d8b7516ee2de42b3c715029d14ee29d85bb154e08ac54f453b964208ac57f442b829e10ac2db85b3142a2aac53b8063021a3422215c42b0b822b3438a8ace885729b4565806303da34d21e2d287018e030c198811f069e0cbc17f82c10cae214c95291430b6223bc1e285ad0b56463c1b980c7054618d4035856518ba0e5c2158ae9152e1714569442b8b621b843ca80871bcd0f161a785b1054601ac1e28329085600142b785671a6a04b475e442b87be471c2ac8d611a4214ec37d4329944a16cc511413b85fe0b0432982ab05b61d8c94380c705fe450c95282ab11de214c16086530cae0ca410a82a300d60b6c32a842b0db60a8c09d81d106b6053c00385430df72a542e08ae282770a8c2d892690e96190427680050ade159c7bc8d3502761bea36dc60123d61904934452594da16dc50a4465947628f438d8a3e88570a84151842b03a207141ad807d078a16c40a786010c6a1c342328b7d16f61c5c5b3446588ca10da215c2a324d219040048005000e180436d9256862321b408f4215842a0c42194c027003a0ca4150821c8653009c00e83730b6208642d085a8813f0bfc196809f10ca0b02188c21b18b9027e19682ff05560c4432e8763013d0476276811d085616f42dd8a4d15ea2d1459c8b3f1686134419486190cf64922215c42b0a4a2d02215c5c515de29b45b5842b00c606dc692452594962cf456a84d1036e018c693411d8a4a1df45098a99023a2b123bec5b9153a2abc5058ab115662ab41948619099e19c4924452595362854563811d80c606dc690409f9302441c17f832d06221df443e835d117a027c487811d009a49a4292821d0546190c31d92790405260617f832d10fa0a841ae496d918e230c23888d0917b21948a9489189fa2242453cb9518c204ec5ff4891981a2ea40438bc490fb07140e5809f90fa0cb404f919f121d027e1ea83db079a027a441c32d062113f644184fd14b2140c53244fd89fe13f452e4883940227fc27d8a0690fb0bfc19682c310cb195418848299aa2024466d4811811236e22d3c04700f9168610e85a10b4e48023d9c39308cd1bee5108a27099a287a34dc2ff05861a54101452583c61bea1dfd1dd22850cde364888904ca4792007c3ed066d002e003800f1a92002c789835520b2229a1aac00f1a92001c45383bf1f6214947d7839f02f6003c6a4800b1e2627ac8bd816302fa39ac1aa8eca8a4b1a6c7dc800f1a920efc7d8800707de010c0bd800b1e26) (ReplayFast.packedGroup 6 0x18bc0cb83170a760b7c15586531476298c5328715029e458c0b5465391de020c056816d0312186c04f84fd0856005c477869b010602b40b6818905fe0a3c00884fd0c361914005862f032e14ec2b386c50e42194c19b848314ad194e390886f10fe21648458a0c8c8b2944534848314bd18be339867f14a505ae5008a61141e05ac53245678ace295229dca2d145e120c519874903c113f600b813c82d70aa434e820d05f2216443788890f824adc893816b02de0994758428f815a05b40c48083032e1a6c00b809f11de002c30d828f144e287c5148a1b143228943628715029e0cdc43f908b09f90a3e005862f0a7604f4147462f801608fc002453b8c7a14ea147c00b029e0a3c51a8a330e3628ba30dc2ff0d161d2435d453b847a359227ec74b1441067633a867b14dd06260e5819c82db13f40b682ff031242543f287f50e861bda0c4c08305020cc40cb869b002e23bc29d836303a2072c0f0861b0312159e537848314c506260f08567090613345028a710b7e1c5c27f8e31031241ba30dca4f14aa295c38b814e8acf29942b38a608bc31c8438b8a708ad729bc52d847114a910ee21d856a8b7f281403b8a328b5716ac2e185be8b5729a42e28a108a7702b4155828105be458c232819713f6005c0d54465818e056a188c465062202340488f4e862338a404c8dda8357001c0058099062102b617f81ab015914a629585271e2d119678e8df7011e3f4a0fcc5ab149102b604f82810662047c17f8927015a484c041869b11ba042419881d108c905665308a5f0b82283a041c017010604f60e88e38810704a41408331002e027c477813d06c607e4493808302b2472215ec52d1ea506de0db84cf09a22d5a0dbcb4d09a62da2061c2bd01860aac62e85e107b60f741ca813a81070a04198812903f2005c09e8363032e23bc8d588450792020c3a185290622069c0db8a8509a62a321a9cf191e9a02446ec43118016001c0488dd283f304f429d40bd862220a46c44071825202f49439213053a0f14234807103f200a41e983db0a3904f61408331032e005c04f8353020204a405e813d108a0f241e6808302460ca619485298016380c264c091000d0ca6003832907a3024400543299b7204cc6e5413d825202f447784b1023e048c909801907aa1de41e88329027a204400543298016334c2648cf11a0210fc29c83288993053c0bd852909520ca21e8c31119ee36546a88d9b1ae2336c221852f0653098c57c43119c060224005429d87920f3428e428185fe005c1ae84dd0ca6086a0cbc69b002e027c47782ff065e3abc1ae84dd03a207140e586ab0ca60b0c493828102b211942648a430002314a0acc74309d9019614091bb0505005e194804f053a0ca418883c50c8a186c1e683cb07a20f240ac8197002e027c47782ff18ba195c160839103c61a6c15090c900ca18bc28e84ed07fa1d0c379866311ba1192317c39f0c5d195e0ac8657054601aa32bc1590c360ca432288ef0d2213b41cf80170c5f18bc31f8402878b0bfc06183c480cb071403246458e960bfc0e881090ab246ac1f1462f8012208c7f6461b82b20a74422800902020f7a215ca39147a120c51d429d86220bfc1618659015e1a54345865306520564943819711de0aac0278109069e10ac1a5829d03f243743d9896d0052230446784711189056618881cb018e056c0ac92870c1b0ffc42d4311813e0c4406180c7124e0714004806486230bfc18881088b03002466f85c91c2d0c4617f82c30d2a027c0e281cb054616020cbc09f05fe04a415181970c1a4a1c161861b0d2a16020cbc2a3025201ac00b8311032e07442588101032d12c609480bd08d10c4615181290652027c2e98643127e01ac2c084b1062218360808129054601ac1f1460599c617b60478d2e86230bfc1884581924e047c3c99286896312c48e444c9972a1324630456187960f6c27544b1820211a623490f9022704f4089443780be016c73f8edb02623582194c32905fe0b0c08082ff0652454c160839107c700241efc00706a3326441843298546027c15586530cb21a541a883df0186031c035810100121f8402a8065066618bc0219267065211921efc2a307bd0d4634a82a306a20f7e7ef928686a31a54477868b0d22195c1518017013e031c15e91e923560f7c27681d10e9649a416d8351032e18e42ec8e750b5d0d461a88601143e121c51243ab8d7235d21a8c60114390ca60e887e106a21562188c0bd03a2042210dc1010585065e6b28edf025a3cb208ed1bf000902a6881800c802f16c435e801680cb0cc43224017802e10dc1d5401780ca1a542d8864121ea019434a9153015223bc3a184ed0e720d6c1a8811d002e0e4417f82c301860a8404f8009009e0c4486e91c9032e13743558f4b11210476054801700ca1a548a98391013e0a8415183ab11de0f8c37e821b06521c4c1ad8743023910ee21d85b90b8a284a10dc0650b62086a1f1c01700ca1a548a98391013e0a8415183ab0b620f8c10dc55f0436015221bc6b1029d086e10d80430b590f8e1f1873906530ca42dc85c515422a641158aa8865310dc194843b941616ec5254437952616ec56a43298b62053c03184368153005c032869522a60bfc16180c3013e23bc155832901510f8e1f18af7161208ac56c43e38b72171456743298e96)) (q (ReplayFast.packedGroup 6 0x30da0fec6310c6e18e444581fd25d617442e98215232e2e3a10ac1e90cca196c3799197042a09fc0e98c3d011a2f0210ad197042a016416582d506be16c433582d9055601b417383b908ce2f5423a81c7039a0e2c194856b14a629042a98a36842b2ef463d8091186d07f631b86310c7208540fe838d007a1d4c222916100a206fc42241fd9116086c0ab81fd177e2edc5e085df177a0e8497941fd82ae024404681d300da32741fb81fc8437055c0a78bb9187630f4206827f07da01b462086dd0bbe086a140c3a70859086e1b685ff108e27443e38c45094a0ab45ee42158c62055c31c821b042a0fec0fe421584362e3c1c6821484372e3c10bc38d1731085604b8c3683fb055c61e8c1d18f6000496c81f984c62f02088c515067e03c4387866308d502b6088921e80e302b403841b79e3614a478c419d811e334209ec009027a0d920cbc19719d239346d94197832e33240478cf4832f393404a8dbc83131c142c8416f865e0a841b2416d841e08a20b5cd0b1ae204cc67840ad815a2fdc04b8c0482b30f341e483310666148209ec331065e1e2209dcf1d1fa602546aa41239ee23f5c7b340bd8ade3f1a056c093012a30fa04fccc10a3d020e197920880fb3b446ba407197122e4404c8ba4809f0f2c1ee8614808f025404b808b1ba1005e0e8874b06c9004617f8017009e004488982db02020d72008c2ff002e013c16d835d01060bfc00b804f05b60d740e8809f015a011c0088b1d09062c9a008c07d05fe005c02782db06be0d740e281d1013e004458d897312e22aac005829315e61ce410b821318ba0b0c2368659162a01c446e401180fa0bfc00b804f05b60d740e8809f0022120c552401185fe005c02782db06be1c4c1ae81c503a2082c04f80bd090625ac4b4800b05320a4c5688af100221ce42a0821704262c5c58f8b1918ba1704472832b058621bc32c883d111201c493892b7070a140c2358b12817b120c5414047815a0bfc00b804f05b60d740e581d111de13b403e835f0e26071405e84d30cf61b14371888510fe21cc3e58101058610dc34a811f008e120c53a88e51515011e00b807d05fe013c16d835d038a0d7c4758739008e2a440859024823f0c8c18640bd855202b417f8017009e0b6c1af871306ba07140e8820b017a2dbc56489cb151a272434e867505f20c8c08f821516da16ec42c886f10ee20f43e087a101c22d8409182c103d2089a091c6590d2a119c5b4838524e1047e17c82ff250e0b0c0f4869516d2170447288770f42089a05ec0ad05fe005c02782db06ba071405e8483151d02f603e80ad021a02f2023d28703c60f140148047065102f600b82ff009e0b6c1ae8101013e005c17f804f05b60d740e281cb03a223bc27684cf250e02f425890cf1dd2000419440bd899e047c091801907aa0f3403f8845017902b603e82ff002e013c16d835f06ba07140e8809f11de02b45a98b0f15120434389873916b61ec44479024815b0bfc00b804f05b60d740e581d111de13b403e835f0e26071404f80ad156e2d445428b0b0ce20c8c08686c5226e002c3e787d3053221cc4438adb11ca1b8c00881b6815b01f417f8017009e0b6c1af871306ba072c0e2809f11de13440568a87161a0c8c08686c5226e3b6c3e98927110e0b0c33786e2815b01f426882ff002e013c16d835f0e260d740e281d105c6027c47782ab0ce202b409d85c10ec6040416184370cb21a544f7873900e104ee33884d10e26071442c886f10e2222441786e315021ce458880c389fe0cac95b40ad94e62a8c191810d0d8a1d64371407d85fe005c02782db06be1c4c1ae81cb038a074404f88ef00fa02b4061813b147227f45278a53141a19c442c886f11121ec439c8a5682770bfc00b804f05b60d740e581d1018602b403e835f038a082c04f87390e2623bc21586d7033a0aa4362813b140229845328a0f06461a7417c885910de1f2c44487c10d3e05bc812413b8d8a120c5028a710f622234417908a818702b417f8017009e0b6c1ae81cb03a20d7c47787430acd02b617f8017009e0b6c1ae80838d16086a03ec5b10d7a01f417f8017009e0b6c1ae81cb038a0744477813b0a82169c04181012225020e0ac84ed062e07f42418a0c80fb0bfc00b804f05b60d7434a821a809f05ac2d886bd066e05ac056816d0312020c140833105be065c00b88ef055604f427680c30b5605640fc804f00fa0c5c0fe8a09142e27e45068721099a01dc0d88e3122c637620fec5c114d628c45018a51099a01dc0fe431794a629bc51985bf142a13340fec2931be504ee09d852514d104ee09d8a110b66284a09dc5bb0b82299a061c0ad02da062419b88ef02d616c41e2808305020b7c34d809f05fe0c5c09d8397009e0bfc34a82c3228607f447780c2872f233c46688b487270f4c944413b8d2a0aac863855f04660dcc1cb83930c420efc1f0813a862f0bfc34a82c3002e05ac2d880ad02da0624041843b21ea08cc3198316866f005c8898743062d0a3e0e8874506c505ae0b59113002e0a3c389831782020d8a147c16b0e86053a0b5c0ad02da062404181970d36005c04f88ef05fe0a3c00884fd0a76186c322862f001605ac5298a3d14de29c453084cd0bc20cdc43f86e282d7005c477809f0d360a041988083015a05b40c482ff051e004427e861b0c8a) (ReplayFast.packedGroup 6 0x16c40a7890d06ee0dcc2d486251222244c38a89148df716c41bb83730df616b416786be8e0b244c38c89148df716c4431864b004e256c37d86110c16080c495890d03d63dd237dc5b10c96053c4ef86fb13c21c6440a89848df7192c4ef85b10cca1bec39a89848df7053c1ba83730e4a270c55d89d51152269423989b50dc7143423146db8d4e1b3462b469b930e16cc4c1433785d20cda325c64b0b620dcc36d85b70d351b6e2d8801d121616cc94889108c9716c4332814f079600741e9860f0c161aa403786db1226244438a89150c9612ec31490c88db716c41b983b70db51b8605b8e5c8db716ec2de8996848f01bc1238d5a8d8f265c4cc871513351abe2d389368ceb19d448946a986ee009c90b86870b1d1a6e2de83b713211a060138863040119fe11589468cd719ac4ef467591f61c8c488466b93ba1c8c4c2466992f2265c39189988ccb1994333cd5f1ab519963bb80068cc70f6c01281bf209519864aa871f12c114861ed83d3072a148232dc6910409111600e83d3088919666af83628caf1a5c22845dd8bba3f5c80f4653933e193c4d44651803a4a42327c37506e6123c23b88a124ce2672326c43f1185105e20b9244849b3df41268d648c8b017c25a82368c5f129409980608c43152c739461f881232b2089c1131c7a3a3209cc3f10271186e7e4826384c6386a30ad2a501a5180e2c782510b1517fe1b583e9100517f6308873b0ded104620887f68bc31b34342872b0de5170e1508eae8b7f1b3c37c45ab9e3214dc78b45a792921c8c4a342878e5a0a1a2aad07d0ff50b1e072833f0a22066c87691e90aa903a607480e50a410ae6176868103de170c15c830d0f7a0b1c2cec75b01f1042608482dd06c115f62738904801f102c00745798ce61aca1a4c319069115d60048dd28ad7072c8c3456785fa0d72207c687081d1196178855b041e07bc34082b50f6a1eec41e88370f42219c2ce857b0aee088c23285dd08220fcc14b877f258e17fa0a0d2bf02821e2c3e8455f9c7e04c46884143828204c40a14177821a05da158c1ef0561154e05c80b5113504ae88d81310256348a2a0c68103de14c2095c12b1a1514ee17e835e81f703ec008452b8ba60eda294c0350bbe090c32845258af2193c2be4131800e04c428f80090116372a28fc0970015145642a87288a270e8c01b4507843e1d9227ecb7116e61c8c59842b781720ada27cc1cd0d5d13ce1d9853723a913b62ef82430bf9133600e805489870f2c03744bd8d1e1132161c255254a460c16189868963177c11f8650895b144c6e144ab842218642cd40c7818e4a1a0bbc323226e05dc3c887d088cb0834148822288770ebc32842b3800e00246ef840d1eea0eb42328f790a6e0fac21d8e5b1e660aca23ac809085910ee00380091bbe10346af800508763bfc7ba83ad06d611947bc853707d633842ef83eb099613cc252817b13623af221dc43b000d119600380091bbe01b40478efe888b0a7c864443b8012023c6ef40599fbe427c02c82010d2a454a21bc6f70fe22d5a215cd5f00091016362811e87f744d46e843e18676066a1eac3eb234a10b21dfc40708b214b428343b987420fa4205803506d6099421785e308ba17ac83587a9216a1e9c2cc85752196203442a9223085a187c21884c309f21b1c25643978c0604221c5d1af04121194028436587e221221aac365012e0d521b8c001008d0d961f78537075a10fc1b280971d6245dc0234365805e04d42529228866f19f415a432b84064a9218bc68902a9040e155801105c20b949438103230d0c3e34592a682330464187430d8d0207bc936822685cf10342058ce284e7138422642158742217a0fec5950fdd07e60e4807e82af07e4139823d02ae08542f881fc84e7055c17385f105ae09cc5d142e7842a07e417385f105ae08ec61e421583f208540ab85f105ae30741208d5f1745055e10a81f902ae090c60c42e783f2090c0ab421583f208e45aa41f9842a00240fc42778b6e12f20fcc1f9000d09ce8678c1c844b0eb441241f983f2085411284051731089616b827f042a06145c941f9842a0b5c0fc822504ee09cc627882518310b8e01c887483f307e463642cd8a564032161c71513150ac61078530855b12ac2f5421b8c221c544c4421785560ac485742158016001c16b85f1189e00040488bba83fb0b5c61e41f9843607e40fe8157042e08545c782ad17822e8c04381d3030a31ea156c4050bbe2eac334865b1732162c1d78651006a4bac5c542158012085210bcb81042e025c16141f983f2086e2f8821a83f3055c15681fd044a0b8c03681f907da0244166838d252e41646438c7518fe2f9464185df06da101c1d484a50a4e49f2166c06d0cd2196c3358bc71786162c1738bbd176a114c2b6844723522ae410f8bb683f3089416181f9194231ec1668d5685c709fc0e9808d17820b0e1c68c7a855b07f415682c305c601b413f800685c709dc0ab822505c632ec64e8c21192632c41f684070752150c01642e384ee089417185df061a0b9c7eb82cd04fe407c01a8c1c85c7177c112830d1fae0b34171901f006a2f2a186c3f718f6306c6438c8f18ea101c1d4853d00590b8e7eb837085870ab40fe864c855b07f431d8c3d04fe01b4620827f1892312c61b82e70ada2f342ef837084370b5c00342158002))) (q (q (ReplayFast.packedGroup 6 0x912332c01d07a601fc86486291c31196e07a839a8c2b10a429292a50a4a257c02b858713ae0dd41b9891303de1854183831713561afc93389bb08de175c4cc461586ea1854325c68908991856456802513561854370458786ee161a292c05706ee007430d86870a4a162a30dc0272561161e34385908853015c37b421b80de086a146c28d085115fe02b811c85ef06bc17b428d813a22fc0a7801d07a615fc2c388d10e4e1c7446488d5221a1cbc04288bb051a22ca2c3c09d117e15fc02b814f0b0e232438f85e111a9161e04e88bf0afe1cf444984e111860f6c1e5837506e61fe4168846708e6231a2bfc14f07b60f2c1ba802511a613c439188d1062e0784344853b819e1142214c0570dee0474469440f83a20e6e00e805087031a3c1ba8450851b01dc6fe4287804e1a3432d421b8702086a125c01d00a505360a5814d06c24aa4196859e82cf0f2c422409d813a05ac04e847d02ce0d8a122c6290c91059e2d8801d07a60a84864809f803a01541cf809f02cd05ae1e5806f016f0a8c1b1409d88fa015c04e83050b9a02dc15187351d5e0e4c32440b788fa02742eb86a502ae02dc1a78e86816f015c23e809d0986009c90b85cd060a091439a8eaf051a245c1c9861a813b092c2618057029e027414680b705420cbc75782fd22aa091449789250e360a1c3148932813b092c261847d00ae053c00e839b0c720d3c0b5892f050e027449242878e361c84499828712610e6e12584c30975092e02b82a304961bdc036825c84c7211412e424b8546055c23e8057029e0f2c01383750c92092c0fc86a706660d7c29d82d106060974869806d04b208142c38c5708a61c24930424b8796073c05b88450975092628890ec848b092c124421b9aee09047c7420786ee0dcc3ac416b9fde09146ad4113822605aa02bc057085107e60fc8207139a1c544e542078e361c844f341f993c6279438b89c6816f00741e981f880af086c2078631040e19940a7805705fa0d7c7578333051a186c1314057840e086c0ab80b700ae0f741ed837505be0ccc19686d50afd015e05b85d30cca081c00e835f0606015a05bc0b7073618c433282070e561e4c3258e770519192e142861b128224d40f78f870122378220ac0971a6d086e10380b70c22182c10d88530c9501961978064881f081c05b8027081e1054308821b0656192e0f68f74882b081c18280b7004e055c352841518ae326c345840f0c621994757828d0c3625041618934882b081c332830507ba0f6c39a841506bd14962ea815500ad11f600e83732401095614c891e840f11f43328207123e10a4325821b804e31c2103c6650436095c23e8793016e081c1498936840f142423e825503fe260c05b820703d217c4292898510761e8c0f0898705f24862284c37706e6189c5a44255804e0954307820484ab086c3328256843711f405b82550436253a12ac60f13060954161c1ef1ee9086e23e86111312183c4c1867904aa02dc103814f06e64a9416189870436258c39082a90d8a25fc3d2833f0a221bec08890ab0c2e18c44be89850a1240b422d90408f4b258c1ed802511be049c32f88bf0f2b043476b465f803a031c02841ed8cbe07ac0f689588f2719947d7477f8ba6174433447258e4a279c38f89ca8e4b1c9438c89cc8ef31c9439389e28b5b16b44f18727139511f605b866508f91d9623889ae88fb0a6c7d7439b804e0e6a123c9070e3e443448a40b788fa091c34286a507ba0f2c1bb837500420f4c01290a703c244a416588950dce23dc226890101a602dc73c424788fa1d94886814f048e1de4488477d80e605e23bcc71d1229091e12388fa84e71a3c139477793ca1c644f1447d8eca091c214814f11f6244c33a87050e4a241c31885d70f064af447e86550a1a0554481847d11291d9612384290cca053c00e83d311f623d43bb89130e0a1c9448386311c321d923bbc14f0cca10a41238777004e184490b864b11e51dde47a88fb003a0f4c33a89110e4e1c7448389150e5e18c43b2c0850c35086e4c3821b13151d8e0a785ad0e461c6470c89e48df7053c4c489870e2a1c844c58e1912fd186e30d826f04ca37b2325cfaf04763dd21a1cfaf06863c8a123c4290cca0ddc01383730c961bec31886110c1623cc485820310a623dc0f88f6706be0b6c2d782468df700748a0464b885219940a789130c62192c48887150e42245448383330e1a1c4470c86c10da213d428688d711f2240c07086fb060611fc44a46fba272068c0e78177116d192e21486650c621734182890d06be3abc39a824711ea245430c8fc88b8b1c844bf45ad8e461c944e345a191561c8c44f4429840e3fb2146c01d0851098e4a4894b0e2a251a123c90d003a0f4c1978333066223d448a8393010a186413142078cca16c432586fb0b421844305820706ee009c1b989dd13a624bc2d486271222080c4a381ed051a3d9a103c5a10c1618440ab864b0b6219941ee83cb06ee009c01083d306e617142e085ad0d4e1b3437390f7040e091c3acc6250b51091e1e58247125516b60a789150e3a23ec486837706e616b4395c2cf15811716305814f06ee0dcc4e785a90b5a189416782db13b60d7c38e89828b430dcc2d883770c961bec39585c50b52189c2d68027003a16822e2c37313ba17042e289cf0a56264a395c6fb0c96) (ReplayFast.packedGroup 6 0xbfc00e86571c3218e48a883428caf195c39189730f2a23aa32bc9750f2a23b217fc3db004a04941248120851b1ddc391871d13cd07fe32b84f0818f027c0948057029e0f6c01280c70b4e0aac3488287024a1b6c09681ff0e3a17d40b38113051a138445784891359059e094816683ff0aac34886db013a015c0a7898b0e3625fc37b91f909c2227c244897a825702740a782ab0d221b6c4c5871b12fe009404f812907b6015c143812506ea0dcc089812b051a13842a5889f12f6118c239897c825b015c143809f013a053c37b82ab0d221b6c012812907b604940ff898b12c61c6c4bf84e101a225fc09483cb108a3b5c6ad810d025a237c0e38f2283ff0aac34886db004a04a41ed812507961c742fa897709c2034417f8ed70f2a0b040ff88f08b4f027c094809d029e00941b985a701aa033c34785ef0cf6138434a85f50dc31a9c36686d582ae315a34ac97d08ee25fa33dc09f0252009406a861b8d1e0dd422645a7813a14944a78531089e25ec2448471113e0e544be4531829e027404f81570b4e262c38d897f09c214c22d3c6cd0d4e315c3478531858625ea292c14f06ea1c74292868f08a1149602b85250ded059609483cb02c9149604f812907b60f2c2758e7902520f6c01284450e5e048484385250f2a253405c89648a4b236c05c88e0888b26b405c8960818f027c094809d029e00944c380c70852086e27089a90436257406a82c3817239e210dc14f013e02744c380c709c226a402b828704360a3445580b51cf10a3634891f8843704a4012821b01a10a1e34886cf0de5086e17f8691018e04a41ed83cb004a04944b982c11dae043447581ff838e0d0c7919003025a356a0b2c8450225031e09483db079600942fa89c70d4e1b340ab8c570d1e1a4427580d51352257426780b91d19027e0a7809d051a086c06382c30a4a027c0b281ff09ca17d436686a702ae0a1c62b41ff8b6207a401385ad09c619d410282f10efe172c335820f03fe1c8c24389aa83ff25744d489e30cf614c20b2c09f0a4a0b0c0f480c7013a015c0a7837703fe162c32a868d02ca25744f1877705d20cdc10387830f7619ac2d387a1088a19d22fdc22b230625ca222c211052208820b2c057029e149404e81ff06ee162c3468fef018e16b486a856905860dcc391871d02ca26ac4f38239040e17ec33a86650cd6211c2dd90a1205a385c2438471246107fe04f861b0585027e29280c704360a3404e8057029e17cc33a809f03fe1c8c3bb82070cd609144e985b71fd909161bb8ff283ff027c0a78525013a015c146821b018e17cc33a85ad0586278c0b2871d03fe09144f389d7068619942e0824f223d027e0a780c70a4a015c146821b0be60b0c01385b10daa1a5410186e1048a0d0c1278445013d1b860a7828d018e149404e8057043617cc2d686d50caa19d439187770f06199414d85a71bfa3ebc03b86390dc11b5636a828c8dc31d8c47546d5803a454c028465f86ee1a1c2e8858a8a4b149416145f3829e139434891050be90b0e161865f05190b0e04e814f058616542f986d512ba3dd40f786748dab0b0c2f9814f018e1c8c4af8f7503de244a2f9c14f018e1654146821b09ca139c16186150e4e25747ba81ef0be518564cf89c7091211c44528395135d17d62fa89cd0e3a271a2fac7270e3e27922f9c9070e4e24422ecc9070e3e24522cac01d09020152161c0c704360a3402b814f0586161e1bb84e5076232fc2bdc9c10e4e274a1d8c58713821c7c2f089da8587031c0a782c313ae1c8c4e9848107622642240c3730863175c1db43b1803a1daa161c057003a49fc02a40c7813a015c0a783770762031c2c8858d0b0e1a34349877f130e121c4bd40c7813a23ec04e8983076202740638989051a086c272897f08620b0c4a74431813a015c0a78691254a1bcc4c386cd0e36262a063c3b104360a3404e814f0862261c390897f09c625ec47d8f7503de253c0638489113d10c604e83b111f63dd40f792a5129d0ec604e8615130607a410d828d00ae053c1b483730762262433c8fef0db217cc2fa8fe5189a314424089870e4225fc271897b11f617047f68431130a173c2438978886316542ad85d90af60e7c41a80070ebe101c218927c8c37009c10244818c2a186a1d8c61504360a3404e84e509ce25fc4bd809d004e120424183b1130d120604e84810906261a240c5d7090225e230ac21b051a027402b814f06ee1854272868d0de625fc2c586cd13161c6c2e889868c2b02744c48057029e0dd41b98fe50daa1dfc2e885cb130e261438a8721070e262c4bf897d0a1a237430a46d586ee3fb42c586870d62261a10dc09d00ae086c2bf86f713111b06163897c8c2b124444f421b80ae047410d42c786ea0dcc371421b80ae1bdc30a828d029e0f6c012877913c6272c38e89e7043605941228343049e196c0ae8161230622b41638126848b1de44e581cd0cb622b2111c75d0569059649881e9029e278c38e89e70d4e0bd434e809d02ae1de44e5805706ee009c1ba89130406080414b86950b16315c87385b10b961b044ba866b05520c6410782230f361e7c3e587c10fb644dc11583450d5e05943148e1911d9086e02b83cb048a086c4984245829e278c38e89e70ef2272c02b865b115a073433282450b4e0bdc476833f01ca14440cf4245853e)) (q (ReplayFast.packedGroup 6 0x53c39188d1010a25cc8c1828c810b031c0a783410e4603742d0808505e219d2042c14f025a0aa4475808501ca24bc14f801d07a601fc14240e5829e0a342d692bd0a1a26e4070834106e60ddc316866b01ca0c7433a820f052e1f0c3ed81af068902162d681cd11d60d0400e83d3010904b62d681cd11d60a341a0801d07a618a4042c6af010a0bda06ec2a90682053c39185ad051a039406388eb063a0bcc06d80dd0f86047607c86250c5219ac10886ae81f3082c0a7837706e616bc335820f0ce903960a7837706e61a84351866b137218942d7850d05b61c4206ec14f0e46031c47580db035a0bcc18e828d0f1e1f6c1a2828b01ba18a495e828509ea1df206ec341052a1aba063c14f051a16b41a0872306e60cfc0e187630492144408890ab0c5225cc4dc866b105a1abc83f82a90422031c45582f301ba1f0c3e792bf0216032e3328198818f053c2d6828d0a220cfc0728665033d02760a7872306820094094809d016204b42d6828d05fe032c455909301a2421c0d98973063203e4475833f0a2242ac06340f986ea04340a084c10899032e094814f025a16b414682ff068202c4391837301f223ac0d4813f063a032c2f7895d023a26e415382e9058a25cc35180e10f6a1edc36890ed0f821e343ec878309ea05e41a282670d5d04fe0d480b11352421c2698973063204340a0412d82520094096831703c20352096c129004a1eaa063c66b018e1a84094814f0b5a0a3417f834101621c8c1bb83750982112c873897305520c6408e80cb11560bcc0d98141021a23ac3b181f30c5226e435780dd04221674164411d816204a4012895d019e0ba416287b50f96101447580f9867e071c3fe40c78d42053c14685ad06821c8c1ba844d13ea1a5c85c878312ba26e435782a705d20b1418d82110f6a1f0407088eb013f0cfc4df409d813a0474096814f0e46113c04f80c712b9027e094814f0b5a0a3417f83410e460dd41b9809f05d20b143de875b029e1c8c2d6828d06ea06cc22890b91372037407c412d8252053c39183db079613c44d484d31cfd047632881138bae133204ec09d03c2053c3918057018e044c22189a882270dd4087c69708a5031e09483db07960dd40ff409d8252053c391834107b60f2c1ba8373013a13bc278812d051a257417f80b3013f16842f789b908a21954349878313a61abc33a831b0d460ba415381ef041a0a4419b87b50f6e1f043ec80d901c20d1447581a3067e1e5a04ec14f013e113c04e805702aa2aec33786870b62173422189a312a624044d282e90561027e391895d0172113c4d4409d8aa6254c05988a080af053c02b809f0252031c089810f023a059c0968fef013a279c36e8e8d089e111204ec057018e053c0b3809d0cbe027c094811d025a043c1ed80250e320c7c4af89d705d20a1c45681b30166392c48c87bd0f6e1e2c3ec8165068a042c090817d0fce04fa143c057018e053c0898167013a197c4eb810f12be047404f8027060e0c5c4d58c9b01721c140f78e5c813b027c09480c702ce0474096810f013a015c0a78989129e3fbc36e8e8d016602e444f831712f5086e392898b13121c5c4bf41678852031c342811d0d4a027c09483db079600943fc88450596315c36781251cf204c46ad411d821e031c04f8129004a035418b80ce8227044c063809f0252015c1ed83cb0d0a1b3436d86f105961fe2089c0c7013e04a402b83db0796044c18b84f1023a027c094810f004a031c089831701aa0f2c1ed84f112be26ac05c8e8d099e272c17f81648227044c04f8129018e043c01280cf0afe04b61ed83cb06ea13c4095c68908a1044e04f8129021e009406788ad12be02cc73c410f83c2031e04f814f050e044c096810f018e16b4012812907b604941b986571fca136c28889b908b205ea087c12d0226043c095852505561a4436d410f825a053c3918113021e02741b982070cd6059c2d985b913ae14ac3344167821e3fb2096c113004a027c09483db050e0494087809d00ae053c1bb8373130e258c34e82a9025a26247f782070ce21b64390866b12fe1b8c46f86fb067e044428886170c5225f438786af0caa08442c589830d36156c2cd902d208220fc22d8832825b02744c3811302ae1b6c34885a6825704b42d34113804a027c09483db050e049404e814f0436261c4c587151312059c09582c30cf6044a161c09d043604ac4a78987029e262c38a89890712027c094802509c20354298412b829e027410d8167130e262c38a8989025a04aa0b3c167013d086e0a7810f04361ac47f6421b829e0a3404e8389013e04a402b802504361bda143c09f0252027402b814f004a0d0c1c485c5051a1b3c1438e3501aa14944d482c312b917160a7809d06860e2404f812900ae00944c3898b0e2a262436782871c6a253c06a85310ded0e262fa91ac868702740a7837706ea439c1a183890b5a261c2e289888713027c094805707b60f2c34784eb0ded0d0e04f812905fe421a087c09f025202740a780c70686261c4c487150e42262c4bf82ff210e027c094809d0686053c0638989130e1c844bf871513160bfc02b8fef06e6258c37188df0df60444312897d130a0da41b98ed71fca001c087838707120fb491346e38f2a258a1a1c09f0252053c06385ad051a0bfc843809f0252053c06385ad051a) (q (ReplayFast.packedGroup 6 0x16c403f88450172260c6df8cf706f202246608e7081b725ec059c473113d027e20780e907b60dd41e98373013e0b741998331139a23c428e846b07ce26f204fc09f00ca0c141af409f80ca0c1407483db0796009c012809d0546013c10184c3065602cc04f81c101b6460c093844901a613a40af409f87b60f2c01284ef07b2027c8c180db8c0224ca04fc3db004a049404f40b380ca027401382a30656130c101804f038a072c03283db0796009409081d509de0c5c06a809f8c0211a445c406581d2053c1ed802501661c84032809f069e196c06d88a505460a840e281cb124a24f4090890f045625aa06dc3db004a07240e781d1024222bc15182a102ce225c44c822b1139027e032814f01661c8434e80e9010a0ddc00e898b12fe047c44f82fb0282258c15480db0df6070c19f8511013e185c31486250c7218d443d82ff03421954357866b0b160364190821113061f1442091da81b70214059814f0e4225fc08f889f0282258c15482fb01d2262c032828b0d3a237c06d8323028603e419180db05520bec145869d0f8a1e8447d82fb0d6208a20a1c6170c521894357866b00ee11520a0c0e9010a262c876850d0281047e0a780b30e4202144bf80e91316068c0e381cd05fe421c08e4065829e02cc39080e9010a01944c5897f023e0ce436890ed0a1a25f423f889f039a0bfc427411f829e02cc390808500ca25fc074898b06e6047c08881c712fa11fc44f411f810a01940a780b30e4225fc0d1811d039a227c0a78721010a25fc074811f1315050623f897c823f11fc360411d804a0f6c093808511be258c36288bf023e04343e787d10f721e2c0a184c109a625ec08e889f0332253c22782ef01620b1208ec323055203a4042898b029e04749314065829e02cc390801d07a6019420781f91192070403f9109127a002c149890680cb053c059872107b600940948065028207e40bb812102cd05060e48129004a0f6c09090f280cb053c059872100ca103c4b54065804a04a41ed8125055202cc34e81a301d2053c00e814103f207240e888f1115e0c8c086840505f6036c3e887cd0ea21e44105817500ee01944a54141829e02cc390801d07a6103c0bb807f0282442449e417786e6071408888a508fe26ba0a0c3cb0252211447181d50202043403b8ccb026236c2059c0e9010a261c4f2833301660bf41af8085130e03a44f282a3054224bc2fd8946816702144c3895d0166007402889c7010a261c07489e503460f6c1e58025038a072c475812111a213bc42284d102ce25cc191810d0abe02c40a0416786664212074c085029e1bf40b381f901d21c544c3817712ba06a4059c1a3039207440e788eb1156234406d82ed01660b142ce87bc8353053c38a895d06c619f414582a3054224bc4a38911041a0bac0f582b50f761e84110419f925e08ac4b9417d85460a8433f892e82ef059c042814f01d21c544c386fd03f20bf40bb816f02fa053c38a8973128e0d8c151822b125d05f617e832d06c105de0a7871507b600940d181c903a2073c47581211156234406d817721e625ca0bbc6c306ea0dcc0bb84f50a06118c4dc40e9829e059c37e81f9010a0f6c1e58025131205f40cf80e9035207240e78845024213c446981b381a211a20d4c14f02ce1bf40fc8085131205f417e816f129206a484c912f065a06b61518975045624c20d4c14f02ce1bf40fc819f07b60f2c1ab40e987b60f4c0e8801101d2155a0cfc17d073606661ba886082fb11f4489819f1356059c4f1895f0cee0bbc0428989029e1bf42d8817d13ae07bc0cc85cf13be156c90c879b0f3a20f441384ab10ce15dc4a486170be20a84324419993c60664363417d833e26ac0b389e3029e1bf40fc8375004a0dcc2e986930d8e114422684e302fa033a0cfc16713c6015c00e8373033e06a429580548353244c4af802713ae08141bc85c103de26642e78f7c833f053c0b386fd00ae0dcc0cf852b0d8e059c24389e2833f277c489820f13c616ec4af82ef13ae110c186416782ce43c404e819f13ae059c182805713320de422489aa833f02740a78717033e27040638481134626440d4839508de26ca0d4c4810495067e0b390f1029e1c5c0b38305033e06a40d68449133d06b60b383050dfa009c1b980c703c2254c12581d1157605bc1ca8c9b0b9a0e4c49d8901133a269430c81ef070e3e5a0d4c98f018e26320cfc167060a015c1bc88150b6217344c988fd03c225440f782eb00ae0de433c8223108612ac2e1893882cf1bf40428057029e086c063897b025b0274240898301cb0de44bc408580ae053c1a080850dfa1c6410d828d0902031c04e899913560de44eb4085810a279c0a7812d0b5a0d044f182f502ce275c0cf8669058e26ec1ba837308fe11c41db88ad1356173c430866b0cea03944af419f93c6015c1bc89ab03330dcc24888ad02fb11ec2f789ba82cf059c26641798b96081a0b3c3730a5504b604e812c818f0dd401283170d12112406383010a7504b604289e702ca277c4eb805702ce175c489899906f204b44d54167810a279c0b289df10c6257c4eb80271226081413b41658b9a081a09fc5d713a904b618b88ad05e603940f0895e81cb16dc06ec20f0a8101e6344830100f1027606e85d10d51021604e859501090376307865e818f0dd4271864a810b) (ReplayFast.packedGroup 6 0x5c00e805101d21ccc4f1839508ee26ea074c9cb01d226240de8913053600341ed83d313ce06940b785171e3503a600e8051001a0c0c074835d1396005c39c89e7034a244c00683db003a0f4c197833b0662252428e88ed052601dc6fa40e99396005c39c89e7034a007402883db07a6071428e817a802f0074028800d002e0c0c07441a98d420dcc8148c790b32116c3af41a7927a1d2c49b40c38e2600341e58509130a24ac39c874913c22774338885910de222406188e9034e0c944b7811904c5069e27a84fb02ce26d20d2c4f509fe13ec4768167137503ee12c8925125e24cc472886f1112030c07d88d8817b069405e8fee834b15c42b98fe081f70cc401282fd05820afc1ae84610d2e03ec06841a192f606d446140e9a29203a2097c01d00a203fc008409f825e027a0b6c87713be1e840b6419983a2428a0c4c0011a9502ae01780aa82fb251c4c382f711d505e6343801d00aa01442ea8ab4825f00741e9812e827f0cbc09f408d811a022469241779a9e021c78b4175801a002a08ec653023a122424289c6823b229408e88aa828305d44518141114105d60ba814108f2267a0bac9af090a26720a1c175028626bc24789b882eb22944558477114505be1ed837507a60dcc231846701e214720b3c37506e603c4235416587b60f4c0c0851c82ab279427d89c6828711fc23c89c6828311cc23688a4827f0f2c2b58844827b04f40dc81bb12fd04f644f81bd114904be3c08284825b278c2bc89d6810b0bd41a687db10e61acc338867313ad005e0428017131103a600b80e913cd044e4f289bd08e226b2006c00d002e0366321847c81530c641a3404f9abe0f7a006c37706e6244c05489d701b2044c0068f7d0b6e277c02785a8801b044c05489d7001a278c48981ef0d7a257a089c00d0226278a06cc0a9001a278c013820506021a2c06c86430d75036600689e3004e02a435e8204815300344f183770d0e036405486030b16190434040a9801a278c00e80a881b300344f1868706ee00742c780a98baa0152006c913025a003406c8949041a1c4c145837706e618ec320864324f2162c2c689df0cde07a42dd80a910b10366006812d004e190414f8643048a08042c6400d810a26241508085131203a44f383330d4e04b448982f90d3a0a2c1bb8027003a2524027820d234e1c344ba865505520c840c482a302f207a48aa821d13be13742dd80d921360032096c12d129204bc042804f01d226244f391a7035904be489812d129208344eb85c1025d04b6489812d041e14244ef412d93ae244c2e0812d025f1c4c47288770f420be41458228825b02141508988824f085c8f5404b85b2012a090c7370cc90476241864e82230fac279410f875e14a207cc683056d01e61d6807881871c5c06140e381c60f12072c7450f0d038621a84ac802f1b5c00b40dd87da3f5205fc033017d00b61f6802c819b0fc4914404b85a2012a001c12f000502de1d98f0680f30fa47fa4065875a1352027c63908f9005e0a7801d06e6019403c8595002e07e41cd83032272013c31c9200809f01e40a78595002e07e4032839b060605bc02791a7016e1c84063c96b018e249205bc14f0b2a005c03c806503f20e6c181913902fa25ca027c07900ca02da00bc07900ca0e6c1818557009e0a8c89c801706621482027c07900ca0e6c18184cd06e60edc0b585b1027a14ac1cf80e900ae013c93789db126617dc6fc8cc104e1032e0f6890b11ee07c447940c7845624f204fc20d041e250a03cc0e9010a262c03c894f013e02740b2811f1306261444f82ed018e16d406e88fa818f021404f80c712fe047c44f807907b60f2c4bc813f09d206ec07c40c7813e0214059c0c712f604b402b409f829e021403289870e4225fc2ab8085029e261c390897f00f2253c17782a701d2262c032850d0a2225f446f80b312c6027c238897b09c61562059c0e1010a261c34e814f01d2262c1bb83750da2439c8d387830c2e1894357866b064e08443e2884123b611c44c1869312f5027e185808511be261c06688be80f303a4042898b029e0ddc1ba81e1130e1c844bf8079117e027c87380b312fa032c28888df023a069444f80db833211c44bd40cb810a03a44c5806503c2261c0a7872112fe01e417f80db0196237a06dc37506ee03a4042898b013e439c0f08987029e1c844bf8079117e058c066c1a7023902ce1ba837701d202144c5809f21ce07844c3814f0e4225fc03c88bf06e6143408888dd11be04740d2889e813f021403281e1130e053c390897f00f20f6c1e5869706ad01e604280e9131601e44bd8987058e11c44be407986ea0334271810e80cb02141ed83cb0346019404f80b312fe047c03c84ef03c203e203cc085013e019404e898300ae036c43180790bae03944bd40db810a019404f80b312fe047c0d1894f01b603e208fc09d1306015c183831712f60de44bc85d70d7d03e64a7889f01f212144bd40f9813a260c1ba8689027e114c4bc80b1057223ea06dc085013e0194059809d130619e4074898b02ca26141ed83cb09d20c5c09f889f12f20bb447d85bd056102ce0748085013e262c03282c712fa036c063897b039a02ca06dc09f010a0194063897b01d2262c163897d00ae0f6c1e5801d07a6009445f84f109a6036c0f081551576071c4a780d50d0e))))) (q (q (q (ReplayFast.packedGroup 6 0x194c1ca80b4818f003434886850d1e0154012816101a6194c1ca80b50173271c23689b8816b120c3b24055801a015406580c70022015409e81db03a6003436d80b502de23541ed83d30a2e231c27d817a816b02d40088055027a076c0e9800d00e20ddc1ba80b8818f02d40088055027a076c0e9800d06ee0dd446488a70173031c33640b58022015409e81db03a600341ed837706ea00940a78063016a25fc46480b90cda1b3c09289071d660a6c8a740b9801a1a3c342869101b502d60a7801100aa076c09e800d004a02d407280d101d21a1434880b9071103a638f81d3001a02a436d830f11aa26b422280e8816b004402a81db027a003430d889f117e0094068897b099e02d472740e9899e393a05cc02501aa1c9c88689a911a225744a384cf01720a5473840db80220e24006897f1192267c4e38955036a0bd407c87b7221a1f6449e8295222102a6008800d0dc20e22031c6a50d4e0e2202ac055004a00341ed883880ab003402a8101072a186c23488c7118611b44644055802200348e488bf119222dc14d81bd002e3c5430d864c802300341e5802701b6211405480e905ba0cc407d806304ae0974309805503aa0044102405580420ddc1ee80e905be0b541e983cb001a036c422832d0152018c12e86e7004a0f6c0928055051e0422031c01d01520034031828f00a1042630d80250366230a031c0e901f60cb419880a90796036c4228055001a0dd40ea80630d1e0e9207dc0db01d200741e9833b079621141ef4063804a0f6c09288c311c22594490810d00c6341c14c890081d302a4006801d01d21d140cc805081d302a400e80e9230e0142074c0a900aa0034074899f01f626b4084874306bd04261ac8305029e1c6c4d440fb81b603a42b08055118602a4006801d0e6240241af89f718b20604084832881d303ec0744109804a473a07dc01d23a503a61c0800c818f0f6c01286cf0dca04948e440a9801a1d0c006815701d21a3c36d82a3054202f40548933129608ac4bb40a9818e00340a7871b0f7e003415182a1017a02a2063c00d05460a8405e80fb018d040e00680fd86ea09ca07dc00d06ea09cc074c00d05460a8405e805512ca2484115893a81cb186c00640db801a0dd401280fb01d2055c07e84e501ca036c32c8103213249a425e80d281fb03f40068055003a267c064805081d303f4006805506ea1d14074899e82070f741ed83cb06ee00841e982df065a0cc4373859e81fb0e6c29180fb001a015406480fd02061cfc3294103935a148c1ed83d3127e147447081b109fe3caa07ec73124dd0326064868f010903ee00681cb039e0dd43df811d01d31a3c273844c81971a3c342811c810b0dd4273845280ab007402a800d010a030e84a8050810b003402a9113087a009406880fd00210156061843d001a03a42b080550e86015c22380270195015602a843d004a03a406a83cb108a00343a18085032d032e887820101963de202ac0fb01860dd400e837300aa014407f90f108ce1d944e340fb801a1d0c21e80e9018615841ed8375003a0f4c1b98051038a03fc233851920b903a6006874301d200941cd8303039624fc1b0816b065a0f3a074c00d087a009406981cb0e8605ac012843d01a6072c181800d07ba0f6c1e58377004200741e98057127e0d840a6836300fe0b7c16a815d0dce0a8c0658027003a080402a839f1cd234d2061c43d001a0f6c01287450186073c27280e501b619640ae91cb0299030e21e800d004a03a488980c301a20b7400840e9887a007401280d500a200343a2830303a20422065c02704020ddc065868d0c16164206dc00d0e8a073c27280e50cb20582061d1130e8a009484c90bd03a2034205ec6cf110502a60cf8946810b00741e990c905420d8a00bc29b037a3c62006c01d00aa0dcc218801d00aa0dcc295808513a6003400580851222005c2db80e90cf2083c054895d03de122a054c00d05260a6c4a38987065e04bc2b34017810a007402a80170152030c0068027121a27743a481790bae26144e786bd053602f4102812281530dcc2e783b6810b05d4042801d00a20e54054890308ee241a061c3730c7a0eda054c29b05f202140748671002e1c4c00e805100aa0034054847d0b62173c2e9885910ee1e8414c82930186270c4e081a7243207bc19781e902062552061c0170e2603a4338847d0b62216443b87a1003a01542e985cf0c7a021402880a905f2003414980c3041e089c0f480db027e03ec12d892881f707a400b87390d5a03a4389800d03de03ec12e891a81b707a412c8916818703a400b80c3128502a6042809f803a01441ca8694810b03a4338801d00a20e5400b871300aa0dcc291874b0e6e14ac1db85b10c7a18dc2e78085013e0be442c88770f420a6c4be8983130a48640f780db129d027e0748671002e1c4c00e8055073e00341b4890d120623ec48a829505ea1b0c18f88f50d6621bc44490970e020a14280838d1fde003c0d4408581d219c400b8713013e23ec48a82f5063e1acc0428879036a06bc3ef88b711ae02a408c88f8813f03a433880170e26003417c885910ee1e84114820b013d03a600b8713003a01541b9891301d21d1c3a589e313120edc29582f9053616c42e7816d025903a600e805106ea272c0748101072a26ec23b846d13c604ac4d540e99396) (ReplayFast.packedGroup 6 0x2243f98f46810f01540438071001a1d4c200881b02362112043c08707063c8a043ceb31e521294043408980de18c412c40879e463bfc1c683a1006a1004422812900c5015602a85f100e30004791405787d605ca02ac05524aa3c94005840100de016c03880571e62178c21787a9216a1ebc865880d1e4600341f483a1006a17fc911842d093a10f429184e90c121bb41f284231d35015e038840100de08e402b80871e4610bc3d785e30bfe12947944087885e42d42f1836d1d6645dc04483a1010d022679c87c91e75021e21790b5101a099422e86a107d20ee42168c070a4e302a02bc401108a04a47a08f59074200d402b8eb3010b12940314057908a04a48bb82691ebe015c72b4071a19e3bfa033c0350a0d018e21f85370199015e24f852706c901561c68f3e80a70fcc2ef81df216e1fac3f190b50f8e02b43a7402b9f8a00046fa4027875a10b2012c025004e025c0448f370002375a013c0251e2e0dc478a4025810e02540498df1071a3f02010c00d067a3aaa00ec02b0262019a00bc08b1bdd00460248583083e09840fe839c801b005c008800d0902007439e80528023009c2668017004200341b983b7003a014427c83950b9e16c402a814f0022044c38e89e512222774468831f05e20a6c10781b521d500460088017004200341b983b7003a014427c85cf0b6214ac02a81570dae009437e86db0d220354031807100ae274c48889dd08ca2572038c00d02ae1b6c34880170e5e1bf41b983b70b9e16c429580550dae23a447388d708ca236a031c00d02ae1b6c348910d0dfa0dcc1db85cf0b6214ac02a86d7126a250c4a0846511e9015e02a831d035e0bd41b98017076e048401085b1073e015c14a8077068a1f743b8809b088633046db4011802e00840068373076e007402884f90b9e16c402a814f002226a448089a503420bd438e829b041e26b4114872f0f3e23843ed831d068901560088021002e02cc4c3800d003a01441ca897d08e203f44bd40278206005a010c00d0e82005e008800d002e00840a7873b130e004400b809e8043004400b800d02ae00841c489870db61a3c06540218e26004406d80178022005c006807109ce008409e81bd0139008603880550e26015c0088063002e00341ee83cb06ee00841e9837302ae1b9c00280850016009c79280a91a42216c77f85730b0d02a60b88006804f001400b800d09ce1c4c02b83db004e462c0a9818501520c3c32f85e10bb2081433083b103de34d2054c0050e26015c0c2801707b60034273918b0022009c2f983890d9a43fc2bd8573040a34d2042c05501f20032038c157001a005c1ed83cb09d61a3c00880550e26007436d8389062e014202ac017002200341bb8375029e1bac37281570cda0154273807117fe39cc2284071836a06f44644055829e015435286ab016a02e4329405580aa01c435586a50e0501c600680170dca1bac36a405580aa005c00686eb06ea0094273853a80ab003400b86e50dd60ddc1ba82ab0cda1aac16986a52536050c1ed83cb212a445a00bc00d0796005c422805505561a4484a86db0151015600683cb002e01bc308801100aa00341e58017108a01c44c58085130e1b3405840858d9a1a1437a40718dfa004402a897f02de25f40388477130d01c600683cb002e17f40374055801a0f2c00b806f108a015403885fd138e0214058c57d0195021602a80c3029e00344aa872d139a0f2c00b806f108a17f44e386770caa032c008800d010a0324058813d0da5030e00683cb002e030c0374055801a0f2c00b806f00aa030e389910e80ab00340a7872d00a902a60b7861b028101561cd807100aa030a038c00d0796005c308806e80ab06f400683cb002e01bc42285fd00e20154054895c80e300343678070818706f400683cb002e2114008801d07a61be434280c312ba02a44b9923d0d6a01fc0be8147062902a617489e521821f5c44483250f6213d40aa80a911d5030e00686850796005c02a8844802f005c00680c30d0a031c06c814e818f004400687130712443488782a48187055c00b8011001a007436d80d9029e0e248998011029e1adc1c4409d801a185439d912880e305bc30d896708da259202ac0c90169005e0068055003a030c02a801700e2043407280c7004e08040a7800d0e5a1cec008837502be02740b286550dd2034c18981d911ba1794497892108e2248a04ec07101ca031c0a7800d003a0dcc069809d0b7d034e02a8017003a198c02840c7802e009408080d2813b18f49004071801a1c4c00580f9221e004412a88fa802f004400680c700e21c4c0ab86db0712005c894813c802f0034389801102ae1b6c1c4810901d2176404e80fb0a72005a07dc00d138203e407d4109804e443c90b40fb9dfa07bc952895481f30a5414d824711e903a600880db803a047c0284071829e01c4006873b01b603e4880892e8153059c4dc4071801a03a407c807122022492038c055018e02a407481d3001a1b6c07d837706ea03e40868109123a1b3c038866c821324cc0ae810b07b60c2c364859f02121f34812410da2020032084c2f5111a04244bb831f0d3e13d427d816712cd04263ec834881f7003400880f92202247a07cc00b047a3482054c6ad015103a60068055002204f406486ad0169036e0088987037a271a065c11d016b)) (q (ReplayFast.packedGroup 6 0x25c69c402f80123da4699888b1efa04ec7b383af005e0216445803d084a01748ba80ad219100be0048f67005e3aec7b58135010904ee0048b9f1ee5027e2f882d70156109404f84010112487425180af04fa434c086813b028f4acc282413b80e6026402a41318132043203fc3e100fd02b611b80e10159027e04f80ab012e043204fc09f0156356c445810d075a0592086c009001502b62d292150739027e02780ab013e02b4029409f813e02ac004804f021a04c41f4813b012e10948ba816320b200247e68ecf23de45ec737413b809e02ac09883e9001235343188d831da20fe2098c0091ada025c7df409f815645dc0b3809f015605742f882d70262051c04c888b173e002409d4147806a0fa406c87e9217602640048147012a35420a3c095075e4acc01e8009084a354c246814701020cec2824131813e04c40554167813e02ac0048099012a352a098c04f015b026400480951a99027e055815d173e002404f8053111600240b383af015a04c20b3cd2b012e04ea098cd270fe6347a046c08d19b20fea055c0ab0262357c0d541619a7e47046ce414b8aca0e72098c0ab07bd0436120823b1a99005e027801681cf023c02940ab81561004422812921a601b46af805b0bce17c4073888b0966127400381311efa3dd41d7814b021a02446f2414b8a6e10fc06683d5081a36d2098c1310016052c1f483ad01220fe4716414b806a018e1d680628263002c08dc0911bf9039e00380ab1abe013c00580911bfd02ae003814b0a3e052c08d80e70156191444591d7026205bc70b4131876604c20a5c11b01ce222c66f8ccf19aa0ebc2b883e923821fac3ab86350c663344672821f23c5046e07386350c66222c25d808b075a493c1f4840d012234cc01a80d921962024950814e8157059c073811b011605b40b081711c76222c0a5924d005e0ebc055817282c3380c0a5802f02de0ebc0b08173810a371a08dc0e702ce05b4045811b0a3d05c604b8df2823705bc08d8e0282df0eb42e4411b8086046c1d78e3b24ba36e20b6c4f702cf356c0b3840d19a5059e6b0814d9a6a0516827814c827f129c677411b820247440a240e7800e013c6ae804f011637fa00bc01723223f2a00bc01719ae02446a64017812e005a063c409081a3882027c3850c6247ec027407581ce47c2027c0750356013c03ac0070236433c2f882d702ce01cc212800920b245d431581630c6601d41fe80c7093a147c1d385f105ae101c09f8b9d176614cc1f4842d100a20041df4075884a17c416b862b22ea058c82c8009219e2e5404b8c39188e01d4621416ba296187a0b3c1670c6a147a053c153020212d4053838f109a47c20b3c16b0236433c0b3416b8c6a002a0b3c09119a5033622380330199058612080aa8237046c0b0840100da434c0574161800e0584318800b012e34d404b812b1ab605966b283e907f10586004811a829704d46e541318262052c6ef4131826236e20a5c241015637f208dc635023502ae2b883f50155046e318815f00da052c00383a70016380c703811b1bbd057e003851f092e334a0aec3fd096a031a0adc0990015055604c8052829b00d4054414b87a2001a046c08d02ed02260368088828b029c0a283d8815f100405780c680bf017c053802882371fcc6fe40af884a017401e921d22e6211413e811b02b641640c181e7005210e4057414799da33c43f98cea828704049104015889600520a0c43f0ada0dea09fccdd175218aa09ecce5176618aa095c385025504be2a18d9a825b0fa41f58d7082570ea403e412780f233e2092c03319f1048e66a90591ae504860048ce2823f00246f2411d82a6049c3104119830e1e2207dc0fb1c5d044e0a3839081fb03f41bd40938b2e024a086cfd9219e3daa085c4a509960012084c53f00a5029620080a4820700246da40fda27e177c26384ca81f7000481f40f983c6402a075c8cb093503a62a385351b45032602d80a1084646ac01e919905060b3c10980c900a103968b9919909463b540cd40df859e032a06dc2b3001503661d7876c81ab00bc05440d381ea02da049c0390125003600680ea8197003475540c9801a0e5a041c00d0105031e006881a8187003496040bb801a21aa05cc00d200d02d60069208816700341f240b1801a4222014c00d0051021e2ef8f83230a021a049c26f0bc61042029c05307c6024a056c0970137026c78c40a9887e2fa402b409380a6024a04fcd23012e3c5204ec0471a3e0244666409b86aa347a049c51f1a41014e0298f24810f0fb484640539e46024c02a805307fe216c04e809a80a7026c0498053013e0e44127814b1e4601641cf812907da0db47948e49010e177c22380330fd61f8c3f490cb22ae436440480bb0ad21314798863b1fb6053a04fcf230136024c02a809d87420fb401c836d05162ff45fc82b3006a077c6f485732372090c08787670fc609ac13690ad21421d3c175923101be4392029c09b0126015401c836d081a3acc79183a100a60e44127838b0ad20fb479484a50bbe10fc2aa405386da0e8415980350486014a04dc42b0125015602a8dd2812701540d540879e461b2c724405580120152038c81d0c5d015602a808700e202260069211084a128c01e875300b60eec0cd80e700a1021e0058055010e3cd47a29197071a0e0c1cf84011e06) (ReplayFast.packedGroup 6 0x77c121801300621d5205dc4af08be143c05d86ef09d102d60748d290a6634c2058c52d20c102b6024841f13d6160c639833b031a045c06f40a5898214fc2d540a19daa107c02492b300ba0a0c1678219073a405c065408385c60ea42ae405fa246017a040c3eb23a9017e2048527201900ee01e81910076017c07c85f880cf108c01e805d0802436c0509199108a029414191a3042602c2007c00b001e01b403381a480e301b46ad4067801e01b48b7806720b2000400b808307d202048cb917b0c7a0e7c038408380ce000400b87ff20b245bc007806d1b1635f46c88081232e468c8bd863d073e03d467a8d93088611642f182650e5214bc428885681030f1c0334071805201042f18265024e01a639491190c3d01060208cfe80cf06d40074041894e368201fc4a71b3900a66d184a71a0100661de8410801f00fc7f4803f001e006494b803d00b6001c0ab8041219e47447f7823f18a627c4323864900a2465c07f92830ba6175c7f88067005202d4041802103ba0cec1e48845039a1d3436b92d30971019e0719264808300fc007801920b2001c020801708020f5c8218845025206740334041807e003c00c9059000e010432392e522f6410c12c806b0252019e0be8ff080834a5c82c803d02ae408404082bb0ede32140bb8bd317ce10241d380ac807f003c00c929720b2001c0008383002e10041eb8845033a00fc0c38196807f41640cd80330faa02a200cc007012237f400380911c06001c0078019002e433c20090d30122066c01981411c1500662648dfd003239d400c8043000e132400283ad23a6381c08a8db8803301c4033800f000e006400b84010c7a434c0b980911bfe0e847058db91ffe053a00cc00702e6003c003815700d21eb42648019015200cc6dc4019a1a604040a884df23a6146c0798019008200fc26c91e1018606e400240c382b208c2034c00f000e13240618e1d00d2378c6048e2480d3101c03440c382020544028801901a2033c06180e10786101c6f192f31c4903860a88101087a0fa414482fd03b6148c21688072256488c01a8dde8187040436f406780ce01c608d800680cf003c003807120a2030c00b90cf00cd030e0a1800700e241440618091006603ec2588e2c818702446df4071801e001c0388017219e019c048813280cf02440334071800e050c3d68069833202446dc400f800e046400780971ae1003e08c815f20b2001c0ab800f0b06060c20f89eb10d201a400b904322f6025c6ba8cf11a160ecc0564069883e00f402e84030c8e189c311839d01c212ca007c11902be01cc027800700d2025c0918d6d093e003c00b863d1af205746bd400f86da01cc091849f0a4e45ec6788fef00e235e41d3800e80e301cc0918b9f034e01c468540698232057c039804f000e030c8b781231af235b40348d748187025c5ce80c28233057c82c8007023245ec04b8cf7094e365208cc15f0ffe057c82c8001002e001c8b7812522f618f408c812d037606cc2a8844f094e10fc2498d008367368c67c81b31b0106ee6c38da1042a33fa092c15f20b2000400b800722de2b9c02783b722d235a409284a719f601a4679412d8a7a04b20dcc06502f506760ce8582836f040455e40c1818204ea0dac06d02bd06ce1d08ffe83632aec0f0908122b506be2038280835b10342048cdc83530fb420383a11e6637a20d3c3ed173e08bc68541a5a2de356a0d0c7eb22ae13b2033c3e91bfe381c70580671bbd04ce1d38132833f0eb41d990468267383c1d78e22815b14dc22084a502660f5200dc399003602b20cec043050a1dd44f54197a4e6065c752419b883239e40a28e5a830f05ec2538fe882fb0fac0bd849f02fa061c0cc8fe4830f127c1f5836d030e17ac7ba417d9cf605f472d4199806602a20cbce8d1d42398471f836b07d20ab20c3c527093e0e840664125824a02a20c1c03d076a4acc2d1417d86da17aa0bcce6d00aa142c76640558766015203dc49f00f505de9598c7682eb452c01341738122380a0b8cf1f004d05be1d1841282db012420f8c7317d63ae4026416b8bbe035a095c12b0766360a017c4250ea6128c908802f033504860908095011600246ee41219a5e023c0904167812237720b2ccd5011e348a0aec5e304ca10cc28a41198e224af408c4147806a02a46cc4141881602a209bc3ad1981031e1d7816b018d013e0f28137009e35ba00bc631002d04ee1fb8140826b0e9c20b40d5875a0352013c3e9004d02a61d680a881b3420409a40c787d20362043c243010d012e20d804a8187030c3154089880e031a03ac3ed254100be01e833b05a20b9403a4017805e433c04491fb0c6a022400b413590c60822096c5271b4503160db85351821022601790cf011102360468006815f031497140898c6a1074021809d000e002c0af80970132022469040ad81da00a2046c3b3011902ae003814f0a86027e27e858516de1c64596409d8d5648ca046c3ad1fd90226157862a810b0234023c09d008e02640ce4055875a3f1a027c3ef025900be00380ab00121094039804f0be20b5c04f802f08020224422921d094602bc0a8827d028e015404c8f68805f02ac0568085013e02ac027802f082a04d404b8d3d1a0a4b3c01e842520b245d469f81630a4e171c8e98cea826b025c5cf92ce815b013c055809f005e))) (q (q (ReplayFast.packedGroup 6 0xf241c88129049e016c1f6807d00d60e7c1db804300a203d40318c9f015e0e2c02685690a6e10fc1bd84bf0fd21b7440c814f007a18ec22b82330739018e035839f072204a403180770012023c6dc40778a7e0fb436580cd21960f0423a4063872204a4724803300c501be1c88129049e021473a805900a601bc03acc9f00ed01be0048e750a8a0eb42d881e907da023c70f8dbf06ce101c28980f7017e1fa486588191012126c03a88ca80b3216c1e4824f0722016c089880f00b202a4028806f039a45b2054c5d3235d021603e80da80d7093c02c8390802700c40358e75008a006c009805301720424159808f1cea00240d48dfe802700c40358e75008a0a2c0d18013056600d40c780a88027068c0358e75002501ae02280310036021406d80dd056600d4035812900c702a41e0806281bb3f5c11c82b3209e14dc85b87eb2196455c40480dc81bf381c0478f2c8147028c79440db9e5202e600480a3811e380a042c58d008a3f5c00d80851162113c29b843f169a153421b4085808a006c7bc810f202101be1e691d102ae014407f81cd039606fc152829d0a3203b401040138516004a022c031003601bc00480851cea3fa402280db00a501de02c85d3071501160048e7500ee0e4412783ed00b20e7c29b804508590216043807d90b60f24127839102ae203c02c83b70086027402891d1039a072c0df8071192e0a9419e829c80df00c4037807d0012021473a83ed1fca14dc1d381af008b39d47f2836d001237f403b83ed100e2014850923108ae01146558ed680fb01bc73a80090516006c709808f002501be018807d00dd023670b808f1e7901f6046853700fa0acc0168fec80fb00242068dfc80ef101c2068e0e80df006c7f4403d887e1252018c03d1ab6055c00d8031084201bc021888b013a358403e80a323a609e41a7818b0e161dcc227863b0dee1fc40d88afb16522a245ad8b5900ee1c7409e407d8036356c018806f1116358412f863b0d72163437b87f10c022baa037c0310c7203ba018c00905ce356c1b583ed075a00c405480570066201c0858cef13623422018cd61003700c400d80df00fa016c1ff80b90bb648448d5806f0472038c00080f111160c4421d803301e636cc04c8db681e7023c0488e4681e3014c04c808f1b6e07ec6e440e382b63c8a03ec07d01bf006c01880df00b60ffc90891ab00de08e404380e3011e03a60048db903f6372a071c0b90bb6014c4458f2d087600cc72440878012021606d8f22803700c400d80870109032e04c8166810f03240d540858062006c043407d80620214018807c810f01f4042c001010901f66918047808e02640c4404b85ba0b8402585930466080a00dc0090062032c021841b01be016c90891ab07fe39d4037885b003608e41cf807d1c16023c798407d801201f40438dfc80fb3f5c2ee807d104a00cc7224087811e3cf40438f0081c300240b240cb8196183406fc0310079032e0188053001200f406d80cb07fe01bc11c8009056620941d0808f1bfd036e0478dfc8197023c705407d89ae212c86583ed06fe20940478033020500f600483508063003c01880430836027401e830900fa028e021815723a209d464b407d807a00c4445800f0a9601b42c6863b1ab61ae4300825f01462b8201ec0311cea003c0188043007a01448e8841b013a0474036807d001e04740ab806d095e1c1c64b8d5b00e208e46b28cef0066177c21d407183c6080c4ab9274807b01b401e8d75075a03a47be4031801e00c431c80310612152c257842122d6055c0fa4031801e00c42a5806d095e01c403e811d02a6197482a916a80fb033c67740718c86003a018c031001d00f601e806d021e356a01ec06d1a69004e029800f002600f4038807d0c72404203ec03d021e3fa2038c0db1a7900f6007806d01c200f431c83ed075635d403e80ca807b003c31c8f7c806301b4077401380a6037c009803100e2202c26f8239073e405401e88251fd101c6808800f0c8639fc80a814f00f23fa201ec2b3001d00c60078d711b2e35fc69e81a90c86020a009c00f095e152c0098101023a054c32e916b0ac64152009c06d001e038c01880f1002633c467980710351004e03690590486004c6b682250079004e12187990c0e01b482c836d074e004a078c06d1aea01f4074cda7049a2092018c03101c501c62a186431a0100c61218070802700c4213876119aa35e40098d0a80e30e7c038806d104a35a2067cd69019e356a071c06d001e35147be8ceb1a6e01e43218d4681bf014c2d881430b6216340299059001e0fb407180df0ade03a411a83b3089e12a459b40e99d1a3a946df81f71d29037e7c48fa5023e3e4c06f8e6081c7014c070c06d0b6203bc00740df8066496c11682e2810714dc097403d9c4e022c6c34039807a128421181952192041c14140198072102c2cb80190105028e2a1814e8027028c009408784de021a05dc5370a8a349a059d12b07d20dac2b680fc80ff0fa41b5822f1b99012620589eb083e012403f80f1002249ac42e839f2239017e02f84b680d3178c1378068802b12bc1fe842300ba02cc2f492b313d601245f5801501760e72068c40d081200aa067c079029d032e0d090b6801b012420f89eb00fe03c40a5800c818736fc03c8e30817b05242a581812426453405e81d68027) (ReplayFast.packedGroup 6 0x205c30e88810931007e028800104a217c416b91d323a216240388023003e0d2c1a7818b054a008477a402d8c820002013c001000a433c6ad4025800a0004867807300a6057c128863f003722c41db8019a31a44c2009cd7b1ada150c00c4005811e022c1e88005002600046af8d2307d234746948053081a14b41d68027100e44ac8e08e751a55004e000800f0c7e1034000800f1abe006c00980250162013c1d6842d100e20148958161005a208469e402d806a00ba00dc001001e18fc000800f1abe005c00d8d791a8a36846d383e9006a031c0198dae8037004c1f48001001e357c20683ad0062006c019802d0dfe187c40685e304de49ea019c001001e357c1ad854f1ce604fa00dc001001e357c320801a806300040078d5f1a7e129c4588cea805b0eb41f48da91ca6470200dc3ad07d236746d18fd1238100160028e75003500ae68e81451a4d006e002801b000234846af80730355006e206801b00260eb401588b1005900be8e0837d087e365a016c0350002003c6af804f081a1dcc1be90cb101210b43208082805700040078d5f029a34f200dc00f0086106c04e811d0002003c6af8cef0002003c6af80170c82033a002c05300360012012c001002e051c6a2401b801e18fc0004013801e199c0004005801e00046af8013000a3572009c00f0002357c00b8d68800b003c0008d5f0256024c6b2400387d20cd2000c0050002000c00980250002000c1c6827a8027061400740038006025c0004003800202540018011007e003a008cf1500123752001c08b0003004473a801b002239d40228013000600ac016802f0002465c7df8031073e0db40b5402f8bbe37b46f78df306d60e8406b402d802239d400d8011005e000c022803d002600ac06883ed0bbe00cc1b5838d02fe00b2022c08f0006003c02c8010807b003c02992e51ba100ce6f692e5235648447df8e6d020a3b32001c02f0022004c0198045008e05ec024806b073e39d4029803f051600f40c9816900050126004885b07fe380a023c011005e004c0048e75011200cc022817b007e216c1ff824f07220fb4089864300d6387405486990dee154402881cb054a18e42eb92bd085a027c03f8804808b004c008802f006605ec73a8009011200fc02282b31bfe0dac00483ed1bd21f8c03d8e02808b004c008802f006605ec73a8009011200fc0228053242246ac07440459cea00246ff800900da0dac1f68e03093e1e14159403f801237f2019c0111cea039c017803310b60ffc1c8824f0022004c321806b01521bdc2a8805103960a9431c85d7257a02aa01ec24f193e0132019c013001200bc0088e75011200cc0bd80e700da00fc1598145007900fe0b782b2807b39d47fb403382f639d47f283ed026900be019838d19a6023c008805900260044019838d02f600bc6698e7507da019409a8d7e805f004c019838d02f6334c0088033005e39d41d6815706d60fb42538135248a2e846798805014e08bc686402f802600cc1c681ad007a333c1d6802e807b00440098033071a06b41d6852d094e00f40b881b719d500f61d683ed02e204d469c40338022004c6b980331a46011c070803387da003c0048cd5026a39d46b6402d813246ac6db4011802600440168033071a003c0d54033807a00cc1c680de807b00cc1c683ed075e00f442d83ff02f6102415e842d100e02cc051403d821e0aca019c06d02f600cc01e8391101e01ac094839f20223a0c24f8527019900f6204806d07da3f5c808849f007a22c4741403d86d61da4129403382f601b4019880f00ca129c73f4033916205ec03684a700ca0ebc2048e61005f14b40b8402d805a20ac008402d916200b400883ad071a004c0d683ed006615b401780b10ee63c2a019ccdf007e04d467d91d71b0500be0168011075a15b41c68013035a0fb4296842d100e44ac1bf837b006610f46488cee805b004c0bd401b8516003c0aa40118026006c016828b001e0fb404c809100a6011479d8dd50086107c2c189eb0a5a49140b1880d10ba00bc79c805f08ae00441ce86271e8100be029827f07da484401780491e8100b600d828b001e0264691401b8026006c6ad803d00860fb4016800f018a3f1478a805501a23f0c216808f101a20146f6885d1002160c4f5841f02c60b3422b8011073a189c7e4402d810e002401e802d0722203c0358129073e018c1f6805b085a201c40f817b1fd239e424f8060805b3fb4004802d00c710242068e14805b016c1d9802d0565016e29b852d207500f603683ed242246ac01e8fc502f23c5201ec06d010d006e00983ed0036016c004803d0112018c7098e151c2e383c24f83b306da489492240639fca0fb409a817a80b70edc1f68fc51f7e04d48cb8dec807b01b402983b7001201ac044808d011e0ecc2a2803c80370fb46a58d6d1ae6002409a8cd48027006c04c80130015006e009801b001e016673a80528063003c01880528037004c02d80010036056c02c83ad00c6003c060831080c7003c78c83ad014a374478e813b081a05d202dc013001602640078f2280b3003c1a9404587663cf201ec02d1bc100c604c8fc28027006c01880450026093c1c8806f007a016403a804d80d60e7c73a810900a616c41c8812903d200241f6843f011e36e436580f7017e04e43f486dd103203aa01ec06f10b6)) (q (ReplayFast.packedGroup 5 0x3c02980010be20b5c00b802b0036107c00e401b800a373c0a28dd8802b002c145800f00a6006c00f805d001e000400b8015007205b200fc0050002433c666401b801a002c00d828b001e014c20f804307d200042f882d7002e160c19d8bf1073e007c06480a0803f34ac1fc8d1c803700341f4800b0516003c0028ddb075a0fe46e7400d8016025c00f800b051602640078005000217c416b801700a630046ea8d2300ba019c200801b001a02b4422401f80160a2c04c800f000a000400b80531baa348c008c41f01924844072400b8022002a00dd0cf000100460088095004100660008d5f000a334a008c005000217c416b80170032003c02a801100a63c746e8841f0036026c00ec0672332128c050401b800a003c6e8805300363bf400e801580ba00042f882d7002e00540b6401d800a003c6e880110002005c72384a700723c6a00dc005001e00441f48dd100a6000400b85712382432c2c1880904c2491478d80c91a3e090483540198816001400080091abe006c00c801d199a03546ec401d8002357c00483ad081622c4320801d0816001406a80c2803b00146648cdb22ca000a00cc019000a15d200cc0090002007445882510c82001400c83b7003e36e40028079094e38ca00cc0190001007645880210002357c0028009075a16041f4801d1b6a47048658809255649146e28dc11c76152200ec00107fa0fa40048005006e129c3f6917f1c76007405e817a804300046af80050012334a00dc009002737f4002c08b0122001400090cf0036004c00080170c7e356200dc0050002433c0008017002635642f680130002005c00d8d990a6e35e40cf840d1162000c67f401b8026000400b80730c0a006c00080050026005c6bc88b1003e010200dc001000a0944009801700360482009c08f0116004a00fc00f0086106c028809d01fe007a009c00500e60004867815f000a00048678021081a18fc00983ad0046014c6958043087e015c028802d101203d46988817016d008e00090cf0c7e0eb412883eb0982190445880830ee6020440388092256205c365837b19f634042b480b7235e204a009c001000a18fc86780210982348c1378d750c8222c43bd83b30222004c6bd88090086205c0698050804300140398001219e057c0028001219e009473a8027075a0fa4021801704a200b406c8023004200a40a78d2b1a5202d42ab86b10dfe2dc495e8e01054900a60008005219e010c01683ad07d2474c0148069024d008e6938d9b23a601e467b4021800a39d4000801704a2010c20d809d009600b402880f5219e103400f814f1a56150c35892ab0bc609bc406880910ba) (q (ReplayFast.packedGroup 3 0x2400780030003014c1da8001002e2fc2002c0050032068c0d54005800a00640078dd2801700140078dd08007000c005800d001202540078001002e025c790400d8002001400180171c15002e001800b001a043404c8009001e017400085f105ae005c60a80531a5e107c200884500ce02b4072400d8016000c00680990012003c000801700a60044697400d821a002e00180050002005c6718d5f001e032c6fd40038016025c0058099001a0fa41b5800b0516003c2058001002e005400d801d07060eb405d8d2723aa000c403880519d2178c410836f1a5200ec759401d8816002c145800d002a006c007801e8037) (ReplayFast.packedGroup 1 0xe001404a80030016002400780008017001404a8013000a00340058004801b000c2d881368017025c0054005801a04c4002400d800a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32649 : (runProg 6 (evenMask 217) (s32649,get4 s32649 0) p32649).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2133 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 50, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [33] [24, 58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 29] [58] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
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
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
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
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h21 h30 h44 h66 h68 h84 h85 h94 h98 h104 h108 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s32649 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3668,(R (R Z7704 u30 30) u94 94),(R u1 Z3 1)⟩,⟨(R (R Z930 u66 66) u84 84),Z5066,(R (R Z930 u66 66) u84 84),(R (R Z930 u66 66) u84 84)⟩,⟨(R u101 Z1941 101),(R Z6312 u98 98),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2778,(R (R (R Z7120 u30 30) u94 94) u104 104),Z2778,Z2778⟩⟩,⟨⟨(R Z349 u72 72),Z3874,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R Z1195 u85 85),Z5249,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u44 Z2234 44),(R Z6548 u98 98),(R u44 Z2234 44),(R u44 Z2234 44)⟩,⟨(R u57 Z2955 57),(R (R Z7243 u30 30) u94 94),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z602 68),(R Z4280 u84 84),(R u68 Z602 68),(R u68 Z602 68)⟩,⟨(R u91 Z1424 91),Z5576,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2394,Z6916,Z2394,Z2394⟩,⟨Z3233,(R Z7401 u98 98),Z3233,Z3233⟩⟩,⟨⟨Z754,Z4530,Z754,Z754⟩,⟨Z1736,Z6030,Z1736,Z1736⟩,⟨Z2574,Z7004,Z2574,Z2574⟩,⟨Z3443,(R (R Z7520 u30 30) u94 94),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3745,(R (R Z7729 u30 30) u94 94),(R u65 Z30 65)⟩,⟨(R Z1010 u4 4),Z5095,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨(R u101 Z1998 101),Z6378,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u120 Z2833 120),Z7140,(R u120 Z2833 120),(R u120 Z2833 120)⟩⟩,⟨⟨(R u1 Z408 1),Z4088,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u120 Z1236 120),(R Z5335 u84 84),(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R u37 Z2281 37),(R Z6614 u104 104),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7278,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z666,Z4336,Z666,Z666⟩,⟨(R u27 Z1564 27),Z5695,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2434,(R (R Z6935 u30 30) u94 94),Z2434,Z2434⟩,⟨Z3276,Z7432,Z3276,Z3276⟩⟩,⟨⟨Z776,Z4598,Z776,Z776⟩,⟨Z1819,Z6068,Z1819,Z1819⟩,⟨Z2627,Z7029,Z2627,Z2627⟩,⟨Z3512,Z7552,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3789,(R Z7759 u98 98),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u21 Z1101 21),Z5139,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u44 Z2130 44),Z6470,(R u44 Z2130 44),(R u44 Z2130 44)⟩,⟨(R u120 Z2900 120),Z7183,(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨Z486,Z4154,Z486,Z486⟩,⟨(R Z1355 u94 94),(R Z5394 u84 84),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2329,Z6684,Z2329,Z2329⟩,⟨Z3105,(R Z7312 u104 104),Z3105,Z3105⟩⟩,⟨⟨(R Z694 u30 30),Z4400,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1606,Z5781,Z1606,Z1606⟩,⟨Z2451,Z6955,Z2451,Z2451⟩,⟨(R u120 Z3304 120),(R Z7451 u98 98),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨Z806,Z4652,Z806,Z806⟩,⟨(R u37 Z1879 37),(R Z6138 u104 104),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2662,Z7048,Z2662,Z2662⟩,⟨Z3572,(R (R Z7644 u98 98) u104 104),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z247,Z3830,(R Z7807 u104 104),Z247⟩,⟨Z1148,Z5175,Z1148,Z1148⟩,⟨Z2214,(R (R Z6512 u30 30) u94 94),Z2214,Z2214⟩,⟨(R u121 Z2939 121),Z7209,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u27 Z531 27),Z4220,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1390 91),Z5488,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2367,Z6898,Z2367,Z2367⟩,⟨(R Z3180 u30 30),(R (R Z7350 u30 30) u94 94),(R Z3180 u30 30),(R Z3180 u30 30)⟩⟩,⟨⟨(R Z723 u94 94),Z4468,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R Z1655 u94 94),Z5821,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u121 Z2519 121),(R (R Z6986 u30 30) u94 94),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3372,Z7483,Z3372,Z3372⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4708,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u101 Z1902 101),(R (R Z6250 u30 30) u94 94),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u37 Z2714 37),(R Z7085 u98 98),(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3620,Z7682,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3691,(R (R (R Z7709 u30 30) u94 94) u104 104),(R u1 Z9 1)⟩,⟨(R (R Z935 u66 66) u84 84),(R Z5074 u84 84),(R (R Z935 u66 66) u84 84),(R (R Z935 u66 66) u84 84)⟩,⟨(R u37 Z1960 37),Z6328,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2788,(R (R Z7125 u30 30) u94 94),Z2788,Z2788⟩⟩,⟨⟨(R u8 Z356 8),Z3880,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R Z1200 u85 85),Z5283,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u44 Z2239 44),(R Z6560 u98 98),(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 Z2975 121),(R Z7248 u98 98),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R Z614 u108 108),(R Z4290 u84 84),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R Z1446 u84 84),Z5671,(R Z1446 u84 84),(R Z1446 u84 84)⟩,⟨Z2406,(R (R Z6921 u30 30) u94 94),Z2406,Z2406⟩,⟨Z3251,Z7406,Z3251,Z3251⟩⟩,⟨⟨Z759,Z4548,Z759,Z759⟩,⟨Z1782,Z6044,Z1782,Z1782⟩,⟨Z2585,(R Z7010 u104 104),Z2585,Z2585⟩,⟨Z3449,(R Z7525 u98 98),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3752,(R (R Z7733 u98 98) u104 104),(R (R u65 Z34 65) u66 66)⟩,⟨(R Z1014 u4 4),Z5101,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R u8 Z2018 8),Z6390,(R u8 Z2018 8),(R u8 Z2018 8)⟩,⟨(R u120 Z2841 120),(R Z7148 u104 104),(R u120 Z2841 120),(R u120 Z2841 120)⟩⟩,⟨⟨(R u65 Z441 65),Z4104,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5358 u84 84),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u37 Z2290 37),(R Z6624 u104 104),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7287,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z671,Z4348,Z671,Z671⟩,⟨(R u27 Z1571 27),Z5723,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2438,Z6941,Z2438,Z2438⟩,⟨(R Z3285 u56 56),(R (R Z7438 u30 30) u94 94),(R Z3285 u56 56),(R Z3285 u56 56)⟩⟩,⟨⟨Z780,Z4612,Z780,Z780⟩,⟨Z1824,Z6084,Z1824,Z1824⟩,⟨Z2641,Z7033,Z2641,Z2641⟩,⟨Z3521,Z7558,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3811,(R Z7771 u104 104),(R u65 Z127 65)⟩,⟨Z1108,Z5151,Z1108,Z1108⟩,⟨Z2150,Z6478,Z2150,Z2150⟩,⟨(R u120 (R Z2909 u104 104) 120),(R (R Z7191 u30 30) u94 94),(R u120 (R Z2909 u104 104) 120),(R u120 (R Z2909 u104 104) 120)⟩⟩,⟨⟨Z498,Z4164,Z498,Z498⟩,⟨(R u27 Z1377 27),(R Z5401 u84 84),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2336,Z6884,Z2336,Z2336⟩,⟨(R u57 Z3118 57),Z7317,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z701,Z4416,Z701,Z701⟩,⟨(R Z1629 u30 30),Z5790,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨Z2464,(R (R Z6971 u30 30) u94 94),Z2464,Z2464⟩,⟨(R u120 Z3308 120),Z7458,(R u120 Z3308 120),(R u120 Z3308 120)⟩⟩,⟨⟨Z813,Z4666,Z813,Z813⟩,⟨(R u101 Z1889 101),Z6158,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R Z2673 u56 56),Z7056,(R Z2673 u56 56),(R Z2673 u56 56)⟩,⟨Z3578,(R Z7650 u98 98),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z293,Z3840,(R Z7815 u104 104),Z293⟩,⟨Z1158,Z5180,Z1158,Z1158⟩,⟨(R Z2221 u108 108),(R (R Z6522 u30 30) u94 94),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2943 121),Z7213,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u91 Z548 91),Z4236,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1395 27),Z5496,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2376,Z6902,Z2376,Z2376⟩,⟨Z3195,(R Z7356 u98 98),Z3195,Z3195⟩⟩,⟨⟨Z728,Z4486,Z728,Z728⟩,⟨Z1659,Z5841,Z1659,Z1659⟩,⟨Z2541,(R (R Z6990 u30 30) u94 94),Z2541,Z2541⟩,⟨Z3378,Z7503,Z3378,Z3378⟩⟩,⟨⟨Z883,Z4914,Z883,Z883⟩,⟨(R u37 Z1906 37),Z6270,(R u37 Z1906 37),(R u37 Z1906 37)⟩,⟨(R u101 Z2732 101),Z7092,(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3637,(R (R (R Z7691 u30 30) u94 94) u98 98),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3718,(R (R Z7719 u30 30) u94 94),(R u1 Z16 1)⟩,⟨(R u27 Z954 27),(R Z5082 u84 84),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 Z1970 37),Z6338,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u120 Z2794 120),(R (R Z7129 u98 98) u104 104),(R u120 Z2794 120),(R u120 Z2794 120)⟩⟩,⟨⟨(R u8 Z363 8),Z3891,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1206,Z5311,Z1206,Z1206⟩,⟨(R u44 Z2243 44),(R Z6570 u104 104),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u121 Z2979 121),(R Z7253 u98 98),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z637,(R Z4304 u84 84),Z637,Z637⟩,⟨(R (R Z1495 u85 85) u94 94),Z5679,(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨Z2418,Z6926,Z2418,Z2418⟩,⟨Z3262,Z7410,Z3262,Z3262⟩⟩,⟨⟨Z765,Z4568,Z765,Z765⟩,⟨Z1791,Z6056,Z1791,Z1791⟩,⟨(R Z2592 u98 98),(R Z7014 u104 104),(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3465,(R Z7531 u104 104),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3763,(R (R Z7742 u98 98) u104 104),(R u1 Z43 1)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z5109,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u57 Z2070 57),Z6400,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u120 Z2886 120),Z7162,(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨Z459,Z4123,Z459,Z459⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5380 u84 84),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2307 101),Z6658,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u44 Z3069 44),Z7295,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z676,Z4364,Z676,Z676⟩,⟨(R u91 Z1585 91),Z5737,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u44 Z2442 44),Z6945,(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3294,(R (R Z7442 u30 30) u94 94),Z3294,Z3294⟩⟩,⟨⟨(R u8 Z786 8),Z4626,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨(R u44 Z1832 44),Z6096,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2647,Z7037,Z2647,Z2647⟩,⟨Z3536,(R (R Z7634 u30 30) u94 94),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R (R (R u68 (R Z188 u66 66) 68) u72 72) u84 84),Z3817,Z7783,(R (R (R u68 (R Z188 u66 66) 68) u72 72) u84 84)⟩,⟨Z1134,Z5159,Z1134,Z1134⟩,⟨(R (R Z2167 u98 98) u108 108),(R (R (R Z6495 u30 30) u94 94) u98 98),(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨(R u57 Z2929 57),Z7197,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z507 u66 66),Z4180,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R u91 Z1381 91),Z5447,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2345,Z6889,Z2345,Z2345⟩,⟨(R u121 Z3144 121),Z7337,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z708,Z4432,Z708,Z708⟩,⟨Z1641,Z5799,Z1641,Z1641⟩,⟨(R (R Z2482 u104 104) u108 108),Z6976,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3319,(R Z7465 u104 104),Z3319,Z3319⟩⟩,⟨⟨Z822,Z4682,Z822,Z822⟩,⟨(R u101 Z1893 101),(R (R Z6190 u30 30) u94 94),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u120 Z2684 120),Z7070,(R u120 Z2684 120),(R u120 Z2684 120)⟩,⟨Z3595,Z7658,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3859,Z7837,(R Z298 u66 66)⟩,⟨Z1173,Z5191,Z1173,Z1173⟩,⟨(R u44 Z2226 44),(R (R Z6530 u30 30) u94 94),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u57 Z2947 57),Z7232,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u91 Z557 91),Z4252,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1399 27),Z5525,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2380,(R Z6907 u98 98),Z2380,Z2380⟩,⟨Z3205,Z7383,Z3205,Z3205⟩⟩,⟨⟨Z739,Z4502,Z739,Z739⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5851,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2557,(R Z6995 u98 98),Z2557,Z2557⟩,⟨Z3395,Z7509,Z3395,Z3395⟩⟩,⟨⟨Z901,Z5026,Z901,Z901⟩,⟨(R u37 Z1910 37),Z6282,(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨Z2753,(R Z7110 u104 104),Z2753,Z2753⟩,⟨Z3644,(R (R (R Z7695 u30 30) u94 94) u98 98),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3729,(R (R Z7723 u30 30) u94 94),(R u65 Z25 65)⟩,⟨(R u91 Z980 91),Z5088,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1974 37),(R (R Z6358 u30 30) u94 94),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2824,(R Z7134 u98 98),Z2824,Z2824⟩⟩,⟨⟨(R u8 Z373 8),Z4068,(R u8 Z373 8),(R u8 Z373 8)⟩,⟨(R u8 Z1213 8),(R Z5322 u84 84),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u44 Z2248 44),Z6586,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z2998,Z7263,Z2998,Z2998⟩⟩,⟨⟨Z647,Z4318,Z647,Z647⟩,⟨(R u27 Z1554 27),Z5688,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2430,Z6930,Z2430,Z2430⟩,⟨Z3268,Z7428,Z3268,Z3268⟩⟩,⟨⟨Z772,Z4584,Z772,Z772⟩,⟨Z1813,(R Z6062 u98 98),Z1813,Z1813⟩,⟨Z2606,Z7025,Z2606,Z2606⟩,⟨Z3496,(R Z7540 u104 104),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3780,(R (R Z7746 u98 98) u104 104),(R u1 Z101 1)⟩,⟨Z1095,Z5129,Z1095,Z1095⟩,⟨(R u121 Z2109 121),(R Z6456 u98 98),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u120 Z2892 120),Z7176,(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨Z478,Z4132,Z478,Z478⟩,⟨Z1331,(R Z5384 u84 84),Z1331,Z1331⟩,⟨(R u101 Z2317 101),Z6668,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3100,Z7305,Z3100,Z3100⟩⟩,⟨⟨Z684,Z4384,Z684,Z684⟩,⟨(R u91 Z1592 91),Z5758,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u44 Z2447 44),Z6950,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨(R u120 Z3299 120),(R Z7447 u98 98),(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨(R u8 Z794 8),Z4640,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R u37 Z1873 37),Z6122,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨Z2655,(R (R Z7042 u30 30) u94 94),Z2655,Z2655⟩,⟨Z3566,(R (R Z7639 u30 30) u94 94),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R (R (R u68 (R Z193 u66 66) 68) u72 72) u84 84),Z3822,Z7789,(R (R (R u68 (R Z193 u66 66) 68) u72 72) u84 84)⟩,⟨(R (R Z1143 u85 85) u94 94),Z5165,(R (R Z1143 u85 85) u94 94),(R (R Z1143 u85 85) u94 94)⟩,⟨(R u44 Z2175 44),(R (R (R Z6502 u30 30) u94 94) u104 104),(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u121 Z2933 121),Z7203,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z512,Z4196,Z512,Z512⟩,⟨(R u91 Z1385 91),Z5472,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2354,(R Z6893 u104 104),Z2354,Z2354⟩,⟨Z3160,(R (R (R Z7345 u30 30) u94 94) u104 104),Z3160,Z3160⟩⟩,⟨⟨(R Z718 u94 94),Z4448,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1651,Z5814,Z1651,Z1651⟩,⟨(R (R Z2487 u104 104) u108 108),Z6980,(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,⟨Z3327,Z7477,Z3327,Z3327⟩⟩,⟨⟨(R Z828 u72 72),Z4690,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u101 Z1897 101),Z6224,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R Z2697 u84 84),Z7076,(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3615,Z7675,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u8 Z309 8),Z3864,Z7846,(R u8 Z309 8)⟩,⟨Z1183,Z5214,Z1183,Z1183⟩,⟨(R u44 Z2230 44),(R (R Z6537 u98 98) u104 104),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u57 Z2951 57),(R (R (R Z7238 u30 30) u94 94) u98 98),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z586 u4 4),(R Z4268 u84 84),(R Z586 u4 4),(R Z586 u4 4)⟩,⟨(R u27 Z1403 27),Z5552,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2385,Z6912,Z2385,Z2385⟩,⟨(R Z3209 u94 94),Z7395,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z749,Z4516,Z749,Z749⟩,⟨Z1726,Z5856,Z1726,Z1726⟩,⟨Z2564,(R Z6999 u98 98),Z2564,Z2564⟩,⟨Z3418,(R (R Z7516 u30 30) u94 94),Z3418,Z3418⟩⟩,⟨⟨Z914,(R Z5057 u84 84),Z914,Z914⟩,⟨(R u37 Z1914 37),(R (R Z6305 u30 30) u94 94),(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨(R Z2774 u56 56),Z7115,(R Z2774 u56 56),(R Z2774 u56 56)⟩,⟨Z3661,(R (R Z7700 u30 30) u94 94),Z3661,Z3661⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3670,(R (R (R Z7706 u30 30) u94 94) u104 104),(R u1 Z5 1)⟩,⟨(R (R Z932 u66 66) u84 84),Z5067,(R (R Z932 u66 66) u84 84),(R (R Z932 u66 66) u84 84)⟩,⟨(R (R Z1957 u98 98) u104 104),(R Z6318 u104 104),(R (R Z1957 u98 98) u104 104),(R (R Z1957 u98 98) u104 104)⟩,⟨(R Z2779 u56 56),(R (R Z7122 u30 30) u94 94),(R Z2779 u56 56),(R Z2779 u56 56)⟩⟩,⟨⟨(R Z350 u72 72),Z3875,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R Z1196 u85 85),Z5251,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u44 Z2235 44),(R Z6550 u98 98),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u57 Z2956 57),(R (R Z7244 u30 30) u94 94),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z603,(R Z4284 u84 84),Z603,Z603⟩,⟨(R u91 Z1426 91),Z5619,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2401,Z6917,Z2401,Z2401⟩,⟨Z3234,Z7402,Z3234,Z3234⟩⟩,⟨⟨Z755,Z4532,Z755,Z755⟩,⟨Z1737,Z6034,Z1737,Z1737⟩,⟨Z2578,Z7005,Z2578,Z2578⟩,⟨Z3445,(R (R Z7521 u30 30) u94 94),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3746,(R (R Z7730 u30 30) u94 94),(R u65 Z31 65)⟩,⟨Z1011,Z5097,Z1011,Z1011⟩,⟨(R u101 Z1999 101),Z6380,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u120 Z2836 120),Z7141,(R u120 Z2836 120),(R u120 Z2836 120)⟩⟩,⟨⟨(R u1 Z411 1),Z4092,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u120 Z1242 120),(R Z5354 u84 84),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R u37 Z2284 37),(R Z6616 u104 104),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7280,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z668,Z4340,Z668,Z668⟩,⟨(R u27 Z1565 27),Z5697,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2435,(R Z6936 u98 98),Z2435,Z2435⟩,⟨Z3277,(R (R (R Z7434 u30 30) u94 94) u98 98),Z3277,Z3277⟩⟩,⟨⟨Z777,Z4600,Z777,Z777⟩,⟨(R u44 Z1820 44),(R Z6070 u104 104),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2630,Z7030,Z2630,Z2630⟩,⟨Z3515,Z7554,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3792,(R Z7761 u98 98),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u21 Z1102 21),Z5148,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u44 Z2132 44),Z6472,(R u44 Z2132 44),(R u44 Z2132 44)⟩,⟨(R u120 Z2903 120),Z7185,(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨Z488,Z4156,Z488,Z488⟩,⟨(R Z1356 u94 94),(R Z5397 u84 84),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2330,Z6702,Z2330,Z2330⟩,⟨(R u57 Z3106 57),Z7314,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R Z695 u30 30),Z4404,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1626,Z5786,Z1626,Z1626⟩,⟨(R u44 Z2452 44),Z6956,(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨(R u120 Z3305 120),(R Z7452 u98 98),(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨Z807,Z4656,Z807,Z807⟩,⟨(R u37 Z1880 37),Z6146,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2663,Z7051,Z2663,Z2663⟩,⟨Z3574,(R Z7646 u98 98),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u8 Z261 8),Z3833,(R Z7809 u104 104),(R u8 Z261 8)⟩,⟨(R u21 Z1151 21),Z5176,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R Z2217 u108 108),(R (R Z6514 u30 30) u94 94),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2940 121),Z7210,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u91 Z541 91),Z4228,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1391 91),Z5491,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2368,Z6899,Z2368,Z2368⟩,⟨(R Z3181 u30 30),(R (R Z7352 u30 30) u94 94),(R Z3181 u30 30),(R Z3181 u30 30)⟩⟩,⟨⟨Z724,Z4472,Z724,Z724⟩,⟨(R Z1656 u94 94),Z5822,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u121 Z2525 121),(R (R Z6987 u30 30) u94 94),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3373,Z7486,Z3373,Z3373⟩⟩,⟨⟨(R u65 Z859 65),Z4724,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u101 Z1903 101),(R (R Z6252 u30 30) u94 94),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z7086,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨Z3632,Z7685,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3692,(R (R (R Z7710 u30 30) u94 94) u104 104),(R u1 Z10 1)⟩,⟨Z936,(R Z5078 u84 84),Z936,Z936⟩,⟨(R u37 Z1961 37),Z6329,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u120 Z2790 120),(R (R Z7126 u30 30) u94 94),(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨(R u8 Z357 8),Z3881,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1201,Z5292,Z1201,Z1201⟩,⟨(R u44 Z2240 44),(R Z6562 u98 98),(R u44 Z2240 44),(R u44 Z2240 44)⟩,⟨(R u121 Z2976 121),(R (R Z7249 u98 98) u104 104),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z618,(R Z4292 u84 84),Z618,Z618⟩,⟨Z1447,Z5673,Z1447,Z1447⟩,⟨Z2407,(R Z6922 u98 98),Z2407,Z2407⟩,⟨Z3257,Z7407,Z3257,Z3257⟩⟩,⟨⟨Z760,Z4552,Z760,Z760⟩,⟨Z1786,Z6046,Z1786,Z1786⟩,⟨(R Z2588 u98 98),(R Z7011 u104 104),(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3456,(R Z7526 u98 98),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3753,(R Z7736 u98 98),(R u1 Z40 1)⟩,⟨(R u21 Z1044 21),Z5104,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u8 Z2029 8),Z6392,(R u8 Z2029 8),(R u8 Z2029 8)⟩,⟨Z2845,(R Z7149 u104 104),Z2845,Z2845⟩⟩,⟨⟨(R u65 Z443 65),Z4112,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5360 u84 84),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u37 Z2291 37),(R Z6628 u104 104),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7288,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z672,Z4352,Z672,Z672⟩,⟨(R u27 Z1572 27),Z5725,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2439,Z6942,Z2439,Z2439⟩,⟨Z3291,(R (R Z7439 u30 30) u94 94),Z3291,Z3291⟩⟩,⟨⟨(R u8 Z782 8),Z4616,(R u8 Z782 8),(R u8 Z782 8)⟩,⟨(R u44 Z1826 44),Z6086,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2642,Z7034,Z2642,Z2642⟩,⟨Z3522,Z7559,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3813,(R Z7772 u104 104),(R u65 Z129 65)⟩,⟨Z1111,Z5152,Z1111,Z1111⟩,⟨Z2162,Z6482,Z2162,Z2162⟩,⟨(R u120 (R Z2910 u104 104) 120),(R Z7192 u98 98),(R u120 (R Z2910 u104 104) 120),(R u120 (R Z2910 u104 104) 120)⟩⟩,⟨⟨Z501,Z4166,Z501,Z501⟩,⟨(R u91 Z1378 91),(R Z5409 u84 84),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2339,Z6885,Z2339,Z2339⟩,⟨(R u57 Z3124 57),(R (R Z7332 u30 30) u94 94),(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨Z702,Z4420,Z702,Z702⟩,⟨(R Z1630 u30 30),Z5793,(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨Z2465,(R Z6972 u98 98),Z2465,Z2465⟩,⟨(R u120 Z3310 120),Z7459,(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨Z815,Z4668,Z815,Z815⟩,⟨(R u101 Z1890 101),Z6178,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u120 Z2674 120),(R (R Z7057 u30 30) u94 94),(R u120 Z2674 120),(R u120 Z2674 120)⟩,⟨Z3589,(R Z7652 u104 104),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u72 72),Z3841,Z7834,(R (R Z294 u66 66) u72 72)⟩,⟨(R u21 Z1160 21),Z5181,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2222,(R (R Z6524 u30 30) u94 94),Z2222,Z2222⟩,⟨(R u121 Z2944 121),(R (R Z7227 u30 30) u94 94),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u91 Z550 91),Z4244,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1396 27),Z5497,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2377,Z6903,Z2377,Z2377⟩,⟨Z3196,(R Z7357 u98 98),Z3196,Z3196⟩⟩,⟨⟨Z731,Z4488,Z731,Z731⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5844,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2544,(R (R Z6991 u30 30) u94 94),Z2544,Z2544⟩,⟨Z3380,Z7506,Z3380,Z3380⟩⟩,⟨⟨Z894,Z5021,Z894,Z894⟩,⟨(R u37 Z1907 37),Z6272,(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨(R u101 Z2734 101),(R (R Z7107 u30 30) u94 94),(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3639,(R (R (R Z7692 u30 30) u94 94) u98 98),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3725,(R (R Z7720 u30 30) u94 94),(R u1 Z17 1)⟩,⟨(R u91 Z973 91),(R Z5083 u84 84),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1971 37),Z6340,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2797,(R Z7131 u98 98),Z2797,Z2797⟩⟩,⟨⟨(R u8 Z367 8),Z4052,(R u8 Z367 8),(R u8 Z367 8)⟩,⟨(R u8 Z1207 8),(R Z5317 u84 84),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u44 Z2244 44),Z6578,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R u121 Z2980 121),(R Z7255 u98 98),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R Z639 u5 5),(R Z4308 u84 84),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R Z1496 u94 94),Z5680,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2421,Z6927,Z2421,Z2421⟩,⟨Z3264,(R (R Z7423 u30 30) u94 94),Z3264,Z3264⟩⟩,⟨⟨Z768,Z4572,Z768,Z768⟩,⟨Z1799,(R (R Z6058 u30 30) u94 94),Z1799,Z1799⟩,⟨(R Z2593 u98 98),(R Z7015 u104 104),(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3488,Z7533,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3773,(R (R Z7743 u98 98) u104 104),(R u1 Z44 1)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z5112,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u121 Z2093 121),(R (R Z6450 u30 30) u94 94),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u120 Z2887 120),Z7166,(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨Z471,Z4124,Z471,Z471⟩,⟨Z1307,(R Z5381 u84 84),Z1307,Z1307⟩,⟨(R u101 Z2310 101),Z6662,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3074,(R (R Z7296 u30 30) u94 94),Z3074,Z3074⟩⟩,⟨⟨Z678,Z4368,Z678,Z678⟩,⟨(R u91 Z1586 91),Z5753,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2443,Z6947,Z2443,Z2443⟩,⟨(R u120 Z3295 120),(R (R Z7443 u30 30) u94 94),(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩,⟨⟨Z789,Z4628,Z789,Z789⟩,⟨(R u44 Z1835 44),Z6100,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2649,Z7038,Z2649,Z2649⟩,⟨Z3539,(R (R (R Z7635 u30 30) u94 94) u104 104),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u66 66) 68) u72 72),Z3818,Z7784,(R (R u68 (R Z189 u66 66) 68) u72 72)⟩,⟨Z1137,Z5162,Z1137,Z1137⟩,⟨(R Z2168 u98 98),(R (R (R Z6496 u30 30) u94 94) u98 98),(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u121 Z2930 121),Z7198,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z509 u66 66),Z4184,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R u91 Z1382 91),Z5467,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2348,(R (R Z6890 u30 30) u94 94),Z2348,Z2348⟩,⟨(R u121 Z3149 121),Z7338,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z710,Z4436,Z710,Z710⟩,⟨Z1642,Z5800,Z1642,Z1642⟩,⟨(R (R Z2483 u104 104) u108 108),Z6977,(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,⟨Z3321,Z7474,Z3321,Z3321⟩⟩,⟨⟨(R Z824 u72 72),Z4684,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u101 Z1894 101),(R Z6196 u98 98),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u120 Z2685 120),(R (R Z7071 u30 30) u94 94),(R u120 Z2685 120),(R u120 Z2685 120)⟩,⟨Z3596,(R Z7663 u104 104),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z300,Z3860,Z7840,Z300⟩,⟨Z1180,(R Z5199 u84 84),Z1180,Z1180⟩,⟨(R u44 Z2227 44),(R (R Z6532 u30 30) u94 94),(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u57 Z2948 57),Z7233,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u91 Z558 91),(R Z4256 u84 84),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1400 27),Z5529,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2381,Z6908,Z2381,Z2381⟩,⟨(R Z3206 u94 94),Z7385,(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨Z744,Z4504,Z744,Z744⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5852,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2560,(R Z6996 u98 98),Z2560,Z2560⟩,⟨Z3412,Z7510,Z3412,Z3412⟩⟩,⟨⟨Z904,Z5029,Z904,Z904⟩,⟨(R u37 Z1911 37),Z6294,(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨Z2758,Z7112,Z2758,Z2758⟩,⟨Z3645,(R (R (R Z7696 u30 30) u94 94) u98 98),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3739,(R (R Z7724 u30 30) u94 94),(R u65 Z26 65)⟩,⟨(R u91 Z982 91),Z5090,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1995 101),(R Z6362 u98 98),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R Z2827 u56 56),(R Z7135 u98 98),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R u8 (R Z374 u4 4) 8),Z4072,(R u8 (R Z374 u4 4) 8),(R u8 (R Z374 u4 4) 8)⟩,⟨(R u8 Z1218 8),(R Z5324 u84 84),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u44 Z2249 44),Z6596,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z2999,(R Z7267 u104 104),Z2999,Z2999⟩⟩,⟨⟨Z648,Z4320,Z648,Z648⟩,⟨(R u27 Z1558 27),Z5690,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2431,Z6931,Z2431,Z2431⟩,⟨Z3270,Z7429,Z3270,Z3270⟩⟩,⟨⟨Z773,Z4588,Z773,Z773⟩,⟨Z1814,(R Z6063 u98 98),Z1814,Z1814⟩,⟨Z2616,Z7026,Z2616,Z2616⟩,⟨Z3508,(R Z7541 u104 104),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3783,(R Z7754 u98 98),(R u1 Z104 1)⟩,⟨(R u21 Z1096 21),Z5131,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z2112,Z6458,Z2112,Z2112⟩,⟨(R u120 Z2894 120),(R (R Z7177 u30 30) u94 94),(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨Z481,Z4136,Z481,Z481⟩,⟨Z1347,(R Z5387 u84 84),Z1347,Z1347⟩,⟨(R u101 Z2320 101),Z6670,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R Z3101 u108 108),Z7308,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z686,Z4388,Z686,Z686⟩,⟨(R u91 Z1596 91),Z5761,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u44 Z2448 44),(R Z6951 u104 104),(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨(R u120 Z3301 120),(R Z7448 u98 98),(R u120 Z3301 120),(R u120 Z3301 120)⟩⟩,⟨⟨(R u8 Z795 8),Z4644,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨(R u37 Z1875 37),(R (R Z6126 u30 30) u94 94),(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨Z2656,(R Z7043 u98 98),Z2656,Z2656⟩,⟨Z3568,(R (R Z7640 u30 30) u94 94),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3823,Z7794,(R u101 (R u65 Z227 65) 101)⟩,⟨(R Z1144 u85 85),Z5170,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z2181,(R (R (R Z6503 u30 30) u94 94) u104 104),Z2181,Z2181⟩,⟨(R u121 Z2934 121),(R (R Z7204 u30 30) u94 94),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u27 Z518 27),Z4204,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1387 91),Z5474,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2355,Z6895,Z2355,Z2355⟩,⟨Z3166,(R (R Z7347 u30 30) u94 94),Z3166,Z3166⟩⟩,⟨⟨(R Z720 u94 94),Z4452,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1652,Z5816,Z1652,Z1652⟩,⟨(R u57 Z2490 57),(R (R (R Z6982 u30 30) u94 94) u98 98),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3337,Z7479,Z3337,Z3337⟩⟩,⟨⟨(R Z829 u72 72),Z4692,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u101 Z1898 101),Z6228,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2700,Z7078,Z2700,Z2700⟩,⟨Z3616,Z7676,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R Z326 u5 5),Z3866,Z7849,(R Z326 u5 5)⟩,⟨Z1184,Z5215,Z1184,Z1184⟩,⟨(R u44 Z2231 44),(R (R Z6538 u98 98) u104 104),(R u44 Z2231 44),(R u44 Z2231 44)⟩,⟨(R u57 Z2952 57),(R (R Z7239 u30 30) u94 94),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z592,(R Z4272 u84 84),Z592,Z592⟩,⟨(R u27 Z1404 27),Z5557,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2388,Z6913,Z2388,Z2388⟩,⟨(R Z3210 u94 94),Z7396,(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩,⟨⟨Z751,Z4520,Z751,Z751⟩,⟨Z1733,Z5860,Z1733,Z1733⟩,⟨Z2565,(R Z7000 u98 98),Z2565,Z2565⟩,⟨Z3420,(R (R Z7517 u30 30) u94 94),Z3420,Z3420⟩⟩,⟨⟨Z916,Z5059,Z916,Z916⟩,⟨(R u37 Z1915 37),(R (R Z6306 u30 30) u94 94),(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨(R Z2775 u56 56),Z7116,(R Z2775 u56 56),(R Z2775 u56 56)⟩,⟨Z3663,(R (R Z7701 u30 30) u94 94),Z3663,Z3663⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3689,(R (R (R Z7707 u30 30) u94 94) u104 104),(R u1 Z6 1)⟩,⟨(R (R Z933 u66 66) u84 84),Z5070,(R (R Z933 u66 66) u84 84),(R (R Z933 u66 66) u84 84)⟩,⟨Z1958,(R Z6320 u104 104),Z1958,Z1958⟩,⟨(R u120 Z2780 120),(R (R Z7123 u30 30) u94 94),(R u120 Z2780 120),(R u120 Z2780 120)⟩⟩,⟨⟨Z352,Z3876,Z352,Z352⟩,⟨(R Z1197 u85 85),Z5278,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u44 Z2236 44),(R Z6552 u98 98),(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u121 Z2973 121),(R (R Z7245 u30 30) u94 94),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u68 Z605 68),(R Z4286 u84 84),(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u91 Z1427 91),Z5625,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2403,Z6918,Z2403,Z2403⟩,⟨Z3245,(R Z7403 u104 104),Z3245,Z3245⟩⟩,⟨⟨Z757,Z4536,Z757,Z757⟩,⟨Z1765,Z6036,Z1765,Z1765⟩,⟨Z2580,Z7006,Z2580,Z2580⟩,⟨Z3446,(R Z7522 u98 98),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3749,(R (R Z7731 u30 30) u94 94),(R u65 Z32 65)⟩,⟨(R Z1012 u4 4),Z5099,(R Z1012 u4 4),(R Z1012 u4 4)⟩,⟨(R u101 Z2000 101),Z6382,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u120 Z2837 120),Z7142,(R u120 Z2837 120),(R u120 Z2837 120)⟩⟩,⟨⟨(R u1 Z415 1),Z4096,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R Z1248 u72 72) u84 84),(R Z5356 u84 84),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R u37 Z2285 37),(R Z6618 u104 104),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7281,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z669,Z4344,Z669,Z669⟩,⟨(R u27 Z1566 27),Z5699,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u44 Z2436 44),(R Z6938 u104 104),(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3280,(R (R Z7435 u30 30) u94 94),Z3280,Z3280⟩⟩,⟨⟨Z778,Z4604,Z778,Z778⟩,⟨Z1821,(R Z6072 u104 104),Z1821,Z1821⟩,⟨Z2632,Z7031,Z2632,Z2632⟩,⟨Z3517,Z7555,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3799,(R Z7763 u98 98),(R u65 Z125 65)⟩,⟨(R u21 Z1105 21),Z5149,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u44 Z2133 44),Z6474,(R u44 Z2133 44),(R u44 Z2133 44)⟩,⟨(R u120 (R Z2906 u104 104) 120),Z7188,(R u120 (R Z2906 u104 104) 120),(R u120 (R Z2906 u104 104) 120)⟩⟩,⟨⟨Z491,Z4158,Z491,Z491⟩,⟨Z1357,(R Z5398 u84 84),Z1357,Z1357⟩,⟨Z2332,Z6704,Z2332,Z2332⟩,⟨(R u57 Z3112 57),Z7315,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z698,Z4410,Z698,Z698⟩,⟨(R Z1627 u30 30),Z5787,(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R u44 Z2453 44),Z6957,(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3306,Z7455,Z3306,Z3306⟩⟩,⟨⟨Z809,Z4662,Z809,Z809⟩,⟨(R u37 Z1885 37),Z6152,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2667,Z7052,Z2667,Z2667⟩,⟨Z3575,(R Z7647 u98 98),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u8 Z262 8),Z3835,(R Z7810 u104 104),(R u8 Z262 8)⟩,⟨(R u21 Z1152 21),Z5177,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R Z2219 u108 108),(R (R Z6516 u30 30) u94 94),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2941 121),Z7211,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4230,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1392 91),Z5493,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2371,Z6900,Z2371,Z2371⟩,⟨Z3187,(R Z7353 u98 98),Z3187,Z3187⟩⟩,⟨⟨Z725,Z4480,Z725,Z725⟩,⟨Z1657,Z5829,Z1657,Z1657⟩,⟨(R u121 Z2529 121),(R (R Z6988 u30 30) u94 94),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3375,(R (R Z7501 u30 30) u94 94),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z866 65),Z4728,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u101 Z1904 101),(R Z6254 u98 98),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u37 (R u21 Z2720 21) 37),Z7089,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨Z3633,(R (R (R Z7688 u30 30) u94 94) u98 98),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3694,(R (R (R Z7711 u30 30) u94 94) u104 104),(R u1 Z11 1)⟩,⟨(R u27 Z941 27),(R Z5079 u84 84),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1962 37),Z6332,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u120 Z2791 120),(R (R Z7127 u30 30) u94 94),(R u120 Z2791 120),(R u120 Z2791 120)⟩⟩,⟨⟨(R u8 Z361 8),Z3882,(R u8 Z361 8),(R u8 Z361 8)⟩,⟨Z1202,Z5296,Z1202,Z1202⟩,⟨(R u44 Z2241 44),(R Z6564 u98 98),(R u44 Z2241 44),(R u44 Z2241 44)⟩,⟨(R u121 Z2977 121),(R Z7251 u98 98),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z621,(R Z4296 u84 84),Z621,Z621⟩,⟨(R Z1470 u30 30),Z5677,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2414,Z6923,Z2414,Z2414⟩,⟨Z3259,Z7408,Z3259,Z3259⟩⟩,⟨⟨Z761,Z4556,Z761,Z761⟩,⟨Z1787,Z6048,Z1787,Z1787⟩,⟨(R Z2590 u98 98),(R Z7012 u104 104),(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨Z3460,(R Z7527 u98 98),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3754,(R Z7737 u98 98),(R u1 Z41 1)⟩,⟨(R u21 Z1053 21),Z5106,(R u21 Z1053 21),(R u21 Z1053 21)⟩,⟨(R Z2032 u56 56),Z6394,(R Z2032 u56 56),(R Z2032 u56 56)⟩,⟨Z2850,Z7159,Z2850,Z2850⟩⟩,⟨⟨(R u65 Z450 65),Z4116,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5373 u84 84),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2299,Z6654,Z2299,Z2299⟩,⟨Z3052,Z7290,Z3052,Z3052⟩⟩,⟨⟨Z673,Z4358,Z673,Z673⟩,⟨(R u91 Z1580 91),Z5735,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u44 Z2440 44),Z6943,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨(R u120 Z3292 120),(R (R Z7440 u30 30) u94 94),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨Z783,Z4620,Z783,Z783⟩,⟨(R u44 Z1829 44),Z6090,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2644,Z7035,Z2644,Z2644⟩,⟨Z3524,Z7564,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3814,(R Z7773 u104 104),(R u65 Z130 65)⟩,⟨Z1114,Z5154,Z1114,Z1114⟩,⟨(R (R Z2164 u98 98) u108 108),(R (R (R Z6493 u30 30) u94 94) u98 98),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u120 (R Z2911 u104 104) 120),(R Z7194 u104 104),(R u120 (R Z2911 u104 104) 120),(R u120 (R Z2911 u104 104) 120)⟩⟩,⟨⟨Z504,Z4170,Z504,Z504⟩,⟨(R u91 Z1379 91),(R Z5410 u84 84),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2341,Z6886,Z2341,Z2341⟩,⟨(R u121 Z3132 121),(R Z7333 u98 98),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z704,Z4424,Z704,Z704⟩,⟨Z1631,Z5796,Z1631,Z1631⟩,⟨Z2471,Z6973,Z2471,Z2471⟩,⟨Z3313,(R Z7462 u104 104),Z3313,Z3313⟩⟩,⟨⟨Z816,Z4672,Z816,Z816⟩,⟨(R u101 Z1891 101),Z6186,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u120 Z2678 120),Z7067,(R u120 Z2678 120),(R u120 Z2678 120)⟩,⟨Z3591,Z7655,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u72 72),Z3854,Z7835,(R (R Z295 u66 66) u72 72)⟩,⟨(R u21 Z1162 21),Z5184,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u44 Z2224 44),(R (R Z6526 u30 30) u94 94),(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u121 Z2945 121),(R Z7228 u98 98),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u91 Z554 91),Z4248,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1397 27),Z5498,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2378,Z6905,Z2378,Z2378⟩,⟨Z3198,(R Z7358 u98 98),Z3198,Z3198⟩⟩,⟨⟨Z733,Z4490,Z733,Z733⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5845,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2553,(R Z6992 u98 98),Z2553,Z2553⟩,⟨Z3382,Z7507,Z3382,Z3382⟩⟩,⟨⟨Z896,Z5022,Z896,Z896⟩,⟨(R u37 Z1908 37),Z6274,(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨(R u101 Z2738 101),(R Z7108 u98 98),(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3641,(R (R (R Z7693 u30 30) u94 94) u98 98),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3726,(R (R Z7721 u30 30) u94 94),(R (R u1 Z18 1) u5 5)⟩,⟨(R u91 Z977 91),(R Z5085 u84 84),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1972 37),Z6344,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2804,(R Z7132 u98 98),Z2804,Z2804⟩⟩,⟨⟨(R u8 Z368 8),(R Z4060 u84 84),(R u8 Z368 8),(R u8 Z368 8)⟩,⟨(R u8 Z1209 8),(R Z5320 u84 84),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u44 Z2245 44),Z6582,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u121 Z2981 121),Z7259,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z640 u5 5),(R Z4312 u84 84),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R (R Z1498 u85 85) u94 94),Z5684,(R (R Z1498 u85 85) u94 94),(R (R Z1498 u85 85) u94 94)⟩,⟨Z2427,Z6928,Z2427,Z2427⟩,⟨Z3265,(R Z7424 u98 98),Z3265,Z3265⟩⟩,⟨⟨Z770,Z4578,Z770,Z770⟩,⟨Z1800,(R (R Z6060 u30 30) u94 94),Z1800,Z1800⟩,⟨Z2594,Z7022,Z2594,Z2594⟩,⟨Z3491,Z7536,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3775,(R (R Z7744 u98 98) u104 104),(R u1 Z45 1)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z5114,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u121 Z2102 121),(R (R Z6452 u30 30) u94 94),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u120 Z2889 120),Z7167,(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨Z472,(R Z4126 u84 84),Z472,Z472⟩,⟨(R Z1329 u30 30),(R Z5382 u84 84),(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨(R u101 Z2311 101),Z6664,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3096,(R Z7297 u98 98),Z3096,Z3096⟩⟩,⟨⟨Z680,Z4372,Z680,Z680⟩,⟨(R u91 Z1590 91),Z5754,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2444,(R (R Z6948 u30 30) u94 94),Z2444,Z2444⟩,⟨Z3297,(R Z7444 u98 98),Z3297,Z3297⟩⟩,⟨⟨(R u8 Z791 8),Z4632,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨(R u68 Z1854 68),Z6102,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2650,Z7039,Z2650,Z2650⟩,⟨Z3563,(R (R Z7637 u30 30) u94 94),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R (R (R u68 (R Z190 u66 66) 68) u72 72) u84 84),Z3820,Z7787,(R (R (R u68 (R Z190 u66 66) 68) u72 72) u84 84)⟩,⟨Z1140,Z5163,Z1140,Z1140⟩,⟨(R (R Z2169 u98 98) u108 108),(R (R Z6498 u30 30) u94 94),(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨(R u121 Z2931 121),Z7199,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z510 u66 66),Z4188,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R u91 Z1383 91),Z5468,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2350,(R Z6891 u98 98),Z2350,Z2350⟩,⟨Z3155,Z7340,Z3155,Z3155⟩⟩,⟨⟨Z712,Z4444,Z712,Z712⟩,⟨Z1649,Z5801,Z1649,Z1649⟩,⟨(R Z2485 u104 104),Z6978,(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨Z3325,Z7475,Z3325,Z3325⟩⟩,⟨⟨(R Z825 u72 72),Z4686,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u101 Z1895 101),Z6210,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2687,(R Z7072 u98 98),Z2687,Z2687⟩,⟨Z3613,(R Z7664 u104 104),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u8 Z306 8),Z3861,Z7843,(R u8 Z306 8)⟩,⟨Z1181,(R Z5201 u84 84),Z1181,Z1181⟩,⟨(R u44 Z2228 44),(R Z6534 u98 98),(R u44 Z2228 44),(R u44 Z2228 44)⟩,⟨(R u57 Z2949 57),Z7235,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z565,(R Z4260 u84 84),Z565,Z565⟩,⟨(R u27 Z1401 27),Z5548,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2382,(R Z6909 u104 104),Z2382,Z2382⟩,⟨(R Z3207 u94 94),Z7389,(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨Z745,Z4508,Z745,Z745⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5854,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2561,(R Z6997 u98 98),Z2561,Z2561⟩,⟨Z3415,(R (R (R Z7512 u30 30) u94 94) u98 98),Z3415,Z3415⟩⟩,⟨⟨Z906,Z5033,Z906,Z906⟩,⟨(R u37 Z1912 37),Z6296,(R u37 Z1912 37),(R u37 Z1912 37)⟩,⟨Z2770,Z7113,Z2770,Z2770⟩,⟨Z3647,(R (R (R Z7697 u30 30) u94 94) u104 104),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3742,(R (R Z7725 u30 30) u94 94),(R u65 Z27 65)⟩,⟨(R Z985 u84 84),Z5092,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u101 Z1996 101),(R Z6370 u104 104),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R Z2829 u56 56),(R Z7137 u104 104),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R u8 (R Z378 u4 4) 8),Z4076,(R u8 (R Z378 u4 4) 8),(R u8 (R Z378 u4 4) 8)⟩,⟨Z1229,(R Z5330 u84 84),Z1229,Z1229⟩,⟨Z2276,(R Z6606 u104 104),Z2276,Z2276⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7269 u104 104),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z656,Z4324,Z656,Z656⟩,⟨(R u27 Z1559 27),Z5691,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2432,Z6932,Z2432,Z2432⟩,⟨Z3271,Z7430,Z3271,Z3271⟩⟩,⟨⟨Z774,Z4592,Z774,Z774⟩,⟨Z1817,(R Z6064 u98 98),Z1817,Z1817⟩,⟨Z2618,Z7027,Z2618,Z2618⟩,⟨Z3509,(R Z7543 u104 104),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3784,(R Z7755 u98 98),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u21 Z1098 21),Z5135,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨Z2117,(R Z6462 u104 104),Z2117,Z2117⟩,⟨(R u120 Z2896 120),(R Z7178 u98 98),(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨Z483,Z4147,Z483,Z483⟩,⟨Z1353,(R Z5390 u84 84),Z1353,Z1353⟩,⟨(R u101 Z2322 101),Z6674,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R Z3102 u108 108),(R (R Z7309 u30 30) u94 94),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z689,Z4396,Z689,Z689⟩,⟨(R u91 Z1597 91),Z5769,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2449,Z6953,Z2449,Z2449⟩,⟨Z3302,(R Z7449 u98 98),Z3302,Z3302⟩⟩,⟨⟨(R u8 Z797 8),Z4648,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨(R u37 Z1876 37),(R Z6130 u98 98),(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨Z2657,(R Z7045 u104 104),Z2657,Z2657⟩,⟨Z3569,(R (R Z7642 u30 30) u94 94),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3824,(R Z7803 u104 104),(R u101 (R u65 Z233 65) 101)⟩,⟨(R (R Z1145 u85 85) u94 94),Z5171,(R (R Z1145 u85 85) u94 94),(R (R Z1145 u85 85) u94 94)⟩,⟨Z2196,(R (R (R Z6504 u30 30) u94 94) u104 104),Z2196,Z2196⟩,⟨(R u121 Z2935 121),(R Z7205 u98 98),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u27 Z522 27),Z4206,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1388 91),Z5481,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2356,Z6896,Z2356,Z2356⟩,⟨Z3172,(R (R Z7348 u30 30) u94 94),Z3172,Z3172⟩⟩,⟨⟨(R Z721 u94 94),Z4460,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R Z1653 u94 94),Z5817,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2511,(R (R Z6983 u30 30) u94 94),Z2511,Z2511⟩,⟨Z3339,Z7480,Z3339,Z3339⟩⟩,⟨⟨Z830,Z4700,Z830,Z830⟩,⟨(R u101 Z1899 101),Z6246,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u37 Z2703 37),Z7080,(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3617,Z7679,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R Z347 u72 72),Z3868,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1193,Z5221,Z1193,Z1193⟩,⟨(R u44 Z2232 44),(R (R Z6540 u98 98) u104 104),(R u44 Z2232 44),(R u44 Z2232 44)⟩,⟨(R u57 Z2953 57),(R (R (R Z7240 u30 30) u94 94) u104 104),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z593 68),(R Z4276 u84 84),(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R u91 Z1421 91),Z5566,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2389,Z6914,Z2389,Z2389⟩,⟨Z3211,Z7399,Z3211,Z3211⟩⟩,⟨⟨Z752,Z4524,Z752,Z752⟩,⟨Z1734,Z5861,Z1734,Z1734⟩,⟨Z2567,(R Z7001 u104 104),Z2567,Z2567⟩,⟨Z3437,(R (R Z7518 u30 30) u94 94),Z3437,Z3437⟩⟩,⟨⟨Z918,Z5064,Z918,Z918⟩,⟨(R u101 Z1939 101),(R (R Z6307 u30 30) u94 94),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R Z2776 u56 56),(R (R (R Z7118 u30 30) u94 94) u98 98),(R Z2776 u56 56),(R Z2776 u56 56)⟩,⟨Z3665,(R (R Z7702 u30 30) u94 94),Z3665,Z3665⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3690,(R (R (R Z7708 u30 30) u94 94) u104 104),(R u1 Z7 1)⟩,⟨(R Z934 u66 66),Z5072,(R Z934 u66 66),(R Z934 u66 66)⟩,⟨(R u37 Z1959 37),Z6325,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u120 Z2781 120),(R (R Z7124 u30 30) u94 94),(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨(R u8 Z355 8),Z3879,(R u8 Z355 8),(R u8 Z355 8)⟩,⟨(R Z1198 u85 85),Z5282,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u44 Z2237 44),(R Z6554 u98 98),(R u44 Z2237 44),(R u44 Z2237 44)⟩,⟨(R u121 Z2974 121),(R (R Z7247 u30 30) u94 94),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u68 Z608 68),(R Z4288 u84 84),(R u68 Z608 68),(R u68 Z608 68)⟩,⟨(R u91 Z1430 91),Z5669,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2404,Z6920,Z2404,Z2404⟩,⟨Z3247,Z7405,Z3247,Z3247⟩⟩,⟨⟨Z758,Z4544,Z758,Z758⟩,⟨Z1773,Z6042,Z1773,Z1773⟩,⟨Z2582,Z7007,Z2582,Z2582⟩,⟨Z3447,(R (R Z7523 u98 98) u104 104),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3750,(R (R Z7732 u30 30) u94 94),(R u65 Z33 65)⟩,⟨(R Z1013 u4 4),Z5100,(R Z1013 u4 4),(R Z1013 u4 4)⟩,⟨(R Z2009 u104 104),Z6384,(R Z2009 u104 104),(R Z2009 u104 104)⟩,⟨(R u120 Z2839 120),Z7143,(R u120 Z2839 120),(R u120 Z2839 120)⟩⟩,⟨⟨(R u65 Z437 65),Z4098,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5357 u84 84),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u37 Z2287 37),(R Z6620 u104 104),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7285,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z670,Z4346,Z670,Z670⟩,⟨(R u27 Z1570 27),Z5705,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2437,Z6940,Z2437,Z2437⟩,⟨Z3283,(R (R (R Z7436 u30 30) u94 94) u104 104),Z3283,Z3283⟩⟩,⟨⟨(R u8 Z779 8),Z4610,(R u8 Z779 8),(R u8 Z779 8)⟩,⟨(R u44 Z1823 44),Z6082,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2639,Z7032,Z2639,Z2639⟩,⟨Z3519,Z7557,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3810,(R Z7764 u98 98),(R u65 Z126 65)⟩,⟨Z1107,Z5150,Z1107,Z1107⟩,⟨Z2135,Z6476,Z2135,Z2135⟩,⟨(R u120 (R Z2908 u104 104) 120),Z7190,(R u120 (R Z2908 u104 104) 120),(R u120 (R Z2908 u104 104) 120)⟩⟩,⟨⟨Z497,Z4160,Z497,Z497⟩,⟨(R u27 Z1374 27),(R Z5400 u84 84),(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2335,Z6708,Z2335,Z2335⟩,⟨(R u57 Z3117 57),Z7316,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z699,Z4412,Z699,Z699⟩,⟨(R Z1628 u30 30),Z5789,(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨Z2455,Z6958,Z2455,Z2455⟩,⟨(R u120 Z3307 120),Z7457,(R u120 Z3307 120),(R u120 Z3307 120)⟩⟩,⟨⟨Z810,Z4664,Z810,Z810⟩,⟨(R u37 (R Z1888 u5 5) 37),Z6154,(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩,⟨(R Z2670 u56 56),Z7054,(R Z2670 u56 56),(R Z2670 u56 56)⟩,⟨Z3577,(R Z7648 u98 98),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3839,(R Z7811 u104 104),(R Z272 u5 5)⟩,⟨Z1154,Z5178,Z1154,Z1154⟩,⟨(R Z2220 u108 108),(R (R Z6521 u30 30) u94 94),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2942 121),Z7212,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u91 Z546 91),Z4232,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1393 91),Z5494,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2374,Z6901,Z2374,Z2374⟩,⟨Z3192,(R (R Z7354 u98 98) u104 104),Z3192,Z3192⟩⟩,⟨⟨Z726,Z4484,Z726,Z726⟩,⟨(R Z1658 u94 94),Z5840,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u121 Z2532 121),(R (R Z6989 u30 30) u94 94),(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3376,(R Z7502 u98 98),Z3376,Z3376⟩⟩,⟨⟨(R Z878 u85 85),Z4732,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1905,(R Z6256 u98 98),Z1905,Z1905⟩,⟨(R u101 Z2729 101),Z7091,(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3635,(R (R (R (R Z7689 u30 30) u94 94) u98 98) u104 104),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3696,(R (R Z7718 u30 30) u94 94),(R u1 Z15 1)⟩,⟨(R u27 Z945 27),(R Z5081 u84 84),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1969 37),Z6336,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u120 Z2792 120),(R Z7128 u98 98),(R u120 Z2792 120),(R u120 Z2792 120)⟩⟩,⟨⟨(R u8 Z362 8),Z3886,(R u8 Z362 8),(R u8 Z362 8)⟩,⟨(R u8 Z1204 8),Z5310,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u44 Z2242 44),(R Z6566 u98 98),(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z2978 121),(R Z7252 u98 98),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z628,(R Z4302 u84 84),Z628,Z628⟩,⟨(R (R Z1494 u85 85) u94 94),Z5678,(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨Z2415,(R Z6924 u104 104),Z2415,Z2415⟩,⟨Z3260,Z7409,Z3260,Z3260⟩⟩,⟨⟨Z764,Z4564,Z764,Z764⟩,⟨Z1788,Z6054,Z1788,Z1788⟩,⟨(R Z2591 u98 98),(R Z7013 u104 104),(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨Z3463,(R Z7528 u98 98),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3756,(R Z7739 u98 98),(R u1 Z42 1)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z5108,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨Z2064,Z6396,Z2064,Z2064⟩,⟨Z2858,Z7160,Z2858,Z2858⟩⟩,⟨⟨Z455,Z4120,Z455,Z455⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5375 u84 84),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z2304 101),Z6656,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u44 Z3066 44),Z7293,(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨Z675,Z4360,Z675,Z675⟩,⟨(R u91 Z1584 91),Z5736,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u44 Z2441 44),Z6944,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3293,(R (R Z7441 u30 30) u94 94),Z3293,Z3293⟩⟩,⟨⟨(R u8 Z785 8),Z4624,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨Z1830,Z6094,Z1830,Z1830⟩,⟨Z2646,Z7036,Z2646,Z2646⟩,⟨Z3525,(R (R (R Z7633 u30 30) u94 94) u98 98),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u68 Z176 68),Z3816,(R Z7774 u104 104),(R u68 Z176 68)⟩,⟨Z1133,Z5158,Z1133,Z1133⟩,⟨(R (R Z2165 u98 98) u108 108),(R (R (R Z6494 u30 30) u94 94) u98 98),(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨(R u57 Z2916 57),Z7196,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z506 u66 66),Z4178,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R u91 Z1380 91),(R Z5411 u84 84),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2342,Z6887,Z2342,Z2342⟩,⟨(R u121 Z3138 121),Z7334,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z706,Z4428,Z706,Z706⟩,⟨Z1640,Z5797,Z1640,Z1640⟩,⟨Z2477,(R Z6974 u104 104),Z2477,Z2477⟩,⟨Z3317,(R Z7464 u104 104),Z3317,Z3317⟩⟩,⟨⟨Z819,Z4676,Z819,Z819⟩,⟨(R u101 Z1892 101),Z6188,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u120 Z2679 120),Z7068,(R u120 Z2679 120),(R u120 Z2679 120)⟩,⟨Z3593,Z7657,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u72 72),Z3858,Z7836,(R (R Z296 u66 66) u72 72)⟩,⟨(R u21 Z1164 21),Z5190,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u44 Z2225 44),(R (R Z6528 u30 30) u94 94),(R u44 Z2225 44),(R u44 Z2225 44)⟩,⟨Z2946,Z7229,Z2946,Z2946⟩⟩,⟨⟨(R u91 Z555 91),Z4250,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1398 27),Z5500,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2379,(R (R Z6906 u30 30) u94 94),Z2379,Z2379⟩,⟨Z3201,(R Z7374 u104 104),Z3201,Z3201⟩⟩,⟨⟨Z737,Z4496,Z737,Z737⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5850,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2554,(R (R Z6993 u98 98) u104 104),Z2554,Z2554⟩,⟨Z3384,Z7508,Z3384,Z3384⟩⟩,⟨⟨Z898,Z5023,Z898,Z898⟩,⟨(R u37 Z1909 37),Z6276,(R u37 Z1909 37),(R u37 Z1909 37)⟩,⟨(R u101 Z2740 101),Z7109,(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3642,(R (R (R Z7694 u30 30) u94 94) u98 98),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3727,(R (R Z7722 u30 30) u94 94),(R u65 Z24 65)⟩,⟨(R u91 Z979 91),(R Z5086 u84 84),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1973 37),Z6348,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2806,(R Z7133 u98 98),Z2806,Z2806⟩⟩,⟨⟨(R u8 Z369 8),Z4064,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1212,(R Z5321 u84 84),Z1212,Z1212⟩,⟨(R u44 Z2247 44),Z6584,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u121 Z2982 121),Z7262,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z645,Z4316,Z645,Z645⟩,⟨Z1553,Z5687,Z1553,Z1553⟩,⟨Z2429,Z6929,Z2429,Z2429⟩,⟨Z3267,(R Z7426 u104 104),Z3267,Z3267⟩⟩,⟨⟨Z771,Z4580,Z771,Z771⟩,⟨Z1801,(R Z6061 u98 98),Z1801,Z1801⟩,⟨Z2600,Z7023,Z2600,Z2600⟩,⟨Z3495,Z7537,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z88,Z3776,(R (R Z7745 u98 98) u104 104),Z88⟩,⟨(R u21 (R Z1068 u5 5) 21),Z5118,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u121 Z2106 121),(R Z6454 u98 98),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u120 Z2890 120),Z7174,(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨Z475,(R Z4128 u84 84),Z475,Z475⟩,⟨(R Z1330 u30 30),(R Z5383 u84 84),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u101 Z2313 101),Z6666,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R Z3099 u108 108),Z7304,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z682,Z4380,Z682,Z682⟩,⟨(R u91 Z1591 91),Z5755,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u44 Z2446 44),(R Z6949 u98 98),(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨(R u120 Z3298 120),(R (R Z7445 u98 98) u104 104),(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨(R u8 Z792 8),Z4638,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),Z6114,(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨Z2651,Z7041,Z2651,Z2651⟩,⟨Z3564,(R (R Z7638 u30 30) u94 94),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z191 u66 66) 68) u84 84),Z3821,Z7788,(R (R u68 (R Z191 u66 66) 68) u84 84)⟩,⟨(R (R Z1142 u85 85) u94 94),Z5164,(R (R Z1142 u85 85) u94 94),(R (R Z1142 u85 85) u94 94)⟩,⟨Z2170,(R (R (R Z6501 u30 30) u94 94) u104 104),Z2170,Z2170⟩,⟨(R u121 Z2932 121),Z7200,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z511 u66 66),(R Z4192 u84 84),(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u91 Z1384 91),Z5470,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2351,Z6892,Z2351,Z2351⟩,⟨Z3158,(R (R (R Z7343 u30 30) u94 94) u98 98),Z3158,Z3158⟩⟩,⟨⟨Z715,Z4446,Z715,Z715⟩,⟨Z1650,Z5805,Z1650,Z1650⟩,⟨(R (R Z2486 u104 104) u108 108),Z6979,(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,⟨Z3326,Z7476,Z3326,Z3326⟩⟩,⟨⟨(R Z827 u72 72),Z4688,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u101 Z1896 101),Z6222,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u120 Z2690 120),(R Z7074 u104 104),(R u120 Z2690 120),(R u120 Z2690 120)⟩,⟨Z3614,Z7673,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u8 Z308 8),Z3862,Z7844,(R u8 Z308 8)⟩,⟨Z1182,(R Z5205 u84 84),Z1182,Z1182⟩,⟨(R u44 Z2229 44),(R Z6536 u98 98),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u57 Z2950 57),Z7236,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u44 Z578 44),(R Z4264 u84 84),(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R u27 Z1402 27),Z5550,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2383,Z6911,Z2383,Z2383⟩,⟨(R Z3208 u94 94),Z7390,(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨Z747,Z4512,Z747,Z747⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5855,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2563,(R Z6998 u98 98),Z2563,Z2563⟩,⟨Z3417,(R (R (R Z7514 u30 30) u94 94) u104 104),Z3417,Z3417⟩⟩,⟨⟨Z908,Z5039,Z908,Z908⟩,⟨(R u37 Z1913 37),Z6304,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨Z2771,Z7114,Z2771,Z2771⟩,⟨Z3649,(R (R Z7699 u30 30) u94 94),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3743,(R (R Z7726 u30 30) u94 94),(R u65 Z29 65)⟩,⟨Z1002,Z5093,Z1002,Z1002⟩,⟨(R u101 Z1997 101),(R Z6372 u104 104),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R Z2830 u56 56),Z7139,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨Z406,Z4080,Z406,Z406⟩,⟨(R u120 Z1231 120),(R Z5334 u84 84),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R u37 Z2278 37),(R Z6608 u104 104),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7270 u104 104),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z665,Z4328,Z665,Z665⟩,⟨(R u27 Z1560 27),Z5692,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2433,Z6934,Z2433,Z2433⟩,⟨Z3274,Z7431,Z3274,Z3274⟩⟩,⟨⟨Z775,Z4596,Z775,Z775⟩,⟨Z1818,Z6066,Z1818,Z1818⟩,⟨Z2626,Z7028,Z2626,Z2626⟩,⟨Z3510,(R Z7544 u104 104),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3786,(R Z7756 u98 98),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u21 Z1099 21),Z5137,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u44 Z2128 44),(R Z6464 u104 104),(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨(R u120 Z2898 120),Z7182,(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨Z485,Z4148,Z485,Z485⟩,⟨(R Z1354 u94 94),(R Z5391 u84 84),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2325,Z6680,Z2325,Z2325⟩,⟨(R Z3103 u108 108),(R Z7310 u98 98),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R Z692 u30 30),Z4398,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R u91 Z1598 91),Z5771,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2450,Z6954,Z2450,Z2450⟩,⟨Z3303,(R Z7450 u98 98),Z3303,Z3303⟩⟩,⟨⟨Z804,Z4650,Z804,Z804⟩,⟨(R u37 Z1878 37),Z6134,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2661,Z7047,Z2661,Z2661⟩,⟨Z3570,(R Z7643 u98 98),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3825,(R Z7805 u104 104),(R u101 (R u65 Z238 65) 101)⟩,⟨(R (R Z1146 u85 85) u94 94),Z5172,(R (R Z1146 u85 85) u94 94),(R (R Z1146 u85 85) u94 94)⟩,⟨Z2207,(R (R Z6510 u30 30) u94 94),Z2207,Z2207⟩,⟨(R u121 Z2937 121),(R Z7207 u104 104),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u27 Z528 27),Z4212,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u91 Z1389 91),Z5487,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2366,Z6897,Z2366,Z2366⟩,⟨Z3175,(R (R Z7349 u30 30) u94 94),Z3175,Z3175⟩⟩,⟨⟨(R Z722 u94 94),Z4464,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R Z1654 u94 94),Z5820,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u121 Z2516 121),(R (R (R Z6984 u30 30) u94 94) u104 104),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3341,Z7481,Z3341,Z3341⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4704,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u101 Z1901 101),Z6248,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u37 (R u21 Z2710 21) 37),(R (R Z7084 u30 30) u94 94),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨Z3619,Z7680,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R Z348 u72 72),Z3873,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1194,Z5228,Z1194,Z1194⟩,⟨(R u44 Z2233 44),(R Z6546 u98 98),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u57 Z2954 57),(R (R Z7242 u30 30) u94 94),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u68 Z596 68),(R Z4278 u84 84),(R u68 Z596 68),(R u68 Z596 68)⟩,⟨(R u91 Z1423 91),Z5574,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2392,Z6915,Z2392,Z2392⟩,⟨Z3219,(R (R Z7400 u30 30) u94 94),Z3219,Z3219⟩⟩,⟨⟨Z753,Z4528,Z753,Z753⟩,⟨Z1735,(R Z5914 u98 98),Z1735,Z1735⟩,⟨Z2568,Z7003,Z2568,Z2568⟩,⟨Z3441,(R (R Z7519 u30 30) u94 94),Z3441,Z3441⟩⟩,⟨⟨Z927,Z5065,Z927,Z927⟩,⟨(R u101 Z1940 101),(R (R Z6308 u30 30) u94 94),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R Z2777 u56 56),(R (R Z7119 u30 30) u94 94),(R Z2777 u56 56),(R Z2777 u56 56)⟩,⟨Z3666,(R (R Z7703 u30 30) u94 94),Z3666,Z3666⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32649 ok32649)
