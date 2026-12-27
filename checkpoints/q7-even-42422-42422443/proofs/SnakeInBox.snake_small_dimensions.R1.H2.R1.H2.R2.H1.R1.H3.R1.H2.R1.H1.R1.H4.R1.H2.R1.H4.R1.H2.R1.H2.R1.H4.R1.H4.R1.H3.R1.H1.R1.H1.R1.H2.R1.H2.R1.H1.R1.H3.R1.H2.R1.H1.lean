import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s24879 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 756690508633669660) (lf 57349) (lf 57349)) (node (lf 125906229436549) (lf 1135024763506229334) (lf 125906229436549) (lf 125906229436549)) (node (lf 1859779) (lf 9371810779537410097204) (lf 1859779) (lf 1859779)) (node (lf 7584194609) (lf 8191246178216592326704) (lf 7584194609) (lf 7584194609))) (node (node (lf 9740205152082650513412) (lf 954870334929666092) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 130303739076749) (lf 6346436651858344083484) (lf 130303739076749) (lf 130303739076749)) (node (lf 13893165199) (lf 1144050653250650224) (lf 13893165199) (lf 13893165199)) (lf 140204578824415)) (node (node (lf 83417800140907063963435012) (lf 1116999922857476160) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 101716973625493) (lf 1144000075715706908) (lf 101716973625493) (lf 101716973625493)) (node (lf 14698569883) (lf 108861046964236) (lf 14698569883) (lf 14698569883)) (lf 3277089)) (node (node (lf 103914386137229) (lf 864774701003046936) (lf 103914386137229) (lf 103914386137229)) (node (lf 68723570810925) (lf 9372080988917983051816) (lf 68723570810925) (lf 68723570810925)) (node (lf 15504007367) (lf 108861986488346) (lf 15504007367) (lf 15504007367)) (lf 3408231))) (node (node (node (lf 1204363) (lf 1008913529384468508) (lf 1204363) (lf 1204363)) (node (lf 15503515811) (lf 7084252369413516525592) (lf 15503515811) (lf 15503515811)) (node (lf 98531217821735768159698950) (lf 1144019866924679232) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8121131061) (lf 8781713136357328388164) (lf 8121131061) (lf 8121131061))) (node (node (lf 1269899) (lf 1026927929101942830) (lf 1269899) (lf 1269899)) (node (lf 131404458762415) (lf 9297933718055750565916) (lf 131404458762415) (lf 131404458762415)) (node (lf 14698602707) (lf 8707601867903835865096) (lf 14698602707) (lf 14698602707)) (lf 8523751489)) (node (node (lf 7822230220957683957892) (lf 139647305891912) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 104465954029718) (lf 9150359766565317345310) (lf 104465954029718) (lf 104465954029718)) (node (lf 140202699579551) (lf 130851414065166) (lf 140202699579551) (lf 140202699579551)) (lf 3375413)) (node (node (lf 122606218076303) (lf 1134992877669023772) (lf 122606218076303) (lf 122606218076303)) (node (lf 139101174472861) (lf 864785693971841068) (lf 139101174472861) (lf 139101174472861)) (node (lf 16644866216) (lf 7231970443788607258660) (lf 16644866216) (lf 16644866216)) (lf 3252619))) (node (node (node (lf 9463472261) (lf 1008893187278503966) (lf 9463472261) (lf 9463472261)) (node (lf 97318121824393) (lf 9150368770466037219352) (lf 97318121824393) (lf 97318121824393)) (node (lf 1794253) (lf 9298276011418640646208) (lf 1794253) (lf 1794253)) (lf 9298276040562678857908)) (node (node (lf 9961593105864873598986) (lf 1026927929504596020) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 62126769446959) (lf 837755300114546716) (lf 62126769446959) (lf 62126769446959)) (node (lf 16443416725) (lf 122054918258696) (lf 16443416725) (lf 16443416725)) (lf 3449251)) (node (node (lf 1253401) (lf 1144031962425442390) (lf 1253401) (lf 1253401)) (node (lf 12953526425) (lf 1144001175227334686) (lf 12953526425) (lf 12953526425)) (node (lf 15504007331) (lf 1212436) (lf 15504007331) (lf 15504007331)) (lf 3547567)) (node (node (lf 6509797401) (lf 94567664255020) (lf 6509797401) (lf 6509797401)) (node (lf 4228243487) (lf 9371909854331165917228) (lf 4228243487) (lf 4228243487)) (node (lf 13429788193594314358828) (lf 103365904662576) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 98965711314996))) (node (node (node (lf 1543626759) (lf 963862688562855976) (lf 1543626759) (lf 1543626759)) (node (lf 26941055082509) (lf 9298167903037351002136) (lf 26941055082509) (lf 26941055082509)) (node (lf 15906480325) (lf 1144050653250650184) (lf 15906480325) (lf 15906480325)) (lf 17114816731)) (node (node (lf 97316510998665) (lf 1144016569262653498) (lf 97316510998665) (lf 97316510998665)) (node (lf 106114751766697) (lf 1144000075715379228) (lf 106114751766697) (lf 106114751766697)) (node (lf 16711868569) (lf 103363488743436) (lf 16711868569) (lf 16711868569)) (lf 3244303)) (node (node (lf 6862900449933387776138) (lf 126456924340326) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 35738222026805) (lf 9150449844055423057960) (lf 35738222026805) (lf 35738222026805)) (node (lf 15906676933) (lf 6493992588950267789338) (lf 15906676933) (lf 15906676933)) (lf 3424597)) (node (node (lf 55528894308389) (lf 1008911879311720512) (lf 55528894308389) (lf 55528894308389)) (node (lf 4362543153) (lf 9298023799943902789678) (lf 4362543153) (lf 4362543153)) (node (lf 69826438291503) (lf 129755526299716) (lf 69826438291503) (lf 69826438291503)) (lf 878307490654584856)))) (node (node (node (node (lf 548871) (lf 783712106397941788) (lf 548871) (lf 548871)) (node (lf 8412526037914533249156) (lf 1117018061578109028) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 11953940559313576148996) (lf 864793390553235514) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1666398940121808978) (lf 130853695766576) (lf 1666398940121808978) (lf 1666398940121808978))) (node (node (lf 84122371432581) (lf 107213927350316) (lf 84122371432581) (lf 84122371432581)) (node (lf 1062946280693858444) (lf 8412471988117571960860) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 15101173905) (lf 5682227753418909384712) (lf 15101173905) (lf 15101173905)) (lf 140204511707326)) (node (node (lf 99516071190675) (lf 1144021520621748288) (lf 99516071190675) (lf 99516071190675)) (node (lf 134702322458773) (lf 6420223629252828135454) (lf 134702322458773) (lf 134702322458773)) (node (lf 69825498701911) (lf 122055186694156) (lf 69825498701911) (lf 69825498701911)) (lf 3375401)) (node (node (lf 846763051944411276) (lf 1143997877900525592) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 106115557187757) (lf 6862999537914772619308) (lf 106115557187757) (lf 106115557187757)) (node (lf 15503777959) (lf 129752707727386) (lf 15503777959) (lf 15503777959)) (lf 3195245))) (node (node (node (lf 1597587) (lf 85771236016156) (lf 1597587) (lf 1597587)) (node (lf 8486285992611741450374) (lf 711652308840333336) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1035941177349128326) (lf 9371900858127027437632) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7852564565) (lf 8707863110767084290118) (lf 7852564565) (lf 7852564565))) (node (node (lf 1206988891270258698) (lf 1116999921649516590) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 855780697969049742) (lf 783712101901647900) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1744981) (lf 1114120) (lf 1744981) (lf 1744981)) (lf 8389599297)) (node (node (lf 5838675991) (lf 116557561593940) (lf 5838675991) (lf 5838675991)) (node (lf 3825639449) (lf 864777994706092062) (lf 3825639449) (lf 3825639449)) (node (lf 9371954918371161129118) (lf 108861181181966) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3359031)) (node (node (lf 999886538786652302) (lf 1026907586123563038) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 139100905906333) (lf 1008900880974020652) (lf 139100905906333) (lf 139100905906333)) (node (lf 15906726115) (lf 107763145932836) (lf 15906726115) (lf 15906726115)) (lf 3449251))) (node (node (node (lf 10000375941) (lf 1144001176099864606) (lf 10000375941) (lf 10000375941)) (node (lf 97318121808009) (lf 864774696171208728) (lf 97318121808009) (lf 97318121808009)) (node (lf 1794255) (lf 1144031961552699464) (lf 1794255) (lf 1794255)) (lf 16712114361)) (node (node (lf 96217938927759) (lf 1116999922052169780) (lf 96217938927759) (lf 96217938927759)) (node (lf 62126769446953) (lf 864776895194464284) (lf 62126769446953) (lf 62126769446953)) (node (lf 1540278906820018198) (lf 78074720927756) (lf 1540278906820018198) (lf 1540278906820018198)) (lf 3178761)) (node (node (lf 10330428896601853558792) (lf 123158389456992) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 16711622809) (lf 7822194198753371848744) (lf 16711622809) (lf 16711622809)) (node (lf 59930162520101) (lf 96766955749396) (lf 59930162520101) (lf 59930162520101)) (lf 3342661)) (node (node (lf 1297089471254331416) (lf 1026915282704957484) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 12953575583) (lf 9371972904725949218860) (lf 12953575583) (lf 12953575583)) (node (lf 139104127590605) (lf 122057602613296) (lf 139104127590605) (lf 139104127590605)) (lf 116561319952468))) (node (node (node (lf 11208302727) (lf 107213658914856) (lf 11208302727) (lf 11208302727)) (node (lf 59926672416781) (lf 9298275989428408090648) (lf 59926672416781) (lf 59926672416781)) (node (lf 6375989319) (lf 1144030862041284692) (lf 6375989319) (lf 6375989319)) (lf 9372081034554964132026)) (node (node (lf 792713258540826760) (lf 954868683447631936) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 864788446912544936) (lf 8265105201110486532124) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 16711950489) (lf 122055186694156) (lf 16711950489) (lf 16711950489)) (lf 3178773)) (node (node (lf 8043618172539877081226) (lf 136352529055856) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 33539064504365) (lf 92366493515816) (lf 33539064504365) (lf 33539064504365)) (node (lf 15369543845) (lf 1261594) (lf 15369543845) (lf 15369543845)) (lf 3473751)) (node (node (lf 88255274414894044026257412) (lf 1144019868133081152) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 869299194305118384) (lf 8412724199592309817390) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 140203773485287) (lf 129755660517446) (lf 140203773485287) (lf 140203773485287)) (lf 963853892469833752)))) (node (node (node (node (lf 1138821) (lf 878304192388087836) (lf 1138821) (lf 1138821)) (node (lf 3154452519) (lf 136349106503792) (lf 3154452519) (lf 3154452519)) (node (lf 1026932878448541828) (lf 1144016568389795898) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 2056419) (lf 108864268189756) (lf 2056419) (lf 2056419))) (node (node (lf 756688309476966532) (lf 1135014320024813612) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1433647) (lf 6420241642551826022428) (lf 1433647) (lf 1433647)) (node (lf 123159128408208) (lf 78074452492296) (lf 123159128408208) (lf 123159128408208)) (lf 8523849849)) (node (node (lf 117110136316053) (lf 123158389325896) (lf 117110136316053) (lf 117110136316053)) (node (lf 1098979476296204436) (lf 6420241643651337650206) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 69825364418591) (lf 81373390077966) (lf 69825364418591) (lf 69825364418591)) (lf 3506473)) (node (node (lf 6375596059) (lf 783712106733486108) (lf 6375596059) (lf 6375596059)) (node (lf 103916399599773) (lf 9371756731943835041836) (lf 103916399599773) (lf 103916399599773)) (node (lf 16711999717) (lf 103365099356196) (lf 16711999717) (lf 16711999717)) (lf 3309935))) (node (node (node (lf 1409359877) (lf 1134992877333479452) (lf 1409359877) (lf 1409359877)) (node (lf 31339370061833) (lf 9371702677753190219800) (lf 31339370061833) (lf 31339370061833)) (node (lf 180324806475784) (lf 9298167925027583557696) (lf 180324806475784) (lf 180324806475784)) (node (lf 16712114405) (lf 130856782774366) (lf 16712114405) (lf 16712114405))) (node (node (lf 7526974222789667537028) (lf 98965375221812) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8781505959783715618958) (lf 783712104586002460) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1531287650685304852) (lf 96766150443016) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 8121098337)) (node (node (lf 10268893319) (lf 1135023667417153620) (lf 10268893319) (lf 10268893319)) (node (lf 3825541145) (lf 1008893184392626206) (lf 3825541145) (lf 3825541145)) (node (lf 794719) (lf 8781343814799604269076) (lf 794719) (lf 794719)) (lf 3506487)) (node (node (lf 8191210140077751713934) (lf 864783497096069160) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 9298023808194401632412) (lf 7896161321232462676012) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1941613) (lf 8707755005684329529380) (lf 1941613) (lf 1941613)) (lf 3187075))) (node (node (node (lf 13221666949) (lf 878300894658461736) (lf 13221666949) (lf 13221666949)) (node (lf 11342749833) (lf 9150449835259330035736) (lf 11342749833) (lf 11342749833)) (node (lf 1925315) (lf 1144037459110920264) (lf 1925315) (lf 1925315)) (lf 8389615675)) (node (node (lf 7600842263877932630150) (lf 1144021519816441908) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11216124835161333678120) (lf 8412580074508629049372) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 14967038103) (lf 8707529812508821061644) (lf 14967038103) (lf 14967038103)) (lf 3178765)) (node (node (lf 10268876937) (lf 1144037459983581280) (lf 10268876937) (lf 10268876937)) (node (lf 1414197357230645274) (lf 9297933724652820332584) (lf 1414197357230645274) (lf 1414197357230645274)) (node (lf 13134604253569890156580) (lf 108861583835156) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3408201)) (node (node (lf 1335331) (lf 1144008873016803372) (lf 1335331) (lf 1335331)) (node (lf 17114325179) (lf 1144008871808729132) (lf 17114325179) (lf 17114325179)) (node (lf 1135037413930598572) (lf 108864268189756) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 13087408240))) (node (node (node (lf 13355835527) (lf 1135014319756378152) (lf 13355835527) (lf 13355835527)) (node (lf 103915728511141) (lf 7084261378811794538524) (lf 103915728511141) (lf 103915728511141)) (node (lf 6375989263) (lf 1117015860944175200) (lf 6375989263) (lf 6375989263)) (lf 139105067180221)) (node (node (lf 14161191059) (lf 1008911878976176192) (lf 14161191059) (lf 14161191059)) (node (lf 864788446778294416) (lf 1008892085954936860) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 136353804877976) (lf 96766418878476) (lf 136353804877976) (lf 136353804877976)) (lf 3375385)) (node (node (lf 4093878299) (lf 139651063988336) (lf 4093878299) (lf 4093878299)) (node (lf 68723570860077) (lf 9150593959243499175976) (lf 68723570860077) (lf 68723570860077)) (node (lf 134705543946405) (lf 7305703371390492999706) (lf 134705543946405) (lf 134705543946405)) (lf 3277151)) (node (node (lf 125905692565667) (lf 136349106503752) (lf 125905692565667) (lf 125905692565667)) (node (lf 106115624272048) (lf 9372080992216517935150) (lf 106115624272048) (lf 106115624272048)) (node (lf 1144045712696983758) (lf 1949806) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 107212585173016)))) (node (node (node (node (lf 1138823) (lf 954848892238331932) (lf 1138823) (lf 1138823)) (node (lf 11745435815) (lf 1144050654458658936) (lf 11745435815) (lf 11745435815)) (node (lf 56630687899719) (lf 1035933474257174592) (lf 56630687899719) (lf 56630687899719)) (node (lf 2007157) (lf 122058944790596) (lf 2007157) (lf 2007157))) (node (node (lf 122891) (lf 95666840338478) (lf 122891) (lf 122891)) (node (lf 91277957943850287122137102) (lf 774704902646890524) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 6107619411) (lf 8191047997842755108872) (lf 6107619411) (lf 6107619411)) (lf 8523817073)) (node (node (lf 6641530511650192507012) (lf 13087146056) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1515671) (lf 7822194193255813709854) (lf 1515671) (lf 1515671)) (node (lf 140202833862871) (lf 103363622961166) (lf 140202833862871) (lf 140202833862871)) (lf 3178801)) (node (node (lf 52228882915343) (lf 1008892088102420508) (lf 52228882915343) (lf 52228882915343)) (node (lf 106115557138589) (lf 9150422824656682041388) (lf 106115557138589) (lf 106115557138589)) (node (lf 16644882660) (lf 129753378816036) (lf 16644882660) (lf 16644882660)) (lf 3359091))) (node (node (node (lf 2483134469) (lf 756691608145297438) (lf 2483134469) (lf 2483134469)) (node (lf 10920724719606218145800) (lf 7822194189957278826520) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 876635) (lf 9371972915721065496640) (lf 876635) (lf 876635)) (lf 16980549813)) (node (node (lf 1171471) (lf 963869285632622644) (lf 1171471) (lf 1171471)) (node (lf 35737416622125) (lf 6862999529118679597084) (lf 35737416622125) (lf 35737416622125)) (node (lf 14295916741) (lf 8191237149027105013768) (lf 14295916741) (lf 14295916741)) (lf 14167666970339222224960)) (node (node (lf 10671546503) (lf 117657073221718) (lf 10671546503) (lf 10671546503)) (node (lf 12416622761) (lf 9150611968144450551838) (lf 12416622761) (lf 12416622761)) (node (lf 106993846205060452603936802) (lf 96766955749396) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (lf 3440955)) (node (node (lf 4362330137) (lf 1134999474738790440) (lf 4362330137) (lf 4362330137)) (node (lf 8523358271) (lf 9371900847131911159852) (lf 8523358271) (lf 8523358271)) (node (lf 68726792429613) (lf 130852890460196) (lf 68726792429613) (lf 68726792429613)) (lf 3383707))) (node (node (node (lf 1006706695) (lf 92368305455144) (lf 1006706695) (lf 1006706695)) (node (lf 12416524425) (lf 83570400493592) (lf 12416524425) (lf 12416524425)) (node (lf 8634058124478226382986) (lf 136347495825480) (lf 8634058124478226382986) (lf 8634058124478226382986)) (lf 16980599019)) (node (node (lf 9731956877) (lf 102263910432826) (lf 9731956877) (lf 9731956877)) (node (lf 97318524526737) (lf 9298023790048298139676) (lf 97318524526737) (lf 97318524526737)) (node (lf 16711868629) (lf 90169349013516) (lf 16711868629) (lf 16711868629)) (lf 3293453)) (node (node (lf 1269787) (lf 1117018065000661092) (lf 1269787) (lf 1269787)) (node (lf 137451705696443) (lf 7822284270745919422504) (lf 137451705696443) (lf 137451705696443)) (node (lf 130307497681093) (lf 122055723565076) (lf 130307497681093) (lf 130307497681093)) (lf 3195211)) (node (node (lf 124255955353763) (lf 98965710766132) (lf 124255955353763) (lf 124255955353763)) (node (lf 1581121) (lf 864786790799114286) (lf 1581121) (lf 1581121)) (node (lf 1957999) (lf 130854501072956) (lf 1957999) (lf 1957999)) (lf 756688309610414104))) (node (node (node (lf 1122313) (lf 837764098019508268) (lf 1122313) (lf 1122313)) (node (lf 130304812916909) (lf 8412426952121298173980) (lf 130304812916909) (lf 130304812916909)) (node (lf 1958095) (lf 9372063005305799114848) (lf 1958095) (lf 1958095)) (lf 139105000063164)) (node (node (lf 29139004497941) (lf 1035935129564659776) (lf 29139004497941) (lf 29139004497941)) (node (lf 11363716799950966136852) (lf 1026906484464451612) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 6376087579) (lf 107761535320076) (lf 6376087579) (lf 6376087579)) (lf 3195163)) (node (node (lf 33537050976269) (lf 1144050657881211000) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723839311925) (lf 1134999473396514856) (lf 68723839311925) (lf 68723839311925)) (node (lf 1612349146651181094) (lf 103364428267546) (lf 1612349146651181094) (lf 1612349146651181094)) (lf 3375461)) (node (node (lf 125906229469349) (lf 1026937272937513044) (lf 125906229469349) (lf 125906229469349)) (node (lf 811075) (lf 7822284277342989189172) (lf 811075) (lf 811075)) (node (lf 1144045712428351662) (lf 8707709976285125509168) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 1135014318682636312))))) (node (node (node (node (node (lf 286725) (lf 878294296783290396) (lf 286725) (lf 286725)) (node (lf 6641602578041397330052) (lf 1026943870007279712) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1613893) (lf 98963563282484) (lf 1613893) (lf 1613893)) (node (lf 1657386792662171696) (lf 8781541988576371720240) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 9740205152083657170950) (lf 1008900883859898412) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 130304812884109) (lf 6420223628153316507676) (lf 130304812884109) (lf 130304812884109)) (node (lf 16040845519) (lf 1144052852273938544) (lf 16040845519) (lf 16040845519)) (lf 140204578824383)) (node (node (lf 83418980732527781374738436) (lf 1135012668542779456) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 103915996881045) (lf 9298275991627431346204) (lf 103915996881045) (lf 103915996881045)) (node (lf 16846119067) (lf 8191246158425383026700) (lf 16846119067) (lf 16846119067)) (lf 3195173)) (node (node (lf 846763051944411276) (lf 83572548304920) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 68723570745373) (lf 7084333445201925619756) (lf 68723570745373) (lf 68723570745373)) (node (lf 15504007335) (lf 8191246166121964421146) (lf 15504007335) (lf 15504007335)) (lf 3457383))) (node (node (node (lf 1335435) (lf 1026906486276390940) (lf 1335435) (lf 1335435)) (node (lf 11745419399) (lf 8264843990133075312664) (lf 11745419399) (lf 11745419399)) (node (lf 127008023044231) (lf 954868681635692608) (lf 127008023044231) (lf 127008023044231)) (node (lf 8389566565) (lf 122059079008326) (lf 8389566565) (lf 8389566565))) (node (node (lf 1155085) (lf 95666840666158) (lf 1155085) (lf 1155085)) (node (lf 131403519221903) (lf 9371720694350722990108) (lf 131403519221903) (lf 131403519221903)) (node (lf 14430134419) (lf 103363220307976) (lf 14430134419) (lf 14430134419)) (lf 8523620417)) (node (node (lf 7822230220957885309060) (lf 139651063988296) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1515577) (lf 9371720695450234617886) (lf 1515577) (lf 1515577)) (node (lf 9371954918371161194702) (lf 103363622961166) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3391797)) (node (node (lf 122606218043535) (lf 1144000076923781148) (lf 122606218043535) (lf 122606218043535)) (node (lf 103915996946589) (lf 9150449846254446313516) (lf 103915996946589) (lf 103915996946589)) (node (lf 1925227) (lf 7305757420083579682852) (lf 1925227) (lf 1925227)) (lf 3375481))) (node (node (node (lf 10000343173) (lf 86870747643934) (lf 10000343173) (lf 10000343173)) (node (lf 11879653543) (lf 9297942723055982067736) (lf 11879653543) (lf 11879653543)) (node (lf 1925325) (lf 9372062987713613070400) (lf 1925325) (lf 1925325)) (lf 2039929)) (node (node (lf 81605370723245044522893318) (lf 1035926879670681652) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 35737416605737) (lf 9150422815860589019164) (lf 35737416605737) (lf 35737416605737)) (node (lf 1098995421161226388) (lf 129751499767816) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3482023)) (node (node (lf 1677910025) (lf 1144031966183538774) (lf 1677910025) (lf 1677910025)) (node (lf 16711688377) (lf 6420241649148895789096) (lf 16711688377) (lf 16711688377)) (node (lf 8634112179769926238370) (lf 122055723565076) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3178821)) (node (node (lf 6510092317) (lf 954857688666898476) (lf 6510092317) (lf 6510092317)) (node (lf 8523341855) (lf 1008900882047959084) (lf 8523341855) (lf 8523341855)) (node (lf 139104127639781) (lf 107763951239216) (lf 139104127639781) (lf 139104127639781)) (lf 102264246198330))) (node (node (node (lf 4764852231) (lf 1008898684836642856) (lf 4764852231) (lf 4764852231)) (node (lf 59926672416805) (lf 1116976278525575192) (lf 59926672416805) (lf 59926672416805)) (node (lf 13758931085) (lf 1144052852273938504) (lf 13758931085) (lf 13758931085)) (lf 17114816699)) (node (node (lf 9731940489) (lf 1144021520219095098) (lf 9731940489) (lf 9731940489)) (node (lf 97318390276241) (lf 954848890426392604) (lf 97318390276241) (lf 97318390276241)) (node (lf 16711950549) (lf 107761535320076) (lf 16711950549) (lf 16711950549)) (lf 3260687)) (node (node (lf 8043492070650799079562) (lf 1135033563021803622) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 35738222026797) (lf 9298023796645367906344) (lf 35738222026797) (lf 35738222026797)) (node (lf 15906676901) (lf 90170288537626) (lf 15906676901) (lf 15906676901)) (lf 3490133)) (node (node (lf 55528894341157) (lf 105562780860480) (lf 55528894341157) (lf 55528894341157)) (node (lf 532529) (lf 1008901980485648430) (lf 532529) (lf 532529)) (node (lf 110620845065368920025317422) (lf 130855037943876) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 83572212432920)))) (node (node (node (node (lf 286739) (lf 810733704162213916) (lf 286739) (lf 286739)) (node (lf 8412526040113556504708) (lf 1135032460087623780) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 11953940565910645915652) (lf 9150449853951027707962) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 2056437) (lf 8781650074967428808752) (lf 2056437) (lf 2056437))) (node (node (lf 92919001391241) (lf 1116987274916986924) (lf 92919001391241) (lf 92919001391241)) (node (lf 1062952877965025420) (lf 756690506821730332) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 15034073292) (lf 76974940848136) (lf 15034073292) (lf 15034073292)) (lf 140204511576254)) (node (node (lf 86321931657349) (lf 116557561364552) (lf 86321931657349) (lf 86321931657349)) (node (lf 846777897163456660) (lf 7084306415907579953182) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 53332690001951) (lf 129751768203276) (lf 53332690001951) (lf 53332690001951)) (lf 3408169)) (node (node (lf 103364630315148) (lf 711654512695427100) (lf 103364630315148) (lf 103364630315148)) (node (lf 139101174472891) (lf 7084360466799689891884) (lf 139101174472891) (lf 139101174472891)) (node (lf 131407143526599) (lf 130852219371546) (lf 131407143526599) (lf 131407143526599)) (lf 3309933))) (node (node (node (lf 1597603) (lf 107212853608476) (lf 1597603) (lf 1597603)) (node (lf 1384489) (lf 8264852997332330070040) (lf 1384489) (lf 1384489)) (node (lf 1035945575395639430) (lf 963875880890449984) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7852564533) (lf 8781650087062056714310) (lf 7852564533) (lf 7852564533))) (node (node (lf 9887652997285959254020) (lf 1135002772938129454) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1071961176731410598) (lf 7822203199355556839452) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 46734814781461) (lf 122054918258696) (lf 46734814781461) (lf 46734814781461)) (lf 8389533793)) (node (node (lf 5838725143) (lf 116561319690324) (lf 5838725143) (lf 5838725143)) (node (lf 8120639541) (lf 8265006123018195828766) (lf 8120639541) (lf 8120639541)) (node (lf 9371954918370892693662) (lf 122055320911886) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3408183)) (node (node (lf 999903581552459926) (lf 86871083188254) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 7084401006900703232156) (lf 94565516771372) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 16846266603) (lf 8191237164420267802660) (lf 16846266603) (lf 16846266603)) (lf 3473785))) (node (node (node (lf 11074117765) (lf 878296496611885096) (lf 11074117765) (lf 11074117765)) (node (lf 11879653541) (lf 7822284261949826400280) (lf 11879653541) (lf 11879653541)) (node (lf 1925327) (lf 123152819290184) (lf 1925327) (lf 1925327)) (lf 2039993)) (node (node (lf 113810124972175) (lf 1135006071473012788) (lf 113810124972175) (lf 113810124972175)) (node (lf 11215908654132681343016) (lf 7822284264148849655836) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14967038163) (lf 6051198665889813790732) (lf 14967038163) (lf 14967038163)) (lf 3211529)) (node (node (lf 10268893333) (lf 1117015865977405536) (lf 10268893333) (lf 10268893333)) (node (lf 9150449853405299277976) (lf 8264916056523206393896) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 64328745918533) (lf 103364025614356) (lf 64328745918533) (lf 64328745918533)) (lf 3162439)) (node (node (lf 1297089473536049180) (lf 94567664582700) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 17114341567) (lf 9298194935630231552044) (lf 17114341567) (lf 17114341567)) (node (lf 139104127590573) (lf 129754184122416) (lf 139104127590573) (lf 139104127590573)) (lf 123154967126112))) (node (node (node (lf 13355786375) (lf 1116985075893731368) (lf 13355786375) (lf 13355786375)) (node (lf 33538124849165) (lf 9372062965723380514840) (lf 33538124849165) (lf 33538124849165)) (node (lf 7449731143) (lf 9372081013107238862932) (lf 7449731143) (lf 7449731143)) (lf 2072701)) (node (node (lf 1812111379) (lf 954870336271843392) (lf 1812111379) (lf 1812111379)) (node (lf 797232803100295312) (lf 963856089681149980) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 136354475983060) (lf 129751768203276) (lf 136354475983060) (lf 136354475983060)) (lf 3195157)) (node (node (lf 1286173) (lf 138547794247792) (lf 1286173) (lf 1286173)) (node (lf 33539064504349) (lf 1144006672785145896) (lf 33539064504349) (lf 33539064504349)) (node (lf 134706081079493) (lf 122056126218266) (lf 134706081079493) (lf 134706081079493)) (lf 3490135)) (node (node (lf 88255274414894044227608580) (lf 123154966773832) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 869299194305118384) (lf 1008901981559586862) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 140203773485231) (lf 130855172161606) (lf 140203773485231) (lf 140203773485231)) (lf 1026904287253135384)))) (node (node (node (node (lf 1204357) (lf 864776899690758172) (lf 1204357) (lf 1204357)) (node (lf 6912548903) (lf 138548129792112) (lf 6912548903) (lf 6912548903)) (node (lf 1026937276495052932) (lf 1116994970223247418) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 2056403) (lf 129754989428796) (lf 2056403) (lf 2056403))) (node (node (lf 756688309946753158) (lf 1144008872681259052) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 61026184060943) (lf 6641602571436743295004) (lf 61026184060943) (lf 61026184060943)) (node (lf 15034073232) (lf 5682263782215928414216) (lf 15034073232) (lf 15034073232)) (lf 8523849841)) (node (node (lf 117108525670533) (lf 125357412614216) (lf 117108525670533) (lf 117108525670533)) (node (lf 1396149973103722518) (lf 6641602572536254922782) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 105785658228184424664121374) (lf 81373390077966) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3359023)) (node (node (lf 2080563215) (lf 864776900026302492) (lf 2080563215) (lf 2080563215)) (node (lf 139100906021037) (lf 7084387488397454164012) (lf 139100906021037) (lf 139100906021037)) (node (lf 15504023721) (lf 108862657576996) (lf 15504023721) (lf 15504023721)) (lf 3342703))) (node (node (node (lf 2483101701) (lf 1135014318951071772) (lf 2483101701) (lf 2483101701)) (node (lf 10920724719606218145828) (lf 6641602569237720039448) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 180324806459400) (lf 9371954901322555981888) (lf 180324806459400) (lf 180324806459400)) (node (lf 16712114357) (lf 130857722298476) (lf 16712114357) (lf 16712114357))) (node (node (lf 7527046280383705464964) (lf 107214463893556) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1071961176664227982) (lf 9150368772665060474908) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12544308434414017740820) (lf 7305757404690416893960) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 8121098305)) (node (node (lf 14429659287) (lf 1144030862913814612) (lf 14429659287) (lf 14429659287)) (node (lf 8120639529) (lf 86868935376926) (lf 8120639529) (lf 8120639529)) (node (lf 1843423) (lf 90169885884436) (lf 1843423) (lf 1843423)) (lf 3522871)) (node (node (lf 2080612377) (lf 92368640999464) (lf 2080612377) (lf 2080612377)) (node (lf 1564735) (lf 8412670155297269645356) (lf 1564735) (lf 1564735)) (node (lf 68727060930661) (lf 8781541981979301953572) (lf 68727060930661) (lf 68727060930661)) (lf 3219847))) (node (node (node (lf 13221798021) (lf 837761898996252712) (lf 13221798021) (lf 13221798021)) (node (lf 101716705222793) (lf 9298023787849274884120) (lf 101716705222793) (lf 101716705222793)) (node (lf 1925339) (lf 1144039658134208584) (lf 1925339) (lf 1925339)) (lf 8523833435)) (node (node (lf 7600842271574581174410) (lf 878307492936286266) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 11216124835161333661736) (lf 8486367050803601473564) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 14430036119) (lf 84671790792716) (lf 14430036119) (lf 14430036119)) (lf 3195149)) (node (node (lf 12416393365) (lf 1144037463741677664) (lf 12416393365) (lf 12416393365)) (node (lf 105016045559963) (lf 9371720700947792756776) (lf 105016045559963) (lf 105016045559963)) (node (lf 15906676963) (lf 8191246162823429537812) (lf 15906676963) (lf 15906676963)) (lf 3457353)) (node (node (lf 6644080675) (lf 864786795630952494) (lf 6644080675) (lf 6644080675)) (node (lf 12819226783) (lf 9298276000423524368428) (lf 12819226783) (lf 12819226783)) (node (lf 1067481769849749676) (lf 1540156) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 136352529252472))) (node (node (node (lf 13355901063) (lf 1144006673658003496) (lf 13355901063) (lf 13355901063)) (node (lf 97318390243469) (lf 711654507863588892) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449731087) (lf 1135030259722092640) (lf 7449731087) (lf 7449731087)) (lf 139104664527037)) (node (node (lf 14161240211) (lf 1008913531800387648) (lf 14161240211) (lf 14161240211)) (node (lf 1482805) (lf 9150593952646429409308) (lf 1482805) (lf 1482805)) (node (lf 136354475983000) (lf 8707655913298387664908) (lf 136354475983000) (lf 136354475983000)) (lf 3473689)) (node (node (lf 1946329101) (lf 1135043454868357240) (lf 1946329101) (lf 1946329101)) (node (lf 68723570860061) (lf 9298167911833444024360) (lf 68723570860061) (lf 68723570860061)) (node (lf 9003074083391570215076) (lf 96767358402586) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3318163)) (node (node (lf 125906229436579) (lf 138548129792072) (lf 125906229436579) (lf 125906229436579)) (node (lf 106115490054320) (lf 7084387492795500675124) (lf 106115490054320) (lf 106115490054320)) (node (lf 1144045712696983726) (lf 129757271130206) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 1116976279800709144)))) (node (node (node (node (lf 1204359) (lf 954870333855924252) (lf 1204359) (lf 1204359)) (node (lf 11342766215) (lf 1144052853481914492) (lf 11342766215) (lf 11342766215)) (node (lf 98530627489893313900199942) (lf 105560633049152) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8389599349) (lf 129755526299716) (lf 8389599349) (lf 8389599349))) (node (node (lf 221195) (lf 107214061240366) (lf 221195) (lf 221195)) (node (lf 97318524477583) (lf 8264916049926136627228) (lf 97318524477583) (lf 97318524477583)) (node (lf 14430150867) (lf 90169080578056) (lf 14430150867) (lf 14430150867)) (lf 8523817057)) (node (node (lf 7822122132367603810436) (lf 136348770959432) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1564839) (lf 7895981169550786134046) (lf 1564839) (lf 1564839)) (node (lf 140202833862863) (lf 108861181181966) (lf 140202833862863) (lf 140202833862863)) (lf 3211569)) (node (node (lf 87421577519247) (lf 1026906486611935260) (lf 87421577519247) (lf 87421577519247)) (node (lf 139101174472885) (lf 9297996777246626889772) (lf 139101174472885) (lf 139101174472885)) (node (lf 15436906664) (lf 130852890460196) (lf 15436906664) (lf 15436906664)) (lf 3391859))) (node (node (node (lf 4630618117) (lf 810734803673841694) (lf 4630618117) (lf 4630618117)) (node (lf 10920724719606218129416) (lf 774702706307989528) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 12175328519692063621130) (lf 1116998268758130752) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 16443547861)) (node (node (lf 9961448981879698046982) (lf 1008905281906409524) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 62125695688749) (lf 7084360458003596869660) (lf 62125695688749) (lf 62125695688749)) (node (lf 14295916693) (lf 108860778528776) (lf 14295916693) (lf 14295916693)) (lf 3195139)) (node (node (lf 14429708439) (lf 117660831318102) (lf 14429708439) (lf 14429708439)) (node (lf 12416622745) (lf 9298185920734395400222) (lf 12416622745) (lf 12416622745)) (node (lf 15504023779) (lf 103364025614356) (lf 15504023779) (lf 15504023779)) (lf 3522875)) (node (node (lf 6509813785) (lf 1144006673993547816) (lf 6509813785) (lf 6509813785)) (node (lf 4228341807) (lf 8265105209906579554348) (lf 4228341807) (lf 4228341807)) (node (lf 13429734148749317144620) (lf 8707863092075386617892) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3309953))) (node (node (node (lf 1543577607) (lf 107213658587176) (lf 1543577607) (lf 1543577607)) (node (lf 6789194545579406164104) (lf 1143997876692123672) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1679557) (lf 138546787516488) (lf 1679557) (lf 1679557)) (lf 16980599003)) (node (node (lf 97316511015049) (lf 107214866874426) (lf 97316511015049) (lf 97316511015049)) (node (lf 106114751783081) (lf 9371810766343270563868) (lf 106114751783081) (lf 106114751783081)) (node (lf 14430150809) (lf 8191093036038052151308) (lf 14430150809) (lf 14430150809)) (lf 3326221)) (node (node (lf 32437673631771) (lf 1135032463510175844) (lf 32437673631771) (lf 32437673631771)) (node (lf 137451571470490) (lf 8265006128515753967656) (lf 137451571470490) (lf 137451571470490)) (node (lf 130307497681061) (lf 129752305074196) (lf 130307497681061) (lf 130307497681061)) (lf 3342667)) (node (node (lf 1351717) (lf 1135006071808557108) (lf 1351717) (lf 1351717)) (node (lf 4362592305) (lf 7822284274044454305838) (lf 4362592305) (lf 4362592305)) (node (lf 69826572574823) (lf 108864805060676) (lf 69826572574823) (lf 69826572574823)) (lf 783709907374686232))) (node (node (node (lf 40134926082057) (lf 864785695783780396) (lf 40134926082057) (lf 40134926082057)) (node (lf 130304007577741) (lf 711654510547943452) (lf 130304007577741) (lf 130304007577741)) (node (lf 1695887) (lf 9372081019704308629600) (lf 1695887) (lf 1695887)) (lf 139104597409980)) (node (node (lf 46731190542357) (lf 105562445316160) (lf 46731190542357) (lf 46731190542357)) (node (lf 11363716797751741415444) (lf 9298185919634883772444) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 14967070931) (lf 8191237151226128269324) (lf 14967070931) (lf 14967070931)) (lf 3244315)) (node (node (lf 86322065875085) (lf 1144052853146370172) (lf 86322065875085) (lf 86322065875085)) (node (lf 35738221912093) (lf 1144006672785473576) (lf 35738221912093) (lf 35738221912093)) (node (lf 1612345298024710182) (lf 107762474844186) (lf 1612345298024710182) (lf 1612345298024710182)) (lf 3391845)) (node (node (lf 99517413499013) (lf 1135023663994601556) (lf 99517413499013) (lf 99517413499013)) (node (lf 1614019) (lf 864790092018352180) (lf 1614019) (lf 1614019)) (node (lf 7584211053) (lf 7305793455477668479024) (lf 7584211053) (lf 7584211053)) (lf 1143997877564981272))))) (node (node (node (node (node (lf 155655) (lf 774704907143184412) (lf 155655) (lf 155655)) (node (lf 8412526040113757855906) (lf 1135030261064368224) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 55531042054213) (lf 1144013269854912564) (lf 55531042054213) (lf 55531042054213)) (node (lf 958547) (lf 122057602613296) (lf 958547) (lf 958547))) (node (node (lf 9740205152083657170948) (lf 1026927928967725100) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 846773498580074636) (lf 7084306414808068325404) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14966972559) (lf 9372081032898448162936) (lf 14966972559) (lf 14966972559)) (lf 140203773386943)) (node (node (lf 83418980840616371656237060) (lf 1135014321366990912) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 134702859460773) (lf 9372062967922403770396) (lf 134702859460773) (lf 134702859460773)) (node (lf 1126021967331868826) (lf 8707754992490189996044) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3227941)) (node (node (lf 86321998758028) (lf 1116976280136253464) (lf 86321998758028) (lf 86321998758028)) (node (lf 95509714830349899516968988) (lf 783720900679024684) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 16040911047) (lf 8781541976481743814682) (lf 16040911047) (lf 16040911047)) (lf 3539303))) (node (node (node (lf 1597579) (lf 1026927927893983260) (lf 1597579) (lf 1597579)) (node (lf 15503581351) (lf 702645112269930520) (lf 15503581351) (lf 15503581351)) (node (lf 1035945575865442498) (lf 9150539929242110165056) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 8389566549) (lf 129755660517446) (lf 8389566549) (lf 8389566549))) (node (node (lf 1206980094170578948) (lf 107214061568046) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 131403384938639) (lf 6862972507520915324956) (lf 131403384938639) (lf 131403384938639)) (node (lf 14698569875) (lf 107761266884616) (lf 14698569875) (lf 14698569875)) (lf 8389599345)) (node (node (lf 1237015) (lf 963886877818667092) (lf 1237015) (lf 1237015)) (node (lf 4362543157) (lf 7084333437505344225310) (lf 4362543157) (lf 4362543157)) (node (lf 8265145767599913156766) (lf 8781496933888400261134) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3473717)) (node (node (lf 122608365592719) (lf 783713206245113886) (lf 122608365592719) (lf 122608365592719)) (node (lf 139100905971885) (lf 9298023798844391161900) (lf 139100905971885) (lf 139100905971885)) (node (lf 7449976939) (lf 103365099356196) (lf 7449976939) (lf 7449976939)) (lf 3408249))) (node (node (node (lf 11074084997) (lf 1134993976845107230) (lf 11074084997) (lf 11074084997)) (node (lf 11342766217) (lf 9371729699350954491928) (lf 11342766217) (lf 11342766217)) (node (lf 1679499) (lf 9372081002112122585152) (lf 1679499) (lf 1679499)) (lf 206716307144760)) (node (node (lf 87420906365063) (lf 98965375549492) (lf 87420906365063) (lf 87420906365063)) (node (lf 62125695672361) (lf 9297996768450533867548) (lf 62125695672361) (lf 62125695672361)) (node (lf 1761367) (lf 130851011411976) (lf 1761367) (lf 1761367)) (lf 3514795)) (node (node (lf 1677893641) (lf 1026943873429831776) (lf 1677893641) (lf 1677893641)) (node (lf 12416524441) (lf 7084324435803647606824) (lf 12416524441) (lf 12416524441)) (node (lf 1876069) (lf 129752305074196) (lf 1876069) (lf 1876069)) (lf 3195205)) (node (node (lf 6510092313) (lf 963864887921655852) (lf 6510092313) (lf 6510092313)) (node (lf 12953575611) (lf 9150593961442522431532) (lf 12953575611) (lf 12953575611)) (node (lf 130307900350637) (lf 108863462883376) (lf 130307900350637) (lf 130307900350637)) (lf 9664815176))) (node (node (node (lf 9597689991) (lf 1026927928699289640) (lf 9597689991) (lf 9597689991)) (node (lf 33538393350157) (lf 1134990677303492632) (lf 33538393350157) (lf 33538393350157)) (node (lf 15906480269) (lf 9298167936022699835476) (lf 15906480269) (lf 15906480269)) (lf 16846250171)) (node (node (lf 11879456909) (lf 105562444988480) (lf 11879456909) (lf 11879456909)) (node (lf 106114751766673) (lf 9150539909450900865052) (lf 106114751766673) (lf 106114751766673)) (node (lf 15101239449) (lf 108861046964236) (lf 15101239449) (lf 15101239449)) (lf 3293455)) (node (node (lf 8043618172539944263818) (lf 1144040762276560998) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 35738222026781) (lf 9371810772940340330536) (lf 35738222026781) (lf 35738222026781)) (node (lf 16443547845) (lf 96767358402586) (lf 16443547845) (lf 16443547845)) (lf 3359063)) (node (node (lf 88255274414894044227608610) (lf 1116998270368809024) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 106115691421873) (lf 95665028399150) (lf 106115691421873) (lf 106115691421873)) (node (lf 110621361578709332567638062) (lf 1622086) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 107212584845336)))) (node (node (node (node (lf 77978150488493595035746308) (lf 878300893853155356) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8412526040113757855876) (lf 1144039659342381156) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1026937276964839618) (lf 9298023806540972556346) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 2007267) (lf 7305793462074738245692) (lf 2007267) (lf 2007267))) (node (node (lf 684626317392527492) (lf 1116999921515298860) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1062952877763625100) (lf 9297915703657241051164) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 123159128408208) (lf 7231754255613330292744) (lf 123159128408208) (lf 123159128408208)) (lf 140203706269886)) (node (node (lf 99516339658901) (lf 116561319460936) (lf 99516339658901) (lf 99516339658901)) (node (lf 1098981675520925860) (lf 756691603649003550) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 69825498701855) (lf 130851279847436) (lf 69825498701855) (lf 69825498701855)) (lf 3424553)) (node (node (lf 1302559) (lf 756690508969213980) (lf 1302559) (lf 1302559)) (node (lf 103916399665325) (lf 9150395803058917769260) (lf 103916399665325) (lf 103916399665325)) (node (lf 131407143297191) (lf 8781650062872800903194) (lf 131407143297191) (lf 131407143297191)) (lf 3342701))) (node (node (node (lf 7158066364012550996100) (lf 1116978478823964700) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26940786663433) (lf 6346436649659320827928) (lf 26940786663433) (lf 26940786663433)) (node (lf 40136939708425) (lf 1008911877164236864) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852433461) (lf 8781713137456840015942) (lf 7852433461) (lf 7852433461))) (node (node (lf 95118293082253) (lf 1135014320159031342) (lf 95118293082253) (lf 95118293082253)) (node (lf 1071953480082833550) (lf 7895990175650529263644) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 64327135043605) (lf 129751499767816) (lf 64327135043605) (lf 64327135043605)) (lf 8389533761)) (node (node (lf 10268893331) (lf 1117009268907638868) (lf 10268893331) (lf 10268893331)) (node (lf 4362543145) (lf 864777997390446622) (lf 4362543145) (lf 4362543145)) (node (lf 9371950412022486253726) (lf 84672327663636) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3424567)) (node (node (lf 999903581552459918) (lf 1134993977180651550) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 9298023808194401697964) (lf 1135001672419442732) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 16040943843) (lf 108862657576996) (lf 16040943843) (lf 16040943843)) (lf 3506553))) (node (node (node (lf 13221601413) (lf 783718703467708456) (lf 13221601413) (lf 13221601413)) (node (lf 101716168319113) (lf 8265006119719660945432) (lf 101716168319113) (lf 101716168319113)) (node (lf 1695883) (lf 1117015860944044104) (lf 1695883) (lf 1695883)) (lf 2056315)) (node (node (lf 6420178585566483398790) (lf 1135014320561684532) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 11216124826914795126824) (lf 7896071240443822080028) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 14430134471) (lf 7305577262904345001996) (lf 14430134471) (lf 14430134471)) (lf 3227913)) (node (node (lf 10268893321) (lf 1135030260728823904) (lf 10268893321) (lf 10268893321)) (node (lf 1414197357364871227) (lf 774711502401011752) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 59930162274341) (lf 8781496937186935144468) (lf 59930162274341) (lf 59930162274341)) (lf 3211591)) (node (node (lf 1297089473536049176) (lf 1116987275252531244) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 12819325103) (lf 1116987273641852972) (lf 12819325103) (lf 12819325103)) (node (lf 139104127393965) (lf 130853695766576) (lf 139104127393965) (lf 139104127393965)) (lf 125357412974692))) (node (node (node (lf 10134610055) (lf 1116999921246863400) (lf 10134610055) (lf 10134610055)) (node (lf 59926403915789) (lf 6198817663272125448220) (lf 59926403915789) (lf 59926403915789)) (node (lf 5302181903) (lf 1008923971792142422) (lf 5302181903) (lf 5302181903)) (lf 8389500989)) (node (node (lf 10134659219) (lf 963875882702389312) (lf 10134659219) (lf 10134659219)) (node (lf 864788446912544912) (lf 9298122869240100470812) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 123159665344664) (lf 130851279847436) (lf 123159665344664) (lf 123159665344664)) (lf 3227925)) (node (node (lf 1946378261) (lf 138551552344176) (lf 1946378261) (lf 1946378261)) (node (lf 68723570860085) (lf 8412724196293774934056) (lf 68723570860085) (lf 68723570860085)) (node (lf 134706081079461) (lf 129752707727386) (lf 134706081079461) (lf 134706081079461)) (lf 3539287)) (node (node (lf 95119098552483) (lf 125353990062152) (lf 95119098552483) (lf 95119098552483)) (node (lf 106115624304824) (lf 1135002771931398190) (lf 106115624304824) (lf 106115624304824)) (node (lf 140203773452463) (lf 1818718) (lf 140203773452463) (lf 140203773452463)) (lf 1035911486507892760)))) (node (node (node (node (lf 1335429) (lf 878307490923020316) (lf 1335429) (lf 1335429)) (node (lf 6912598055) (lf 139647641436272) (lf 6912598055) (lf 6912598055)) (node (lf 8412670172895966150788) (lf 1008911876090298432) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1859795) (lf 130854501072956) (lf 1859795) (lf 1859795))) (node (node (lf 756688309946753156) (lf 810743599766863918) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 61026049777679) (lf 6862963500321660567580) (lf 61026049777679) (lf 61026049777679)) (node (lf 15034056848) (lf 81372987424776) (lf 15034056848) (lf 15034056848)) (lf 8523849825)) (node (node (lf 117110136348821) (lf 126456924258376) (lf 117110136348821) (lf 117110136348821)) (node (lf 1564857) (lf 6862963501421172195358) (lf 1564857) (lf 1564857)) (node (lf 105785658228184424395685918) (lf 7231817309306648477710) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3440943)) (node (node (lf 4228112399) (lf 85771571232796) (lf 4228112399) (lf 4228112399)) (node (lf 139100906021021) (lf 7822257251347178405932) (lf 139100906021021) (lf 139100906021021)) (node (lf 16711999657) (lf 1343524) (lf 16711999657) (lf 16711999657)) (lf 3375473))) (node (node (node (lf 4630585349) (lf 1144000076588236828) (lf 4630585349) (lf 4630585349)) (node (lf 10920688686960707141640) (lf 6862963498122637312024) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 745551) (lf 1026926275673751616) (lf 745551) (lf 745551)) (lf 16980549861)) (node (node (lf 7527046286980976582794) (lf 954862086377865268) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1450033) (lf 9297942725255005323292) (lf 1450033) (lf 1450033)) (node (lf 12544308434414017740820) (lf 103363220307976) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 8120967233)) (node (node (lf 10671546515) (lf 1144030866671910996) (lf 10671546515) (lf 10671546515)) (node (lf 8120639513) (lf 1144001175227007006) (lf 8120639513) (lf 8120639513)) (node (lf 1859683) (lf 90169885884436) (lf 1859683) (lf 1859683)) (lf 3359035)) (node (node (lf 4362330141) (lf 92368641327144) (lf 4362330141) (lf 4362330141)) (node (lf 4362592315) (lf 9150539918246993887276) (lf 4362592315) (lf 4362592315)) (node (lf 62129722662957) (lf 122056797306916) (lf 62129722662957) (lf 62129722662957)) (lf 3416479))) (node (node (node (lf 7231862348606289805445) (lf 864783496760524840) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12416589993) (lf 9371810764144247308312) (lf 12416589993) (lf 12416589993)) (node (lf 1794187) (lf 126451354222664) (lf 1794187) (lf 1794187)) (lf 8523833403)) (node (node (lf 7600842271574514024582) (lf 963872584167505978) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 97318524526761) (lf 864776897878818844) (lf 97318524526761) (lf 97318524526761)) (node (lf 999917328870719638) (lf 8191048000041778364428) (lf 999917328870719638) (lf 999917328870719638)) (lf 3244301)) (node (node (lf 12416393353) (lf 125353654616164) (lf 12416393353) (lf 12416393353)) (node (lf 138001394393243) (lf 783718698971414568) (lf 138001394393243) (lf 138001394393243)) (node (lf 15369789637) (lf 8707754996888236507156) (lf 15369789637) (lf 15369789637)) (lf 3490121)) (node (node (lf 11208532131) (lf 95667175882798) (lf 11208532131) (lf 11208532131)) (node (lf 17114325167) (lf 9372062976718496792620) (lf 17114325167) (lf 17114325167)) (node (lf 1135037413930401964) (lf 122058407919676) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 138548129915004))) (node (node (node (lf 13356032135) (lf 1144021519011135528) (lf 13356032135) (lf 13356032135)) (node (lf 130304007577765) (lf 7895918118056491204636) (lf 130304007577765) (lf 130304007577765)) (node (lf 1695943) (lf 1144037459111051360) (lf 1695943) (lf 1695943)) (lf 139105000128748)) (node (node (lf 945840594210685075) (lf 1026926277485690944) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 11363464596172608667668) (lf 9298167905236374257692) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 136354475966616) (lf 103363488743436) (lf 136354475966616) (lf 136354475966616)) (lf 3490073)) (node (node (lf 4093878293) (lf 1135043458626453624) (lf 4093878293) (lf 4093878293)) (node (lf 35738221977645) (lf 9371954888128416448552) (lf 35738221977645) (lf 35738221977645)) (node (lf 1892455) (lf 8191147086930162090010) (lf 1892455) (lf 1892455)) (lf 3514795)) (node (node (lf 99517413531813) (lf 139647641436232) (lf 99517413531813) (lf 99517413531813)) (node (lf 565315) (lf 9297996781644673400884) (lf 565315) (lf 565315)) (node (lf 1076488969238724782) (lf 130856782774366) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 1116999920173121560)))) (node (node (node (node (lf 1335431) (lf 963856091493089308) (lf 1335431) (lf 1335431)) (node (lf 15503532199) (lf 5829873772398985314328) (lf 15503532199) (lf 15503532199)) (node (lf 98531217785703672605851654) (lf 1116998268757803072) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8121131109) (lf 130855037943876) (lf 8121131109) (lf 8121131109))) (node (node (lf 1155211) (lf 954858787842981934) (lf 1155211) (lf 1155211)) (node (lf 131403519221927) (lf 774704905331245084) (lf 131403519221927) (lf 131403519221927)) (node (lf 14698586323) (lf 6936714436824497684488) (lf 14698586323) (lf 14698586323)) (lf 8523817025)) (node (node (lf 7822230220957885309074) (lf 136352529055816) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1564823) (lf 8264916051025648255006) (lf 1564823) (lf 1564823)) (node (lf 140202833862815) (lf 1163278) (lf 140202833862815) (lf 140202833862815)) (lf 3244337)) (node (node (lf 122606218076311) (lf 85771571560476) (lf 122606218076311) (lf 122606218076311)) (node (lf 106115557073053) (lf 864785691287486508) (lf 106115557073053) (lf 106115557073053)) (node (lf 136354878750888) (lf 96768029491236) (lf 136354878750888) (lf 136354878750888)) (lf 3424627))) (node (node (node (lf 4630683653) (lf 864777999202385950) (lf 4630683653) (lf 4630683653)) (node (lf 92919941079177) (lf 9371720692151699734552) (lf 92919941079177) (lf 92919941079177)) (node (lf 1695949) (lf 1135012667536048192) (lf 1695949) (lf 1695949)) (lf 16443547829)) (node (node (lf 9961593097067773902854) (lf 1008913530995081268) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 35737416622121) (lf 9297969746852769595420) (lf 35737416622121) (lf 35737416622121)) (node (lf 16443416773) (lf 8191246156226359771144) (lf 16443416773) (lf 16443416773)) (lf 3252619)) (node (node (lf 14429642887) (lf 1135024763170685014) (lf 14429642887) (lf 14429642887)) (node (lf 16711622837) (lf 9371972897029367824414) (lf 16711622837) (lf 16711622837)) (node (lf 15772459235) (lf 107762072190996) (lf 15772459235) (lf 15772459235)) (lf 3309885)) (node (node (lf 6510092319) (lf 837764098355052588) (lf 6510092319) (lf 6510092319)) (node (lf 4228341791) (lf 9150548925446248644652) (lf 4228341791) (lf 4228341791)) (node (lf 13429788193594314407980) (lf 8781650068370359042084) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 86871083409438))) (node (node (node (lf 2617319431) (lf 954855489308098600) (lf 2617319431) (lf 2617319431)) (node (lf 1417261) (lf 1008889886931681304) (lf 1417261) (lf 1417261)) (node (lf 1941709) (lf 139646433361992) (lf 1941709) (lf 1941709)) (lf 16980598971)) (node (node (lf 9731956873) (lf 1135009370007896122) (lf 9731956873) (lf 9731956873)) (node (lf 97318524493969) (lf 85769423749148) (lf 97318524493969) (lf 97318524493969)) (node (lf 16711950551) (lf 8707601870102859120652) (lf 16711950551) (lf 16711950551)) (lf 3162383)) (node (node (lf 85232590831888008332066826) (lf 1144039662764933220) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 137451705688218) (lf 8412580081105698816040) (lf 137451705688218) (lf 137451705688218)) (node (lf 125909316706469) (lf 130851816718356) (lf 125909316706469) (lf 125909316706469)) (lf 3375445)) (node (node (lf 29140078370853) (lf 1026922979286351930) (lf 29140078370853) (lf 29140078370853)) (node (lf 4362575921) (lf 864786793483468846) (lf 4362575921) (lf 4362575921)) (node (lf 62129856897071) (lf 1605700) (lf 62129856897071) (lf 62129856897071)) (lf 810731505138958360))) (node (node (node (lf 9740061028098481635332) (lf 878307491996762156) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 103915460010125) (lf 9297870667660967264284) (lf 103915460010125) (lf 103915460010125)) (node (lf 14966972615) (lf 1117018059967430756) (lf 14966972615) (lf 14966972615)) (lf 2089087)) (node (node (lf 46732801155093) (lf 107215269527616) (lf 46732801155093) (lf 46732801155093)) (node (lf 103916265447589) (lf 1116978477548830748) (lf 103916265447589) (lf 103916265447589)) (node (lf 16846151899) (lf 8707745985290935238668) (lf 16846151899) (lf 16846151899)) (lf 3178785)) (node (node (lf 103914386186389) (lf 1144052856904466556) (lf 103914386186389) (lf 103914386186389)) (node (lf 68723839311917) (lf 9298275998224501112872) (lf 68723839311917) (lf 68723839311917)) (node (lf 1612349146650951718) (lf 8191237158922709663770) (lf 1612349146650951718) (lf 1612349146650951718)) (lf 3457381)) (node (node (lf 125906229502117) (lf 1144030863249358932) (lf 125906229502117) (lf 125906229502117)) (node (lf 1630403) (lf 9150449850652492824628) (lf 1630403) (lf 1630403)) (node (lf 62129856946225) (lf 107763951239216) (lf 62129856946225) (lf 62129856946225)) (lf 1144021517937393688))))) (node (node (node (node (node (lf 286727) (lf 878296495806578716) (lf 286727) (lf 286727)) (node (lf 8412490009117514285188) (lf 1144037460319125600) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 11953868501719538221060) (lf 1116991671688364084) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 811091) (lf 129754184122416) (lf 811091) (lf 811091))) (node (node (lf 84122371432583) (lf 94567329038380) (lf 84122371432583) (lf 84122371432583)) (node (lf 1062952877965025444) (lf 7895963154052764991516) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 16040714383) (lf 5460866824533992112136) (lf 16040714383) (lf 16040714383)) (lf 140204511707358)) (node (node (lf 86321931657363) (lf 1144019867797536832) (lf 86321931657363) (lf 86321931657363)) (node (lf 134702859460757) (lf 9372080982320913285148) (lf 134702859460757) (lf 134702859460757)) (node (lf 1826911) (lf 8781541968785162420236) (lf 1826911) (lf 1826911)) (lf 3309861)) (node (node (lf 103364630364300) (lf 1134990678645768216) (lf 103364630364300) (lf 103364630364300)) (node (lf 106115557187765) (lf 9297942734051098345516) (lf 106115557187765) (lf 106115557187765)) (node (lf 16040911015) (lf 122056126218266) (lf 16040911015) (lf 16040911015)) (lf 3178861))) (node (node (node (lf 1335443) (lf 1035913685531148316) (lf 1335443) (lf 1335443)) (node (lf 15503515783) (lf 7084261376612771282968) (lf 15503515783) (lf 15503515783)) (node (lf 963883583311200390) (lf 9298113881832055013440) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 8389566517) (lf 130855172161606) (lf 8389566517) (lf 8389566517))) (node (node (lf 1206988890263601156) (lf 1116988374428614702) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 131404458745999) (lf 7084333436405832597532) (lf 131404458745999) (lf 131404458745999)) (node (lf 8043744303020015894674) (lf 108860778528776) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 8389599329)) (node (node (lf 2080579607) (lf 1008922877850550356) (lf 2080579607) (lf 2080579607)) (node (lf 3825639465) (lf 783713204097630238) (lf 3825639465) (lf 3825639465)) (node (lf 9371954918371161194654) (lf 8191237152325639897102) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3506485)) (node (node (lf 855771350710796430) (lf 1008893187614048286) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 139100905971869) (lf 9371810775139363586092) (lf 139100905971869) (lf 139100905971869)) (node (lf 16040960235) (lf 8707709969688055742500) (lf 16040960235) (lf 16040960235)) (lf 3424633))) (node (node (node (lf 13221568645) (lf 1135014319085289502) (lf 13221568645) (lf 13221568645)) (node (lf 101716705222821) (lf 7084360455804573614104) (lf 101716705222821) (lf 101716705222821)) (node (lf 1695939) (lf 1144030862041055304) (lf 1695939) (lf 1695939)) (lf 2040053)) (node (node (lf 96216999387271) (lf 107214464221236) (lf 96216999387271) (lf 96216999387271)) (node (lf 62126769446957) (lf 9371783744745506291740) (lf 62126769446957) (lf 62126769446957)) (node (lf 1540282755446358038) (lf 8707863076682223829000) (lf 1540282755446358038) (lf 1540282755446358038)) (lf 3383707)) (node (node (lf 3825410057) (lf 123154631360608) (lf 3825410057) (lf 3825410057)) (node (lf 16711622825) (lf 774711499716657192) (lf 16711622825) (lf 16711622825)) (node (lf 59930162520133) (lf 130851816718356) (lf 59930162520133) (lf 59930162520133)) (lf 3227973)) (node (node (lf 1297071879068287000) (lf 1008900884195442732) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 12953575599) (lf 9371954890327439704108) (lf 12953575599) (lf 12953575599)) (node (lf 139104127639725) (lf 1441840) (lf 139104127639725) (lf 139104127639725)) (lf 13087408200))) (node (node (node (lf 10134560903) (lf 92368305782824) (lf 10134560903) (lf 10134560903)) (node (lf 59927477755949) (lf 1143997876692451352) (lf 59927477755949) (lf 59927477755949)) (node (lf 1695823) (lf 1135023662652325972) (lf 1695823) (lf 1695823)) (lf 16846119099)) (node (node (lf 11879456905) (lf 107215269199936) (lf 11879456905) (lf 11879456905)) (node (lf 106114751733905) (lf 9298113862040845713436) (lf 106114751733905) (lf 106114751733905)) (node (lf 16711852185) (lf 1146892) (lf 16711852185) (lf 16711852185)) (lf 3326223)) (node (node (lf 8043618171440365453450) (lf 136348770959472) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723839311931) (lf 1008898681950765096) (lf 68723839311931) (lf 68723839311931)) (node (lf 16443547813) (lf 103364428267546) (lf 16443547813) (lf 16443547813)) (lf 3408215)) (node (node (lf 88255274378863047984037892) (lf 1135012668878323776) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 106115557171377) (lf 1144009971320029230) (lf 106115557171377) (lf 106115557171377)) (node (lf 110621361578709332299202606) (lf 122059079008326) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 954846693215076376)))) (node (node (node (node (lf 1106053) (lf 837755301926486044) (lf 1106053) (lf 1106053)) (node (lf 1368103) (lf 1135033559599251558) (lf 1368103) (lf 1368103)) (node (lf 954875284410613892) (lf 9371810782835944980538) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 2007251) (lf 107764756545596) (lf 2007251) (lf 2007251))) (node (node (lf 756683911430455428) (lf 1135001673426501676) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 8707709976289488437388) (lf 9371702679952213475356) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13826097296) (lf 76974940848136) (lf 13826097296) (lf 13826097296)) (lf 1148555359906676926)) (node (node (lf 99516071190661) (lf 117660831105096) (lf 99516071190661) (lf 99516071190661)) (node (lf 1098981675520925844) (lf 756691606333358110) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 69825364451359) (lf 8781713105571002810380) (lf 69825364451359) (lf 69825364451359)) (lf 3457321)) (node (node (lf 2080595983) (lf 774704907478728732) (lf 2080595983) (lf 2080595983)) (node (lf 139100906021045) (lf 9297969755648862617644) (lf 139100906021045) (lf 139100906021045)) (node (lf 1071983720075411622) (lf 96768029491236) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3285391))) (node (node (node (lf 872488965) (lf 1116999920441557020) (lf 872488965) (lf 872488965)) (node (lf 26940786647049) (lf 9297915701458217795608) (lf 26940786647049) (lf 26940786647049)) (node (lf 180324806475844) (lf 9150593972437638709312) (lf 180324806475844) (lf 180324806475844)) (node (lf 16980582645) (lf 129757271130206) (lf 16980582645) (lf 16980582645))) (node (node (lf 6346382602072256233604) (lf 878307492533633076) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1071961176731410574) (lf 8264925057125391384604) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1531287650685304900) (lf 130851011411976) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 8389402689)) (node (node (lf 10671562903) (lf 1135023663659057236) (lf 10671562903) (lf 10671562903)) (node (lf 4362543129) (lf 9298023791147809767454) (lf 4362543129) (lf 4362543129)) (node (lf 1843297) (lf 84672327663636) (lf 1843297) (lf 1843297)) (lf 3473719)) (node (node (lf 999903581552427150) (lf 774711504548495400) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 9298023808194401697948) (lf 1144008871808401452) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 16846282987) (lf 8191246171619522560036) (lf 16846282987) (lf 16846282987)) (lf 3539321))) (node (node (node (lf 11074183301) (lf 810740301231980584) (lf 11074183301) (lf 11074183301)) (node (lf 12416524453) (lf 864774698855563288) (lf 12416524453) (lf 12416524453)) (node (lf 1794243) (lf 1135030259721961544) (lf 1794243) (lf 1794243)) (lf 8389615707)) (node (node (lf 7600770206283894702214) (lf 1144013270727770164) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 11216124835161333678124) (lf 8265006121918684200988) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 14967038151) (lf 81373255860236) (lf 14967038151) (lf 14967038151)) (lf 3326217)) (node (node (lf 101715094446217) (lf 1135030264486920288) (lf 101715094446217) (lf 101715094446217)) (node (lf 11585104751533025091610) (lf 9150359772062875484200) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 13134604257418382426148) (lf 107762072190996) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3227975)) (node (node (lf 1297089473536032792) (lf 1135001673762045996) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 12819325087) (lf 1135001672419770412) (lf 12819325087) (lf 12819325087)) (node (lf 1135037413930598604) (lf 107764756545596) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 9664815216))) (node (node (node (lf 11208351879) (lf 1134999474403246120) (lf 11208351879) (lf 11208351879)) (node (lf 59927477723149) (lf 6420178592157042720796) (lf 59927477723149) (lf 59927477723149)) (node (lf 7449862223) (lf 9298185957018279116896) (lf 7449862223) (lf 7449862223)) (lf 14020088513050675347516)) (node (node (lf 10403094675) (lf 963877535526600768) (lf 10403094675) (lf 10403094675)) (node (lf 864788446912512144) (lf 9371909845535072895004) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 1117015867253227672) (lf 7231916387398939181068) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 3277077)) (node (node (lf 1946378253) (lf 139647305891952) (lf 1946378253) (lf 1946378253)) (node (lf 33539064438813) (lf 1008898683024703528) (lf 33539064438813) (lf 33539064438813)) (node (lf 130307497435301) (lf 130852219371546) (lf 130307497435301) (lf 130307497435301)) (lf 3162463)) (node (node (lf 99517413499043) (lf 9664593992) (lf 99517413499043) (lf 99517413499043)) (node (lf 106115624304816) (lf 1144009971320356910) (lf 106115624304816) (lf 106115624304816)) (node (lf 140203773255855) (lf 1933420) (lf 140203773255855) (lf 140203773255855)) (lf 83572212760600)))) (node (node (node (node (lf 1597573) (lf 85771235688476) (lf 1597573) (lf 1597573)) (node (lf 11342766243) (lf 1135043455203901560) (lf 11342766243) (lf 11342766243)) (node (lf 1630279) (lf 1026926274868215872) (lf 1630279) (lf 1630279)) (node (lf 137455329886418) (lf 108864805060676) (lf 137455329886418) (lf 137455329886418))) (node (node (lf 106507) (lf 864786795295408174) (lf 106507) (lf 106507)) (node (lf 11142328850567662002214) (lf 7084324429206577840156) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 5839167571) (lf 84671522357256) (lf 5839167571) (lf 5839167571)) (lf 8523849793)) (node (node (lf 117110136283269) (lf 9329049672) (lf 117110136283269) (lf 117110136283269)) (node (lf 1515687) (lf 774706002158518302) (lf 1515687) (lf 1515687)) (node (lf 140202833862875) (lf 90169483231246) (lf 140202833862875) (lf 140202833862875)) (lf 3522863)) (node (node (lf 6375596047) (lf 954848892573876252) (lf 6375596047) (lf 6375596047)) (node (lf 106115557138605) (lf 837764096207568940) (lf 106115557138605) (lf 106115557138605)) (node (lf 16711983273) (lf 122056797306916) (lf 16711983273) (lf 16711983273)) (lf 3482023))) (node (node (node (lf 1409392645) (lf 1144021518205829148) (lf 1409392645) (lf 1409392645)) (node (lf 10920724715757726105608) (lf 7084324427007554584600) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 647179) (lf 9150611986836148224064) (lf 647179) (lf 647179)) (lf 16980549845)) (node (node (lf 7527046286980775231620) (lf 954870335466537012) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 26941189365801) (lf 9371729701549977747484) (lf 26941189365801) (lf 26941189365801)) (node (lf 1531287650685190164) (lf 107761266884616) (lf 1531287650685190164) (lf 1531287650685190164)) (lf 7584096321)) (node (node (lf 14429642899) (lf 1008923973604081750) (lf 14429642899) (lf 14429642899)) (node (lf 12953526453) (lf 1008893185466564638) (lf 12953526453) (lf 12953526453)) (node (lf 6913040483) (lf 8707601874500905631764) (lf 6913040483) (lf 6913040483)) (lf 3391803)) (node (node (lf 6509813789) (lf 1116985076229275688) (lf 6509813789) (lf 6509813789)) (node (lf 4362592303) (lf 9298113870836938735660) (lf 4362592303) (lf 4362592303)) (node (lf 68727060930605) (lf 129753378816036) (lf 68727060930605) (lf 68727060930605)) (lf 3539325))) (node (node (node (lf 1105927) (lf 878307491728326696) (lf 1105927) (lf 1105927)) (node (lf 11879653513) (lf 1008889885857742872) (lf 11879653513) (lf 11879653513)) (node (lf 1925259) (lf 1144040757645852744) (lf 1925259) (lf 1925259)) (lf 17114833147)) (node (node (lf 97316511015053) (lf 1008908580441292858) (lf 97316511015053) (lf 97316511015053)) (node (lf 106114751783085) (lf 9150449837458353291292) (lf 106114751783085) (lf 106114751783085)) (node (lf 15101255893) (lf 6936714439023520940044) (lf 15101255893) (lf 15101255893)) (lf 3260685)) (node (node (lf 828746454143238280) (lf 125357412712548) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 104466222637210) (lf 864783492264230952) (lf 104466222637210) (lf 104466222637210)) (node (lf 15369789605) (lf 8781541973183208931348) (lf 15369789605) (lf 15369789605)) (lf 3162443)) (node (node (lf 15235063971) (lf 1135002773273673774) (lf 15235063971) (lf 15235063971)) (node (lf 17114325151) (lf 9372080991117006307372) (lf 17114325151) (lf 17114325151)) (node (lf 1135037413527748780) (lf 129754989428796) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 702645114081869848))) (node (node (node (lf 7305658333200028598407) (lf 878300894926897196) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 103915728511117) (lf 8264852999531353325596) (lf 103915728511117) (lf 103915728511117)) (node (lf 1827023) (lf 9298276029010826690656) (lf 1827023) (lf 1827023)) (lf 139105000128700)) (node (node (lf 1220629) (lf 1026927930309902400) (lf 1220629) (lf 1220629)) (node (lf 11363716799950966136868) (lf 9371954881531346681884) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 1794139) (lf 8707709956493916209164) (lf 1794139) (lf 1794139)) (lf 3162395)) (node (node (lf 4093878285) (lf 1144050654123114616) (lf 4093878285) (lf 4093878285)) (node (lf 35738221977629) (lf 1116985074618597416) (lf 35738221977629) (lf 35738221977629)) (node (lf 61029808365639) (lf 8781442897289941483546) (lf 61029808365639) (lf 61029808365639)) (lf 3342691)) (node (node (lf 125905692598437) (lf 1008922874427998292) (lf 125905692598437) (lf 125905692598437)) (node (lf 581699) (lf 864790089333997620) (lf 581699) (lf 581699)) (node (lf 1144045712696787118) (lf 130857722298476) (lf 1144045712696787118) (lf 1144045712696787118)) (lf 1134990678310223896)))) (node (node (node (node (lf 1597575) (lf 1008892087766876188) (lf 1597575) (lf 1597575)) (node (lf 11745419427) (lf 6346382606463792283672) (lf 11745419427) (lf 11745419427)) (node (lf 98531217821732469624815622) (lf 1135012667535720512) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8121131093) (lf 8781650085962545086532) (lf 8121131093) (lf 8121131093))) (node (node (lf 1171595) (lf 954870335063883822) (lf 1171595) (lf 1171595)) (node (lf 105015240155279) (lf 9150359765465805717532) (lf 105015240155279) (lf 105015240155279)) (node (lf 14295916691) (lf 90169080578056) (lf 14295916691) (lf 14295916691)) (lf 8523751521)) (node (node (lf 7822230218758660702340) (lf 138551552344136) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1368215) (lf 774706004842872862) (lf 1368215) (lf 1368215)) (node (lf 140202699612319) (lf 129751902421006) (lf 140202699612319) (lf 140202699612319)) (lf 3309873)) (node (node (lf 105014032031887) (lf 1116978479159509020) (lf 105014032031887) (lf 105014032031887)) (node (lf 139101174472877) (lf 8265006130714777223212) (lf 139101174472877) (lf 139101174472877)) (node (lf 16644882600) (lf 8707655926492527198244) (lf 16644882600) (lf 16644882600)) (lf 3506547))) (node (node (node (lf 4630814725) (lf 963857191004717086) (lf 4630814725) (lf 4630814725)) (node (lf 11342766245) (lf 783709905562746904) (lf 11342766245) (lf 11342766245)) (node (lf 1679555) (lf 1144019866925006912) (lf 1679555) (lf 1679555)) (lf 16443416757)) (node (node (lf 9961593105863866925062) (lf 1026919680415924276) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 62125695688745) (lf 7084387479601361141788) (lf 62125695688745) (lf 62125695688745)) (node (lf 14295802005) (lf 8781541966586139164680) (lf 14295802005) (lf 14295802005)) (lf 3416479)) (node (node (lf 7895918115861830975622) (lf 1135024766928781398) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12953526441) (lf 1134993975838375966) (lf 12953526441) (lf 12953526441)) (node (lf 15369789603) (lf 108861583835156) (lf 15369789603) (lf 15369789603)) (lf 3350935)) (node (node (lf 4362313753) (lf 864785696119324716) (lf 4362313753) (lf 4362313753)) (node (lf 8523341883) (lf 9298122878036193493036) (lf 8523341883) (lf 8523341883)) (node (lf 13429788191944845590572) (lf 8781713118765142343716) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 92368641548328))) (node (node (node (lf 4764803079) (lf 954870334661230632) (lf 4764803079) (lf 4764803079)) (node (lf 33538393350181) (lf 9150593950447406153752) (lf 33538393350181) (lf 33538393350181)) (node (lf 1679501) (lf 1135043453861691464) (lf 1679501) (lf 1679501)) (lf 17114816747)) (node (node (lf 11879456911) (lf 1135014320964337722) (lf 11879456911) (lf 11879456911)) (node (lf 106114751783057) (lf 1134992876326420508) (lf 106114751783057) (lf 106114751783057)) (node (lf 15101255833) (lf 96766418878476) (lf 15101255833) (lf 15101255833)) (lf 3211535)) (node (node (lf 102815008792731) (lf 126453166243942) (lf 102815008792731) (lf 102815008792731)) (node (lf 1548349) (lf 864783494948585512) (lf 1548349) (lf 1548349)) (node (lf 16443613413) (lf 8781650059574266019860) (lf 16443613413) (lf 16443613413)) (lf 3391829)) (node (node (lf 55528357437477) (lf 105562780532800) (lf 55528357437477) (lf 55528357437477)) (node (lf 532541) (lf 9150449847353957941294) (lf 532541) (lf 532541)) (node (lf 69826572574767) (lf 122058944790596) (lf 69826572574767) (lf 69826572574767)) (lf 864774700667502616))) (node (node (node (lf 9740205143286557491204) (lf 107213927022636) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 130304812884133) (lf 9371657643955939688476) (lf 130304812884133) (lf 130304812884133)) (node (lf 16040714439) (lf 1135043453861691504) (lf 16040714439) (lf 16040714439)) (lf 8523735135)) (node (node (lf 46732801187861) (lf 1116998270033264704) (lf 46732801187861) (lf 46732801187861)) (node (lf 103916265447573) (lf 1134992876326748188) (lf 103916265447573) (lf 103916265447573)) (node (lf 14967070875) (lf 8781532961585907662860) (lf 14967070875) (lf 14967070875)) (lf 3211553)) (node (node (lf 103914386186381) (lf 774702708455473176) (lf 103914386186381) (lf 103914386186381)) (node (lf 33538661785629) (lf 9372062974519473537064) (lf 33538661785629) (lf 33538661785629)) (node (lf 16040911075) (lf 8707745992987516633114) (lf 16040911075) (lf 16040911075)) (lf 3359079)) (node (node (lf 125905692565637) (lf 1026938372449140822) (lf 125905692565637) (lf 125905692565637)) (node (lf 1728707) (lf 9298023803242437673012) (lf 1728707) (lf 1728707)) (node (lf 7584210993) (lf 108863462883376) (lf 7584210993) (lf 7584210993)) (lf 711654512359882780))))))
set_option maxRecDepth 524288 in
private def p24879 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6c2426c7690f071e5c3c147998d8e1e6430447e39d3e1bc23ebc7b50e451efe18c83150142027c0d347558cc61a2a386c6c70e520c4a377c7a90e191b0e3dc877e88671bbc219886b0f7e1b0c325844d088a028404f809d091614cc27484e309ba1f643f6885d01d21f8c3eb81850eaa2002361c457089a028404f809d10e61a7c350886310aa13a427187d90fda21743df80e905be17dc42687d7030a177c40080fb0d8634c2411c0a1106a2124449882311c1209e1d081869047056c1b78d668fe7195c30b47ed8032004404847eb88aa1134050809f004a008c00c80110a4a3a240d347e98b0e0c823eec63d0621180e30182e90f2b0f54346829d0641180e32b867504f219da219c6ef089a1114247848b0a6610cc2cf85a10fba1fa447f82c90d5a25cc32b86350d0e19d434585d90bda16c41d988a70c06084475687948fd3246c22b8445013e027400c801107963a5c32b89730fd202443f980e900f60b9444585d50b6e32b23f4c97308ae11141a083f105ca222c2ea85b71bdd1f7637784330b3e168429d844d088a122c247845708aa00940108019002225dc350869311fe25cc3ee84e509be0d0420784a7084e1fa41f8831b078e17dc2c747e98c6a14ec22b844d0046004416f82e50bee163c18d861707da19c41cd87e7840615ca3eec9771236115c226809f013a006400880910fe603a403d82df114e17dc2ef8cae88671134222848b0a66123c050809f013a008400c80110c96191c27484e309ba0244074843305be1f9c3f487dd023e046c0c383a70fc61fac3568693120d1fae48186a112f51f8e050809f004200641ea868d035a0a7409f83208fbb028404e81850fc61f723f4c7df0d5a1a843fb87db0ff51f9e47486ad0d4224bc3ed89328fc7209c03d81bf11c91f7640986ad0d4220c441a87db8cae0f543454433813a027c0088019012203a415a80a10fae06143ee843311321f6c44e880900f6209a3eec0a1013e008c010801900220c9c19683310fba1f7c188830f05ca0f9410381ad0b2204fc11483208faf028404e80210022047c08d818707460e641744433889a00640128427014202740c284330fc6242c40b875581f61bce69786c382de333a257c0a1013a208a219c2110142027421988190fce249403d812904721c3c36186f3029205b40b98c888867084422b844d0fae10cc11c823300f6076c3f483110fba078407f87eb0b2217d43f685dd0832355a219c2110e121c2c36386bf0efe1d7c219807b0fd2125c38887ed0b221fac3148405095d1c462ee84190af910ce38886c50eaa10c42198405104e1fac3f4859108321fb2413c0a1013a03ec411cc9302de321a3ebc7d7103a01ec094849704721c2438886c70d8a1d943aa84c90866106420288270b22208a377c44d088a028404e86ef194a0ad4245891710ce259c45184e909c6137410887ef125224e4198807b025208e438786c30de6052407b80fb030a20a2756c6c70e260a5a0d8c52103613aae33186169d5305440484cdf9b1e372c1368cde9d4f337c752c26f1b813a8e1dd8651069939063318e408ddf1bbc652c44d088a00640088967194a3a840484ca5813e027407487ce8ddf1bbc226844510ce259c652891700f61fbc750c4e909153296652891699731dfc3dc8708994b219c15a85d9194a16444af82130f9e0b7c47d832d04721c24363877f0afa106449c84dd09c2251c0e287ee994b0064008859b0bda25bc6528091011e13a416f89470d4623ea652c96f194a251c3518ea2994b25542228011004a10442718929080a3292377c455089a111404f80250032004448b8ea1044a0acc1e383d507a6219c4b388fb12de210c2c886ef082225544a384e909c6137404887ef125224e4296807b080a144465c4ea391f60b7c3e74ea1813e0ab415a886712ce257c10987cf05be23ec19686ef128e13a427184dd0fde24a449c807b0252106424b823909921c2474fc7b90ec91bbe35786a312d625bc1ea82af8cae1a22156c2ad06360aba33dc1d5045119e63c786ee87e719ec305867887df0fcc18a83ee9d3b2d945ad869b16c13a6e6198c750d6631e274ccc3b18fe1a5c6404e9787961a2a74ac04b1c953a4e04e804901613a4626784269d1f02741408465009602ca3a3c7a10e8d38f60268e3c9d1b0a6418987150f521cb2214c3fd08513a2e13980b29d1304bc096852508aa00b2743c09f01a13a161668e838da61ecc38d4e4b813a392a35ec0a70daa1af43a384089d030fd42a684089cff0fd42a6803f081139f6110821f0be939ee31a86169cf31174015802308f239de2d384588e0f1dcc3834e758cb619da739c4fb0c2d39c62d385d29cdf0a4c05f4e6d88f6123a735c4ff08b11c1601c8705014f025c0534e69807e08bc216805f010102fe04c80be9ccf095c0474e6586820fc23a5c7b10e95398e2fe85ba9cc31ee43944e5f8492023a72ec063017d396e128808e9cb3117472bc479091d39561eb86571c8d394e3688e518f621b72727c7b10ded39363c587730db1392e22f80b28e0b079c36a87a10e09125623d80d08927124c21e84949c93125c2634e478a3a1a2a722c107021600b2721c21d064139061e8835c9c7f121c06a4e3d88c6104271dc5ed1c7308942c7413389aa04cc27a454f8a6e153a71bc25504860c8271ac5370af1) (q (ReplayFast.packedGroup 6 0x23a2303c0a1013e06a439444af83621bcc0c48341035a13940088445004a103c26f844d0032109c22a80a100420544090839b10ba0fb41e583c90a5a12bc42c886110a621cc41c815b0a2235f46c1842d193112be01080110312139409083410c720e6c18683ed078e0f241e5831b07de217401284df089a006421384330666113422b83f30cee09d430888230bee1a642c789291146210c49c895f0c3e178409585110c0d06b60d8818909ca10cc39684330f9610cc0c486f311ae137c25781ad0c3e0ccc4a084970c8a12c43d286058f6a1d7a257c4330c3e0624272814b02a6235c199815100221114012840f09be113400c84270796231419083f1041e0ad425785330e2a1a3475a83bb0bb2191475687a2895f0f2c4628c9301421ef43e1815b0c0a325a0d8c4af03622002257c18909be13942198333095e06c440c881d0c3e19143d186c70eca1b1636287ff025639242838511106a195c74b88130d6620a2362c0a1013e06a4097851d034e20d41e4869d102518160508d7b1b0210b43e244af8866232c0d8c0a1013a1eb20c4c43303620624257897b0d4a25ba257c433031206b634c869112d506260d8843303121fec34c87ee831306240d88433107a01ec3ef418988660cd43bf81890042004430286f1035a03dc08c811b02920e6c19b84d707da0f243ea41ad8efe10cc19a86050de2028404f88270d8a05240928127095e06b43ff44af8032004404884ae8d8b1dfc21986f10362028404e86c50f7e0f241f6835f073e1f6437a87ad82e605b466946f590de202a362c6c5106a1a6441446c581f206cc41d460588660cd437a86c50f5a181442ac61f0c8918163bf86050de20084008811b1032209c75788b4904f0e6c19b8639061d181637a86c50f5a10cc19a877f0362062432186370c0a1a6432286210b42233c1cd8337061a158c1f9460592de135c30246f18142027441346058dea1b143d686f10d8e1d9419a80a1013e24e432281290c0a131c28385110352210a41ec1b1086621cc34c88668fbf248434c89168eff06c40c484330efe03dc43d87df0d661a744b747df920e1f7c41e885490f7028404e80210022046c08f83a7030d20f619a80a1013e135c47288ed00f604a40a486f10dea1b1c36287650f5a191430284c70a0e14440d4883c8eff028404f877f0fbe21ec41e853303511dfe04e80a1030a1a743fd81bf106906c62198189036214cc3bf47d98fb2008400883a10736236243dc0a1013a06140d9881290df242c402477f8cae3a5c345868707660f5c1ea85d90e5221143bf87df0d661fba422c8550d66219a3bfc127066a02843bf86350cea172c17488450d66228c10882bd1d1a35940cc8dc8908b225c4a6887a8eff211435988970efe23d2422c8a312aa1dfe108861d12791ca641e86b31085181e10986450f461b1c39487650efe0c4c2bc8607098e23541de883e8fef1ee43d141b1836210cc3e5c7cb0d521a9447d47cb92d61acc481470f866632ba360c7970e1d06c621981b10d82223c35288868d830f2c21986c10e2a1f2a396c92f0d4a24a238ac8ab013e0b7c1f8831705511b061e588c508661fdc19a81891d621a9415d8eb510de21141dd821106261cb43608715052e1764299868c9d6306243fb8c9310ce210c09382b70422062464983cb118a10cc19a801900220244299868d1d6a210c48b85d9077601ec65581971d19324e050809f0a3a06a2462c0a10cc60d723fbc7f7086506c621987f7002200840d88397073a046421988c51d5e232e41886a51051231646586a5118924f618987290d8e1e8c32248d982323aca0d8c4330fee06c446bc86f0d4a219a3fbc7f70d4a1fba0d8c4330796235c0d8833707d91f560948127107d06c645582110faa04a409388450d4a24e40d8884291af027c16b82a9062e0faa455c8a30d4a22aa3eac33310ba028404e8eb507760c4c39486c70e421e8c0c387d512d62314414861b06da03e417c47d586661a9446587cf8c4219123e5c7d50d4a1f3a0c4c43311ae06244a388831a62195c478839f07e619dc31c87cb1925062621986b10d36219c4b784330312251a422c129024e24f40d8884483133adc21986b111ae028404e80230022195c443839f10ba0fcc7588677031223642e58639105208244aa88c506d607846d248d78866235c75b88f08f4f1ea43d34eb7990e10ca46bc43311ae251a4a6c2b71b8d251e4a689470d4e25aa4a6c6a50d62253275ac8dd0d4a236246bc43311ae0d7c1cd8eb51177242c45d86b111893ad600880210866235c1d0839b02321f64759c801109e3abe07c86f291af097446b86b10d4e1a6c7574eb18042004432b86770c6e18e408f4eaf88ae11144b7896b07e6195c2e98e898c6a19da46bc85d11ae218c050809d030e207c1b789470d321a944a8894d1216195c44588ba9a63254434c894690bb028442e47cb85ca1f2a657c239194b191438787970f55324e04e802300220a142e5820899130cdc1874c878d621ad447d49778e461afc3d2864491e323c43598946924b155c103491b9176242e199862103ba238632282f7114f1f5c3d241ad8792069a0d4c1a9063a06b244ec6d30f661bfa44cc6110ce9224e33b84c1023d06c61eb81b0911718e433b46f381420274379486b87960fc242ec3c506ad06c6050809f0276) (ReplayFast.packedGroup 6 0x1f0e13488588f7711fc21347b98aae15fc2a147b580b202fa3d9c48100e203523d8c25101211ea629487a18cc60f441ac479f852634c204dc1990136001405e479d8b4a0a4c2f242538b0a10a2120c24104a60c823cdc48100e2033a257c02f095d025e04b87c28d7b00ec35e479784ce23fa3bec3f512dd1dee021883a8eeb120c437409b81361fea3b0c47d1d21108604e8e8a880f0fd4203440b87ea102a204c3f508110fde1fb8420883f0fdc20f441d87ee10720aec09b02b9030604c80c08177026405d40c38132030a05ec0990179106e1fb841a814b025c05240a9812e02a2055c09701551d0624288e48e771d0439d47178e821c5a398c7a90e611cfe3d487608dcf1cfc373443b8f6610ea006c7b300191c0e3d987028ed71dd43b547638eea1d8a3bbc7970ef91d4e3cb87528ee71ed43cd476f8f6a1dea39bc7b50e6d1c4e3dc87128eb31dcc3dd473d8ee61cf23a7c7a10e9d1cbe3d8872e8eaf1ec43b746098f3e1822398c79d0c1114e63bb853888771d6421d472f8eae10ea189c73106251cae39783128d771cac189400d8d760032698c46d0132397265cc0470821104e1fd84128a5702742954165814205920b0c0a102c1059e050816682d302840b4442587fa1092066c09f019932be04f8e3e81ab027c06a41638142058a253c3ff094d02d604e80b4816f027405b40af813a02ba207c3fb081d10ae1fe842a884f0ff421345438802150a206c3fb081910461fd841081a7027c06940cf813e033a24ac09f092902ce04e80b28163027405840d1890e0342455c47b11551e3e1fd8e3c8ee31e3c3b846f188fa1bc2643c29b06411e463b987908acb15542b2861692f719fc2f24973809e081a4b7c03b04da153435e496780ce259a4b5c545045615d42cd496780d20c824afc5a50bc912be422807f066212ba4aaccb904651b3e39f86ce928f09b46c8409584ae024e049800f012924f602f8844841b093c1904205841a005410240d1813e01bc15280d092731274282493383360c82497c25906411cce18987410e651be63d986f89253009c08f49218b42167c29d858e92370114128820c922f0fec22d840e91cb027c27f81a111c9241e67a890382de35e247fc26919c123ee36586d38f661b4a47ac3e3183523c61348dd691db14cc24548e987f6014c20848e582c6006c06748e18cc21a2a46cc38d0bed235e5be8b730d362e021f4c3c907d206ba46ac17702e2334a1f4c31907d1233e179811e91971c040e348c5862e0aaa37bc6f702061ec437448c387ba0b3a375c00f0dd5126e24d86168f371e6c30448bf809205ec45dc0ef024122e609783d3034d22d600e82068dd70074101441587f6116c20a40858f661baa041c0850002020a458c0e309191bb63d086ec9157027c03280dd019d228e0e386f70f621bf244bc459112b16bc2d68616910f0a2c54b4883828a00c443cc0eb020121ce014845890df1a1429448678cba0d62431c4010c2d0fae19f83ea8fbf0c0408f4437886e10d43ef486181b23a5236dc73f0db51c063c7870090bb01ec0e74859805e029a429c443087a213e2c285f4908b00bc040484382360e6408f483d814e39342de471f8ee61c7a3e1c03b0f8520ee12c814f012120e604b803702e6029241ac2131c691e2e72685ba8eab1dcc3c5452b88c602da293c52b0892149a1c6c3d10ea90d5e1c6830f061a0d5c02781ef01de00b2209c0470825203e08687cb86760c3a3adc7cb11fe25cc35689668dbb1b743d886c88d9b1d6c21d43838f421b32012c02510590dce1b9880f06e220121b9c373070621e23c4c7b30f11208e0c287fe8fd7115422687eb0796148a409c3cb06860fc20adc15b069d202e18c8315034d1fee27c819902b91fde18e83f08fbf03ac0ae47d98f82029a3eac6df0e8b1ecc3a247c59c9e1b423e1c0a5080e1f0636d873f0e911efe1cd81188f7b1d3c3d086e08f5b03f417c47358f721cd23bfc12b0c0d1d96173848e8ebf0c740ab472d8aa6185a391c12b092e132237ac8a705f11bce1d485d28d8b188436246f1899e1492363c3c907e11b1619588e08d7f096c301c31b07e110ce2268445091506b61ea85f483130da46c84011886600446438602802310cc301869b0d6206b400881890682219c4b783cb07da0d7c1cf839b1176221a303c61f1c9219143fb87648c0706b400881890866218c3018d3106820f2c1f6835f073e0e6c48d88828c0710cc00888f0895f08cc0d8c3131cc21c220d6c4330022251a012c81f0d4e20c2008c1890866028404e8011030a028404f85330352137c27280f7021a0544012861f0c4222d2012c1ad004a06c44274025835a113400c8025084e027c04e81b1107622d445888b90256125c32287a30f4a1b1c35f87650ebe392426484b30a2210b420c8405119e230c45f853b1c762254108870f056a03a43e041b18142027432287a50d7e1c8c17c835f030d06b6199832b109d00460c484e50022206426f881d0866187c40083330c8a1e8c36387650d8a232a010c07902ad00460d8818909be1394219809f013a008400881ad095e1bcc0a5815302a2048431c86070a661bd438a80e9108a0ccc301812b0de2187c32287a30d8e1d947248511120e1acc4b747298cae1a1a38ac445089a123a37ac8ed0d6624e2303c4330a66181a378c9330d3a))) (q (q (ReplayFast.packedGroup 6 0x1d47734efd80e63bf2231c463081d3f063588ba09f7f0f5c0b44fbd81160d140ab4fbb88ea11dc26a4c25984a101461b4fb9839e227441c43eb85ce0faa7dbc47909153ed609984ea9f67017c216807e80bb01743864929809e24a41054bf9994a08ca525c4cf09d5291e17d87d7148d12c624b84b0948f1e943e749f793ee291c07d80f917f1291e5108a4701fe292a7d8c16f0dd13ebe0388481084d38fe23f8e3e9f5b0b9c2d04acb95922b2c2028ad09f570d041f6487390e6059a7d4c04101613e9e0078f089ddf11dc246475f86821d7c1f64ea785ca0fba6cfc04f023e009c1044d9988da106a4fbca21157603f4565499783321fea4cac995132e10144cd49eb93d627dc2028a0299ef18dc33a4a938a3a0dfe1eb868c86f70dec1bf836f17e50dde1bb836515260d8454b436586ee0d941b58b8a973709bc5cd4b9380b207440404a9580e210a21bbca9517120ddc5c94cf384ca3a946e54cd799e63bbc66b4cf39d4e33dc6794b9b84d636625c7cd9f174a2e3c1b08b9a9b3f367c5c9836d1715367e1b38379171104c60888d9e825b04c4096802c9f4b00ec0534eef84d233da04dce4f1ca211c404d4df980763bba6d3c1370059367e31f831099ef33dc6fc826b1b3d33de13282611b4d335e66b8cf704be3372061c06308da030a66bc26904c6099c66b4fa380761f642034fa180b202027cfc04f02311af61fa86bc9f3b0b3c38c8d309f37259c0484e8b80b23a2c3684f9984d217f42de4f97831a14927cac06308393e4e1e982aa9f23117c2474f8f811a023c10c8f209e6301047984f8d88f612323c9c6db0f25106e031841a8f6b00bc02c87b5017a211403f83c1024e0adc10884ae9f170bfc08c4f898db21b94053800101793ca602f841a8dd300ec0524103828a05b407581030dd239447278f289f0f08ac4224f85890e3a1a798c4651e613e0e04884e1084d175e10982368ba3174422185d69f0301ec3874f7f8a323a5a7bec4ff02c9087e016821f06413dee32c865b08b13de6007801d04153dde32b8674869f19541a74f7587320fb27b9c07109023a1a7b8c06b084e137c0464cb988b632e27b7c5a70ba93db632b868a816b039405a4f4f88ba122a740c099033213e47a780bc906b1b5436987471d0220d42044f6b80723da613680a69ecf09cc05b4f65894e3b627b1c4a71db5108602584208ecf050c3b3483580be1b2c3a6807f0102107419888349ec3169c2e74f5f8d821c92799cf3311c93d7622985d28edf1dbc3854eed80623bb20e8ce8b0d9100360e8800c9db3175c2e986591db13d6e02f8ec9805e3b2238cce510e313d6623881970181225e1fe88969eaf39447a24f5580360242746c4ff035d03860708e8c9ea712ec30b4f518b4e17da7a7c6e70d991f5601a846d085a1fec3ea84089e8318f47a04f4d8d9e02027a5c1a3019d3d2629d86169e8f13f422c403f807e15342054f4580c611b405e4f4389a6109a7a0c1fd0619225e23f88969e7f0a4c060486782ce219c0b14f3d80d61d8279dc06b04a539be2398e6e9e730c7c1554f3780e21d861fe87609e6b03ac78743d18cc60f443444f33879e059a798c0e11e5f09ec05945598a0614042ac856b0c2d3cb62f18f2b8f221b92794c059086d3c9e0c787fa9e4b01f4179822b04053c8e110854103b1398e2d28e62925f09144974f2182aa05341904c87819e321c7434f1f880a23da78ec2a5054e0c8278dc1a3034a0c82643c3d3190d3c6607781669e2f11640b3866506b13ad636586d310dd155620784110aaa3ad278ac3210c961682789c1f300593c4639082f69e1f064427c815c9d9305cc7648eec8fbf054c3ef495580da01bc1904933833e24ca41ac21312aa20d23b3c497098e12c430287669e1b18cc325830c9e17053c4b34f09803a0822783c15302960c82782c19703913c0e77d8f0183923bfe38086e29d53010c7544efd80ea0c8277dc4711df510de0c7843701793bee0cb80bc9df3132c2534ef780c611b40c7816f1deb02f472980a49de716942ee85ba9c7b169c0508e3c90cf0f3c4334ef180b201fa777cedf01493bb60a2807e84a711fc1294eeb8b0a166a774c4650502012c05b4ee78b1210aa772c261014d3b062308ec09dc73b746984ee1823218fc08d4edf8f82102276ec6df0da6029a76dc5ab1db316a430b4ed78232046c31f830c9dab1074769c2910aea17d24b9c46112e51b764b786dd00f93b4607884a69d9f009c10349738ade23a23dec973061d048e20e87bd1a610476091801302393b3628086169d970f344334ec991f60292763c5a704ea174a762c2611cd223ec42c4eb18dbe1b84369874507063ac442c4ec39ca634c2760c56119713afe36f86d301513af62b0878e8e5b157c3964ebb887a112c2e9472b8f061caa75cc06d064125be239896e9d6f16ac2d48eb5897212f430b4eb38e921b6c0524eb1807610b449e81df08113abe2b185d29d5b18dc33b4e95828212a40814e918e961b22746c04b04e602ba09ac321026a04e40164e8b9ca202f2735c63b0985398630085c09cbb18542b94e3f8b0a109271ec4831cd5364626784249b0710b42034d7989ee05924b7c0591cdd1ee60eb87b891ff13141fb45718b0e17d22aec55d0ae2185a472c0ef02c521be01780a4909f38dc177483b88fe213a3fdc0590179) (ReplayFast.packedGroup 6 0xb286ec53107c6073282bc60120ad3c3e0b78f0e85fb0bf41a54e859d0a3f2286dc57f0b3d436619b83209b1f09b46c750d78a8a1af272dc0451cb5435632584f29f2701c424084291ee608947c950d38c96167a868c4c10612047a788c64b0641016e02d8f10914706444518f3488d71694235843a9f871dac7e150cf87961a32866c07f0102367e0a0822b1b3d3be625d8ef89cc319b473044cb8996185a865c66506b5432633f819109f2144a77cc0f11df1431e0b5811ca18b3f6c3b650c3874a0472860c7611be942fe0eb8542a17b094c6e850bb87c619fc35c45bd8b4a16f285cc6810cd142de104802702413c660bd8f18952b120454a47798c52153e2a78e350d861de2857c14f215d1ec602287b09e730c7479c50b5830202ba126c24d047a0c82859c17d02cd42c60978320a15f0c047cf48c384ce230a852c045049a4292856c0270405428e15387b2a11312140d0908902d1079e1c181e68b83428c2e050ab87c614c40e550a9848a161c2cf420d847e0832853c5870cf5429618082028def051479a816d01d61bda851c2d30f121c6a35dc7370d75428633f8c3ea13f03bc0be8f9ea0f713fc83d4f938f363e4c7b9509d82f6409284dc3e305a542661ef81caa12f0a7c06983c905d942560b9816f1a5d3c4e1008f129d9f081441382f09207004c76748d5814623544815093831641ec0c34f4b80da3d2a848c1a1211f32bc00d8168990f110422985d489df01bc64341a38a3a1484277413f80da068c26880ed029604fa834c43d20d13ca62358f28a11b0c0c4948205028208ac0414101828a3bb40028100a117033c0cd8c86a113006c06750878a6614a2842c0ef02fa013c1818120a107140c7665081899a185a83fc0170056080a83ec2fd040941ee0778168a0f311240b150778c7a0c3283ac13b064141ce1cd820492f711bc4bd50718cfe28527ebc30304093a062388e80886f05b421b43b18e520ec21bdc4711fad0d961bd83649f0701ac7c1479d8bfa1e7220dc46d08353f4630e8644949714cc5254f75805e3f42081c031020533ce1af8cf29d4b09a4752494784de251a757c3371ee914e613a8eae87f30fe429c4711842a1c42825c465209541be0739028a0db0f247d54f9588da3e5205ac45f01691f3e19587ce869f0efc1a74ef989f63be2835c485034a0f5406a4fe381ba3f8a08ac399022940361cd900c88c701342314131867604c23dcc5ad0f7141a622585d4a0cf28644f486a914351ef63de8204a0cb01ac72f50638b3616847c1858ea0c3095c073809320bf0bac17883c71f55417609781aea07b11dc81e505b88ea3f5282cc0e71fa9145633f8514a0af0f8c16742b1878e0ac282ac5fd0bc5414e1288092a0a3054404a4e6781ce399a827c4411f6d3e2e0a98f8a9cbf011472f41ad835a17c2804c045201119e633c86d710713f7e0278fde8a570134295504d828a0402825c283016522ae06e88aa9cbf039c72f50498aea23fc29250478c1a18c42c7859aa08b3c840485043808e399a820c475084d40fe3d387389f53038c7d4503d88ba124281dc109005940e62678e3ea06f016477d486387fe218a79ac16d1e6940d623a848e83cf01f400381e6a06715a4474503189ae1092206c4610ac2103220dc42d083540be0b2816901de062a816c4cf09d940ae02480b69e9b3d343a4502988b6395a7c7c06501b63e12781c26101553b2e0cb8f02915701944558f8f1fc517e61c98eca8be717e422585f2a04f119405b502581de05822f7c4d10a490ec6346838d07960ec22f5c5eb0bde1162811c62b05f14066315836920314086050809d120f2354483501f8a163f0a80ec63f02221f2a0c1c10d0305406e10a85dd1c6940660f182f6a02f0f4c15946558caa0d3280ac7350e41404e03d8238a0230844119500f8c4e0be2806c337201718e418648b98142027c45c50098492081a803c3d50d1940161e6835c9ed30e941f94e8b879a17da3e0ce8b10dd179623985e4807f00ec7b487c1007d3ad601780591d6a0202801c3390c7a07e41884435886a0572800c3c907d93b5619e830e991311b476a4435886a02f208ac63f022a32227ffc38300f9060e050809d030520fe284850d107d3e3e1e98f8e9fc3038c7f04ffd85a63a0c0544ffb873a0fba772c2cd065a0b3a02ec0391dc9016e02d805c9d2705ec7494ff992de0a4c38c499788e2265a38cc71905993fde025827d016d3fd61a2825a9b230634069430b86760c2a23ec47d1b2117962f280be9fe709740b580a89fe311440164fef85463dca7f6c151012507460e8807e9f0b0a8c7c24feb8cfe27d245ac00f1169179637287910bc93fa6235841c9fcf11d47f2c06b08513f8e03284949fc301047254fdf8606080a7eec07104a5156e2b6855b0c2d3d762208f5c9fb70ef4399457b842614dc2bd4fd9873e0fca7ebc197172506560ca87fa90e70284281835510e53f362368fcc9fab117424748e988b623a27e9c56308ca0a047384ed580c639443a58ed5017d108622f80e508413f162998eee9ee3010407184751ee23f127e8c17701553f3e22d840c9f9b1d2c7288063083602f47e5c4c51f2d107602f841c9f9309a40534fc78ac617427e2c45f116103ce07984a68f8b1f14052424787ce091c1784fc38256392225bc625096d3ea622f8fa89dcf)) (q (ReplayFast.packedGroup 6 0x43fc0a0845d08ea122c2d084dd0c8e109c00d800f023e03c413a82791e190f0601d8fa106620164236841b083a3d14698812904260f041898efb1f8503c676c80f11ec9326e01d80a71f461b5425487470812151464d82570086054475485a10036007408f8f0d04ea402264dcfa3095200ec05386d50e8e10242a2825704f2174402181511d52006c08f83a70235324613c85d10ce63b62472c4770a663d3a3dac29d0be912be6af80971a3e12bc0418cc2895f020c01d90ff10b201640a086d10daa3e8c728874b07061d1c2548fa1081208ac2a28efb0b3615d47ca84ae8e9314cc37844af9c5e3444712446798961ab460a409788ce0d7c12e9061095e0974233826b00760fd415a87490f6a013c12585631f8e22d47ae8207120643dc22e8e791db205dc04b80a509521b447b2874b098a366447284cd194d239601d80a50da2394402c8efb221643046f547b584ba119c13584af0e920ad422e81771bf215147388c9b211a366a3a4c03b07ea117468b824b0ac63f1c29c8ec7120643dc76d8d21192205dc04b80a509521b447b2874b098a3ca42668d1a895f119c1af825d20c2119c135808300760ad40bb8d1f1bf202942a286d10daa39441c184af049632b488587b51bee11b47758de8895f02943698ca1095e417c75a8dbf08da08ac6d8446788ce374a367c47103a1119e6af84670456090c12a91011a3a32a422e825d00763e8475a86cb02d605bc3a28409080e15142548f5d0ba219cc6b480ef216623941a990751ec9119e8808d1d1952435c12e845d00760ad402c84671bf2029475a85450da2077c73885d11ca242343398efb1db23be46de44678076097402c816f1ad203bc882854508121d0c3a48e510d9e3bec77881b30ff6119c7a785331bd9441622e8ebb0ba216847a7867309ba138c7b24db19dd636c27b2cf5d1ec944060418deea1cf054484f50d78ac63f5a82fd1051941347e0418d1e895f12bc6504f0b832e3d120cac043011e3c2c0494083832a020c12b80e70926024c82f825d219b13a486b85a0a17b213480f508b9cce024c816c0691e2b13a44904ecf86420a741778eb9879617da691c06b1d510a7614e8d22832b020c0ca82711d9d34960be88e4832b020c0738d250b62100c12b849301263ae435e819513dd349612e80831a4a3b3e124804501ce399c178824700d2019c1f283209a4b020c07385b10806095c04984931a4a3ae627490f89abf039c8284d2593de16dc4f94d2385420c82651c26f194534661eb8522996b05dc65a4083810632a256fce3705d50a561f382ee82f338dc78a41018a66124a041d11d01061af4125817901be040456f827105292b7e2a289cb1d9e16cc4e7410182f2037c041911d0d7a151401d80a70daa0e0c7d184a902020a562d889ef07e606562d989f282f34474125803b0106029c368874b0d7a15142cd8575052a06540bc80591f2a3b246a84179849605e20cac083223a092c35e85450b360a5401d80a70da239447d184a9056a161456f805921fe3bec7648141032a34446af4adf852a4474125808302f31af42a2803b014e1b5437683830b62028c68c827107e605e40c58add0b662b7a68cc20505e6445c6894295a23a092c04186bd0a8a166c2ba803b014e1b541c186d10e961b6439e8fa30952040414a8d1900b23e5486682f31c220e160bb83849a331af42a2803b014e1b541c18fa3095204042d883f31d72348a14ac03b014e1af42a2824b0b360ad42c28d1921fe37c40cac14300b21b541c186d11ca21df42398195052a02fa68cc24b0d7a15142cd85850076029c36a83831f4612a408086d90eaa16c41f98d191a4a3ae633683df175a27cc7538c1e9a33444c68c4d2d82e634d2688c533205920d6297849281074474137825d0496020c06f847b212e0bc441a8df90a8a16d41028eaf133920d612580df05d60a6c23d909702d605bc0b988351a7634b41238eb9211520d66e9804f0496037c175847b212e027c1818fdf048e41fc013801d1f3e033c097821e8107092c137825d056a00ec88f80a51bf21b4436a85451ca20e0c37688b5010642f4688805921ce3bec41a8d430ec234fa85ec25d1bf2151445a803b014a09bc15a91011fae439c6ec88352179447e12e81731a8205ac1258d1d1ba600ec7eb83031fbe151401384091f3e1d240a086cf1de144763be8d94a1cf1df4846c03b22150406138908c8107051404190e70201446e3a586d0a233227405250a780de429a88bc173020144561e5834307d90e1633683df0709444e33685bc97f30ccc5fc50718bf641c2888c27105d1443e3098674a21b18d433a510b895e02920e8c05903a144261c78166a20f009c00a8120a20b1b2c36f87b4a2071124220848e906b00ec41a45bd8bf616f20bccd2302f2344a880cfd71a3120d62368834a1ff216447d8ef09faf09c47eb44af88e6016436886d51ca20e0c05e80bf095e01fa87ecefd0ec143ee8418168a1f343d431a85a0a1ef159c31c8204a1eb16842cf853b0ae512be09383c1052b0a5425750f382a6130427a50f180e2109a877c16f032242aa876c3d9039d427e181909ea1d7191c18484c10c8143a62538894a12313fc84850e784560bcc10250e582a21ec2871c64b06954386216893c8fbf013c3ef4f0f92661eca3e2c16f0f8a3c3a86fc40103ae) (ReplayFast.packedGroup 6 0x65c3674e779ca63bea709c03b1dba3bea65fc1ad1ed9283e01a8edf10b1048e031846d024528060cb8c6a93b7085c01649d78a7e00b21b5c36b01f2408a4d6c65f0d0d1cce04f84871ced035e06b845f1cd907ae1d083f283cb00cc03e400383d6000c0f2423b8e2e08ec336804901ca3b1c6f7471781ca384c6e942fb8c1618442b942d58a3a06aa11dc0e50092384c76383f30092117c07280b102d6392c70982b50476285c50986990d66286c4f383cb05ae0b847578fab13ae435c4ed8987042218847c089f284773ccc07289f30842384c78689db0092117c058816b1d26392c07b9035091e124c23b847b035226b411d8a0b0b2e164486b8a0f05aa275c16b89e709d206e44c342d5942617747f684e909ba261c500807b0533106465f423b81ca11ec23b81a9135a284c15a823b21ae0b54170859513ae279c50783b7064a08542ee901b0f0a1c5c3998193053108ee315832703c20bec39286c1047601ec27489869d330394777428383020a0a63dc31b062a096a5fac45f01c63f125f9c16f01361b447d846f189fe1bc25e0c4770915124622e84909777024c04780691e412c761fd8f470aa925461538cae8acb140c280856485071194141902a92830a944994937879206ba424c6a118f50e061c0837117e5210623d848a907f2adc15f8b00903f1a743508b76903b20744a889370a22210240ec83f1282142c42447ff903a1ffc285881e96372c6c5dd8b1d0a222f1a58dcbc1163614245914bc18a1614345e0437586c60df41ba8bf499c343cc74c911d187d251e4a38ce0a26b0c5c18f84bf02ad44b6023911f80d6024284bc1731a9533ce6799096a1ef117c89648b188b622c2879c67d223d124623c8490a14f08fc85346498c9243ca875c56721d5434602790d09b1f09a46c746f780621bda123c271048d1e76239879c9e67117c87b465581de3cca1bbc62d06ed0efe1df86549e2f028478b51338cbe1162549ca93200e034a233c467189d44c60738100a25f1b7c369805c91db11dc4764fff845e00bc02e87050daa001c7ff489d913a1ba2091c5f70be20a442ba8122a12f3a946eb4adf9f0a01b4151909715bd44b6071848ea1a706b41544fcb8be206b44704f9981b23f5279fc4d71f5d36662d28f98991310b4644483b84a6161441d807305ba434c14e44bf80a212fa635c4731e7d232e46586e295970f8c5654c6981be1252613cc69184e30a43568c6a984f1a4c3508c2698d3319c611869718d1030e220843d01863f2c6cc512b87aa1a22894c2250641449e31a88990ae54496009801b011d36be2888daea24709841348db6a243447474c8c85a23a321288fd1211d32447488f51218d321a843498c40990b1ab4642511d8d661a7488e511f8d321a4461e511d8d52320a88bc6990d422e8a759cba1179e1a5c5e8474780761d1c055471980763acc20540bf8e3202fa25fc4bf122d269e298867f134e0dfc50343558a060d52885c4830be944268498f7ca20b01ac2148593011d44062fe88c2a1ff0684294504b8082412a87bc0e51cad43c62168fa29ddf14cc77750d7951a02b44dc50cd82fe3fda55fc18f1e890dde19480fd05f50d961bb8365157e2ae41b18aba957f0dd41b48abe98f3433486b8c2f0d4231e286bc69f0d6e310a866c6b30d621a6461950b5809e0c0c10550b38d22279a846c5a90a85422674383d3019d3c260228f090121146e28d851708b13bbe22f8eee826f128c09b80f49ecf012c7b3506187960f14334415d8df2057282fc5850b3d410671d859ea01311842b085ce923709fc2b1891a934b29bc05689a49fc73f8c0dd81b3159d3f8e52681b714413d5e7ab86d09f8716442784fb989fe42227d0cad906da2afa7c7c283204d3d6e0b78d809e970c5c18d83ec86ab03bc1aa90b29e5f09bc8894f0b8c7a185a35cc3df0d713bc60b78d7a9c2701247094eed8952118a775c1a101a91d1e3a386d49daf15a42d04ec9885a3d6a763c4651e5d3ad627f81a102c50fe607790b283a7074c1fc49ab942a2a4c4d54e8d84ee05fc05a4e79866608ca455c0471155397e43b81e111093686137826d1b41384e13b90b49b6312147a544398872144a3a3c747081534de0b78d8a9a4304bc76b4d1f82de35a24d9c1731365346e83b900b0ba1036e7f1829b01b611ec7c782570126124c274892109be43c25cdc1e10d89251e4a38b9a9a2f05bc64b499d933a264c35089a29a2301647764cc79d1a059a1d1c3a3023d2e6e5cd8dd699570814481910893b305dc709426b84d6375a257c06b2081025e01d84af012e095c22e80e7206a416472c8493012632ac12e89d899570bac75d855309d238e42cf49ed843e088c19040979a3a025c65480591d9126ce0bb8d4a812f025c6a044af812e12bc12b80e71366124c866809293b3029c36a87470812151427485a09367095c073825d05d60bc41e3809306820f64249852f0282020c4d989d902e63ee24ecc0e712ce397c69b81df03ba27b43ee89d8895f020c2578cc299373c2c66344af812e347c02c8ec9010635121e0c4750915025e1e084af012e326a1e0c3c11951329e3688e5119563c2c65343c1895e347404b803b21fe216436886d51f4639443a583830782344447280591df6379a688c03b012e347442c86d50e8e10242a284af07063e841158fa30952)))) (q (q (ReplayFast.packedGroup 6 0xe6465244139a1633e42a68cd884830d440c1839707320cec25b880f02ae104c4148cf9137a09044e1818307320e5c25b833b02ae20a41a88ccf082633e46c4880f070e0e6c4cd89eb09be26a44e28afb0b6e2be24e2c16d13fe334c0b28f7d0a063a5c684851113f926a659c8a79167605b466981651efa140c74b86911679266e4d481b7133509064e1818307320e5c25b833b02ae20a41a88925079209046788a75158d270e0c18399072e12dc19d815706a2104c40789c9105233e44dec54d155e3362120c18307320e1c12080db002623724a6ca8919bd20a602080ae896f249425b8dee901f0cec0ab8351124a060c1cc8fa91a151e666e3875d84c6365225bc33b02ae3ef40c1839707320e1c1cd880f0c6613a453684e106220fc448183c90796058429384b71636390c6c3816d1ab112de19d83f107960f2429383c7096e16e43ae8b6d129a2fa225bc33b07e20f2c1e48527096e1d7463744b786760fc41e485b5096d1d762988dec896f2bfc6398415836e2cfa1a8c4b706a21054407454982e6353a20ac351096e060c19d83030b42022c17386be819b0f241e380cc84830f941208bba810710b40414351882a12dc0c18399070e0e6c1af8549133628244fc89dd1416186c32884df02de27fc1a887390e7e05cc258454983060e6c1cb84b70eba20a42a4475d939a273c35289ca882b12dc0c18397073610544e689cf0d4e271a20ac75d096e24940c1839b06761e6470d8415021e104a3ccc799105316e42da8a128f33280c50486a714151d7625b8183073627ac4fd85490b721a9c5044549924a37ba25bc33b1052055c0c1839b10522f042708925072e0e1c07b810f0606105466389c1138a27244e789bd1386125c3118651080a12dc6d48e1b0eba15243cc4cc7924a37bc1368cc6978320a427084e90c66060c1cb8399070e0e6c19d8157021e04245e083e505ce43642cd85870b060884113845708aa3e5c1d887eb14fe3b36223843f09152f060c188290676055c18184e109d2028c492839707320e1c1cd883107920f2c812852715ea2c6c4c68e42905320a4536c63303060e5c19d83e5048243645e0829a905318cc4928183072e0e641c3839b067613a42708151062201146c4808b1206075c7a390d907920f1c0b08527212a14244148e4314da3722721ca9b15421a545514a6d856e29b26c4c63303060e5c14d4a75849a29d214dc33b02a22abc188427584ea0a6c46e81ab090a13ba663c1830676055c1818d94994b117c05b4bf99b2a09b46f74aed8d4e1a545ea4ac7a246342c544c26319b12a1e1fc83551d99115e22b8ff088ab1154227802c941b2bb42d049fd941a27f420289f493f727ec505840513e529b65478a8d151229b454385b90a2237ca49bc3c9158e24da5e0c08903ae05441884af5a246337a576ce430b3108f611e81d6958f036c1f84aaf84a229d645a8e5a932b1a9c4cf498d9a1205bc6c3492583060e6c1cb85d090630cec1f8415b877a056a416c5291781033603280cc90532adc55a8695155d206615b898c9013187c3128b02900b0adc4924801960629f45468aed1dbe2b9a38acc7b0b4105c66eb81711b11060e0c183ee891b1124220848c8a5310f422085288a1b0f240d54223878e088c86c444d8aae1a943488b0088471a9c57f43738d4a108a0ebc1d5040d060e0eb90210e2a0b7c17282e703ae060c222844d056a29d480e833b1032200440483732016076c245830b09d220b21b9c829100a115c22283730baa143441847158e2a075a492c21117f10c2e1088e790666187c6524275a04a059c7b188dc83af075c31e86331f5a09d2184ce370b4109d60eb863d203a09d4185810f082a0434319863914ea16841708e370ba202bc1e58cc7132a249213ac1d70c7a18cc1848275101f3ef42d04275849616842cf81fd1e420baa0ebc33b061e05440eb42738ac616820ebcfc51f560f1c1e5831b06760c3c084830d101e29d480e83d9028209cc66381d70b423b5c0fe856307e609d42978925158e155c57a8371153a1a4c5514af599ea22740e7492587e6155c707866d1c35155e57f8b030d322c1a13ac30d0b42158c1f9827488472c0c3588af484eb09d423a8479124109d6245843f0882110c2fb842283af29d47d5833b061e3f14084810f061a407427084e903ae09d42a1c5631d763d3a0ebc3cb06360fcc492843d0892112c7cb81d70aae437c2a18581040e01dc1728f8c924b0f2c492844309152496492848a9d273304711842d1c3124962208f9703ae155c10382e5092509ce19d830f0212043c407830d203a3d9c7748273087a10fc220844307e617dc21184e11f2e075c4924423861a16842cf89211d26155c2118f96958f2b045618699158d3f1619d824b06193d8e22484ee9b9f17546438f6291bb0f246e7437386e6223c46e836f10613e5e25386690c2d3d1e1e590d89e430f1c11290d89b9f2ba40d34cc78792409448344138826055a5bac10d03152bde1378dce95df1a445ba4ae9998e058253fc221044e276a53ac3c51f5514362db8dd68a1314242858ae90a222bda285c50d0a162bba284ca7714ea142453f429b80de0a6c0664eef80de276a76fc12b0666181a2eec5dd0a9d3b7621484d49d273c4c83b49db821e40ea10dc21b13b502f604c8e510e5e02f427b8f968d9f) (q (ReplayFast.packedGroup 6 0x83c08881830606021c044820103e618f41cc8387073610cc4168133043f3c4c22b8455043d04ce27581370946059409984410781113607383f088471ac421143bf8306083c088839907360efa066c0db019a0fc21dfc9a1133e1a9c4cc424381120cec0a887dc843f19a4431420f8112083c80181510112083c19d81f90d7e090c19d820f030602240fc86bf07ca4362107c33b03060e6410783bf02ae3ea414d821f0a6624da10fc0890c7a060c1cc838702ca14042818f49043d0efe26f810f09ca245c0c183030212139408880890c7a0e5c1cd90f508ba373a1a6c69113750a5e1fd843f0baa15ca10fc1110b3d083e107821f03060e64088833b046a267a10fc18307320e6c10f8a8d0d4a2a2a10fc18307360e6408884e50676083c10f844d078e0fc426f86c30f2a141c400421f8666060c1cd83990222139419d83c707e2113426f86c30f2a141c3528ae315d61dfc53d420f83060e6410f8a831552060c1cd8399156a0e1c552865102222acc30d835f067612d43d18735041e0ad41f883b30699083e272818307322aac0888ab307362ad430d84b50f4a18143d18e9f0676083c387807902ae137c07b8aad092e12cc216872314de1b0c14b420f87360e6455a820f1e8e0a5e3488ab6843f087c272811103060e641c3839b06760a5c1f883cb07770eec2268afc877711342ab869316090a5e1af82b507ca15a43378b03158a2b9c546880904220a5c3d184b4852f0eec39a8713088a0efc14b864d0a162c1a337c5b70d4a2b9456188090ca23a8c39d87b70cdd15a657e8aff151615a425a87a30e6a3a8c3528ac08a171764344421f8222060c1cb83990736087c1dec50b153908d61e382df07e1087e0c183970736087c5e7821f0222060c1cb8bcd043e060c1cb8387172e08d410f8183072e2d34328862503060d7c1de815b0e721e9c25ac3330c890ef60c18397077a1a445e843bd83060e5c19d86c3163d08d6272811103060e5c1c38b49176a2e541998651046a1a445dc423589ca060c1c38397172a0d7c19d8f4709be1b0c1078bb116320ef40ad812b0d75087e272811103060e5c10f82350d4a2ed211ac33b0306087c33d83cb09be0fc415a86c30d4a19ec7a3820f0c4a04440448183072e0e1c1af833b169e2e645de8651092e2c840ad87390e761bbc39f87310f6e14d433785b1096a1f740ab81db00f208d225ac63d01ee0c0c25a84030ae51b0e1e5851d126e1a2c286835502ad19ee0888183072e1a943498bd4843f04440c1839707362d445e9821f0d322f5a10fc183073613941cb8bb702222f4c30f83331122223c19d83cb1e8e137c1f8820f177e0ad4387864500f21e8c0ab86c3021e042453f8bad043e2f2c3888b868cf302240a890028ad3187c30d8c668a172a7c3528aa0888b0eec1a6411189d2044221ecce704eb371c1308d94822309d4088442b9eb63402120cd17191d088e7788cf8822310ac1118183011209040888109060613841cc810f070e4094285843d1e9e060c1cc8397011209040878303022213841118387204a0424215850b087a110429284431bda16442fa8569088a0ec458d45698112060c120810f0222042418184e1044610ac1c38399204a117c285453d885a388a285c399073618f41cb80b71b9e103c2c8857305f614f4222850b131a149c1e5910b0d11142e2838e97163511165fc8ce68857088c0c1839b072e022431e82410222042418184e10a16043c19d83c7043e027405084450fd622e44c68dcf081e207417d868a8447060c1cd8397011218f4120811102120c0c270850b02a20e64087833b04ea15a47908223043e10ac22287eb102e1ffc2078e928ad30e641cd83030c7a0e5c65286791b9e122c23c84770ad119e621e84410886117429285910bea15a61d885091b6a3424721826d1c5d087e1e38223043d142e1fd8401087e373c2b9446b994a03a213ac183070e0e64120810911ba0f2413a80df106109060c183990676055c7d4833b030602243ee900309d213840ab8241010e19e4435839908d621ac3ee83f1079215a4293852d0a123862235c08920060cec3ee820102ae142c0c184e909c2090406e80870cf20e641c3814105e611ac23c848b088617dc79085f08a1711d47c1446b87b2142c4078ccf007a33c433d86df08d6021443c8cd2901f0a6c2358cf10cf73404664879f1a1911ae1fa86df1a02332468680990ac6342c1f8846b079235e2285c50b02e600ec6ae8d131aa219ec36f86d30ac635247e48d5a8cf71e7c69c450b8dd21b4436b8e510e02073c0e3818d0a16149c6958e051c621e7c711467987ca0b7c86c85910cf514b62a48cf884830e641cd820120060e5c1c380af177644941e483cb07ca05842b182410537425467342418a4e14247218df319ce08f61348dc6820b19847394089848204440988183072e0cec04483e502ae041486c40898482044419d815703060e5c12080890c7e0a6a082c045047902be02580ae811309040888131095224940c18397067605047de84db02ae139404481d71e8e14b467381051a92356c13490d90792149c58d8d58820b0bcc01b81730cf20412296c1830482044419d815707323ea225bc441087a0f241e5852c86a3101463242758676060c1c3839902120f2446e90d904ea0fc2120c35119ce060c120810f072e) (ReplayFast.packedGroup 6 0x9e433d400b8016001c7278e510869177618c87f686f33e841b08379158916d62d384b188f217da21ac18f0869049e093817702ea333a232c46509622f1c34c8bc489631a7c3588bd488cb2f345e8869b1785115e12b859e86e310044eb40af823e0e8c78640018bfa09a4057829300023a12170ce77107108ce1a2845682b7195c1d08eac824f425c67a410d89fe121487f40fb87920f1c0694011868603ec0088be7078e0b5c1f8401181f604340088a5b0686049c5b58c5d04220afc4148331073e0e741c4839718c62b846088c0501f2202439087250e6a1b040ad8233166a0f244fa887907e1049e07d801114b60d0c17085970b2a31741f783f118a6315c1c483970792085480d8c11180a2cd43c283290fd503ee086801114b60d0c5d78dd301f6165c2ca8c5d18a6315c17a8be72036049c3c08c630fae0e6c1c58c0518220ca480c42f5878e0b6c1f841278c4616d410a901b0bba1e040f18737180a3a8c09340fb93ea004452d8b6b06620d0c0868dd3175e08d45f382f518c60bdc6028399070e2b8460881c11d46314439c84e309ba1cfc6238c490c4a03ec25842f78c4e07741b882f685eb0cc41d0839b15c2301407c81dd05ea0dc67af8816824f0e1c608410d88ca27d41728baf06be004452d83430c8e40041f68b35078a06cc6088ae106e20da46318c05104e0434093446586be0fba093c35f07de061c1f9867708ca09ec32c8539175e40341b48c04821b05ec73a909281ff08542ee401189d2314407f8c05021a0044570812f036e2cd207fc1270ebe2dac19380ff0686139c1f684e1188e0d7c624862d05f21c9c3b184b0824f1d7c5b5832709d231441e383c9078a2f9c59a8c110422139c2708127188e3124862901e8ebf31742748c510686139c2cb859509c2311c6298c5718921d7c40c83f08ebf0f1c1e48be7166a42f480d40ff89ce03dc2748c51188e03fc5708831074213848368fab0ebe0fbc6248b35078e0f1412b8127203e2f9c6088b6b0eda08441938fda906320c4631487985ce0b945b581dd175d20c662e84e90d563142093c1270256296c2708c48904331844108c2090533a9c4fa48218d66317240ec145148d206617389f4902f0adc808480f92aa0352404c329201d200606c829a8fff1f5c3d287ce8fd7049c7ed46f58dea1f3a3f1c5f1044a17da3ecc5a70be1132e27a84ed0c8e132a3dbc45b1f191e9e4b7829308e63cb23cac3dd02ee3ff23c5c78b1ed51e1e3c38af519d51e36194872a8f0f2bd44a6473b808e245a22bc21908ad1cc601d8fc88e4731c463986a91859162e2c58fe4801339442d2872f001239ba38bc4751e9d1c4e7e48e531cdd1c461308ffe8e1f11742e946cd86320c540d746c381fe0be22e4c5c30b9211621d1c3a3023506060c08ff68d7711d4882467b8baa1946338867310c5178610882bf1cf114fe10a85e11c6913e6299903c84c709a473187870f1a394436d8e6f00023f220ccc263045e14fa0adc65102b505764cb819909f203ac0ae86de8cf311dc27d8458896711742af84b30ba9179e23882930cfe179a337d0890355181622e8e708b1b14bc1e0456980ea163421445579f6e1614818453f8bfa3fe2293c0e308be395a285c48715bd043e22e810e8a130c0c48d44b38ce2185a251c3cb11c1127e181804f216d04d61e9813488af0f4c85844558c4e0de417b444d874e222a211c6331da90efe319833d062104f609e8da6821b04341cc86330f950526094849701fa13243f1814886e726b439485d48487046c08f8303030d09062168096843f10b420e420f84f63aea100c0e51f2107ce22f90348307394481b41578b4a11cc366413781ce395a099c45b11d9044622d810f81be39b2081ceed02050426879912118890386017883c819b0f8c74e4089805e022405340bf90b2393473140af852611cc05f408991f64382012c52107ae04ec345861309a9004619d818307360e1c1cc83970222083c01280af02ae043c181801108d60fc411a83c907961ecc6529025097e10f40448a9b15da2a82044c2410856088c2168ba9036e2c5a008c0cd015e0b9c0c183e5041e04441cc839b0022022468f837281134364012833b02ae0424044863d03060e641c383f9150e2ba4227853f1ddd03360c180250676055c1af871719cd02be1078492810f40fc3224025841e0444044863d03060e5c1cc83870676090c1818201015e021c012809d016e038421f844107e23c4c1e480cd02ca04dc2754025815e039c01240f580761f642054025815e0cec012818304860c0c044863d07320e1c1f883c907960efc09980cd893e087c07a40af804a060c12183030cf202241cb8399070e02bc06683c903e6006c1dfc161053507ce100808e819b090c04482010cf22eea012c33b0306090c04482010cf2083c1cb8399070e07cc26d8025019a023c89288dd00d23d1c2938509077e0f945dd43bf87e20f1c6e489911032263a012c33b0306090c0f98089041e0444043842307320e6c01283bf10423c4a211c387060618f41cc849f01ea087c2264373877e2bcc1b98af0877f108c58186ab15f9087e1e481650986140c2ae41f38676060c1218303041e0444044863d07320e1c1cd83bf010e13ac22683c9079600940f9813709463df40b285031f763d2476e41f3840207cc31e821e8267))) (q (q (ReplayFast.packedGroup 6 0x244c48788e702520b9c17a867907e2226c45983b3042a1e3429f40fd81fa004448f40fd8ec6247448c852f0e4a114400b8447005213a43f284e30cd21d9449186a111ce0d0c33c82351166047c2fb889b01fa177c6a347658c5e20c23b1c6430b4224640088699123e248c3afc63510611c26496891d080a2562379c6f312010ee631c8616876b0ee41da88e28ad315a44eb46c38232130a360c637106119e6228843f0736209c806898f07de14e40f5464582420a6a30dc40107fe3c2a189c31300222412196c011065a25f22c5c1db138915a62978828899318c44d4400b82de002a25ac0351f65125e31686c287030ffc33c432986521eb21b5c32906d50df61be8380886b1a846424423807610221c3c47f0b150cd619a8854866711d421443278c3e12d217bc4791e9d08e615290a6842311fc2b440118cd60042105c0312099077e0b688a281f3059c14d40118022125c196831308020ff40ef83cb0416247419383f1067e0d0443687f500f603e482088a881f3004424b832d03be0f2c1f8833711920d043fa8313067e21b419183ef06be25a415f821105ee08e449b870b1ff61f5c07c882e864f00441058969123a125c47d8451087e005c00f83fd064e0b9444685d50b6e37a42168e6719590c9e00887d28417125c196801103be0f2c189840107fa186c352891904160ad419383ed06be108c43483330c8a1e8c39a8387208220621c3c7d105ca223417b8ea3118e0e1c46d4423892e082c21f84470ec90c9e20083fd068221dc3f88f810422084c40c8e3b12c1082e3528497065a00440ef83cb06260fbc1f8835f06820cdc43b87f1118e242c3e789370f4a0e743eb87eb01f303e440441df92f21a944b8414982563f6c3d740119d9a138c24b8343065a23ec00887f707da0f2c431863112b902ce469886510a2078c42540119d9a138c24b832d11f602cc211801112ba24d446885970b221374274887512ca250c3fe8327029102ce1af8ecd09c6125c1a188fb079621ac21a86c103be02c405980ad1d5e08d410589bd0991077e24b8ecd068621ac360843507960d7c228843f088e123c06f823505ca25344c884e311f600ac00b8029040e077c75783bf09d2046a0efc0170056081c0ef44c98e121d7c202887f1136216c26488b283bf1c243af8405123221fc04b885b0b66077c66e475f9142219444284c911811c2642f889f1102132445b46c189c623ec2cb82e70f9a1f1c20287c88afb251449344c9864e0bda24bc75f062623ec47e86ab11e6138c26e84e911d623bc3f088e7080a125c09488f70b2e164445c885711f2132419882130ed21e0c360857d0bfe404a196c67d065a1c244cb4387866e0f141c383ec8e131a643498974865b19f4196870909c61d8c2118781119a23ec26e84e9127e247c3fc84050652256c2cb859110e205244b1442389c6108a3c0c6930e12138c3b188fb118e1374274893b12321fc44ab83290b2e16444348961029301ec20c81488ec724c4349892a8e131c24349869512911c264b6869f129d19a648884e31219108e228844f002e00a4274863310c619a41e283871d5e046c211432d8626241434988fc86270c4c33e878086270f643af831312fa10041ff89dd0b2e18c42c888711d56258c4e1896d065a0b2410988df09ba13a41da893f0ff204a438687090ec608e24eec31311f6256c4e1891f080a138c49843139386277427183130d5a27ac47d43138d5a10041ff85970c6216442748781125621a43f8896109ba3aac19682131276236c24b8129076a0c4c3b584c9083224624f5c95712312576491895d080a24d24eec3d90ebd271e1eb8e46928b10144a2495792ae101449548299052271a4ebc82911e5263e00b802909d2263a4e1c9c30d5a1abc4a449c99202130a4a9c44f0052059c48d81629053272435b86a112a5082e01580171052082a39fc9d70e7e25224ebc6b70d6a25a24e4c9710d4625224e3c9090d3e23f24e2c40107f607740ef88cd12b618f42b949bd88020fec4de49c3929e1adc4b649bd8c6215ca4d4c40107f615cc2cb907e933718bc7bb499792d225c4348896c932316442fa498f89c6046a4aac3c71d71253647690ce929710fc2238ea0816310fc00b80b105ca02da49bc891111b22343528888924b23344858974923714741c64901802e00a408c84e5024123ee1fd8ddc91bb18dc26148d39cbe07740ef88c0917324143af88fd0b221aac47c88f30832137447747638ec6247a452c4471e9d223e19a8fd090fb0f544728f6c90f30f5c157436186c20f7c469486d90ee21b4438487790d20cfc47e486d8d4a21b2418c65710c5115619284549053165c1014819914a22a435288ac8edb1db44b889690d3a23f23fbc451089e0d0c83083ec8ebf1d7c4b689690d5223f23c2c7851296253c35289488fd720cc41586a5105d1e163c2896d0d6225d23c2c6ab0d4e25a23b6c76d0d421acc4bc47818f021a84356897c8f0325c434b896c8edb242434c89008ec701ec3fc475f8ebe241435289008ebf1acc35689748e7f1acc4a542f5867e0bd239bc72d0b9d1c9e0318e128e4b111c21f848e8d7f08742c7467b98f60aa2313c33f0d7d0d8e78f88ea86c30d8443e8369115d0d861b1836110ed0db61b4836d112102ce21f801701660e740584625858a21f221ac451087e) (ReplayFast.packedGroup 6 0x12b43b9436d87d60db22c5c5871e2115f613f83031251130e309860b098515e6250830c8adf0284077802c8ad3434c2fa451f8502147a2acc0a10ab20c3229fc3130ced14e601a8f4d0811147e2b786048a3709bc6e9451984fe39c2273c6470b411326761883888d702c42c7445982e63572228c2651bb1113e1328dd2888f1a04091444587ae254221fd0490be909ae136826a884703bc08f44019d223ca21ffc6c909690ff627b830c87d7120c1f543fb890a3baa1f6c96720890fae27e85af06190f7e10a8e49109a15e21dcc3e307be37021dac69714290c46077865506210ece0a286ce86ef004c7aa436f857e2e0a1b6c4831ce60c32146c2a105d60bbc1f2828c86c70c4c28243618bee032429440118022172209ac01102690d6e00889ec827b004409e421b8022086a096c01102590d5e00889da867b00443994337802238f2198c0110a350cbe0088f12865b00442f5431380223dea188c0111e2d0c36008845886170044722402d802200b2173c27f1f8d0b963a2842285ab034c03683d703550ace203877908110a56333835a84ab095414a4299997e1f6214bc3cb1ed9093e78d880e83d713d40f584f2844f18fc19c8310844308845858b25057e2cb2110c22116120b045874221857a0b2459341b59fc606f40dc81b5144507ae31d849a83bb12bc7f38cb90e76164c26d912c836311ec7cc412f802203bc0248f1902c619540d786cd025e04e477083570231062634b869d142d04562838197134d03f62d285fd0f4d02ce3668d21035d02c60088221044e00b2048c01111c244cc345402b8356203a014c16f1d7e2afa00fc16f1ae5005e28f88e0802323ec00f83131d9a0044271802a80230f6400f80290796005c04880b105aa0fc41f7801111220cdc19f886d06be2492058c017003e1e12048c017003e1c9417382df05ca02cc008809112e9005e00f80290022204c88a894b0e4a0b9444880b305ce21c42c582df115a24c43fc80170662205c38587d706ee2334319839910c602c414b883281671c94228843f05ca1752048c871126222b4448858b0c3e2012014c01f0659005e00b80291085007e01580b30c5e007c7bb824f089e10fc223802909160fcc7ec81eb0cf213240b38114803f18bc0598f77049e02cc2288017003e111c1fe856909d2138c26e80fd061616442cb89bd0be202440ed81b10312215c3f088fd11de23e403d85db0531062635083b50fe224ec4b0818910d106c648489430ffa21d44b283b5031301ec1978129042606c42eb40b38e4a114422388a5005618bc12784e3106219440c48317062a0cf41a18347061616442e585f101660d846e082e901be0aca0c4c725114a00ac32884e309d2005c01481dd0cf20fbc0c4811f01ca062a0eec8a50e4a00ac328862f1062138c12784e9002e00a418585970b96158c68d811f06c202cc6e080e50316049c0ee40b3816623f443482c3111102ce05988750d42215a127c65d0c5e218a08ac02b022a15a4271830a822b00ac31780fd087e005c014839f016e0454090824e861703f41b189570d4225720eec82b102a1a8441b41898052113c317840107fe185c32e816708a210fc328872507de02c41738ea70a72241c403880d100620440ee8188852f114421f8447053621cc093411587f6005c1ff802909ce1b0a059c2c90c4900ae08a80b30e4a10041fd8017003e111c19686350eda00ac17382f5067e0fc41f783c907420e7c32880d508d609442b9402b81660454392876d065a114422383fd00560fbc16f85f71e962482015c63508020fec0158017073e0e6c32887e682b70a4c095c03b1dc5045608a80b3087e111c24583fb002e0ffc014832d0eda18dc09584c309ca0e843df41158e1203f4059895d0d32255a059c11501661684392831302b60f2c17383f082b70c4c19f85a081670454228843f07f60ffc32b830d02b602cc31b8cf70cee1bcc26140b38166045407e89570d661c220adc73f0167195c186811501fa0a5c05988c1115e101445b830b0c6e195c18683fb07fe056c4e4430d88020ffc1dc430b918e1ac445e4297822a1b0438440b38cae045407e86c112ae0d8c1e586b10afa3dfc059424f85360eca095c72508a210fc75385d307e502ce39282f309e23eac732835f073e0b9c05986c4822b1d7c08a878502560c4a045c08b1fe904ae39283cb002225d4195830b11be04ac75383eb11220db429f412b80220f2c1798451087e0d7c16a85d5049e3a5c4e3812b108d093e1fd82fb20fe093c12583f082570cac22884010a0e146449f812b0d8a181c0ed89310c760a5a185c01108020ffc3318eab071a246c7bf863b0a0e211c49f877f12610b56008872507960b947fd8e650bba20cc4a987f903660b54423411580222334189861b0cc6237c31e896d12ea10041fe833707da0d7c1868f4103b607e444888710b3e0dbc1628e3b106622b408a830b12610fb619b83cb0c36198c46f864d0c7a25d44b6872508a210041fe85df1c7620641f683f1072e0b9c14b8871088a076c39c86ef0bc1177e19b872507e20b9c2cf453f921621c21d9c81b080a209207ececd12320ecc48e80fd0d32248a07ec91901fa0ecc48e87250d66239c173833f10d50ece1d9892300221d9448f43b381fa165448a834712321c94008891f09d21f942cb84dd0d42)) (q (ReplayFast.packedGroup 6 0x111a3cbc2b50f2e221a2abc685088611e424483d30a51111e5158b2b037e29da146c4790aad065686683b8829f053c0ca42498b5e111a0a7c24901ce11e472d90531cae01a4033814f08863b3a0cac0e704ae0a340ca427384a21c5c37384e904e521b6500879f1aa521ae0718cb090d335cc5f98e0490cb06347a28dc484cf17f4149826711861c6c3c4911290c72804717485f9c36440470747998f32415a42dc7d11965207665e8ef719311fe613c87f884d709ac40e455b8a02140c2ad8f5c8abb157447447a989fe1ea483d48579e021fea418c0e720ca09240228830906f1cb464848319cce20c482941f383e620da42ac5a520a90026239800886c3121c1b047e782fa1f9a097c17b025d1f6616f87d8890b14c42424797856a1e5a2b6c4530ad90ba623c82e883e7039c0f9451988ba1462011c3170045214622e8f6e81e71404079433d88ba0cf219bc45d066d04562ec8114825f028409744b389661c3a242c5ff2175093e242824e909b0c4c33a484b8882122a3c5c72d0e1d1d362d2826d0bf61e2a061c6df0e9a030a424d12f12dd207640e8ca084bf0f7412f82ca8dbb00cc02c822f0db90ac65f282b1183510a623a84292062003c48b484797ca2d541648bd89087065c0c78cd48fdf1fbc3e98a6689df280479584ee85630ac411a483781ca124c0208257211520ce12b80e72086024c418d02d0925149629288790a4520be4d28b109057192c49042b1862e0ac21e1c3c31c01201e4038dc0905309bc6e8482784da365a004ce51001120965d5807b14750c3e13f830e8ffb3ec40c787fc903f007c37445d782ea175a40ec26f1939206e0c78f011e4d20660b7886e902f09b41378da2902b0a0c6e0466780f62dba332c60d113115ae33286668ab311842b585589023049c0c589a08ab33b6c2ac47a3a0721e8a406c48100e2134c267861e8f47161423f82530c66006c15087a3035a17cc2298fbe8ccf199c18647e78fce3492056cb83154e02b44e9461b80d6186a404c4ff221101860308d28900f19b4703480584ca23c2401cf3b1a0101867128fc90da2394436c87910e3e018471247e984d21fa405347fd9ca631aa3cbc79719e633aa3f4c6d90fd21b423fcc6710ba91fde1498dea8feb0fcc1aa86748fe70a4c6f8406180c2389a3f8c2511e111bbe18386ee8fd73d5c05447bb80d61eea3f4c71f0f22394403046e7808a1b9a3f3c65520ba427a373c251223d143e1fa86e712dd002628780088f3b0e840b0450f8f3a143c635472b9aae03bc6c246bf8b321afc2d04711828a1c422f1c5f507a61fa22bdc4430ad10f0e79d8e0a80c309a42fe85a5052611cc13180011cde1e743cf8c6b1dca178c109857b00c20f0c39546e78dce055a1bcc379109230c23f2c4731e4d1f860cb90371dfe175a3ecc235078e23123e9c9ad0d0e198418647d18c7e05dc44e47cd94aa01ec5b247cb96be207c5bd451198ea2cdc2888c6c8f932f3434e8ba08d3716a42c7437598f20dd434d86b50d46320234dc37518f230fc34d8c3a884b133421247c7989630543508c508f7f306c62c869d18b9177e57e85df15a91ec662c8c5d0d22316a3cacc1b0d5e316a399d08302c918863598c4c8adb11247e541478c42051a182c56d06091c26355873286f31ab41bc45198ac614622f3c5af0e110ca631683288967154c259400981320022121c04f0485051e0a3881c8bb709943ca44ef8bfe179a0abc09902ad008e18f84ee8033094402280190046176c10447af8b2a15a214cc5a705311eb625d8ed08c23183430886768f4f1ac460e47a3871a0f342f9478d939a273c34889d08f0b198430b84a1093a13c2379c6f313e504f609e84d4860b0c14320c6730c8106460c88d27031e35f20c8c197032234523c1cc2d17860b0c5b747638ec61e0c35686b3142d1e0e4f286a513cd178619f85e08ebf1aac3af478191ae1a543538b7e8eff26844cc86af132512b63bf84ad15fa1ad456a44ad8d6e12b23bfcaf315e21acc5674779932a26823b9cc7518e61a5c616476d9dfa3d0c19043b593c60ed45094769802642b23b2caa3153e1a6c54d46c38d861d9435986a114311d96508869d14291d8e5098a110d52278a3afc6b10d6e310239fcc5f0d62316a39cc73915aa2a2c15e8ab08e731ce416082bf15091ce654182c9154d1c8e391873918ee1acc61847398d5a1aac3528c2e8e671adc34f8c4486f31a4c3558c3286cf0de455c8abd06ce2aea0c4d067031242cc4f2434d93720d344db472591ae2bbc5b8470b87ae0242384c4fd21711bce4f8869113e91bbe260811c8d9f067c4a846c393c6279434c89e887a70f5c1e985f6886b18dc3f9437da106058a1bacc791d3631c434e8c2c86d30dd45c7837d17fe0da46064109a1e6042467084350d4a310a360cc4f0d4a3132174c2a105d10dd61ec8375171d0ba67a883cb05d119e623f85a70b0a3f2a1acc7a11d160d62337c0750ad119a6024817b204d19461eb8f6c8c9b1abc5af463f832e05dc2eb463384a601cc77e8e370c96417a312cec11bf5187e33780ce8adf010c2b7461b80863c8c2b741e997e635c201cc0390e8e07a425488ce8bd717ac6724607850a17422f5c2611b89178613f907c8bbf1a7458045db8f623aa43e545d78a6242622e4c64709e112b63588ad68957097439343eb8956) (ReplayFast.packedGroup 6 0x361c0c7866d165d10fe22f8fb7009205ec652843f025e054c27484e50a0215b428188bf0b0e15fc30b8f411e0e43ac38a417187e60ee41f780490172065c81b86e30e0207340e5814102d6329421f81a902e22cbc5968601100d10fe02480ef025e3b840c9856c880f37b401e80790172117c0c08211032e37941ffc42d08da00d43fd87d517261b842a2822b0e9e1be42cd43fda06e1b843a7819708e200d4680842d0faa087c4b5837a827705f42298d250caa06bc82e813b0dde1eb444a40b385060124334828101650c163028e8910a10ace28180ef1dc2420c33b853b0b9d064e2bf908282bb339c2938ca8826f322c0a7803d860a00f46a78193014600f429682b3007a04dc70c814500b205747654193807a353c01e8cf9056600f40c942b3826e239401e83ff196e04dc23c82f720b200f42a480a3007a04dc70c8dfd07fa0aca1ffc03d026e39641ff80e3196d0ffe09b82f7007a11e46468cfb0a5a41641fe8cef05671bf4452403d826e239401e82b3014601e409b80b90ab604dc2d3845d0a8e00f415983ff0172132a159c3ff1a860ffc01e81370b4e11e405c843f0cde101c6a88471006a065c5c990370dc21d3c1c186df0e8a16c42ec8f950426352473482b2887f0ffc7998cce87ff00f41ff8137014601e405c843f0ab703a472c443f8b4e117421f8547907640d221fc43f00b20b84711443f817209021ffc547007a04dc22e84790b4e05141ff858d087e02742ad86790619163609b82f70a5e00f40a280591e66342414d8eca8a8f04dc2d3845d08f20284186803d028a0ffc72c854701ca19e42adce23117a37fa2a3c137007a05141ff843f026e00f40a283ff0b4e117423c80a1061a14042818059110a049c6848ecb0b1a34021ffc4790b4e0ffa01ec03d060b239409b403d807a151c64a83051ab22fcc6974305826e11e482c82f70a5e156c2d3845d01420c3427b8d591a9235440cb87d1095e0e1c0608d4b09ae137484186d1060a017469a455b826e169c22e847901420c346ac8d490e4e0974130855b1a69151e01e8c9508f243dc667415d8a5e0bda01ec13708ba23b409b815d0a8e0bdc297803d014604dc0b988390da20ff479d8e2287fb3944297845d08f2169c0cb8f5901820a4427b85b5061a02846498822807b00f4459800508ba11e42d38cc11072065c3e286d1192e030405083fc8a8f22e40ae443f817204dc72c880301d1057609b8e5919ce038c6544137826e05746a74137826e05742a38899006240e42a480a50da210fc70b48998a8e228c0ae8ce28a8f057469e81370a8e05740188549014a162e3688e51206e38622a3c13702ba33e40c9cf331bfa22f470c415d82ba064c09b80790172151c81c88ed1aaa117c2168cd1012e0742273c4e70c2d151e0ae8193026e162c2a380790172074481c80970f4710b4712458b914605722a3c1450a6640e43d18d04849338bc45e8e068327064c0ae81370172092403c903903a2132e04b8407885a34fa124c15d032604dc2998483006a40e4476845f199a10b421f82490f461d0c0a08e7f080e332c25487b90995064e09b819302ba01e405c81d1012e10b481c8de487bf16842c5859a833b06742f740c391da40e424180351a0210b421f82490f46030c3a181410f72101c25484ca83a30404476845f01d1064e0ae81371146141c2ec90391a0210b42368035028a34440e886cb0d92064c3a28e510e9610242038d310836087c2a383de8f47120c21684b511321b220aec15d1a811be62ba821e82bb05746f643ff99120ffa0aec13702ba065602c82e082bb04dc0ae88bd03290ece01a842d0765065601a847900f202e4678845f028a40dc1d9819709161b7c371842d0a5e1be43808dff1e6a073410881951ae5057679987a319a60a6c0ae47a3806a1e8c1d988c3885a340245ec145032e40dc77f90dc91670b846604137826e32a2450c0e9020104de6ee88a1116622f409b8d511a8a23144618d48918b352413487271a85230e398843f0da122f645088bd1bc923064528e22917b22f4459443f8a6611e421f48bd90721b4423c88b90a6610fe4768441088610fa45cc06305c237b245bc09305de050487648b38a4e339a457c18b024e0fbc56a443f80c611b4728874b1e8a34c40c68291087d0fb612880450b3616842c3864b07d904de0738479026e124c2218257012a05540a684e921523b3a456c0f30c2d22a677d8cc0914b065c85542119e66084422f809d08fe161471f90391f6e137482f8c7b055202442f948a388be23b2450cf3b1951208641087bf0d421a6460e429988f20a6214ad0cb052a0c322e0c6010b81227e22d8fb69137183c887442988f2116c2458585085122667e684531911030e221803508263404204846d0e861d143a580c31da6087a448c60f1cb919be2c2866f04a515ee07484790b0a094c81a80750af522360738492911303a44c5488788ba169c30283a90b9d21be13d80b486c706d450e886f14e10d661b1830c8167169c22e80a108f20c34281833701de05ec1ac80b2818311c472887570182144c148867d0b6902ce84e83d30165221622e8279192215b442886351e9122061348df690ef343443b8d8b0052389a43fcd0d10ee1fac71348799a6e343243bce3304d2343243acb5917b60afc611487188b23432437c141038a))))) (q (q (q (ReplayFast.packedGroup 6 0x1bf43748fa5003e09844c690ef1ac5044e031846d017200f423c88e508ba169c09d8151008639443a58d31052216d42fa85750afe0fdc26280c10fda0ddc18686610a0a24e430783a31f863d92060c5950b2613c42e784bb0869025e03b847911ca169c033803d0172357c171809711aa03040c88e17196e11b43e040c191aa1ba436886d70e020934728803b00c6322477d881c812f11742d3847911ca1fe413c860510a21e2c14c84bb0b261644174811909e221ec2bc4077812e040447685570a6600f477c80b900ee03040e8804302a205743dc825107da159c7cd861710161a0441640c1817200f404b8077020223b42ab8443088214cc2198ef908f2019c0518119018203b426885ef0a4613cc276818d02721a0432384a90c2e19d43dc857f0bea0d7416e82d905be166c2a28371022e044c1b283ad11aa251c3f587191c1904660a581531e0e0a742b840c1820223b42ab84430a6611e40d38e37105a0f7c340812321b607aa03bc10111da155c22184410a6610cc23c80ef033a01dc0e8804302a20574873892f026e0c041f790e280ef11e429988ed0882067407781010aae110c21991311c6e0f7c06081230b3e161c2bf8f0700ee07ac17d86810bce013c197882d02be0462091c64b0b221ed204bc1d5012e11e403380a30172048c0d488d5030e04f40748e571316110c0f48190827b019c05181d50246061c46a80b90352025c1f7813d1c5e065c0a7c3b914e104f60ea80670246235404b8ea501521b44728803d017204f40c88f451c2d04f61f98ea502a2010c05181870bb2053c12890e521d60ddc00e90af023612a407a854505161ef2091c067012e00f40ea8ddd08f2028c05c812313b2375c37486d10dae3944380813d01d2395c1018443044504f60c18151014211e410182710b5a04f4108418382a203bc23c87b921a208441014123814602e47528123051e09ac0748183138109ae0a8812300763a9405386d70e021b44154803b1d4a029c36b87010da2028423c85ad04d604f62d681510086183c2608647215213c40ec813c85530934138c4790e96394423680631a620a442fa85750afe0fdc10884c509821722091c03b1d4a029c36b87010da211e43dc812304d70844126ce110c7e388a0eac03d00ce025c6ee8479014602e40ea80e91cae04ec22181e99bde07a43688e51049a388c81b8cba849b3944111c063191222a20eac47903a907a601d8fc9103d07560a885d9017204ec0618def029f053c05181d50e621b5c0b8c70102e107560f483c282e310ac460414f80763bdc6c38d8f0e4d030e02180a3060609443f883770a8a04640618242812f11e401e80971abe385c0a780671c36028c05c83f302e206a446a8187032229ec53e85b70fd505c603381711b4232dc2c5885882e3019c01e87b902462bdc10886d110b232d4054414f88f200f405c813b012e019c01e8d5f1c2e02e40c880a308da32dc11187c0812f019c051803d029e05c405c809703aa27646eb86e90da21b5c7288701040610b464d42038c7e38a20eac3f30172025c0c1824d11aa1ba43688e510406235465386e88307075421688170305075613581d4849b11e43dc90eb049a10b441481839f4a1b440c18e22849b328c7d286d10422216c65e42118e963944077846d00c63d14698818d052243ec1c685f70be622542ba84bb11fe03ca0b8c067014600f40a780b9012e37bc0b8821104da08a66d6842d193d08467d286d11ca20754101d0370a7907566608727197504ee077813b06aa05f40ea868b0be21f8c2bf8f070dde0df430b86cd20ea12ec07941d586a60f4c0b04171807611e405180b9049602cc7eb854502e212a420587190e86345c7289037131905c61388303009e080c0ea87690fbe090c0a58f07053a0f9488840c382d612a438c406780ce3772059d09f210a1f9c272884a80cf02cc47280b30186019c05c8bf503a104de126832112ce0d6c0588e7d0451019e06180b3026e00f405c81d102a2010c08088ed0aae0574128806706ee3e6c0c390ae82bb0544021810111da155c22185330906057418c831f09a23e6c3d784f280cf00f405c81d102a2010c08088ed0aae110c241825121ca0fb41818377003a01a40338f9f040615a41ce859105fa0c8209bc0b9007a02cc27f80c3090614cc0e888ed020206742ab813702bb0544021892f1f36192c32490f4826f23b40808557088600f405c81d1090613fc299819d21ce439400e806909060aa414587a9214a178a061c03d047602cc09b85330185048e260908507e643aa060c6350fe902ce01e815d02e20ffc79985a708ba11e404e830d017202cc0d4828300f23f4c10883ef0ada161c2d3845d08f20274186856d050600d402c83b90182388c2168c890246306c59486c90bda063c0408bd9057e35d2060c28307720bdc29785a708ba11e404e830d09ee01e405c8471032e40dc0608b290dc61bf43b881cd0a2601ec33e8b0b0cf616d21ffc17102ba169c03c80b91cb203a441d82e31086101c1ff8d02880f210c05c81a900f239640748471206e1b843a78407030e241c4618a72880f09e442882990aea087c68042e39cb2117423c85a701420c3428085030ada1e2c396857f05c6139a0b8cce702ba01e401e80b9080e08ec22f8fb707de0ee41f9852f02e2375421f81a91c5e) (q (ReplayFast.packedGroup 6 0x1469d403792de1b7c369885900ba1b841c18059005e1c4c14985d9000a02e46a2825d056a0ab4699803704560b14161856305ce41cc5ee40378146438401b8d3e829f32a4091814f0da239443f2414f903232a20a5c0051a8104de0028d38807f013401f4073800a351a01fc005097e351a002c005007e32a201bc0e920b50016026814500b200dc41c86d5070601f40b986d11ca2393c21b800508ea04dc26785330ec201cc03a814b029e054c220845b0a460f5c788822b1496168425485450e3238720a9c5330781053e29986f11b15052e002817308e61f040c688ed08821d2209bc1951bd900fe02688390dae1c0400280951e7a05cc01f8e09114a38c201fc14f10721b443ab8e510db21d5436d8005012a3cf409b84af098a04ec01f814b0e2e14bc09e8a011bd904f6239813d1c09025607380951119053e00281dd1bb900fe1fa80051fce15d403c84170b4a055c136803f0a9a1df42df81d30862193c1f58750826f001479d86e7028204dc832806b1e7a05cc00288390dae1c040a78e0b0a623c120a7c8a521810536103830f041104de0028f3d10721b44728800520ca04dc6f6414b90c6381a09ec1970a2904ee6da8a011b3904e65868b67037a2d5a09bca011b8d025625784df012904ce3f780c180f62dea030c257012a0bac178814d02aa13a41e3912908ad001609988b91c46065c060813708e601840b9803710720b843e086d500ae001465d86ed01ce1cec0238e95011904de099813700c601341708e30826f013471341338266030208cc03d1bc503060608ddc80c303040308ddb00c2048c06081191bf9018609980610246018c08c82e11c0901860268123026605cc01b80b91bfe388c0308a0112e61b7c6d686d31e05048e0268df082330a4c2644117914a3bfc77d40c190721b643aa8403007a04646f28ec9022e048c09b8c9f198a0304661413790721b447288d31052205cc36b870101ce095c446852f116d048e08b8de51d92100c01e88311951045e08b8dc6823304644728dec823320e43688e51032e3d146f24117822e100c01e87f2822f20e43688e511a62100c01e8deb10721b447288a010f3e00dc08b87e91bd1045e22e811391da379a060c5a504da15342fd85ba815709947ba40a18bfa0b3c34b895e81370e447dc818480ef41e40894067899a03ca026c04d026600f2026c03d097e013403381731a81019e03b804d017200f40518067097e356401b80a1035206146c3818f1dee026c08c8e228143028c06080a108b611e465c81170e7501de01e804d00ce12fc055807682331cec22d87bb09ae0f0203bc1191a5e01dc6a44119806e0b8441c80050dae1f1438088a51ae502ae033804d014600f425f80b9023202ac0748e590246330a055c1190142028c01e84bf08b611e465c873b0ac212e425e8d5b1c0e225401b88a5061a1bfc28186d30aba2b1c0554119832e11c401e823d0f8202a43f586d70e02046409b88a5196104de050845b0e7612e425e83872106225a08cc8c11bfd044e0b1816108a62362033c04d00ce37b2081cfcf09c61682033c03d20de12fc23881970f8232541708063085232ea026c03d097e01340338113026e149c09c81191a82040c45e8d72827332540b68c96826f12fc14d41139e660a6a04dc0b91111019e026803d097e019c04d85270226330408ccd8702063562089c097196201dc64b409b9a1233c46698077914a026c37e4067807a12fc8378f3300ee3422026cded00ce05ac01e84bf08f204646738fa908c61e3c25c804d02261584091c2491ab5013601e816b0a5609743c785451f52065c25f8ca9206e1b7c37187890e0201341dc8531039a05146a48e611a95013601e8463097a12e4026803d08b611e444a88730aa904667998ce6818303a48144067807a028422d847900ce030468484630f1e045e25c84bd112a159418640c1807a12fc03b8f330181044e2ac8cc2818332a404bd0370dc61c040cb84710a62229442b81451a9101de0cb8471199e323c298814510ad019e23c806721ee3422033c03d0e763b048378cb908f2019c45880e31fc201dc272809303ee0a1a033c03d20de3cec033407782fe3ea2033c19719e234048558eff1e8900f603b809700ce00f405c80a30af500f603b803d08fe094c2c28e3f0c66006c0078425054206b442988951f6e0a3432384df0b3218f408f40979e7601de03b845d1cae239403380a3007a02e404b80e90086054408983ef0182045c0d488d5030e04640c88e0d0c4a0f7453841198146235437486d702e237fa08bc5a708f2117405080ef061a140c280856d0e5a0acc2e7844d1125030622e83ef007a395c05c8067014603a40a8804311ca030408b81a911aa061c0c8814e822f11742d3847911ca019c01e80a104e20c3436885030ada0c147f982b28183018c2368151008611742d384790146045c46a81870dd21b44728874b1a620a442da85f50aea15fc1fb84c501821fb41bb830d1dc2046c3308f52822f11742d3847911ca0284138830d0da215b4374816b0565044e03b8097022e385c033845d017200f423c88e502763bc428c8e57014603a40898dfd0da21bf40548261114a36aa08bc07708f2117447280b9007a019c05180970276146472b80e9022e044c6ff81190dae10ac3744119814605c208bc0a30da2) (ReplayFast.packedGroup 6 0x2e40718c9f0276065c37286e30e3e1c040318dad04520ecc69a82831b4a0f742ff82b080c736e46da845f013a11d43e9867f07c617fc86e8c5d00f60b42030c67f0a6230ca024cdb71b6a0124437816b01ca3cc464f805d80b2051441a8eca809308ec69a404781ca3a34744865d02d21b3480082ed05e2086480b40458502150a01fc04902f604bc05b403b8506375201cc427001e3e3a01bc22f04bd00a627e865f0619006603a85890665002e2ff90a0800f00c40a28f250415001602c82930bc9000e0548e4d1b31000605c80a3000200dc4508005000200dc003814b017223b422080031bca37741208ca8801341d43258308800f12fc6a040038a6611dc26787491a32133c77390fd1e0e4352000c00101ce0014001809520a23542001c0030002039c0029051111a353c080806109563562001c00101ce01340238cb90d7620ca000c00b000a00040018d388003002c01f80008007002c00380051a66002c001800500ba1b44728800911ca21b2004c00b1e7a3f9c2ba80088017001c001800100322394005802900721b447288f45032e372201cc2751f4900a6201803d00521b7c369815480533d143cf81971be9002e201803d0146364c2f58fa50da23944014800b1c5500a605185eb1f4a1b447288dc518d6065c6f34019800611740a88007014601ac6918fe7029e12bc79184cd0ade1c5c2c0877b0b2a135c00c8285030e346c08e401980323b6c30b86710b9d00661838640800f001c1398002801300142778d42800f001c02280030002100c01e82510ac616842cd80090c96191c13f814d0032009c2a0846a8013158c1288045116a075c3878ebb0b52418a003c00308ba001c0008039001200a41328fa502b61b447288a01022500a61498dd1089e04aa004c403007a11447d286d11ca2100c01e8deb0e4e00a47a28df5001235ba01cc0070002100c01e80391b9900260c6800880733704000803b08e6371477b817700c6359477a818d032e3724004c4770a661ea2003c5090007371c00380030012054400080a304d220143fe8d6d213e1e1a003c0030012000400382931f4a1b64368871f1ca239bc02b8ea9045617fc16640079b9600240a88001000e3cf437388690c363f9a003c00300023e9436c87550166002400180011f4a1b4472884730b4a02641fa872f09ee001c36c87550e96054401d8dff00c63bdc3938d311aea030c23b8533017a3584262854d1de60fda003c8651a49000e0008003000e100c01e8880800f0004201803d1b99000e0008403007a001c01c8e310002100c01e80090006001c7d286d11ca201cc7018db321ca015c0348d85031e0282034c009000e000c0008403007a01cc6d990e500ae380c7d286d11ca201a40c680a18fee02ea039c001080600f40018d9b00023e943688e511e8a063401d8ef70012100c01e8d6f00d305442998477213e1ea201ccfa50da23944201803d0e4e002e7ac87f71c05001e0008003080600f400481510dce36e2001c00100061534201803d1bed000e004815100860004201803d014600e47d280f50e0a1b6436884a9000e002c3838e1300060bcc08f80ef1aee363479e8876807308ac00481db02a2010c0008403007a3e9407a86d90da212a438383770236047c0b58039001601a4786817d1add01a675480691a462482004c001080600f40028d47000200247f38575000a352423980050526356c398879310a9002600080051a7200ec002803f001200ec00280630e26351201fc403007a01ca004c7e91aa900060028001097e34e40008cb90a8a12fc01f800504c635147608001800a34f46e180011d52015c01f8e6f0dbe1b943c4871f0f22002405088e51bc10286149847304d202846cc40098012377a000c0011bc2117400488ed1bbd0006115803f0002370a01fc04d007e378a004c507006e00240a980051ab63b046a7400988e200dc03c80e904d2065c7c487550e3e1e4409b8119052617f400082631b32002442a8ee50c461b4410985371ed608dc3b78550823312fc08c414f9a46164c7f34137800a34f40cb85b1009a00dc05181dd19721514131845910fd03a609b84bf1bf902ce7978dc0806f37b40a78d69016632a409180370b4a052c25f805908e6026405c8ddd206e384c1fa86df04da10ec6ca84f70fcd02ce6e980371952048c13788590db21d548894037806e37ba033c17d1a4a195436681af063e1db201bc037097e052a01bcddd00ce03a40ab803702be32a402c80b91c261f446e080b304e9057e01b8dc882af00dc09b40679bba03a422e8ca900b2048c2398ded1c26065c12e87c102d6019c4d980ef02ad019e0028d41195237b481b8ddd01d2117405c80b306aa36547588de5106e12ec033415782ae057622584530621055e22e85d30baa219c2818e8881d3053c6b58ca9024611cc0cb8d1f0f8102ce3f38449016500de01b80e902a712fc6ee40e9806e03a40028d3c81d3048c654803701d221244b980051a6903a602c802f0e2600146a284bf1bc100de0918ca9006e054c4b786df0da6216405c80e902ab01746ca40e9856a028c227909f210a1394074848d0fcd054e654812312de1b7c369885904ca053c6b38123195237b44b786df0da6216412e86e902d60a4c15a85d901720ab41d8867f0bfe2fba01bc03712de1b7c369885904ca))) (q (q (ReplayFast.packedGroup 6 0x147d584df022e3ebc09440058002043408c847b01be048c002803b0012043c1f980d700460c8471b864b025643d417d88910c7a18ec345834b09e213547b982d719ce146c3c6412b821a1514002803b021e0fcc06b812b0cda374a095c00101be046423d812300460c8440880ef06021f7c7cf84a909ae05ac7d781290a16097467387471bb90436000811908f6037c091800108f6037c011817881af0444000403b81ae0002012c2ff0075002600080df08f606847dc8533021a034c33182a32255001600080df08f63e44000847b01be048c08781190046001479b8a951f5e124c3cd8f731fde137c80380090002036c65485931c5e38cc33f8989137601ec4fa40058002037c002847b0246043c08c802302563e14151801b01a60c8471b848f07be142c427864b04aa110422185450bee097483687a1004a13c40b384a902d6386c3a38d0a8257000406f847b004604a61908e371055001e0038000800b000423d800482470004036819b019d02f6000845d0a0602f208dc38b0f39046600080df08f60a7c0cf80d2821f043c000411780020a8c17741159e6e0002089c0891b3e12d204fc09f000102fe13480be81fb0d8c0da84470382070c51340f587a20eb205ac0b50b9d03ae084875b012103a615e8b6881cf0b0415e8b4c80a3116c028840e81cb180484d40e38c0220f2061c317067e248205ec5ab016d02ee0d0810d0f42202205cc3131cf502de04f847b061902d62d3869a8167100449e40ad8c5e19d2054c47b013e3af4230840d0ac212f429f86068143169c23d809f08c215842e78fcf09720d62029c461082211842d385cf0c0a1b3c0878ebd0026014c1428605110e0e4c7b68161019216d204ec45d07021cda04cc45d012f21040004095866e19cc0c9829880c71a240d28062810b11ec04f8a9309121f4a03acaff187a3fec5e7407388f603647c8406b88d211bc701406987aa0242033d00506ba0f3c06a406387aa034a02ec00d14cd01665bd8b770d222de2026c1b10001012e5248c1503762ca2024d1350115011e02f8538808b18dc426403f8b4e21440fb85ce807b39ac46e85ce807705f408e4039944a2b7403d8a8a806f30e4610840518510036532869114c5000e1348002800f037c249400588b6123a000cd1d007e32a40268df100720ad401b829312de1b9438f8799000200e44b786e50e3e0a4c031845f006e16c4819885f07c63fdc866818102d635ec6a781450075000601c896f0dc20e0c36f8085006e03f42ba819900b2018c22f8001000a003423e83331b6a003c00e803d008a09f47fb90cd030205ac6c38d5901d6001a006c005006a0fd401c896f0dc20e0c372871f006e03f42ba86df03320a4c02c806308be02646d6804b007a415c022825d219a06046c0800d1aa1001601b85a5007217f4002850f0ca600d44b786e10e9e0e0c36f874501fa000425a841b085a15dc24c8129098e10243b5854b0c1101160008dd508fa384201fc03900c6000401b804d17ea3dc47f08e311c4609742fe829307c63e7201ec03904ce00da01dc18f11961f9201cc063000237b474c8dc6801b0214075816d001a001a000c04d1be200ec00080370b4a17f433f8004800300e401e803f000212fc671403f807a01340008d0d006e0fd401d80590b4a3a0401b85a507ea00f401d803908e2141c00080990172334c81b86df0dca10ec3ac84f707fa11d40338cf50cfe17ec298866d0d7100f601c823b097e117c01d805908e2141c01b804d013202e47048dfd0b4a0fd481b86df1d0210ec6b984f7007d00e6031803901ca350401d805d02d605d405a82771ba500ee031803901ca065c01b804d007619fc2fd89ab022900ee02681f3198900e66e38045024500de01b8ca9009a37bc03180b901c63cc482582ad07720fbc4e987f31b8d00de0268047007600dc81b86e30ee21c040cb850700d201ac6f78063007a01cc0248531012e175c23a813d02d63704262803880e737bc03180e510de05ac02e40499bfa0ecc6ff40478076018c11d8dc6807b141c22f8d491a9e039413d903506e601246a8403b806e0114034403780d237bc031803d008e0a4c36e896f028a1b9438f8037114600ec6ac40479bde239403484731bde018c05c8e0501ca08ec13d886f1d8e080424991031ab205ac009820f20d214bc0a2881b008e361a035c0631d7a37ba034c03d00c601a40728e09045e01646f788e51c6240dc37286e10e3e0e0c0f281451aba0a0c70a87f3006d01a601e80331bde018c0348e09045e3af4472905b1c3a38c4713842d06f501a66f78063047621bc27c8d5d02d6017471840498cfe10b44fa404594020a4c034403d8092018c6f78421007a3a3c4358ee902d6239470287e1102a025a01ec06b1d1e038c149803d11ca33040348a00807b0114035896f0dc61c04372871f052600f4774816b084202e429785ff07c60ab45f2885d05a101ae01e8ee902d63a3c0718421198a382402c88e5022e38c201ec51f007901a62ff86e30ee21b943c884730cfe14c40cb843912f5018e0008ce6809301244728db68093000466c80491b6e3af405c803d1b5236746da8db90526018c0348c9f1fc23ea4825825d02d63694156819707ba20bc1f480ac80d336e46ce8293017201e482d82ad04522752031cdb5007a36e46ce82931b52) (ReplayFast.packedGroup 6 0x43bc81985651ac502fe039903308b602fc4768cda817f044404f860107c612fc0069033004632a42a282690f861b643aa871f0b76415c2d182911a6a027c088802319521f0c36b8701001a151405f903308b604c40b98145038e073c0c6852f01aa227c00781d31b79027e0068561206636da042c09f0e15000604280008497027c2b5406380c60002002c0051f260002034c09f00d101d60028074816f02dc000406780ce000205dc0bb0001027604f809c8173027c05c406b800a01aa014c09f0051092675a8000848f027c426409b81360002120c0050d8d08f604f8294847700144574239813e0d6211bc3fb000108a604f87d2844f001430342239e1e000210dc3610001084e851800084231114000420f8c3e0002105c8610001082600283b8840f027c1b64091813e0242058c09f0161080e1278000803f001400f408b800a022a100c0050bb9004604f801083e7200400040fb81f600020f5c0051cc904d604f813483d3001440941e7800a08f20f2c0050879078e04f821a825b027c09641e1813e0d5a0eec33d0001075e0028dc083ab250400041d3813e2c720e8c9510001073604f833083932a5400041c1a11200020dfcdb1000106ee11c8000836b3ebc00041b19e3a00020d7c933000106b68488000827f04fc00041a98f6600020d3d06b0001069604f832c83433e34000419f9fba00020cec0051ff5066e04f831281a3034400041998e8200020cbce87000106560cf8000832732bc00040d581aa0002063c0c7000101be037800080db01b40004191890e00020c7c0051c0d060e0028e0a8303027c186417f813e0c2a0bdc005055505e6153800082eb0a940004171800a0fba0b3c00507e1058e002828a82bf0014142415b800a370a0abc0051b9105560028d3882a700146e2414f800a096a06ec0dd000101960328000829b00146ce402d813e00b2069c0d30001033e067800082971254000413d8342000209dc1a50001031606280008193032400040cb8196000206cc0d9000104de2408000826311ec000407180e20002019c0330e361c7438181e6822300146e3410f800a3822081c00519e2381c3a68d9c80e701cc00040db9302277c03d89b08153001466b40a5800201bc10c8494814300146784053800a0c5c3014051813e0004385806901a5011604f8044801b001422d8fcf097a003402884b911d21e3c25f87870512000404f847b109a122c2718053000216642bf8895210602da029c18505360ef2028c001001a116c208800f1cb223b402980a0801b000404f800508f601447e784b9097a116c47484bf1972122c47684e3010a029411386270b3202a475b8ed9043a0d7c804835907520e4c12d8159064600047e7847b08b6122c27284e3001a036c081810f037e299a087c69d180e298c63e80df1825040e5278c3517f630ec604888f114e0daa06dc0db0d321a8461b8a5117fa302c06fc36b202a0d3a06dc0db181e310c61c8a5518020dac30e897681b71acc0df8a6a801b00047e7847b08b6122c271800d0bbe1a843598b04814b000423d845b0206122a028c0011f9e116c23d848b09c6168404f8001000a116c23d8fcf097a122c42688ed010a138c4748cb90c4e0422003c0051e72001a024ca81153201ec50f403b800a0a22006c0011f9e116c0068ad709c62102006cad11f9e23a43c78cb90002001430e8ac9097e116c6548403001a2aec3e787ab0eee1d4c21784170076288489a84db09ca2b343db8fb7083201245698a850b1e078429a85508077001400087cf0f4a1f5c195861d028a051c17c81e306be2a5c054828e801b2b2401d8227001900ee098833b00a21f747e7402391560002006ca2100f62a12004c6930019001600081110002043c0a6800501be052c23d80db195200ec0178153029e123c24984430a5e13a4052813b0da22a4c3ab8023001237cc09b8e2d085a388209bc00101b632a400287a308de43246bf40098002036c654803b005e029436b87010db21d5406f8137001217ec4c18a1500f626d4125813d104e278c34b85bc801300ec70f80091c5504de00080db195241c4094ce27085a3872011c00101b632a401d802f01be11ec24780a50dae1c0436a838309260534221813b152614bc0118005029627bc4fa8137053e04a403680cf031a1a840e541378002037c23d803b01b604dc654414f8002001406f814b021e054c0a741379d0e04dc02b8f8682a700ec05180051de237bc004842a829f000400280df0296053423d8023091e110c09d892109262a4c29780db195200ec01780a50dae1c04361813d8002037c23d83d905b636440e5413b800211ec151813b0279053600080df0201052e000880d1f5d04f609e8000826f000406f847b000a04da09ec2a30bed00ee01d8ce68277000406f847b000a0b54634413798d20bbc069806d0a1900ae0158000825f3cfc000412b8f6204ac631869918bd04ae34986a518c104668478000822f1c8c3af81170d5e1a9c61d41178ebe30f435a8c7e821b0de43b940d78002121c05686570b5e17da041c89d0391002600080db010632a2003c00106320c740cd880e800b000423d80df0246043c08c8023000a00240038111064238dc06b83e7022e2a4a06bc3211c6e192c1f3824721f20422002c00101be124c00080df08f6048c08c80231c6e)) (q (ReplayFast.packedGroup 6 0x1dfa138c17100e6049c0c580f884df0ed44dc82c913cd09ae1da86ad0d2627a20dfcb610f961a645b241a187e611740d040af8036003c0574063874a0ea40df81df0cae018c33a80d10d0a18dc31a8321007604741a2849e84b30f5c0bc80d284971f6c32880d282a305444f489e70d2a27820a8c15114361abc50341518d2e1a8c50240f99346264c34b89a0811b05ac07c404382a2010c04642458cfa3acc34986a11749011e88b87c8803f007c4e88047137e1a844e54047826205ec0788046803f04c4122801f00a109164e5845d048a26fc35986ad139a266c4e742458262044c0bd8047868225fc4d789c100f6024a00fc131008e007c0d041df82621174023801f092105b60b6810d0d5e1a8c641416d821a30fc34a8c3c80fb1a8c5d0405b874205c2018c1450062077c79a86f707b60f841ee86fb07061bb403e816d0c5a016a112c00d1bc108562c081c88417169407141f78b1e096c2b9859a83db0a440d441e782de446487741d782f60d0c1cf89850d22261a0e2c24504b20c820e1c6a514bd06f610087d90a1a03520dcc1d7001627dc6a6417b81f6059a078c0fb01e1054e30088f48273066c05640418272097406c815304160104002875d1bdd04e667381e71bdd03fe125806680972fec3628c3a8047008c24480dd0096312c60d81bd038a2ccc52c80c901d200440da84e10d6a3162025c0230912110406c804b02f6050c07480c902720b241628c1516522e740db80ff1591012e22e8489009607b40c7404b891203743008011036a06e402584e103ed06e6300817b0886032425885fb021d05ee06e8011036a12240bd852107ae050c06e80110cae067c347417b81ba00440e481a9044a0f542f6817a81ff17e41d49092809703fc0258a29037a295a07fc141009607140dc8b308047122401180c901fe070c0fbc26f0f4e30520e1c45d038603742448023019203fc2ca899b039200440f6c3e303ee1f1a0e1c489028709ac2334125867207d40a740ff9896306c0de8b328047122422e80dd01b203fc6258c1b00461ad43518c5913363172011cc1b17ca0edc625827118b216540e48c550022085415c8bab0076316c60d81db03ea07b4601832508aa1c843868125028606f40e18a5916662b740118fbc84e3190c08b40ff8912117406e80d904e230543d38bd901fe307c4cd81f78d3e308207fc5950392004415d8b9d183200ec0ed81f503ee2fdc60b862b0b6603fa138c48904e21adc5f1427189120374160801103921654137c6b70c4103a6423826f01d2306a137c2bf05822d5a135c7950d6e1aac60f426794a601ec5b1426396be1abc5bc425f8cce2972119c2330d5a0d446374233949a01ec5ad41d58246034419040b1a1f607540d780b1041d065e51d8a37059228b2047c13100ca03740cb4079811e08cc046405580f201520a7c079029d02360468ca8811f023c6544093812632a212cc259195109161228ca882a305446544041808232a2021c0431951037606e8ca880cb0194654425ba08e2482073c2b901cd025604a81dc80ef092403b409b8136062a09bc1370ed90026335800881870d0c061425781ee21c210dc4770a4903be221821a816703bc0594047808e08a200fc477003d05b60b6888280c711dc031425588ee421a129c67903b9093e0c88954849b06443f1421f82761dd2107c1910be9071e0c885f0830704c4247408d80ca0232047c065011d00a623b802882bb04f47be415381b2392a089c3cb01e30cfc0b34015802a3e2a076c0a102e60552002c01100e2094c00240b3803603b4107401180e60042023c02900c5007e28b851d034a034a008c0a1038e05540a9804701ca0934008801f02a6011e0ad842d031e1df40a680470a8a079c7d28fa30db21b54254873d0706044c1798303070a075a023c15b03ce1af200fc1c702a900460e3815508ba056c1268035002208ac0a9842d011224f4023825d0d96151430286d30e8a043c3748d8301661c3c0b5801f095213142e8815d0ce603c2035c4531da23b6a008c24d02b623940c181d702a600440ee856d0aea055c0bb84690dd2446c10f401182b6093447281311e9e054c2168001002213a4271864b00d6166c2a2856320ee431c6fc418382a604c47a7824d02b610b40c1824f028213a425a85a10d961514172418382b610b40988f4f11ca0934000801109c61374323806b0b3615142a98df9003e0d54456406b8c8e04c47a784dd09c6056c21688e508ba09342ba859101e209747d286d10e9610747f4806b03050046098859f12421684095831f062e0c6c11285830abe0044128d0830055093e0988f4f11ca11740ad81dd0ada15fc12785a10a8a157c6fc9083003d093e2718591110e3d848618604849b036405041c7838e054c0ad81571d92228c05041c782a6071c0ad8ec90141074e1bf900701a5071e0ad842d08be036428381311cae01447f5810e82b700340ad40e582623f5204fc67f006d00ce0c58187009e108a011c0c502fd00360118ca90222027c117803304c202fc00685450e2212fc2b08d44817f1f0c74180e4806704440118ca9013e08bc039800d0ac240cc2a280bf028a342c5638032817f12fc0398cce806700cc072409f80e640cc66c845b013e00342a2811104d218040118ca90f861b643aa85bb0b4602dc05f86d70e02) (ReplayFast.packedGroup 6 0x14c40dd864b023e388c70c842d0285047e10f820281f3034402482bd01f204062f6859a81f32fac3578bec81d3001424480b70bd2166a072c01300fe0274014800501ba04c422084530cc203940e689c70122084c274801107c60292072d04f002503461318b6e8183084400b80d4813b01fc014816d09d2001406e80d101b61a5c62e80c114cd01fe0098093049e024c0098343048201fa014c01300520d0c0498241049e01fe0e884430036025c271807588a6191c26e90e88053004c00280dd015e00a403f80108053004c05780751ec207742d38591038e15b4014809c80ff0f0426e81b480eb004c0cf8013015e01d41f1813111da03a403480ce80bf389470d8d0b00be3b2401a8fa31f4a3b140448a0f0da21b5411686290e960e0c2a7841d00fe107c234876680eb180403a40b39c4a10b470d40af800a117401180490c02067c03ac225000a1e8c06e4049800a037400fc19f0021004e00280dd0026117424480410092047c03a80af01ca007c01180d302b600440da81c909c21644119401f88ba001402080d901ba003409887d90686090400f81a901aa3e9c00885450165039603a8013000a037434f86ab01ca1f641a181e904822fc45c081a9057e0042072c6ab0d6e001422e80dd0046099c27081b501c901d60028013091201d45b7810116f207a43264075800a0364009845d0912010408f81630882037403a8c4b00f629741a484e1036a004407c81e9012609040ce8389096e14440b2898d15e103e61f18c2c80eb004c22e80050912010408f80dd00ea1abc06d84e1036a0f8c008407588ba010407c8075187a0d0c120841481f3001406e800d0d2a048c011807b149e13840da80f882470d0c0f48241033a2d040db8b00823f047c5e78bc30d5e1a545d081e917a1047e069806b80d6043a086c00501ba039600880d38c0217fc71940af800a036406e800d095213640da80110c0217fc7108e2d21e2343a024c01308ba0104002848901b200ec0248b4b169a1aac5a84049800a036401d804101ba0124008810f036a1384412806b8bf6063a024c00501ba08bc6ca4013800a036406e813101ca0c6c04b806b09c6004c29984e909ba012486781b50fb20f241e2801101aa006c069825b021a06740578161053600e441f82bf0d262ad2086c00501ba08bc6e788250c0217fc6df40d381a62d4c5a6869316a1034e00d800501b203740ce80af02c20a6c01c8a8f0d262a32009c0e5012e01ac0098049800a0374098853309d2137411480d28027001406c80dd001a04c43ec83c9078a06a406a80110036003c27480490dd63e9c009819d0a8a058414d8039016717fc059404982e2007c181839902c20a6c024410196f62de434a8b6e81f337742168de481cb04c4049809b01ca03e407dc709021903e60498131013603940b640f1800a03740068e190cfe04a2072c1310136001404980dd0a6613a426e80d3836a004406880d301b61a5c0998c5c81b7299462d807b16f1034e35682c90d422e02068c00501ba029406787cd0d26099a067cc1f0d263082059cd0d1c3a04a450740a59836293c03d8b5e81370244014868881270d0c0b34079848a3acc5d386ad17ad01ae12e80410ba21754643863109d2010476d800501b20374098853309ba138c079806b036a129c0c2829b0022006c01c81bd058a0b1c5424063a21a0812028c5a7040e071c29d8604800b0014072804080871e04392401f872e05c2002c0730009004e27484e3023d0016031800509d2124a002c0130262018c06d8051020202cc00f81830926117427180050126047a002c0130086001400f8f6903be0294092405180c6004c00f8101026202cc02881d308ba034412c8f070d16058c01d83550486138c24940638026007c098807900c60404059805103a6117406882591e0e058c01d83031f3e06743b140638262092c2998063034101e600f8079011a1b0a049c04f007502361cf817080f3004c021801f02621bcc0c480fb02e2014c0788f07011a0d32009c09b0026003409880790126074c12c868b0c26130c3b18131040205ec1a084f1033e1352049c079002604c40c4817b01e20d041a680930de601ec4c380091311023603d81d7131101e6009801f04e201cc09880db0c9601e4067815101f213a41c88185011a06540e0801b220605a2046c13100e606140918321014a023404940cf80f2192c09880db0136004c00f827100e601440e9845d01a2096401d81d50642061403681990296033c0fd81ef026901e6325809b00e604c414d807903a609640ea4079826201cc14d812301b6004c0a884e900f2019404981c1038901e6098801f04e201cc14d812302d6192c06d801300f2029409281af06420ebc1e680d280f3001409880db00260544274807883bf09ac1374199875e0e3407c40db868605ea04dc013003e01cc09885330136066414d8273133205ec1a187788027007c1388073073e0ea4009853303320a6c4c989990d461ad44d1899f03be266a009c271003e0e4c1d4839f00e604c412581830882004c4ce86c30536048c0b2819501b602941a3832081b7124c274808d800a01e61f180da802704c4032808f019e01e4009808d133909c613880e507e509c6098827104ea117c451805084eb09c40b8801f0262049c0c5827300a211740b142738a66)))) (q (q (ReplayFast.packedGroup 6 0x19cc01a85c31db6283404c88e509c61374079802a806b117409884b30302185427d8250803f00ec2e685c70b9619c43398181211a420c30b84fb0055002619f8053029e005a000c00900020cfc0298171002e053c173801f0002002419f83d90482005c17a81a9002208ac039804105a604c4006871b0e3a0354369838300ae00fc0598845010200d467e403f80221f0c67c801d006a020200fc00100a605c4004833f0482005c0a782f503520044089822b0c0217fc17380730082003400f85f30b2a02cc095401f9c5a343c0448e208003000400f8131001201c40098109033e08a40d3809a802716540e44001800a037400883e30002004c06c800d1836054c2ff804100bd004e00f800501ba04c40098009007e0d1c2cb85d11ec209fc0a7831b0136033c60d403f9836307c3528c1c8003001406e8011003e036400680090456007401480b3007e000410e8593016900fe006800501ba0044004822b01b2007401480b307c6214409485ff10a2001406c8013001217445d081e50b2e07e407a81088003003400280dd0022002411580d9003a00a4059801f013200fc08485990b8a02dc0e6856d000100fe006800501ba0044004822b01b2007401480b3002609fc04c83e3003e04c41a3859709c6053c7b0831b0252026c2ff8c27186a10146ee402984d202fa00fc00501ba002424481170b2a072422e8023001a02cc00280dd0012122408b859503920044115802307c6165c06c800d0c0230f461a85b9017e00764618cf88027001400980d9003a061c4838489003d0076009800501b2061c483801d003f08245678ad90d562b5200ec533003a010400e800500b2004c06c8907030e03740988029000201a400f81630f2e2a441608a9c8053001400980d9030e0024084807909c613a40fa811d0412004c00280d9120e061c11d8ad90d262b6a00ec00500b2004c06c8907030e04c4004803f000208f4084859709c613a42e881f506ce04746ea82090371004e002801d0912007400980430105004e014801d000a016406c801301070424323801d0052001408484e309ba03cc00485950b2e016406c81310106060476d8163008201e2041c453217e420a009c131071a0004048806902320844341831508a615b400d800f002615fc05890eb0315016600280dd0262002402c809100ff0c6c18a814e80b3001406c80090212165c0af8227015201e2014c533003b007400280d9017500760148009000a036408b838d068e165404b8441088600740d7902e803b0c6c10c820f0d19004e1c686870d16058400d82108013001406e80090026007402c807f16fa1acc5bc407f8d521ab45bb405980262d845b186a516bd00760048013022e004c0048109000a010c09884890a6603ac0008069071a1a0c1098011046208b411085a10b3e17a40c0807f003a1cb4250849d07c630ec6158c0910ea0524193401d800a004c0048109091204c429980010b3e17a40c0857f0b4201a40758043042600441088315063a036400680590c7a1e1487a9083004207f400e4059802201fc084838d000a036402c835f02c60da203fc2bf05922f7c3528be080b30044117802587c6012a00ec01d0dd63f7c5ba89070e71002602c8025001214cc4164059804a005c0098005079607ac476848900fe0164041808f00f61b02047c01316e61a945b840838386298203fc013013a01fc35886ab16fa01ec534407f8026027406d86a716ee01ec531405984be312a012c00900b2014c00980050fb2009202cc059002e004c0ee8851094615b40ce83bb00ee11747b0853b03ba001406c800d033e157c841812b085610b47784077800a03646734059800a03646738171001201640208017003e176400280d9001a01dc03f819f1c4901fe70d8417085a017a03bcded0f861b6438f90570522064c00d81a9001a180401781e71bca37746b4842d00ee0e745d54059800a002400b805900221f640d4405d829a063c2a6810280b3034c00480170026433c02c800500a604ac03d805d068208d4012c1a91241005e06e800480130014064808f002e010c1208341002601fc0128a31001228ba012c013002e010c03f805904820d041e48005019208040b8812b010606ac01285b5017a1684061872d099a06d2012c0cb002204bc0a2802502a9032e00686010bfe02cc042c19f1c65020e002848911d901fe00b8043002601fc03d812a80ff010c1208341000a032402e807f057e004400280d90a66056c297824106820f240c6820102e206ac097802501da020c050407f9482290c3488a4480870014065851d0912021200bc2410682004c00b804300f601fc04ec73f0d561a9c62c407f84820d04021807b189e09041a0804300f6313435282410682010c03d8c4a8087010c5308a5f0d4a2972021c04314d21ac453240438d561a9c53140178026010c1e4801704820d041008171001a01fc09e838d0d160fe426184f480ff06ac29084f280eb0d0c120402981f605b2009c00500260274072802909121644098853309c615b404881810422006c03a402981ca004c03f8029000a0374068801f07c6001406c80dd0b2202640a18097008201ec2218ba1149e083c01d81ff03e20d2409681b081cb004c04e8101005201fc009809d01ca03a40ee804101f230b40cf800501ba03645d0803b001a) (q (ReplayFast.packedGroup 6 0x172c0b587db0bda04fc84681b1004e0052022c5a70afe071a01ac003004a002400085cb0ce6169c1c983a5000a036401a80450b6a09340bc804b012a0a6a025c16b008f3c1c08e404583ba05ac0c8800101821f6c2f68337020a0a6c883908c806b05ac06c801b001e03140b08644804b002400280d900750026004800501b2079200fc87d000100260b580030012007c012802b006a18142d38591038d00d6001802b000a036400b81910002226c03c8675048e035c44a865d0046031c0ba81c7075601240ec8595077e078401a4025803e002400180170002195c33a8605004a0a643ed859300ae004401fc03f008a2e840738b84808b0b241b7403f969a2d0c1608b44804b18140ee80010cae13ec396401f801205ac00280d90006000430586370c7218bc33983ab004a00ac1c68249027a006c0c9853302ea17b407e808b003d00ae0238ba717aa1acc5e8402582d6064414d802b00cd00260b5800501b2000c000839b00120a6c01280210c6e04741a080290057006c0078120804b001406c8009053600041cd816b0006077430285a70ce2093c0f5811d093a1cb2010c1910002226c33a8247112a195c00c824f01250026000838b02d6000c04a8079001218bc03a873280130004001838b02d6057404a8297032200640048246803300142448464801300340009127071605ac0ae829702b2014c1cd835f0c3218dc00481af06460cfc1a0801917aa2f245c88b9b16a5006600c802114722e5406f8bb28043125c39087d70e6a1e941a78a35066a2e6200ccb89171a021c1a7400980020e2c0b5815d052e05641cd800306be046c00d81d1005207ac1918009003228cc0d98b128033006451c81b31631006624b87210e6a0d3c58a81b31469002659181b31479000e00280dd0002000c33886730012015c008400980320034015803f07c60b4c38d86d300b200240128019005601a40028003000219c4339803f07c60084169871b0da6012c02280d919d1012e00280d9001a012c67f842d00ae341a025cfa51c3900fe01580190012009400280d900d200fc025804519d1012e1308d97008b19fc5bd403f807e001406c8cec805700640018009004a001406c85ff005633b401fc2611b7100ae04c85ff001a00041f180211c3a00043398671000a0364216802b168a2d4c1d0869915022d3c12b887900ea056408d80570e5500ae000808d0b9606fc5ae84e3080a2d62010cb57073e2d1a00cc001000619cc3388057002208bc00c85ff1b710066004802500060004338867300ae0044117806901320f8c00c807b00420adc015839f00a63c54412402b86be00045d080a5074a13a4025402180220f8c002802117ba30fc05280c901e2137c596842d1b5e30aa010c00500a6030c490823509d228fa00cc0050002306c1cf80c3175608d415b8be4800701e40068001224e0024012800501b204c403480030b3643e401f862f0032008c022858f1c720c7c18b831b005600d43fa8020808b000487c81b509c200d601d8041032e01ec5a28b530d422d3200cc05300ea024c0fb83c70351000e004802500d200640068001224e020401f80030262091c317804511363ed40178005001a00048938131048e18bc2ce8639008a020403c889b01b219ac0388589005203341178035044608e42d18ac701c636da01ac1b500e213d4269813700420f3401d81d902fe0eaa014c0050262017200cc00d0002449c040803f000604c4123862f008a226c002808f1f6a13ac2698019045e01c419080cd079200a2001c005001a00048938131048e18bc022808101b213d43248341006a000409882470c5e0114006912707c603341178085011e36e41f180010cd601840018dba811f001406c8cd8810b001406c800d0a5a34b46dc80370cfe336a040c1310002001424481390b4101a6006800111ca00240349127022a0202041c02f0415020603c83170b1e192c2ce4069800a036403488e5007501e6332800080d3001423b80250002239403483a107360e2c120823502ba0354020801b001e01e400280d908ee000412a853308821d94022864480f3000405684fd04a901a6472811500220104032c3e3021a2e8202fc6c5174501761208029846a0352012c0010e52195c012860d0cea11742d481cd0131009600082af06361ca40d380710b1e0024472801f801a0004893899b0b39002600080090e520abc0d3831b062a053c0324009803e0d1419c83470456005c0048001005219c433980570022001400086710ce6015c06c800d002e00946dc8d0d1c3a3b147134057842a42040da4025800219cc338835f0bfe1efc02b805d04c2009202ec5ff001a016436c871f2135015e00280d9001a00741f18215036a126c02b40599f4a377201fc00501b200d6087805d02b500a60008009000a007c1a380d90456005c3358029021e063c03585a501420384136814c805300040028375091204c418b8035048e18342c7802907c600fa02bcbfb184630ec52787ff065100fe00280d9001a00043358d0b08262b1c2e04029836a133c00b83e3005202140058e2e806b003400091270b31007e00b8009000200140a7831f0636085c10e82190262036400f8035008200fc2448043839204345e18ba10d462f4201fc00d0002449c00b814f063604c418f819b015a283201ac1310002) (ReplayFast.packedGroup 5 0x122400c80ef0a52086c1a3813b047e41d200dc0090082001406c81310006005c7bc800f00f2000444d8657133610d40d386890036122402483e317463f045cf401b9ef2069c102802100360d140128e550a2e069406a401b8036080a012c929004a0eac07e813d1c810096012818509fe0692010c2051ef2085c10c90b5046e009407f83aa803f08447b640178012000431a86750082195c32c865b001e001405b8489003216440e38042801f002403c80011136000c00283a107360e7c1c58131001e005c00f863501721104244804102ca14a423280210b2e1bac0de401f9ef2081417a80d4802f00041cf839b0012000c32b811300c5003e0988001073e0e6c00480791136000c1208075067e01041028635017219d432b801880130004004839b000609fc00785e11ef200a2007c5630005002647280010ce219cc02b800304fe150c2b1870f0b523d7422e800501ba003428c80010ce601340ed80110d7e138c27484dd1db215f407984a705360614481822b001235ec70c80311a9d00265658010800700040028003001a0364007800903ba169c33886730b6a071c0638179003e0e941d4857f038e3c8c12680170c2e1274252802d008e015200fc01f001e000c00485a7038e001406c86050b220794015401f8006003c00485b502f2169c0ee845d000219cc338839f012607ac0288095096624e425084f08013003c00180090092001406c80010076010400a83a100422a74551862f0d322a7a00ac0410002226c0c88005005618bc12388950912071c2ca80af17a201f43c1400f800601240068001001e0054893899b003717b42cc40158006012400f800f801e002400280d90006005c0c8800100360774060806d00de009c7b68315002a02540c240278b4e083c33981dd0afe041200dc00f0012001406c800d0006005c00091271336006c089807f1eda00942568489039a17a42cc4025872a06b40c2401b8002266c00690f8801f000c0248001001e226c03c84350cae19d431c80250c32266c07b80090006005c0c8835f000a006c01383a902fa010401a803d029e0c8c1f18b8b0dea2e8a01ec001113601e421a899b00de0c7c18d8193034606aa01ac10b0116041c0f1402780020014256811d1caa022c03780d4804b00041d083cb03d6047200dc7390752010401f400f8012001406c8003002e064400081dd0b4e083c06080710036003c036806f0022009402d83a9110e164c0f2803e804b3e2c00ac321029e0f2c39c40098006000401281dd0b4e19c43398035093a185c004857f041d002600180010012009400681dd006a127422e85a7007a19cc3388617008a))) (q (q (ReplayFast.packedGroup 4 0x57c302400f8006000447283f2801305ac4838127009e22ea003c14715ad000e00180070012000400986750c6a18dc00683a9001e04445658ddc800701cc67380010012004c33a8637000605bc0b98d41210a35a2009c013000a001c09880010336122432b83a9001e0f8c00a8acf15aa1a7c56d401580260f8c0048007000a003c09880010336008c32b801f01ba00341d483a500e6097400a8017036a136427089f7023a350200bc0010cd602cc0948083003900560028009000e04c4000819b0912003c32b801f0cb2196c1c983a901ae0934064817901fa059478381f2802700240038005001e04c4000819b0cae007c06e83a9074a01cc0088049036a004c26c84e1023a03b40358038800f003c0048001003218e433a8657000e005402440078002000c00b8009003218e433a865b0cb2195c0208073074e0c0c1c78005026202dc2448021053632ac0038165032a0832010ca9b153a1a7c551401f800a12241ba401b80021ca40d382ae8033000c00b8f790002006c00c801f0e5100660048041000a03740018017040a003c01084430032004c2ca8011038e0192010c00f001201040008131033602b4015401b8012010400280dd0262000c00b8205001e00040ed835f003600840cd80ad022a00441f1805f1715008600080050882) (ReplayFast.packedGroup 3 0x19dc3178e89000a037403b80091baa05dc13280ab0db21b5c38f870101321684297822b03960224165818d03da388a004c001000604c41f9845d033619dc3178e890c22002c35f800100060fcc098845d03363a2403b800501ba00bc051860504ba057c05386d70e02001e001800500ee028c000813107e611740cd888b1d5a00240ed86770c5e05c406e8531039e050401980071575002e03b8011001e0004001813107e611740cd86770c5e3ab47448171033e1ca42d08037001608ac70a85db0d3230944104011801e000c000813107e611740cd8ead1d1200140b880dd02b600440ab807104a6006c04f810e8027)) (q (ReplayFast.packedGroup 1 0xfcc22e819b1d12001406e800d00ee028c33580110012383c70c80ab0db21b5c3ac8701090a001c0098e1c801300440078001000604c41f9845d0336) (ReplayFast.packedGroup 0 0x30412003c00080030262))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24879 : (runProg 6 (evenMask 217) (s24879,get4 s24879 0) p24879).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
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
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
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
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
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
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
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
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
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
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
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
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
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
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 42, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6427 := (m.poolC false [20, 45] [58] 0 0 (by decide))
  have Z6428 := (m.poolC false [20, 45] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  intro h8 h16 h21 h38 h46 h52 h80 h85 h104 h108 h110 h116 h120 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u116 (R u108 (R u104 Z1861 104) 108) 116)
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6425 u21 21) u46 46) u85 85) u110 110)
  have u89 := (R (R (R (R Z6426 u21 21) u46 46) u85 85) u110 110)
  have u59 := (R (R (R (R Z6427 u21 21) u46 46) u85 85) u110 110)
  have u123 := (R (R (R (R Z6428 u21 21) u46 46) u85 85) u110 110)
  have u64 := (R (R (R (R (R Z7622 u21 21) u46 46) u85 85) u110 110) u128 128)
  have good : Claims4 f s24879 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4126,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z929,(R Z4881 u8 8),Z929,Z929⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5607,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u64 Z2874 64),Z7655,(R u64 Z2874 64),(R u64 Z2874 64)⟩⟩,⟨⟨(R Z164 u8 8),Z4336,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1140,Z5073,Z1140,Z1140⟩,⟨(R u101 Z1997 101),(R Z5870 u120 120),(R u101 Z1997 101),(R u101 Z1997 101)⟩,Z3251⟩,⟨⟨Z480,Z4544,Z480,Z480⟩,⟨Z1347,(R Z5189 u120 120),Z1347,Z1347⟩,⟨(R u101 Z2320 101),(R (R Z7003 u46 46) u110 110),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3472⟩,⟨⟨Z714,(R Z4740 u8 8),Z714,Z714⟩,⟨Z1518,Z5417,Z1518,Z1518⟩,⟨(R u116 Z2623 116),(R (R Z7364 u46 46) u110 110),(R u116 Z2623 116),(R u116 Z2623 116)⟩,Z3786⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4164,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u91 Z977 91),Z4910,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1791,(R Z5716 u100 100),Z1791,Z1791⟩,⟨(R u57 Z2950 57),Z7766,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z4400,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1183,Z5100,Z1183,Z1183⟩,⟨(R u121 Z2102 121),Z6803,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u64 Z3273 64)⟩,⟨⟨Z510,(R Z4586 u100 100),Z510,Z510⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z5219,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨Z2427,(R (R Z7105 u21 21) u85 85),Z2427,Z2427⟩,Z3563⟩,⟨⟨Z765,(R Z4766 u8 8),Z765,Z765⟩,⟨Z1542,(R Z5460 u120 120),Z1542,Z1542⟩,⟨(R (R u116 (R Z2699 u100 100) 116) u120 120),Z7512,(R (R u116 (R Z2699 u100 100) 116) u120 120),(R (R u116 (R Z2699 u100 100) 116) u120 120)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4226,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1021,Z4976,Z1021,Z1021⟩,⟨(R u101 Z1891 101),Z5750,(R u101 Z1891 101),(R u101 Z1891 101)⟩,Z2998⟩,⟨⟨(R Z324 u8 8),Z4448,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1210,(R Z5134 u120 120),Z1210,Z1210⟩,⟨(R u108 Z2159 108),(R (R Z6869 u46 46) u110 110),(R u108 Z2159 108),(R u108 Z2159 108)⟩,Z3333⟩,⟨⟨Z565,Z4646,Z565,Z565⟩,⟨(R u91 Z1426 91),(R Z5309 u120 120),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u121 Z2529 121),(R (R (R (R Z7221 u21 21) u46 46) u85 85) u110 110),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3620⟩,⟨⟨(R u16 Z790 16),(R (R Z4803 u8 8) u100 100),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u27 Z1570 27),Z5487,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R Z2779 u38 38),(R (R Z7567 u21 21) u85 85),(R Z2779 u38 38),(R Z2779 u38 38)⟩,(R Z3998 u8 8)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4282,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1107,Z5040,Z1107,Z1107⟩,⟨(R u101 Z1937 101),(R Z5787 u100 100),(R u101 Z1937 101),(R u101 Z1937 101)⟩,(R u121 Z3143 121)⟩,⟨⟨Z391,Z4510,Z391,Z391⟩,⟨Z1238,(R Z5156 u100 100),Z1238,Z1238⟩,⟨(R u108 Z2259 108),(R (R Z6960 u21 21) u85 85),(R u108 Z2259 108),(R u108 Z2259 108)⟩,Z3385⟩,⟨⟨Z665,(R Z4696 u120 120),Z665,Z665⟩,⟨Z1501,Z5370,Z1501,Z1501⟩,⟨(R u116 Z2579 116),Z7308,(R u116 Z2579 116),(R u116 Z2579 116)⟩,Z3710⟩,⟨⟨Z898,(R Z4852 u8 8),Z898,Z898⟩,⟨(R u16 Z1623 16),Z5540,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨Z2824,(R (R Z7594 u21 21) u85 85),Z2824,Z2824⟩,Z4080⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4134,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z933,(R Z4891 u8 8),Z933,Z933⟩,⟨(R Z1735 u38 38),(R Z5659 u120 120),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R Z7676 u46 46) u110 110),(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩⟩,⟨⟨Z178,(R Z4356 u120 120),Z178,Z178⟩,⟨(R Z1144 u85 85),Z5082,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u104 Z2052 104),Z6715,(R u104 Z2052 104),(R u104 Z2052 104)⟩,(R (R Z3259 u123 123) u128 128)⟩,⟨⟨Z488,Z4552,Z488,Z488⟩,⟨Z1353,Z5194,Z1353,Z1353⟩,⟨Z2388,(R (R Z7022 u46 46) u110 110),Z2388,Z2388⟩,Z3508⟩,⟨⟨(R Z722 u110 110),(R Z4750 u8 8),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z1528,Z5431,Z1528,Z1528⟩,⟨(R u116 Z2630 116),(R (R Z7385 u46 46) u110 110),(R u116 Z2630 116),(R u116 Z2630 116)⟩,Z3811⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4174 u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z985,(R Z4927 u100 100),Z985,Z985⟩,⟨(R Z1814 u100 100),Z5724,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u57 Z2954 57),Z7788,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z4412,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R Z1195 u85 85),(R Z5105 u100 100),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2117,(R (R (R (R Z6812 u21 21) u46 46) u85 85) u110 110),Z2117,Z2117⟩,(R u64 Z3277 64)⟩,⟨⟨(R u27 Z522 27),(R Z4606 u120 120),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1397 27),(R Z5258 u100 100),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2432,(R (R Z7139 u46 46) u110 110),Z2432,Z2432⟩,Z3572⟩,⟨⟨(R Z772 u80 80),(R Z4778 u8 8),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1546,(R Z5466 u100 100),Z1546,Z1546⟩,⟨(R u101 Z2732 101),(R (R Z7525 u46 46) u110 110),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4250,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1027,(R Z5002 u100 100),Z1027,Z1027⟩,⟨(R u101 Z1895 101),(R Z5767 u100 100),(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u108 Z3094 108)⟩,⟨⟨Z334,Z4460,Z334,Z334⟩,⟨Z1219,(R Z5138 u100 100),Z1219,Z1219⟩,⟨(R (R Z2194 u44 44) u59 59),(R (R Z6895 u46 46) u110 110),(R (R Z2194 u44 44) u59 59),(R (R Z2194 u44 44) u59 59)⟩,Z3351⟩,⟨⟨(R Z589 u44 44),(R Z4660 u120 120),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u91 Z1430 91),Z5318,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2548,(R (R Z7232 u46 46) u110 110),Z2548,Z2548⟩,Z3641⟩,⟨⟨(R u16 (R Z799 u8 8) 16),(R Z4807 u8 8),(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R u91 Z1585 91),Z5498,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2796,(R (R Z7573 u21 21) u85 85),Z2796,Z2796⟩,(R Z4016 u8 8)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4300 u120 120),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1111,Z5054,Z1111,Z1111⟩,⟨(R u37 Z1969 37),(R Z5813 u120 120),(R u37 Z1969 37),(R u37 Z1969 37)⟩,Z3155⟩,⟨⟨(R Z400 u80 80),Z4518,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R Z1249 u120 120),Z5165,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u108 Z2268 108),(R (R Z6966 u21 21) u85 85),(R u108 Z2268 108),(R u108 Z2268 108)⟩,Z3412⟩,⟨⟨Z670,(R Z4712 u120 120),Z670,Z670⟩,⟨Z1505,(R (R Z5378 u100 100) u120 120),Z1505,Z1505⟩,⟨(R u116 Z2583 116),(R (R (R (R Z7326 u21 21) u46 46) u85 85) u110 110),(R u116 Z2583 116),(R u116 Z2583 116)⟩,Z3721⟩,⟨⟨Z908,(R Z4858 u8 8),Z908,Z908⟩,⟨(R Z1653 u80 80),Z5566,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2843,(R (R Z7602 u21 21) u85 85),Z2843,Z2843⟩,Z4090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4144,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u27 Z941 27),(R (R Z4898 u8 8) u120 120),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R Z1761 u100 100),(R Z5671 u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u121 Z2939 121),(R (R Z7699 u46 46) u110 110),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z191 u100 100),Z4364,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1148,Z5088,Z1148,Z1148⟩,⟨(R (R u104 Z2061 104) u120 120),(R (R Z6735 u21 21) u85 85),(R (R u104 Z2061 104) u120 120),(R (R u104 Z2061 104) u120 120)⟩,(R u64 Z3265 64)⟩,⟨⟨Z501,(R Z4564 u100 100),Z501,Z501⟩,⟨(R Z1357 u89 89),Z5208,(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨Z2401,(R (R Z7040 u21 21) u85 85),Z2401,Z2401⟩,Z3514⟩,⟨⟨(R u16 Z728 16),(R Z4754 u8 8),(R u16 Z728 16),(R u16 Z728 16)⟩,⟨Z1534,Z5442,Z1534,Z1534⟩,⟨(R u116 Z2675 116),(R (R Z7490 u21 21) u85 85),(R u116 Z2675 116),(R u116 Z2675 116)⟩,Z3824⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4182,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1006,Z4951,Z1006,Z1006⟩,⟨(R (R (R Z1843 u40 40) u44 44) u52 52),Z5736,(R (R (R Z1843 u40 40) u44 44) u52 52),(R (R (R Z1843 u40 40) u44 44) u52 52)⟩,⟨(R u121 Z2974 121),(R (R Z7835 u46 46) u110 110),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z295,(R Z4430 u100 100),Z295,Z295⟩,⟨Z1199,(R Z5111 u120 120),Z1199,Z1199⟩,⟨(R (R Z2140 u44 44) u46 46),(R (R Z6823 u46 46) u110 110),(R (R Z2140 u44 44) u46 46),(R (R Z2140 u44 44) u46 46)⟩,(R u64 Z3281 64)⟩,⟨⟨(R u91 Z546 91),Z4616,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u27 Z1402 27),(R Z5270 u100 100),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u64 (R u16 Z2445 16) 64),Z7186,(R u64 (R u16 Z2445 16) 64),(R u64 (R u16 Z2445 16) 64)⟩,Z3578⟩,⟨⟨Z776,(R Z4788 u8 8),Z776,Z776⟩,⟨Z1550,Z5473,Z1550,Z1550⟩,⟨Z2753,Z7536,Z2753,Z2753⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4264,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u116 Z1031 116),Z5009,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u101 Z1899 101),(R Z5773 u100 100),(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u57 Z3112 57)⟩,⟨⟨Z349,Z4468,Z349,Z349⟩,⟨(R Z1226 u8 8),Z5142,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u108 Z2203 108),Z6914,(R u108 Z2203 108),(R u108 Z2203 108)⟩,Z3372⟩,⟨⟨(R u108 Z606 108),Z4670,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R (R Z1472 u21 21) u25 25),Z5325,(R (R Z1472 u21 21) u25 25),(R (R Z1472 u21 21) u25 25)⟩,⟨(R Z2565 u52 52),(R (R Z7259 u46 46) u110 110),(R Z2565 u52 52),(R Z2565 u52 52)⟩,Z3653⟩,⟨⟨Z830,(R Z4812 u8 8),Z830,Z830⟩,⟨(R u91 Z1592 91),(R Z5505 u120 120),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2801 u120 120),(R (R Z7579 u21 21) u85 85),(R Z2801 u120 120),(R Z2801 u120 120)⟩,(R (R Z4036 u8 8) u120 120)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4308,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1132,Z5062,Z1132,Z1132⟩,⟨(R u37 Z1973 37),(R Z5847 u120 120),(R u37 Z1973 37),(R u37 Z1973 37)⟩,Z3193⟩,⟨⟨(R u65 Z441 65),Z4526,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1253 u120 120),(R Z5174 u120 120),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u108 (R Z2273 u100 100) 108),(R (R Z6976 u46 46) u110 110),(R u108 (R Z2273 u100 100) 108),(R u108 (R Z2273 u100 100) 108)⟩,Z3432⟩,⟨⟨(R u16 Z674 16),(R Z4720 u120 120),(R u16 Z674 16),(R u16 Z674 16)⟩,⟨Z1509,Z5400,Z1509,Z1509⟩,⟨Z2587,Z7334,Z2587,Z2587⟩,Z3754⟩,⟨⟨Z916,(R (R Z4865 u8 8) u100 100),Z916,Z916⟩,⟨(R (R Z1657 u80 80) u128 128),Z5586,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R Z2853 u120 120),(R (R (R (R Z7621 u21 21) u46 46) u85 85) u110 110),(R Z2853 u120 120),(R Z2853 u120 120)⟩,(R Z4108 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4154,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u91 Z967 91),(R Z4902 u8 8),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1773,(R Z5712 u100 100),Z1773,Z1773⟩,⟨Z2946,(R (R Z7754 u46 46) u110 110),Z2946,Z2946⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),(R Z4382 u100 100),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1173,(R Z5092 u100 100),Z1173,Z1173⟩,⟨(R u57 Z2076 57),Z6774,(R u57 Z2076 57),(R u57 Z2076 57)⟩,(R u64 Z3269 64)⟩,⟨⟨Z506,(R (R Z4576 u100 100) u120 120),Z506,Z506⟩,⟨(R u91 Z1381 91),Z5213,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2414,(R (R Z7096 u21 21) u85 85),Z2414,Z2414⟩,Z3545⟩,⟨⟨Z739,(R Z4761 u8 8),Z739,Z739⟩,⟨Z1538,Z5451,Z1538,Z1538⟩,⟨(R (R u116 (R Z2694 u100 100) 116) u120 120),(R (R Z7498 u21 21) u85 85),(R (R u116 (R Z2694 u100 100) 116) u120 120),(R (R u116 (R Z2694 u100 100) 116) u120 120)⟩,Z3833⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4190,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1014 u52 52),Z4957,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u37 Z1885 37),Z5742,(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u121 Z2979 121)⟩,⟨⟨Z300,Z4438,Z300,Z300⟩,⟨Z1203,Z5115,Z1203,Z1203⟩,⟨(R u108 Z2145 108),Z6843,(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R u64 Z3288 64)⟩,⟨⟨(R u91 Z555 91),(R Z4634 u120 120),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1422 91),Z5300,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2511,(R (R Z7215 u21 21) u85 85),Z2511,Z2511⟩,Z3593⟩,⟨⟨(R u16 Z783 16),(R Z4797 u8 8),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u27 Z1560 27),Z5480,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2771,(R (R Z7555 u46 46) u110 110),Z2771,Z2771⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4274 u100 100),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u116 Z1035 116),(R (R Z5017 u100 100) u120 120),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u101 Z1904 101),(R (R Z5783 u100 100) u120 120),(R u101 Z1904 101),(R u101 Z1904 101)⟩,(R u121 Z3136 121)⟩,⟨⟨(R u104 Z383 104),(R Z4498 u120 120),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1230,Z5146,Z1230,Z1230⟩,⟨(R u108 Z2252 108),(R (R Z6953 u46 46) u110 110),(R u108 Z2252 108),(R u108 Z2252 108)⟩,Z3378⟩,⟨⟨Z618,Z4684,Z618,Z618⟩,⟨(R (R Z1495 u85 85) u89 89),Z5364,(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,⟨Z2573,(R (R Z7278 u46 46) u110 110),Z2573,Z2573⟩,Z3663⟩,⟨⟨(R (R Z878 u85 85) u89 89),(R (R Z4828 u8 8) u100 100),(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨Z1606,(R Z5532 u100 100),Z1606,Z1606⟩,⟨Z2806,(R (R Z7586 u21 21) u85 85),Z2806,Z2806⟩,Z4058⟩⟩,⟨⟨⟨Z141,Z4322,Z141,Z141⟩,⟨Z1136,Z5067,Z1136,Z1136⟩,⟨(R u104 (R u101 Z1987 101) 104),Z5851,(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,(R (R Z3208 u110 110) u128 128)⟩,⟨⟨Z471,Z4536,Z471,Z471⟩,⟨(R Z1330 u25 25),(R Z5179 u120 120),(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R u37 Z2291 37),(R (R Z6995 u46 46) u110 110),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3443⟩,⟨⟨Z688,Z4728,Z688,Z688⟩,⟨Z1513,(R Z5413 u120 120),Z1513,Z1513⟩,⟨(R (R Z2616 u52 52) u59 59),(R (R Z7347 u46 46) u110 110),(R (R Z2616 u52 52) u59 59),(R (R Z2616 u52 52) u59 59)⟩,Z3775⟩,⟨⟨Z924,(R Z4870 u8 8),Z924,Z924⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5599,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R Z2857 u120 120),Z7640,(R Z2857 u120 120),(R Z2857 u120 120)⟩,Z4116⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4128,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z930,(R Z4883 u8 8),Z930,Z930⟩,⟨Z1712,(R (R Z5613 u100 100) u120 120),Z1712,Z1712⟩,⟨(R (R Z2882 u40 40) u52 52),Z7658,(R (R Z2882 u40 40) u52 52),(R (R Z2882 u40 40) u52 52)⟩⟩,⟨⟨(R Z166 u8 8),Z4342,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1141,Z5074,Z1141,Z1141⟩,⟨(R u101 Z1998 101),(R Z5871 u120 120),(R u101 Z1998 101),(R u101 Z1998 101)⟩,Z3252⟩,⟨⟨Z481,Z4546,Z481,Z481⟩,⟨Z1350,Z5190,Z1350,Z1350⟩,⟨(R u101 Z2322 101),Z7004,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3489⟩,⟨⟨(R Z718 u80 80),(R (R Z4747 u8 8) u120 120),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1520,Z5420,Z1520,Z1520⟩,⟨(R u116 Z2624 116),Z7365,(R u116 Z2624 116),(R u116 Z2624 116)⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4166,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u91 Z979 91),Z4914,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1811,(R Z5721 u120 120),Z1811,Z1811⟩,⟨(R u57 Z2951 57),(R (R Z7782 u46 46) u110 110),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z247,(R Z4406 u120 120),Z247,Z247⟩,⟨Z1184,Z5101,Z1184,Z1184⟩,⟨(R u121 Z2106 121),(R (R Z6807 u21 21) u85 85),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u64 Z3274 64)⟩,⟨⟨Z511,(R Z4588 u100 100),Z511,Z511⟩,⟨Z1394,Z5221,Z1394,Z1394⟩,⟨Z2429,(R (R Z7122 u46 46) u110 110),Z2429,Z2429⟩,Z3564⟩,⟨⟨Z768,(R Z4767 u8 8),Z768,Z768⟩,⟨Z1543,Z5461,Z1543,Z1543⟩,⟨Z2700,Z7513,Z2700,Z2700⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4238 u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u116 Z1022 116),Z4977,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u101 Z1892 101),Z5751,(R u101 Z1892 101),(R u101 Z1892 101)⟩,Z3052⟩,⟨⟨Z326,Z4450,Z326,Z326⟩,⟨Z1212,Z5135,Z1212,Z1212⟩,⟨(R Z2168 u110 110),(R (R Z6871 u46 46) u110 110),(R Z2168 u110 110),(R Z2168 u110 110)⟩,Z3335⟩,⟨⟨(R u16 Z570 16),Z4648,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u91 Z1427 91),Z5313,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2537,(R (R Z7222 u21 21) u85 85),Z2537,Z2537⟩,Z3632⟩,⟨⟨(R u16 Z793 16),(R Z4804 u8 8),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u27 Z1572 27),(R Z5490 u120 120),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2784,(R (R Z7568 u21 21) u85 85),Z2784,Z2784⟩,(R Z4002 u8 8)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4286,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1108,(R Z5051 u120 120),Z1108,Z1108⟩,⟨(R u101 Z1938 101),(R Z5788 u100 100),(R u101 Z1938 101),(R u101 Z1938 101)⟩,(R u121 Z3144 121)⟩,⟨⟨(R u104 Z392 104),Z4512,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1239,(R Z5161 u120 120),Z1239,Z1239⟩,⟨(R u108 Z2261 108),(R (R Z6961 u21 21) u85 85),(R u108 Z2261 108),(R u108 Z2261 108)⟩,Z3386⟩,⟨⟨Z666,Z4704,Z666,Z666⟩,⟨Z1502,Z5371,Z1502,Z1502⟩,⟨(R u116 Z2580 116),(R (R Z7314 u46 46) u110 110),(R u116 Z2580 116),(R u116 Z2580 116)⟩,Z3713⟩,⟨⟨Z901,(R (R Z4855 u8 8) u120 120),Z901,Z901⟩,⟨(R u64 (R u16 Z1626 16) 64),(R Z5544 u100 100),(R u64 (R u16 Z1626 16) 64),(R u64 (R u16 Z1626 16) 64)⟩,⟨Z2829,(R (R Z7595 u21 21) u85 85),Z2829,Z2829⟩,(R Z4082 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4138,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z934,(R Z4892 u8 8),Z934,Z934⟩,⟨(R Z1737 u38 38),Z5660,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u121 Z2931 121),Z7680,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z184,Z4358,Z184,Z184⟩,⟨(R Z1145 u85 85),(R Z5084 u120 120),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R (R u104 (R Z2058 u100 100) 104) u120 120),(R (R Z6718 u21 21) u85 85),(R (R u104 (R Z2058 u100 100) 104) u120 120),(R (R u104 (R Z2058 u100 100) 104) u120 120)⟩,(R (R Z3260 u123 123) u128 128)⟩,⟨⟨Z496,(R Z4554 u100 100),Z496,Z496⟩,⟨(R Z1354 u89 89),Z5197,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨Z2389,(R (R Z7024 u46 46) u110 110),Z2389,Z2389⟩,Z3509⟩,⟨⟨(R (R Z723 u80 80) u110 110),(R Z4751 u8 8),(R (R Z723 u80 80) u110 110),(R (R Z723 u80 80) u110 110)⟩,⟨Z1530,Z5432,Z1530,Z1530⟩,⟨Z2632,(R (R Z7386 u46 46) u110 110),Z2632,Z2632⟩,Z3816⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4176 u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z989,Z4930,Z989,Z989⟩,⟨(R Z1815 u100 100),(R Z5728 u120 120),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u57 Z2955 57),Z7789,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z272 u38 38),Z4414,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1196 u85 85),Z5106,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2126,(R (R Z6813 u21 21) u85 85),Z2126,Z2126⟩,(R u64 Z3278 64)⟩,⟨⟨(R u27 Z531 27),(R Z4608 u120 120),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1398 27),Z5261,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2433,(R (R Z7158 u46 46) u110 110),Z2433,Z2433⟩,Z3574⟩,⟨⟨(R Z773 u80 80),(R (R Z4780 u8 8) u120 120),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1547,(R (R Z5469 u100 100) u120 120),Z1547,Z1547⟩,⟨(R u101 Z2734 101),Z7526,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4256,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u116 Z1028 116),Z5003,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u101 Z1896 101),(R (R Z5770 u100 100) u120 120),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u116 (R u108 Z3098 108) 116)⟩,⟨⟨Z335,Z4462,Z335,Z335⟩,⟨(R Z1222 u8 8),Z5139,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u108 Z2197 108),Z6903,(R u108 Z2197 108),(R u108 Z2197 108)⟩,Z3352⟩,⟨⟨(R u108 Z595 108),Z4664,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1446,Z5320,Z1446,Z1446⟩,⟨Z2558,(R (R Z7242 u46 46) u110 110),Z2558,Z2558⟩,Z3642⟩,⟨⟨(R u16 (R Z801 u8 8) 16),(R (R Z4809 u8 8) u120 120),(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨(R u91 Z1586 91),Z5501,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2797,(R (R Z7575 u21 21) u85 85),Z2797,Z2797⟩,(R Z4022 u8 8)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4302,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1112,Z5055,Z1112,Z1112⟩,⟨(R u37 Z1970 37),Z5816,(R u37 Z1970 37),(R u37 Z1970 37)⟩,Z3158⟩,⟨⟨(R u1 Z411 1),Z4520,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1250 u120 120),(R Z5168 u120 120),(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R u108 (R Z2270 u100 100) 108),(R (R Z6968 u21 21) u85 85),(R u108 (R Z2270 u100 100) 108),(R u108 (R Z2270 u100 100) 108)⟩,Z3413⟩,⟨⟨Z671,(R Z4714 u120 120),Z671,Z671⟩,⟨Z1506,(R Z5381 u100 100),Z1506,Z1506⟩,⟨Z2584,(R (R Z7327 u21 21) u85 85),Z2584,Z2584⟩,Z3722⟩,⟨⟨Z909,(R (R Z4861 u8 8) u100 100),Z909,Z909⟩,⟨(R Z1654 u128 128),(R Z5568 u120 120),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2847,(R (R Z7603 u21 21) u85 85),Z2847,Z2847⟩,Z4098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4146,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u27 Z945 27),(R (R Z4899 u8 8) u120 120),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z1762 u100 100),(R Z5702 u120 120),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u121 Z2940 121),(R (R Z7720 u46 46) u110 110),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z192 u100 100),Z4366,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨Z1158,Z5089,Z1158,Z1158⟩,⟨(R (R u104 (R Z2062 u100 100) 104) u120 120),Z6748,(R (R u104 (R Z2062 u100 100) 104) u120 120),(R (R u104 (R Z2062 u100 100) 104) u120 120)⟩,(R u64 Z3266 64)⟩,⟨⟨Z503,(R Z4568 u100 100),Z503,Z503⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z5209,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨Z2406,(R (R Z7047 u46 46) u110 110),Z2406,Z2406⟩,Z3536⟩,⟨⟨(R u16 Z729 16),(R Z4757 u8 8),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1535,Z5443,Z1535,Z1535⟩,⟨(R u116 Z2677 116),(R (R Z7492 u21 21) u85 85),(R u116 Z2677 116),(R u116 Z2677 116)⟩,Z3825⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4184,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1011 u52 52),Z4953,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R (R (R Z1844 u40 40) u44 44) u52 52),Z5737,(R (R (R Z1844 u40 40) u44 44) u52 52),(R (R (R Z1844 u40 40) u44 44) u52 52)⟩,⟨(R u121 Z2976 121),(R (R Z7840 u46 46) u110 110),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z296,(R Z4432 u100 100),Z296,Z296⟩,⟨(R Z1200 u85 85),Z5112,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R Z2141 u44 44),Z6830,(R Z2141 u44 44),(R Z2141 u44 44)⟩,(R u64 Z3282 64)⟩,⟨⟨(R u91 Z548 91),Z4618,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1403 27),(R (R Z5273 u100 100) u120 120),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 (R u104 Z2466 104) 108),(R (R Z7202 u21 21) u85 85),(R u108 (R u104 Z2466 104) 108),(R u108 (R u104 Z2466 104) 108)⟩,Z3579⟩,⟨⟨(R u16 Z778 16),(R (R Z4789 u8 8) u100 100),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1553,Z5475,Z1553,Z1553⟩,⟨Z2764,Z7537,Z2764,Z2764⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4266,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1032,Z5010,Z1032,Z1032⟩,⟨(R u101 Z1901 101),(R Z5778 u100 100),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u57 Z3117 57)⟩,⟨⟨Z350,Z4472,Z350,Z350⟩,⟨(R Z1227 u8 8),Z5143,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u108 Z2205 108),(R (R Z6926 u46 46) u110 110),(R u108 Z2205 108),(R u108 Z2205 108)⟩,Z3373⟩,⟨⟨(R u108 Z607 108),Z4672,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1476,Z5326,Z1476,Z1476⟩,⟨(R u116 Z2568 116),Z7260,(R u116 Z2568 116),(R u116 Z2568 116)⟩,Z3656⟩,⟨⟨(R u1 Z840 1),(R Z4815 u8 8),(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R u91 Z1596 91),Z5506,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2802 u120 120),(R (R (R (R Z7582 u21 21) u46 46) u85 85) u110 110),(R Z2802 u120 120),(R Z2802 u120 120)⟩,(R Z4040 u8 8)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4310,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1133,(R Z5063 u100 100),Z1133,Z1133⟩,⟨(R u37 Z1974 37),(R Z5848 u120 120),(R u37 Z1974 37),(R u37 Z1974 37)⟩,Z3202⟩,⟨⟨(R u65 Z450 65),Z4528,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1307,Z5175,Z1307,Z1307⟩,⟨(R u108 (R Z2274 u100 100) 108),Z6979,(R u108 (R Z2274 u100 100) 108),(R u108 (R Z2274 u100 100) 108)⟩,Z3436⟩,⟨⟨(R u16 Z682 16),Z4722,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1510,Z5401,Z1510,Z1510⟩,⟨Z2592,(R (R Z7337 u46 46) u110 110),Z2592,Z2592⟩,Z3756⟩,⟨⟨Z918,(R (R Z4866 u8 8) u100 100),Z918,Z918⟩,⟨(R (R Z1658 u80 80) u128 128),Z5587,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R Z2854 u120 120),(R (R Z7624 u21 21) u85 85),(R Z2854 u120 120),(R Z2854 u120 120)⟩,Z4110⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4156,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z970 91),(R Z4903 u8 8),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1787,(R (R Z5713 u100 100) u120 120),Z1787,Z1787⟩,⟨(R u57 Z2947 57),(R (R Z7756 u46 46) u110 110),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),(R Z4384 u100 100),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1180,Z5095,Z1180,Z1180⟩,⟨(R u121 Z2093 121),(R (R Z6793 u21 21) u85 85),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u64 Z3270 64)⟩,⟨⟨Z507,(R Z4578 u100 100),Z507,Z507⟩,⟨(R u91 Z1387 91),Z5214,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2416,(R (R Z7098 u21 21) u85 85),Z2416,Z2416⟩,Z3546⟩,⟨⟨Z761,(R Z4762 u8 8),Z761,Z761⟩,⟨Z1539,Z5452,Z1539,Z1539⟩,⟨(R (R u116 (R Z2696 u100 100) 116) u120 120),(R (R Z7499 u21 21) u85 85),(R (R u116 (R Z2696 u100 100) 116) u120 120),(R (R u116 (R Z2696 u100 100) 116) u120 120)⟩,Z3835⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4202,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1015 u52 52),(R Z4962 u120 120),(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z5747 u120 120),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,(R u121 Z2980 121)⟩,⟨⟨(R Z321 u8 8),Z4442,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1205,Z5116,Z1205,Z1205⟩,⟨(R u108 Z2147 108),(R (R Z6850 u46 46) u110 110),(R u108 Z2147 108),(R u108 Z2147 108)⟩,Z3319⟩,⟨⟨(R u91 Z557 91),(R Z4636 u120 120),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1423 91),Z5301,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u121 Z2516 121),(R (R Z7216 u21 21) u85 85),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3596⟩,⟨⟨(R u16 Z784 16),(R Z4798 u8 8),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u27 Z1564 27),Z5481,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2776 u38 38),Z7558,(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3891⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4276 u100 100),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1036,(R Z5020 u100 100),Z1036,Z1036⟩,⟨(R u104 (R u101 Z1932 101) 104),(R (R Z5784 u100 100) u120 120),(R u104 (R u101 Z1932 101) 104),(R u104 (R u101 Z1932 101) 104)⟩,(R u121 Z3137 121)⟩,⟨⟨Z385,(R Z4500 u120 120),Z385,Z385⟩,⟨Z1232,Z5147,Z1232,Z1232⟩,⟨(R u108 Z2253 108),Z6954,(R u108 Z2253 108),(R u108 Z2253 108)⟩,Z3380⟩,⟨⟨Z621,Z4688,Z621,Z621⟩,⟨(R (R Z1498 u85 85) u89 89),Z5366,(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,⟨Z2574,(R (R Z7280 u46 46) u110 110),Z2574,Z2574⟩,Z3670⟩,⟨⟨Z883,(R Z4836 u8 8),Z883,Z883⟩,⟨(R u16 Z1614 16),Z5533,(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨Z2811,(R (R Z7588 u21 21) u85 85),Z2811,Z2811⟩,Z4066⟩⟩,⟨⟨⟨Z161,Z4326,Z161,Z161⟩,⟨Z1137,(R Z5069 u120 120),Z1137,Z1137⟩,⟨(R u104 (R u101 Z1988 101) 104),Z5852,(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,(R (R Z3210 u110 110) u128 128)⟩,⟨⟨Z472,(R Z4538 u120 120),Z472,Z472⟩,⟨(R Z1331 u25 25),Z5181,(R Z1331 u25 25),(R Z1331 u25 25)⟩,⟨(R u101 Z2313 101),Z6996,(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3445⟩,⟨⟨Z702,Z4730,Z702,Z702⟩,⟨Z1514,(R Z5414 u120 120),Z1514,Z1514⟩,⟨(R (R Z2618 u52 52) u59 59),(R (R Z7356 u46 46) u110 110),(R (R Z2618 u52 52) u59 59),(R (R Z2618 u52 52) u59 59)⟩,Z3776⟩,⟨⟨Z926,(R Z4874 u8 8),Z926,Z926⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z5604 u120 120),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u64 Z2861 64),Z7643,(R u64 Z2861 64),(R u64 Z2861 64)⟩,Z4118⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4130,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z931,(R Z4887 u8 8),Z931,Z931⟩,⟨Z1726,(R Z5616 u100 100),Z1726,Z1726⟩,⟨(R u57 Z2917 57),(R (R Z7673 u46 46) u110 110),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z167 u8 8),Z4348,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R Z1142 u85 85),Z5077,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u101 Z1999 101),Z5872,(R u101 Z1999 101),(R u101 Z1999 101)⟩,Z3257⟩,⟨⟨Z485,Z4548,Z485,Z485⟩,⟨Z1351,Z5191,Z1351,Z1351⟩,⟨(R Z2325 u110 110),Z7006,(R Z2325 u110 110),(R Z2325 u110 110)⟩,Z3491⟩,⟨⟨(R (R Z719 u80 80) u110 110),(R Z4748 u8 8),(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨Z1526,(R Z5427 u120 120),Z1526,Z1526⟩,⟨(R u116 Z2626 116),Z7368,(R u116 Z2626 116),(R u116 Z2626 116)⟩,Z3792⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4168,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u91 Z980 91),(R Z4917 u120 120),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1812 u100 100),Z5722,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u57 Z2952 57),(R (R Z7784 u46 46) u110 110),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R Z4408 u120 120),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1193,Z5103,Z1193,Z1193⟩,⟨(R u121 Z2109 121),(R (R Z6808 u21 21) u85 85),(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u64 Z3275 64)⟩,⟨⟨Z512,Z4590,Z512,Z512⟩,⟨(R u27 Z1395 27),Z5224,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2430,Z7126,Z2430,Z2430⟩,Z3568⟩,⟨⟨Z770,(R Z4770 u8 8),Z770,Z770⟩,⟨Z1544,Z5462,Z1544,Z1544⟩,⟨(R u37 Z2703 37),(R (R Z7516 u46 46) u110 110),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4246,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u116 Z1025 116),Z4978,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u101 Z1893 101),Z5752,(R u101 Z1893 101),(R u101 Z1893 101)⟩,(R (R (R Z3076 u44 44) u52 52) u59 59)⟩,⟨⟨Z331,(R Z4454 u120 120),Z331,Z331⟩,⟨Z1214,Z5136,Z1214,Z1214⟩,⟨Z2170,(R (R Z6872 u46 46) u110 110),Z2170,Z2170⟩,Z3337⟩,⟨⟨(R u16 Z576 16),Z4652,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u91 Z1428 91),Z5316,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2541,(R (R Z7224 u21 21) u85 85),Z2541,Z2541⟩,Z3633⟩,⟨⟨(R u16 Z796 16),(R Z4805 u8 8),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u91 Z1580 91),Z5491,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2786,(R (R Z7569 u21 21) u85 85),Z2786,Z2786⟩,(R (R Z4010 u8 8) u100 100)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4292,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1109,(R Z5052 u120 120),Z1109,Z1109⟩,⟨(R u101 Z1941 101),Z5800,(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R u121 Z3149 121)⟩,⟨⟨(R u104 Z395 104),(R Z4514 u100 100),(R u104 Z395 104),(R u104 Z395 104)⟩,⟨Z1241,Z5162,Z1241,Z1241⟩,⟨(R u108 Z2262 108),(R (R Z6962 u21 21) u85 85),(R u108 Z2262 108),(R u108 Z2262 108)⟩,Z3388⟩,⟨⟨Z668,Z4708,Z668,Z668⟩,⟨Z1503,Z5372,Z1503,Z1503⟩,⟨(R u116 Z2581 116),(R (R Z7320 u21 21) u85 85),(R u116 Z2581 116),(R u116 Z2581 116)⟩,Z3716⟩,⟨⟨Z905,(R Z4856 u8 8),Z905,Z905⟩,⟨Z1634,(R (R Z5547 u100 100) u120 120),Z1634,Z1634⟩,⟨Z2830,(R (R (R (R Z7599 u21 21) u46 46) u85 85) u110 110),Z2830,Z2830⟩,(R Z4084 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4140,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z935,(R Z4893 u8 8),Z935,Z935⟩,⟨(R Z1759 u100 100),Z5661,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u121 Z2932 121),Z7688,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z189 u100 100),Z4360,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R Z1146 u85 85),Z5086,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u104 (R Z2059 u100 100) 104),Z6721,(R u104 (R Z2059 u100 100) 104),(R u104 (R Z2059 u100 100) 104)⟩,(R (R Z3262 u123 123) u128 128)⟩,⟨⟨Z497,(R Z4556 u100 100),Z497,Z497⟩,⟨(R Z1355 u89 89),(R Z5198 u100 100),(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2392,(R (R Z7025 u46 46) u110 110),Z2392,Z2392⟩,Z3510⟩,⟨⟨Z724,(R Z4752 u8 8),Z724,Z724⟩,⟨Z1531,Z5440,Z1531,Z1531⟩,⟨Z2639,Z7390,Z2639,Z2639⟩,Z3817⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4178,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z995,Z4937,Z995,Z995⟩,⟨Z1822,(R Z5734 u120 120),Z1822,Z1822⟩,⟨(R u57 Z2956 57),Z7794,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z287,Z4416,Z287,Z287⟩,⟨(R Z1197 u85 85),Z5107,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2137,(R (R Z6815 u21 21) u85 85),Z2137,Z2137⟩,(R u64 Z3279 64)⟩,⟨⟨(R u91 Z541 91),Z4612,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u27 Z1399 27),(R Z5264 u120 120),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2434,(R (R Z7175 u21 21) u85 85),Z2434,Z2434⟩,Z3575⟩,⟨⟨(R Z774 u80 80),(R Z4782 u8 8),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1548,(R Z5471 u100 100),Z1548,Z1548⟩,⟨(R u101 Z2738 101),(R (R Z7533 u46 46) u110 110),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4258,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1029,Z5005,Z1029,Z1029⟩,⟨(R u101 Z1897 101),(R Z5771 u100 100),(R u101 Z1897 101),(R u101 Z1897 101)⟩,Z3105⟩,⟨⟨Z347,Z4464,Z347,Z347⟩,⟨(R Z1224 u8 8),Z5140,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u108 Z2198 108),Z6908,(R u108 Z2198 108),(R u108 Z2198 108)⟩,Z3353⟩,⟨⟨(R u108 Z600 108),Z4666,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R (R Z1469 u21 21) u25 25),(R Z5323 u120 120),(R (R Z1469 u21 21) u25 25),(R (R Z1469 u21 21) u25 25)⟩,⟨Z2560,Z7246,Z2560,Z2560⟩,Z3644⟩,⟨⟨(R u16 (R Z802 u8 8) 16),(R Z4810 u8 8),(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨(R u91 Z1590 91),(R Z5503 u120 120),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2799,(R (R Z7576 u21 21) u85 85),Z2799,Z2799⟩,(R Z4028 u8 8)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4304,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1114,Z5057,Z1114,Z1114⟩,⟨(R u37 Z1971 37),(R Z5819 u120 120),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u64 Z3173 64)⟩,⟨⟨(R u65 Z434 65),Z4522,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1251 u120 120),Z5170,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u108 (R Z2271 u100 100) 108),(R (R Z6969 u21 21) u85 85),(R u108 (R Z2271 u100 100) 108),(R u108 (R Z2271 u100 100) 108)⟩,Z3415⟩,⟨⟨(R u16 Z672 16),(R Z4716 u120 120),(R u16 Z672 16),(R u16 Z672 16)⟩,⟨Z1507,Z5397,Z1507,Z1507⟩,⟨Z2585,(R (R Z7329 u21 21) u85 85),Z2585,Z2585⟩,Z3724⟩,⟨⟨Z910,(R (R Z4862 u8 8) u100 100),Z910,Z910⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5582 u120 120),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨Z2850,(R (R (R (R Z7618 u21 21) u46 46) u85 85) u110 110),Z2850,Z2850⟩,Z4102⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4148,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u27 Z954 27),(R (R Z4900 u8 8) u120 120),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1763,(R Z5710 u100 100),Z1763,Z1763⟩,⟨(R u121 Z2942 121),(R (R Z7721 u46 46) u110 110),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z193 u100 100),Z4370,(R Z193 u100 100),(R Z193 u100 100)⟩,⟨Z1167,Z5090,Z1167,Z1167⟩,⟨(R (R u104 (R Z2063 u100 100) 104) u120 120),(R (R Z6758 u46 46) u110 110),(R (R u104 (R Z2063 u100 100) 104) u120 120),(R (R u104 (R Z2063 u100 100) 104) u120 120)⟩,(R u64 Z3267 64)⟩,⟨⟨Z504,(R Z4572 u100 100),Z504,Z504⟩,⟨(R u91 Z1379 91),Z5210,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2407,Z7058,Z2407,Z2407⟩,Z3539⟩,⟨⟨(R u16 Z732 16),(R (R Z4758 u8 8) u100 100),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1536,Z5445,Z1536,Z1536⟩,⟨(R u116 Z2682 116),(R (R (R (R Z7495 u21 21) u46 46) u85 85) u110 110),(R u116 Z2682 116),(R u116 Z2682 116)⟩,Z3826⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4186,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1012 u52 52),Z4954,(R Z1012 u52 52),(R Z1012 u52 52)⟩,⟨(R u37 Z1879 37),(R Z5739 u120 120),(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u121 Z2977 121)⟩,⟨⟨Z297,Z4434,Z297,Z297⟩,⟨Z1201,Z5113,Z1201,Z1201⟩,⟨(R Z2142 u46 46),(R (R Z6833 u46 46) u110 110),(R Z2142 u46 46),(R Z2142 u46 46)⟩,(R u64 Z3283 64)⟩,⟨⟨(R u91 Z550 91),Z4620,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1404 27),(R Z5276 u100 100),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2488,(R (R Z7209 u46 46) u110 110),Z2488,Z2488⟩,Z3589⟩,⟨⟨(R u16 Z780 16),(R (R Z4795 u8 8) u120 120),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u27 Z1554 27),Z5478,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2766,(R (R Z7552 u46 46) u110 110),Z2766,Z2766⟩,Z3875⟩⟩,⟨⟨⟨Z87,Z4270,Z87,Z87⟩,⟨(R u116 Z1033 116),Z5011,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u101 Z1902 101),(R (R Z5779 u100 100) u120 120),(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R u57 Z3118 57)⟩,⟨⟨Z352,Z4482,Z352,Z352⟩,⟨Z1228,(R Z5144 u120 120),Z1228,Z1228⟩,⟨(R Z2222 u123 123),Z6927,(R Z2222 u123 123),(R Z2222 u123 123)⟩,Z3375⟩,⟨⟨(R u108 Z611 108),(R Z4678 u120 120),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1483,(R Z5330 u100 100),Z1483,Z1483⟩,⟨(R u116 Z2570 116),Z7262,(R u116 Z2570 116),(R u116 Z2570 116)⟩,Z3658⟩,⟨⟨(R u65 Z859 65),(R (R Z4816 u8 8) u100 100),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u91 Z1597 91),Z5507,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2803 u120 120),(R (R Z7583 u21 21) u85 85),(R Z2803 u120 120),(R Z2803 u120 120)⟩,(R Z4042 u8 8)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4312,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1134,Z5065,Z1134,Z1134⟩,⟨(R u104 (R u101 Z1985 101) 104),(R Z5849 u120 120),(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,(R (R Z3205 u110 110) u128 128)⟩,⟨⟨(R Z455 u89 89),Z4530,(R Z455 u89 89),(R Z455 u89 89)⟩,⟨(R Z1328 u25 25),Z5176,(R Z1328 u25 25),(R Z1328 u25 25)⟩,⟨(R u108 (R Z2275 u100 100) 108),(R (R Z6986 u46 46) u110 110),(R u108 (R Z2275 u100 100) 108),(R u108 (R Z2275 u100 100) 108)⟩,Z3437⟩,⟨⟨(R u16 Z683 16),Z4724,(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1511,Z5402,Z1511,Z1511⟩,⟨Z2594,Z7338,Z2594,Z2594⟩,Z3763⟩,⟨⟨Z920,(R (R Z4867 u8 8) u100 100),Z920,Z920⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5596,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R Z2855 u120 120),(R (R Z7625 u21 21) u85 85),(R Z2855 u120 120),(R Z2855 u120 120)⟩,Z4112⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4158,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z971 91),Z4904,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1788,(R Z5714 u100 100),Z1788,Z1788⟩,⟨(R u57 Z2948 57),(R (R Z7757 u46 46) u110 110),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z4386,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1181,(R Z5098 u120 120),Z1181,Z1181⟩,⟨(R u121 Z2096 121),Z6795,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u64 Z3271 64)⟩,⟨⟨Z508,(R Z4580 u100 100),Z508,Z508⟩,⟨(R u91 Z1388 91),Z5215,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2418,(R (R (R (R Z7101 u21 21) u46 46) u85 85) u110 110),Z2418,Z2418⟩,Z3547⟩,⟨⟨Z763,(R (R Z4764 u8 8) u120 120),Z763,Z763⟩,⟨Z1540,(R Z5454 u100 100),Z1540,Z1540⟩,⟨(R u116 (R Z2697 u100 100) 116),(R (R Z7506 u46 46) u110 110),(R u116 (R Z2697 u100 100) 116),(R u116 (R Z2697 u100 100) 116)⟩,Z3837⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4210,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1018,Z4965,Z1018,Z1018⟩,⟨(R u101 Z1889 101),(R Z5748 u120 120),(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u121 Z2981 121)⟩,⟨⟨(R Z322 u8 8),Z4444,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1206,Z5125,Z1206,Z1206⟩,⟨(R u108 Z2157 108),Z6851,(R u108 Z2157 108),(R u108 Z2157 108)⟩,Z3322⟩,⟨⟨(R u91 Z558 91),Z4642,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1424 91),Z5302,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u121 Z2519 121),(R (R Z7217 u21 21) u85 85),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3603⟩,⟨⟨(R u16 Z787 16),(R Z4801 u8 8),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u27 Z1565 27),Z5485,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2777 u38 38),Z7559,(R Z2777 u38 38),(R Z2777 u38 38)⟩,(R Z3982 u8 8)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4278,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1095,(R Z5038 u120 120),Z1095,Z1095⟩,⟨(R u104 (R u101 Z1934 101) 104),(R (R Z5785 u100 100) u120 120),(R u104 (R u101 Z1934 101) 104),(R u104 (R u101 Z1934 101) 104)⟩,(R u121 Z3138 121)⟩,⟨⟨(R u104 Z386 104),Z4506,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1233,(R (R Z5153 u100 100) u120 120),Z1233,Z1233⟩,⟨(R u108 Z2255 108),Z6956,(R u108 Z2255 108),(R u108 Z2255 108)⟩,Z3382⟩,⟨⟨Z640,Z4692,Z640,Z640⟩,⟨(R (R Z1499 u85 85) u89 89),Z5367,(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,⟨Z2577,(R (R Z7281 u46 46) u110 110),Z2577,Z2577⟩,Z3707⟩,⟨⟨Z894,(R Z4843 u8 8),Z894,Z894⟩,⟨(R u16 Z1620 16),(R Z5538 u120 120),(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨Z2813,(R (R (R (R Z7591 u21 21) u46 46) u85 85) u110 110),Z2813,Z2813⟩,Z4070⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4328,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1138,Z5071,Z1138,Z1138⟩,⟨(R u101 Z1995 101),(R Z5857 u120 120),(R u101 Z1995 101),(R u101 Z1995 101)⟩,Z3211⟩,⟨⟨Z475,(R Z4540 u120 120),Z475,Z475⟩,⟨Z1344,(R Z5187 u120 120),Z1344,Z1344⟩,⟨(R u101 Z2316 101),Z6998,(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3469⟩,⟨⟨Z703,Z4732,Z703,Z703⟩,⟨Z1515,Z5415,Z1515,Z1515⟩,⟨(R (R Z2619 u52 52) u59 59),Z7357,(R (R Z2619 u52 52) u59 59),(R (R Z2619 u52 52) u59 59)⟩,Z3780⟩,⟨⟨Z927,(R Z4875 u8 8),Z927,Z927⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5605,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2863,(R (R Z7646 u46 46) u110 110),Z2863,Z2863⟩,Z4120⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4132,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z932,(R Z4888 u8 8),Z932,Z932⟩,⟨(R Z1734 u38 38),(R Z5647 u120 120),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u57 Z2926 57),(R (R Z7675 u46 46) u110 110),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z172,(R Z4354 u120 120),Z172,Z172⟩,⟨(R Z1143 u85 85),Z5080,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u101 Z2000 101),Z6714,(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R (R Z3258 u123 123) u128 128)⟩,⟨⟨Z486,Z4550,Z486,Z486⟩,⟨Z1352,Z5192,Z1352,Z1352⟩,⟨Z2382,Z7007,Z2382,Z2382⟩,Z3495⟩,⟨⟨(R (R Z721 u80 80) u110 110),(R Z4749 u8 8),(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨Z1527,Z5429,Z1527,Z1527⟩,⟨(R u116 Z2627 116),(R (R Z7383 u46 46) u110 110),(R u116 Z2627 116),(R u116 Z2627 116)⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4170,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z982 91),Z4926,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R Z1813 u100 100),Z5723,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u57 Z2953 57),(R (R Z7785 u46 46) u110 110),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z4410,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1194,Z5104,Z1194,Z1194⟩,⟨Z2112,(R (R Z6809 u21 21) u85 85),Z2112,Z2112⟩,(R u64 Z3276 64)⟩,⟨⟨(R u27 Z518 27),Z4596,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1396 27),(R Z5231 u120 120),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2431,Z7132,Z2431,Z2431⟩,Z3569⟩,⟨⟨(R Z771 u80 80),(R Z4777 u8 8),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1545,Z5463,Z1545,Z1545⟩,⟨(R u101 Z2729 101),Z7519,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4248,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1026,Z4980,Z1026,Z1026⟩,⟨(R u101 Z1894 101),(R Z5760 u100 100),(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u116 (R u108 Z3092 108) 116)⟩,⟨⟨Z332,(R Z4456 u120 120),Z332,Z332⟩,⟨Z1216,Z5137,Z1216,Z1216⟩,⟨(R (R Z2193 u44 44) u59 59),Z6875,(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,Z3341⟩,⟨⟨(R u16 Z582 16),(R Z4658 u120 120),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u91 Z1429 91),(R Z5317 u100 100),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2547,(R (R Z7225 u21 21) u85 85),Z2547,Z2547⟩,Z3635⟩,⟨⟨(R u16 (R Z798 u8 8) 16),(R Z4806 u8 8),(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨(R u91 Z1584 91),Z5493,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2788,(R (R (R (R Z7572 u21 21) u46 46) u85 85) u110 110),Z2788,Z2788⟩,(R (R Z4012 u8 8) u100 100)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4298 u120 120),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1110,(R Z5053 u120 120),Z1110,Z1110⟩,⟨Z1958,(R Z5812 u120 120),Z1958,Z1958⟩,(R u121 Z3150 121)⟩,⟨⟨(R u104 Z398 104),(R Z4516 u100 100),(R u104 Z398 104),(R u104 Z398 104)⟩,⟨Z1244,Z5163,Z1244,Z1244⟩,⟨(R u108 Z2265 108),(R (R (R (R Z6965 u21 21) u46 46) u85 85) u110 110),(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z3390⟩,⟨⟨Z669,(R Z4710 u120 120),Z669,Z669⟩,⟨Z1504,(R Z5375 u100 100),Z1504,Z1504⟩,⟨(R u116 Z2582 116),(R (R Z7321 u21 21) u85 85),(R u116 Z2582 116),(R u116 Z2582 116)⟩,Z3718⟩,⟨⟨Z906,(R Z4857 u8 8),Z906,Z906⟩,⟨Z1643,(R Z5550 u100 100),Z1643,Z1643⟩,⟨Z2831,(R (R Z7600 u21 21) u85 85),Z2831,Z2831⟩,Z4086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4142,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z936,(R Z4896 u8 8),Z936,Z936⟩,⟨(R Z1760 u100 100),Z5662,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u121 Z2933 121),(R (R Z7691 u46 46) u110 110),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z190 u100 100),Z4362,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1147,Z5087,Z1147,Z1147⟩,⟨(R (R u104 (R Z2060 u100 100) 104) u120 120),(R (R Z6725 u46 46) u110 110),(R (R u104 (R Z2060 u100 100) 104) u120 120),(R (R u104 (R Z2060 u100 100) 104) u120 120)⟩,(R Z3263 u123 123)⟩,⟨⟨Z499,(R Z4560 u100 100),Z499,Z499⟩,⟨(R Z1356 u89 89),(R Z5204 u120 120),(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨Z2398,Z7034,Z2398,Z2398⟩,Z3512⟩,⟨⟨(R u16 Z726 16),(R Z4753 u8 8),(R u16 Z726 16),(R u16 Z726 16)⟩,⟨Z1533,Z5441,Z1533,Z1533⟩,⟨(R Z2646 u123 123),(R (R Z7489 u21 21) u85 85),(R Z2646 u123 123),(R Z2646 u123 123)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4180,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1001,Z4950,Z1001,Z1001⟩,⟨(R (R (R Z1839 u40 40) u44 44) u52 52),Z5735,(R (R (R Z1839 u40 40) u44 44) u52 52),(R (R (R Z1839 u40 40) u44 44) u52 52)⟩,⟨(R u121 Z2973 121),(R (R Z7834 u46 46) u110 110),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z294,Z4428,Z294,Z294⟩,⟨(R Z1198 u85 85),Z5108,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R (R Z2138 u44 44) u46 46),(R (R Z6816 u21 21) u85 85),(R (R Z2138 u44 44) u46 46),(R (R Z2138 u44 44) u46 46)⟩,(R u64 Z3280 64)⟩,⟨⟨(R u91 Z544 91),Z4614,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1400 27),Z5266,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2435,(R (R Z7182 u46 46) u110 110),Z2435,Z2435⟩,Z3577⟩,⟨⟨(R Z775 u80 80),(R Z4784 u8 8),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1549,(R Z5472 u100 100),Z1549,Z1549⟩,⟨(R u101 Z2740 101),Z7534,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4262,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u116 Z1030 116),(R Z5008 u120 120),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u101 Z1898 101),(R Z5772 u100 100),(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u57 Z3111 57)⟩,⟨⟨Z348,Z4466,Z348,Z348⟩,⟨(R Z1225 u8 8),Z5141,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u108 Z2201 108),(R (R Z6911 u46 46) u110 110),(R u108 Z2201 108),(R u108 Z2201 108)⟩,Z3359⟩,⟨⟨Z605,Z4668,Z605,Z605⟩,⟨(R Z1470 u25 25),Z5324,(R Z1470 u25 25),(R Z1470 u25 25)⟩,⟨(R Z2563 u52 52),(R (R Z7251 u46 46) u110 110),(R Z2563 u52 52),(R Z2563 u52 52)⟩,Z3645⟩,⟨⟨(R u16 (R Z803 u8 8) 16),(R Z4811 u8 8),(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R u91 Z1591 91),(R Z5504 u120 120),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2800 u120 120),(R (R Z7578 u21 21) u85 85),(R Z2800 u120 120),(R Z2800 u120 120)⟩,(R (R Z4034 u8 8) u120 120)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4306,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1115,Z5059,Z1115,Z1115⟩,⟨(R u37 Z1972 37),Z5841,(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R Z3183 u46 46)⟩,⟨⟨(R u65 Z437 65),Z4524,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1252 u120 120),Z5171,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R u108 Z2272 108),Z6972,(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3417⟩,⟨⟨(R u16 Z673 16),(R Z4718 u120 120),(R u16 Z673 16),(R u16 Z673 16)⟩,⟨Z1508,(R Z5399 u120 120),Z1508,Z1508⟩,⟨Z2586,(R (R Z7330 u21 21) u85 85),Z2586,Z2586⟩,Z3750⟩,⟨⟨Z914,(R (R (R Z4864 u8 8) u100 100) u120 120),Z914,Z914⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z5583 u120 120),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨Z2852,(R (R (R (R Z7620 u21 21) u46 46) u85 85) u110 110),Z2852,Z2852⟩,(R Z4106 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4150 u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 Z964 91),(R Z4901 u8 8),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1765,(R Z5711 u100 100),Z1765,Z1765⟩,⟨(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R Z7735 u46 46) u110 110),(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z4378,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R Z1170 u21 21),Z5091,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u57 Z2067 57),(R (R Z6773 u46 46) u110 110),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u64 Z3268 64)⟩,⟨⟨Z505,(R (R Z4574 u100 100) u120 120),Z505,Z505⟩,⟨(R u91 Z1380 91),(R Z5212 u100 100),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2411,(R (R Z7082 u21 21) u85 85),Z2411,Z2411⟩,Z3543⟩,⟨⟨(R u16 Z733 16),(R Z4759 u8 8),(R u16 Z733 16),(R u16 Z733 16)⟩,⟨Z1537,(R Z5450 u120 120),Z1537,Z1537⟩,⟨(R u116 Z2688 116),(R (R Z7496 u21 21) u85 85),(R u116 Z2688 116),(R u116 Z2688 116)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4188,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1013 u52 52),Z4955,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u37 Z1881 37),Z5740,(R u37 Z1881 37),(R u37 Z1881 37)⟩,(R u121 Z2978 121)⟩,⟨⟨Z298,Z4436,Z298,Z298⟩,⟨Z1202,Z5114,Z1202,Z1202⟩,⟨(R (R Z2143 u44 44) u46 46),(R (R Z6842 u46 46) u110 110),(R (R Z2143 u44 44) u46 46),(R (R Z2143 u44 44) u46 46)⟩,(R u64 Z3284 64)⟩,⟨⟨(R u91 Z554 91),Z4622,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1421 91),(R Z5294 u120 120),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u57 Z2490 57),Z7212,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3591⟩,⟨⟨(R u16 Z781 16),(R Z4796 u8 8),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u27 Z1558 27),Z5479,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2768,(R (R Z7554 u46 46) u110 110),Z2768,Z2768⟩,Z3879⟩⟩,⟨⟨⟨Z88,Z4272,Z88,Z88⟩,⟨(R u116 Z1034 116),(R Z5014 u100 100),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u101 Z1903 101),(R Z5782 u100 100),(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R u121 Z3132 121)⟩,⟨⟨Z382,Z4486,Z382,Z382⟩,⟨Z1229,Z5145,Z1229,Z1229⟩,⟨(R u108 Z2250 108),Z6948,(R u108 Z2250 108),(R u108 Z2250 108)⟩,Z3376⟩,⟨⟨(R Z612 u80 80),(R Z4680 u120 120),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R (R Z1494 u85 85) u89 89),(R Z5363 u100 100),(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,⟨(R u116 Z2571 116),Z7263,(R u116 Z2571 116),(R u116 Z2571 116)⟩,Z3661⟩,⟨⟨(R u65 Z866 65),(R Z4824 u8 8),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1598 91),Z5508,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2805 u120 120),(R (R Z7585 u21 21) u85 85),(R Z2805 u120 120),(R Z2805 u120 120)⟩,Z4050⟩⟩,⟨⟨⟨Z139,Z4320,Z139,Z139⟩,⟨Z1135,Z5066,Z1135,Z1135⟩,⟨(R u104 (R u101 Z1986 101) 104),Z5850,(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,(R (R Z3207 u110 110) u128 128)⟩,⟨⟨Z459,Z4532,Z459,Z459⟩,⟨(R Z1329 u25 25),Z5177,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨Z2276,Z6989,Z2276,Z2276⟩,Z3441⟩,⟨⟨(R u16 Z685 16),Z4726,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1512,(R Z5412 u120 120),Z1512,Z1512⟩,⟨Z2606,Z7341,Z2606,Z2606⟩,Z3774⟩,⟨⟨Z922,(R Z4869 u8 8),Z922,Z922⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5598 u100 100),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R Z2856 u120 120),(R (R Z7630 u21 21) u85 85),(R Z2856 u120 120),(R Z2856 u120 120)⟩,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4162,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 Z973 91),Z4906,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1789,(R Z5715 u100 100),Z1789,Z1789⟩,⟨(R u57 Z2949 57),Z7761,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z4388,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1182,Z5099,Z1182,Z1182⟩,⟨(R u121 Z2100 121),(R (R Z6800 u46 46) u110 110),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u64 Z3272 64)⟩,⟨⟨Z509,(R Z4584 u100 100),Z509,Z509⟩,⟨(R u91 Z1390 91),(R Z5218 u120 120),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2424,(R (R Z7104 u21 21) u85 85),Z2424,Z2424⟩,Z3550⟩,⟨⟨Z764,(R Z4765 u8 8),Z764,Z764⟩,⟨Z1541,Z5457,Z1541,Z1541⟩,⟨(R (R u116 (R Z2698 u100 100) 116) u120 120),Z7509,(R (R u116 (R Z2698 u100 100) 116) u120 120),(R (R u116 (R Z2698 u100 100) 116) u120 120)⟩,Z3840⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4222,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u116 Z1019 116),(R Z4975 u120 120),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u101 Z1890 101),(R Z5749 u120 120),(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u121 Z2982 121)⟩,⟨⟨(R Z323 u8 8),Z4446,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1208,Z5127,Z1208,Z1208⟩,⟨(R u108 Z2158 108),Z6854,(R u108 Z2158 108),(R u108 Z2158 108)⟩,Z3331⟩,⟨⟨Z560,Z4644,Z560,Z560⟩,⟨(R u91 Z1425 91),(R Z5308 u120 120),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u121 Z2523 121),(R (R Z7218 u21 21) u85 85),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3613⟩,⟨⟨(R u16 Z789 16),(R Z4802 u8 8),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u27 Z1566 27),Z5486,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2778 u38 38),Z7564,(R Z2778 u38 38),(R Z2778 u38 38)⟩,(R Z3986 u8 8)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4280,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1106,Z5039,Z1106,Z1106⟩,⟨(R u104 (R u101 Z1935 101) 104),(R Z5786 u100 100),(R u104 (R u101 Z1935 101) 104),(R u104 (R u101 Z1935 101) 104)⟩,(R u121 Z3142 121)⟩,⟨⟨(R u104 Z389 104),Z4508,(R u104 Z389 104),(R u104 Z389 104)⟩,⟨Z1235,(R Z5155 u100 100),Z1235,Z1235⟩,⟨(R u108 Z2256 108),(R (R Z6959 u21 21) u85 85),(R u108 Z2256 108),(R u108 Z2256 108)⟩,Z3384⟩,⟨⟨Z647,(R Z4694 u120 120),Z647,Z647⟩,⟨Z1500,(R Z5369 u120 120),Z1500,Z1500⟩,⟨(R u116 Z2578 116),Z7285,(R u116 Z2578 116),(R u116 Z2578 116)⟩,Z3708⟩,⟨⟨Z896,(R (R Z4849 u8 8) u100 100),Z896,Z896⟩,⟨(R u64 (R u16 Z1622 16) 64),Z5539,(R u64 (R u16 Z1622 16) 64),(R u64 (R u16 Z1622 16) 64)⟩,⟨Z2815,(R (R Z7592 u21 21) u85 85),Z2815,Z2815⟩,Z4078⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z4332 u100 100),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1139,Z5072,Z1139,Z1139⟩,⟨(R u101 Z1996 101),(R Z5869 u120 120),(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u64 Z3219 64)⟩,⟨⟨Z478,Z4542,Z478,Z478⟩,⟨Z1345,(R Z5188 u120 120),Z1345,Z1345⟩,⟨(R u101 Z2317 101),Z6999,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3470⟩,⟨⟨Z705,(R Z4736 u8 8),Z705,Z705⟩,⟨Z1517,Z5416,Z1517,Z1517⟩,⟨(R u116 Z2621 116),Z7359,(R u116 Z2621 116),(R u116 Z2621 116)⟩,Z3784⟩,⟨⟨Z928,(R Z4877 u8 8),Z928,Z928⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5606,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u64 Z2868 64),(R (R Z7654 u46 46) u110 110),(R u64 Z2868 64),(R u64 Z2868 64)⟩,Z4122⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24879 ok24879)
