import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s26445 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3285391) (lf 57349) (lf 57349)) (node (lf 15235063971) (lf 9150422815860589019164) (lf 15235063971) (lf 15235063971)) (node (lf 11953868501719538221060) (lf 7231844329804901122060) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 909419)) (node (node (lf 9740205152083657170950) (lf 1116999920575774750) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 401421) (lf 891811141905858572) (lf 401421) (lf 401421)) (node (lf 13758931085) (lf 7231916388498450808846) (lf 13758931085) (lf 13758931085)) (lf 7852433461)) (node (node (lf 5838675991) (lf 1144030866671910996) (lf 5838675991) (lf 5838675991)) (node (lf 103916265447573) (lf 1071955129416925232) (lf 103916265447573) (lf 103916265447573)) (node (lf 16711868629) (lf 7674638256163890004000) (lf 16711868629) (lf 16711868629)) (lf 9408965512754617893054)) (node (node (lf 720662262378037388) (lf 139650057355316) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 68723570860061) (lf 7305649318299359805448) (lf 68723570860061) (lf 68723570860061)) (node (lf 123709957996704) (lf 11812208688) (lf 123709957996704) (lf 123709957996704)) (lf 3375413))) (node (node (node (lf 1597587) (lf 3219847) (lf 1597587) (lf 1597587)) (node (lf 8412526037914533249156) (lf 9298275991627431346204) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8486466154191170060422) (lf 8781388846397831544844) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 61030076833839)) (node (node (lf 147336437276676) (lf 900827139535339566) (lf 147336437276676) (lf 147336437276676)) (node (lf 7315169293) (lf 76974404853772) (lf 7315169293) (lf 7315169293)) (node (lf 14966972615) (lf 122055320911886) (lf 14966972615) (lf 14966972615)) (lf 2023639)) (node (node (lf 88520954929289) (lf 1144040762276560998) (lf 88520954929289) (lf 88520954929289)) (node (lf 2023609) (lf 1112518863486812228) (lf 2023609) (lf 2023609)) (node (lf 1008923978503880856) (lf 130852622024736) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 3416479)) (node (node (lf 88521357582479) (lf 139651399532616) (lf 88521357582479) (lf 88521357582479)) (node (lf 1135012671898730652) (lf 7305793433487435923464) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 13134604257418382180388) (lf 7674737355146901635140) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3547567))) (node (node (node (lf 13221568645) (lf 13087752250) (lf 13221568645) (lf 13221568645)) (node (lf 1384489) (lf 1112466082901360648) (lf 1384489) (lf 1384489)) (node (lf 14027399365) (lf 7674728317161321299980) (lf 14027399365) (lf 14027399365)) (lf 1941713)) (node (node (lf 1812111379) (lf 1144021519816441908) (lf 1812111379) (lf 1812111379)) (node (lf 131403519221903) (lf 891811142845382682) (lf 131403519221903) (lf 131403519221903)) (node (lf 6107619411) (lf 8191147083631627206676) (lf 6107619411) (lf 6107619411)) (lf 17114816731)) (node (node (lf 50031738740763) (lf 125354795368476) (lf 50031738740763) (lf 50031738740763)) (node (lf 4362543145) (lf 15839158380) (lf 4362543145) (lf 4362543145)) (node (lf 53332690034775) (lf 107763145932836) (lf 53332690034775) (lf 53332690034775)) (lf 3211535)) (node (node (lf 1318945) (lf 138553766936676) (lf 1318945) (lf 1318945)) (node (lf 17114325167) (lf 999873892657643528) (lf 17114325167) (lf 17114325167)) (node (lf 1892455) (lf 936857582734803014) (lf 1892455) (lf 1892455)) (lf 3178833))) (node (node (node (lf 9597689991) (lf 900827138058944536) (lf 9597689991) (lf 9597689991)) (node (lf 97318121808009) (lf 16577003528) (lf 97318121808009) (lf 97318121808009)) (node (lf 1794253) (lf 9396289548) (lf 1794253) (lf 1794253)) (lf 2056419)) (node (node (lf 83418980732527781374738436) (lf 1135014321366990912) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12953460905) (lf 936847139790258212) (lf 12953460905) (lf 12953460905)) (node (lf 14295802005) (lf 87971265249306) (lf 14295802005) (lf 14295802005)) (lf 1139548161054703804)) (node (node (lf 33537051025421) (lf 102265856147496) (lf 33537051025421) (lf 33537051025421)) (node (lf 4094124059) (lf 8190984947447971807240) (lf 4094124059) (lf 4094124059)) (node (lf 140202699579551) (lf 7305793455477668479024) (lf 140202699579551) (lf 140202699579551)) (lf 3277083)) (node (node (lf 123708011454623) (lf 8412471988117571960860) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115288670369) (lf 7305577262904345001996) (lf 106115288670369) (lf 106115288670369)) (node (lf 15504023721) (lf 129757271130206) (lf 15504023721) (lf 15504023721)) (lf 3211615)))) (node (node (node (node (lf 548883) (lf 3391859) (lf 548883) (lf 548883)) (node (lf 6778298403) (lf 8265096193911231774748) (lf 6778298403) (lf 6778298403)) (node (lf 7822338331541218279556) (lf 8191075021639542636556) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 15906726115)) (node (node (lf 110511187370117) (lf 878307491728326696) (lf 110511187370117) (lf 110511187370117)) (node (lf 892965) (lf 12013633548) (lf 892965) (lf 892965)) (node (lf 6376005711) (lf 8707655914397899292686) (lf 6376005711) (lf 6376005711)) (lf 16980549861)) (node (node (lf 10671546515) (lf 1135024766928781398) (lf 10671546515) (lf 10671546515)) (node (lf 134702859460757) (lf 12617932860) (lf 134702859460757) (lf 134702859460757)) (node (lf 14430052505) (lf 7231970441589584003104) (lf 14430052505) (lf 14430052505)) (lf 70927023808609)) (node (node (lf 18144022454287) (lf 123157785346106) (lf 18144022454287) (lf 18144022454287)) (node (lf 8389107741) (lf 738665114269679624) (lf 8389107741) (lf 8389107741)) (node (lf 15504007331) (lf 8781713125362212110384) (lf 15504007331) (lf 15504007331)) (lf 3359031))) (node (node (node (lf 872488965) (lf 3416479) (lf 872488965) (lf 872488965)) (node (lf 3154452519) (lf 9298185920734395400222) (lf 3154452519) (lf 3154452519)) (node (lf 40136939708425) (lf 7305703363693911605260) (lf 40136939708425) (lf 40136939708425)) (lf 13503584176538449985582)) (node (node (lf 112160656171146) (lf 1035935128356700206) (lf 112160656171146) (lf 112160656171146)) (node (lf 7449485359) (lf 12013649934) (lf 7449485359) (lf 7449485359)) (node (lf 14966972559) (lf 8707863079980758712334) (lf 14966972559) (lf 14966972559)) (lf 1693419988264583224)) (node (node (lf 10805780629) (lf 95667712540696) (lf 10805780629) (lf 10805780629)) (node (lf 1564839) (lf 13289021510) (lf 1564839) (lf 1564839)) (node (lf 1794139) (lf 1062937481580478496) (lf 1794139) (lf 1794139)) (lf 3178761)) (node (node (lf 122608365609119) (lf 139652204838996) (lf 122608365609119) (lf 122608365609119)) (node (lf 4362592287) (lf 7674737322161552801800) (lf 4362592287) (lf 4362592287)) (node (lf 130307497681061) (lf 8707800059272789360708) (lf 130307497681061) (lf 130307497681061)) (lf 3260741))) (node (node (node (lf 11074183301) (lf 14362894422) (lf 11074183301) (lf 11074183301)) (node (lf 31339370061833) (lf 806234502379896840) (lf 31339370061833) (lf 31339370061833)) (node (lf 13490495625) (lf 8781532961585907662860) (lf 13490495625) (lf 13490495625)) (lf 130857723101360)) (node (node (lf 14161240211) (lf 1008913531397734458) (lf 14161240211) (lf 14161240211)) (node (lf 1071961176731410598) (lf 1062947928685772826) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14295916691) (lf 107762072190996) (lf 14295916691) (lf 14295916691)) (lf 2072701)) (node (node (lf 87421711769747) (lf 139648446742556) (lf 87421711769747) (lf 87421711769747)) (node (lf 8120639529) (lf 15973376110) (lf 8120639529) (lf 8120639529)) (node (lf 53332690001951) (lf 8707755005684329529380) (lf 53332690001951) (lf 53332690001951)) (lf 3326223)) (node (node (lf 53328528793625) (lf 9371846792941266337816) (lf 53328528793625) (lf 53328528793625)) (node (lf 70922862567473) (lf 6051171644292049518604) (lf 70922862567473) (lf 70922862567473)) (node (lf 13208400238163494748198) (lf 13288603718) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3293521))) (node (node (node (lf 10134610055) (lf 1026927927625547800) (lf 10134610055) (lf 10134610055)) (node (lf 11342749833) (lf 1112470481216372748) (lf 11342749833) (lf 11342749833)) (node (lf 1794255) (lf 8781713105571002810380) (lf 1794255) (lf 1794255)) (lf 1859763)) (node (node (lf 117110136283283) (lf 1008916280780783688) (lf 117110136283283) (lf 117110136283283)) (node (lf 417827) (lf 16577232932) (lf 417827) (lf 417827)) (node (lf 52232641470535) (lf 8191147086930162090010) (lf 52232641470535) (lf 52232641470535)) (lf 70927023595583)) (node (node (lf 33537050976269) (lf 123156577386536) (lf 33537050976269) (lf 33537050976269)) (node (lf 855787295844221082) (lf 6051198663690790535176) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 9371954918371161129118) (lf 7674737344151785357360) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3440927)) (node (node (lf 123708011454617) (lf 7822203199355556839452) (lf 123708011454617) (lf 123708011454617)) (node (lf 869299194305052832) (lf 8781316788803793485836) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 2040037) (lf 15838740588) (lf 2040037) (lf 2040037)) (lf 3375461)))) (node (node (node (node (lf 1204357) (lf 3252619) (lf 1204357) (lf 1204357)) (node (lf 6778429477) (lf 8265105201110486532124) (lf 6778429477) (lf 6778429477)) (node (lf 1630279) (lf 6493992581253686394892) (lf 1630279) (lf 1630279)) (lf 1941613)) (node (node (lf 900812293645844612) (lf 1008913530189774888) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 4094042149) (lf 999897532962947084) (lf 4094042149) (lf 4094042149)) (node (lf 7449731143) (lf 107761669537806) (lf 7449731143) (lf 7449731143)) (lf 16443416757)) (node (node (lf 7895918115861830975622) (lf 1135030264486920288) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9002857885867424759956) (lf 1062952874139287612) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16711852233) (lf 107762877497376) (lf 16711852233) (lf 16711852233)) (lf 70926889590849)) (node (node (lf 52229017165839) (lf 123158187999296) (lf 52229017165839) (lf 52229017165839)) (node (lf 139100906021045) (lf 96766150443016) (lf 139100906021045) (lf 139100906021045)) (node (lf 55531981545509) (lf 8707746011679214305340) (lf 55531981545509) (lf 55531981545509)) (lf 3522871))) (node (node (node (lf 1409392645) (lf 3309953) (lf 1409392645) (lf 1409392645)) (node (lf 6912598055) (lf 9297996775047603634216) (lf 6912598055) (lf 6912598055)) (node (lf 13490512069) (lf 8707655913298387664908) (lf 13490512069) (lf 13490512069)) (lf 16040911023)) (node (node (lf 1216014783430647814) (lf 878307492533633076) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 61026184060943) (lf 846775146168942612) (lf 61026184060943) (lf 61026184060943)) (node (lf 1513262256791076936) (lf 84672327663636) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 2056315)) (node (node (lf 101715631349897) (lf 86871887822876) (lf 101715631349897) (lf 101715631349897)) (node (lf 2023591) (lf 1112518863621029958) (lf 2023591) (lf 2023591)) (node (lf 6107586587) (lf 96768029491236) (lf 6107586587) (lf 6107586587)) (lf 3326217)) (node (node (lf 122608365592731) (lf 138552827412566) (lf 122608365592731) (lf 122608365592731)) (node (lf 12953575611) (lf 891787501600555016) (lf 12953575611) (lf 12953575611)) (node (lf 15906676901) (lf 130855037943876) (lf 15906676901) (lf 15906676901)) (lf 3211591))) (node (node (node (lf 1105927) (lf 15436636262) (lf 1105927) (lf 1105927)) (node (lf 10920724719606218145800) (lf 1112496869227397128) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 14027399305) (lf 8707754992490189996044) (lf 14027399305) (lf 14027399305)) (lf 111830139851395718072385586)) (node (node (lf 46730922074131) (lf 1144021520219095098) (lf 46730922074131) (lf 46730922074131)) (node (lf 1450033) (lf 16577200160) (lf 1450033) (lf 1450033)) (node (lf 46734814781461) (lf 129752305074196) (lf 46734814781461) (lf 46734814781461)) (lf 14020102025499227619388)) (node (node (lf 8043618171440365453450) (lf 109961766567966) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12416622745) (lf 5460866824533992112136) (lf 12416622745) (lf 12416622745)) (node (lf 69825364451359) (lf 122056797306916) (lf 69825364451359) (lf 69825364451359)) (lf 3227925)) (node (node (lf 10625756950164884652056) (lf 8264852999531353325596) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 96716463925156082222497824) (lf 7305550241306580729868) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 16040911047) (lf 122059750096976) (lf 16040911047) (lf 16040911047)) (lf 3490133))) (node (node (node (lf 13356032135) (lf 878304192388087836) (lf 13356032135) (lf 13356032135)) (node (lf 12416524425) (lf 792710503654096908) (lf 12416524425) (lf 12416524425)) (node (lf 1925339) (lf 8707529813608332689422) (lf 1925339) (lf 1925339)) (lf 8121131109)) (node (node (lf 117110136348821) (lf 1135017070347386952) (lf 117110136348821) (lf 117110136348821)) (node (lf 1466531) (lf 891811144321777712) (lf 1466531) (lf 1466531)) (node (lf 12618104422856248573974) (lf 114359544709146) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 115457138711704186634616894)) (node (node (lf 86322065875085) (lf 102266258800686) (lf 86322065875085) (lf 86322065875085)) (node (lf 1548349) (lf 84671522357256) (lf 1548349) (lf 1548349)) (node (lf 70925010329681) (lf 8781541988576371720240) (lf 70925010329681) (lf 70925010329681)) (lf 3277089)) (node (node (lf 1008911880453079196) (lf 8486285986010308657180) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 565315) (lf 6936669403027247153164) (lf 565315) (lf 565315)) (node (lf 2040009) (lf 1071978765695696990) (lf 2040009) (lf 2040009)) (lf 3359079)))) (node (node (node (node (lf 1335431) (lf 3449251) (lf 1335431) (lf 1335431)) (node (lf 125906229436549) (lf 9371954881531346681884) (lf 125906229436549) (lf 125906229436549)) (node (lf 98531217785703672605851654) (lf 7674584201973245181964) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16980484325)) (node (node (lf 1155211) (lf 1135014319756378152) (lf 1155211) (lf 1155211)) (node (lf 7315365937) (lf 1071955127001006092) (lf 7315365937) (lf 7315365937)) (node (lf 7449731087) (lf 8191246159524894654478) (lf 7449731087) (lf 7449731087)) (lf 974935)) (node (node (lf 31338296188949) (lf 1135032463510175844) (lf 31338296188949) (lf 31338296188949)) (node (lf 1515699) (lf 13153894451) (lf 1515699) (lf 1515699)) (node (lf 15101141145) (lf 8707800039481580060704) (lf 15101141145) (lf 15101141145)) (lf 3162371)) (node (node (lf 86441664369572614550765582) (lf 123158724870216) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 139100905971869) (lf 7231970428395444469768) (lf 139100905971869) (lf 139100905971869)) (node (lf 13134604257418382426180) (lf 129754989428796) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3506491))) (node (node (node (lf 4630814725) (lf 13087522846) (lf 4630814725) (lf 4630814725)) (node (lf 15503515811) (lf 9371972920119112007752) (lf 15503515811) (lf 15503515811)) (node (lf 114912455614601) (lf 103363488743436) (lf 114912455614601) (lf 114912455614601)) (lf 1958125)) (node (node (lf 927828394254614662) (lf 1026927929504596020) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 61026049777679) (lf 16577101844) (lf 61026049777679) (lf 61026049777679)) (node (lf 15101206729) (lf 8191093040436098662420) (lf 15101206729) (lf 15101206729)) (lf 114248139091603012690067514)) (node (node (lf 6789122479188201341064) (lf 109961632350236) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 4362543157) (lf 1112518864292118608) (lf 4362543157) (lf 4362543157)) (node (lf 14967070875) (lf 7305757420083579682852) (lf 14967070875) (lf 14967070875)) (lf 3260685)) (node (node (lf 8191075032088930599054) (lf 136354475212896) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12819325103) (lf 122054918258696) (lf 12819325103) (lf 12819325103)) (node (lf 134706081079461) (lf 114362497499206) (lf 134706081079461) (lf 134706081079461)) (lf 3195211))) (node (node (node (lf 4764803079) (lf 878294296514854936) (lf 4764803079) (lf 4764803079)) (node (lf 97318121824393) (lf 1112503466297262088) (lf 97318121824393) (lf 97318121824393)) (node (lf 876635) (lf 8707800028486463782924) (lf 876635) (lf 876635)) (lf 2007251)) (node (node (lf 46731190542357) (lf 1008913531800387648) (lf 46731190542357) (lf 46731190542357)) (node (lf 4362477609) (lf 882803944261713956) (lf 4362477609) (lf 4362477609)) (node (lf 12544308434414017740820) (lf 8781713109969049321492) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 139105000128748)) (node (node (lf 18143888236557) (lf 136350046027806) (lf 18143888236557) (lf 18143888236557)) (node (lf 16711688377) (lf 7231754255613330292744) (lf 16711688377) (lf 16711688377)) (node (lf 105785658228184424664121374) (lf 8707863092075386617892) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3490073)) (node (node (lf 88521357631641) (lf 6420223628153316507676) (lf 88521357631641) (lf 88521357631641)) (node (lf 106115691323553) (lf 639588121490604044) (lf 106115691323553) (lf 106115691323553)) (node (lf 9076870067985174806694) (lf 8707863116264642429008) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3473751))) (node (node (node (lf 9740061028098481635332) (lf 878307491057238046) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 3959808035) (lf 846775145632071692) (lf 3959808035) (lf 3959808035)) (node (lf 14027432133) (lf 6493992582353198022670) (lf 14027432133) (lf 14027432133)) (lf 8389566549)) (node (node (lf 7822230218758660702340) (lf 1026937276360065108) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 93091568025198314593337380) (lf 12013928496) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14430036119) (lf 130852219371546) (lf 14430036119) (lf 14430036119)) (lf 1148555360443678942)) (node (node (lf 103914654638229) (lf 126455514972206) (lf 103914654638229) (lf 103914654638229)) (node (lf 4094124085) (lf 87970057289736) (lf 4094124085) (lf 4094124085)) (node (lf 15101321425) (lf 8781587024572645507120) (lf 15101321425) (lf 15101321425)) (lf 3457321)) (node (node (lf 303139) (lf 7379535384781250838556) (lf 303139) (lf 303139)) (node (lf 1728707) (lf 8781343810401557757964) (lf 1728707) (lf 1728707)) (lf 7449976939) (lf 3539303))))) (node (node (node (node (node (lf 155655) (lf 3309935) (lf 155655) (lf 155655)) (node (lf 1017911383462019235) (lf 9371783744745506291740) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 11953940559313576148996) (lf 7305631306099873546252) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 876643)) (node (node (lf 9740205152083657170948) (lf 1144021518340046878) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 892977) (lf 1112497969007476748) (lf 892977) (lf 892977)) (node (lf 15906480269) (lf 7305703364793423233038) (lf 15906480269) (lf 15906480269)) (lf 16980582645)) (node (node (lf 5838659603) (lf 1008923977362178134) (lf 5838659603) (lf 5838659603)) (node (lf 101716973625493) (lf 1112496872717058108) (lf 101716973625493) (lf 101716973625493)) (node (lf 14430150809) (lf 96767761055776) (lf 14430150809) (lf 14430150809)) (lf 70927023841401)) (node (node (lf 846764701413228692) (lf 109963645616186) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 4362575925) (lf 90169080578056) (lf 4362575925) (lf 4362575925)) (node (lf 1859683) (lf 8707863098672456384560) (lf 1859683) (lf 1859683)) (lf 3391797))) (node (node (node (lf 1597603) (lf 3277179) (lf 1597603) (lf 1597603)) (node (lf 1026919682161262724) (lf 9372062967922403770396) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8486466157489704943750) (lf 738667313292935180) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 69826438291503)) (node (node (lf 85771370446980) (lf 954870335063883822) (lf 85771370446980) (lf 85771370446980)) (node (lf 7315365901) (lf 135799082319884) (lf 7315365901) (lf 7315365901)) (node (lf 16040714439) (lf 129751902421006) (lf 16040714439) (lf 16040714439)) (lf 2039929)) (node (node (lf 10805780631) (lf 1135043458626453624) (lf 10805780631) (lf 10805780631)) (node (lf 1564851) (lf 1112519962998456388) (lf 1564851) (lf 1564851)) (node (lf 1117010369560772760) (lf 10738466848) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 3514795)) (node (node (lf 122606352326807) (lf 123159530176596) (lf 122606352326807) (lf 122606352326807)) (node (lf 1135012671898681500) (lf 107761266884616) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 15906676963) (lf 108864805060676) (lf 15906676963) (lf 15906676963)) (lf 3178821))) (node (node (node (lf 10000375941) (lf 13087801408) (lf 10000375941) (lf 10000375941)) (node (lf 26940786663433) (lf 806222407751811080) (lf 26940786663433) (lf 26940786663433)) (node (lf 14027399365) (lf 107761535320076) (lf 14027399365) (lf 14027399365)) (lf 1941681)) (node (node (lf 82814444134824463330082835) (lf 878307492936286266) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 131403384938639) (lf 12013748250) (lf 131403384938639) (lf 131403384938639)) (node (lf 5839151123) (lf 8707655917696434176020) (lf 5839151123) (lf 5839151123)) (lf 17114816699)) (node (node (lf 10404368998033204142098) (lf 126454307012636) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 4362543129) (lf 15838666860) (lf 4362543129) (lf 4362543129)) (node (lf 69825498701915) (lf 8707745998485074772004) (lf 69825498701915) (lf 69825498701915)) (lf 3244303)) (node (node (lf 18144022470681) (lf 139653278580836) (lf 18144022470681) (lf 18144022470681)) (node (lf 17114325151) (lf 8781713103371979554824) (lf 17114325151) (lf 17114325151)) (node (lf 61029808365639) (lf 122059079008326) (lf 61029808365639) (lf 61029808365639)) (lf 3211601))) (node (node (node (lf 10134560903) (lf 954870333587488792) (lf 10134560903) (lf 10134560903)) (node (lf 11879653541) (lf 999897532694511624) (lf 11879653541) (lf 11879653541)) (node (lf 1925325) (lf 8707863078881247084556) (lf 1925325) (lf 1925325)) (lf 2056403)) (node (node (lf 83418980840616371656237060) (lf 1144021520621748288) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 105564995961000) (lf 11006271524) (lf 105564995961000) (lf 105564995961000)) (node (lf 16443416725) (lf 90170288537626) (lf 16443416725) (lf 16443416725)) (lf 139104597409980)) (node (node (lf 18143888187405) (lf 109962437656616) (lf 18143888187405) (lf 18143888187405)) (node (lf 94905178124558541550665754) (lf 630578723212591112) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9371954918371161194702) (lf 7674728336952530599984) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3490077)) (node (node (lf 106113677893785) (lf 9297915703657241051164) (lf 106113677893785) (lf 106113677893785)) (node (lf 7121298999747529801888) (lf 81373255860236) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 2040039) (lf 130856782774366) (lf 2040039) (lf 2040039)) (lf 3277151)))) (node (node (node (node (lf 9518817198302440767492) (lf 3473779) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 3557105701) (lf 9150539909450900865052) (lf 3557105701) (lf 3557105701)) (node (lf 8412634141899923931268) (lf 8707583855704349605900) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16846266603)) (node (node (lf 110512261243017) (lf 900827139132686376) (lf 110512261243017) (lf 110512261243017)) (node (lf 499725) (lf 9396215820) (lf 499725) (lf 499725)) (node (lf 7449747535) (lf 103363622961166) (lf 7449747535) (lf 7449747535)) (lf 16980549845)) (node (node (lf 14429642899) (lf 1026943873429831776) (lf 14429642899) (lf 14429642899)) (node (lf 134702322458773) (lf 12617441340) (lf 134702322458773) (lf 134702322458773)) (node (lf 16711868569) (lf 103364830920736) (lf 16711868569) (lf 16711868569)) (lf 70927023808577)) (node (node (lf 52229017165851) (lf 125356808634426) (lf 52229017165851) (lf 52229017165851)) (node (lf 106115557187765) (lf 7231916385199915925512) (lf 106115557187765) (lf 106115557187765)) (node (lf 8634112179769926238370) (lf 1062946277673500720) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3408183))) (node (node (node (lf 1409359877) (lf 3441021) (lf 1409359877) (lf 1409359877)) (node (lf 6912548903) (lf 9371972897029367824414) (lf 6912548903) (lf 6912548903)) (node (lf 44535120453641) (lf 7674638245168773726220) (lf 44535120453641) (lf 44535120453641)) (lf 13503584176538181550126)) (node (node (lf 1171471) (lf 1116999921649516590) (lf 1171471) (lf 1171471)) (node (lf 26941189316623) (lf 9530433550) (lf 26941189316623) (lf 26941189316623)) (node (lf 16040714383) (lf 999877191192526862) (lf 16040714383) (lf 16040714383)) (lf 1693423836756623416)) (node (node (lf 101715094446217) (lf 98966247473176) (lf 101715094446217) (lf 101715094446217)) (node (lf 1564823) (lf 13288529990) (lf 1564823) (lf 1564823)) (node (lf 6376087635) (lf 7231916400593078714404) (lf 6376087635) (lf 6376087635)) (lf 3211529)) (node (node (lf 87421577519247) (lf 123159664394326) (lf 87421577519247) (lf 87421577519247)) (node (lf 4228341807) (lf 108860778528776) (lf 4228341807) (lf 4228341807)) (node (lf 125909316706469) (lf 8781587035567761784900) (lf 125909316706469) (lf 125909316706469)) (lf 3293509))) (node (node (node (lf 13221666949) (lf 15033524320) (lf 13221666949) (lf 13221666949)) (node (lf 89462576903014139050622984) (lf 806241099449761800) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 13490495625) (lf 882782501369053196) (lf 13490495625) (lf 13490495625)) (lf 958563)) (node (node (lf 7748434236364146507923) (lf 1026927929907249210) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1071953480082833550) (lf 882803943993278496) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14430134419) (lf 108861583835156) (lf 14430134419) (lf 14430134419)) (lf 68727732019261)) (node (node (lf 6862900449933387776138) (lf 92369580261406) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 8120639513) (lf 1466496) (lf 8120639513) (lf 8120639513)) (node (lf 69825498701855) (lf 114360215797796) (lf 69825498701855) (lf 69825498701855)) (lf 3358995)) (node (node (lf 35736342732825) (lf 9371954879332323426328) (lf 35736342732825) (lf 35736342732825)) (node (lf 70922862567457) (lf 6493893502061884063756) (lf 70922862567457) (lf 70922862567457)) (node (lf 13208400242012120989734) (lf 8781650087062056714310) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3342673))) (node (node (node (lf 11208351879) (lf 1116999920173121560) (lf 11208351879) (lf 11208351879)) (node (lf 101716705222793) (lf 1112477078286237708) (lf 101716705222793) (lf 101716705222793)) (node (lf 1925327) (lf 1062926486464200716) (lf 1925327) (lf 1925327)) (lf 9224480056518695862450)) (node (node (lf 99516339658901) (lf 1026930679290298440) (lf 99516339658901) (lf 99516339658901)) (node (lf 417811) (lf 1062947929356861476) (lf 417811) (lf 417811)) (node (lf 52232641372183) (lf 103364428267546) (lf 52232641372183) (lf 52232641372183)) (lf 69827243663455)) (node (node (lf 10478020867438799962132) (lf 125355600674856) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1126004373065261234) (lf 7305577260705321746440) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 9371954918370892693662) (lf 108863462883376) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3490079)) (node (node (lf 864779649745649816) (lf 7895990175650529263644) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 869299194036617376) (lf 666609719254876172) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1876169) (lf 15972958318) (lf 1876169) (lf 1876169)) (lf 3391845)))) (node (node (node (node (lf 1335429) (lf 3375481) (lf 1335429) (lf 1335429)) (node (lf 125906229436579) (lf 9150548916650155622428) (lf 125906229436579) (lf 125906229436579)) (node (lf 56630687899719) (lf 6936714439023520940044) (lf 56630687899719) (lf 56630687899719)) (lf 8389501029)) (node (node (lf 7379454317793297612932) (lf 1026927928699289640) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 3288637453) (lf 1062947927746248716) (lf 3288637453) (lf 3288637453)) (node (lf 5302181903) (lf 8191237152325639897102) (lf 5302181903) (lf 5302181903)) (lf 991351)) (node (node (lf 1253401) (lf 1144037463741677664) (lf 1253401) (lf 1253401)) (node (lf 9002839869819446395028) (lf 891820490371940420) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14295834777) (lf 8707745996286051516448) (lf 14295834777) (lf 14295834777)) (lf 70926889394241)) (node (node (lf 52228882915343) (lf 136352327729216) (lf 52228882915343) (lf 52228882915343)) (node (lf 106115557138589) (lf 8191147077034557440008) (lf 106115557138589) (lf 106115557138589)) (node (lf 64328745918533) (lf 108864268189756) (lf 64328745918533) (lf 64328745918533)) (lf 3359035))) (node (node (node (lf 2483134469) (lf 10201096216) (lf 2483134469) (lf 2483134469)) (node (lf 11745435815) (lf 9298059832039456702516) (lf 11745435815) (lf 11745435815)) (node (lf 110514274869385) (lf 8781442889593360089100) (lf 110514274869385) (lf 110514274869385)) (lf 17114718383)) (node (node (lf 1216014783430770703) (lf 900827139937992756) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 3154436111) (lf 882803943187972116) (lf 3154436111) (lf 3154436111)) (node (lf 184723389923400) (lf 87970862596116) (lf 184723389923400) (lf 184723389923400)) (lf 8523849851)) (node (node (lf 10805780617) (lf 92369446043676) (lf 10805780617) (lf 10805780617)) (node (lf 2023575) (lf 13960110160) (lf 2023575) (lf 2023575)) (node (lf 8255135771) (lf 8191147092427720228900) (lf 8255135771) (lf 8255135771)) (lf 3178765)) (node (node (lf 122606218043535) (lf 139652339056726) (lf 122606218043535) (lf 122606218043535)) (node (lf 12953575599) (lf 114358336749576) (lf 12953575599) (lf 12953575599)) (node (lf 16443547845) (lf 13154385988) (lf 16443547845) (lf 16443547845)) (lf 3227975))) (node (node (node (lf 1006706695) (lf 16644595832) (lf 1006706695) (lf 1006706695)) (node (lf 97318121824421) (lf 891787497708085256) (lf 97318121824421) (lf 97318121824421)) (node (lf 1646729) (lf 8781541968785162420236) (lf 1646729) (lf 1646729)) (lf 2023669)) (node (node (lf 46731190509587) (lf 900827140743299136) (lf 46731190509587) (lf 46731190509587)) (node (lf 3288719401) (lf 1062937480237834272) (lf 3288719401) (lf 3288719401)) (node (lf 64327135043605) (lf 130851816718356) (lf 64327135043605) (lf 64327135043605)) (lf 14020088513050675347516)) (node (node (lf 8043618172539877081226) (lf 117658348077086) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 16711622837) (lf 6051162634893771505672) (lf 16711622837) (lf 16711622837)) (node (lf 69825364418591) (lf 129753378816036) (lf 69825364418591) (lf 69825364418591)) (lf 3277077)) (node (node (lf 10625756967207516225564) (lf 8412426952121298173980) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 96718788228421268288241712) (lf 78074720927756) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16040911015) (lf 129756331606096) (lf 16040911015) (lf 16040911015)) (lf 3359063))) (node (node (node (lf 7305658333200028598407) (lf 1008913529384468508) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 6789194545579406164104) (lf 806241099718197260) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1794187) (lf 84671925010446) (lf 1794187) (lf 1794187)) (lf 8121131093)) (node (node (lf 6641530511650192507012) (lf 1144024269602144328) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1466515) (lf 1112497971423395888) (lf 1466515) (lf 1466515)) (node (lf 14967038163) (lf 8707800036183045177370) (lf 14967038163) (lf 14967038163)) (lf 140204578824415)) (node (node (lf 103914386186389) (lf 109962840309806) (lf 103914386186389) (lf 103914386186389)) (node (lf 35738222026805) (lf 6051252706886319079432) (lf 35738222026805) (lf 35738222026805)) (node (lf 53332689952801) (lf 114361021104176) (lf 53332689952801) (lf 53332689952801)) (lf 3326241)) (node (node (lf 1008911880453079192) (lf 9150368772665060474908) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 581699) (lf 7674539165976971395084) (lf 581699) (lf 581699)) (lf 2039977) (lf 3408231)))) (node (node (node (node (lf 1597575) (lf 3473785) (lf 1597575) (lf 1597575)) (node (lf 810740302977712260) (lf 9150611967044938924060) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 8486466157489772093634) (lf 90169349013516) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 15906676941)) (node (node (lf 1171595) (lf 1144021519011135528) (lf 1171595) (lf 1171595)) (node (lf 7315267597) (lf 1071933685114978316) (lf 7315267597) (lf 7315267597)) (node (lf 14027448519) (lf 8707754993589701623822) (lf 14027448519) (lf 14027448519)) (lf 2040055)) (node (node (lf 31337759285257) (lf 1144039662764933220) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564857) (lf 13154803780) (lf 1564857) (lf 1564857)) (node (lf 16711950489) (lf 8781587015776552484896) (lf 16711950489) (lf 16711950489)) (lf 3195139)) (node (node (lf 88521357615247) (lf 125357748158536) (lf 88521357615247) (lf 88521357615247)) (node (lf 864795044787683484) (lf 7305757404690416893960) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 13134604257418382426148) (lf 130854501072956) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3350935))) (node (node (node (lf 9463472261) (lf 13087604776) (lf 9463472261) (lf 9463472261)) (node (lf 11745419399) (lf 9372062992111659581512) (lf 11745419399) (lf 11745419399)) (node (lf 1646791) (lf 8707709956493916209164) (lf 1646791) (lf 1646791)) (lf 16040960177)) (node (node (lf 927837190347636870) (lf 1035935128759353396) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 61027123585039) (lf 1062930883906732052) (lf 61027123585039) (lf 61027123585039)) (node (lf 1008921229322191048) (lf 8707601874500905631764) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 17114833147)) (node (node (lf 1269787) (lf 116558702215196) (lf 1269787) (lf 1269787)) (node (lf 3825639465) (lf 14899634270) (lf 3825639465) (lf 3825639465)) (node (lf 14698569883) (lf 103365099356196) (lf 14698569883) (lf 14698569883)) (lf 3293453)) (node (node (lf 8191210140627843104918) (lf 138553498501216) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12819325087) (lf 129751499767816) (lf 12819325087) (lf 12819325087)) (node (lf 130307497435301) (lf 8191291226307494019142) (lf 130307497435301) (lf 130307497435301)) (lf 3260747))) (node (node (node (lf 1543626759) (lf 878297595049787416) (lf 1543626759) (lf 1543626759)) (node (lf 11879653543) (lf 9127223304) (lf 11879653543) (lf 11879653543)) (node (lf 1486246157188972610) (lf 122055186694156) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 2007219)) (node (node (lf 46732801155093) (lf 1026927930309902400) (lf 46732801155093) (lf 46732801155093)) (node (lf 106114751783081) (lf 1112496871106445348) (lf 106114751783081) (lf 106114751783081)) (node (lf 14295916741) (lf 1062930884510711828) (lf 14295916741) (lf 14295916741)) (lf 1139548161054703804)) (node (node (lf 33537319477275) (lf 138549069316126) (lf 33537319477275) (lf 33537319477275)) (node (lf 12416524441) (lf 7305541231908302716936) (lf 12416524441) (lf 12416524441)) (node (lf 105785658228184424395685918) (lf 1062939680603734052) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3162395)) (node (node (lf 106113677910173) (lf 6862945485923151052828) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115557171377) (lf 6051198665889813790732) (lf 106115557171377) (lf 106115557171377)) (node (lf 1892581) (lf 8781650092559614853200) (lf 1892581) (lf 1892581)) (lf 3490135))) (node (node (node (lf 9740205143286557491204) (lf 954870333990141982) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1342130966965370914) (lf 1112492471449255948) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 15906513101) (lf 6936714440123032567822) (lf 15906513101) (lf 15906513101)) (lf 8389566517)) (node (node (lf 7822230220957683957892) (lf 1035944475614822484) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 93091568025198314593337364) (lf 11812134960) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9076798001593970114710) (lf 10335813658) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1148555360443678910)) (node (node (lf 103914654638221) (lf 136351119769646) (lf 103914654638221) (lf 103914654638221)) (node (lf 68723570860085) (lf 8707583853505326350344) (lf 68723570860085) (lf 68723570860085)) (node (lf 15101321377) (lf 122057602613296) (lf 15101321377) (lf 15101321377)) (lf 3506473)) (node (node (lf 319523) (lf 7822257242551085383708) (lf 319523) (lf 319523)) (node (lf 1859779) (lf 6051252709085342334988) (lf 1859779) (lf 1859779)) (lf 893035) (lf 3244397))))) (node (node (node (node (node (lf 286727) (lf 3482023) (lf 286727) (lf 286727)) (node (lf 1351717) (lf 9298059818845317169180) (lf 1351717) (lf 1351717)) (node (lf 11953940565910645915652) (lf 7674566187574735667212) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 1007723)) (node (node (lf 110511187370119) (lf 878297596123529256) (lf 110511187370119) (lf 110511187370119)) (node (lf 499749) (lf 936847138179645452) (lf 499749) (lf 499749)) (node (lf 1695823) (lf 96766553096206) (lf 1695823) (lf 1695823)) (lf 16712114389)) (node (node (lf 5838725143) (lf 1026938375871692886) (lf 5838725143) (lf 5838725143)) (node (lf 103915996881045) (lf 891816092325429308) (lf 103915996881045) (lf 103915996881045)) (node (lf 16711950551) (lf 8191147090228696973344) (lf 16711950551) (lf 16711950551)) (lf 70927023841377)) (node (node (lf 846763051944411276) (lf 116560715481146) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 68723839311901) (lf 8191093033839028895752) (lf 68723839311901) (lf 68723839311901)) (node (lf 6913040483) (lf 8781650074967428808752) (lf 6913040483) (lf 6913040483)) (lf 3473717))) (node (node (node (lf 7158066364012550996100) (lf 3375485) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1026919682362613892) (lf 8265042151815214858270) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1646665) (lf 6936768482219049484300) (lf 1646665) (lf 1646665)) (lf 13503584176538450182222)) (node (node (lf 918820095354028164) (lf 1008913530592428078) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1433647) (lf 882803942785318926) (lf 1433647) (lf 1433647)) (node (lf 13893165199) (lf 130851414065166) (lf 13893165199) (lf 13893165199)) (lf 1693423836756623476)) (node (node (lf 10268893321) (lf 1144050657881211000) (lf 10268893321) (lf 10268893321)) (node (lf 1466535) (lf 1112503470458011718) (lf 1466535) (lf 1466535)) (node (lf 1117015867253129368) (lf 8707863089876363362336) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 3547567)) (node (node (lf 105014166282383) (lf 136353669906516) (lf 105014166282383) (lf 105014166282383)) (node (lf 4362592315) (lf 8707745983091911983112) (lf 4362592315) (lf 4362592315)) (node (lf 15369789637) (lf 891820486949388356) (lf 15369789637) (lf 15369789637)) (lf 3195205))) (node (node (node (lf 11074117765) (lf 13423370312) (lf 11074117765) (lf 11074117765)) (node (lf 26940786647049) (lf 806225706286743560) (lf 26940786647049) (lf 26940786647049)) (node (lf 114912455598217) (lf 8191237151226128269324) (lf 114912455598217) (lf 114912455598217)) (lf 15906513073)) (node (node (lf 10403094675) (lf 900827140340645946) (lf 10403094675) (lf 10403094675)) (node (lf 131404458745999) (lf 16577151002) (lf 131404458745999) (lf 131404458745999)) (node (lf 14430150867) (lf 7231970434992514236436) (lf 14430150867) (lf 14430150867)) (lf 16846250171)) (node (node (lf 10404369013426501156891) (lf 136349911810076) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 8120705081) (lf 16577822828) (lf 8120705081) (lf 8120705081)) (node (lf 53332690034719) (lf 108862657576996) (lf 53332690034719) (lf 53332690034719)) (lf 3260687)) (node (node (lf 35736342749213) (lf 138555109113976) (lf 35736342749213) (lf 35736342749213)) (node (lf 1581121) (lf 1062924287440945160) (lf 1581121) (lf 1581121)) (node (lf 61029808136231) (lf 129755660517446) (lf 61029808136231) (lf 61029808136231)) (lf 3244369))) (node (node (node (lf 11208302727) (lf 1008889885857701912) (lf 11208302727) (lf 11208302727)) (node (lf 101716168319113) (lf 1062947927477813256) (lf 101716168319113) (lf 101716168319113)) (node (lf 1679499) (lf 8781650055176219508748) (lf 1679499) (lf 1679499)) (lf 2056371)) (node (node (lf 99516071190675) (lf 954873085252239432) (lf 99516071190675) (lf 99516071190675)) (node (lf 434227) (lf 12013830180) (lf 434227) (lf 434227)) (node (lf 1098995421161226388) (lf 7674638252865355120666) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 2089087)) (node (node (lf 33537319477269) (lf 116559507521576) (lf 33537319477269) (lf 33537319477269)) (node (lf 105016045559963) (lf 78074452492296) (lf 105016045559963) (lf 105016045559963)) (node (lf 8265145767599913156766) (lf 107763951239216) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3359007)) (node (node (lf 123705863938201) (lf 6862972507520915324956) (lf 123705863938201) (lf 123705863938201)) (node (lf 869299194305118384) (lf 8191020978444014092300) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1892553) (lf 14899216478) (lf 1892553) (lf 1892553)) (lf 3318163)))) (node (node (node (node (lf 1106053) (lf 3506547) (lf 1106053) (lf 1106053)) (node (lf 6778331173) (lf 9298113862040845713436) (lf 6778331173) (lf 6778331173)) (node (lf 8412670170696942895236) (lf 8781370831999322030092) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16040943843)) (node (node (lf 756688309476966532) (lf 954870334661230632) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 892989) (lf 16577036300) (lf 892989) (lf 892989)) (node (lf 5436465167) (lf 8707709957593427836942) (lf 5436465167) (lf 5436465167)) (lf 16980549813)) (node (node (lf 10671546503) (lf 1035951072684589152) (lf 10671546503) (lf 10671546503)) (node (lf 6936804533563976614036) (lf 16577429564) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16711950549) (lf 8191201133424225517600) (lf 16711950549) (lf 16711950549)) (lf 70927023611969)) (node (node (lf 18144022421519) (lf 136351925076026) (lf 18144022421519) (lf 18144022421519)) (node (lf 106115557187741) (lf 7305703361494888349704) (lf 106115557187741) (lf 106115557187741)) (node (lf 1876069) (lf 7305793462074738245692) (lf 1876069) (lf 1876069)) (lf 3424567))) (node (node (node (lf 2483101701) (lf 3383707) (lf 2483101701) (lf 2483101701)) (node (lf 3154436131) (lf 7896044225443127574568) (lf 3154436131) (lf 3154436131)) (node (lf 44535120437257) (lf 96766418878476) (lf 44535120437257) (lf 44535120437257)) (lf 110621361574202983892762670)) (node (node (lf 1215997190170861574) (lf 1135014320159031342) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 34637904994319) (lf 1071955127135223822) (lf 34637904994319) (lf 34637904994319)) (node (lf 1712209) (lf 8781713106670514438158) (lf 1712209) (lf 1712209)) (lf 2040053)) (node (node (lf 10268876937) (lf 102264782405656) (lf 10268876937) (lf 10268876937)) (node (lf 2023615) (lf 16577511494) (lf 2023615) (lf 2023615)) (node (lf 8255168603) (lf 7305703376888051138596) (lf 8255168603) (lf 8255168603)) (lf 3227913)) (node (node (lf 105014032031887) (lf 125358687682646) (lf 105014032031887) (lf 105014032031887)) (node (lf 4228341791) (lf 8191246156226359771144) (lf 4228341791) (lf 4228341791)) (node (lf 16443613413) (lf 122058944790596) (lf 16443613413) (lf 16443613413)) (lf 3342661))) (node (node (node (lf 13221798021) (lf 15033983072) (lf 13221798021) (lf 13221798021)) (node (lf 10920724719606218145828) (lf 846775145363636232) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1712329) (lf 108861046964236) (lf 1712329) (lf 1712329)) (lf 1007699)) (node (node (lf 1220629) (lf 1116999922454822970) (lf 1220629) (lf 1220629)) (node (lf 1071961176731410574) (lf 1112496870838009888) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 8043744303020015894674) (lf 114359142055956) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 70926889492541)) (node (node (lf 8043492070650799079562) (lf 98966650126366) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953526453) (lf 2023552) (lf 12953526453) (lf 12953526453)) (node (lf 69825364451415) (lf 8707800041680603316260) (lf 69825364451415) (lf 69825364451415)) (lf 3178773)) (node (node (lf 53328528777241) (lf 6420178592157042720796) (lf 53328528777241) (lf 53328528777241)) (node (lf 70922862534689) (lf 6936615359831718608908) (lf 70922862534689) (lf 70922862534689)) (node (lf 16040911075) (lf 8781713137456840015942) (lf 16040911075) (lf 16040911075)) (lf 3375445))) (node (node (node (lf 13355835527) (lf 1135014318682636312) (lf 13355835527) (lf 13355835527)) (node (lf 12416589993) (lf 806234502648332300) (lf 12416589993) (lf 12416589993)) (node (lf 1794243) (lf 1071933685718958092) (lf 1794243) (lf 1794243)) (lf 2007157)) (node (node (lf 99516071190661) (lf 1035937878545055816) (lf 99516071190661) (lf 99516071190661)) (node (lf 1482931) (lf 882803945067020336) (lf 1482931) (lf 1482931)) (node (lf 12618104422856248672278) (lf 107762474844186) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 69827243663423)) (node (node (lf 88521223397517) (lf 138549740404776) (lf 88521223397517) (lf 88521223397517)) (node (lf 9224227824150620029082) (lf 81372987424776) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9371950412022486253726) (lf 8191246178216592326704) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3178785)) (node (node (lf 1008894837821505688) (lf 8264925057125391384604) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 869298094524989600) (lf 6051225687487578062860) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 1876137) (lf 8781713150650979549278) (lf 1876137) (lf 1876137)) (lf 3457381)))) (node (node (node (node (lf 1597573) (lf 3408249) (lf 1597573) (lf 1597573)) (node (lf 99517145063557) (lf 9371909845535072895004) (lf 99517145063557) (lf 99517145063557)) (node (lf 98531217821735768226848834) (lf 7231862344203410636812) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 1639378441399517284)) (node (node (lf 900812294652502150) (lf 1035935127954047016) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 7315267621) (lf 1112518859728715788) (lf 7315267621) (lf 7315267621)) (node (lf 7449862223) (lf 8781532962685419290638) (lf 7449862223) (lf 7449862223)) (lf 1040503)) (node (node (lf 18143619768329) (lf 1035953271707844708) (lf 18143619768329) (lf 18143619768329)) (node (lf 466983) (lf 1112497972765573188) (lf 466983) (lf 466983)) (node (lf 16711852185) (lf 108862389141536) (lf 16711852185) (lf 16711852185)) (lf 70926620958785)) (node (node (lf 52228882882575) (lf 138551351017536) (lf 52228882882575) (lf 52228882882575)) (node (lf 139101174472885) (lf 8707655911099364409352) (lf 139101174472885) (lf 139101174472885)) (node (lf 59930162274341) (lf 114361826410556) (lf 59930162274341) (lf 59930162274341)) (lf 3391803))) (node (node (node (lf 4630618117) (lf 13087473688) (lf 4630618117) (lf 4630618117)) (node (lf 15503532199) (lf 9298185932829023305780) (lf 15503532199) (lf 15503532199)) (node (lf 14027399367) (lf 7231970430594467725324) (lf 14027399367) (lf 14027399367)) (lf 140203773452463)) (node (node (lf 9961593105864873598982) (lf 954870335466537012) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 4228243471) (lf 891811142442729492) (lf 4228243471) (lf 4228243471)) (node (lf 184724396580942) (lf 7231862348601457147924) (lf 184724396580942) (lf 184724396580942)) (lf 8389615675)) (node (node (lf 12416458905) (lf 95667980976156) (lf 12416458905) (lf 12416458905)) (node (lf 9076653869361316282518) (lf 16577593424) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14967070931) (lf 8707655926492527198244) (lf 14967070931) (lf 14967070931)) (lf 3195149)) (node (node (lf 122608365592719) (lf 125359358771296) (lf 122608365592719) (lf 122608365592719)) (node (lf 12953575583) (lf 8707800026287440527368) (lf 12953575583) (lf 12953575583)) (node (lf 16443547813) (lf 999906878006476868) (lf 16443547813) (lf 16443547813)) (lf 3293511))) (node (node (node (lf 1543577607) (lf 16913031292) (lf 1543577607) (lf 1543577607)) (node (lf 92919941079177) (lf 891811141637423112) (lf 92919941079177) (lf 92919941079177)) (node (lf 745551) (lf 891789700623810572) (lf 745551) (lf 745551)) (lf 2056437)) (node (node (lf 46732801122323) (lf 954870336271843392) (lf 46732801122323) (lf 46732801122323)) (node (lf 4362477615) (lf 1062937480976498720) (lf 4362477615) (lf 4362477615)) (node (lf 1531287650685304900) (lf 9933160468) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 139105067180221)) (node (node (lf 1286173) (lf 123155906297886) (lf 1286173) (lf 1286173)) (node (lf 12953526441) (lf 6493884492663606050824) (lf 12953526441) (lf 12953526441)) (node (lf 105785658228184424664186958) (lf 130852890460196) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 3375385)) (node (node (lf 10625756967207516225560) (lf 9150296715071022415900) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 106115691421873) (lf 8190993956846249820172) (lf 106115691421873) (lf 106115691421873)) (node (lf 15503777959) (lf 130855843250256) (lf 15503777959) (lf 15503777959)) (lf 3408215))) (node (node (node (lf 1122313) (lf 1144021518205829148) (lf 1122313) (lf 1122313)) (node (lf 385059) (lf 792710508217499660) (lf 385059) (lf 385059)) (node (lf 1925259) (lf 87970459942926) (lf 1925259) (lf 1925259)) (lf 8121131061)) (node (node (lf 7822122132367603810436) (lf 963886881576763476) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1482805) (lf 936847140595564592) (lf 1482805) (lf 1482805)) (node (lf 14430134471) (lf 122056126218266) (lf 14430134471) (lf 14430134471)) (lf 140204578824383)) (node (node (lf 103914386186381) (lf 123156980039726) (lf 103914386186381) (lf 103914386186381)) (node (lf 4362575931) (lf 6493974564656153624584) (lf 4362575931) (lf 4362575931)) (node (lf 70925010329633) (lf 8191291214212866113584) (lf 70925010329633) (lf 70925010329633)) (lf 3375401)) (node (node (lf 1008911880453062808) (lf 9297942725255005323292) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 1614019) (lf 84671790792716) (lf 1614019) (lf 1614019)) (lf 1646761) (lf 3457383)))) (node (node (node (node (lf 1204363) (lf 3539321) (lf 1204363) (lf 1204363)) (node (lf 1026919682362613922) (lf 9298185919634883772444) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 7896134315035445444742) (lf 8191093036038052151308) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 1135037413930598604)) (node (node (lf 1269899) (lf 878300895061114926) (lf 1269899) (lf 1269899)) (node (lf 4093943821) (lf 76974404296716) (lf 4093943821) (lf 4093943821)) (node (lf 14966989007) (lf 114358739402766) (lf 14966989007) (lf 14966989007)) (lf 2089207)) (node (node (lf 31338296188937) (lf 1117019164512288870) (lf 31338296188937) (lf 31338296188937)) (node (lf 1515687) (lf 13154312260) (lf 1515687) (lf 1515687)) (node (lf 16711753881) (lf 122056528871456) (lf 16711753881) (lf 16711753881)) (lf 3227907)) (node (node (lf 105014166282395) (lf 136352864600136) (lf 105014166282395) (lf 105014166282395)) (node (lf 1135012671898730676) (lf 103363220307976) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 13134568224772871192612) (lf 12617515068) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3375425))) (node (node (node (lf 10000343173) (lf 13087653934) (lf 10000343173) (lf 10000343173)) (node (lf 15503581351) (lf 9150621006130030886998) (lf 15503581351) (lf 15503581351)) (node (lf 13490512009) (lf 8781496932788888633356) (lf 13490512009) (lf 13490512009)) (lf 1958097)) (node (node (lf 927837191354310794) (lf 1116999922052169780) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 97318524477583) (lf 806234503587856410) (lf 97318524477583) (lf 97318524477583)) (node (lf 5839167571) (lf 7231916391796985692180) (lf 5839167571) (lf 5839167571)) (lf 16980598971)) (node (node (lf 32437673631771) (lf 117658213859356) (lf 32437673631771) (lf 32437673631771)) (node (lf 3825639449) (lf 16577708126) (lf 3825639449) (lf 3825639449)) (node (lf 16846119067) (lf 8707709969688055742500) (lf 16846119067) (lf 16846119067)) (lf 3326221)) (node (node (lf 8191210140627843104910) (lf 139653010145376) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 17114325179) (lf 130851011411976) (lf 17114325179) (lf 17114325179)) (node (lf 134705543946405) (lf 8707800060372300988486) (lf 134705543946405) (lf 134705543946405)) (lf 3293515))) (node (node (node (lf 2617368583) (lf 878300893584719896) (lf 2617368583) (lf 2617368583)) (node (lf 11342766217) (lf 12013600776) (lf 11342766217) (lf 11342766217)) (node (lf 1695949) (lf 129751768203276) (lf 1695949) (lf 1695949)) (lf 2056439)) (node (node (lf 46732801187861) (lf 1035935129564659776) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879702697) (lf 891811143516471332) (lf 11879702697) (lf 11879702697)) (node (lf 14295916693) (lf 7231844337501482516506) (lf 14295916693) (lf 14295916693)) (lf 139105000128700)) (node (node (lf 15944730714125) (lf 139648580960286) (lf 15944730714125) (lf 15944730714125)) (node (lf 9150449853405299277976) (lf 7674476113383164837896) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 140202833862871) (lf 7231970450385677025328) (lf 140202833862871) (lf 140202833862871)) (lf 3195163)) (node (node (lf 106113677910169) (lf 7822176177757792567324) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115557171361) (lf 6493920523659648335884) (lf 106115557171361) (lf 106115557171361)) (node (lf 16711999717) (lf 8781713142954398154832) (lf 16711999717) (lf 16711999717)) (lf 3539287))) (node (node (node (lf 9740205152082650513412) (lf 1008913529518686238) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 401445) (lf 882803942651101196) (lf 401445) (lf 401445)) (node (lf 14027432077) (lf 90169483231246) (lf 14027432077) (lf 14027432077)) (lf 7852564565)) (node (node (lf 7822230220957885309060) (lf 1117009268907638868) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 93091568007182266614972436) (lf 16577331248) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 15101255893) (lf 90170691190816) (lf 15101255893) (lf 15101255893)) (lf 1148555360443547838)) (node (node (lf 103914386137229) (lf 102266661453876) (lf 103914386137229) (lf 103914386137229)) (node (lf 4094124061) (lf 6493992579054663139336) (lf 4094124061) (lf 4094124061)) (node (lf 123710025113761) (lf 129754184122416) (lf 123710025113761) (lf 123710025113761)) (lf 3522857)) (node (node (lf 811043) (lf 8264979100320919928860) (lf 811043) (lf 811043)) (node (lf 1613893) (lf 6493974566855176880140) (lf 1613893) (lf 1613893)) (lf 7449960547) (lf 3309933))))) (node (node (node (node (node (lf 548871) (lf 3359091) (lf 548871) (lf 548871)) (node (lf 55528088969251) (lf 9371846795140289593372) (lf 55528088969251) (lf 55528088969251)) (node (lf 8412670172896167502018) (lf 87970325725196) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 16040960235)) (node (node (lf 92919001325701) (lf 878300894658461736) (lf 92919001325701) (lf 92919001325701)) (node (lf 303117) (lf 9395658764) (lf 303117) (lf 303117)) (node (lf 5436465223) (lf 8191147080333092323342) (lf 5436465223) (lf 5436465223)) (lf 16712114357)) (node (node (lf 10671562903) (lf 1117010368419266646) (lf 10671562903) (lf 10671562903)) (node (lf 134702859460773) (lf 12616958003) (lf 134702859460773) (lf 134702859460773)) (node (lf 15101255833) (lf 8707655924293503942688) (lf 15101255833) (lf 15101255833)) (lf 70927023841345)) (node (node (lf 1302559) (lf 117660227125306) (lf 1302559) (lf 1302559)) (node (lf 8389107765) (lf 8707601867903835865096) (lf 8389107765) (lf 8389107765)) (node (lf 15369789603) (lf 999895882890199088) (lf 15369789603) (lf 15369789603)) (lf 3522869))) (node (node (node (lf 1089541) (lf 3391869) (lf 1089541) (lf 1089541)) (node (lf 1368103) (lf 9150611968144450551838) (lf 1368103) (lf 1368103)) (node (lf 44535120453701) (lf 7231916387398939181068) (lf 44535120453701) (lf 44535120453701)) (lf 13503516619794991923246)) (node (node (lf 112159649513604) (lf 1026927929101942830) (lf 112159649513604) (lf 112159649513604)) (node (lf 3288719375) (lf 9529876494) (lf 3288719375) (lf 3288719375)) (node (lf 16040845519) (lf 9530507278) (lf 16040845519) (lf 16040845519)) (lf 13872528070710259515448)) (node (node (lf 88520954912905) (lf 1144052856904466556) (lf 88520954912905) (lf 88520954912905)) (node (lf 1466519) (lf 13288128563) (lf 1466519) (lf 1466519)) (node (lf 1117015867118911640) (lf 8781713116566119088160) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 3383707)) (node (node (lf 122606352326799) (lf 138552693194836) (lf 122606352326799) (lf 122606352326799)) (node (lf 4362592303) (lf 882780302345797640) (lf 4362592303) (lf 4362592303)) (node (lf 15369789605) (lf 114362363281476) (lf 15369789605) (lf 15369789605)) (lf 3227973))) (node (node (node (lf 13221601413) (lf 14228676692) (lf 13221601413) (lf 13221601413)) (node (lf 31338833158153) (lf 806229004821676040) (lf 31338833158153) (lf 31338833158153)) (node (lf 1646789) (lf 8707745985290935238668) (lf 1646789) (lf 1646789)) (lf 1712305)) (node (node (lf 14161191059) (lf 954870335869190202) (lf 14161191059) (lf 14161191059)) (node (lf 855780697969049742) (lf 1112511164086730778) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14698586323) (lf 103364025614356) (lf 14698586323) (lf 14698586323)) (lf 9372081034554964132026)) (node (node (lf 10404369013426366930962) (lf 138548935098396) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 3825541145) (lf 15972810803) (lf 3825541145) (lf 3825541145)) (node (lf 69825498701911) (lf 8191246171619522560036) (lf 69825498701911) (lf 69825498701911)) (lf 3293455)) (node (node (lf 53328528793629) (lf 139654620758136) (lf 53328528793629) (lf 53328528793629)) (node (lf 35738221944865) (lf 5903597691702104670220) (lf 35738221944865) (lf 35738221944865)) (node (lf 13208400242012121219110) (lf 130855172161606) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3260753))) (node (node (node (lf 13355786375) (lf 1008913529116033048) (lf 13355786375) (lf 13355786375)) (node (lf 12416524453) (lf 1071955126732570632) (lf 12416524453) (lf 12416524453)) (node (lf 1695939) (lf 999876091680899084) (lf 1695939) (lf 1695939)) (lf 1859795)) (node (node (lf 117108525670547) (lf 963880284506996808) (lf 117108525670547) (lf 117108525670547)) (node (lf 483379) (lf 11006828580) (lf 483379) (lf 483379)) (node (lf 1761367) (lf 96767358402586) (lf 1761367) (lf 1761367)) (lf 70927023726687)) (node (node (lf 33537319477261) (lf 117659019165736) (lf 33537319477261) (lf 33537319477261)) (node (lf 138001394393243) (lf 8190993954647226564616) (lf 138001394393243) (lf 138001394393243)) (node (lf 9371954918371161194654) (lf 8781532981377116962864) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3408159)) (node (node (lf 123708011454621) (lf 7379481341585722294300) (lf 123708011454621) (lf 123708011454621)) (node (lf 869299194305118368) (lf 8707529812508821061644) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1892521) (lf 130857722298476) (lf 1892521) (lf 1892521)) (lf 3514795)))) (node (node (node (node (lf 1138821) (lf 3539315) (lf 1138821) (lf 1138821)) (node (lf 55528894308389) (lf 9371900838335818137628) (lf 55528894308389) (lf 55528894308389)) (node (lf 8412670172895966150788) (lf 720652914783420428) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16846282987)) (node (node (lf 900803497552822404) (lf 963877533915988008) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 892941) (lf 999876089398845452) (lf 892941) (lf 892941)) (node (lf 6375989319) (lf 7305793436785970806798) (lf 6375989319) (lf 6375989319)) (lf 16443547829)) (node (node (lf 14429708439) (lf 1117015865977405536) (lf 14429708439) (lf 14429708439)) (node (lf 9002857885867424759972) (lf 1062952873400696883) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15101239449) (lf 8707709967489032486944) (lf 15101239449) (lf 15101239449)) (lf 70926889590881)) (node (node (lf 34636831121423) (lf 138550948364346) (lf 34636831121423) (lf 34636831121423)) (node (lf 139101174472891) (lf 7674638242969750470664) (lf 139101174472891) (lf 139101174472891)) (node (lf 59930162520133) (lf 107764756545596) (lf 59930162520133) (lf 59930162520133)) (lf 3506487))) (node (node (node (lf 4630585349) (lf 3408255) (lf 4630585349) (lf 4630585349)) (node (lf 3154436103) (lf 8264979106917989695528) (lf 3154436103) (lf 3154436103)) (node (lf 13490512069) (lf 8191147079233580695564) (lf 13490512069) (lf 13490512069)) (lf 17114718439)) (node (node (lf 1216014782356905990) (lf 1144021519413788718) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 61027123601455) (lf 806234503185203220) (lf 61027123601455) (lf 61027123601455)) (node (lf 1513262256791076936) (lf 1062927585975828494) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 2039993)) (node (node (lf 12416393365) (lf 123155503644696) (lf 12416393365) (lf 12416393365)) (node (lf 1368215) (lf 1062958375723958342) (lf 1368215) (lf 1368215)) (node (lf 6376087579) (lf 7674638258362913259556) (lf 6376087579) (lf 6376087579)) (lf 3260681)) (node (node (lf 122606218076303) (lf 136353804124246) (lf 122606218076303) (lf 122606218076303)) (node (lf 4228243487) (lf 8707754990291166740488) (lf 4228243487) (lf 4228243487)) (node (lf 15906676933) (lf 129755526299716) (lf 15906676933) (lf 15906676933)) (lf 3162439))) (node (node (node (lf 7231862348606289805445) (lf 15302418532) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10920724715757726105608) (lf 882803942382665736) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 14027399305) (lf 8191246158425383026700) (lf 14027399305) (lf 14027399305)) (lf 811091)) (node (node (lf 15944596496403) (lf 1135014320964337722) (lf 15944596496403) (lf 15944596496403)) (node (lf 1071961176664227982) (lf 12013797408) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1744981) (lf 122055723565076) (lf 1744981) (lf 1744981)) (lf 114852675792889672658419772)) (node (node (lf 8043618172539944263818) (lf 102265185058846) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12416622761) (lf 135804585246814) (lf 12416622761) (lf 12416622761)) (node (lf 52232909938719) (lf 8781587017975575740452) (lf 52232909938719) (lf 52232909938719)) (lf 3195157)) (node (node (lf 10625612834976808796184) (lf 7895918118056491204636) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 70922862469153) (lf 7231763265011608305676) (lf 70922862469153) (lf 70922862469153)) (node (lf 15504007367) (lf 1062958372301406278) (lf 15504007367) (lf 15504007367)) (lf 3391829))) (node (node (node (lf 13355901063) (lf 1144021517937393688) (lf 13355901063) (lf 13355901063)) (node (lf 11879653513) (lf 1112479277309526028) (lf 11879653513) (lf 11879653513)) (node (lf 1925315) (lf 81373390077966) (lf 1925315) (lf 1925315)) (lf 8389599349)) (node (node (lf 117110136316053) (lf 1117002671837872200) (lf 117110136316053) (lf 117110136316053)) (node (lf 1532083) (lf 1112496871911751728) (lf 1532083) (lf 1532083)) (node (lf 12618104419007622332438) (lf 108861986488346) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 69826438225983)) (node (node (lf 103914654638235) (lf 98967723868206) (lf 103914654638235) (lf 103914654638235)) (node (lf 1126004372998078618) (lf 6493947543058389352456) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1843297) (lf 8707755012281399296048) (lf 1843297) (lf 1843297)) (lf 3211553)) (node (node (lf 8265006124671624773784) (lf 8412499009715336232988) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 1597507) (lf 6493947545257412608012) (lf 1597507) (lf 1597507)) (node (lf 16711983273) (lf 1062971566440939614) (lf 16711983273) (lf 16711983273)) (lf 3506533)))) (node (node (node (node (lf 1204359) (lf 3424633) (lf 1204359) (lf 1204359)) (node (lf 125906229469349) (lf 9150593952646429409308) (lf 125906229469349) (lf 125906229469349)) (node (lf 98530627489893313900199942) (lf 7305649320498383061004) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 15906726117)) (node (node (lf 900812294652502148) (lf 1116999921246863400) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 4094042125) (lf 1071933684510515212) (lf 4094042125) (lf 4094042125)) (node (lf 6375989263) (lf 108861181181966) (lf 6375989263) (lf 6375989263)) (lf 974951)) (node (node (lf 18143619751945) (lf 1117018065000661092) (lf 18143619751945) (lf 18143619751945)) (node (lf 93696104730989123072213014) (lf 936856486645727300) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16711950537) (lf 114359947362336) (lf 16711950537) (lf 16711950537)) (lf 14167680482238152835136)) (node (node (lf 86441664369572614550798358) (lf 139650862661696) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 139101174472861) (lf 8781442887394336833544) (lf 139101174472861) (lf 139101174472861)) (node (lf 64328208785445) (lf 122058407919676) (lf 64328208785445) (lf 64328208785445)) (lf 3440955))) (node (node (node (lf 4630683653) (lf 13087506460) (lf 4630683653) (lf 4630683653)) (node (lf 11745419427) (lf 8265042170506912530496) (lf 11745419427) (lf 11745419427)) (node (lf 14027399367) (lf 7305757406889440149516) (lf 14027399367) (lf 14027399367)) (lf 9372022478413690945710)) (node (node (lf 783713206178758790) (lf 1008913530995081268) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 7449468943) (lf 12013699092) (lf 7449468943) (lf 7449468943)) (node (lf 184724396580936) (lf 90169885884436) (lf 184724396580936) (lf 184724396580936)) (lf 8523833435)) (node (node (lf 12416393353) (lf 102265050841116) (lf 12416393353) (lf 12416393353)) (node (lf 1515577) (lf 1062963873282097232) (lf 1515577) (lf 1515577)) (node (lf 16846151899) (lf 7231970443788607258660) (lf 16846151899) (lf 16846151899)) (lf 3244301)) (node (node (lf 7010483411371519295630) (lf 126458870415456) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 17114341567) (lf 936823497874341896) (lf 17114341567) (lf 17114341567)) (node (lf 15369543845) (lf 8781713136357328388164) (lf 15369543845) (lf 15369543845)) (lf 3162443))) (node (node (node (lf 2617319431) (lf 17047249022) (lf 2617319431) (lf 2617319431)) (node (lf 11342766245) (lf 1112497968739041288) (lf 11342766245) (lf 11342766245)) (node (lf 745539) (lf 114358605185036) (lf 745539) (lf 745539)) (lf 2007267)) (node (node (lf 29139004497941) (lf 963877535526600768) (lf 29139004497941) (lf 29139004497941)) (node (lf 35737416622121) (lf 806241101328810020) (lf 35737416622121) (lf 35737416622121)) (node (lf 1531287650685304852) (lf 8707863083279293595668) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 139104664527037)) (node (node (lf 18143888236565) (lf 125354929586206) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953526425) (lf 6936606350433440595976) (lf 12953526425) (lf 12953526425)) (node (lf 105784551419033653416149022) (lf 11006902308) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3424537)) (node (node (lf 10625756967207516209176) (lf 9371657643955939688476) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 106115691421857) (lf 8781289767206029213708) (lf 106115691421857) (lf 106115691421857)) (node (lf 131407143297191) (lf 13959692368) (lf 131407143297191) (lf 131407143297191)) (lf 3424599))) (node (node (node (lf 40134926082057) (lf 878294296917508126) (lf 40134926082057) (lf 40134926082057)) (node (lf 483375) (lf 1112485874379390988) (lf 483375) (lf 483375)) (node (lf 8634058124478226382986) (lf 8707583856803861233678) (lf 8634058124478226382986) (lf 8634058124478226382986)) (lf 8389566565)) (node (node (lf 7822230220957885309074) (lf 1008922877850550356) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 33538661720085) (lf 11811577904) (lf 33538661720085) (lf 33538661720085)) (node (lf 14967038151) (lf 129752707727386) (lf 14967038151) (lf 14967038151)) (lf 140203773386943)) (node (node (lf 88521223348365) (lf 125356003328046) (lf 88521223348365) (lf 88521223348365)) (node (lf 68723839311931) (lf 7305631303900850290696) (lf 68723839311931) (lf 68723839311931)) (node (lf 70925010214945) (lf 8707800048277673082928) (lf 70925010214945) (lf 70925010214945)) (lf 3408169)) (node (node (lf 1335331) (lf 9371729701549977747484) (lf 1335331) (lf 1335331)) (node (lf 1630403) (lf 8707556834106585333772) (lf 1630403) (lf 1630403)) (lf 1117019166727536808) (lf 3506535)))) (node (node (node (node (lf 1335443) (lf 3187075) (lf 1335443) (lf 1335443)) (node (lf 1026913085091496068) (lf 9371972895929856196636) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8486430125394151096454) (lf 8707601870102859120652) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1957999)) (node (node (lf 1155085) (lf 878307492130979886) (lf 1155085) (lf 1155085)) (node (lf 7315365925) (lf 98415686975500) (lf 7315365925) (lf 7315365925)) (node (lf 14027448463) (lf 8707800029585975410702) (lf 14027448463) (lf 14027448463)) (lf 2023655)) (node (node (lf 10330428900450345598996) (lf 1135033563021803622) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1515671) (lf 16577495108) (lf 1515671) (lf 1515671)) (node (lf 1117015867253227720) (lf 129753110380576) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 3326211)) (node (node (lf 122606352326811) (lf 138551887888456) (lf 122606352326811) (lf 122606352326811)) (node (lf 9298023808194401697948) (lf 8707709954294892953608) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 13134604253569890156580) (lf 8781713131959281877052) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3408193))) (node (node (node (lf 11074084997) (lf 13087703092) (lf 11074084997) (lf 11074084997)) (node (lf 8486285992611741450374) (lf 806221308240166920) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13490512009) (lf 7305793435686459179020) (lf 13490512009) (lf 13490512009)) (lf 1958065)) (node (node (lf 7600842271574514024582) (lf 1135014320561684532) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 105015240155279) (lf 882803943590625306) (lf 105015240155279) (lf 105015240155279)) (node (lf 6107603027) (lf 96766955749396) (lf 6107603027) (lf 6107603027)) (lf 17114816747)) (node (node (lf 50029725442067) (lf 123155772080156) (lf 50029725442067) (lf 50029725442067)) (node (lf 8120639541) (lf 15838576691) (lf 8120639541) (lf 8120639541)) (node (lf 1826911) (lf 7674728330355460833316) (lf 1826911) (lf 1826911)) (lf 3162383)) (node (node (lf 8191210140627843072142) (lf 136354743648356) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12819226783) (lf 9127854088) (lf 12819226783) (lf 12819226783)) (node (lf 9003074083391570215076) (lf 8781587036667273412678) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3342667))) (node (node (node (lf 4764852231) (lf 878307490654584856) (lf 4764852231) (lf 4764852231)) (node (lf 101716705222821) (lf 9127780360) (lf 101716705222821) (lf 101716705222821)) (node (lf 1679555) (lf 130851279847436) (lf 1679555) (lf 1679555)) (lf 2023651)) (node (node (lf 83417800140907063963435012) (lf 1116999922857476160) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12953460911) (lf 1112497970618089508) (lf 12953460911) (lf 12953460911)) (node (lf 16443416773) (lf 7674566195271317061658) (lf 16443416773) (lf 16443416773)) (lf 139105000063164)) (node (node (lf 33537051025429) (lf 95668786282536) (lf 33537051025429) (lf 33537051025429)) (node (lf 1531963) (lf 76974940848136) (lf 1531963) (lf 1531963)) (node (lf 140202833862815) (lf 103365904662576) (lf 140202833862815) (lf 140202833862815)) (lf 3244315)) (node (node (lf 123705863954585) (lf 8264898035527627112476) (lf 123705863954585) (lf 123705863954585)) (node (lf 106115557105825) (lf 7231790286609372577804) (lf 106115557105825) (lf 106115557105825)) (node (lf 15504023753) (lf 1062963869859545168) (lf 15504023753) (lf 15504023753)) (lf 3162463))) (node (node (node (lf 79791760605869319544422404) (lf 1026927928028200990) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 499761) (lf 1112496869495832588) (lf 499761) (lf 499761)) (node (lf 15906480325) (lf 8191093037137563779086) (lf 15906480325) (lf 15906480325)) (lf 7852564533)) (node (node (lf 2080579607) (lf 1135023667417153620) (lf 2080579607) (lf 2080579607)) (node (lf 103916265447589) (lf 1062947930162167856) (lf 103916265447589) (lf 103916265447589)) (node (lf 14430150857) (lf 8707601881097975398432) (lf 14430150857) (lf 14430150857)) (lf 1148553160883421374)) (node (node (lf 6936696433977169445004) (lf 109963242962996) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 8389107771) (lf 6936714436824497684488) (lf 8389107771) (lf 8389107771)) (node (lf 15101206689) (lf 130853695766576) (lf 15101206689) (lf 15101206689)) (lf 3195179)) (node (node (lf 11208532131) (lf 8412553052910864777244) (lf 11208532131) (lf 11208532131)) (node (lf 55531042054213) (lf 6936696424625011425292) (lf 55531042054213) (lf 55531042054213)) (lf 8255299691) (lf 3211631))))))
set_option maxRecDepth 524288 in
private def p26445 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10361fa840c88170fd4205420385e2080a05cc09b017137fe04d8dfe814f026405340a58132029227dc6a109f502ee25580ba9e53127c7694a3d8d2628f26fcc3f51bf11f8e40087e29e4f019c093803d087a023a792c7a50e553c8e131821e9e4312847384f1f857a1e7278ec2bd0669200e3f288028b6716942d9866a9e371b9c3144f0188a63c0278cc049043d3c5e02f83f30e561d043d8807b00fa02bc058841702020ebc1148f0e9e2b1cac3a0807b015e044c0c381ec9e27018c03283349e2317e43144f0f9d8601ec786c3470f0d38fe71f824c9e17109c01a8f0709653c260148f088e631e6c3984f099e063c1e3e18f058e6a0282781c42b09653c06099809784de025604a800d012d386602c8ec28f170c5c3288e190f1508961338334843b0894009821c8177026c03582c301753bfe0d583349b7736ec24784911bb5337e229808e84e309c419a408399be059c0414cdf980a058466f4791862e1e843c8475d90421d7277ec03f04d2089277dc3f508f21022778c09b0a7206bc7784ef99872342c0ac8cea9def1cac39ac8210e693bd65848b0d06693bce1fa804d08153b3e04e8ece86db0bbc1b64ef1829a005c05c4eef8d821bf24cbc0f90309264e23e80a9813202a20adc99302ce056c5fa4993980e05846704991932e264438489929ddb1b346534eeb863a0b22774c5b704412fce08980de90132024328476b808605c406280fa8e9f1f9c3b5408382b62fca040c8210e9d0006041800101011d4640887508faf20643eb476d84660b221b5c2ef06d51d6e3ad881f0ed93b9e0308e2c9dcb018401d80909dc71f2c3b9c79b0ee502f604d80bc9dc3003400c821e9dbf0fd40208449081536ee6e58dbf092a36ea6e5c48b0912372a76ec02108ed3b6e08980f49db30fec335445588aa3a5a39ec79b0e793b5e089807a8ee320043b84ed181323b4276ac3f50902011c2db840a9da7026c768c06101713b3e062853902993b36350869d0ad93b2e230845d1d931a8434e85629d8f057474b4ec5851e3132761c02900f93b06232845d01711d8640087609d7f01040494ebd80ce10cc20f42c7858e18da75dc23d05913ae617982f100493ade2e88431083d3a3e01a8e8e9d6b00c40b180a09d6706840d283349d6308ac6f947fd8fca1ff22b5c04d0819159e2b584690acd3abe23584710ac9396e34e83bd1cb51bf634e86fc9d5b0104224840c9d570bb4075835106213aa603d873f8e7e207c39447bf8f7e116a753c7a50f853a9639e879b0f953a8e22684ba8e5b20443964ea1872e0fa274fc5f30a493a76283856c86c70b9c09e83629d370b9c1b14e998a5e064c0a14e978182050a74ac7410f4b20843d24e938e660282748ce050e653a3e05084011d1b1cf43cd87ac9d171ecc40887429d131f7c40f87c09d0f382c0574e85825a023a3c9c82d0f251aae34986aa9d070efc1634721897a1c82740c5a30cd539fe08284bd09dd39f634e855d0dfa0cac27d4e7b850e353273cc133011d399617286751cc939c627b85649ccb1a4c19f8e649c2f04a407947d38bda088a3e7c6930ce637f43548e710fa51e1e12683171c2e1dd2392c7250f0d0bee17282fa8e431c843e746f98d3a1aec37c47cf8f9e135a73bc8290f9d39d66018c01084e3012739c2ed072a0d3434683109ce320b44094e6d86921a4c7364779900a1de2737c2ef0d860dba40bc819102d39b612886a91cd71de4402881a9cd30bb41a683109ccf0d2434982e50cea082c732c6a905f206f63c18814837306e419581bc8e4712f439187d109ad398e0e8876f8e6a20843b746618cc21b62730c68d0db9397e1db83ea9cbb2dc45af815d16d91d5e40c8756900f1f643fac8050fe91c9e39388070ca11e0e41487829cb71b0c37e47898e4e1e2418b47f1905a1fc272cc11f0eab0c5c70b87549caf199419a4e558d1e0c4a729c4531ca304cc0494e4f884e2952726c15919651d6639187589c970bbc34e86c30cd50c3e176830e86270bb41894e498d761b62723c12d012539161438289186134d669a828f1821390e22980909743104c5d04e41841a093271fc7f1105a1dd271ec82d0fa52d7635d86fa859b2d745ac842716b50b2e165832905991d4e3a980e08f3b07fc11f47538f521b8e4008752861b0bb418646df8dc6195436f436985de0da21f6c3171c2e1e721f4c3ed06360fa271dc3b70df938e60228e009c6f026402180a49c6b13dc20e4e338132120c02280a68ff71fec3d3c8110f4d38c619483e489e31a642784df9808e37e220fc3f7083d38be04c80470902029a1adc35506b607ca716c09b017538ae04d80b901760244047810f077e0d6c11a4e0181323802714c3f10b2a00e4201477f90421dfa713c2b10161389629c84769c4700e412284291c43016403e4e1f8032004c70ec26f0121386e1ab83ea9c3320a440447af903e1eba70bc82d0f11385613080909c27045c0e84e1180be02c2707c269012138361e186bb1bf5382e3998e09903e1cfa703c1210669381640f875a9c071d7441087409c0311f40534dff893e02ea6fec4bd09d937ee34e855f0df908d634f823506690db61de86c306d937e6240840a8c6b1a7431a8df7847a17626fac5850b3509b619c82e504220e0c17c425b84da096c19a4a3d8d2e1a6451e4df38b0a171a352c6930d49) (q (ReplayFast.packedGroup 6 0x406e24b81910165406629c81be9e731d243df4e95805e124c2148f031d2a100a767c1af1d9d1e3679c878c828f116c0a35013885200bc8095017825a337a7cbc4911f2d405678e81b3836602e2809ce230b2a3c92808c7a50805403e02184811f85403629b8476a017017c24980aea01313e420e4edb805e100403d84cf1db5401e22980949ef7112c7bd4fc3888e3f0a768ced1077e3b9a802c2b10165208e21e84a500ce107c411841ca007019c1fb843d10153fa60338fe89c4f126471350019c123ffe15b8e109ffb00347b94ffb83f2002a7fcc43b1b753fde0368f7387ee3dca1f6c0c11fa50ef636183bd0df50eee1dd815087a70fb41e94ff590061d1a7f9c05308a93fc601580531f5a1cac394875d1c1211527f7c1891e053d361f9805f0312002c7a64fed80f20bd4120821a9fd708e42c482029fd310fc6dd427184ba09c27f3c137024a0cd27f2c7351d693c7605c8f1d1c593f8e1a883109fc30f0c31b4fdf8c021efa7eec0bf1fb706cc0da83349e3b0efc78e4fd9807e018470a46c588ee0544362836a9faf1cac39a8f2e8b4b102420585a509bd3f562db856a9fa7062c29781429def058c77b8fac9fa30b1405e4fcf80d201ac19a4fcd809a118429e853b0b56103a77fc1ad1dfd1f46298853309ae1ee63e887b89f9708ac71f88108fab12f427684d71cee1f527e4c6870d5e0c3a7e3ce2b0ad93f1623f8fc389c210223adc75b03a13f063c4877504a13efe2ed86369f7b061c0574fbb9f6e07443b887449c8f00f47234fb980e20cd27dbc4971f6d11560c48455015d3ede0c880ae9f6b13cc2664fb3815e382c0504fb1856e02ca712c607013a38927d7c05300f53a3674680a09f5b045c03d4dbb894636ea7d5c03b01493ea62418fa7808a02927d2c48301513e8e2ea84209ef711fc7bd4f55807e3d527d0c497032602ca7cfc0f30d2203d27cec3b307c93b4e0d384a91da53e6e25580bb1d663b4a787c4ab1e1d3a3674684028c13182c304866a9f3316342014f978c021e3a7cac20d00f93e4e120807c9f1f11fc7c74f85892e3e122c5c2010b9e162a7c8c01f043d3e3e2dd8ef29e333c6418840fd9d16384207bc0fd002203da7c6c19b017d3e2e2c2822b0b8e19f43f987df0b353e26024821f003e03d27c3c58b0b82106277bcef701413e160c980ae9f071ccc7048f709f03131c29b866a9ea701047a94f7f8892023a7bec26b01193dee2d78f2a9ef316bc2238df89eef10c42054e81877a1b0c38045ad8b5a3a027bac3c10df53dce21d880a8f6f166c3f687b69ee312647584f6f809616bc7b44f6d857e0cd27b5c0b900d20cd27b4c4e1081d3d9e223840a9e7f126479f445b8ec2116a7b2c4a90ad1137e26d84df0cd5381e0988e069ec7109473c4f61806a10a470c8f5f841a100a7aec5b1043d3d6e34586dc9eb3010c07d4f57808a028a7aac2690119132626480ca9ea710cc033808e9ea30cd4086c109021a00927a7ce09015d3d363a080ae9e97174420d4e25894e38927a4c06700493d1e27b841a9e8b17ec3c74f259e4a100a7a1c13301293d06240804701493cfe0298e269de308047784f3d8fd61fca79dc57b0ac916f60ff80248b5716ac2de866a832b06543c84f399006189a79bc44b01291ed631388030f693cce01f8f329e6b170437286249e6709840464f31818a0532797c02901413c3e1608e2c9e1317ec3a54f0380a602ba778c5a70b9b17342c54eb7858212ac05e4eb180a60adc0584e7f80a602c2726c4a500da02fa71ac2a7016538ae36183bd06d537f61588e108007064c74c8003015d37ce2fc82b10c51372e21d841e9b77174420f426b84b209ac19a4831894a01b405c482d854e3842414c2a70161209e0148f0e904701847154821890e3c2240fc4871e05206634c8e7e90231a5c758480f84fa3912406c15d1c99202e2508e3490131a5c6f945c98d2e17222e5c6970b95171e34b85c688030fc4200440587e21012201c3f1080513b634c84ec900b1a646fe46a78d261a9a354c6930d5113be34c84ee8de31a54378441587e6105220cc3f308310be617282f885fb0b9417e441787e6105a400c7a11b751f9e2548ef08f43121c6e5479b89463ada3bec7a10ef91c6e40c871a8e3f1e6c38f47498f361d223c7c8210f1d002e410800a8fb71f9c3ed47d18fce1f423b1c7e70ec51fb640287ec8fd720a440447e59052209a3efc8290fd51e564148794818720b40614765905a1d923dec7e510611ae640086b88e3b204438e47b390221eca3a5c81f0e951c6640f87188f77207c3ef46b990461ae2328c80f0ca11ee640686508f6f202c328445b8f76116a3c7c7b908b51e363de845a8e971edc22d43178f1e0c5a38dc78d062d030e3a580c280171c6c005471f8e3e002a38ec71d00151c6638c800a9e5b05b40528461029938462498e109e5701042054ead87ea3ab25aec69d16b915ae1fa856a9c771a7471d414f813a053a0a5c09d0295054604e815082a702740a9442387ee108a20dc3f7083502de04d80b6817f026c05f436f85de0dba380c69d0e011bee34e86fa829b02740a644cd87f21332051c099014510261fa84088dff1a7437f40cb85e6032a188c2ed062137de34f8df68bb31a7c2ec426d8cfe09b2210c3f7084110761fb841c8b170fec2c5440787ea101a207c3f5081d) (ReplayFast.packedGroup 6 0x38247d8517d9fce024a73cc0611cf145ee0d28270a2f301042258e1ca2ef018c86a8524a2eb109c7145173829a11a405c4f1580a63c528b8c0e5004945be27b843b1e9545b60368ff8a2b712248ad516b80a63eda76cc3f91db10fb60ab83eca2d3111c76a4ecf82e23b3a8b3c0591f594596122910c9e8f11046fc4f35894213dc7a38f350acd458e036880a8887110c2db8ef29ed3012c7b4516188fe10bc8afc5af080d457602084330811456e2b984b0a0eb10a483a4fdf87e23f7a892c4f70a4144260308f0e9f77044c0c88fbaa0f712748924f2980c23ca483d9108a2b3077485f5157890602920a3c3610c02051a8aac0c5029516f61fb80710b790e8637f8e5b076e0e82368c6b50da1454e0ae8c5c9df3056c77c51518a9243628a7c69101de3f8a8a6c6130d9d452e1a486a6a2930e1c10882f8a28f205c35348259c7a20928a2c51501e5450e143828918d5094603b8250a28308a4126513f8cf60bea89ec34d22771a34187417f81d605fa89cc28f19fd44de63591358512308a899c6b51d3544c61e086fea25f1234743ce871e5d44b63f28814a22712648894fd78052014c7eb807c842f0d3c3478217062544ae21b8dba8e37016c02e871a9e5b0d4c1884e698d2203c4734484b909a212c0124ec1833605b479680a5002e3b0283dc3bf20f53a1601e8e84a253095c2ea879ca13701b4012426785fe099c10d48299052382484d50af892e42ba3dac2a90c021ed2886c05908564432893c57f097544962be84baa21b443440f430d86a20c32872c11721c943f603687c921fa200c22c8624a24712847a35113a22602c2890c0670121400680087c0a23f129478e511d85824162814d029095d063602d818d015d446e09680949e9f3d3c03d51198dbe267a6c8cc470516364288bc0bb2039445637389a0a2271d1c40186288f6b12443da90e6a223126c21c8067083d443e246805309664436812807ca21710ac40f90251c3144260308dfea20f00ec7005105869e0c32881c17b01454406182821aa1ff01b46dd45b98c02434a2d4c5b90b5219aa87ec4a50f921f0440187bb0ab215540c384e7017e108c15285c10c5543ee0d384f7017e108c2b382a50b821b9431550f9891212d284ec2b7213941062439040a1ef0b9c1d68790a1eb08ac2e4c5850b91063e0c78f02a1e7122c25a4edd813a14f41b38edca1d3124c8744ef388f23bca878c5f90bfe1eda877c21f043a0804183866aa17315e485c50ed805e10b42004ed19dce3b4483d50eb806a1002874c7af1c12017c83a80af09ce420a873c059083143961228000a1c7069c418480b87ee10bc40550e187ee202a86fc4311de543762188f8ea1b70d040ea50d9820a20127d1c0711f453ee60378fb8a1af120420450d58936127427d50d38dce189240ec81d0d514346029848d206f40dc03d50cf80b210a403d50cd8922105a865c2630439432612690c79cd61aa2862c4bd09ad1e2e2c2878aa18705647f950c180da129420e4f4b89463d2a85fc35707cd3b8e25a8ee303a942f635487df10293b7676e8150a17710b425850b9893a12ea85bc48b096542d602480f9003e0882859c49320e942c624684b0a15f064c7814939927224ec1ff8940934726644d183ff136942b633986a6a157157c854c3c30dfd429e349834b01fe1c6a852c5ab009a103a851c06d1b953c960178f25214142660779098a14310b4017807aa13f1234058509d891a3aa60298ea901613d6617682f31eb1426e3e084b280073814704849700051d863b087c69d1b00d474650998d220c4a417c7e5105d425e24680b2816b017c24980b4a12b123425950939d4e12ca848c0370801423e3c98824a11b121c259508b80a601f2844c04901e53a667048e109c07380c74c50879e26024a842c5f909161d2a743c0531d0d156e0c384e70ab5420e0c38564a10300ec047507f80be106283ec3bf05913fc60ab8ff0a0f7023c04882331fcd41e601d906aa0ef127c25d507580be105a7bece071ef941ce0d481f29d87120c71b4ea59d4a12d2413c02900a639fc0578ec300f60ebc07f82d30452209a095c12b20e30c04079506f80b2105a836cea708013fce01a80a081c3045c0ab80c101c21d347048e051fe541ae24180a6a0d317a410f506780ee39b2832c539029d08de0128eb9046e0cd27e2c04b085e3f12831c00d0032088a830c2c5034a02f282fc4270961417633a86a8a0b7079c1c983e6a0b301b42528e2ca0af0f043198b5ca0ab18bc37f505388f23caa828c3991d553a2624484af1d121552827c48d096640ac0584f39832614bc79c80aea09b408440f504b8aee3672824c045014d3abe2358eaf0ac60f0c37d504783f207f60fe81fb2079411681a821e9e7b3cf440850438ef21e121ddc3bb1e6140f6126903d0b35410602c8ef7005e0fc439587b10f8601ec20b84b1022a15cc0e680a11d1e1cdc3ea87a70cfa100a81fc1a703e540f63ef87769f5b00ac7d6503b8a7240e60b88f30a06f40942584123826a048c19a4f4f9e9e1ca281ac1f70015180e30185c6a0671c7439b50318952069c05c502f854a02f2816cf4f0f8140ae3a487caa0531d2c3e04f4d81823d32813c189015d409639887caa047016477bc0291ded40863d987c4a03f069c75b4f65834e3d9280eceb705823acc1f0825f05c5))) (q (ReplayFast.packedGroup 6 0xb1424284a5095212ac6148c2f186601642b9915b239217e475387c90f821f143e385930b1e44348e284cf10061ebc3968bef21ce41bc8c28fad04561bb425e8101023a2f74314824d235e1dd461287890e4e0eac365852d0d710b16102823523fa2d540178bfd14ea29c462e8a5507e20b14619848b0bf212cc3e187c90f821f143d288030f5e1cb48768403099e16342c78fcb00a201ac03690a100fa3eb4614811304822f7487386ed216a18a418182a5166202f27e5c48b09661f244018a7514e238b415286270c5217043768dcb18511bb6017848b09661f0c3d2840321da19f43e2872d0f821ebc886906f230a171425e8101023a09343ba87890dda1c9a162c235017647f45aa8a7318ba29542fd9209001a0064034806d1852121c7e580bd058a0894259802f24061f0a904c0bb01723f2c7fc8c289f97187c1028487005e0fc4886881f0f861f043d287af1662100c87383371f95481e3fa881aa14712948515205894a41f411e8dcaa4071e9420192018b1a087a8fec28318b947c633e8df59bea20243f887e8846b08d457e8283168908d611a8d73046a47c48fe91ef23ff0a546a5501780c2405a8fec23518ad47c611a8c5900762cdc22991f0a3f712ac8ef51f58a5e051a8f7c45304d23b92353ce6b0d4d47b617682f10441478e24384891ad945f62298ee4846b295411a803b08a647bc8be51df88a63b426e6c48b090e37328eac17d014545f601d806101363b444228eb8846b08d462e4a598b82175a132c26504aa0cd211ac23514aa0a0c6148a5918223f4671487a70f8a4232723c35f04f530c62298e46966329cc77f8bef238a3f6c6174b2582e6054256fc7db10092966134803f00c2390a52bc5770ae6319a512c45322f908d6030809b07ee08d401d8eb9104508d6252806114aa08d46188fe9087e31a420f848b216e17042abc7c91006175a11ac23514aa0a0c6088e29200647b211ac4a507ee477c11a843d1da108d611a8557046a30c47f48c3314aa0fc42fc848b17fa456c3e091c517de15cc1fb91df007e1294030843f04d2107420f80930b82175409b850721fa3bfc51285512109155e8018c2e846b0a0c60584a500c2295421e9003083a107c63184e70b8212242b9915b0f921f0440187bb0aae2fdc11a8c690baf18048f14235894a018421e841f0bae107427c83f723be00fc7e8809304ca08d477f82c51c99295652a8adf15e6295c52c84291649295e216842714ad2bce25291d495bf295459a86a10d3e10940308421084e2a0c5988af31dca09a414a8adea36b12a40d791b502a53a5e0ab8e96a3db1e9c3e291ed17fa43e461751ed8f4e1f1459790f923cb0a545fd4b2f852a307252ad1e51666109404d842d084e2cbc5328a4b147e29541fb806d1d72011414a8a48965f19a432d83fd013601848f68a81165e00ec7728eb904d22b742df8595109d47b6030809b07ee477c75c803b152629cc14a8a6ca3cb47948f691f51b7247e62148bb2a3eb10948fa803b23e147de1e7857503a547d68f68c56a3e742143e0422584ae08928f6c427085a47945d591ed007610948f8ced123df117405351ed884e4794628828318513f4609b8fe71dfe3f422abc18b0a5e155a8f5c52f08b60fb28f4c0c502e203d28f3c0c502e642228f2c4a5084a01b420f85d521fe41f28d1c539234541f6418907d20b1478e15486269da3018401d8ed0a3c30f2c0e951df8136018401f8eb8a3bb374468b8cf107da3332406c80d23ba058c67051dd901a32c27c8c0111f21476e12f830304393e4e0288f931dc106ce03481b2a3b301ac78e51d780da20c40d08f1ca3ab1a7c350806d0845474e15f81a5016d474624584891bc52dde216842716ed473e34f8422a39b124483751cb85162e728e4d19722b5471e24491c58a5e1d2a831c21d20c60b7471651a584be46928e1c48b090e371a8e0c4a900c240520a2c52f0316051270ec061007a38728dfc2f305de05428dec5730aee37928ddc0b903563c728dcc42709654236213908ca36f12a40d780b8a36b005c05c51b384ca02328d8c57f20ed46be062817300920c1407d50f98ae643e2753c4011d4e12da8d6c461235711c430e4ea59d4a02828d4c4a9034e02f28d3c0150046086a8d2c2ff0439468e0628152a3431174235861ca33f1a3c1874f6b9d663daa8cec6a1021e0cd278dc4951e35466e01a8427232e42324c0c96f0c4626027a6c30504393ce624b8f388df3124c7a645a5888e169222ac15708a90e8637c83a08b7312542dc4f25885a3c92228c4511c3941d62499074a29319dc8a451598ce21aa2070c02b01c104ae01e812aa0b70d3482d40c385d6030a89ec3b522b141fe249907e9f87012c7e1505d867e4172830c4ab20c13ed629a8fb49cd30e4c73450d7872a44f284cc04721ad41461a890989de31a34828460d8c1a3bc28c8c643232146668cb84b29e333c6410e443980ce10e470a51979d4e100a8cac3b3217d464e08381bea3230a0457b518f84d2025280bc03d202d41c60979070a0670bac174803520663fca880c049220146361f88e8ea31712341f882eb05d2014c216802f09661c7c3e55189822e037a8c3c4331e55414e2229052a30b01648505183890e10ac87351819d4e12ba0cec16f06ca06740a5517f833e14e40b7814c9c2b00fc70a4fb1891a) (q (ReplayFast.packedGroup 6 0x7b4902c8030f9242da3fdc7fb2389480e1ef82e2a40315c4257419f833e3c828f9c5bf0bed3f8e3478fe2a3cf019c21043b983521592167c3b9059d47162fc86149e9f014c7a751b3a3e642da8b9c72b0e82209a56fcadf0fed45b617682ef073544862469095205602ca878cc8b02d231ba86dc2a505c53d0e21282611e8543667dc90e08c5b1b94316506da0da12ca862c43f224107be0c381ee8c5b170431650b580da1072830c6950d2e1892809c30523cd2cb65798b2c9f370574050413180c204c47cd4fcb85ea08727dac12d1ea93866357835c8fdf10a470c42c5858a01ea247c48f23891c8e2c2867d0b361c8c3f74f8b8aea0f3c0ea4ec186961aa22ffc5ff0a5a1d2a753d0031af5383e2138d6a9b9f10b45d541ed891607b25b7c34d066900060008b6f1b9b0a3c6be4d8580c22a0a5cbc45315052e56900919a972715dc25b4b6f85020002541c03f1c1d0c06022910281ef0c0407b41f19d4e3b0205dc4952389000605d800103e12906094817701e507c61418d72817700046e940558952069c05f400180020fc45aa8055084a10b421380bb1482003401d8ea720622e345ca8b6f172629ec8b69059091214bc2e08b97054a07c2520ce79172107c62fc878c817702ec213842d084a2904006803b008a2a0c0f8829517012a0e2168bba948302ec213842d084a39e45d5806d03e312944189059083e069475d41ed8bf2189a05dc42d084e02ec21281ed0076011414a916d170107b673c8a40817710946e7803b1cf101560008b551b0a2a0c6e680bb001a011475390310bf635ec24483f100aa34c43d18e288177373454181ed1b9a2a0c05d8d7b034e15ec81891a900d60b241d981f102f63b5e1468d5e9b9b0a0c541ca831d4e02ec00690311b9a3782753c00d0022066c0b69172950702ec7608a831b9b12241f88a5589661f046f38a5519ed2a0e05d802f1bc2069c871857b206246a46e6805100d60b2425983b30f8a07cc3968ed681772a0c75380bb008a3d661448d3081772a0c75380bb03db3b0424483f119ce14bc7a287c3095e15c46c040bb9af63b0405d9061034e15ec57e8af919ce048c0f68d8102f60da46af86df06c21b344c74ea785062a0e6be861f150645b46e24a83805e443440f8245150536160008b551b0a2e440008d7116a938fe036920520b1373e8b68bae9b0b0a0c6c24d878d421a742b34d85977635c601d84531cf130461388e0701292fbe252806d083e175483e4b55a3fa30b254ac12902f20c1407b4a7780b200bc53b807c94f712946e54a77a0de10648c2810114ed17f62fe90f094ab18048e24131807e04c48d94a378d3614923b5c06102663d52365c3b30591000600086cb1ae51bbe2a8874a8d970a0c6e945bd860a440400f908889bb17e4248874a85331f6c86c4235876e1bfa063c4dd018d000611a8a55053228dc53d80010916121c6b8806d09123dcc6c24001946e2a5400084b30f861e947148d30800328dc6818a37152a29ec5aa8045172200bc1f8809b09661f0c3e487c10f8a1f2c3d288030e5a1dcc8768403099e16346bf80010dde32fc36580c502e21dac76d8f59060601648428529207205440d6836b0cba3bfc2de8d6a8ddf17e402acd7b238a339a000c5f9005e100c2c7859321da0fc408b84d117de3eb46bd8af715f6000403684a50876015402b8573083e42142e0852d0c4a1944377855121b61e425aacd03172212cc01787c30f8a1e9439684030b26163c5aa8cbf1d9e1f0c3d290ed07e23d1457b8afb0fa2339a5aacff717dd29ee5aa8a37152a29ec8b68d0323c6187c6e78c110f861e947148d871a59373e30f82051b9e456c6bd4dcfa3c635ac6c3c02f0f861e9420187c50e5a1f043d7805921ce461403e8c25902208ac08e8e3e982342ec8ad85771b0d29ee8b78b55146e340c53d84871ad529ee30f8bdd217614fc53d8d6a97df045c8c28d6a97bb15dc6c04b55946e2e42598c4f30cd52a5651b8d7c95070164243802f0f861f043e287a50f5e1cb4876840321ce3e2c03e4a37850628dc68f40c7818e3ed251bca37050629d253dc02f0f861e9420190ed0f8a1cb43e087af090e44348c2906f21ce045453bc805100e204253ac27d1aa529ae7fb8dc6946f0a0c3e38a3714d629c685b8de694d729ac13f8d9894d700bc3e187a5080616343e2872d1f2629dc3e2872d0f92200c08b8de7230a122c6e284a50876175c2e0841e946f1f1c51b915b103e37148b78de0946f29c43e187a521da00bc201867d0b1a133c3e2872d0f821ebc30f820514ea29ec1e785770b02334436583e914d628dc21d8dc494f71f0c3d290ed005e100c33e87c50e5a1f043d7861f040a29ac8b68dce94ef1f0c3d290ed005e100c2c684cf0d96334253ac7c30f4a43b401784030cfa1f1439687c10f5e187c1028a6b22de3712538c7c50e5a045c7d6918500a23fe46e24a6b890e0164873807d048637d2534c04523a91ee625e87b9218929068b68baa8f8f0a0c5dd46ed8c1a19aa365c04502fa0c1435cc0fb003e088a162c0d10e310a6611a8a55058a2bcc5208a6b152a29dc541802f103e0164809910d0f861f1453782410f4a1cb48768403230a3eb4267858d022629a485a8305053229ea162cc5d23fa0b141d5c28918210b1611a91fd16aa00bc5fe8a7514e2317452a83f1040a) (ReplayFast.packedGroup 6 0x487c60c41ad9dc606b4030826f1c8506b65f3839b002600fc5fd8a6f14da2f6c0d682a5057e105460e84a9036647041359120882b17e48ad87c910063c6c61141ad873629b45378bfb091617e41f880611c5a416405b84a9182e30748f5915b17da1f243e081ad0356200c3d7826b08a602547f3823f0b82189420a854d21093b8e321839b18b9387e25481b298b305d46ca4be797ce2fde137917c97cf2f9c884839b0c860a246344be79e02191c137839b18ae2f9c2138425012a04dc09282050c860ff477182890c860e6c0308a93223e31425f3c64307362f9c2548ee7057a0afc10283fd08a63b8c04a8fe705122a4a5f3c64307362f9c1448c5897cf081432183fd08a63b8c04a8e1f024a04dc321839b00c20a245498f1d094a2f9c884839b20be190c1f88a931816318c62885730c0247ac5fb91f3057a3db28f9c3f100c202dc77f823f0b8212bc3e187c90f821e3c40187af0c4a153420a47e1807e48722acc75d0fc215628b9c4590ab1449660c8427182d448609b9006a0bf122c2448c649ccb09bc8034e1d861a02521cdc647073533fe0cd920e9963331c0b08cb08cd30a1c575465d82b233fa242cd1d2402348a1cdc4531e0209bc7ec865d051e0ff41cd82bd057e190c04a8ee31fce0bb432d866915d616fc4cd8963041e25fa1cdc6430cba0a3c0308e2d090a41641378e1d1fb239ec1cd8b9f12c6466c785820d02c632ea32ec647084a09bc04a8fd900c204dc092865d15e6129478e828715c91976321842504de0254092813720be3f641fe8e65057a0afc32e8ee31fce0bb4177865b05be0e7636c839c9dc71a6c34f86530cbe47ca732c42504de025403081131e023f6471680b7090a12a40c38ee31cc90e6e147839a9dc70f1473d84271a2a46f47714e7b851e39ea732c26f05c5395e1078e648cbb197472b4d0d9a1a365282fc4251fb2190c63dc28f18f51ae618286b8a0972de40ac8b708d73012435c503380a63eb2808d01902a131ee1458c7a9fc73f8c10d4fd784be094c19a4d0f8516343a782cd9902ce347a35cc4030802163426786b89db73e4476d40d38c86034a754c287196d3a3e243905e957708dc11d833483fb45bc5de40d38c8e0a3c0698dd282570a2c6ca40d38256404406981ef051e347c5da8eb481a73c041478bbb0256034c8088053051e07bc77b8d1e83df0a3c66840d38c8e04ac808828f1776374c029828f006a0fc4168848d01a63a3474780a11fae40cc0fe8735041a2aec8b940d3851e034c1ef8cd102d23662069c155091a00d41f8805303de10040698cd083fb028439b872d0e6619f40298fd71f5e0b14106811b03f9034e06c80d31f5e3aa43958275001507be02987a30f5a1e9c70487310f8a07ba59cc34700a639fc057822916711b7634186dc9ce310ec7384d0d9b3a15dc2b88d0c933316044cc4e718af644926a4c28f1775126e2bc849b1ce12ce607f83af1cb104ae145812a859f0a3c6cc412b8c8e0b3c095828f167234f63218d989673190c59c4cff850e338a646c5771bd12ce6137828f16723a342c68f4d24512ce6147815919ee0a1c6a9812d20250e6e1438d4882570e6c09582ce96230c14880801f025a03ca095c12b0c860a3c7808d0e825709bc1478b110c8600f468c8b37167205e409383df05c602340f5801700ca018c1df812b06692c463218b10978b0a1c67e4b11962200d40508bb58e6a1f0c84a4b1184de486c137815516220a3c5cfc28719fd2c4609383df03d60b8c0c382a522410e6e167828f04de2c44646839b170f16c47708fb4962309bc8089227161f16c47a642cf859e0a3c5c38d95178a081469e8643091a00d45888b9f161e2ed478291729a7b190c6464bc5859e2e1c6ca803507362f1405087350f86412c8584bc59a7a2ed624680350386073485d4b87851e00d45c382631e9a16342d884030f4e1f149098e8d02aa48545da8bc50aee42c2909c2631e9a16c4808c28f19452e1e91392310c862e1a7c4c577177d367e1438b82970f0a3c5c38035242507360e381cd1e9d327e3e1820d20210b3e1678c9f19163654321848d04c60814147803516222e7c58791730e6a1e9405081551f12044c84e863f1b3d327e1678c9e9a7b0a1c5bf4c9f850e34ea63dc2871a790e6e1438c7a859f48b41828205051e00d4131821d0b1a16c420187a30f5a1e9c70487310f8a327c1678ad516f63464569848d104d0b3e182804904c6086c0ff817924060f7c1cd863f059d327e147922f193d07be7d7848d216202bc089856f03dd2e1e1438b86a4630a1c6a5522f8c7e42dc656522d8c8648ae1479229850e354a913c28718f9201e83f90b3201638441188809100e454214cc80905321fda912c26f2237114c88d4f89880610042c684cf1f11488e15e82bf1fcd30c60338c30a44305cc798521f88a63f6290ec2ed05e2086a90dd10100323ed290cc16316d9485e08087d496df0bb45b75215806a3d3418291010b1a007c20190890f5a044c3988fae84cf099c19a521383864252908cf4d0f4a3e620e1c48d0f861f043e287351c121cb47978f0303863eba6e0c6e513221c2c38689b8976f48446e08429176d4846213842d1761483e0b781eaa41b02ec3e0520b8e0a12ba81fd1a9057e15ec0d38d87206201ac254903ea1930d24864503f82463dac1f0903ea413)))) (q (q (ReplayFast.packedGroup 6 0x363a5c4c7ab18852c2e0ac8cec8f570a3c6d746e38092098c18287aa823b01fc081811d16161b8c587c47f1edd2c2e585828b08b63652585cc41160f16ec23f8f68823b040c03f811d160e39ec62b4b078c2a369a3d5c0fb003e440230ac2630b6e3d3208ecd950516315a081c07f023a040c0d6c04323a9040e08e807f035a190c30a87a902060a3c6a947a998361d461448c5c8c2b00bc21490b704c648443e141ad823a0ff403f87a9035a116e1318b0e835b315c1478dd2823b01fc22d804320d6185408e81ad1b320a2469d41ad851a05161428d52823b010c8358429019a12441f98f57209205540b8845f028a18040178b0b160e366467590b70f861e9408e878e828b1804017842909220fcc1468b41168a33dc1b08263028a378470f81ad1bd216348cb8b928c2b116c6ca8b891c660a346e9445b88b60a3c1458d3c88b7190c61c828d18b90826131921c835b12a402491db043e3b847c881ff035a3f7208ed0ed023a100a0a2c52f08b6051208ec5930b1e1f4203fc07f023a190c68f411d80fe04741448cfc80ff047403f87510c2a08243d58c59085601641f9802b1f5a1cac67081f900160a140608e2f1b1e33b46d78d0b82ea3e92670ce2f1a81082630a820907361ff63218bba841301fc213811d005e1ff465b8209103d1ff602c842709223eb439687c5237118563a8811d00fe0e6c30a87fd08561eaa3fec39b0ea201fc08e87fd0c2a31667178cc88ffb0e6c30a82750f570e6c7178ba28c2b18543bbc289196d18562138275090b0a245c1427580b2207c8128fac823b0474659811d07362de43a8811d1c66347c03f85f9005610ac02c8751008a098c90e811d22d23d5c24883f31a222b443bb8ce10306030469184852272163420187ab0f461e9c3fe88030e32185413a8f110f8a482a242c5f909220fcc68e920d09091dde7ab81750e430a34685411d873631645b68c590ea238cc668807f085631643a89169040a42dc3e187c10f8a1ebc3969183239a171466487a508560164168802f21da4284201910d023a164c12687210eed31663a8916900fe0e6c62c8f29084e2e8a794c75100fe38cc62c839b17761d4403f9049008a098c62c845f08ba45a47ab849107363ca40c18f89095e1f0c3d28ba31f32387c7b64f99806e3e641cd8ee11f2246947168a6103593db62fc849107e62ee48f58b709e533d5c1cd81751a7f0a345ce4c5980b210ac8f94bdb972637a203fc07f0ea22f6c71786e297b701fc5c4c3fd0f533db46a546e39eda34fa03fcccd1a2e1d448b4807f1b4e0e6c8fc407f87362ecc3a88e331ba61d448b48da7022e00ac02c8b890b1a1d44824846108ba3d5c0aa820509220b4420187ab0f461ea43d687fd0f5e1b8c39890e7239a01fc2e284e717b631640c183711e520cec12687770f060be433d91c49e53037c0608cf098b305d40d78fc723692f6e20187a31c0a47741468c589713333468b875104c60114770921d0ea238cc6e9875109220fcc2fc8f57166a2e248db9015234a060a5c4cdd1051a47ac6ca817519e11d465ed8c5717b63ca43a88bdb224a345a3a8cbdb1e522f6c666920f02c6045c8118bdb17123ad439b87511f9616dc6d34fcb884a00a46d38263009a10342678fcb01c5408e5ed8ccd2046483e5ed8d16a27346947709014a08314b427650158952405264fc7c30f8a1cd43d2872d1e5e43b406c918497b72f6c64f8f6187362d7a64fcc9f17b6486a64fcbdb180d2fee3e2881e97b72f6c5fd839b16da12441cd920f1d692fee321842b204607ba5edc643051e347a104cc9f2219040e213803907e6016481190410f4a3d8487684030e521cb42cb82090f5e1f1438c91cd22b6040c3ea4b89a426352c1cd8bdb09222dcc5a98b690062058c05087350f862fb45c44bdb8856016489c8bdb17f6045c015922700f544e621591392046190c1478cbaa273190c89c5213a42648549178287180d48be143921b8856016490d92278856488e39687c5243f2e4c630521b9f5a2f8a90ac28718ad15660c583ed0a5e1562909c64307362d7c1cd82a11775483e39a87c317da2efa8afc47f088e457a8f9cfad204a42da8e0c429204545f662586e718893db67b68da722fa4704021906b1ba5470668b8f291ba6120c0548155238205d4678805908520fcc6668039022e03040fc87190e521d343d1807f01be083c20151c1850a36528bed23118ad449621490231999448638c87291f59447e0628b24a2130e6c5bc4f6d8c8e3db282fc28f18353f661cd8b829edb0a246a54f2987362eca773c17513253b8e1448d40996b0a7c61a4bf7869209321cdd21f00c245e41cd8097196a2fdc53f4cb58736025c1438ada873701848bc9109012e36c41cd809b00c232d41fa80411d7132d604b8b1a983b1cd43e190f88737405c1cd4c19889e3ca25f6c57709692f9e144828f18290e6e5fb8f010736025c030917918850e6e03091790c8e025c6d3839b012e01848bc8be7054232d25f3c06104de114c04a81372382122c04b91791a2229be75a87350f8612d487c85771b69105615182a11a6d0e6e0309179012e06ce3218dae835b026c15f8236812f405c90f910917ce025c0d6839b17ee308204bc097084a09bc77240978c8e10947ec839b14da29bc89290592446025a0d6cf010c8e2fdc5f3839b035a) (q (ReplayFast.packedGroup 6 0x253602282ed05e21f4c10d474d82ea292213ac42b04e91b8613e8ae481c310ac7d640d595f203545678a4701c22aa2071c4e12131038607080e30312056489786e08e43382c7f9437b884e034a071c0e301c20dec370c28f14ca1f84334437b891a00a421581c3176a12c40e68f2e81c72b0c07180e1149205541bd87331c1229740298721225d0dee0aa8eb51e5e2914532817305462932071c0e101c61ccc1bd809d149205540508027006629ec3f08adc86f72b2415087e11579038e704848d01c61c8405740e39c121b845a08007091a0c8c19382ef05e62b0c80181bf02a614a478440e181c22a24071837b1c12026401d8a7b0dc32ca402f872120150dee0718e0901c2123452e80530e423c0a071ca8901c21ca43a6837b14de05545618a5d02e205d40298ab716123eb408b802b084a10b458d90991daa133c57282f701c50dee3d18a890132038401d8a7b158629240b88e2f05e20bb45a08b29156e2c6c01b8427080638a42c6826f04422b92070ca8906460c9c09d81b716820dec04c8189091a03847048fef20162974594803b14f5038604c87290f46038452e803b14f62ca471787e1163645d457240e180a6045c7f880e121421094267909916350dee0c486650cb60bbc1768abf0076253c4a68ab723aa1b841bd8b08957f2adc52e8189091a3c0c70487c1157e2e4c5a54abf885a403c58d437b86f6256a104c04504112a3e3e090f294df2b0c524c323064e0bbc179814b203246fa523c64315f11c867db818705de0bcc56187211675272e21d807292fb0bc41768ee88fc309843f040d581aa2b3a495c72d17f51bbe2168e4e81ab0354377892b15f124b67b98a62925724ac2568b3b168218ec7fb8a8e92570a3c54440d58dde2be44e58f0f001a035455b906b23aa2c241468b4081ab2be43778e2f01a920ce17782ed148e2924526836185ee0d844be40d587360c9c18c80cd0272272c7878051058241641778b3b14de2974177802b022e20cc496892901aa2afc58980c1085609e489040d585de045c496883305da24ac015842d21421cac3d2909101aa09e400549cb85de272c5378b3a93970c8c19389cb03763fdc2568a8e93972d2441884ad13951bbe57c84ad06460c9c29f86ef03763adc4188a8f9692272e0818b2890cb056460e8f2e8ddf2be41cd86ef10ca2a244e58ab702e238dc23091be939729742b9853f095a0c6419380cd022e04e42c0892e90cb0e6c52e857309120bbc17682f3005212c43e187cb0e6a1dcc75a80a1156e05540b391551612061c8b683c503aa0a1c089908915c91bbe1cd8a5d0ae6122429f809b095a19941918319064e1094215842d16522c6c1fb90c100da43fc75c87011692012c023845b02722adc5448b41022e3ad40b1915f0e661ce427e87710c02272c43286ef03a129ee17882f307ee3d22537c53923691c8629c815288b701fc22d8ec48c4b32d460a400982b2002222dc62508b601b42528431083e176c62c445b80da3dcc147839b16be1894390828f08b629ba3e8c0072109116e6218a890f861e9406683f1085a00bc8768403099e163c2c987d117ea129421d90b509f201b453d85d515e6116c09784a5087642d427c806d14f61754579845b0d5e160429347d1891617e43e4880320c21f048e39085151e1f42537d0f9216e10b462240099c0a02ec0048fd294af03141b38b248c4b295c03f8625189a332c2458eb50e6a1f0c5f68dc894af01b4537880b14ae1894537806d094a122c217841f0b820a3c5f2857321f243f43738bea94af01b4537880b14de18945a8806d094a122c2fc8431083e170452b90f30f92200c61d4b5180da3ad439a87c321e6202c8de462587362ecc6668c570c4a01fc6dc462594de189424a806d10163742312c06d094a29bc218841f0b823ad439c87710e76200c0b181170bf2189431382a51c9a061c0e881cf0e1a375a537c72100fe29bc1cd8b61051e2d425b0c48b07362d845ad8eb50e6a1f0c5f68bb096c32f045ef839b00da122c2fc84b30f92200c53d8ff70b822d848698b6297bf0e6c24584251fee2d842b990f907363fdc5b0806d094a107c2e090fd0dce2d8a5e0c48b07363ad439a87c321f22fb47fb8bc094df1c8403f8ec51a1e29bc1478bde94df122c2fc8a6f1a7e12cc3e48803091601b453d8ff70b8245f43124d3f80da12942458425083e17047fb8c450ae643e48be90fc94df122c7fb8a6e9a1f10b424584b30f92200c14785f900da29ec7fb85c11877316c3128b898dce3182390c28f18ad116e77f8335057e02fa03fc45b00fe010c83581031a3e116c03f804323aa040c390445b820601fc5c48c3b180e347c22d8bc498772e240818c3b0c86343a61dc103180d2e26081811d851e301a081c11d00fe040c021906b07362eec02191d5073634fa08ec07f020604741cd8d9f02063d8208ec39b1ec20a3c5dd845b2395040e08e807f201e047403f8103008641ac8ea8daf0c2b0a346c7411d80fe2e24587811d18762e2403f8e1f0c2a48aa73dc2a12451387e62c85b71c3e39ec3e187351e5e0a847824e7b885642da70fcd3b0546354a61dcb8900fe2c3c03f8b89187618543d44d3d8512306a61dcc590b6e306c14482851875316602584e1088e10325c4c07f02062e246218c5908b633861438d4098b3040c6218c418516) (ReplayFast.packedGroup 6 0x275e808814a82b7056c4e8ca1d06fe27fa04ec3b1013a42fa1b5cbf70cde39ac352409d83ba078c1b583b1013a3cc41b4409d88d211b404e49cf939e27445088553143127462a585491429273e4e889cf0a8e275a7b6c06b057a02da1b5c35107620c4432a836a9ed301ac05b441f8a12107c27d4f6781da45c279bc1331e6d3d8609990069ebf04cc033843d2101070e01481c29e9318cc1644f398c023ce204ec46101393cf6704874b015e14a48414e0b9c163eda797c19115593ca615b91129e3f12343d187a71c121ebc3e28f17a01642cc2a484b09e1f09a488d471f85d20bac38f4efd986a2f345f88c3717fe12340c491b92056402a77dc3970dbd062e0c589568b0f161c1014ee9820e157c0dd4e0180863802763c44d133d3b0e0be8ec2813b0da41b580c50a7a027275fc329063609ca75cc47d0773113485c40c789ee1284094857b018e10ec7b98e712246149427185cf0d5e19ac7dc853707712a3e805902b1d1d000e0ac800289b74214547400380061ccc8614445888a136c829419f8af614e40cf4e9188f23a42758cab121c13a4622090b89553011c2f78481094e2aa2557c059155d1d4e060803702ba1d4c875497fa20a25fa745c47d20f52b0604a809100ca3f9a554c3f5201a16922f7c4631581136e0208efb09b615fc0998a4b012a2aa42f791769d0b15942b385371501390611482d31c81398e1a7913a9c8b0ed40f081be9a6b391469a4c139b3231ec1448c128bc3019c21980411ea6024428185e123cd393e8ad902b1f6d38d67db8e29a05643e2710c02d048a38823adc18b0eb52be60188f9a90472be441141038382040a70fc2531e3d123e1f9848e89972bcc2654df387e63e5a340c4991be50eee06283ba85fb1a0417e4b3780aa2cda69fc4931e2d1b1625090fa813b02743624cb5892a43f261dd1ed21dd307635f847697f704cc88885e701292f963998ff28edf1dbc7f94bdf87b207ca5e0c0410b6e09a4206821d229e3afa5dac19b10612ec602982b7213d201e70487af100d2d860c48b4096a3064471a4b4b887a3a125a0c48d00a640b485d475b87da15cc0ab81170eb513761f984dc94b329641794b3b82263d52592c06715052c6e0998b0988a6463a580ce33159d2afe0238abe95e310b415b904e95bb12cc8128fae9583183c2d24ab782ee3d5a55ac02f0e5a1e9c7af908a9563003455f4aaf890e10ac81b4a4580962912525c47914952ab624c9004955301047bf4a919d1642ca540c6331ee9198634486610b7d29b600880170121299e00c80130121298e149829b1aa529761d983bf03e5295e2418ac8948b11045224a4b8882449a522c4e11df5290e7f28740948314f452b498180623b1c7488f9a92fb058c7318eb4858b00ac162492d80ce107c2f080908fcf05d43f3483382fa38da40ec1af0ad11e862bd90e88f1b05d47d347018312402a377c0ff21ee2072370c2f92086093a17ec33d01b60bf2264c6970b0a3cf214bc4c9052e0a4c69b44c99aba0a74695414980920c1411141099b8226f2073c1090292039c26446699c5a0efc05c45bb8b76013410f44cb894a475a085c4cb0216032a332d04d2305196e09181a91f023c822a1c3b707621b1a1cec0550c220354177c6650cb60bbc17683df07390d86026826312f90bce03684a5083d050e3ae814280ab19a458d8b410c86015204bc09701a501565a0805505e616c417882ed05e6012411142f386c20bcc560436185e62adc56e42f381aa0bb417980431481015655a8b090a861bbc52e8ab516822c242a18a4506c21b8402a85b10e010156192832305921bbc1f880d505e20bb454c8a3f14e62a0424590b70b620aa4300910d0f861f243e0878f0482200c3d782210c524734006854d00aa2a42380ca4515e11b865228ab714d90d861928b0906460b2455a8b410a861bbc52280d50cca0bb40f88e3323521c043d084b30f861f043e287a50f5e1cb42008b2910660d845929183230a1b8406d89808dc32abc1428ab08a870c9483e83f114ba10942168a4b14ce290c370848b0c022ab425a85430f1e1e343a087ff0b8202cc31491230a96298a2a1c601125a1d1c40185d70c5217042a18aa8925b02c405980510a8a24b2556c6010f861f243e0878f100638242eb8629016617042a88aa9a246298a52eca5d15522ab459d8b009553122c85b87c11c123ac45544b49885a42dc8158f3e967712340298828948b00bc01b8a44965305ec7d24b25890e46e43e187a50802100c33e87c50e5a1f043d783f101aa070402c910d230641bc8c2834714ee204411584eb0fee37d43ac8207058a047a536ca3f14e62a048b28a6c961318e45a04b0589a637d2578c2ed043a09041408a4b221a2bc257cc09b05e20bcc1fb909a95832adc5364ab5968241e455a8ac114da2b7613e8a7295832adc55ac2ed14dd0d865828add156a0d845604acf87360002564c16d1f552afe23f8abe9587111c7c7483390662912334c669168211fc2d78f66957f16bc7bb4abd85de0bcc0cd816f029519a63348047157a2a221b0c2ef05da0d8255ec04d0c862ade140828715ad19a602680470cd22a4a53dc28115251b8615482a71559035606a86e11511035614080d494df16c477e4a65884e292602f8a48949b114c42246e181aa25343704a49854e413a523c3cf1b39))) (q (q (ReplayFast.packedGroup 6 0x27dc4f9870913d91b4e169893286230d4434383110d4f04a41f4417f83c605fa336ce6b0caf0d24114824e8bb30d2472043e385a628c2186c349215902161a880851de244ec7d486de810b032c04283b51eee020c1f481e303d20d44094830d0622011434380a502b624fc4a383e30e1e1c1451143e384a637921becd95173210ac6c6409d941e281c1ff8a1e811702141da8083013a022c230837d029d022e041808b06fb078c1f4430b92d625941ff89628117020c0ff8085076a032c7bb808b04a724fc498854b1291022e045809d010a0ed40a7814b06a24554188868f0d0e453c064853d065a0bb418690a51ce641940658939128a24fc4a3870f1b69022e04e8085076a14241a8915506221a1c73980cb1eee022c129813881170d448aa83110d1e022c5b04253876a07a449f86a7128d032e04180cb03ff07a41f440cb8106032c1f44161852a3782065c155010a0ed419680cb1eee020c04e914f06a20bb4094830d06221a3c0ff814b029e3f348328011002e11a42308f8d014a058412984bb0a1203ac6cb8c5b02d2333a129c30b199a333c637825319a90c2e18790f102d20c2a187cc5b18c2310c62b80eb0ae214244d1430b9b3a365c6ca82538ae20a9c4ba41ff82aa0c347ab830a82c3357c65f81691859056e22e84610ad103ae4d580eb12ba151c4a940eb8a92152c4d9408586a2020c04240cb81060d441d9808587c63ab45b7408385be0c3c1948083104a0c32041c30f0652089c0ad8461010614241be845d013a03ac50a80cb0da60dac2b280850a3a117c232816105a20d4410281ff04a61e747b383111ce619b482a89db1e610c3e0ad80830a120df404e80eb142a032c369836b010a147422f846502c20b448a78f771f120b84187820512c10c3e1a8830d061e3d9c32b82028b13162421d85d88da7056c042845d05be261211dc1dd076a06ea042c2df010603ac042820505c214740b082d1229e27ea042c30d02521b4c1a8830f0ca608ec041808502b6117489e80bd139508ee1d9823b16dd032e1a880e501950dae0ee8f7482b70b8416f835113aa0c3c33690d71f92467c1b580eb130628540b0808305a2027428c913d0a1204a485f83b71f12056c50889dd0d4e0dfc4fe49dd944227d41068a308d4f159c4e786a714052756131836b025246548a7816101d608144ea86a305a227ea4eac36b01d60584041809d0252147485f8a01076609dc4f94825825242fa369c329217d0dae075816101060b4404e914f06a20bb418683111ce60814329866d0d0e1a3c5ab851902720f640ee850902463f5c113836b13b628844ea8a131436285c50086130d6a45441bf88250da5276e86489db13c6277c1bf870f1b390dae5048a0b13ba2834387836a96af114c04140eb942a078c0758182942b027450a80eb227a455250ac08306a225c41a883110d1e194c186809d05da0f640ee81e31fae2d820b0c1550106027450a85eb227a2d5c0b08b61a2aa052c7c8830c96af3d5c05180ed061905861a8809d227a058404185eb0c86285477c830b07b203b45b78b0d0dbe31ec7cc8c38961b07fc10f416182aa194c18783111eae45545468b0d02c22b1250ac155013a0d441768263061a0c3c076865301463dbc12d4985a27a02fa4c1cf571c6e0c324b8c45302710df628c8082861728546638ceb02ba30e2167ccf11b2a058462b408386a20c2c188812d02520b3c04e82df06a20c2c1878eab1eae081418882e105a2453c323913d217e45541db89610a16146c2f485e30ace15ac7708421010624dc13b8934810725c44c2808306fa260a4c2c37d129d25c61be898892c327ec4b0897116ae27e41be898496af0df44c6497186fa25c24b0c37d12c128c611490c893f724cc49d8935128a27e61148bf7069219cc8634415981a01fc60142cf86160d441888129082a0d44185831101da02741878eab1eae0b843238d950c8618fc2db913d1b3a36648aa82cf186a2ffc5f88c3d0aee116c5e68efd16c243145ab441586a20c2c188809d061e3aac7ab82e11e323b840ff82011eee27445b7913d22aa0f641708f6f082a142c28d8f8893a31a6c312c69f0bed105677c8647082a43844e844158c7e17642fb430b8ca61a34347862501da03ac051914f081a0c2c04e8643227a45540948ef9082927462c08d0d127d189617082df013a453c1a882ed061a337489e856b1eae3b847c8814b1c2a02dc09c83d902461e744e8894113f627e43128643051628c24fdc6431b32184c4a349d1942a363c4e880d3187127466c785d513a2191c6ca49d1884e10b45cd44159cea1054609862593a20ffc4fd44159b5e105431249fb93f60dfc5064f9987120df44c74e7593f2304a66ec1e302722dde1308ee11c2926ae4de89ab0aa62552041c1c71cea3434041816116ee33727cbcd8f0d9a36ba502cbb91b8610a46d649f9940a0dfc4fc4f75876a3dd27c4c567139e365a7c0c0bd083601ca7bfc4cd0d8e19aa7bbc69d076e2dba353c70f1bc9092e1a486a7049508f61d9869f047a2dba7bac9d7036d3dbe1da83d922aa3be2798ca0314413ab63298129062132c67568138946336bc50cc28d1869285650a8be302be2fd250ac1691961284650889db06fe278a508c38906fa28c2501c567139e28041bf8d9681970c4432c80ca93ff27f450087091405) (ReplayFast.packedGroup 6 0x29d46be447585063d62232c96502b509ae4f08a1b143a27bc337822905a639b212bccc902c6344210ac3b50766022a0b0c2ed07aa2ddc189865304d62b02042c08503d2020c1c9816108ca25020b0c083072a02240b08013042a26744d289c507fe184c26342158ce2020c1ca8089013e004c12b829b0542184c10a89a7099a11d417086a9069225b2266c4cd0ad6359212bc089010a07a404180130726131c12b8938899b0c2c69840858112004c042828f098f36bc2b5922888eb206c40a87ed1cee167c32784d4810b0584044801301060e4c1ca89a31272085404281dd08cb0a3c12bc0130106347c0b18cd1060a48a2042c39307160dc4042861304ae45540a7906519a211a42308de102c612ec68f8dd307be15c41d0c2811b01095e04f8393071633dc2398159098e0c1468f870f06160f7c6c54085937e262c4ab870f0cde1ad40bf908f0109058604f80890026020c1c9838b072a0d4434d86870742142c0b0813906260f7c0ee83d70ad62dbc12b8fa31f22052c2328939042a11cc14d8613172235ac214899a88e733448a98cf688cb36bc20fc29b1ac905861d08083060a03b404f801300e648a4150816087430224075430788d211ac7bf40eb8d0e03aa132c26506c503ae1a8812d081e0c4a044c08301d60f7c044845302c2020c1ef835102720c141c98013014639ec3a842c386d606ec254896082c3020c1ef835102720c141c980a30026417c6a940eb8a12146404181611eee0b0c0ee83d70ace03ac59e8b6e8587020c1c9841f00260d4404480a308ca0c2a0b0c35106520fac226808307261464284841f03ba04cc094835100260ca40b0830708e60e847b482c30c9111ce2538648860f0d44041839300261464284841f06520774094816102660cc418883a10ace159436085350df60bb418583070dd90e86194842506a2044c23980eb0dfa0e8432a831304ae174c3198ee10f3911ce5dc8c5b1ba23284014830e82c30c04054831308ba118432a85650dfa03ac0b08d50883f004c20f8d31051235f220fc41f01060d44232c30512e102261a880ed011204e220fc4250026044c0998129089a2e4465f8d730056111c6b28001190a0c3e2468adc8617298c62e829518350956239846d0049094e4e189a907fe268210ac9a713820ffc4cf41bf876a094c7224073850234d2019c2551619004e0418393006606fc0398013042906fe01d915680270bb41a88083072a0e2c1c980131eee00cc18591ad2342053c1da919d0ac606fc129c39b07d5085603982ed06a2020c1ca838b0726004c7bb8033061646b48d08371061e08544988253128e24dc4a08949127e1ad41d686770e0a453441786f0842b0bb4041839500263ddc1c5839300660c2c0398214861f0ed48ce8563037508561a886430c823dec1f583b5042a04b4229880d081e4144187407381060e54176838b0726004c7bb8033061646b48d08073076a19044b2440f84d20d8e7708a82861746b40f481dd07ae381c0a7821504e500ce0098f7701060e548d68393071600cc0f481dd07ae053c10a8b6f04e71a6c35080eb158e2d3c101c6a7098d00ce019808306a204e4077830901ca004c7bb8395235a46841768507099a01cc19683b50c12259423d861c80e70d443218362806700cc041838b072a46b41a88139223e0c1476180131eee46841c9807316de1a845688ac5151a3b240ac823b139e2cf2039c01923420ed41ea821504063fac3338465083e03ac027c2811af500ce1a8813901de03b4027808307160e548d6911f060a3b0c0098f77081e08dc8d0839302263d9c32182730c8218e41f583b5076602f4039843b12ca0854232803319fa352c6718b8310ca3542019c47520962574019830b085a09146b949659d3a1602009c6430025258619891d892bb2c2c68847b580d6021a3a9cc6102ba3352353c5bb0baa04f449f870f128d17564c7870f131116ee4aa870f12b5131e4a2898d027a256223fc93f0e1e251223ac933041a2502232c6a71859103e23284750c39021e1948331010d08de22f846f0c39021e04d82371c59004e04183952342004c03885d51b9500ce01982931afe321484e8d72809f11fc207401386a20ca41f5808700262c3431c812901060e4c7d2835107d607741ca83630626196432a86fb042a13ec027431180d602e210ad1a102b646ac2b4404f8ace03ac6a88d7b0526316a009c3510652020c1ca83eb03ba18e41c98fa506c6021c8d0838b022600440068027002603b40a580b9009e0c1c2dd803f059608fc89485c10bca085428184cf09ca198c26386fb0aca03ac67a8c5b1b5a333c5028752842b19047d28639042a2e8c6d186651b4d085649c82151cba0c446dc8dd508521ed2188d1c3085a199456e8c96842b2e446b586651ae5013e041835106520fac07683931f4a4144099804e810f0ca4041895d010e03b410a831120a22ca4027d15f009d2576041839322ae0b84176832906620894415c82b12a734c41438c2c90570a04353c27d18350d8e0f483ea86230b841a883ea82ff0eb41b140cba28e20aa042c3810da1020e041808506a238c2042c083010a1a9c73940b7927619cc4a2408b80c202da042c08b010a05fc0658f7701060c444a9828b1859254e065808b010a05fc0418f7704fe0c461888d9d128e25243818944904b)) (q (ReplayFast.packedGroup 6 0xc641938ef4842f2cdc013828915c1009e17882ed0fc218fc321820906c2098c59b821b043a009c2c68217051e28fa10bc217073a0a3c54c8a7d153e29e421684030d9a1fea10bc28f150908562ed85eb05e5080e16491a88317140c2044161885a443a0a5c85702731c2c42940ed80aa2bd2072c17b1e81032e2b083c3021e1bf433184fa81931e6c00684311e96118c3078409081613142d940b7885a00bc029848d0966413c187910f0f8208a41a38e091c8202bc3ba8087875e03fc3c44085885a0c3a041c0531e49004610a818b010e020c1c9838b072a0d441768011027203b407280a3010a0f5432380c902c22dbc05b82c317ea080c63040c98d3a2b445a68b350aee26e44dd8703137902de176835101060e2c1c980870316004410a813901da039404280ef060a058405b865d178902de1ea839307160e541b882ed04b602da042c083072608541a88011027203b4051830510550046008808307260d440428301014603b472a4085810607740c5808700220d440948e55010a1a841ef839307160e54065820307160e4c1ef82ed042e30b45fa814b029e032429e82830b52317210bc28119ce052c0a780c9051e14f42d48d7c819736041408c60816f02dc23f8946810b00441a881291caa081410b808303ba07040c5808707260e2c1ca8371010a251c4a28937126624f4498866f0d260d241738105075a1aa41f18813126a1e2411e822b128502160428989131a261c4a785d50a921d4c67d90651bc90216042894b12b2256c2dd83490195021609e83ad0496021411d89ba849726c411dc6b5027a05fc3cb8817047626e44dd8969069219bc354423b875a02144b389af13620d2438786aa842b04cc10a40b7927624cc4a380b7128a24dc368912d0619089e141828f184d08561258083044e0c1412c801107260e2c7ab8215076a0edc1d983d504e6005c11d42739eae0864048844f0bbe02240a7846908e218dc26c421586a208540418393044e3d5c1258305071602244eb8017172d092e1a88083044e0c14008821904b2062c043839307160e54176824b0a06144c10a809114da0dac032806702963ddc2b389cf04f20f541398ac084f33d5c1f583b3060e36046748d6d185e33046438d0513fe209401882790df10c1e369893484ab0fe41fa84e48497089c008821904b2062c04382ed04960ecc229851f0d422b02125c083044e081412c80750316021c1c98395049508561cd821507d5092e49a8933128e02dc4a2893f05a608a4387824a844f00441a8812d1ca906fe3638ed88317062c2f6801083171464113835101060e540f4850f04d606fc076818b060a03941c580110c2e1a3c176855307d6397c19483b50b0e168c2ed8507025a3dfc1838f8104a9154e321818a844f0d4404181e90a1e06fc07683050022062c30d868f065a197c1f585190812154a0dfc01103160d442d88e548317089c0f4808307260e2c1a881bf01da020c1c980a3060a062a2c1c539223d154e32185be837f04e42668519037d13662d88648837f02240df853914da054211dc14b011106fe0df8a6d0295089e1a881e904d6020c1c9855313b2089c28c89e6844f020c1ca839313ea0e2c4f286b5010e27cc33781e906e20d4413288150fca089c16883eb076e27dc14187030d9d089e0f4850f01060e4c4f4808713e60e544fa866f04ca20543f28e7710361de44098e3d06921a4c1c589e50d6a0b9c008868f06e20d441138e6d049a01d410281390a0e03344f584bd0e4e13642c183fd085216fc40c8611139a1b3c11d870313ed089e1ca839313ea089c1158f7713e227dc34f870316de0f546c0455381060e4c1c58277126d131e409826484d70ecc16f83ea84cb0d24354423b876e07a42af81bf0dfa08ec520813884b300440968216819719bc06586d084af19cc35242538502071e1438d30831748ac3d440eb8502340a04ec257188502264068bf517c6055c60340878bd20042009c2cd18ae10b462140118022145400880ef20a2020c1a8801307be0f5409c803304c2144c3128b6e810b04142a481970ed21d9c3eb879509da19340bf4033807e00ca009c013010a0a046e6408581060e4c00890511eae30b400991fc8023022400880ed081a020c072808507260e2c1a882ed013a028c6218129180e03ac0518a8d010e05868aa911f06d63bfc234846d0f69021e0518a8d081a310c5fa816104760dac7ed90b9093a01ac22f808682c3071c4d185790316316a075cc57025a2d7c216899a813b022400880ed081a020c182808500260e4c0518c5d1886165460d4011810a0224041839306a2131c30481391962133462181610022020c1c983510c1204e4266808517c632c46218c07011203ac03a838b072a071c4d1850704ca094c50d8a1d18c21c0c04e8f771cbe096416f826a84a7055c4d68bf5029e419429e8e3b18b6154c1294265944e274c514815717ea053c832853d1c7631843818a2a838f255c0e389408023020c1c983510c1204e42668085151a022400982ed076a00446168265061505862ca840f18350046041839307160d440b0839b00220daa329c2831a69182604183df098e021426a830108e913561418c2c898f0214009808309aa0f7c62e8301098d174e6bb827d1a991356042801301060e4c1a8813918ba133601d80a2898f) (ReplayFast.packedGroup 6 0x9c30c860904462bbc56d829314fd1d5e1d983b1107a1d4e13b88408ea3015458b47318cea1614398474f8e221c4c487473f90d61c4442f47318b321f7c1d3471f8036119c71646f991321c1c44d46f18d3a1aec76c4297852e30d4613829118291bb642a88530e22210a368c8ef11e21c0c479464b8c96227a367c6ad11311aae355891e8d5b222438888968d57247438888dc8a87234c477871111e10fbe237846d06b2150c1f343a187ea2e8c1fa83f71b4e10ac6d1436b916e1c34460433180ee21b207ec0fd1bd20fbc32183a081fb0a3c1b582ad07ea008c00a8c4b01fa16342ca8f23184503f61fa82ad18961b441988b63085200bc20187ad0e621b4419882ad16c601641fa8c4b085200bc07e8c0f0c22008c89b828d1b3a3eb403e8beb0c1f0904880436b85063602198c3f71b920dac19883a107dd0dae1568c6107ea36cc1b5860f1b3a059c6eb86a7890e3c2a307c0fd1a460ab46308dd70d4e1aac24380fd01aa2d343078cfb02b23c2a355c3f51b66375c2438f0b02c63352307c015004204b40b98a411f3e3b62228c023002a006c010884a87df0ab4630436b81fa348a198c0150036114216ec379070e233a163c69f065a0cc434e82c6855b117c00a80a6832b090c124802f0aa61004201805f091a207c8c58665209e1f043e2869710220ab470487af0e5a29dc3fc81951e05021e04387750499095e2d8860e81fb0fd46d983ef1b0203f436786ad05ba034c00a906b18c103f622f8015014e0fbc6c086cf0d5a0b74069802718d63c041fb8d8101a631545ec805f1546008c00a8b63005e211412b840122ea100c07e8c230b1a1ac413182211db21aac41d425787ee315423684671e3e11fc63340fd9b02165461182631076163c1fb80fd0be2214a07eca9d1542095c4fc881506d603f2355c6910d0e211c42989f9209d0b7636786ad07de360422f8023002a006c2338e2d0d560b7405386ed043e17ac42246ed8dda450c6ad46ed851e44d2370c1231c311aae1f786431b010fbe35583ef1bad1b4e099845321010fbe35683ef149a2efa368c3f71b910fbe1fb8dc90d4e00bc356884507de121c02c9199103e4434332906d0be21f043e287cb04921a5c2c2867d10a61ebc396871f229641bc8508813102a04043f8836b0f9e17fc40846ad8d560fd41fb86ad176e36942158ba68d9f1aac6eb46ad802a006c7b146ab88be119c2bf8ea28d4f0fd46d946a58ae61a3e879867f9f621f0233dc2b7212d199e24492008cc711cc664465f9ace0a9c64a40fd97b231545b180fd20e919767058eb4845f10c47a5422d845e08b438e465b86aa0b8472f4659872a0d3416f8f9c8ca70a0465f464d851e346218dc31b063a0c64190831f1ef9192e45687111155189629c84a910390b6e1d982db07d5168633d820b05f2410c169914082d705ac899459d85122eea00ec699062e1f6c278400f803a003c0794197827a065a290cfcf017d12ee3ab811e82d71e643b1816a889f037406c885c888b19fc10786e0874f205482e435b874e08a41a08fc08657149c29086ad166109c6220847920ed07ce0898f8a812b167432585a080e7194c039408f889e04cc2bf84bb012a009c13881f306b60b84222832b1e26023c840803f0c4a1904039c073101e307a312c1330afe113c25d809504e20d6c013844506563c4c047803f210207cc17086110ca511162278bfa84e315fc2278133012a3a7c2bf844f026612ec04a8027088a19640878271021e06a427d85e7222113161408d64888b043c2bf844f004e04cc04a84bb088a17cc29384c50c4a13ec27281a9007a0972312cf2709c90cae2bf8469065607cc1db8e9f0c4a13142f985268c4b13ec86a856889771a8451b446988d2118425d461b9ec206860d0917a800f38242fc874b000e389a20dc6a10d3e106a239c4730c8605741408ce688e7027c066828f08e5185e2e090a285f7037417d417d82fa3e9a307c2370c131b5436b8ed88727091401683928bbf05d47a045d58462188c4044197875a3a6c0cb874f0f3116ee3738f1b0c5611642e0855509ce479a203c479080d168e3d387c52129167e32d85248b0f14e40a6456b84c22ddc533809504361a3c755456180ce10fc04943d5856e0f522a9c48d085a424a29ec6b502fd136670190ae832716dc223856a828742bc0c9852f0182050c3a0447f884e1e8c3d390e90f8a15bc747440988823e3a1eac42d00a62ad43a1909e877f19a40dd43af89523b421ced0b71bea460a1c9c05321161cfc713436b8ce612f43f54361877e3d42193c3530d0e3c647e4430d8a6e158a183c6871e590bc6343835306250bbe108867d05fa167c3f68784858709bc862425d84ba01940318c1084bb023c048825d1c0d09e6246848b17ad09ce21480d284b7180424887be84b317e424c87be849717ec2e0848b0c4d08f60c38f34847705640c48930842f1b9c2ac40ed83c202e2013c027042e03b457f823b15ae0a3c4a68a728477085c01380ed05122bfa076c027042e184432080ec842f09f411d861100aa085c3208ae084770a0c10b827d15d5085e10b86111c66015432082811509085e11d809f042d08ee17882ed047a17b411d8222847b0bc4176821b047701141418a92842f0a6c53d40278c8e190c59b8027042e0354177823b053e2b9211dc3250646))))) (q (q (q (ReplayFast.packedGroup 6 0x5401086610d3a1aec0138ed90d161a3407d88fd117a1ab606e8cc88cc31984489870b121d198638a870d1249197e38488e2812302441d0c22310850e6601180150e9d0246048839885df0bbc07e437387ea0fdc6d142d98826141448240918cc20fd407e86c90446008c00a801b0cbe087c1b984250ea21ab416c8d650c8e02441d0475180460054834471f80ee2e8232fc5f301fa1c4405f83f51b5e184c2f68916873320dc05f8023002a215436f83990cbe1f4c330c0bf07ea0ab4198465f90aa20dc05f86df00460e641fa80150436198432f8023002a086c443871f1125197e1fa865e8e9f17a42f9821e8e3f0fd41088d408dbb1a0c72442558d0a0952338c3f501d90cc65f383308793117c00a80a484470ab405f822307ea36bc16f82e1107a0f245f391a707161d4a111c3f50445198e2af8e5a8c63005401080f30a1e03ea1e4cd91051e2862198cc47050e350a111c2271b5d03b63318c42817f02fc31c8643079102fe05f83310c72088c32180ed0e3e0ecc775826a81db03f431880ed0ce21b74489870312211b76384870f124d19c649189250e0a243a076c01b08ce03b2318c01b206208d21e4c3f50c6102fe11180bf04820fd430c83c921ae197e1058d408663009c19880bf04820fd4011869b0bd2197c30483c9064e082c13f8d368cbf17a411b46318596197c41e45438d1613921e4c023002a3d721c1c3fb07ee18c46fb42238446210a105c20b041a22e21b9c5eb0bd2150a111c2230663190c1fa8d64862b0cc44784223844603f418a837286fb0dd4493870d12210dd6389870712250dce42a870710ad0c5607e8223062a1c4c42a43158046005400d8021109602fc31c82d70c8642ac00d846701720b2c41e42ef8e22214a16ac74f12461c544884223817e190c07e83f504460b54176868d05de0c5476c86bb0d7a0b646ae8375119a1c2c468431595de0f2458142ef85da0fd430482d915dd0b5605f82410c8603f41fa82ef05aa0c541b9837d0c122bb41e78aca86fb2bbc1e78acc86e709041b5431587ea0df43048aef14a2091456d42d5817e0904177864301fa0fd416a83151aba0f3c684836b802a006c72942d58c8603f41fa879484471a6c34180bf0482008c357822305da18247e485b11e31088e341869b017e0904321861101fa0fd400a802104460bbc16a85170a3a114c22680f90ea2182476c83150d760f241b58cbd05ee34aa16ac0bf04820bbc11180fd0c861a6c1c183f5002a006c01082d50a3603e40498373062a18241becaed149e091456c437387ea0f243208d63171632f4695842b05ee22ca18acd5d1732091469b42ef804600542d8822085ab1a0c34d80bf0482190c30880fd07ea005400d86410ea2182476c82d50d760dac18a88c905de0dcc0498d5d02661e6218ac3f50e1a23441b982d91ab9088e341869b017e090430880fd07ea005400d83f70a1a1454288864101261d443048ed905aa1aec1b582ef0e1a234411188f285df0fd41fb88e91192088e1b9837c817f190c07e80bf04460c5417786710a1a17cc36e88908ce31d8c33887678be622323b1c69b00460bb43048fc90b6217cc19346718be619c21c1c3f507ee2c4c30483828ce31a6c1fa80150042221c36e88910a36216407c80db0ce20f2465e46dd8e1a415c44d467187ea3314559860885df088c05f90570dba0c5411180bf0c86184407e83fb07ea0fdc01386390c8237dc3388897122e247449285f50b0a1c34477890f0ec618241c18413120e141c27e886b11fa0bbc45e8e611cc61af4134878511991d8e1fa83f70d422c5420989068ce30d14385891b124216663388585217a166236ec61904450c5611180bf0ec603f444485f320ae237c30888e30e1218642fa85e711b2236c46988dd0ce216142cc87e90fbe1fc440a83148d9f0d2c8ac43158ce21aa418a834b0b92217c209850711ad157620988d684471d9c11144f1924a1c1c491438387ea0fdc6b083c91b19088e05f87630c2203f41fd83f71112226436786f90e2618d444888950c7217c42f490ab2262222c44988770a7e157433b8585111e166420981050fd238f427840bf8ec6190c07e83f50036119c1118889110a0e0c44c86f90e26224431c90ab017d0e0e07e86430ec6088c44486dd0d360fd40118015004e18648348609064e1da41c188868dbb221444483f50036119c36788970e2a1c2c448889b1c1a18e405fc0bf0cbd0b5635e86dc84471d8c07e822305aa227c3ce85f30c951e7607e879d115e1a7401386088f3b1c2c2f988aa85ab088c3b186430f3a0b5432183f50036119c34e87ad0c1202fc57682a715490b561fa82d511c6009c31c85e70c1223743118b228f5b18e43d642d587ea009c30482d515dd1eb61e18b5c8f3b1d8c32180fd07ea006c23386390be6197c05f879d0f52248c38a870b122242ac49347a981fa1d3c3888707215624923cec0fd11c2237c381870f11c642ac46c465f8cbe0adc1548c80852f35941538c908447088c32182ad052d1e561e48d648ed3357413e8d36852f0fd414b42238ec61e542d880fd0ed2008c00a86bd1cc2088a3cac7630f291e661e78d088f2b09a41fa83f70c8217d44218841108a1e161ba837c8ed317cc376476390761d8c3b3c5ed046d1d8e41d83550c860fd401180150eae0f941cb839522ae) (q (ReplayFast.packedGroup 6 0x14fc28d85f3019602fc1d480ed111a23ec43188f5003a231a076c3ff112624544348905119600761a0822b0202104c173801c8197222c47288eb10c2239c46288ed068208ac33c81010d3212f417383a50f150226177809101da032c28685f30112145c2f4810481130244282866321560224358851b0a2e17a430f80ef1116239447588e7118a18bc33c84bd05ce132447640ef8c5e04f41ff88a711262454434890501de232a09ec8a3111a23ec43188f5118e03be16b869700ee0404077410591e6246c1ff8900819703f438983f706fa229406589030be622441a0822905ae178c2f485f1121a242c474809d082614542e488670ff21df412840ed85de03f438980ed114a21f42f9889105ae03f41be83fb07f2178c2f8890d11d21a5c04e85150d0a219c72580ff00ee2324077c2e706b503b617780dd8a2e21142868091108e0ffc2f4884e817f21fc1ff887a802703f43898711078a00540108155070a004c066815105aa089c19880bf01e621ac07a83090686072c46682e7074a037444083c30f5213f42af90550c66241c3558a3d01d9037607f853d09761e5a05fc15501fa1c4c0a882d5044e0cc41e280cd070a1c4405f8881038a04f41d480ef0a0622f406e890705ca0ce489f88cd0d3204143c087830d86396c3c487650f3e2a0429f819907a20aac325413d838a03341c28155002a008407d8309119a0e9409e816a82a3054428a851b0a3a02744744151819a055407e83fb002a0fe40108f9f01ea1434288850106fa219c74f89031c96178c1a181cb11221a6408088c9121a08ac08f82e7074a1d52076c64b020208c472c40dd819a0e140aa8015004222f40798339227e1e043c9853d110202fe1e181df1dd102261e18dfa8027004c044815501fa089c34e8027070a331c1e48be3017e32dc12b81ee817f2f8c1478cd10c860a4c65f409d812223dc2f483ff121502260098089070a05541e283a3198d02260aa869b01fa1c4c048846f08be119c1fb82ed0d0e0c1c2788ed91dba022404e8ccb017e17cc2f8836b11d210a45b640bf87ee332c17880910046005400d851b0afe3d546668b6d221609045ca409d88be05542788be28027055407e8713012211bc22f846707ee027417682ef0d360954343830709e23b6476e84730112004c2f985f1189a0dac474842916bd004e22f815509e211bc23383070d360bb43438ed91dba022423982f101220fd400d83f70a36145c2bf8f5518ae004c06c88e5085a0b32009c3f507ee004c430409d81fa1c4c05f8255013a146c45b80dd11ed02fe38883c505aa22f406b80dd0e7e143c47e409d889e22d406b8862812303f41fa8223012202741b980ed02a202fc17d836719921434364436781fa02fc1d0809102a203b438388bf06ce197c4364367813a03f41b980bf0446146c17dc37d11c6238438288d8817f027434181510122055405f846f08be0fd400a84670dbe1b6476e86da82a303b404e809102aa0054010867081db02440aa80bf08da117c1fa801500420d9c1c881510dbe029417d80ec86cf0d9c07e8373073e02742f986f90bc617c41fa801500360fdc49388f1123e1c34488851b0a0a024c18a8ba112110d9e1fa80fd06e60e7c237846d013a1a6c17686871db21b1c048838506ea363c1b3836c873f027434d82ed0d0e3b641b9809102aa088c05f80fd08de117c1fa846711c6238438288d906da36bc76e86cd1b1d0dce04e809102aa088c23683fb07ea0fe401083f70cc2142c1cf86871c960544461837319da04f42f885e310f2234c46e80cb0ab90e7e04e809102aa0054010839f0ce3451407d439f8446198428588b111c202740488155017e03f41fd83f507f23e5c1cf8e4b0d0a1ab446a4661813a02fc36e450b8ce202440aa80150a16008404e86610a2a03ec1fa88bf0d5a23fa330c6610ce302441c2850b02aa088c1fa83a31b1d198604881550a16005401080f310da22fc32fc0d70e9d142e04e809102aa03f423683fb07ea00541fc801b00420fdc3438e4b02a20db42f985e30be2142c330809301da03d4280865f10da242447888990e3e247a330c09102aa0f22285c09d01fa0fd41fb850b0cbe2424478891f0826368a32fc71306e6240c4748413121913c67d382f086db0274048815508be0054010851b0a1a03d41788fa70ce1027607e809d04461bb2184c3fb07f20db41848e4a866311b401081510cc60532113c4f10e221c2c493409d844e0274198809102aa117c00a80a5004202440aa846d017e0e440a88670866302fc04881550dbe0bee22f83f5002a0cc204ec2fb0139150e34e86bb004e3b6217dc09102aa005401080fb0d16088c05f80fd0db218c435d86610cbe236204ec091044602fc1fa83f9013a22c419f86750dbe0dc482e88150f060bec2a188d4813b03f41fa83f90e16150c0488155017e117c1fa80150dbe1d3c36486e3014a0272371c09102aa11b401086e302a245fc72d46e382aa117c1fa80150db7029407646c99202037446043918d1a1af41c886da844f03f4048822311be1b240aa80bf08be0fd400a83f90dbe089c34584e50c620cc618280a50661089e05f86df01220554237845f07ea00542338daf0ea23b7405280ed044e1b8c198475191fa02fc0488155002a008436c868d117a03ec06e874f87ea3322364c15507ea) (ReplayFast.packedGroup 6 0x179442841e1837a20f426780f910a607fc42787f90efa17620dec4cf01f2214c0ff86730482004c16f83b30cb2078441f80f5106a0bf40de8ec081f303e404841dd812203f438488530bd217c407741cb839607720ffc4cf107617b404885f501dd07be1458d5e83bf10a40ef41cb8a7e151c0e5884883c307a470d41df884e2e3a0eec54b1071072e1fc83f7021e13ea0e2c5951add06fe2388eae833300bc867419787e6096a0bfc035080505ae2d3858a82a316dc86f414d8ce6099209ec2390b11044602191e880d701ac70f410780e244a2078c3b716b903b60148d3e81b701b436240bf892a47d204ec44b1781024e01591888113122c5f6401d8382116a00dc4950bfd004e42a80fd013a004c011801500360084429870f1095004e0448857017e004c04e809301da04f41f480db003a233413b88aa803b004c05f809d012603b409e8e5f069a196c19b866f002602fc1f48371012612e42f285eb0d5208dc0788813102a19243f887830c3e041c44a801d1109041e105881105f222ea076c65b05a20b7c429883b107a17ac3378a31041a213a06dc3b70d860dbc1c683308127027400980bf0112024401380db06aa0b8432d85e705b60fac4928921115e0ed41d880930d2619bc118888311a217b4082869111820cfc377815081b7027400980bf0222036c41d88450bb60edc34e80270122008c00d814d06ae141c1358e5f047e0b4419a810710a619bc28780ed02d638f4263416b9cda10a442488391032211a0a6c5db10a619bc0a68229106a0b4c833414d8cde053416882df10b622a41159066829b397c1f4834d06e204f4733889c827b397c18e83b71e910446013809d002602fc044809101fa0444492810512361b4444d866f027a09ac4578229029a2304348850f012621bc1f582d120cd0536107814d02a3143c437414d8d9e01dc336413d9236249444d8357069a21bc46086cf00ee083c40d85f70ef20e0c32b88ae8223027400980bf022204f400980bf013a0fa41b88111069a214c41d884f1cae20fa09ec013069a0cdc16f83db1c5620ec41e883f05ba1682088c26b10a620ec427883d0cde08341f1409d8122027428680f98bd2145c07740f58416224c108888681e3229c44980f5117103be427884507fe211a04ec09d0be2211204ec013017e17a421280ef013a196c078883a813b17a4013869b002602fc044809108de11b408288c10d0a02740df40f18482008c00a8237043e213c10686131aa503be212801306b202fc13585e90112024407784cf07fe041445383b70cb60f9c07c889281df10940098359017e09ac2f48089012203bc28a810511460edc32d83e701f22232077c01306b202fc13580270d36022407885f31db203bc1f7885b10b203e61b880f586761682078c4250bd2009c34d809107f619543428105065638ea077c33d00260d6405f826b0bd2009c34d85f31db2178c1f78371107603bc2d088a681df0cf403b844501db08a411588a8817f02fc00940db8112215a05fc0bf01b617a411b82ad004600542f9821f00e5036e01383df07b202fc1ac869b011211b40118015003600842f482df05c208dc10f82ad064e03b406d81db01de178c715823f02a60cd40888501132d03be46083871825036e06d8e2b10ea0e2460940ed817e17a41ef802305c20ab400a821f046e0f640ee81e308da00840a6836901b7304c1c4837f10e1004e0098842817f004c42180fd10a61c3c0448023002a006c010884b01fa1c3c0658155038211b401081e103d2053441c8857106a036c05f884081b703fc1db82e70d6a0e041d6817f032e1e5c29f90a7046a41543198851046220f2065c45103ce20da05fc3b71cdd0226044885501fa1c0c429409d869a0ec41c583e6812711bc236832d076206fa044c5f10bd2022448c86e5012211b400a801b08ce0fdc47883ff11fe03b42f185f30a2a1404488891f1132024c18a89090ac6151c2098bac811317a401380890dca03f4382809d12161434065851b0bd222e428b88eb0a1a23e400a801b00420fdc43480f901b6178c2f989150126224c03b82d916d502762f880fd0e0a1b9434a846d002a006c23383f7013a02fc07688f70a2a140443385f31206158c2f18891012604044868077068e104c11590f514a62eb43fc86e90f2103b601380890dca1434065851b0a1a22d4076820f0ecd03b6286850511ea17a43b388630046005400d83f7048201dc11080931702104c2f188fa817f23a428688e4813b03f4382802701120d643728091099e0ffc47485e30be623b444580cb1166027428288e6813b083c19d822b01fa1c1404883ff11d219dc35984bd017e1c943be809d05f20934430837105a207fa065c69b08de11b400a80210a361a1c76c86c707620e2c82d80f5060d02fe2c286950ff219442ea82e505ce228445988c505be0e2c7ce409d867a1c948a440898dca004c04880fd05f6143446a85e90a2e236c1ff88d28027024407e83c500261b9438382fb044e145c28685e911e223fc1ff8918803b08c4404401390aa03f41fd83f70e26004c1778089003a21cc1be8635150217a448686550d86242c2f988c911220ddc1a0822b0be223a404e851510ce01dc22288b706a603c41cc8312803b022417780910a1a17a428b8383020a14141e08633150242ac37f86b10d86))) (q (q (ReplayFast.packedGroup 6 0x382457e8427040e3ffc642420781aa12b41d7899883d3033483c8c5e837b109c80b8ca500be393c6f1811d151e15dc6f5411d830e062481d8cf8821b41e460d40cd819a00bc01c803716fa2da45a98ec304fe2dfa066c097084e42343e2872d021a0334761811c819b42343e2872d084e033408ec11d040e01647118fad197d03360de8207019a07a2103c27d172107a621384872332164484687c50e5a1f043d7906d0cfa0fcc02c8e23221a41bc0cc8afb15ee35fc103810103d21f520decd3104fe34ea08ecb83196e045c0cc410d985a306c7118b5e813b3b8404e40979a2a06f41478097023a08445bc40138026043212dc01306c1095e0098aba84ab004c7124251802611da012c0130049093e22585b7081d090e2248f8e8297098401f8b97244a399400c8fe31dc1025e68881bd084e090c04b814a849700f4588424381d606f211fc7a502fd08e68828e1c837b06f460342219c063e120dece2f037a18fc11041bd837a345468882371a4108861108d02841f12341074237884e08d67ff8229a05642da113c2b1209d088e2138fd0844306f468a8a651a2106f60de8c74841f37f481591b8837b04748848e2f095a06f430880011a2106f610781bd04233dec68f420f837a011c08e906b16f506f608e84ad037a07fc7198b011a2507fe681827d19f906f65ba8b7b1c6609f45b9414b96f204760a582890239050e0aa8142832b00b43e187c10f8a1e943968403080201f410382c4829734540de814b0c76347a0a5c81f0f8238242568d2100fe3ffc63a411d823a18fc0de411d837a047468a842b0296065432181ff216e1f04704828f1ffe2f1a0ffc2d10856302c56a8ad318ee00a40eec0af216d06560ca8c0c829706f4256814b082a0656321828f1a4d047608e916919f9047e06a8194810f1994118842b221a0c3c1a38086823b04740ff8d13023e0a3c600411d823e077408e420d890e10ac1f9881f0cca4664836910d0f861f043e285850b2620447a287af0e5a1fcc3fb84bf20de06643f587db0202410208ec11d1a3d077608f81dd037a0b4468a86110415047e68a81bd19fa0b441318d110856121c40f87c10f5e41bc3e2872d0cca011402c83f3005e46648368199221a16341a381010456087c12681f70ef61d64162811e8417121c215919920da4234332910d0b0a19f43e2822b0e5a40f41a3819883ff190c0de41e9858a079e00d87b883c30164243842b07e6207c88691990f8609042c6904483bf46648f8906c837b06f468f82831a0506f60de80eb180d0776014802f1801072e121839c837b18e47bc8d15037a00b48b28d02837b06f468a414d890e10ac846919920da19943e087c50cfa161411587af0e5a166c6fa91cd03321fa4080814c837b1844243842b1a22348468191b9005e19943e187c90f821f148cc906d0b0a37cc40187af0e5a19f430082a90b3647340cc86290fd204042a6814c832b004c02385ef0902026416084ab08ee120402384470b4a37e43608fbe815f014c24687c10f8a382439680b1015e422c7d782b5056603fc786414b895a01fc68a413985d20bac38c41058d220d3c18940fd805e101207dc1df1ad210b45c640f9a0563cba07acf07011103ce00983c1157503c60098eef183a1bf2077c42b1c410376681815919cd035e0369059094a0a941258422819703ec28980f28123121c7479021083102169148c5c804700bc0424015832a4432009c01501ba008c423802700261a2c37880f1029603f2011c4cf0122008c00a80d70a36032c07740d78046005406b850501ea032c26780f1012203f4427810507fe1c2c47740f5802a004c1fc83f70d7639f2065c0f101fa04e400986890195035e01184cf002a03e4291402381e2005428b851900460d0c1a2886a8047004c01180d70d12213a06bc0f101fa035c38585eb122d035e01380130de217ac48d4023804e004c011885301ae03d437840d781fa03c438588568047214c33e80f10d5220543c1826c802b03f400a80d71086008c42640d780261a0c06b884c81eb1a3441f40f1802a210a06bc0151086004c38680cb8a86215a011c71510a5008632086de802b008c0108015069a1d5c1f2401581ae004c07888470d16032c00a402181ae004c07888470d16032c1ca801587ea00541fc80211c2e139206bc0130196008c22f8015014a0fa41c7884101ae03d41f583b304ee20f207ac39506420d5430491a700e5035e011831906460faa011c013004e06f434586f110ae078423382e1004e004c0de868b0de2077407e801501960fec01183f900421c24429869b0bd2145428090690cd60c3486b80f501e620d40e5883f106e035c65c41e1909a077607888470196004c1fa83f90d16139431883950c861b7a065c0130196190c77d40cb81963a8400941bd81e2211a065c1db03ce004c1cb815501e211b42338847019620e47ad8e690d7a1aec41f884110ae15a42a583791b2d053671e880481e307fc009814d01e2187c00986bb0d3a0fec1fc80270c5e19ac42886890d061a344278853107e2044903905c829b215c26781dd109a02440ff801307f60fd407c8853069206f434486190b7e17ac2ed8205108a21440a6822b1026206c3f88779049e10a403b85cb106a188c1ab81e904d620f20dec4cf03ba2134048884f01de06f441e81e10baa) (ReplayFast.packedGroup 6 0x1f0c3e0818703121e947048cf71c2214e4118903919a200dc8488b05080504460888639194504468b484ad0c7218fc041c0011b5d00ce01680970066047c0418bd318be31847ff902b0111020e04b91690222020c11b8fff1c121f040448db28107017c6d884271c9e378c0418bbd04d206f4669803720921174230847f0806163409c408380be109c7278de305c200bc6698265023a020c80585930e821d0c3d2872d039243b2125c171049504466488ca5084e42dc3e187a5022209dc2c68403006e31bc0d6828d191509de13481399dc22e5a088c427216e1f1439687c10f5e1f0c3d285f9090e0fcc5b2827700b200bc876906f01c2428420184cf0202044c2c981110faa02ec639411f806600b408f8139055b2b0c62e4139805a00cc08f8c5d005a00cc08f8c5f17a6310c10786431859047e8b480971c66379c6518daf2002047a019c02d006604e404b84ad18be316c03f8c2d0506317417585731d1e1f24401860105523c6c63042ab805e47220efc02f0856121c886822b03bd04e68b482ab0c22025c256813900fe0b6c6d690f90f861f243e088030f5e0ab48f78ba2855b359424383f3085641bc1548f450a9a3c4209cc205095a378c6d88573160200047478bbd05a21f0c3e081390f890aae8b484ad1c660ab46d741398f4a1ebc39682aa806700cc308802d0272025c2568c5f05b6310c1788b5f08963612178c4ad0c220b6c13acc430b6e09d462c8be2806700b409c80d5095a317c62e807f185a00cc175cac3188500ce62e85b10a7e081424391b90f861f243bf8803029a2d7c01f82690c020aa46f986290a521b9413f8c390066087c30586d50d8e07dc723403384d200fc2d88a8d095229bc0198c3b05fe3f6c279856c82730bc48248481027212b4175807f05f30e6c5de42eb8c2212a406a84ad00020baa178d0490272025c1468481095a0bc417c807f04ea334a17cc611095a000413a8cc885e312b4178807f035a366a178c4810c2212b400082cd8506359209cc13905990bae5d18b1f23bd0b3604b82cd0aee45a46d942cd859a12a48b480d51c662c848ef8ba4859b0b34174c483090236ba166d169012e36bc3218059085612dc3e2872d01c23594664817d04fe363a09cc4ad0272120c1564139895a2c0404b81390aee2efc29f820502990ab605582cd000104e62568b01040a025c74787c30f92200c09c82ad0c860bac174878d17220bbe13f8b9c85d718045de42e98f4a109c102848707e62dc43c78bbd1722297c52d85330a6209fc2eb8b9d0b863b0c5b680372122100c33e87b6836f0ccc19681b71d9907262b9842705c23ebc0e4811520161f5454842e7851a365a0a6c02f029a443216cc20f0bf2121c21390b70f92200c8308289005e462c16c42e1806e017c2138fad022e1cac3948f2521a21e94403909085b701fc00042ad959e0b6c0004207840e36041e58d5e84d712a412842478aee15cc6f8413980b210ac243802f1d1e024455787c30f82045c3d287af21da100c3918416819b17ec8f5402d827203340168d3c827303340168c5c81df05d42664039995a2b3c6db402d805a025c0778e2f007204e41448d411a62109c11a818f8c7e355209cc28914ca350201ccd531c5e2d0c59f805f00ea121c6d784270072393c13e8d7d04de047c3e187c90f821e943de8e090f5e10042018e11031a41fc859858d0b82201422987d90bee258c6f487f50d460d6c2bb85d50e2d047e2138487191a12c2077c02d01de38bc08f822319220e6c13e8d6481df12b463e8acf01de350208fc4ad19462b3c6d780ef8902112c76f85ed1dc9038e1428d98805b09ac04b80e301de167408f881f0856017c727802d090e0fcc3e087c51c121ebc09c872d1c2206340c7918320de422c34b8231048e1e443fc87dd09da193c26084dd0b8d047e215811f08562f6a08fc05f0f821f14704872d1f6e1c048058fad1bc233dc0c3903b19a103be02f809901aa2e0c6a08ae90856393c6a880ef15523552077c42b0469038e1358097095a0b8407780e314c22d945d1807f023e2ef2071c2ad1922111c071827518dd0ab6256863f055903be04b80ef17220a545dd40ef925601642158fad01de32fc8078d6485cb09f46be42e19706350424082751f8632da16dc07f17850b16302878e8557109c02c802f155e460c03e8c25080509ae04b826b058a0aac16d40839d2a072404142ab884e0aaa16ec7b320e90b6e21382d1170600bc16d8b931aad0b6e5738ae3015d0b6602f90b70f82413c704808720150b16162863f095a0a24166cde700fe328a162c4ad17062b8c5738c7d1aa600bc03f820c84d7109c135861f058a0b3216ad0ed080603bc4038728859b12b40008427170634c463e8015805e0052135c4ad000209ac21382c5858a0aae02f8e4f211a1f0c15587a522ea2eea162c4ad0002328c14a8c84819b190c06642ad80fe38bc6d842ab805e016421384870f861f043e287a50f5e1cb4876840320de46147d68597242d09de5b2916718dd09b63808ce684d73554698820f18f909962138ca500be2a3c7278211823a378a103c3c7148d07a67f58024819b03341038f7b03d1081e0668097040e2d7c60d8c2d0856488c07742079ef207a66b2810d84fa3502066c639019a04340f4820704fa30b2103c27d012e114c5ee908d0f82)) (q (ReplayFast.packedGroup 6 0x41bc31085490a9e40a20f0c20d03c2190c14481bc8497021c5e942378c7e319211ac027207d08c67808b5e845b109c24387330e6e1ebc39687a721ce1fbc8c290eb02fe08ac1a385850cfa40f2111cc7f07362e12110cfd918f9083691681e08413190c6a941fb810e31820f0c0871055072e0438c42837b021c62e40a7814e35f20b6c293170504e6885881f0f820b4c74c411d89be0caa071c08716bd029e1508d308107020c6514087810e029c04f8411005a2c6c2128ed50419021e053809f0822021c01680e182da3d5a067c0cf0015029e070842b084e38bc5d180a71c5e03842138411084a027c016842b174604cc01d8e7919223c0411840e181c60384043809f082200b40f8816d1f4a0a2465140e381c2021c04f841118fa07c401640e1813e1044016808702da3e947a080e1023a04e46f38daf19a2354c0de80e3177506f602f83f302bf065485b40e381de038a09cc11d010e05b40e58fa5037a021c0b68fa5023a3d046d780e119a200dc6a9861f00be121c1f9815f032a12c42b78f150f4a43b41048402823b02ac08e82890272355208ec289010e05b40e58f4103f6187c5738d4115c604720e5c1e11eb2072a0f0c2830397021c0b68f4103c2072c6b28d3101c232fc02f8290839707840e5820f072635020e5c1cb03c3021c0f08b9114ae35f20f0c1e100be08841138de68443017c0438a57044e2ef20f0c1e104423de46be422183c23de453a41e18442187c0e58d7d0442187c02f808701c2121c1f9848304aa35ec6b28d31197e00bc0ca8f1f096243b4201820904d9072e08682650396017c1f981e0844308842418a491af908860438ac914922e42104c80701a21ca40cc41f98ae60fb43b084b683c3065411b40879c5e021a0a3cd7d1c6634c2043c09f0822021c01640a780760ba40534087810e051c1448d41031f0c0430a4147810e36bc7198b2901bf3504048c2851b1d021e04f8411005a051c0c78045010e440c04881f91eae0554022820901c2121c1f982210bf242dc3e187c10102471c1118037018246640f0858d04c6432c77082f501be044c7998b65207e2ee2111cc6f207e333a110c209008a03842438221006e03048cc81e10b1a09dc13a4221957231bc88b8cd28123063c7ab80452206051c0708235012207e61468cea8123017c0aa848707e607e401b80c104424234827919920da1f043e2822d100e1ebc5478091053242ca0fcc28d198d021e0c78147010e0a0c67340878c2212b4000804501c2021c637803701822c6c0f0824a810f08d4102861105062bec57b80871636092a0c7c147031e0a24671418f828e0fcc0fc8027049e063c2fc90b70512047c3e091c7207e35420c7c1f90446063a13ac63f1779093e0a381f904ea0b641274275828e07e416882750446462c573808684eb051c0fc824f851207ee7808b8283f30a0c1118d30828f03840a3804503f238cc67b8cd1018200dc0fd81e1177507ee0708e3319a200dc060904908c211747ab8155008a12b45808261194608846f0847f080616347708e5283f3051c07084ad03f6093c67b80011afa03040fc8ca2849f38cc0a341fb9c6633420a3c14719ee338c594828519d5051e0fd80e1028e3344060815f87e601646a9802f049d051e0a381fb04ea057a14bc285191509d606082d1005e09b4105415f9652038465b8285198d051e0fd802f028e339c8b28ce2828f07ec02c826507e6051c13a8d52828f07ec13282971a622ca40a3852f0299051e69d815f018207ec24383f3028e00ca14bc05905230fcc13ac195211909b6017805907e6093e7fd824e84cb00bc0708cb722ca32fa127c7c3211907ee0fd8f0117062eec59482851739088602f822083f7093c5c880e1197e35f46988b2903f6357a127c24f1ae212b40008b2917060a445ce41fb85ee114c4bf8f6083f300dc107805f07e620b43a087430f4a002c3d99091080607e40fd8b0520fd093e5328b65007641ac65141cb805e154c41690ed08061d0c704867d0e5a1ecc3e081cb211508de11b8e8e84971f1c5c84237805e154c16a423180be02ac14b904f051210948c78d40841b109c2158ba2839314dc12841bd9e022eea0a2c28d1b3504e611a811f851231f2043c02f00b210ac24384b3209e466483680870f82201c5474111828a3662070c09f082200b406ac1770086028a019c02f0cca443412281de805b00b401980d5022203845af811f0f82093c8468c42823f382431f8bd3105a30b2070c02d0066035408880970856487c5e9842b012e017c7278c5b094e121c3e087c51c121ebc3968701201641bc0708bf5030e139c5f191a30a7215b49108e2a822300b401980d502220e6c616863923f90446016803301aa025c088863f0c222d7c256800104e9044631c8c5c81ab025c08880d522d2047c21382830c7e359208fc11f0c7e09a430f81390506359465f803700be393c243904f096641b48cc82b30f82201c2c78e090f5e02442e3818d15be42ca09cc283090e12cc14687c11abe3824125826c823f18fc30f811f050635945c882e1197d047e53482831dad03568b48111023e18fc06a813919222c7c8fd4139895a2c041418c84823f18fc30f82cd0c2212b40008aab154e2d9408ec02f0419044604b811122d218e430f8205191a017c6d784271c9e37848588a8f0122) (ReplayFast.packedGroup 6 0x10cc496840c85e310fc59242eb8076208a170c0151b850b6e2188bee85b312647f742d5805e0b5207ac03501e90b562169198859b10ec86042658f921f0440187bb04c90b1631c8d208567129403686e7091215c43e0817f196a1eec15285c11c9a156c21140e381c6059c3b7417f894a01b42b884950dce1f243e08cb510061eec2e08f1b084611640bf42af802a2eaa156c0151b450aae22c8e88834b1bfc89881a50115033e2d880ce8533186c4184291850a357a05fc0c1017d08ae21d822b046105be0b7814e84ef35cc13ac0151ad50926279824884db10b4155424989520922126c325049904e6243813884cb12542dd40db8af6036a12bc2d706b5093e01f856a849b0cbc4b0424b9b72373c6d14249834e3cea10cc28118ad084e033843d1ca1083e107824904963742080c2ff04260864080420f841e375a084c9911b82042438a89c6849715d468b42498aee15c468e423f9af615c46b942379a0615cc6bd42319f72402419a422d878603c2115c6a1239d08a627b856c843f15cc5bc420fa37a348a0f0c6d70cd506a60d486f70acd038e0c8816701c5064e0288ff882ff139c2aa40f782f203da0b4c3bf017105361cd8d6a8293019c5a5413f827e34b413f8d38827f0a1413e8d5e827312242468c988203004c19a40e38aea4782067c1290187072c00f81488067134426987ea805b0a4c6a5401583c200542db80cf03c200542db8033005a038c01480590856078400a804d040a121c1f9910b104212cc33282410f861f043e2822b043e1ebc39681f720de01ec00583470202130c12687750fe2030c09f874b1be6180a067c02d01c600a402c842b03c20054026848707e6442c41084b304821f0c3e2821f0e5a07dc06740e383260784071801515862eea076c28103dd033e067807a810f16340a44015805a021c0a680150f56021c0a68015163a2c64215802d03c2081424380ed1b6224ac114882681db18ec043814d002a00b409c8d64802b03b4107801481db00b4055837b085607841028afb15ee03b405b823e802b10ac00a414d810e02ac071802d17460dec1184087810e00b411687aa810f021c0168427051e053411681690c7e29c20b4c2d1084e00b4147816902aa01640f087c30f8a327c3d2872d19a205fc02482630b1a3b6a116c643010d05a601681e1040a08b47f9414d810e038c016828f0ff9021e0168087083e05a4043c14d010d079e12b852083bf04a4809414d805a12b40419191046201640168035084e0784102848707e612cc836919b0cca1f0464f867d0d2e077c2c287af029a079c866423181c600b40fdc2811721072e18281792111038e0718193851e00b20b4c611005a12b4000829b1909038e0f0816904c2038c2db8ee122f1038e01680e3032605a607180331af9038e0f0816904c22e1c071416981c607842d882691e9a00b401981ee81c7190c0e5802d082207ec0b4816308e6025c02a81e104d216c40198d5f15fa3e440ce80e283f7194c01641cb8c860784121802d098a1a9c01641bd82c633420c9c39b06f636ba098c16319a502762db82690139038e134803f08a604cc7aa908700ca0f7417f86e0810f3594019c281005b104401981c1005901f637a863680d714b4162403381c6207c019813101c610ac03e806b0822025c043848707e61f0c3e08f4518b614a425387a0806704c4019806b0822025c0438bd30c3e407c11b4131810e04c40c98bd28263038c215807d090e0fcc13281311e89064e071842b00fa00cc0358411012e021c1f98eb7033607ec33387c10bf6471c5fa4131826242c43e08e090f5e402c2a790b2826315142a0826c81c7021c2088097046200ca03ec1bd006618ec03540338066021c03e8c2d14ca310a03ec1e1010e2b0c5aa40338066021c26a403380fa01ac30f81e1010e0ab46168033188501f60358411012e07840438a8d15122f4c0988b5e80d7021c62f8411012e072c124802700d606f42088097010e3c0403e80e317a60b64621407d8822025c78081e104c6021c12581e10b6e0134223840b08ba064c2fc8087090e0fcc85b87c10f5e038c02c866520de170427385f70a1a01f41278f3d17a5093e0438c5a80fb021c1278bd280d706f424381e104ea42dc3e087af00d60e6c1688205010e0fcc81f8b5f00b2199483785c518b642dc3e2872d0f861e943e085f90176310c5fa8f45005e43b40cd854f0a82466403e867d12aa2544864851712b109d61cd8087049710ac5af406b83c216dc026839b04c6021c22381930816274422e8b5f0cca170403585f70a1a1abc28a8f6b1d662f7a124c1cb044f12b432441cb810e317c0e582490c86021c11384271885089e043824b00be089c616424995860782105c5b11dc1072e0438c5f0822025c13a81cb0415072630581c8841707843088205029a0784561842b010e121c62284a9034e15ec85b87c30f821ebc83784e70aca14a46f941cb84ea18440e5802f085607841028087090e207c332820b221a41b48cc87c90f822a1c54585c30b8a092433e88030f5e166c83787e909d613a439387890bfa1bac15786288397078456181ca84eb104404b80e30ed60782136ca912015099624387410f621f0c78b420d85f232920f0c20d010e078460d42558c72317a127c42b090e0fcc332881f0f8238243d78e112016)))) (q (q (ReplayFast.packedGroup 6 0x466454380b717a503261478d3c809703240258d648193012c06f80c91afa005455f8d6a8193012c00a8d6b01be120414481511a6101f6251879b086208bc06485d10b6e18347ea806f09fa140428184df0bee089452e807c81bf012c61680151ad60a1c1478d3121ba35f206ecce701ba340c0c4912e8097012c06f8ba28283064435240df8096037c15740f7851e2d6a06fc04b01ee037a048c289012103de2408151090a2afc5dd40df8096037a073c60101ed039615b85f9091a42dc82787c30f8200143bf8e090fa209ec0a080b281bf1ff41478b5e809718fc0254091851a34ea025c04b0346039c0258025031e36bc17480a92092350404880e501bd02465948090831f0a246a0818f1eae1854072c17501c9039e02580e7034738bc156419b802a323a073c04b004e039c71781b281cf38bc6488db100a6039c6888e351b5a0a246a0843b04c63dcc89185db1dc1039e0738ced01c23b8a073c05301aa33242fc8b1f01820a246a090491eae1174230815509b236b427b857b0ac63c8437283c30346076c8898fd721b5012e31f804b1886190c3d540a588763dcc2bd84f7224601c477085dd0b6a167c28f404d8ade05540eb404b804e0294025804c81af0054628404d8c860c5414780d7238612b46268c5f18b60fcc215807f0bf2111c0738c1b009a16dc2058c6108ba15c433386e720521f24297880317ea3c440cd902e81cf317c256807f18b6039c3338c6081cf17e454687c1091e2fd4023829f1871035e25680151b8e007481f8d148097012c0524089a182109490280d68097009c025864301ce458c6f38d1f1bc202246f440e7a2c606145da8831030e071486e8de119ee14bc14589811b32039c66841c58c8602120c2c64318b9012e013828f095a317c00e8c0709960a2460d83e1176a10c42db82f321823f548d2850309fa07d40258184814b084c0e280a504ba08e491484311d61097614782398472029469e423990162ac462e4213861200541098219851e3712109c309002a0a1c5618d44838b07141478bd318be316c02985f918c21b9c79441eb8d420cba0e2c6431bce328c6f08053056e180488986e71bd106861898de0833b0bf462d4177809a42942d584ff0815054e6c0808985660222099cffd20d5048e0c3834081ef0adc78d40e789c2132c09a80f6809710bc02584e10bb61032052c80b0b6e098c770404787be066c67f8f6d0246474c00b819c804b10c4179806d013612040239169213202947f580251061022e250808a81cb0b34053c4a500da13e427b8168813b10ec20d408b9ee613dc29c80170ada0ef40a940639c122ec2020c0191ee500ce1939220805b006c099802d04d23d542db8ee0805b006c01980e51ef60104016830905fe029a016c01b0066039462b802d1ae500960738024806700cc020c01b0082018c1094033806609da031c5e70bda3af422e91868067006c02084490066084c2f385ed1d7a117479540338066006c03183090036315c031c4491bf217b479b40338036027417f801b013e3dec17d401b80c609fc31c80330036022c01d84831c662ca47d58d5f043209d419e408b83d609fc31c80331da6006c01381771ec236042f9823f066204cc2298f611da6478c70784af0f861f243d2880321d6133c29184e70d42068404582a51afe35ec37382ab1e3505de1aa80338066018e00d8d6480670c3c01d906b061e1b4c0318065004e114c01d864902ee05ec7d5845d08c60b1c12e8335006505de1878f610bda05dc00d8d8108a62c6c7af81eb1abe08e436f83291a62114c65f82f703890ca63668d7c838b28cc51a842703890c3e00d827f061e114c6c08639065200546149003185e2f2c6198279056e0d0a194c03d038d0c3e00d827f185600f41438d2e807b114c01e427f83d6006c00a86491fd235aa0f5c01b1ae500f613485b106c5006e00d8f5f003600ec835803c824f005413f8d92807b00f409341a59dda322a01ec0151b8a2c6c1874033865204cc7b081eb0bce3a0c7f0401b824e009c1ab801b002a0a646d1401b86ae0d541ab80010c723b4c0938061007a06941f881331eaa3d8422985f30bda0bfc6268a8b150e2f8c62d8c5f18c2306c21386e70cce28e451d89c90f861f042cb859106961e9400d86a9212200cc40a42ff802a0bfa1acc28118850d5e0938015050231345e9848d200610f462d835718be0ac463083438ae20d0a1abc0151fd23132119c29318f908661199058824f049c83c8218824f2c6c8ff8dd2807b018401e812719bd0d56013829886a7005460b434f891a12245ea434d802a35121a4c487084e46048ba4345852a2f221a1c26509690cd61ee83d706690d062468fb285f7374c17d8d728467019c165883120fa0764119808c867f0fc405f433d850a34ba14ccaf305310cee29784da866f15cc642833717210ce657d8af7015e32120bbc17709990cde0c88b40866705e435c4331802a30a2197c69f08410cb67f48d7e82c300bc0b040f98ae603e2195c01517a10c9e1dd919320250c9613485608647155c87940f981f243ca186c015187d001e1868006862b00546e243138ae6347a187c2951a890c36340855115590bfe1498d4485f3019c2198f5305f2178428182ff230d0c2600a8c4c85ff117420e42fd8ae6301a17dc29b18ad0be68ae845d0082) (q (ReplayFast.packedGroup 6 0x2bc3218b79177600747fc820c810b015c011808516be068c6cf40b9a1c201c400680170942106c2c1817306ca41c411840b7891a02da057c063004602bc1808b29090a2eea05bc48916cd02be0118085014b190c02b40918aee12ba031c023173a008c031828d177502166a48b5e80c7018c0118b9d1c66008c1428b8280c7008c8e58b5e80af2e44011c0a500ae012c2568015004600046818d6b1afa321419b8063010a35ea011c015014a015c02586391a0635ac6bf80231af6054c19b402380ae18e46bf86110046012c0488c8507aa051a052c057014a35ec244804b005e10b425680b7000235f405784b2816f015c011861116520a440a340af85120ce2052c057002a35ac8718c85091a063c025409d89420274063402380ae30b402b8023095a02bc0258d031af60cdc0528000815f015c011804b185a02bc31c8dcc815f00546b58d03005e10b46bf848b0122321402981c301ba42c404581cd0245024600a8ff71ad5008e02b8c2d00ae12b46c08023047e012c017842d15ee2bec6bd848921761f0c3d28403012202962568d81047e35ec24490bb0f8a1cb43e08e09002a35ac57d8af7085a18e46bf82b3190a2ad44134091800202dc642402380ae30b402b804b002a35ac0118085a2de35fa011c0151ad6067c6738afb15ee0704216848b216e1f0c3e487c10e6a200c7048af901b632140118b3902c1018e2fc848b085a42dc3e4880320c21f04704828900a60584011918b209e3c0c07f834705760ae43c3405780ae005403180850c7202ba042c063010a015c0258027002a024405f80a5085a0fc44188187019202e47ab8e3302aa378468f81a122b618043e087cb01761dcc67b81d102e2045c66840c99bce34846f1848320d615cc8ad80a900861f2c0aa8cd30ee6384a05cd059057a12940368669106202fc05280b901923e940ba81bb063e08aa064c42d095a06840d940bf814a0fc406481f11eae38cc55b830102aa37846f38cf71b3202fc66840c983e202948e8842d07e202e45948a551bc102e63218110814b00547fb80918c863712031c63f010a015c02580a50122018a009c06d1062029c0b4841d084604f40094063804e474403181ad019241247ab845d02ea035400a8b2d005e10b41f885f9216e0b543e087c50b1a1cb48d28f931e3a02e408780891b8602ec67740c9885a03240ba80a30152003422e8e2d054a037c1448d5481bf005414492090c2e3512064c42d0191035667c8de31a421d6c66940c9851233f46a88cb703f2338a031d1d1085a0fc401380c92092117403181451eae05c4824845d005e0054596842d095a42dc16a87c90f8a1634401872d1f2638b433480b923760a9415e81ab04be4824788821d0b821b941838b6f214616040848dc880c70054173806319f233bc03688310112043c0b440c9802a051414490b71a8a35441598d568123015c0528015010a012c0138b2d01220354535802f085a122c85b82d50f8a163439691a50191035600a82891fee3512048c42d01be009c04880d51ead037e00a8ecf035e46dc4188051012e371c8f98cca81ab00545968183028a00bc216848b216e0b543e2858d0e5a476c064cf932029029604280570096009c81f842d014a440c0bd83010152003422e8e2d054a474400a842d09660b542ca8d551a8a35440bf8d56814b07c400a83f105ce018c67c8cef216e0acc67d40638a5e46cc0a240578c7e018c042804b014a328402b86431945015e2168ca5019231d4136802f22b61f0c3d284010cfa1f1439687c910061f045558aa7002a06141f8858f1e1201ac29587270fd61f343f980d500ae17242dc8ca681ab3eb426b40c98192328c7198b29052e31f2064c3f1051217e485b8c7d0f8203848e38c72814b012c216806300a6021405280c91a42393c6f140a5814a03547198ab701c23d5c6f08cd1028633da06ac6431bce0f546a940a5805e10b43088289034a10ec05283010b46100c3099118814b00bc21680d480c7012c0428015014a037c08f8063192e068c65140638c86098c00a802f085a379c6e28f731dc2163420180630f45047e0c2811f18fa005464b802f085a12cc16a87c50e5a3dcc0288f94823f0824029853f030a10b41f883d51a4237ac2bb90bb168206541088cd281bf061406f820504c60694017842d1ee63b842c6919881bf047c017842d051203566aa8ae715c60772052c02701be00540528dc51c662ca46a282851b2502960998de7168a328c06a8d532092098c231816b01490356029842d07e203540af8cd081bf061414480df034b00bc00a842d1b8e325c5938b2b03b90616246848b1949037e308842d1ee610ec00691030dbe267c0c781a4815f44746e240858c7e037c057804b030a190c00a8de71b8a122c0e28ff71a3e00bc21681a121761f0c39a87a51fe6055478281bd0d7202120e2c0151b8a379c017842d07e2438c5da88311bc233dc0c3852f0c020a2c04289810176366466887a306650616057818481bf012c21680d318be012c21680d301be012a0d9c43b1331068e131820b1ee5063e017842d20da008c26781131ce1037e5e980c980a62bc2057c0af051e0c22057c04b015e343c1478c5e815f012c14782790192037c5eb8a9b152e0814017842d015e12ca06fc04b051e09e42fc842d216e1f244019061005e) (ReplayFast.packedGroup 6 0x2360a580028113000c1cd8ca080d7016c00880030736001401d82c300d601dc03e8097192e15cc1a4800300ea088203bc00300760b0c1cd8007033501ae001839b00760b0c09c800700ea324c1118c9922ea109c3d387c500d6025c0488caa80d7000c01d910305cd016e001800500760b0c02d8f5702aa01ac03e80970ae62e5c73280511f7501ae0088005000600ec16182e080b70044001800500760b0c137805b00fa025c71a80511c85016e001803b058600541448d46809700ec161807d012d001600184ad000a2b3c025801500b62f2c5e882f10689016e2568003009600b400a801100b601ac1788331012e43e471a81910f9601443b98f5503e63152035c0110096016c046806b01f20eaa035c4ad000600b48f28bfc80b700540018c2f189e0bc4597404b800612b40028acf0022012c044809517a6000c01f8573004e09bc1a783f100ea064400a807706e2050422980a500ce3fa40f5832518622d1c54d811317d217ec8f58bf918da2fb471a87c30f821f2c02d805d1e8a01ac70487730a5602cc0ea82a5056a095c1e681070e360c5c51287970fb60d9474d84ef145e141c51640a5802a18fc6294077828200540c88573000638d487c80510f963ed47aa87730226074403b8fe9187a05945f44095800612b40028acf012a0a245e44095812a0236144808c812b02240a0804a811b000c1a98fe9184102260088c5a8097004400184ad000a2b3c1a7804b00fa025c5e38fe9087e30340ce8c0f010712d415b82648097000c7808c08800b00440038003188a122400d8c010096309c87c80150f921f0461f88031fd210fc624800514b22f3a025c007003630042b9800307362f3c02581911fd21a3c624401180220a0c032c003200609d2008c003095a0e6c0138083013200ec046826120921174230808916122e5c0a58125026e005c00c806501de086c0db801105c6096c07984648113412422e8f5704c200ec04c910301c22adc12780951e6602240f28eca812b09842f58ee0811b020c001803b05860a241a6408988c20c6c013808d024207940f181d905c6056c2b2810b01e502161e0815a8107000c801830880fb3c040014077986e05945f0406380a22cea025c0070619006e0018007095a3c0400d4023a0063562003c023000e00546e28e2f1d89008e7bd8002800f0be400140059c12001a001c00300960a0c00a80231b8a001456180230006012c00a827d1a89008e03180231775018e03b802300fa4374031407d8046000c025816d16bd01de55f800300462e8a031c00300960a045ac4023800a018c24081510006012c0118a7480c7000c0258023000a018c02a84ad086205447ea85b708ba106c03b822f22de1744280850309fa01f41078085137101de168822680c7008c001830b0095008e0028abf000a10bc7c78fc50006012c16880230c720b2c2d7916100c601dc04182a704662f4a042c9b5125e26dc1a58598810725dc4af81050bce17cc4b789790e6225ea03bc2d10596091403b82d312ee24a404a90510a2a1f7c4b783a712f5018e16882cb12e60a9c02bc28117a5008e03680050006012c3cd82d105b500160018daf000a38cc001835900950016001810d0095000e002802300ae2de40318bb9002a2eac0018bbd010610946dd80511c69020e0018005177a008c02b8b7900c62ee400a8bab0326393a031c005002a2eac00181fc80af015c14180ae80af02140028bba8047001404284ad00460b440008b648047015c31f8057000a000c106400580460014029848d085a20a2002c0230506021425680830045000e0018283016d000e05b8015015e018c0528003017605d40448bab16f20adc00284250152029c5dc90f3032219fa054c48b224643842e080a91fea07b2002c2b70bf20fc485b91b3209e1f0c3e08529000a1dfc704827b0cf60d7c0c3814e8153005c0288fbd0b0d022604480a8817702dc04480af014a0fc405480bb084a2de45b880bf014e0cec5dc40bf802a2eac24591231ee6170402890270e8e200c15b81ec8177022405480b7014a03945b840a9814a2d92044c01500c6000c05780a507fa12b405b808902ea1f9c7ab80a30152003422e8e2d054a037c21280a721e61f2440181ed0b820bcc12540a7843e2ee2044c0af016e00540528bab014e022205bc0a5010a2eea041c2d107fa020a001c0a516be0a0400a80a5010a000c07b8bae814b187c04284ad00460b443244085802a02145d5808501762ee405280b7090602fc7618b6d16522de487c87c30eba0fb45b8878d04fa2e0a05fc08505de029205dc133016f02145af82810005021605d8023016e02fc00a86391b8e049c7618015005e10b430883f1091642dc16a906d0f861f2433e8803018e08146658b2705520212063c42d216e1f143968ec3012e00546a290e5199502fe05b80bb00462ca4719801505a204fa05bc0bb016e0c2205dc0b7004618e405d825520d6011413e8d54817702ec05b802316922f4c835804504fa31f205dc02305a202ea042c4d1010902ee31c8e3e816f0a040114085810a17f43c786290c4e1adc2c287b6810b1a5434b862a8007008c5af804b0046015c03180af010a190c1f88035017602dc5bc8bb916ca2eec10f800316e218fc5de82a109b63a945c1852902aa00cc90c40bb80da02ac256802300ae))) (q (q (ReplayFast.packedGroup 6 0x58c018806281cf0a6c01e40d182a60a3c0688287014e2b0c00840d181a203660a9812681a3057c0a9814701a2058406c80e7012a067c239814c81cf054c00d40d982be051c7b8815302be1d1c40180e7012d03460af8499028e03443a18e7f056e057a068c3f30c22057c0a3805300621cb43d38161033210a43f790eb0236034406c81450e3905860a98082828b0514746918d0cfa411a0afc153029101de091807682a70a04323828f0c8235f20a8c2a71afd053e24c85f9047a3a1a0a6cf831fe505260918066828f05240a3814b8c8e00520a4c1fb028f3c0401641458e4237f20a1c0e100fe034a0a0c09b03cd04fe1438010827b177c05441399c5e02a2047c1671d0d00b6047802c826f0a0405741158852124c017804b03121c0474a8f4f0e821d0c2c981150f4a10043ea82dc826710947f841238c72048a098cde10cba347a085c10f051a042a095c28d01b9049e14780a6824718f431f8123014d049604a83ed0095048e14180ae8243081c4ca411f832247da08ec1790b79046614080608223029c087c2890021035e06b80610536031a086c17b1325042e18080dc8027129400941098d4205da07fc32101fd00ce0b98032808f2af4023408ba2de022a083c5350491041618e824c8203111c08e40ff86321b8207cc2ed020103de22b800a8007000c16740f580061932079c0030ba50396001812a81c3000c6ee40df80062cd206ec0031b29036e0018d1a81af000c60240d580063532069c0031b7903360018dd88193000c6ef40c78006346205fc0031aed02ee0018d62816f000c6bc40af800635ca054c00318ad029e0018dd2814b000c59940978006375a04ac0031ba102460018da8811b000c6d040838006369a03ec003199901de0018daa80d7000c6ed406780063752032c0031ae901860018d0080bb000c68b4055800633ca025c00319e100f60018ce48073000c6df402380062ea200dc0031b7100560018bb28023000c6a540078006353a002cc9d0007004400286390036005400184531b8e0bcc00385e71861001e00880050c72008c01c80151b8e006c00180611ee647440258007006a04c475240078022001c00286391b6100e600184ad00360e6c0168011058a0012011c011000a18e4001801b00460bac62f401b8022006c00286391949004601c8281000600441cd803d00ba054c02a405d800600441cd8ea700ab0054001814d002100f600184ad00220e6c03b401180720a1c0018039002200f4178801b050231e201ec039002a006c1408c828073000c00290790006114c24584ad00720b4401683092006067401e82f30b820c8a01ec01b17a500e600180050c22015401c900300ba0e6c14c8bfd02a630ba01cc003007a00e202ec0050036190c5e5403d87360cc201cc32b0037000c00d803d0009006e00d803900ba012c2468065096a1f04704848d000a18e45a88de280cb004401c80050c7235fa02ec039002a001431c80032006371a025c0050c72091a01cc04b04fa00e2025c01b002207042468065011900e600d8003007203e41a690031aa100e60088015000634b48018011003634cc714801b00d634ca011c003000a41e4184401b803607fc008c643000b001400184ad00222b3c65180030072012c03e8fe9004600146f080f91bcd012e002800320060c5201cc48d00060014256802305a200b404b843d200634947f48d270562029a011c023000a35f2011c0030046012c2568011159e0014003826100ce0dec02e8c9b1fd230c401c8c7102c603d4657405d800612b40088acf00ce034c212802304c20014246805d00fa3fa48018c3119b2335c15b80a519b5018e0c48fb280bb012c03380230006017403e8fe92006025202ec0030ae6064432e806312f9008e0258003095a00445678005010600d400a8023191235bc24681492006330c6c181630ae63a92011c0830046000c03e800504de30c41438cba8047000c025808300fa400c00884ad159e001475a87350f860244041804b1d6a1ce43b887331c12058c001807d2006008c1b88011000a12340c68fe9012a15cc0c88fb712fa425c0e9805d1bce2cfc5a18119057603d41e9409582c600440028ded01ea37ba011c011000612b45678015000a36640b38ff30e6a1f0c0118c9b2006024687c8ca8804700146cc807d053a000c00880050046038c6ad40838096000c2568011159e00140338c89091a00546b790031b0615cc0c88fe91b1219fc25a40678096000c2568011159e00146518015000a000c033803b05863712033c003000a035c8018c630ae6001400180671ff231a48018c63087a12340418c6a80fb001418a404b800612b40088acf000a01f402580d3084a024404a8c77012e123403390031ff2349469382b7014f34a4052c343000502567a180028123012c0028b9f00063c0403e40898af641ca025c07d0006012c002807d00063c04605407d800a000c256802d1a0d004600280071b5d0016147828301120a0c0088005000601f4048832d000a09d2048c48d095a000c016808d846e12d43e08e0900d635ea03ec00500f9022600284ad000602245678c848113001c6b2407d895a000c03bc02d1a0501ae0c8867a80b7357c1948d80800b000c002803b00220e6c161813900b601ac044807707e201f404b808d01de06b463980cd18dd) (ReplayFast.packedGroup 6 0x40cc03e402b805600ce025864719cd00ae0198051005638e400a402b808a00b4027805305b21d043a1872d1c7202bc04a802b0902020c1f8802f04c600d403e81152202010400d4035810203040ab9035006900ae3ae808100a601140c4817d1f4e01f40aa80c1005600d474b81f701ed014601680111aa22e0c23e8e01196e04cc85c402d80c600b400380a90c8e01d4016c02d1c0200b4021804f00a201e40254051805a0144807808280a3013c09180670a5e0fc412c8749056e3e82016c02d00a201dc0278e3908e901de3238051800e014409c808280a3013c0168051008a043a028c04f0246019c2fc849700ee014402e83f123d6012c016807980f205d40954079814600b2031c283009d0146027810b005900ce144804e805b018c3238123000e317c616802d180e0144630402d809e048c0038c5f0bf230b40168b5f171200ca03bc07d009e001c5f18e390eed01960038be3220e01f2027c04f0c820192027c04f05ca191c0324075800e30b2028cf2f05620142032c04f014e190c030c27d015d013e030804f014e38cc031c007015101860278e39000e190462e40518e8a1f8c3a3880309321b9c2ba819122e63c6a027c0110c82354a024c1bf0ac600f629b86bf04a100e61f883f320060232011c741056e126473f8022806b00ac08b8fed0125008e30082b709321d043ff80b11ffe02cc0288023030e128427b84230c5a00f2019c0530562444a00fc44d1d15003e0bc8305001e030c0e485a8800f03643208033002a04dc029806501b2001c24c8033003e009c0248fc50106027421d805d006a012c05c80390115012603280d901562c3c00d8273010500f62508228807303740c3808e806b056401a4007824600e46e380330292007c2bc849d000e10d427b841b08d2009c24d8563078643643578525025e334a01cc033003e05247488039015600f41398db0807b00f414d8d7e807b05243208de680732ef4019c1230072019c01c813f006600e4003807d009604b480980e4806700cc01c8499007a01241308c310036017402f8159006a049c1218082809304b4130811d01c900f603280398c8e00ca01ac03500c500ce12980071e1e194a00fc28f003e0a0403a8d7c803f00f400f8409148a001c754401f80920184019801f00ee0a040f781df038d00ce1408d03003e00f403b82811b02013c01c815f093202ac0c880e31d0e357c0aa803304a501de1408007197d007e140801f19ce0186322803c8093007c67680390052057c0308281007a001c0558155188233840198643197900ce0628049060a077c80991af019600cc2878468803f007c03a80ec803f00e40af8f83003e01d6323803c803f001c329815f007201dc3a087a500ea00f452280790536007c6d780cf19c1007e094803904a62a540e584cf003e021c07e4079807a291401c805302be35946bd83f11e7101de79f90af1af501d609d803d015606e403a8a4501d6430c26240758276001c04f8cb3030208ea01ec03d027d0196003807c807b001c03e8095007a00e40af8065160e049a032c499009642bc29787491fbe020a01ec03d012901867c180a0807b00f4072800700fa077c09f403d81be0294003807d007200a4029815f093202ac02e916b03221d0c396808f01ba29041438011006646bc809853b09c6044c33580790402183a01cc28f1776190c0fd40319afe191c03340078072001c03a8d48800f001c01e8435006211ec85c806480630184018406580ca3ad43998e091ee2048c03b8de28063048c03280771d6a1ccc70480b7006202b479f8de2815b01dc6bd4031800e00f40918065022e014c0188eb50e6e1cb403c87390ee21ccc704873b100610d40b1857908d2126c0a78187015a073c16b8d7e816f048c032811700a600c403b8eb50e6e1cb403c87390ee21ccc7048163007a001c05b84610176126c0c38e87015a073c24c82d71b1102ee6c18f3f1bd902de003803d01a2014c21a90b9026101de029865d00c901d609180651d6a1ce43b88007007a191c801816300ea35fc6f1811f1bd501d60328eb50e663824003803d0c8e400c03b828700e901de01e8fe900ca01dc8018eb50e6638246f1806500ee00f4003843902a2406a03bc0070c8200f4801800700ca00f421c8eb50e66382415b828f0502406c6c140759aa23cbc698406b8aea085a01ec03d00cb018406880ea807b00f4030c647000d00f675a87331c1200f414081231ffe35fa01ec21900731904003c2810246019c068800700c2034414780c6800f00e475a87331c12001c15b901b012a400c00a40399d6a1ccc7048fff0035001e0a2812301a201d40298147000e00f405d80bf00c202dc77b81630932197407d811b1d0e019401c80e6807b001c091803d0536038201ec007028e034404f80d714863cfa003c1470246034408c87331c12001c08b80db1e7e0182003c145028e04643998e0900ee1cdc3968e0500a601d409180d1006201ec0038061016e03ec8b584550932019401e8f030073061c045400780a600c408c87370e5a01ec0a281470e66382403b8199084a01e4120812301a2389c12280db0072001c8b585b100d63b84870407780ee3cfc05d4119828e034475a8118828f03441478147018f190c06341479d6a1ccc704828f02463dc432180e0828b049c561813e8237)) (q (ReplayFast.packedGroup 6 0x2e00580a90502007a000c0010121001e0088e2f001a16bc221830a800b001c0118004806b001c02d402f800e03ca016d1b1000900ae0038d5e8053001c6c04001800a001c0004027800e35f2012c0071af5007e00380ae803b001c65f401b800e340a00cc0071ac9005e0038d6a802b127c002401380da0012008c007001a16bc6be8e2f000e0a3c616400f800e30b2004c009000a08b401680bc801b001c220800d1de63d1c039400d8c7200140038441080e11e4205800d093e37fc138850d001e00442fb400f800a001c2208479081600346ff8ef320a6003a008c6691d75001e323863f0c86044400280090026001c013801109960f8403691d3094a04144188af304be469407c80fe8027037414580128023006400b8011000e004c00a864300aa038406980d5019214bc13186011be61ffc78d82a52406039200cc2870025004600380030129001e0038647018e004c30880070c8e03d2003c647002218e400380668023005c32380a6800f00143238013013e00740108029002a004432180cd00aa18040ac8006802f0a3c00940118c8e004c321828f000a18fc7fb80108027191c00b80a7021e02a400d80130c7e0062009c0051fee004a00dc005209211740828f5702aa45a4013801500060c0455b80dd01be407404a807d0106012c19f806680270024002911d002a01140094017801602a200ac0050c8e005400b80df008d005e0028647002a07c407280a8802b001400a81af1d6e001400a8ff70035005631f8015002d006e3238018802b001432382df0029005e3238581003618fc00b8019000a002401384a500da2bcc851843b218213e427a80251e3a179c2f1852706ba1a442728043007d005e323863f0c86005c053401b800a006c16082bd057e191c00c80050c86191c01384a500da0854115835120c6044200dc6470c7e019c002864700fe001482c801a803300bc0024017800a017400e8066802b4164017401182860012007cebf0c7a1db2004c09b0009001e0048e92800b0014323803b006e0a0401c40038006001c3208004800f000c003828f0006001401d8036800708d400191a90afa005c0d38019010a00aa001c003001e004411a80af050202a2008c0170952026c240803d003d003e0078083015208d40058000801f0a040074003802e3b4c0d380150af608d42b384f70c92002c00780a900ce006c0148035052602840018010806b1cf42bd8f650a52065a007c235015d000e2bd8f650a6e069c2b3810702b6009c08486251b0e08d425481551f4e000c0208129001e012200cc017034e12a41888202802f009c2bd804d006a006437981a71b0e01348188107002d00660d38d87009a40c47b285370a6a18f400bc0170031013680f863d0c7201260008082808302a4239807c807f0c0c07481e8802f01a40068017034e15ec6c384a9026a00fc0528140807f15ec37b81a902b614240c54019803200342d985ef0b9a040201ac49f1495007e37d81b5003d002e7198011050a3de4005402d878203c2005c00b005a190406e402d8c82120c36a860b0c3a18e401a8099005a085401f402d89520722005c6410015007e1e080bc8017002c303847108d600d406e8b29005a010400f802f80ce01fc00d401f803602bc594808320f2005421480591d8601f402e8117005e120c033809900f61ca439787af0ee2025c13e90cd079e00442738fa9009a007a020c607007f00d483c801509062ca4761806700821e3402e801b0022040c030402d806a01b47b9860716523b0c033809700ba01f404a802d1a16012a005c0350906190406e800b15e610ec86082f309ea173c2ed861d004e0782005c03520f200547618b2909060264685800b007e0106041805d00fa006c09281170ebe1cb40cc400b8c72019c30e86d70082009c31c80670952094429a8083005e0fc402e807d01be012c00d81170cd60304248805908520664395872900161ebc0fb8f868083200402e807d009602540358096807f09ac29a80a501be16b201ac0050c8a38cc01f8034807700ec323803f84fa00e201dce390069001e0038ca28073001c6424037800e2f4a01ac00718f900160038004805b1b9c24a85750ab10086010802d006a001c64280af15fa009c60c803b007e254a01ac007005a0e6c3238004805b00840a58b908057127c0d3857d20f646a41888e8505921b2c2848088804710dc5f74021800e00840118005220e015a011c023050200ac88391fc80570b4400080a701060a6c09c4023850241e432080a8804300845dd86410029008600a829b052a2d7c71c8b82800f018c003401f80920942003c1230062001c00f8c2d000e191c054401f803e00ac0e08023009e1844323802107d2016c090402b804600aa00fc023003e00ae06e828d009d007e323802d003d008e01180350055007e681801f1af500d623e802d021a0ee468e402b8046013c02e8301021d008e0278023220e02bc077804b0312043c7178083035a019401b80ef0096030401680952006006c02f84cd02aa00e401d8261056e02d43a08081001607dc10d82f517e62c22011c02b00463b9c00a402381560704015874d02ea1264016804f000e3b9c04a80df027a14e404182b700460a2473f87a500221d0c022872d006a10a400d8f7301160064038806f0362099a01ac02f0d72) (ReplayFast.packedGroup 3 0x619040004003801600060028003000e00048b4802e800f0a0c00f40038042000c14180050042000c71c8a74800b036462e8283001d000e0018013003e44ac0024003803e0024001847d1066001c32080350dbe3b1c21480168013003c0048641003d00261478026800700740048017003e001c01280030036470475c800e8013005c0148009000e10a400f844d001e470400d800d0c8218f42308027006217e415186e7005614fc00389a100223a04854816f006500460ae848f17c900260038429003e11f429f8015089a18f40148009222a00c2006c44d0059001e00c8007003d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26445 : (runProg 6 (evenMask 217) (s26445,get4 s26445 0) p26445).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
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
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 42, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6097 := (m.poolC false [5, 63] [24] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [58] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6147 := (m.poolC false [6, 45] [58] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 45] [58] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6661 := (m.poolC false [45, 53] [24] 0 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6663 := (m.poolC false [45, 53] [58] 0 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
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
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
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
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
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
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h22 h38 h46 h52 h72 h85 h108 h110 h116 h120 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u86 := (R u22 Z1095 22)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s26445 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3823,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z866 65),Z5135,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R Z1734 u38 38),Z6936,(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R Z166 u8 8),Z4244,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u22 (R u21 Z1098 21) 22),Z6066,(R u22 (R u21 Z1098 21) 22),(R u22 (R u21 Z1098 21) 22)⟩,⟨(R u101 Z1938 101),Z7108,(R u101 Z1938 101),(R u101 Z1938 101)⟩,(R u57 Z2956 57)⟩,⟨⟨(R u27 Z522 27),Z4620,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1345,Z6486,Z1345,Z1345⟩,⟨(R u108 Z2252 108),Z7426,(R u108 Z2252 108),(R u108 Z2252 108)⟩,Z3263⟩,⟨⟨(R Z719 u110 110),(R (R Z4837 u8 8) u72 72),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨Z1510,Z6797,Z1510,Z1510⟩,⟨(R (R Z2485 u110 110) u128 128),(R (R (R Z7677 u46 46) u110 110) u128 128),(R (R Z2485 u110 110) u128 128),(R (R Z2485 u110 110) u128 128)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3868,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z933,Z5190,Z933,Z933⟩,⟨Z1815,Z6957,Z1815,Z1815⟩,Z2819⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z4384,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u22 Z1114 22),(R Z6099 u128 128),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨(R u101 Z1995 101),(R (R Z7158 u46 46) u110 110),(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z596,Z4708,Z596,Z596⟩,⟨(R u91 Z1382 91),Z6560,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2271 108),(R (R Z7477 u46 46) u110 110),(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3331⟩,⟨⟨Z755,(R (R Z4867 u8 8) u72 72),Z755,Z755⟩,⟨(R Z1550 u86 86),Z6839,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R Z2567 u52 52),Z7733,(R Z2567 u52 52),(R Z2567 u52 52)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4004 u8 8) u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z989,Z5956,Z989,Z989⟩,⟨(R u108 Z1855 108),Z6993,(R u108 Z1855 108),(R u108 Z1855 108)⟩,(R u120 (R u116 Z2897 116) 120)⟩,⟨⟨(R u1 Z411 1),Z4468,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1184,Z6258,Z1184,Z1184⟩,⟨(R u57 Z2076 57),Z7233,(R u57 Z2076 57),(R u57 Z2076 57)⟩,(R u121 Z3143 121)⟩,⟨⟨Z634,(R (R Z4762 u8 8) u72 72),Z634,Z634⟩,⟨(R u27 Z1399 27),(R (R Z6662 u46 46) u110 110),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2383,(R (R Z7525 u46 46) u110 110),Z2383,Z2383⟩,Z3384⟩,⟨⟨Z777,(R (R Z4892 u8 8) u72 72),Z777,Z777⟩,⟨(R u91 Z1597 91),(R Z6877 u128 128),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2594,(R Z7775 u128 128),Z2594,Z2594⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4084,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1027,(R (R Z6008 u46 46) u110 110),Z1027,Z1027⟩,⟨(R u101 Z1891 101),(R (R (R Z7026 u46 46) u110 110) u128 128),(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u121 Z2939 121)⟩,⟨⟨Z481,Z4548,Z481,Z481⟩,⟨(R u120 Z1245 120),Z6370,(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨(R u108 Z2158 108),(R (R Z7301 u46 46) u110 110),(R u108 Z2158 108),(R u108 Z2158 108)⟩,(R Z3209 u110 110)⟩,⟨⟨Z679,(R (R Z4787 u8 8) u72 72),Z679,Z679⟩,⟨(R u21 Z1455 21),Z6726,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2427,Z7643,Z2427,Z2427⟩,Z3446⟩,⟨⟨Z813,Z5082,Z813,Z813⟩,⟨Z1649,Z6908,Z1649,Z1649⟩,⟨(R u116 Z2677 116),(R (R Z7834 u46 46) u110 110),(R u116 Z2677 116),(R u116 Z2677 116)⟩,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3835,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u22 Z890 22),Z5158,(R u22 Z890 22),(R u22 Z890 22)⟩,⟨Z1760,Z6941,Z1760,Z1760⟩,(R u101 Z2732 101)⟩,⟨⟨Z182,Z4272,Z182,Z182⟩,⟨(R u22 (R u21 Z1102 21) 22),(R (R Z6078 u46 46) u110 110),(R u22 (R u21 Z1102 21) 22),(R u22 (R u21 Z1102 21) 22)⟩,⟨(R u37 Z1960 37),Z7115,(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u91 Z550 91),Z4644,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1352,(R (R Z6510 u46 46) u110 110),Z1352,Z1352⟩,⟨(R u108 Z2258 108),Z7434,(R u108 Z2258 108),(R u108 Z2258 108)⟩,Z3270⟩,⟨⟨Z726,(R (R Z4842 u8 8) u72 72),Z726,Z726⟩,⟨(R u22 Z1520 22),(R Z6805 u128 128),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u121 Z2529 121),Z7685,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3875,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u27 Z941 27),Z5301,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1822,Z6973,Z1822,Z1822⟩,(R Z2830 u56 56)⟩,⟨⟨(R (R Z297 u72 72) u86 86),Z4404,(R (R Z297 u72 72) u86 86),(R (R Z297 u72 72) u86 86)⟩,⟨(R u21 Z1152 21),(R (R Z6146 u46 46) u110 110),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u101 Z1999 101),Z7164,(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R (R Z3076 u44 44) u52 52)⟩,⟨⟨(R u108 Z604 108),(R (R Z4737 u8 8) u72 72),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u91 Z1387 91),(R (R Z6578 u46 46) u110 110),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2276,(R Z7487 u128 128),Z2276,Z2276⟩,Z3351⟩,⟨⟨Z760,(R (R Z4875 u8 8) u72 72),Z760,Z760⟩,⟨(R u27 Z1559 27),Z6848,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2574,Z7745,Z2574,Z2574⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4020 u8 8) u72 72),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1006,Z5974,Z1006,Z1006⟩,⟨(R u108 Z1859 108),Z6999,(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R (R u120 Z2909 120) u128 128)⟩,⟨⟨(R u65 Z450 65),Z4488,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1196 u85 85),Z6282,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u121 Z2100 121),(R (R Z7251 u46 46) u110 110),(R u121 Z2100 121),(R u121 Z2100 121)⟩,Z3158⟩,⟨⟨Z645,(R (R Z4767 u8 8) u72 72),Z645,Z645⟩,⟨(R u27 Z1403 27),(R (R Z6666 u46 46) u110 110),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2389,Z7536,Z2389,Z2389⟩,Z3390⟩,⟨⟨Z784,Z5020,Z784,Z784⟩,⟨Z1621,Z6887,Z1621,Z1621⟩,⟨(R Z2618 u52 52),(R (R (R Z7786 u46 46) u110 110) u128 128),(R Z2618 u52 52),(R Z2618 u52 52)⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4100,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u116 Z1031 116),Z6036,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u101 Z1895 101),Z7034,(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u121 Z2943 121)⟩,⟨⟨Z495,Z4564,Z495,Z495⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z6380 u46 46) u110 110),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2181,Z7338,Z2181,Z2181⟩,Z3221⟩,⟨⟨Z688,(R (R Z4792 u8 8) u72 72),Z688,Z688⟩,⟨(R Z1494 u85 85),Z6750,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2432,Z7652,Z2432,Z2432⟩,Z3463⟩,⟨⟨Z822,Z5106,Z822,Z822⟩,⟨(R Z1656 u128 128),Z6915,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u120 (R u116 Z2684 116) 120),(R (R (R Z7841 u46 46) u110 110) u128 128),(R u120 (R u116 Z2684 116) 120),(R u120 (R u116 Z2684 116) 120)⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3854,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u22 Z901 22),Z5165,(R u22 Z901 22),(R u22 Z901 22)⟩,⟨Z1765,Z6947,Z1765,Z1765⟩,Z2753⟩,⟨⟨(R Z190 u72 72),Z4288,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u22 Z1106 22),Z6082,(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨(R u37 Z1970 37),(R (R Z7131 u46 46) u110 110),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u121 Z2982 121)⟩,⟨⟨Z560,Z4668,Z560,Z560⟩,⟨Z1356,Z6523,Z1356,Z1356⟩,⟨(R u108 Z2263 108),(R (R Z7447 u46 46) u110 110),(R u108 Z2263 108),(R u108 Z2263 108)⟩,Z3277⟩,⟨⟨Z733,(R (R Z4852 u8 8) u72 72),Z733,Z733⟩,⟨Z1533,(R (R Z6823 u46 46) u110 110),Z1533,Z1533⟩,⟨Z2551,Z7694,Z2551,Z2551⟩,Z3579⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3891,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u27 Z954 27),Z5361,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u116 Z1847 116),Z6979,(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R u120 Z2839 120)⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z4428,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z1158,Z6190,Z1158,Z1158⟩,⟨(R (R Z2033 u8 8) u38 38),(R (R Z7182 u46 46) u110 110),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,Z3105⟩,⟨⟨Z608,(R (R Z4751 u8 8) u72 72),Z608,Z608⟩,⟨(R u91 Z1391 91),Z6592,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u37 Z2294 37),(R (R Z7506 u46 46) u110 110),(R u37 Z2294 37),(R u37 Z2294 37)⟩,Z3359⟩,⟨⟨Z766,(R (R Z4881 u8 8) u72 72),Z766,Z766⟩,⟨(R u91 Z1580 91),(R Z6855 u128 128),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u116 Z2580 116),(R (R Z7757 u46 46) u110 110),(R u116 Z2580 116),(R u116 Z2580 116)⟩,Z3644⟩⟩,⟨⟨⟨Z88,(R (R Z4032 u8 8) u72 72),Z88,Z88⟩,⟨(R Z1014 u52 52),Z5992,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u116 Z1863 116),Z7006,(R u116 Z1863 116),(R u116 Z1863 116)⟩,(R u57 Z2929 57)⟩,⟨⟨Z463,Z4512,Z463,Z463⟩,⟨Z1201,(R (R Z6328 u46 46) u110 110),Z1201,Z1201⟩,⟨Z2126,(R (R Z7280 u46 46) u110 110),Z2126,Z2126⟩,(R Z3181 u46 46)⟩,⟨⟨Z669,(R (R Z4774 u8 8) u72 72),Z669,Z669⟩,⟨(R u91 Z1423 91),Z6714,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2398,(R (R Z7552 u46 46) u110 110),Z2398,Z2398⟩,Z3415⟩,⟨⟨(R Z799 u8 8),Z5066,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1627,Z6892,Z1627,Z1627⟩,⟨(R u116 Z2626 116),(R (R Z7803 u46 46) u110 110),(R u116 Z2626 116),(R u116 Z2626 116)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4144,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u116 Z1035 116),Z6053,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u101 Z1901 101),Z7050,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u57 Z2948 57)⟩,⟨⟨Z504,Z4584,Z504,Z504⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6458,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2195 u44 44),(R (R Z7371 u46 46) u110 110),(R Z2195 u44 44),(R Z2195 u44 44)⟩,Z3234⟩,⟨⟨Z702,(R (R Z4814 u8 8) u72 72),Z702,Z702⟩,⟨Z1500,(R (R Z6773 u46 46) u110 110),Z1500,Z1500⟩,⟨Z2443,Z7658,Z2443,Z2443⟩,Z3472⟩,⟨⟨(R Z827 u72 72),Z5110,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6921,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u120 (R u116 Z2690 116) 120),(R Z7848 u128 128),(R u120 (R u116 Z2690 116) 120),(R u120 (R u116 Z2690 116) 120)⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3861,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z929,Z5177,Z929,Z929⟩,⟨Z1788,Z6951,Z1788,Z1788⟩,(R u120 Z2790 120)⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z4308,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u22 Z1110 22),Z6094,(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨(R u37 Z1974 37),Z7140,(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z577,Z4688,Z577,Z577⟩,⟨(R u91 Z1378 91),(R (R Z6545 u46 46) u110 110),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2267 108),Z7465,(R u108 Z2267 108),(R u108 Z2267 108)⟩,Z3317⟩,⟨⟨Z749,(R (R Z4861 u8 8) u72 72),Z749,Z749⟩,⟨Z1545,Z6829,Z1545,Z1545⟩,⟨(R Z2562 u52 52),(R (R Z7720 u46 46) u110 110),(R Z2562 u52 52),(R Z2562 u52 52)⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z3984 u8 8) u72 72),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u91 Z977 91),Z5778,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1851,(R (R Z6986 u46 46) u110 110),Z1851,Z1851⟩,(R u120 (R u116 Z2886 116) 120)⟩,⟨⟨(R Z348 u72 72),Z4448,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1167,(R (R Z6212 u46 46) u110 110),Z1167,Z1167⟩,⟨(R u120 Z2054 120),Z7210,(R u120 Z2054 120),(R u120 Z2054 120)⟩,Z3129⟩,⟨⟨Z612,(R (R Z4758 u8 8) u72 72),Z612,Z612⟩,⟨(R u27 Z1395 27),Z6620,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u101 Z2317 101),Z7513,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3376⟩,⟨⟨Z772,(R (R Z4886 u8 8) u72 72),Z772,Z772⟩,⟨(R u91 Z1590 91),(R (R Z6869 u46 46) u110 110),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2585,(R (R Z7770 u46 46) u110 110),Z2585,Z2585⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4060,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1021,Z6000,Z1021,Z1021⟩,⟨(R u37 Z1885 37),Z7013,(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u121 Z2933 121)⟩,⟨⟨Z472,Z4528,Z472,Z472⟩,⟨(R u22 Z1212 22),Z6362,(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨(R Z2141 u44 44),Z7290,(R Z2141 u44 44),(R Z2141 u44 44)⟩,(R (R Z3205 u110 110) u128 128)⟩,⟨⟨Z673,(R (R Z4781 u8 8) u72 72),Z673,Z673⟩,⟨(R u91 Z1427 91),Z6721,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2406,Z7558,Z2406,Z2406⟩,Z3437⟩,⟨⟨Z804,Z5074,Z804,Z804⟩,⟨Z1640,(R Z6900 u128 128),Z1640,Z1640⟩,⟨Z2646,Z7809,Z2646,Z2646⟩,Z3721⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4212,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u21 Z1053 21),Z6058,(R u21 Z1053 21),(R u21 Z1053 21)⟩,⟨(R u101 Z1932 101),Z7083,(R u101 Z1932 101),(R u101 Z1932 101)⟩,(R u57 Z2952 57)⟩,⟨⟨Z509,Z4600,Z509,Z509⟩,⟨Z1329,(R (R Z6470 u46 46) u110 110),Z1329,Z1329⟩,⟨(R u108 Z2205 108),(R (R Z7386 u46 46) u110 110),(R u108 Z2205 108),(R u108 Z2205 108)⟩,(R Z3258 u128 128)⟩,⟨⟨Z709,(R (R Z4821 u8 8) u72 72),Z709,Z709⟩,⟨(R u22 Z1505 22),(R (R Z6787 u46 46) u110 110),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u108 Z2466 108),Z7665,(R u108 Z2466 108),(R u108 Z2466 108)⟩,Z3512⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z5128,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6930,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R u37 Z2703 37),Z3792⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3824,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z878 u85 85),Z5137,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R Z1735 u38 38),Z6937,(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R Z167 u8 8),Z4252,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u22 (R u21 Z1099 21) 22),Z6068,(R u22 (R u21 Z1099 21) 22),(R u22 (R u21 Z1099 21) 22)⟩,⟨(R u101 Z1941 101),Z7109,(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R u121 Z2973 121)⟩,⟨⟨(R u27 Z528 27),Z4624,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨Z1347,Z6496,Z1347,Z1347⟩,⟨(R u108 Z2253 108),(R (R Z7428 u46 46) u110 110),(R u108 Z2253 108),(R u108 Z2253 108)⟩,Z3265⟩,⟨⟨(R Z720 u110 110),(R (R Z4839 u8 8) u72 72),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R u22 Z1511 22),(R (R Z6800 u46 46) u110 110),(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨Z2488,Z7679,Z2488,Z2488⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3870,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z934 u86 86),Z5191,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1817,(R Z6958 u128 128),Z1817,Z1817⟩,Z2824⟩,⟨⟨(R (R Z294 u72 72) u86 86),Z4388,(R (R Z294 u72 72) u86 86),(R (R Z294 u72 72) u86 86)⟩,⟨(R u22 Z1115 22),(R Z6100 u128 128),(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨(R u101 Z1996 101),(R (R Z7160 u46 46) u110 110),(R u101 Z1996 101),(R u101 Z1996 101)⟩,Z3052⟩,⟨⟨(R u108 Z598 108),Z4724,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u91 Z1383 91),Z6564,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2273 108),(R (R (R Z7478 u46 46) u110 110) u128 128),(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3337⟩,⟨⟨Z757,(R (R Z4869 u8 8) u72 72),Z757,Z757⟩,⟨(R Z1552 u86 86),(R (R Z6842 u46 46) u110 110),(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨(R u116 Z2568 116),(R (R Z7735 u46 46) u110 110),(R u116 Z2568 116),(R u116 Z2568 116)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4008 u8 8) u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z995,Z5958,Z995,Z995⟩,⟨(R u116 Z1856 116),(R (R Z6995 u46 46) u110 110),(R u116 Z1856 116),(R u116 Z1856 116)⟩,(R u120 (R u116 Z2898 116) 120)⟩,⟨⟨Z429,Z4472,Z429,Z429⟩,⟨Z1193,(R (R Z6270 u46 46) u110 110),Z1193,Z1193⟩,⟨(R u57 Z2080 57),Z7235,(R u57 Z2080 57),(R u57 Z2080 57)⟩,(R u121 Z3144 121)⟩,⟨⟨(R Z640 u5 5),(R (R Z4763 u8 8) u72 72),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u27 Z1400 27),(R (R Z6663 u46 46) u110 110),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2385,Z7528,Z2385,Z2385⟩,Z3385⟩,⟨⟨Z778,(R (R Z4893 u8 8) u72 72),Z778,Z778⟩,⟨(R u91 Z1598 91),Z6881,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2606,(R (R Z7782 u46 46) u110 110),Z2606,Z2606⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4088,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u116 Z1028 116),Z6010,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u101 Z1892 101),Z7028,(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u121 Z2940 121)⟩,⟨⟨Z485,Z4552,Z485,Z485⟩,⟨(R (R Z1248 u72 72) u86 86),(R (R Z6377 u46 46) u110 110),(R (R Z1248 u72 72) u86 86),(R (R Z1248 u72 72) u86 86)⟩,⟨(R u108 Z2159 108),(R (R Z7314 u46 46) u110 110),(R u108 Z2159 108),(R u108 Z2159 108)⟩,(R (R Z3210 u110 110) u128 128)⟩,⟨⟨Z682,(R (R Z4789 u8 8) u72 72),Z682,Z682⟩,⟨Z1470,(R Z6730 u128 128),Z1470,Z1470⟩,⟨Z2429,Z7644,Z2429,Z2429⟩,Z3456⟩,⟨⟨Z815,Z5086,Z815,Z815⟩,⟨Z1653,(R (R Z6911 u46 46) u110 110),Z1653,Z1653⟩,⟨(R u120 (R u116 Z2678 116) 120),(R (R Z7835 u46 46) u110 110),(R u120 (R u116 Z2678 116) 120),(R u120 (R u116 Z2678 116) 120)⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3839,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u22 Z894 22),Z5162,(R u22 Z894 22),(R u22 Z894 22)⟩,⟨Z1761,Z6943,Z1761,Z1761⟩,(R u101 Z2734 101)⟩,⟨⟨Z187,Z4276,Z187,Z187⟩,⟨(R u22 (R u21 Z1103 21) 22),(R (R Z6079 u46 46) u110 110),(R u22 (R u21 Z1103 21) 22),(R u22 (R u21 Z1103 21) 22)⟩,⟨(R u37 Z1961 37),(R (R Z7122 u46 46) u110 110),(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u121 Z2978 121)⟩,⟨⟨(R u91 Z554 91),Z4652,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1353,(R (R Z6511 u46 46) u110 110),Z1353,Z1353⟩,⟨(R u108 Z2259 108),(R (R Z7438 u46 46) u110 110),(R u108 Z2259 108),(R u108 Z2259 108)⟩,Z3271⟩,⟨⟨Z728,(R (R Z4843 u8 8) u72 72),Z728,Z728⟩,⟨Z1527,Z6819,Z1527,Z1527⟩,⟨Z2537,(R Z7686 u128 128),Z2537,Z2537⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3876,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u27 Z945 27),Z5302,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1825,Z6974,Z1825,Z1825⟩,(R Z2831 u56 56)⟩,⟨⟨Z300,Z4412,Z300,Z300⟩,⟨Z1154,(R (R Z6147 u46 46) u110 110),Z1154,Z1154⟩,⟨(R u101 Z2000 101),(R Z7166 u128 128),(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R (R Z3077 u44 44) u52 52)⟩,⟨⟨Z605,(R (R Z4738 u8 8) u72 72),Z605,Z605⟩,⟨(R u91 Z1388 91),(R (R Z6579 u46 46) u110 110),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u37 Z2287 37),Z7502,(R u37 Z2287 37),(R u37 Z2287 37)⟩,Z3352⟩,⟨⟨Z761,(R (R Z4876 u8 8) u72 72),Z761,Z761⟩,⟨(R u27 Z1564 27),(R (R Z6850 u46 46) u110 110),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2577,Z7746,Z2577,Z2577⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4022 u8 8) u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1010,Z5982,Z1010,Z1010⟩,⟨(R u116 Z1860 116),(R Z7000 u128 128),(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R u57 Z2916 57)⟩,⟨⟨Z455,Z4492,Z455,Z455⟩,⟨(R Z1197 u85 85),Z6310,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u121 Z2106 121),(R (R Z7259 u46 46) u110 110),(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z3167⟩,⟨⟨Z665,(R (R Z4768 u8 8) u72 72),Z665,Z665⟩,⟨(R u27 Z1404 27),(R (R (R Z6670 u46 46) u110 110) u128 128),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2392,(R (R Z7540 u46 46) u110 110),Z2392,Z2392⟩,Z3401⟩,⟨⟨Z789,Z5041,Z789,Z789⟩,⟨Z1622,Z6889,Z1622,Z1622⟩,⟨(R Z2619 u52 52),Z7789,(R Z2619 u52 52),(R Z2619 u52 52)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4112,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1032,Z6044,Z1032,Z1032⟩,⟨(R u101 Z1896 101),(R Z7035 u128 128),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u121 Z2945 121)⟩,⟨⟨Z497,Z4568,Z497,Z497⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6390,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2188,(R (R Z7347 u46 46) u110 110),Z2188,Z2188⟩,Z3225⟩,⟨⟨(R Z694 u46 46),(R (R Z4793 u8 8) u72 72),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨(R Z1495 u85 85),Z6755,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2433,(R (R Z7654 u46 46) u110 110),Z2433,Z2433⟩,Z3465⟩,⟨⟨(R Z824 u72 72),Z5107,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R Z1657 u128 128),(R Z6916 u128 128),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u120 (R u116 Z2685 116) 120),(R (R (R Z7842 u46 46) u110 110) u128 128),(R u120 (R u116 Z2685 116) 120),(R u120 (R u116 Z2685 116) 120)⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3858,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z918,Z5169,Z918,Z918⟩,⟨Z1773,Z6948,Z1773,Z1773⟩,(R u22 Z2771 22)⟩,⟨⟨Z191,Z4292,Z191,Z191⟩,⟨(R u22 Z1107 22),Z6090,(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨(R u37 Z1971 37),Z7132,(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z565,Z4672,Z565,Z565⟩,⟨Z1357,Z6534,Z1357,Z1357⟩,⟨(R u108 Z2264 108),Z7450,(R u108 Z2264 108),(R u108 Z2264 108)⟩,Z3280⟩,⟨⟨Z739,(R (R Z4856 u8 8) u72 72),Z739,Z739⟩,⟨Z1538,Z6824,Z1538,Z1538⟩,⟨Z2558,(R (R Z7699 u46 46) u110 110),Z2558,Z2558⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z3975 u8 8) u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u91 Z967 91),Z5615,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1848,Z6980,Z1848,Z1848⟩,(R u120 Z2841 120)⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z4432,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u21 Z1160 21),Z6194,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R Z7196 u46 46) u110 110),(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,(R u57 Z3106 57)⟩,⟨⟨(R u108 Z609 108),(R (R Z4752 u8 8) u72 72),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u91 Z1392 91),(R (R Z6606 u46 46) u110 110),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u37 Z2296 37),Z7507,(R u37 Z2296 37),(R u37 Z2296 37)⟩,Z3372⟩,⟨⟨Z768,(R (R Z4882 u8 8) u72 72),Z768,Z768⟩,⟨(R u91 Z1584 91),(R (R Z6857 u46 46) u110 110),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u116 Z2581 116),(R (R (R Z7758 u46 46) u110 110) u128 128),(R u116 Z2581 116),(R u116 Z2581 116)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4040 u8 8) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1016,Z5993,Z1016,Z1016⟩,⟨(R u116 (R u108 Z1864 108) 116),Z7007,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,(R u121 Z2930 121)⟩,⟨⟨Z466,Z4516,Z466,Z466⟩,⟨(R u22 Z1202 22),Z6337,(R u22 Z1202 22),(R u22 Z1202 22)⟩,⟨Z2137,(R (R Z7281 u46 46) u110 110),Z2137,Z2137⟩,(R Z3183 u46 46)⟩,⟨⟨Z670,(R (R Z4776 u8 8) u72 72),Z670,Z670⟩,⟨(R u91 Z1424 91),Z6717,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2401,(R (R Z7554 u46 46) u110 110),Z2401,Z2401⟩,Z3417⟩,⟨⟨(R Z801 u8 8),Z5067,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1628,(R (R Z6895 u46 46) u110 110),Z1628,Z1628⟩,⟨(R u116 Z2627 116),(R (R Z7805 u46 46) u110 110),(R u116 Z2627 116),(R u116 Z2627 116)⟩,Z3716⟩⟩,⟨⟨⟨Z139,Z4164,Z139,Z139⟩,⟨Z1036,Z6054,Z1036,Z1036⟩,⟨(R u101 Z1902 101),(R (R Z7062 u46 46) u110 110),(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R u57 Z2949 57)⟩,⟨⟨Z506,Z4588,Z506,Z506⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6460,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2197 108),Z7374,(R u108 Z2197 108),(R u108 Z2197 108)⟩,Z3251⟩,⟨⟨Z703,(R (R Z4816 u8 8) u72 72),Z703,Z703⟩,⟨Z1501,Z6779,Z1501,Z1501⟩,⟨Z2444,(R (R Z7661 u46 46) u110 110),Z2444,Z2444⟩,Z3475⟩,⟨⟨(R Z828 u72 72),Z5112,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6924,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R u120 (R u116 Z2691 116) 120),Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3862,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z930 u86 86),Z5180,(R Z930 u86 86),(R Z930 u86 86)⟩,⟨Z1812,(R (R Z6953 u46 46) u110 110),Z1812,Z1812⟩,(R u120 Z2791 120)⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z4312,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u22 Z1111 22),Z6095,(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨(R u101 Z1985 101),Z7142,(R u101 Z1985 101),(R u101 Z1985 101)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z579,Z4692,Z579,Z579⟩,⟨(R u91 Z1379 91),(R (R Z6546 u46 46) u110 110),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2268 108),Z7466,(R u108 Z2268 108),(R u108 Z2268 108)⟩,Z3319⟩,⟨⟨Z752,(R (R Z4862 u8 8) u72 72),Z752,Z752⟩,⟨(R Z1547 u86 86),Z6830,(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R Z2563 u52 52),(R (R Z7721 u46 46) u110 110),(R Z2563 u52 52),(R Z2563 u52 52)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z3988 u8 8) u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u91 Z979 91),Z5787,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u116 (R u108 Z1852 108) 116),Z6989,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,(R u120 Z2889 120)⟩,⟨⟨(R Z349 u72 72),Z4452,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1168,Z6223,Z1168,Z1168⟩,⟨(R Z2059 u72 72),Z7212,(R Z2059 u72 72),(R Z2059 u72 72)⟩,(R u121 Z3132 121)⟩,⟨⟨Z618,(R (R Z4759 u8 8) u72 72),Z618,Z618⟩,⟨(R u27 Z1396 27),(R (R Z6654 u46 46) u110 110),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u101 Z2320 101),(R (R Z7516 u46 46) u110 110),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3378⟩,⟨⟨Z773,(R (R Z4887 u8 8) u72 72),Z773,Z773⟩,⟨(R u91 Z1591 91),(R (R Z6871 u46 46) u110 110),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2586,Z7771,Z2586,Z2586⟩,Z3666⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4068,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u116 Z1022 116),(R (R Z6005 u46 46) u110 110),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R Z7022 u46 46) u110 110),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,(R u121 Z2934 121)⟩,⟨⟨Z475,Z4532,Z475,Z475⟩,⟨Z1232,Z6364,Z1232,Z1232⟩,⟨(R u108 Z2145 108),(R Z7291 u128 128),(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R Z3206 u128 128)⟩,⟨⟨Z674,(R (R Z4782 u8 8) u72 72),Z674,Z674⟩,⟨(R u91 Z1428 91),Z6722,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2407,(R Z7565 u128 128),Z2407,Z2407⟩,Z3441⟩,⟨⟨Z806,Z5076,Z806,Z806⟩,⟨Z1643,Z6903,Z1643,Z1643⟩,⟨(R u120 (R u116 Z2674 116) 120),Z7810,(R u120 (R u116 Z2674 116) 120),(R u120 (R u116 Z2674 116) 120)⟩,Z3722⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4220,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z6060,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u101 Z1934 101),Z7084,(R u101 Z1934 101),(R u101 Z1934 101)⟩,(R u57 Z2953 57)⟩,⟨⟨Z510,Z4604,Z510,Z510⟩,⟨Z1330,(R (R Z6471 u46 46) u110 110),Z1330,Z1330⟩,⟨Z2222,(R (R (R Z7387 u46 46) u110 110) u128 128),Z2222,Z2222⟩,(R Z3259 u128 128)⟩,⟨⟨Z711,(R (R Z4823 u8 8) u72 72),Z711,Z711⟩,⟨Z1507,Z6790,Z1507,Z1507⟩,⟨(R u108 Z2468 108),(R (R Z7673 u46 46) u110 110),(R u108 Z2468 108),(R u108 Z2468 108)⟩,Z3514⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z5129,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6932,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R u37 (R u21 Z2710 21) 37),Z3813⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3830,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z883,Z5155,Z883,Z883⟩,⟨(R Z1737 u38 38),Z6938,(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z176,Z4260,Z176,Z176⟩,⟨(R u22 (R u21 Z1100 21) 22),Z6070,(R u22 (R u21 Z1100 21) 22),(R u22 (R u21 Z1100 21) 22)⟩,⟨Z1958,(R (R Z7112 u46 46) u110 110),Z1958,Z1958⟩,(R u121 Z2975 121)⟩,⟨⟨(R u27 Z531 27),Z4628,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1350,Z6498,Z1350,Z1350⟩,⟨(R u108 Z2255 108),Z7429,(R u108 Z2255 108),(R u108 Z2255 108)⟩,Z3267⟩,⟨⟨(R Z722 u110 110),(R (R Z4840 u8 8) u72 72),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z1516,Z6801,Z1516,Z1516⟩,⟨(R u57 Z2490 57),Z7680,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3873,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z935 u86 86),Z5270,(R Z935 u86 86),(R Z935 u86 86)⟩,⟨Z1818,Z6971,Z1818,Z1818⟩,(R Z2827 u56 56)⟩,⟨⟨(R Z295 u72 72),Z4396,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1148,Z6130,Z1148,Z1148⟩,⟨(R u101 Z1997 101),(R (R Z7161 u46 46) u110 110),(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R (R Z3073 u44 44) u52 52)⟩,⟨⟨(R u108 Z600 108),Z4728,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u91 Z1384 91),Z6572,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2274 108),Z7480,(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3339⟩,⟨⟨Z758,(R (R Z4873 u8 8) u72 72),Z758,Z758⟩,⟨(R u27 Z1554 27),Z6845,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u116 Z2570 116),(R Z7740 u128 128),(R u116 Z2570 116),(R u116 Z2570 116)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4012 u8 8) u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1001,Z5962,Z1001,Z1001⟩,⟨Z1857,Z6996,Z1857,Z1857⟩,(R u120 Z2901 120)⟩,⟨⟨(R u65 Z437 65),Z4476,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1194,(R (R Z6272 u46 46) u110 110),Z1194,Z1194⟩,⟨(R u121 Z2093 121),Z7238,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z3149 121)⟩,⟨⟨(R Z642 u5 5),(R (R Z4765 u8 8) u72 72),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u27 Z1401 27),(R (R Z6664 u46 46) u110 110),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2386,(R (R Z7533 u46 46) u110 110),Z2386,Z2386⟩,Z3386⟩,⟨⟨Z780,(R (R Z4901 u8 8) u72 72),Z780,Z780⟩,⟨Z1606,(R Z6882 u128 128),Z1606,Z1606⟩,⟨Z2613,(R (R Z7784 u46 46) u110 110),Z2613,Z2613⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4095,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1029,Z6018,Z1029,Z1029⟩,⟨(R u101 Z1893 101),Z7029,(R u101 Z1893 101),(R u101 Z1893 101)⟩,(R u121 Z2941 121)⟩,⟨⟨Z488,Z4556,Z488,Z488⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z6378 u46 46) u110 110),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2168 u110 110),Z7335,(R Z2168 u110 110),(R Z2168 u110 110)⟩,Z3211⟩,⟨⟨Z683,(R (R Z4790 u8 8) u72 72),Z683,Z683⟩,⟨Z1476,(R (R Z6742 u46 46) u110 110),Z1476,Z1476⟩,⟨Z2430,(R (R Z7646 u46 46) u110 110),Z2430,Z2430⟩,Z3460⟩,⟨⟨Z816,Z5103,Z816,Z816⟩,⟨(R Z1654 u128 128),Z6912,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u120 (R u116 Z2679 116) 120),(R (R (R Z7836 u46 46) u110 110) u128 128),(R u120 (R u116 Z2679 116) 120),(R u120 (R u116 Z2679 116) 120)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3840,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u22 Z896 22),Z5163,(R u22 Z896 22),(R u22 Z896 22)⟩,⟨Z1762,Z6944,Z1762,Z1762⟩,(R u101 Z2738 101)⟩,⟨⟨(R Z188 u72 72),Z4280,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u22 (R u21 Z1104 21) 22),(R (R Z6080 u46 46) u110 110),(R u22 (R u21 Z1104 21) 22),(R u22 (R u21 Z1104 21) 22)⟩,⟨(R u37 Z1962 37),Z7125,(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u91 Z555 91),Z4656,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1354,(R (R Z6512 u46 46) u110 110),Z1354,Z1354⟩,⟨(R u108 Z2261 108),Z7439,(R u108 Z2261 108),(R u108 Z2261 108)⟩,Z3274⟩,⟨⟨Z729,(R (R Z4846 u8 8) u72 72),Z729,Z729⟩,⟨Z1529,Z6820,Z1529,Z1529⟩,⟨Z2541,Z7688,Z2541,Z2541⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3881,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u27 Z947 27),Z5355,(R u27 Z947 27),(R u27 Z947 27)⟩,⟨Z1831,(R (R Z6976 u46 46) u110 110),Z1831,Z1831⟩,Z2832⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z4416,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨Z1156,Z6162,Z1156,Z1156⟩,⟨Z2011,Z7170,Z2011,Z2011⟩,(R u116 (R u108 Z3092 108) 116)⟩,⟨⟨(R u108 Z606 108),(R (R Z4739 u8 8) u72 72),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u91 Z1389 91),(R (R Z6580 u46 46) u110 110),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u37 Z2290 37),Z7503,(R u37 Z2290 37),(R u37 Z2290 37)⟩,Z3353⟩,⟨⟨Z764,(R (R Z4877 u8 8) u72 72),Z764,Z764⟩,⟨(R u27 Z1565 27),Z6851,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u116 Z2578 116),(R (R Z7754 u46 46) u110 110),(R u116 Z2578 116),(R u116 Z2578 116)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4024 u8 8) u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1011 u52 52),Z5986,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u116 (R u108 Z1861 108) 116),(R (R Z7003 u46 46) u110 110),(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,(R u57 Z2924 57)⟩,⟨⟨Z459,Z4504,Z459,Z459⟩,⟨(R Z1198 u85 85),Z6312,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2112,(R (R Z7266 u46 46) u110 110),Z2112,Z2112⟩,Z3173⟩,⟨⟨Z666,(R (R Z4771 u8 8) u72 72),Z666,Z666⟩,⟨(R u91 Z1421 91),(R (R (R Z6672 u46 46) u110 110) u128 128),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2394,Z7543,Z2394,Z2394⟩,Z3412⟩,⟨⟨Z790,Z5059,Z790,Z790⟩,⟨Z1625,Z6890,Z1625,Z1625⟩,⟨(R u116 Z2621 116),Z7794,(R u116 Z2621 116),(R u116 Z2621 116)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4116,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u116 Z1033 116),Z6046,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u101 Z1898 101),(R Z7036 u128 128),(R u101 Z1898 101),(R u101 Z1898 101)⟩,Z2946⟩,⟨⟨Z499,Z4572,Z499,Z499⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6454,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2193 u44 44),(R (R Z7356 u46 46) u110 110),(R Z2193 u44 44),(R Z2193 u44 44)⟩,Z3226⟩,⟨⟨Z699,(R (R Z4797 u8 8) u72 72),Z699,Z699⟩,⟨Z1496,(R (R Z6758 u46 46) u110 110),Z1496,Z1496⟩,⟨Z2434,Z7655,Z2434,Z2434⟩,Z3469⟩,⟨⟨(R Z825 u72 72),Z5108,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R Z1658 u128 128),Z6918,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u120 (R u116 Z2686 116) 120),Z7846,(R u120 (R u116 Z2686 116) 120),(R u120 (R u116 Z2686 116) 120)⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3859,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z923,Z5171,Z923,Z923⟩,⟨Z1786,Z6949,Z1786,Z1786⟩,(R (R Z2774 u38 38) u56 56)⟩,⟨⟨(R Z192 u72 72),Z4296,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u22 Z1108 22),Z6092,(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨(R u37 Z1972 37),Z7135,(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z570,Z4676,Z570,Z570⟩,⟨(R u27 Z1364 27),Z6536,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u108 Z2265 108),(R (R Z7455 u46 46) u110 110),(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z3283⟩,⟨⟨Z742,(R (R Z4857 u8 8) u72 72),Z742,Z742⟩,⟨Z1539,Z6826,Z1539,Z1539⟩,⟨Z2560,(R (R Z7706 u46 46) u110 110),Z2560,Z2560⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z3976 u8 8) u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u91 Z971 91),Z5641,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u108 Z1849 108),Z6982,(R u108 Z1849 108),(R u108 Z1849 108)⟩,Z2850⟩,⟨⟨(R Z326 u5 5),Z4436,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u21 Z1162 21),Z6198,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z7205,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,(R u57 Z3112 57)⟩,⟨⟨(R u108 Z610 108),(R (R Z4754 u8 8) u72 72),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u91 Z1393 91),(R (R Z6608 u46 46) u110 110),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u101 Z2313 101),Z7509,(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3373⟩,⟨⟨Z770,(R (R Z4883 u8 8) u72 72),Z770,Z770⟩,⟨(R u91 Z1585 91),Z6860,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u116 Z2582 116),(R Z7762 u128 128),(R u116 Z2582 116),(R u116 Z2582 116)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4044 u8 8) u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1018,Z5994,Z1018,Z1018⟩,⟨(R u37 Z1879 37),(R Z7008 u128 128),(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u121 Z2931 121)⟩,⟨⟨Z469,Z4520,Z469,Z469⟩,⟨(R u22 Z1203 22),Z6339,(R u22 Z1203 22),(R u22 Z1203 22)⟩,⟨(R (R Z2138 u44 44) u46 46),(R (R (R Z7282 u46 46) u110 110) u128 128),(R (R Z2138 u44 44) u46 46),(R (R Z2138 u44 44) u46 46)⟩,Z3193⟩,⟨⟨Z671,(R (R Z4777 u8 8) u72 72),Z671,Z671⟩,⟨(R u91 Z1425 91),Z6719,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2403,(R (R Z7555 u46 46) u110 110),Z2403,Z2403⟩,Z3432⟩,⟨⟨(R Z802 u8 8),Z5070,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1634,Z6896,Z1634,Z1634⟩,⟨(R u116 Z2630 116),(R (R Z7806 u46 46) u110 110),(R u116 Z2630 116),(R u116 Z2630 116)⟩,Z3718⟩⟩,⟨⟨⟨Z141,Z4188,Z141,Z141⟩,⟨(R u22 (R u21 Z1043 21) 22),Z6055,(R u22 (R u21 Z1043 21) 22),(R u22 (R u21 Z1043 21) 22)⟩,⟨(R u101 Z1903 101),(R (R Z7076 u46 46) u110 110),(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R u57 Z2950 57)⟩,⟨⟨Z507,Z4592,Z507,Z507⟩,⟨Z1307,Z6462,Z1307,Z1307⟩,⟨(R u108 Z2198 108),(R (R Z7383 u46 46) u110 110),(R u108 Z2198 108),(R u108 Z2198 108)⟩,Z3252⟩,⟨⟨Z705,(R (R Z4819 u8 8) u72 72),Z705,Z705⟩,⟨(R u22 Z1502 22),Z6781,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨Z2445,Z7662,Z2445,Z2445⟩,Z3508⟩,⟨⟨(R Z829 u72 72),Z5113,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z6926 u46 46) u110 110),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,(R u120 (R u116 Z2692 116) 120),Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3864,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z931 u86 86),Z5181,(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z1813,Z6954,Z1813,Z1813⟩,(R Z2804 u86 86)⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z4372,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u22 Z1112 22),(R Z6097 u128 128),(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨(R u101 Z1986 101),(R (R Z7146 u46 46) u110 110),(R u101 Z1986 101),(R u101 Z1986 101)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z582,Z4700,Z582,Z582⟩,⟨(R u91 Z1380 91),(R (R Z6547 u46 46) u110 110),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2269 108),(R (R Z7474 u46 46) u110 110),(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3321⟩,⟨⟨Z753,(R (R Z4865 u8 8) u72 72),Z753,Z753⟩,⟨(R Z1548 u86 86),(R (R Z6833 u46 46) u110 110),(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨(R Z2564 u52 52),(R (R (R Z7722 u46 46) u110 110) u128 128),(R Z2564 u52 52),(R Z2564 u52 52)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z3996 u8 8) u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u91 Z980 91),Z5829,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u108 Z1853 108),Z6990,(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R u120 (R u116 Z2891 116) 120)⟩,⟨⟨(R Z350 u72 72),Z4460,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨Z1180,Z6238,Z1180,Z1180⟩,⟨(R u57 Z2067 57),Z7228,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u121 Z3138 121)⟩,⟨⟨Z621,(R (R Z4760 u8 8) u72 72),Z621,Z621⟩,⟨(R u27 Z1397 27),(R (R Z6656 u46 46) u110 110),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u101 Z2322 101),Z7519,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3380⟩,⟨⟨Z774,(R (R Z4888 u8 8) u72 72),Z774,Z774⟩,⟨(R u91 Z1592 91),(R (R Z6872 u46 46) u110 110),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2587,Z7773,Z2587,Z2587⟩,Z3668⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4072,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u116 Z1025 116),(R (R Z6006 u46 46) u110 110),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u101 Z1889 101),(R (R Z7024 u46 46) u110 110),(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u121 Z2935 121)⟩,⟨⟨Z478,Z4536,Z478,Z478⟩,⟨(R u120 Z1234 120),Z6366,(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨(R u108 Z2147 108),Z7297,(R u108 Z2147 108),(R u108 Z2147 108)⟩,(R (R Z3207 u110 110) u128 128)⟩,⟨⟨Z676,(R (R Z4783 u8 8) u72 72),Z676,Z676⟩,⟨Z1446,Z6723,Z1446,Z1446⟩,⟨Z2414,Z7633,Z2414,Z2414⟩,Z3443⟩,⟨⟨Z809,Z5079,Z809,Z809⟩,⟨Z1644,Z6905,Z1644,Z1644⟩,⟨(R u116 Z2675 116),Z7815,(R u116 Z2675 116),(R u116 Z2675 116)⟩,Z3724⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4228,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u22 (R u21 Z1096 21) 22),Z6062,(R u22 (R u21 Z1096 21) 22),(R u22 (R u21 Z1096 21) 22)⟩,⟨(R u101 Z1935 101),(R (R Z7089 u46 46) u110 110),(R u101 Z1935 101),(R u101 Z1935 101)⟩,(R u57 Z2954 57)⟩,⟨⟨Z511,Z4612,Z511,Z511⟩,⟨Z1331,(R (R Z6472 u46 46) u110 110),Z1331,Z1331⟩,⟨(R u108 Z2250 108),(R (R Z7405 u46 46) u110 110),(R u108 Z2250 108),(R u108 Z2250 108)⟩,(R Z3260 u128 128)⟩,⟨⟨Z714,(R (R Z4826 u8 8) u72 72),Z714,Z714⟩,⟨(R u22 Z1508 22),Z6794,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨Z2470,(R (R Z7675 u46 46) u110 110),Z2470,Z2470⟩,Z3515⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z5131,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1712,Z6934,Z1712,Z1712⟩,(R u37 Z2712 37),Z3816⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3833,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z887,Z5156,Z887,Z887⟩,⟨Z1759,(R (R Z6940 u46 46) u110 110),Z1759,Z1759⟩,(R u101 Z2729 101)⟩,⟨⟨Z181,Z4264,Z181,Z181⟩,⟨(R u22 (R u21 Z1101 21) 22),(R (R Z6077 u46 46) u110 110),(R u22 (R u21 Z1101 21) 22),(R u22 (R u21 Z1101 21) 22)⟩,⟨(R u37 Z1959 37),Z7113,(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u121 Z2976 121)⟩,⟨⟨(R u91 Z544 91),Z4640,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1351,(R (R Z6509 u46 46) u110 110),Z1351,Z1351⟩,⟨(R u108 Z2256 108),Z7431,(R u108 Z2256 108),(R u108 Z2256 108)⟩,Z3268⟩,⟨⟨Z724,(R (R Z4841 u8 8) u72 72),Z724,Z724⟩,⟨(R u22 Z1518 22),Z6803,(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u121 Z2523 121),(R Z7681 u128 128),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3570⟩⟩,⟨⟨⟨Z35,Z3874,Z35,Z35⟩,⟨Z936,Z5300,Z936,Z936⟩,⟨Z1819,Z6972,Z1819,Z1819⟩,(R Z2829 u56 56)⟩,⟨⟨(R (R Z296 u72 72) u86 86),Z4400,(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,⟨(R u21 Z1151 21),(R (R Z6145 u46 46) u110 110),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u101 Z1998 101),(R (R (R Z7162 u46 46) u110 110) u128 128),(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R Z3074 u52 52)⟩,⟨⟨Z602,Z4732,Z602,Z602⟩,⟨(R u91 Z1385 91),(R (R Z6577 u46 46) u110 110),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2275 108),Z7486,(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3341⟩,⟨⟨Z759,(R (R Z4874 u8 8) u72 72),Z759,Z759⟩,⟨(R u27 Z1558 27),(R Z6847 u128 128),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u116 Z2571 116),(R (R Z7742 u46 46) u110 110),(R u116 Z2571 116),(R u116 Z2571 116)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4016 u8 8) u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1003,Z5966,Z1003,Z1003⟩,⟨(R u116 (R u108 Z1858 108) 116),Z6998,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,(R u120 (R u116 Z2904 116) 120)⟩,⟨⟨(R u65 Z441 65),Z4480,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1195 u85 85),Z6276,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u121 Z2096 121),(R (R Z7242 u46 46) u110 110),(R u121 Z2096 121),(R u121 Z2096 121)⟩,Z3155⟩,⟨⟨(R Z643 u5 5),(R (R Z4766 u8 8) u72 72),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u27 Z1402 27),(R (R Z6665 u46 46) u110 110),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2388,Z7534,Z2388,Z2388⟩,Z3388⟩,⟨⟨Z781,(R (R Z4902 u8 8) u72 72),Z781,Z781⟩,⟨Z1620,Z6886,Z1620,Z1620⟩,⟨(R Z2616 u52 52),(R (R Z7785 u46 46) u110 110),(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3692⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4096,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u116 Z1030 116),Z6022,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u101 Z1894 101),(R Z7030 u128 128),(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u121 Z2942 121)⟩,⟨⟨Z492,Z4560,Z492,Z492⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z6379 u46 46) u110 110),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2170,(R (R Z7337 u46 46) u110 110),Z2170,Z2170⟩,Z3219⟩,⟨⟨Z685,(R (R Z4791 u8 8) u72 72),Z685,Z685⟩,⟨Z1483,Z6743,Z1483,Z1483⟩,⟨Z2431,Z7650,Z2431,Z2431⟩,Z3462⟩,⟨⟨Z819,Z5105,Z819,Z819⟩,⟨(R Z1655 u128 128),Z6914,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u120 (R u116 Z2680 116) 120),(R (R Z7840 u46 46) u110 110),(R u120 (R u116 Z2680 116) 120),(R u120 (R u116 Z2680 116) 120)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3841,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z898,Z5164,Z898,Z898⟩,⟨Z1763,(R Z6945 u128 128),Z1763,Z1763⟩,(R u101 Z2740 101)⟩,⟨⟨(R Z189 u72 72),Z4284,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u22 (R u21 Z1105 21) 22),Z6081,(R u22 (R u21 Z1105 21) 22),(R u22 (R u21 Z1105 21) 22)⟩,⟨(R u37 Z1969 37),Z7128,(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u91 Z557 91),Z4664,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1355,Z6521,Z1355,Z1355⟩,⟨(R u108 Z2262 108),Z7441,(R u108 Z2262 108),(R u108 Z2262 108)⟩,Z3276⟩,⟨⟨Z732,(R (R Z4847 u8 8) u72 72),Z732,Z732⟩,⟨Z1530,Z6821,Z1530,Z1530⟩,⟨Z2547,(R (R Z7691 u46 46) u110 110),Z2547,Z2547⟩,Z3578⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3882,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u27 Z953 27),Z5356,(R u27 Z953 27),(R u27 Z953 27)⟩,⟨(R u108 Z1846 108),Z6977,(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R u120 Z2837 120)⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z4420,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨Z1157,Z6178,Z1157,Z1157⟩,⟨(R (R Z2032 u38 38) u56 56),(R Z7171 u128 128),(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,(R u116 (R u108 Z3098 108) 116)⟩,⟨⟨(R u108 Z607 108),(R (R Z4744 u8 8) u72 72),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u91 Z1390 91),Z6590,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u37 Z2291 37),Z7504,(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3355⟩,⟨⟨Z765,(R (R Z4880 u8 8) u72 72),Z765,Z765⟩,⟨(R u27 Z1570 27),Z6853,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u116 Z2579 116),(R (R Z7756 u46 46) u110 110),(R u116 Z2579 116),(R u116 Z2579 116)⟩,Z3642⟩⟩,⟨⟨⟨Z87,(R (R Z4028 u8 8) u72 72),Z87,Z87⟩,⟨(R Z1013 u52 52),Z5990,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u108 Z1862 108),Z7004,(R u108 Z1862 108),(R u108 Z1862 108)⟩,(R u57 Z2926 57)⟩,⟨⟨Z460,Z4508,Z460,Z460⟩,⟨(R Z1200 u85 85),(R (R Z6326 u46 46) u110 110),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2117,(R (R Z7278 u46 46) u110 110),Z2117,Z2117⟩,Z3180⟩,⟨⟨Z668,(R (R Z4772 u8 8) u72 72),Z668,Z668⟩,⟨(R u91 Z1422 91),(R Z6688 u128 128),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2395,Z7544,Z2395,Z2395⟩,Z3413⟩,⟨⟨(R Z798 u8 8),Z5065,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1626,Z6891,Z1626,Z1626⟩,⟨(R u116 Z2623 116),(R Z7795 u128 128),(R u116 Z2623 116),(R u116 Z2623 116)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4120,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u116 Z1034 116),Z6048,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u101 Z1899 101),(R (R Z7047 u46 46) u110 110),(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u57 Z2947 57)⟩,⟨⟨Z501,Z4580,Z501,Z501⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6456,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2194 u44 44),(R (R Z7364 u46 46) u110 110),(R Z2194 u44 44),(R Z2194 u44 44)⟩,Z3231⟩,⟨⟨Z700,(R (R Z4813 u8 8) u72 72),Z700,Z700⟩,⟨(R Z1499 u85 85),Z6767,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2435,Z7657,Z2435,Z2435⟩,Z3470⟩,⟨⟨Z826,Z5109,Z826,Z826⟩,⟨Z1659,Z6920,Z1659,Z1659⟩,⟨(R u116 Z2688 116),(R Z7847 u128 128),(R u116 Z2688 116),(R u116 Z2688 116)⟩,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3860,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z924,Z5175,Z924,Z924⟩,⟨Z1787,Z6950,Z1787,Z1787⟩,(R u120 Z2780 120)⟩,⟨⟨(R Z193 u72 72),Z4304,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u22 Z1109 22),Z6093,(R u22 Z1109 22),(R u22 Z1109 22)⟩,⟨(R u37 Z1973 37),(R (R Z7139 u46 46) u110 110),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z576,Z4684,Z576,Z576⟩,⟨(R u27 Z1377 27),Z6538,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2266 108),(R (R Z7462 u46 46) u110 110),(R u108 Z2266 108),(R u108 Z2266 108)⟩,(R Z3289 u56 56)⟩,⟨⟨Z747,(R (R Z4858 u8 8) u72 72),Z747,Z747⟩,⟨Z1542,Z6827,Z1542,Z1542⟩,⟨Z2561,(R (R Z7718 u46 46) u110 110),Z2561,Z2561⟩,Z3593⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z3980 u8 8) u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u91 Z973 91),Z5710,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u116 Z1850 116),Z6983,(R u116 Z1850 116),(R u116 Z1850 116)⟩,Z2858⟩,⟨⟨(R Z347 u72 72),Z4444,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u21 Z1164 21),(R (R Z6210 u46 46) u110 110),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R Z7209 u46 46) u110 110),(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,(R u57 Z3117 57)⟩,⟨⟨(R u108 Z611 108),(R (R Z4756 u8 8) u72 72),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1394,Z6618,Z1394,Z1394⟩,⟨(R u101 Z2316 101),Z7512,(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3375⟩,⟨⟨Z771,(R (R Z4884 u8 8) u72 72),Z771,Z771⟩,⟨(R u91 Z1586 91),(R Z6862 u128 128),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u116 Z2583 116),Z7766,(R u116 Z2583 116),(R u116 Z2583 116)⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4048 u8 8) u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u116 Z1019 116),Z5996,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u37 Z1882 37),(R (R Z7010 u46 46) u110 110),(R u37 Z1882 37),(R u37 Z1882 37)⟩,(R u121 Z2932 121)⟩,⟨⟨Z471,Z4524,Z471,Z471⟩,⟨Z1206,Z6354,Z1206,Z1206⟩,⟨(R (R Z2140 u44 44) u46 46),Z7284,(R (R Z2140 u44 44) u46 46),(R (R Z2140 u44 44) u46 46)⟩,Z3202⟩,⟨⟨Z672,(R (R Z4778 u8 8) u72 72),Z672,Z672⟩,⟨(R u91 Z1426 91),Z6720,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2404,(R (R (R Z7556 u46 46) u110 110) u128 128),Z2404,Z2404⟩,Z3434⟩,⟨⟨(R Z803 u8 8),Z5072,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1635,Z6899,Z1635,Z1635⟩,⟨Z2639,(R (R (R Z7807 u46 46) u110 110) u128 128),Z2639,Z2639⟩,Z3719⟩⟩,⟨⟨⟨Z161,Z4192,Z161,Z161⟩,⟨(R u22 (R u21 Z1044 21) 22),Z6056,(R u22 (R u21 Z1044 21) 22),(R u22 (R u21 Z1044 21) 22)⟩,⟨(R u101 Z1904 101),Z7079,(R u101 Z1904 101),(R u101 Z1904 101)⟩,(R u57 Z2951 57)⟩,⟨⟨Z508,Z4596,Z508,Z508⟩,⟨Z1324,(R (R Z6469 u46 46) u110 110),Z1324,Z1324⟩,⟨(R u108 Z2201 108),(R (R Z7385 u46 46) u110 110),(R u108 Z2201 108),(R u108 Z2201 108)⟩,Z3257⟩,⟨⟨Z708,(R (R Z4820 u8 8) u72 72),Z708,Z708⟩,⟨Z1504,Z6784,Z1504,Z1504⟩,⟨Z2455,Z7664,Z2455,Z2455⟩,Z3509⟩,⟨⟨Z830,Z5114,Z830,Z830⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6929,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R u116 Z2697 116),Z3791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3866,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z932 u86 86),Z5182,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1814,Z6956,Z1814,Z1814⟩,Z2806⟩,⟨⟨Z247,Z4380,Z247,Z247⟩,⟨(R u22 Z1113 22),(R Z6098 u128 128),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨(R u101 Z1988 101),Z7149,(R u101 Z1988 101),(R u101 Z1988 101)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R Z588 u44 44),Z4704,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u91 Z1381 91),(R (R Z6548 u46 46) u110 110),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2270 108),(R (R Z7476 u46 46) u110 110),(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3327⟩,⟨⟨Z754,(R (R Z4866 u8 8) u72 72),Z754,Z754⟩,⟨Z1549,Z6836,Z1549,Z1549⟩,⟨(R Z2565 u52 52),Z7730,(R Z2565 u52 52),(R Z2565 u52 52)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4000 u8 8) u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z985,Z5954,Z985,Z985⟩,⟨(R u116 Z1854 116),Z6992,(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R u120 (R u116 Z2892 116) 120)⟩,⟨⟨Z352,Z4464,Z352,Z352⟩,⟨Z1182,Z6254,Z1182,Z1182⟩,⟨(R u57 Z2070 57),(R (R Z7232 u46 46) u110 110),(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R u121 Z3142 121)⟩,⟨⟨Z625,(R (R Z4761 u8 8) u72 72),Z625,Z625⟩,⟨(R u27 Z1398 27),(R (R Z6661 u46 46) u110 110),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2382,Z7523,Z2382,Z2382⟩,Z3382⟩,⟨⟨Z775,(R (R Z4891 u8 8) u72 72),Z775,Z775⟩,⟨(R u91 Z1596 91),(R (R (R Z6873 u46 46) u110 110) u128 128),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2592,Z7774,Z2592,Z2592⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4080,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1026,(R (R Z6007 u46 46) u110 110),Z1026,Z1026⟩,⟨(R u101 Z1890 101),(R (R Z7025 u46 46) u110 110),(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u121 Z2936 121)⟩,⟨⟨Z480,Z4544,Z480,Z480⟩,⟨(R u120 Z1236 120),Z6368,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R u108 Z2157 108),Z7299,(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R (R Z3208 u110 110) u128 128)⟩,⟨⟨Z677,(R (R Z4785 u8 8) u72 72),Z677,Z677⟩,⟨Z1447,(R (R Z6725 u46 46) u110 110),Z1447,Z1447⟩,⟨Z2418,(R (R Z7637 u46 46) u110 110),Z2418,Z2418⟩,Z3445⟩,⟨⟨Z810,Z5081,Z810,Z810⟩,⟨Z1646,Z6907,Z1646,Z1646⟩,⟨(R u116 Z2676 116),(R Z7816 u128 128),(R u116 Z2676 116),(R u116 Z2676 116)⟩,Z3750⟩⟩,⟨⟨⟨Z165,Z4232,Z165,Z165⟩,⟨(R u22 (R u21 Z1097 21) 22),Z6064,(R u22 (R u21 Z1097 21) 22),(R u22 (R u21 Z1097 21) 22)⟩,⟨(R u101 Z1937 101),Z7090,(R u101 Z1937 101),(R u101 Z1937 101)⟩,(R u57 Z2955 57)⟩,⟨⟨(R u27 Z518 27),Z4616,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1344,Z6482,Z1344,Z1344⟩,⟨(R u108 Z2251 108),Z7408,(R u108 Z2251 108),(R u108 Z2251 108)⟩,(R Z3262 u128 128)⟩,⟨⟨Z718,(R (R Z4828 u8 8) u72 72),Z718,Z718⟩,⟨(R u22 Z1509 22),Z6795,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u108 Z2479 108),(R (R Z7676 u46 46) u110 110),(R u108 Z2479 108),(R u108 Z2479 108)⟩,Z3519⟩,⟨⟨(R u65 Z859 65),Z5132,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1726,Z6935,Z1726,Z1726⟩,(R u37 Z2714 37),Z3820⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26445 ok26445)
