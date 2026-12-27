import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s18390 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1071955128611618852) (lf 57349) (lf 57349)) (node (lf 62125695672361) (lf 96767358402586) (lf 62125695672361) (lf 62125695672361)) (lf 139104127590605) (lf 1144046259834699888)) (node (node (lf 221195) (lf 666607520231620616) (lf 221195) (lf 221195)) (node (lf 12953542813) (lf 90166262464548) (lf 12953542813) (lf 12953542813)) (lf 16443547861) (lf 136354877866086)) (node (node (lf 32437673631771) (lf 76972122439692) (lf 32437673631771) (lf 32437673631771)) (lf 1794187) (lf 3162383) (lf 1117018065336205412)) (node (node (lf 8412526040113757855876) (lf 78073916080142) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 1567320846287716380) (lf 3211631) (lf 738668407637180430))) (node (node (node (lf 1335443) (lf 135801497944112) (lf 1335443) (lf 1335443)) (node (lf 1080961229026328744) (lf 84670986043418) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 9372026984762366017742) (lf 92369580261406)) (node (node (lf 9961593097067773902854) (lf 738665114269679624) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 864793395117523100) (lf 1048646) (lf 864793395117523100) (lf 864793395117523100)) (lf 17114816731) (lf 8855473069064303984668)) (node (node (lf 51129237069845) (lf 792710506539778060) (lf 51129237069845) (lf 51129237069845)) (lf 1679561) (lf 3178801) (lf 9150666050922397696102)) (node (node (lf 3825606697) (lf 738671705165398036) (lf 3825606697) (lf 3825606697)) (lf 1099008066820260004) (lf 13087604776) (lf 1112485874916261908))) (node (node (node (lf 10000343173) (lf 130853897093214) (lf 10000343173) (lf 10000343173)) (node (lf 16443154581) (lf 1048608) (lf 16443154581) (lf 16443154581)) (lf 8657969201) (lf 131952938975276)) (node (node (lf 46732801155093) (lf 1071931485487595528) (lf 46732801155093) (lf 46732801155093)) (node (lf 1581121) (lf 1062946276331192368) (lf 1581121) (lf 1581121)) (lf 70927023841401) (lf 8486529186987256873000)) (node (node (lf 52228882915343) (lf 1071933685718958092) (lf 52228882915343) (lf 52228882915343)) (lf 12544308438262509879316) (lf 3162439) (lf 806241099449761800)) (node (node (lf 59926672416781) (lf 9932685332) (lf 59926672416781) (lf 59926672416781)) (lf 7584145449) (lf 1080971123422527516) (lf 10335182874))) (node (node (node (lf 10134610055) (lf 6493893499862860808200) (lf 10134610055) (lf 10134610055)) (node (lf 2023575) (lf 8590704672) (lf 2023575) (lf 2023575)) (lf 2056403) (lf 138551351017536)) (node (node (lf 14429642899) (lf 666609716973174796) (lf 14429642899) (lf 14429642899)) (node (lf 1646729) (lf 130850474541148) (lf 1646729) (lf 1646729)) (lf 3252619) (lf 1026930677881012270)) (node (node (lf 55528357437477) (lf 90169483231246) (lf 55528357437477) (lf 55528357437477)) (lf 2039961) (lf 3293533) (lf 98415686500364)) (node (node (lf 11142112670088899641358) (lf 1062930883168403476) (lf 11142112670088899641358) (lf 11142112670088899641358)) (lf 1126030764565946594) (lf 116561655914580) (lf 16576643104)))) (node (node (node (node (lf 9518673074317735018500) (lf 16577331248) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 11216124835161333678124) (lf 129752707727386) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 8855504637150434525356) (lf 13423018008)) (node (node (lf 1155085) (lf 693629115579973640) (lf 1155085) (lf 1155085)) (node (lf 12550774941) (lf 1071946878650400804) (lf 12550774941) (lf 12550774941)) (lf 1040503) (lf 139654083887216)) (node (node (lf 120407194837147) (lf 6493992581253686394892) (lf 120407194837147) (lf 120407194837147)) (lf 15906480269) (lf 3326223) (lf 1117024662405972080)) (node (node (lf 11342766215) (lf 1062927585975828494) (lf 11342766215) (lf 11342766215)) (lf 15504023779) (lf 3391859) (lf 9530433550))) (node (node (node (lf 1089541) (lf 7986708550) (lf 1089541) (lf 1089541)) (node (lf 434227) (lf 90164651393056) (lf 434227) (lf 434227)) (lf 9372026984762097385646) (lf 131951999451166)) (node (node (lf 927828394254614662) (lf 9127575560) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1135012671294636188) (lf 1048668) (lf 1135012671294636188) (lf 1135012671294636188)) (lf 2072701) (lf 1117002669354844190)) (node (node (lf 51129505521677) (lf 76972122750988) (lf 51129505521677) (lf 51129505521677)) (lf 131955221430472) (lf 3506485) (lf 9372063014101892137072)) (node (node (lf 97318121824393) (lf 81370034733076) (lf 97318121824393) (lf 97318121824393)) (lf 134156258156708) (lf 1638595) (lf 81370034888724))) (node (node (node (lf 11074183301) (lf 129750962896947) (lf 11074183301) (lf 11074183301)) (node (lf 1564857) (lf 1062946276330831904) (lf 1564857) (lf 1564857)) (lf 16175177905) (lf 13423198254)) (node (node (lf 99516339658901) (lf 74775381393416) (lf 99516339658901) (lf 99516339658901)) (node (lf 12953526449) (lf 8781713125362212110384) (lf 12953526449) (lf 12953526449)) (lf 70927023808577) (lf 9150620980841263448104)) (node (node (lf 104464276209814) (lf 666610814874189838) (lf 104464276209814) (lf 104464276209814)) (lf 1761367) (lf 3342663) (lf 135798813589512)) (node (node (lf 130304007577765) (lf 130851816718356) (lf 130304007577765) (lf 130304007577765)) (lf 8120999977) (lf 109964250382376) (lf 1112519960179884058))) (node (node (node (lf 1188963496369373188) (lf 8707502788712033533960) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 12953526453) (lf 11006607396) (lf 12953526453) (lf 12953526453)) (lf 1728691) (lf 15302459492)) (node (node (lf 1253401) (lf 84671790792716) (lf 1253401) (lf 1253401)) (node (lf 876635) (lf 1071986462277091436) (lf 876635) (lf 876635)) (lf 3383707) (lf 9150611976940543574062)) (node (node (lf 95119098552483) (lf 738668412804562958) (lf 95119098552483) (lf 95119098552483)) (lf 6376104027) (lf 3277151) (lf 98415686696972)) (node (node (lf 131404458762415) (lf 1071938082557378580) (lf 131404458762415) (lf 131404458762415)) (lf 59930565189677) (lf 131954818703472) (lf 129754385448992)))) (node (node (node (node (lf 1335429) (lf 1466462) (lf 1335429) (lf 1335429)) (node (lf 132503030849709) (lf 792718203121172506) (lf 132503030849709) (lf 132503030849709)) (lf 1957999) (lf 95667980976156)) (node (node (lf 9887652997285959254020) (lf 9127067656) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 12953493661) (lf 11811930160) (lf 12953493661) (lf 12953493661)) (lf 2023655) (lf 8486258962213521129496)) (node (node (lf 8043618172539944263818) (lf 96766418878476) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 7449862223) (lf 3162395) (lf 9150611997831264501844)) (node (node (lf 15503515783) (lf 84672327663636) (lf 15503515783) (lf 15503515783)) (lf 827491) (lf 3187075) (lf 98415820914702))) (node (node (node (lf 73733) (lf 135805658841158) (lf 73733) (lf 73733)) (node (lf 1482931) (lf 1071946878649925664) (lf 1482931) (lf 1482931)) (lf 70926084202605) (lf 125355600674856)) (node (node (lf 1204243) (lf 792708305905909768) (lf 1204243) (lf 1204243)) (node (lf 12953575599) (lf 130857722298476) (lf 12953575599) (lf 12953575599)) (lf 16980549869) (lf 8412499016312405999656)) (node (node (lf 10537361549) (lf 76972122931212) (lf 10537361549) (lf 10537361549)) (lf 14698569875) (lf 3424567) (lf 2023475)) (node (node (lf 828759099802173604) (lf 81372450652180) (lf 828759099802173604) (lf 828759099802173604)) (lf 1108016365720846502) (lf 15436636262) (lf 1062947928283119636))) (node (node (node (lf 1543626759) (lf 76974940848136) (lf 1543626759) (lf 1543626759)) (node (lf 1564851) (lf 129749620408352) (lf 1564851) (lf 1564851)) (lf 2056437) (lf 13423247412)) (node (node (lf 7822230218758660702340) (lf 639588121490604044) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 21744091220) (lf 8590688326) (lf 21744091220) (lf 21744091220)) (lf 70926889525313) (lf 900815594528817196)) (node (node (lf 35736342732825) (lf 6493947546356924235790) (lf 35736342732825) (lf 35736342732825)) (lf 2040023) (lf 3342667) (lf 806225706555179020)) (node (node (lf 11611185293) (lf 792714904586289172) (lf 11611185293) (lf 11611185293)) (lf 7449976939) (lf 109964250415148) (lf 1466400))) (node (node (node (lf 756688309476966532) (lf 6051198663690790535176) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 12953526425) (lf 11006902308) (lf 12953526425) (lf 12953526425)) (lf 8389566517) (lf 16913072252)) (node (node (lf 84122774184073) (lf 693631314737446924) (lf 84122774184073) (lf 84122774184073)) (lf 1794253) (lf 3260681) (lf 9150666030031676768320)) (node (node (lf 125905424130181) (lf 9530228750) (lf 125905424130181) (lf 125905424130181)) (lf 14698569883) (lf 3309929) (lf 1112519959240359948)) (node (node (lf 1071961176731410598) (lf 1071938083765469204) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 13429788193594314407980) (lf 1080980471888609364) (lf 11006271524)))) (node (node (node (node (lf 1335431) (lf 15973376110) (lf 1335431) (lf 1335431)) (node (lf 132503030833321) (lf 1062934181703286810) (lf 132503030833321) (lf 132503030833321)) (lf 110621361578709332567834702) (lf 131951865233436)) (node (node (lf 918828891447050372) (lf 1062924286098145288) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 16980123805) (lf 753734) (lf 16980123805) (lf 16980123805)) (lf 17114833147) (lf 8486258964412544385052)) (node (node (lf 18143888236565) (lf 129751768203276) (lf 18143888236565) (lf 18143888236565)) (lf 1695887) (lf 3211553) (lf 8855473108646722584676)) (node (node (lf 26940786647049) (lf 693635712783958036) (lf 26940786647049) (lf 26940786647049)) (lf 7315693605) (lf 3178881) (lf 81367283269652))) (node (node (node (lf 2483200005) (lf 130853897093212) (lf 2483200005) (lf 2483200005)) (node (lf 11363716797751741530132) (lf 753696) (lf 11363716797751741530132) (lf 11363716797751741530132)) (lf 70926084202545) (lf 138549740404776)) (node (node (lf 14161191059) (lf 74772965277704) (lf 14161191059) (lf 14161191059)) (node (lf 17114325179) (lf 96763332050992) (lf 17114325179) (lf 17114325179)) (lf 140204511772910) (lf 1080973873006903336)) (node (node (lf 18144022454287) (lf 1062926485121908748) (lf 18144022454287) (lf 18144022454287)) (lf 5704933397) (lf 3227973) (lf 806222407751811080)) (node (node (lf 828759099802157192) (lf 738671709057744916) (lf 828759099802157192) (lf 828759099802157192)) (lf 7584145509) (lf 17047249022) (lf 81372450807828))) (node (node (node (lf 4765048839) (lf 5682236760618164142088) (lf 4765048839) (lf 4765048839)) (node (lf 1564823) (lf 130849266434080) (lf 1564823) (lf 1564823)) (lf 2056439) (lf 13423345728)) (node (node (lf 5838675991) (lf 81373255860236) (lf 5838675991) (lf 5838675991)) (node (lf 1468229559387799623) (lf 129750962896966) (lf 1468229559387799623) (lf 1468229559387799623)) (lf 14167680481138641338432) (lf 1035937877001551916)) (node (node (lf 1297071879269613592) (lf 9529720846) (lf 1297071879269613592) (lf 1297071879269613592)) (lf 16711852233) (lf 3178845) (lf 806234502648332300)) (node (node (lf 1062946280693858444) (lf 81370169262100) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 15906726115) (lf 1080971125435793466) (lf 4698038304))) (node (node (node (lf 900812294652502150) (lf 666607517815701512) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 16711622809) (lf 8781442902787499622436) (lf 16711622809) (lf 16711622809)) (lf 16712114405) (lf 131956697071716)) (node (node (lf 10268876937) (lf 9395503116) (lf 10268876937) (lf 10268876937)) (lf 1925327) (lf 3244301) (lf 9372062987713613070400)) (node (node (lf 8412526040113757855906) (lf 792711604440793102) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 51133398294557) (lf 3260781) (lf 693632411363393550)) (node (node (lf 1071961176664227982) (lf 738675007458410522) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 139104127639781) (lf 1080990367493259366) (lf 98417297113124))))) (node (node (node (node (node (lf 155653) (lf 90168543830052) (lf 155653) (lf 155653)) (node (lf 62126769446957) (lf 10335338522) (lf 62126769446957) (lf 62126769446957)) (lf 139104127590573) (lf 1135043454868357240)) (node (node (lf 1155211) (lf 6051225685288554807304) (lf 1155211) (lf 1155211)) (node (lf 16980123835) (lf 1062939679261425700) (lf 16980123835) (lf 16980123835)) (lf 16443547829) (lf 139653412798566)) (node (node (lf 85232590831888008332066826) (lf 1062926485121400844) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 8634058124478226382986) (lf 3211535) (lf 1080990367828803686)) (node (node (lf 3154452519) (lf 1062927584633520142) (lf 3154452519) (lf 3154452519)) (lf 12839492372788973043740) (lf 3244399) (lf 806234502782550030))) (node (node (node (lf 1597587) (lf 1062947930162167856) (lf 1597587) (lf 1597587)) (node (lf 1080969475564880044) (lf 1062934183045595162) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 9372026984762366017710) (lf 95668115193886)) (node (node (lf 9961593105863866925062) (lf 96766150443016) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1135012671697354924) (lf 770140) (lf 1135012671697354924) (lf 1135012671697354924)) (lf 17114816699) (lf 9150620974244193681436)) (node (node (lf 51129237069837) (lf 8707655913298387664908) (lf 51129237069837) (lf 51129237069837)) (lf 16174915785) (lf 3211569) (lf 9298240003512342544486)) (node (node (lf 3288670217) (lf 9932374036) (lf 3288670217) (lf 3288670217)) (lf 129757741858980) (lf 13087637548) (lf 81368558493716))) (node (node (node (lf 11074084997) (lf 12013535326) (lf 11074084997) (lf 11074084997)) (node (lf 9002839869819446395028) (lf 96761721258016) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 16175194349) (lf 136350985551916)) (node (node (lf 46732801187861) (lf 74775381377032) (lf 46732801187861) (lf 46732801187861)) (node (lf 35737953509409) (lf 1071953475720151088) (lf 35737953509409) (lf 35737953509409)) (lf 70927023841393) (lf 8855464068462118993960)) (node (node (lf 87421577519247) (lf 5682263785514463297550) (lf 87421577519247) (lf 87421577519247)) (lf 14295916693) (lf 3211591) (lf 74771488727048)) (node (node (lf 59926403915789) (lf 9932865556) (lf 59926403915789) (lf 59926403915789)) (lf 8121016361) (lf 1116999920441557020) (lf 84668569772058))) (node (node (node (lf 11208351879) (lf 639585918575034376) (lf 11208351879) (lf 11208351879)) (node (lf 9076653869361316282518) (lf 129750962896928) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 2056371) (lf 139650862661696)) (node (node (lf 10671546503) (lf 8781316788803793485836) (lf 10671546503) (lf 10671546503)) (node (lf 745551) (lf 1071986461069115486) (lf 745551) (lf 745551)) (lf 3318163) (lf 1035937877135769646)) (node (node (lf 55528894341157) (lf 738668410388643854) (lf 55528894341157) (lf 55528894341157)) (lf 16711753881) (lf 3342685) (lf 135799081844748)) (node (node (lf 97318524477583) (lf 1071938082557362196) (lf 97318524477583) (lf 97318524477583)) (lf 1941613) (lf 117661167542358) (lf 6308651040)))) (node (node (node (node (lf 1106053) (lf 1466438) (lf 1106053) (lf 1106053)) (node (lf 11216124835161333678120) (lf 10335813658) (lf 11216124835161333678120) (lf 11216124835161333678120)) (lf 9298240007368015970476) (lf 139648178307096)) (node (node (lf 1206980094170578948) (lf 693629115714191368) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 16980074669) (lf 1062939680603734052) (lf 16980074669) (lf 16980074669)) (lf 974935) (lf 138555109113976)) (node (node (lf 120409073901723) (lf 738667309400621068) (lf 120409073901723) (lf 120409073901723)) (lf 6375989319) (lf 3227925) (lf 1135039060915486832)) (node (node (lf 15503532199) (lf 1071934785230585870) (lf 15503532199) (lf 15503532199)) (lf 15772475619) (lf 3539315) (lf 16577052686))) (node (node (node (lf 872488965) (lf 16576643142) (lf 872488965) (lf 872488965)) (node (lf 483379) (lf 90166127788064) (lf 483379) (lf 483379)) (lf 9372022478413690945710) (lf 136350046027806)) (node (node (lf 927837190347636870) (lf 129751499767816) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 8523358271) (lf 15838576734) (lf 8523358271) (lf 8523358271)) (lf 70926889607261) (lf 900814494748737576)) (node (node (lf 51129237020685) (lf 1062926485121712140) (lf 51129237020685) (lf 51129237020685)) (lf 5839167571) (lf 3522869) (lf 9372081028500401651824)) (node (node (lf 101716705222821) (lf 81370168950804) (lf 101716705222821) (lf 101716705222821)) (lf 1892455) (lf 14228676692) (lf 98416223551508))) (node (node (node (lf 1105927) (lf 135805658988654) (lf 1105927) (lf 1105927)) (node (lf 1515687) (lf 1071953475719790624) (lf 1515687) (lf 1515687)) (lf 132507124990128) (lf 126455514972206)) (node (node (lf 6641530511650192507012) (lf 1062924287440945160) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 106115624272048) (lf 6308986950) (lf 106115624272048) (lf 106115624272048)) (lf 70927023743041) (lf 9150666016837537234984)) (node (node (lf 104464276209806) (lf 666610816484802574) (lf 104464276209806) (lf 104464276209806)) (lf 12618104422856248672278) (lf 3162443) (lf 1062947927477813256)) (node (node (lf 11879686285) (lf 9933160468) (lf 11879686285) (lf 11879686285)) (lf 8121098281) (lf 1026927928699289640) (lf 90163376324640))) (node (node (node (lf 1188972292462395396) (lf 8781289765007005958152) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 12416622761) (lf 11006623780) (lf 12416622761) (lf 12416622761)) (lf 9224480056518695862450) (lf 15436677222)) (node (node (lf 18143619768329) (lf 6493947545257412608012) (lf 18143619768329) (lf 18143619768329)) (lf 1486246157188972554) (lf 3178761) (lf 8855392024062220468288)) (node (node (lf 99517413499043) (lf 96766553096206) (lf 99517413499043) (lf 99517413499043)) (lf 8255152219) (lf 3318163) (lf 135799082041356)) (node (node (lf 131403519221903) (lf 81372451160084) (lf 131403519221903) (lf 131403519221903)) (lf 68726792478765) (lf 136352865214584) (lf 135805524607008)))) (node (node (node (node (lf 1597573) (lf 15839158380) (lf 1597573) (lf 1597573)) (node (lf 106114751783081) (lf 84668569927706) (lf 106114751783081) (lf 106114751783081)) (lf 69826572574823) (lf 105563585773596)) (node (node (lf 95118293049477) (lf 792708304429383688) (lf 95118293049477) (lf 95118293049477)) (node (lf 16980123829) (lf 129754184122416) (lf 16980123829) (lf 16980123829)) (lf 2023639) (lf 8855193843688383250456)) (node (node (lf 8043618171440365453450) (lf 9395814412) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 6375989263) (lf 3195163) (lf 9298239993616737894484)) (node (node (lf 1384489) (lf 6493947549655459119124) (lf 1384489) (lf 1384489)) (lf 893029) (lf 3219847) (lf 1062947927880466446))) (node (node (node (lf 1409392645) (lf 12013535302) (lf 1409392645) (lf 1409392645)) (node (lf 1532083) (lf 90168543707168) (lf 1532083) (lf 1532083)) (lf 62129856946225) (lf 126455112319016)) (node (node (lf 1812111379) (lf 792708307382304776) (lf 1812111379) (lf 1812111379)) (node (lf 12953575583) (lf 15838740588) (lf 12953575583) (lf 12953575583)) (lf 139105000128748) (lf 8486285992607378423848)) (node (node (lf 10537312397) (lf 1062926485121892364) (lf 10537312397) (lf 10537312397)) (lf 8043744303020015894674) (lf 3350935) (lf 16576462899)) (node (node (lf 792726454291169416) (lf 90169885884436) (lf 792726454291169416) (lf 792726454291169416)) (lf 135255434215590) (lf 16107724912) (lf 1112518860265586708))) (node (node (node (lf 2617368583) (lf 630578720796672008) (lf 2617368583) (lf 2617368583)) (node (lf 1466535) (lf 8590508064) (lf 1466535) (lf 1466535)) (lf 2007267) (lf 126455917625396)) (node (node (lf 7822230220957683957892) (lf 5682263784414951669772) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 21743960068) (lf 129749620604998) (lf 21743960068) (lf 21743960068)) (lf 70926621089857) (lf 8412499018511429255212)) (node (node (lf 1297054836638056472) (lf 693632414114856974) (lf 1297054836638056472) (lf 1297054836638056472)) (lf 1745097) (lf 3391829) (lf 1112470481216372748)) (node (node (lf 15906218149) (lf 8707655917696434176020) (lf 15906218149) (lf 15906218149)) (lf 7315742819) (lf 109964250431534) (lf 2023456))) (node (node (node (lf 900803497552822404) (lf 81372987424776) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 16711688377) (lf 792723699068698660) (lf 16711688377) (lf 16711688377)) (lf 7852564565) (lf 17047289982)) (node (node (lf 10268893333) (lf 8707556834106585333772) (lf 10268893333) (lf 10268893333)) (lf 1925325) (lf 3326217) (lf 9298239982621621616704)) (node (node (lf 99517413499013) (lf 129751902421006) (lf 99517413499013) (lf 99517413499013)) (lf 16846119067) (lf 3178861) (lf 98415686975500)) (node (node (lf 1071953480082833550) (lf 10335027226) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 13429788193594314358828) (lf 1080981571400237142) (lf 12013830180)))) (node (node (node (node (lf 1597575) (lf 1466496) (lf 1597575) (lf 1597575)) (node (lf 132504104607913) (lf 1071941381092245530) (lf 132504104607913) (lf 132504104607913)) (lf 110620845065368920025317422) (lf 136349911810076)) (node (node (lf 918828892453707914) (lf 90169080578056) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 12148121757) (lf 770118) (lf 12148121757) (lf 12148121757)) (lf 16980599019) (lf 8855193845887406506012)) (node (node (lf 18143888236557) (lf 130851279847436) (lf 18143888236557) (lf 18143888236557)) (lf 16040714383) (lf 3277089) (lf 9150621013826612281444)) (node (node (lf 3288670245) (lf 8707556838504631844884) (lf 3288670245) (lf 3288670245)) (lf 130307497681061) (lf 3309953) (lf 135799618404372))) (node (node (node (lf 172037) (lf 135805658841180) (lf 172037) (lf 172037)) (node (lf 93091568007182266614972436) (lf 770080) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 8657969261) (lf 139649252048936)) (node (node (lf 14161240211) (lf 74773099495432) (lf 14161240211) (lf 14161240211)) (node (lf 12819226783) (lf 1062946276331012144) (lf 12819226783) (lf 12819226783)) (lf 1148555360443678910) (lf 1117002670025932840)) (node (node (lf 52229017165851) (lf 1071933684510867468) (lf 52229017165851) (lf 52229017165851)) (lf 7852499029) (lf 3260741) (lf 806234502379896840)) (node (node (lf 1417261) (lf 8707601874500905631764) (lf 1417261) (lf 1417261)) (lf 8121016421) (lf 109964250251288) (lf 135799619190804))) (node (node (node (lf 9597689991) (lf 639585916024897544) (lf 9597689991) (lf 9597689991)) (node (lf 2023615) (lf 8590688288) (lf 2023615) (lf 2023615)) (lf 2023651) (lf 125357211287616)) (node (node (lf 10671562903) (lf 6493920523659648335884) (lf 10671562903) (lf 10671562903)) (node (lf 1468220762757849094) (lf 129749620605020) (lf 1468220762757849094) (lf 1468220762757849094)) (lf 3162371) (lf 8486529189186280128556)) (node (node (lf 11208532131) (lf 792711602964267022) (lf 11208532131) (lf 11208532131)) (lf 14295834777) (lf 3195229) (lf 1112479277309526028)) (node (node (lf 1433647) (lf 1062930883168223252) (lf 1433647) (lf 1433647)) (lf 16846266603) (lf 1080969473014235200) (lf 16576462880))) (node (node (node (lf 900812294652502148) (lf 666607517949919240) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 12819325083) (lf 90166128066596) (lf 12819325083) (lf 12819325083)) (lf 16712114357) (lf 136354743648356)) (node (node (lf 12416393365) (lf 792710503452639244) (lf 12416393365) (lf 12416393365)) (lf 1794243) (lf 3260685) (lf 9372081002112122585152)) (node (node (lf 8412490009117514285188) (lf 792711605917188110) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 68725718556701) (lf 3309933) (lf 78068748386318)) (node (node (lf 1450033) (lf 8707601877799440515098) (lf 1450033) (lf 1450033)) (lf 139104396091621) (lf 1117024658312331376) (lf 90166127910948))))) (node (node (node (node (node (lf 155655) (lf 11811577904) (lf 155655) (lf 155655)) (node (lf 62126769446953) (lf 10335518746) (lf 62126769446953) (lf 62126769446953)) (lf 9298240007368016167116) (lf 1144050657881211000)) (node (node (lf 1171595) (lf 84671522357256) (lf 1171595) (lf 1171595)) (node (lf 12550840493) (lf 1071946878650384420) (lf 12550840493) (lf 12550840493)) (lf 16443416757) (lf 136355548954736)) (node (node (lf 85232590957988797898440714) (lf 76974404141068) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 1941709) (lf 3244303) (lf 1117019164847833190)) (node (node (lf 11342766243) (lf 1062927584633536526) (lf 11342766243) (lf 11342766243)) (lf 1567320846287667228) (lf 3285391) (lf 9529876494))) (node (node (node (lf 1597603) (lf 1112518862144634928) (lf 1597603) (lf 1597603)) (node (lf 1080969475564863656) (lf 11006148640) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 8855513644349823500462) (lf 105563719991326)) (node (node (lf 9961593105864873598986) (lf 9127378952) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1135012671697354908) (lf 15838576732) (lf 1135012671697354908) (lf 1135012671697354908)) (lf 16846250171) (lf 9150666010240467468316)) (node (node (lf 18143888187405) (lf 8781442889593360089100) (lf 18143888187405) (lf 18143888187405)) (lf 1974477) (lf 3309873) (lf 9372026979807314968678)) (node (node (lf 97318121824421) (lf 792714901499150356) (lf 97318121824421) (lf 97318121824421)) (lf 134155788370084) (lf 13087653934) (lf 98416223371284))) (node (node (node (lf 10000375941) (lf 1071986465699643500) (lf 10000375941) (lf 10000375941)) (node (lf 93696104730989123072213014) (lf 96763197653024) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 132507192107185) (lf 139649520484396)) (node (node (lf 83418980732527781374738436) (lf 1062924286098653192) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 70922862469153) (lf 1062946276331208752) (lf 70922862469153) (lf 70922862469153)) (lf 70927023841345) (lf 9150611973642008690728)) (node (node (lf 105014032031887) (lf 6051198666989325418510) (lf 105014032031887) (lf 105014032031887)) (lf 16443416725) (lf 3227975) (lf 74772965122056)) (node (node (lf 11879686309) (lf 9932881940) (lf 11879686309) (lf 11879686309)) (lf 8121098341) (lf 1135014318951071772) (lf 98416626204698))) (node (node (node (lf 1122313) (lf 639585920051429384) (lf 1122313) (lf 1122313)) (node (lf 3825639465) (lf 96768029491236) (lf 3825639465) (lf 3825639465)) (lf 1859795) (lf 14228717652)) (node (node (lf 14429708439) (lf 666609719254876172) (lf 14429708439) (lf 14429708439)) (node (lf 876623) (lf 129750962896990) (lf 876623) (lf 876623)) (lf 3326211) (lf 1117002670428586030)) (node (node (lf 88255274378863047984037892) (lf 8707601871202370748430) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1117010369560772760) (lf 3162463) (lf 98415686680588)) (node (node (lf 131403519221927) (lf 81372451143700) (lf 131403519221927) (lf 131403519221927)) (lf 68727060930667) (lf 125357748936804) (lf 12013256736)))) (node (node (node (node (lf 1138821) (lf 753715) (lf 1138821) (lf 1138821)) (node (lf 11216124835161333661736) (lf 792718201510559770) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 9298226494919463764140) (lf 92369446043676)) (node (node (lf 1206988890263601156) (lf 8707556831907562078216) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 16980074653) (lf 11811733552) (lf 16980074653) (lf 16980074653)) (lf 2040055) (lf 139654620758136)) (node (node (lf 6862900449933387776138) (lf 738667311011233804) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 7449731143) (lf 3277077) (lf 1135043458961997944)) (node (node (lf 15503515811) (lf 693635708623208468) (lf 15503515811) (lf 15503515811)) (lf 15504007331) (lf 3252619) (lf 98415820718094))) (node (node (node (lf 1409359877) (lf 16576659526) (lf 1409359877) (lf 1409359877)) (node (lf 417827) (lf 90166262005792) (lf 417827) (lf 417827)) (lf 1974385) (lf 95668786282536)) (node (node (lf 927837191354310794) (lf 130851011411976) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 4228243487) (lf 15972810846) (lf 4228243487) (lf 4228243487)) (lf 70926889492573) (lf 8412490009113151242280)) (node (node (lf 86322065875085) (lf 1071933684510670860) (lf 86322065875085) (lf 86322065875085)) (lf 14698586323) (lf 3359031) (lf 9372081032898448162936)) (node (node (lf 97318121808009) (lf 1062930883167911956) (lf 97318121808009) (lf 97318121808009)) (lf 7449927751) (lf 15302418532) (lf 135799618895892))) (node (node (node (lf 1006706695) (lf 5239505895649074839560) (lf 1006706695) (lf 1006706695)) (node (lf 1515671) (lf 6174588960) (lf 1515671) (lf 1515671)) (lf 111830139851395718072385586) (lf 139649654702126)) (node (node (lf 7822122132367603810436) (lf 5460875833932270125068) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1728707) (lf 129749620588614) (lf 1728707) (lf 1728707)) (lf 70926889590897) (lf 9298239969427482083368)) (node (node (lf 104464276177038) (lf 666610818766503950) (lf 104464276177038) (lf 104464276177038)) (lf 135254360342678) (lf 3195211) (lf 1071955126732570632)) (node (node (lf 15906250925) (lf 792714902975676436) (lf 15906250925) (lf 15906250925)) (lf 1621357445350457384) (lf 1080971124227833896) (lf 135800692178976))) (node (node (node (lf 1188972293469052934) (lf 639585922467348488) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 16711622837) (lf 129753378816036) (lf 16711622837) (lf 16711622837)) (lf 8389599349) (lf 16107765872)) (node (node (lf 18143619751945) (lf 693631313126834188) (lf 18143619751945) (lf 18143619751945)) (lf 1695949) (lf 3211529) (lf 9298113881832055013440)) (node (node (lf 99517413531813) (lf 9530032142) (lf 99517413531813) (lf 99517413531813)) (lf 6241869851) (lf 3342687) (lf 1062947927746248716)) (node (node (lf 131403384938639) (lf 8781713109969049321492) (lf 131403384938639) (lf 131403384938639)) (lf 13429788193594314408036) (lf 138551888470140) (lf 135805658841120)))) (node (node (node (node (lf 1138823) (lf 16577822828) (lf 1138823) (lf 1138823)) (node (lf 132503030849705) (lf 84668704145434) (lf 132503030849705) (lf 132503030849705)) (lf 69826438324271) (lf 13423050780)) (node (node (lf 774704907278172292) (lf 74771488571400) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12953428125) (lf 130853695766576) (lf 12953428125) (lf 12953428125)) (lf 136905708437688) (lf 9371702677753190219800)) (node (node (lf 8043618172539877081226) (lf 9395994636) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 7449731087) (lf 3277083) (lf 9372026969911710318676)) (node (node (lf 3288670247) (lf 693635711173345300) (lf 3288670247) (lf 3288670247)) (lf 7315693605) (lf 3416479) (lf 1071955127135223822))) (node (node (node (lf 2483134469) (lf 16576659548) (lf 2483134469) (lf 2483134469)) (node (lf 1466531) (lf 11811553312) (lf 1466531) (lf 1466531)) (lf 8657969263) (lf 131952670539816)) (node (node (lf 10134659219) (lf 8707655911099364409352) (lf 10134659219) (lf 10134659219)) (node (lf 17114341567) (lf 15972958318) (lf 17114341567) (lf 17114341567)) (lf 2089087) (lf 1026930677478359080)) (node (node (lf 86321998758028) (lf 1071933684510851084) (lf 86321998758028) (lf 86321998758028)) (lf 1744981) (lf 3178821) (lf 135805658841139)) (node (node (lf 828755251310133384) (lf 738671707447132180) (lf 828755251310133384) (lf 828755251310133384)) (lf 135255904018598) (lf 16644595832) (lf 1071955127537877012))) (node (node (node (lf 4764852231) (lf 630578723212591112) (lf 4764852231) (lf 4764852231)) (node (lf 1466519) (lf 6308986912) (lf 1466519) (lf 1466519)) (lf 2007251) (lf 131953475846196)) (node (node (lf 7822230220957885309060) (lf 666609712812425228) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 21744091140) (lf 130849266450502) (lf 21744091140) (lf 21744091140)) (lf 14167680482238421467248) (lf 8486285994806401679404)) (node (node (lf 10625612834976808796184) (lf 693632414249074702) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 2040021) (lf 3490133) (lf 98415686189068)) (node (node (lf 130303739076749) (lf 8781442893991406600212) (lf 130303739076749) (lf 130303739076749)) (lf 8255283307) (lf 109964250480692) (lf 96760446189600))) (node (node (node (lf 900812293645844612) (lf 6493920521460625080328) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 12416524441) (lf 792723700545093668) (lf 12416524441) (lf 12416524441)) (lf 7852433461) (lf 139652204838996)) (node (node (lf 10268893321) (lf 8781343810401557757964) (lf 10268893321) (lf 10268893321)) (lf 1695939) (lf 3178765) (lf 9372026958916594040896)) (node (node (lf 125906229436549) (lf 130851414065166) (lf 125906229436549) (lf 125906229436549)) (lf 137453652033690) (lf 3195245) (lf 135799082319884)) (node (node (lf 1071961176731410574) (lf 84668569616410) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 132507057873125) (lf 1080989267981631588) (lf 16577232932)))) (node (node (node (node (lf 1204363) (lf 2023552) (lf 1204363) (lf 1204363)) (node (lf 864788446912544936) (lf 1062934181703303194) (lf 864788446912544936) (lf 864788446912544936)) (lf 140203907735783) (lf 138548935098396)) (node (node (lf 7527046286980775231620) (lf 738665111853760520) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16980025517) (lf 15838576710) (lf 16980025517) (lf 16980025517)) (lf 16980599003) (lf 9150341751067296202780)) (node (node (lf 51129505521691) (lf 9396289548) (lf 51129505521691) (lf 51129505521691)) (lf 1695945) (lf 3309861) (lf 9150666049822886068324)) (node (node (lf 3825541157) (lf 8781343814799604269076) (lf 3825541157) (lf 3825541157)) (lf 134706081079461) (lf 13087506460) (lf 9932529684))) (node (node (node (lf 303109) (lf 16576938076) (lf 303109) (lf 303109)) (node (lf 12416622741) (lf 15838576672) (lf 12416622741) (lf 12416622741)) (lf 7584194609) (lf 105564659515436)) (node (node (lf 1220629) (lf 1062924286098456584) (lf 1220629) (lf 1220629)) (node (lf 17114325167) (lf 1071953475719970864) (lf 17114325167) (lf 17114325167)) (lf 140204511772862) (lf 1135017068535447592)) (node (node (lf 18144022421519) (lf 76974404648972) (lf 18144022421519) (lf 18144022421519)) (lf 6241820693) (lf 3293509) (lf 9127223304)) (node (node (lf 26941055082509) (lf 8781388850795878055956) (lf 26941055082509) (lf 26941055082509)) (lf 6913040425) (lf 1080971123154092056) (lf 84665818152986))) (node (node (node (lf 10134560903) (lf 6051171642093026263048) (lf 10134560903) (lf 10134560903)) (node (lf 1368215) (lf 129749620604960) (lf 1368215) (lf 1368215)) (lf 2023603) (lf 131954281152576)) (node (node (lf 10268893319) (lf 666609715362562060) (lf 10268893319) (lf 10268893319)) (node (lf 1468229558850871302) (lf 130849266450524) (lf 1468229558850871302) (lf 1468229558850871302)) (lf 3195139) (lf 9150611975841031946284)) (node (node (lf 15235063971) (lf 1062927584633028622) (lf 15235063971) (lf 15235063971)) (lf 2040009) (lf 3244381) (lf 12013633548)) (node (node (lf 34637904994319) (lf 1071938082557181972) (lf 34637904994319) (lf 34637904994319)) (lf 16040943843) (lf 1116998270033264704) (lf 6174433312))) (node (node (node (lf 106507) (lf 8707529810309797806088) (lf 106507) (lf 106507)) (node (lf 1126004372998078618) (lf 90166262284324) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 16980549861) (lf 139653278580836)) (node (node (lf 12416393353) (lf 76970511826956) (lf 12416393353) (lf 12416393353)) (lf 1925315) (lf 3293453) (lf 1035953272043389028)) (node (node (lf 8412526037914533249156) (lf 792711606051405838) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1567320846287716436) (lf 3342701) (lf 98415820406798)) (node (node (lf 26941189365801) (lf 8781388854094412939290) (lf 26941189365801) (lf 26941189365801)) (lf 132507057823917) (lf 1117024662070427760) (lf 98417297309732))))) (node (node (node (node (node (lf 155659) (lf 12013928496) (lf 155659) (lf 155659)) (node (lf 11216124826914795126824) (lf 10335535130) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 9298240007368016167084) (lf 95667712540696)) (node (node (lf 1269899) (lf 6493947543058389352456) (lf 1269899) (lf 1269899)) (node (lf 16980074677) (lf 90168544165924) (lf 16980074677) (lf 16980074677)) (lf 991351) (lf 138554572243056)) (node (node (lf 102815008792731) (lf 90169349013516) (lf 102815008792731) (lf 102815008792731)) (lf 1679501) (lf 3260687) (lf 1135033563357347942)) (node (node (lf 11745435815) (lf 78073916276750) (lf 11745435815) (lf 11745435815)) (lf 12913288357382577569822) (lf 3309935) (lf 12013649934))) (node (node (node (lf 7158066364012550996100) (lf 6174588979) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1466419) (lf 792723697592205344) (lf 1466419) (lf 1466419)) (lf 9372026984762365821102) (lf 125354929586206)) (node (node (lf 113811198828687) (lf 9127559176) (lf 113811198828687) (lf 113811198828687)) (node (lf 1135009372759752860) (lf 15972810844) (lf 1135009372759752860) (lf 1135009372759752860)) (lf 16846119099) (lf 1080973872335814686)) (node (node (lf 51129505521685) (lf 76971988533260) (lf 51129505521685) (lf 51129505521685)) (lf 1974473) (lf 3375413) (lf 9298276037806919712880)) (node (node (lf 92919941079177) (lf 81368558338068) (lf 92919941079177) (lf 92919941079177)) (lf 1099008066820260004) (lf 13087801408) (lf 135799618715668))) (node (node (node (lf 11074117765) (lf 1112519965682810988) (lf 11074117765) (lf 11074117765)) (node (lf 1515699) (lf 96763331870752) (lf 1515699) (lf 1515699)) (lf 16175194289) (lf 105564793733166)) (node (node (lf 83418980840616371454885892) (lf 1071931485487611912) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12953575601) (lf 1071953475720167472) (lf 12953575601) (lf 12953575601)) (lf 70927023808625) (lf 8855473075661373751336)) (node (node (lf 87421510402190) (lf 81373390077966) (lf 87421510402190) (lf 87421510402190)) (lf 134154714497172) (lf 3293511) (lf 74774777397256)) (node (node (lf 97318390243469) (lf 129752305074196) (lf 97318390243469) (lf 97318390243469)) (lf 7584129065) (lf 1080971123556745246) (lf 1071955127940530202))) (node (node (node (lf 9740061028098481635332) (lf 639585920185647112) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 3825639449) (lf 11006427172) (lf 3825639449) (lf 3825639449)) (lf 1859763) (lf 14362935382)) (node (node (lf 14429642887) (lf 693631310576697356) (lf 14429642887) (lf 14429642887)) (node (lf 647179) (lf 130850474541150) (lf 647179) (lf 647179)) (lf 3547567) (lf 8486529190285791756334)) (node (node (lf 88255274414894044026257412) (lf 8781388847497343172622) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 1794139) (lf 3211615) (lf 135799082024972)) (node (node (lf 105015240155279) (lf 1062930883168419860) (lf 105015240155279) (lf 105015240155279)) (lf 68726792478821) (lf 126457260564582) (lf 16576659488)))) (node (node (node (node (lf 1204357) (lf 1466460) (lf 1204357) (lf 1204357)) (node (lf 97318524526761) (lf 792718202986954778) (lf 97318524526761) (lf 97318524526761)) (lf 9298240007367613317292) (lf 94568469331996)) (node (node (lf 1206988891270258698) (lf 738665108095631368) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 12953493677) (lf 11811913776) (lf 12953493677) (lf 12953493677)) (lf 2089207) (lf 139654889193596)) (node (node (lf 8043492070650799079562) (lf 8707601870102859120652) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 5302181903) (lf 3375385) (lf 8855464092651374805076)) (node (node (lf 15503581351) (lf 6051225691885624573972) (lf 15503581351) (lf 15503581351)) (lf 1876069) (lf 3449251) (lf 98415820898318))) (node (node (node (lf 2483101701) (lf 129754385449030) (lf 2483101701) (lf 2483101701)) (node (lf 417811) (lf 1062939679260966944) (lf 417811) (lf 417811)) (lf 7584211053) (lf 13423149096)) (node (node (lf 7600842271574514024582) (lf 9127854088) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 8523341871) (lf 1048670) (lf 8523341871) (lf 8523341871)) (lf 16980599021) (lf 6641611585233067819048)) (node (node (lf 10537361557) (lf 76974404452364) (lf 10537361557) (lf 10537361557)) (lf 14430134419) (lf 3408183) (lf 135798813253640)) (node (node (lf 101716705222793) (lf 1071938082556870676) (lf 101716705222793) (lf 101716705222793)) (lf 135255904018658) (lf 15436177510) (lf 98416223567892))) (node (node (node (lf 4764803079) (lf 5460866824533992112136) (lf 4764803079) (lf 4764803079)) (node (lf 2023609) (lf 6308806688) (lf 2023609) (lf 2023609)) (lf 2023669) (lf 102266661453876)) (node (node (lf 7822230220957885309074) (lf 78074720927756) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1859779) (lf 130849266434118) (lf 1859779) (lf 1859779)) (lf 70926889590849) (lf 9372026945722454507560)) (node (node (lf 18144022470681) (lf 6051225688587089690638) (lf 18144022470681) (lf 18144022470681)) (lf 1761481) (lf 3244363) (lf 806222408020246540)) (node (node (lf 130304007577741) (lf 792714904452071444) (lf 130304007577741) (lf 130304007577741)) (lf 1925227) (lf 1116999921246863400) (lf 417824))) (node (node (node (lf 1188972293469052932) (lf 666607513789169672) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 12953526441) (lf 130852890460196) (lf 12953526441) (lf 12953526441)) (lf 8389566565) (lf 16644636792)) (node (node (lf 10330428896601853558792) (lf 693631314603229196) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 1679555) (lf 3227913) (lf 9371900858127027437632)) (node (node (lf 125905692598437) (lf 9530212366) (lf 125905692598437) (lf 125905692598437)) (lf 6376087579) (lf 3514795) (lf 1071955127001006092)) (node (node (lf 131404458745999) (lf 1062930884510711828) (lf 131404458745999) (lf 131404458745999)) (lf 13429734148749317144620) (lf 139651400097918) (lf 16576938016)))) (node (node (node (node (lf 1204359) (lf 15972810803) (lf 1204359) (lf 1204359)) (node (lf 132504104607919) (lf 84670985846810) (lf 132504104607919) (lf 132504104607919)) (lf 69826438291503) (lf 126454307012636)) (node (node (lf 918820095354028164) (lf 74772964966408) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 16980123821) (lf 11812208688) (lf 16980123821) (lf 16980123821)) (lf 8523849851) (lf 900806797361922076)) (node (node (lf 1286173) (lf 9396011020) (lf 1286173) (lf 1286173)) (lf 1958095) (lf 3178785) (lf 9372081013107238862932)) (node (node (lf 2751782921) (lf 693635712649740308) (lf 2751782921) (lf 2751782921)) (lf 827429) (lf 3383707) (lf 98415821193230))) (node (node (node (lf 106501) (lf 129754385449052) (lf 106501) (lf 106501)) (node (lf 1466515) (lf 573472) (lf 1466515) (lf 1466515)) (lf 7584210993) (lf 136350717116456)) (node (node (lf 10403094675) (lf 8781442887394336833544) (lf 10403094675) (lf 10403094675)) (node (lf 12819325087) (lf 96763197833264) (lf 12819325087) (lf 12819325087)) (lf 70927023726687) (lf 1035937876733116456)) (node (node (lf 1302559) (lf 76974404632588) (lf 1302559) (lf 1302559)) (lf 6241820755) (lf 3195205) (lf 806221308240166920)) (node (node (lf 828759099802173576) (lf 738671708923527188) (lf 828759099802173576) (lf 828759099802173576)) (lf 1108016365720846502) (lf 16913031292) (lf 1112519959777230868))) (node (node (node (lf 4764917767) (lf 5460875831733246869512) (lf 4764917767) (lf 4764917767)) (node (lf 1564839) (lf 129749620588576) (lf 1564839) (lf 1564839)) (lf 2007219) (lf 139650057355316)) (node (node (lf 2080579607) (lf 6051198665889813790732) (lf 2080579607) (lf 2080579607)) (node (lf 178127595274244) (lf 8590704710) (lf 178127595274244) (lf 178127595274244)) (lf 14167680482238421401664) (lf 8412580083304722071596)) (node (node (lf 1297071879269629980) (lf 738668406630514702) (lf 1297071879269629980) (lf 1297071879269629980)) (lf 1745049) (lf 3408215) (lf 135799081533452)) (node (node (lf 15906218125) (lf 81370035044372) (lf 15906218125) (lf 15906218125)) (lf 16040960235) (lf 1080971125033140276) (lf 135801497583648))) (node (node (node (lf 7379454317793297612932) (lf 666607516339306504) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 16711622825) (lf 792723700679311396) (lf 16711622825) (lf 16711622825)) (lf 16980582645) (lf 126459138850916)) (node (node (lf 101715094446217) (lf 693631317019148300) (lf 101715094446217) (lf 101715094446217)) (lf 1794255) (lf 3195149) (lf 9298276011418640646208)) (node (node (lf 6641602578041397330052) (lf 9530507278) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 68725718605909) (lf 3244397) (lf 666610813599121422)) (node (node (lf 8781505959783715618958) (lf 1062934181702795290) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 132507057873069) (lf 1117018065000661092) (lf 806241101328810020)))) (node (node (node (node (lf 1597579) (lf 96763197677616) (lf 1597579) (lf 1597579)) (node (lf 8855301943827497320616) (lf 1071941381092261914) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 132507192058031) (lf 139648446742556)) (node (node (lf 1171471) (lf 8707601867903835865096) (lf 1171471) (lf 1171471)) (node (lf 16979959965) (lf 15972810822) (lf 16979959965) (lf 16979959965)) (lf 17114816747) (lf 1144024266984898588)) (node (node (lf 15944730714125) (lf 792710506405560332) (lf 15944730714125) (lf 15944730714125)) (lf 1974479) (lf 3440943) (lf 9298240002412830916708)) (node (node (lf 2751766537) (lf 693635715065659412) (lf 2751766537) (lf 2751766537)) (lf 134156258156770) (lf 10604339230) (lf 12013699092))) (node (node (node (lf 9463472261) (lf 129754385449054) (lf 9463472261) (lf 9463472261)) (node (lf 12148056213) (lf 15972810784) (lf 12148056213) (lf 12148056213)) (lf 70926084186161) (lf 13423181868)) (node (node (lf 46731190542357) (lf 1062924286098636808) (lf 46731190542357) (lf 46731190542357)) (node (lf 17114325151) (lf 96763332231216) (lf 17114325151) (lf 17114325151)) (lf 140204243271870) (lf 8855392010868080934952)) (node (node (lf 52229017165839) (lf 1062926486464200716) (lf 52229017165839) (lf 52229017165839)) (lf 7852433429) (lf 3342661) (lf 12013600776)) (node (node (lf 59926672416805) (lf 96766955749396) (lf 59926672416805) (lf 59926672416805)) (lf 8121098343) (lf 711654512359882780) (lf 98416625713178))) (node (node (node (lf 11208302727) (lf 78074452492296) (lf 11208302727) (lf 11208302727)) (node (lf 2023591) (lf 130849266450464) (lf 2023591) (lf 2023591)) (lf 2056419) (lf 136352327729216)) (node (node (lf 10671546515) (lf 666609716838957068) (lf 10671546515) (lf 10671546515)) (node (lf 1468229559387742214) (lf 129750962896988) (lf 1468229559387742214) (lf 1468229559387742214)) (lf 3227907) (lf 9371972904725949218860)) (node (node (lf 1351717) (lf 78073915768846) (lf 1351717) (lf 1351717)) (lf 1646745) (lf 3277149) (lf 16577036300)) (node (node (lf 61026184060943) (lf 81370169442324) (lf 61026184060943) (lf 61026184060943)) (lf 16846282987) (lf 1135012668542779456) (lf 12013240352))) (node (node (node (lf 122891) (lf 8781316786604770230280) (lf 122891) (lf 122891)) (node (lf 12953542837) (lf 1062939679261245476) (lf 12953542837) (lf 12953542837)) (lf 16980549845) (lf 131956831289446)) (node (node (lf 828746454143238280) (lf 76971988221964) (lf 828746454143238280) (lf 828746454143238280)) (lf 1925339) (lf 3326221) (lf 1080989268317175908)) (node (node (lf 8412526040113556504708) (lf 8707655914397899292686) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1567303803656110108) (lf 3162479) (lf 135799215751182)) (node (node (lf 62125695688749) (lf 738675009874329626) (lf 62125695688749) (lf 62125695688749)) (lf 139104396091565) (lf 1135039056821846128) (lf 1062947929356861476))))))
set_option maxRecDepth 524288 in
private def p18390 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xec1f583e90706157c5b74ba5802e01ca5b3cb670a692e8e256843f07e12e860f68070964b1494592457787de15dc5b74b9f83e618425cec3690aa12dce095803301212dbe19e82d696cf0db42974b3f875a0b72575c5870a8d180e02181ad00e1166e05b810e8b2b00ac045459383d62cb22c8c04d0141163e0e08b708b1b05042b5858b800a02822c4c1a9035e098a2bfc07d0c0515be01b8b208ad702045b3411f823e2cfa0e3c083038d0d2e245834a820b0204082453387762baa081c0810205029603f80a4847708a411d40a180fe0282045c07d0115023e03e808e812301f404842458b1e0912272c53309c9142629985088a63164c29840098b2600222aac56f0aa915962ca85888a9f15ac2cd44df8b1a137a2a2c58d0a8914be2c8852e89b7164426d454d8b2215fa2a5c5910ac911362c5844c85d7153c17545318a9a0baa297c54b05d50916298824489bb14bc122400989ba0022272c4e50011137e26f800889b7136c0044b07861e01fc583418b8922062a0fac48f03e9107e248841e837312440dc4111810e0442086c0870219044e0438112822b021c08a4721810a1c82057c085015d12e624784b884fb08cc13e44bb891e12ea087c087021d0cce16683328137020c04d409d8106027204ac083012912fe24784be876712441d943b789220eda1d7c491075d0ec624883b0876b12441da40a9810a02a2578c08515e102660418098812f020c04b434d89260d32055c31b0155117622e8b6e8b0b0c645b945698b0a15a25cdc53709d92e660f182628b0f15ac2c344f3806e070c1cc8b2083db017402f826283030b542bb83ee80f714cc279407980f2002c03d4179809e2db2008c181002205e2055c08500c607b40554b978286098a289c5930a252d2e01080d08ab72d2c2ad4b9589da13de2c984f697270b14256866097230b1425686f2971f00ac5c3455f8abe161429d4b8d89422bba5c5c05b008201c2288c00b0a212e260d18066970f068c58645898b1211325bcc01902f5144600c817682ab14445bc8154970b00dc1c98b20970719745c0c3270cb101be00d830280db01bc000806c96ff13ec28d8158818f031c285c58d0a152df628885910a692dee0c381f096f3164428b4b7787be0f7423540ad810a02b22bdc037011a13f42b5857b163d2d96043830285cf0b3c23542e385ce0b8c5b244ff8a6613fa28dc5850a352dd62c9855a96e7021402d80a896e300ac0464b6f84a6119c1d845718ae20b525b6c02b00d514562c285149657066c5954561857215825aec237046a009a594c02b03462ca2292c56b0a49180e01b8b5c8bbb01f4019812501150ae62b5857a84cb123c15c82648bb7176c2ee860309a217ea280c5010b2213aa5b5c8fb024629122a8c55105d513be2c684ee96d3140c2bac5930ae916fe09a85be94230ad4165495192a22d042cf497d8252283a4a8c087010a2544508813912f925460438085027604fc4a84b6786de05040814b658166040a5b1cb5b01192d8628185378b2614da5afcaf909e92d7604582d316b713fc299853e96b315142c68504802b003400a8b5781f201ca0c5c18b07652d1e2468b4696ab11f41fd84b296a70acc16541f9830e07e25a8c48d04ee2d1a5a7c2bd084914b612b8249036d12562468277092914ae24684948a4f149c29644e789ce14aa11cc22904712ce624784990971154e2ca85528a4f02f404380830a4e021c04181250232049c47744a38922128a2ffc4990bbf123c59c45db8bbe133c26685da8bbf17fc26985de9683021c0428146829723e448a811d11d1051e0a382590295149e293812b11cf0484473452d810e020c5a0852c969b13dc5a5c5930a312d2623e83fb16870e7c22f84b28a5b021c041852c96832d045a1452d9682265a293c087010623fc4d4811f13e912f6246847b04da1252251c3890765099625184bc832f0994114819f032e149c11d44e989d214b4122441f831e107c1da4b4788ee12524c6c12913192d1623182629687263409488d296832cfc46a811d11bd2cfe091811b1351090e1188242967b03e403b4b3b94ca2a4c0e1891083eb126425d41f383e6095c0fa450d8a760ea62c2850c87470e8c22983a88e53092412b81b48de31bc439384c50e511206240839e96730ad425e4b37808e2bca59ac083008a025a2b8c53d079a138e27185709667020c0ea8309008e0262598cb1f165f2c8c2bbc5770a73163429c41c7838e02620dcc18b076906ce0d9824b03712cb604280aa965700d40de8b29811a148e10384f70b26148a593c43d163d2bce0418af2964b068c1034b23872600c416a4b21811a138627c84e10a720b5258fc39307dd2c7627d8b1b8b0a157a58cc399007a0b5258bc02f033e01aa58ac3d7060514762b5851c9627110c1eb84089623077c0514b0f86320ca2046c07d01192c36027806a814701fc0514165807a066c1cb816496170d2c22685570b2a16222a0c5910a81165e21983ee8a4f091429385970a592c260d68074960f01540514b05860a110c581c31706512c0615f8aff89322bba57ec4f515f716442804af98b22144257bc5130b26140a57ac57b0ad613f2579c30701312bc618c80aa95df123c25e4aed8922062c1314721863602ba1dbc18f076d1b265768721078e1b22576c3b9077a1b2a575c3b90e11) (ReplayFast.packedGroup 6 0xeb433f4cfd872e18c267dc335190d33e60268bfa99ef07045c242e7859a0b9a67ac3bd196533ce0d18c3d1645309608c8c2499e30eb43354cef888e2c0a676c369061614ba1efc42508460afc1ef8aee99d70c4c0504ce9808a027261ecc3d0a7d30261b48c0899cf0f4421783ee98eb016c2c9442980b6161463a8cc4884710a417c842299cb02dc086447180ca06d211cc4710471338e0d6817a99c30af425f4cdf857a2bfa2cac02b009a16540354cdd871e139a5ebc30f17ad336e29c82ea98eb0aec63a4b5780822d5a66cc479092915b6284856c99af04a40474cd5825a2cd25c4c02d01da2e222c8c3130b211486290820699a3011c6684cd3808e074404c4cd183a20272667c055167d04f6074815880a3014409e80a0999b03e403c4ba7974e01a25bcc00b16f1332e1868cb299930e241d74cc784ca10aa662c05b15e1330e01f8af29837013c60d8b0c998308fc0bb4cbf873a0e6c2354cbd83260e3c0084c5785e2315a65dc13f19252f5e02a8afb0a822f5c0514cb98612075c04d41c7860e071a081c36d023a040a65bc03705a532d60268bd09967013c16e4cb1838202321bec2d30abe0df2657c19f137932b60948bf0995704a45dbc381176e158a654c0bb0665329e29c82d0994b2d7c0454ca3859206ac1124beb860e2faa650c04f00d1327e1cb84e6969701245a5817e993b06b40084c9b8236307264cc4f90a722ece01e8bb2992f00840be42db861e0b6a2c8c1410b21325618c80a892cb11fc2594705857e12fa35dc3970726259235bc7050d760efc35b4c93809a2e9c0354c91806201a2647c03701193236026804f0f19322e3c1804d0e75163657c8afb06261632644c39305a92fbe5cd8b0c89cf00dc5f740e181c2009a226c4e708991a861e186a08e0b0f2c1e08704990f00dc5b182d2990b12442478420990701340354bbd8092032a57bc031177915ae57b856a8d6b1ad464186ff07921c22641c3c707961c0235ac6b90d760f1435a4c818b16040a58ec12b18d22c741bf4c7f8a6e2f1263ec05505b931ee1838096982704646094c79860e0ca263bc03718a531d60398075030e03d2639cb1b070931c601f849c98df12dc1c342db80aa0b6a5d6c36d175931b62af837e98d7050c2c440f781ee08f611e80ca98d300cc095808a98cf048c60ec03701150f9e01b833d0256022c27a84f909f614bc29c8b1b07ce0b5a24ec3091839103e25e8176880f101c179840e8937126c24e830298cb002c00c817e98c7318c35d86b707761ad2631cc6307920f0c37e4c638e0a0ef43804c6187ae102a62fc3690701310e03f814106de310c05044e3888a0c6c21243cd879a138c2a34c5d857e12ea62dc33317b131661e784a90815071e02381c6983f307c2cd4c5785fe10225f6c02d17d931560158c538252022a5d3cba709d52f66207840909362f62628c4df09f1313e02785578056155a290cafb0a413136189813f0149312e1c9843d0301312657d8c36988f005c03b4c4587ae109a621c5090aa12d86018830f0b222d8416a4c4181d2034261fc0f9171530f603d806a987700140334c39807a0e6416b4c3780aa0c3c0504c358a0614dc5914c3383be0292588c315162130c619e8bc50abe2eea617c1df160e30b62828545167d30ae2568384985309740f84c278a9615621d4c53b0a7e0ea403d8c270189308601d804f1841309e002806889cb139429f82d4984b02cc5cb4c23809a00ec610cbed17362f1260fc2b702252f1601d8bc4983b073c04c4bff827e2ffa60dc4eb1833150459f4c178aea03f260acbbb17f614242b14c13805a01345f684ed09d6144c57d82e2982304e42c84597873203f22c4c05b173216242cb4c0f826e166a606c4ff0121302e131859781ee2e2a07ec3d10b2d03d607e80f504c53026188852e973302a45cc8b2c89c31384048460381f2016c3014b9985762e62603c04300b62c22602c0b70225165627684f70b29300e1248148979b03ec0ad8262972f04ec1b781028aaf04945e68bec8aa705145cb434b86560d2c1a085530aad14561b681390a2a040a600c3350afd03ce07d80f304c52ffe5fd815317fb146c2834b3d80822cf25fdc31317f50b8e09c82e301412fee09f80a097f304945f84bf780aa0c3c09c811b17eb028457e808a97e701340344bf1806e0e4c5f7c4e101152fb6076806897d700fc04b4be986120754023809c97cf0c240e7809a97cb2d6c5b74be3837a02325f0cbdd160d121606584850199164e18d859297bf00dc0de8b21872e2c825eec50309ee02325edc3db17b30f64235438388160c0c254836707052f5e16e81db075610925d8c30d17612f560c9806a96b302e419940d585ba2d6458340cf81aa003c0674bd383322dc45ca8b6c97a300ac0cf8bb317362db25e7c37108d52f2e5e58b8e979b2e540454bc187ae07245e04bcb972a2dc25e4c12b067a15fa5e3c33d01892f1619e82d2967f0c3459f4bc385da0be42044bc1888a10225dfc38f08112ef60d1806b17360b4a082c36d02092eee1b4837e977314fc5dbc4ff01152ec61cb8bb0976b150429a4bb3872e0b525d8c2d5075a14d42a082dc975f150c27b808a8aef00ec2bb4bad816604840814bab84c62ea606f80e3004d2e9e57d80a08a2b145428380a087d712b421f83f287cf0f9c1c143e9867a)) (q (ReplayFast.packedGroup 6 0x2dcc5ad87d88f8f1f1c3e4826287e312b41f847c38f8613f2230c461096533d608b857e96cf2d9c5e2443187a210c41f64cdb87a210bc1f64ba7809a2e9a19dc23f067532ee17b82f106510cee19d8cc087e310c41f84ca596e22e545f94c9d838a1dda644c45b073d15ee1e8842f0af531f6279896098e70aa408a4c6d82522f3a635c11b0276055a5e7c4ad070102c65e7813b0161314602084288d1f08fc3474c4387a210bc58f4c29872630a2620c037191130a601b842f1a01303e14280ca84170c2c1054c058346306a5f7c11b194a2f3a0acc2c502b12f5611880d0979f046c5cb45238a4632c25e3c1bd14fd2ec61348262975b070c5324b99871e15ba5bec1bd14d92d7e188820a961700c459181a317dd2bb62b083f2932f0f444cb4121978a157c1b6833d02420dfa4facab7075a2b0a4cbccdb1631263603d8bec8e670f44604433b80422ef219bc33b066e2c2a1d4c03101da2f1419e8127075114365e2850d0e65207e29a8b22902f2f1419e8127101b31cc29d480582760dbc1c348038fe213b23fdc29d019d135e16284b709ad1fc629b8bb287e30f441f847d5978a229a3e7c0d3004205fa3e5c12d180902c60a980b11881096612c8c288f870ae41f947c1846208d40be47bd87a22a5204ac13301291ee61e486848f531a141e1867e8f3b08c411a845708ce0e7c0be478584ae05223c0c12f02251cd606d82628e67047401880ed01662f1a0abc2c502ad1cc605b812f0199195609386548e5f12dc37a468f816e04bc5de4655867a2eea105c0810415194e09881488c9f0b14106454f810a016c0218b5c8a3b079c05682b30445047e08f851d024a04ac4fa451d823e26344cb44df80962f545bc44db85e20bfc20544d980c62e62249c33d18da2f12153cbc516fa2eb2143cd03178908be0948bba845b1f4c3e880f484570bb4347420b86de14ba0b3c23f16960044074819300d905960088c65042a2cb2082c4f909de13d42a0830b19ea05e2063c04f167d02be1188233054d029e06f80db1779002605780a7001102be01b80090376023427e851d03a607ec0b240a7839a2012004c0090f0a02bc1c780a70f7a1f0c27340a7815e0e3c053820b006e08ac27c853905ae0cd440680c702ce0414327879c82cf02bc1c781670fe1082e3ea8731103d0416097879c815f041426f8287045e08b401b807d045613f427a84f909f614942a784db0a72146c02582d305aa0cd4249880d0fe202bc3c080b7025e194a057c0c706321cbc254865508820b140ab84d9026e0f2405781db04151cbe0638305081a0bfc32a82c50f3a055c0978c0e8cab1ee440184e3816e04bc2714493866a045c24987810f9602dc329c0491a19124e08b812909261fec327c0b709c701245af44df89be0a1a154c373179d04163e0810510190a1e05388048457203463b87ce844f0bc417f840c814f00243c28449014d038e228845f0749029e3e780a7071e139c094880c814f01f462b80a7188631440258bc30151029e20384af044e038c115822303ce12ec0f18bb1032612c462b8287006e029c1828d0508120f641d884e303560aa41a9864f17b2098c06f83328c9f1cbc39a8c1b0e65138e1148817036a09ac32a86530826195a115c22b0452193a071c1eb06360f5c27185930442088c05680e304de0b1c5764493825204943d442a98926039413141078546041c1544c438f86045c09481250b361ea23eec26f03691ef63de81050fb91f0e094811b0f852f8e1d68435096e1c925c5c47d07491e6616482248f031f74063879881e303c45c5477986321de23bdc43519fd0a1e4068449050d1cc609484e6850f1cc40048287071e1dea143c009080e315c143473186321cc23bcc2e11a091dde11f80108e63031c082805b01522cb415d82270f821cc4635879c850f031c08287770ef21dec09780b7072e044c3c0828719392ec61158229044a193e14182930c9d1dee27381290ef52dbe1898c4285c704641714515823a1452424c31319751f8e01e8bb087d30ba41f440f7808203da271c1eb09c51f6601d8b6e8f470c246844743861e31f239ec30701351a3e17c840a82cb08b440281650fe11396224840a89bf0e5c0b3c03702cd13563468663099e1a3a20ac0db02990026004880c86f713ec60e416797c606f427e851d02cd00260048817062a01fc1bd8369082a1f3a1bdc7e309aa0dec07c82e1008201fc0948c51009601ca26ac0c700fe1e8c02a8c5102521e6220acc77027e13d457d854b0a5e02941dcc415070d0dee03f873d009a314409487ce86f32bbc21340fb81f608f2004c07f0012314402a804d0e860b84004807f18a2015402580c716ae1e8a004c7d9062e00dc03f822f045a015418784e509b6137c00485350b3214142a182d305aa2c1c16e837b06f2076c1d583b907760bac1e784250856110c25a84d510911f6609487d89a1b0cd45afc23f01a504160918c6716be08bc115810498a308bc116803718a230725a7cb4f0841338e0218ce289cb08bc116803707261392063c037045e08a4634833d018d33060248cc097cb00dc5f28c6882cf08b4114803502cd031e09580c709f132460278c908b2f06fc2cb4d0b824e30c2684c1d70131341e1b48b1c9a0b0c142248328985f01546174b0980862c22681cb5b16e534061d6857099ff) (ReplayFast.packedGroup 6 0x66c3a04c0b900e06f43f94c079032077c3c347f983361fe20e8c03f08ce115c11a823103a20e7c0bf4bd98386204a5eac74f027e1da25e7c25104aa08cc11b814d02192ed60e489fa9763312427a49fb835a27ea5d3c25304a2091c12a8a1a9743094c128824704aa017c50d4b8b83d60c6c1eb844508490b1e02080f9058d1ae601b809109fa0ae462141818302310c0008c190ae5151e35c8546911b2234045420f808a083a485cb951839223627a8541018d159e09d8c2506de159a1e6c397075a067c1e64781816e1e023e7c36d023a2f3a3cccc0d0af91de65da80c68eb7013c59f8bb5164510c625684308eb3013c3f14677875a10bc0cf8395079b0f346654603839604c439e4377844207243ce42d185c210a210ac1cd0f3103c6446860301e1083e0e5809481e303c41078c3f1119078e1bb82d081e331d43e7891b0cee223463a8cc503c60ed43bc83a303ce076c3e78b8b0eb61d6448580f1075a0e4c21782150e312e2e1e88b190a7a244c2c3830d075a10bc20d467798ea33140f183b50ef20e8c3e7890f0cee24aa2c1c5810b0614dc2a282d500022cfa3d9c39f00211ec63d987b104c522364468b458396330a107ccc3041e331233bc3ad072e19da446c7cf122e223446c4b2188b60e9250dc75f0eba098a50cc2cf05de0bf42058b8b081127ee02182208acf144c2b3838693c30e5c680488d91f2342c48a46ad8db61ab41e186dc8f9f017c3bc87cf102620541708c50908f04a450c47dd8236286a3e7c05f0ef2271c51e8aa51a162aaa3c5c845108e098a078c0f118151c263f487eb04c51c0e08d812914091ae62c384188d6f036c0a44281822a043c14082890449185e22c8b448b170e5c3e4415d847e0572143c6b70e121c0c1e186b88357186430984cb0c3d057602487ce8193032414381c502ba0b8431f415d8f160a1c0e280c900be00dc3ee8c870356057444641ab80be21f40d5861682bb057405f8ca4850f032401b8ba71642017c5178c87066a2a0c14381291376010407c82e116ae18fc30a801709030a6c068422d80aa1f8a064c0c90376017c2c5848109ce0e3c4e38bc9176206b45bc822c8b17032402f878b0b1622365d08617806e022c27a854109ce017c0268595077a1d0c4ed855714a1162e064848180be06ac0928a3c835726b409489e0834b06ac0d2826282bb21f40928898819327ec02481bb111a06b424084e7071e338c5bc801102ba056c03883b3019218341de8616890306ec08b8480820704e42c58102911b06ec3c589fb0fbb017c01b87dd09ce022c2bf838f09f20cd427784e31a06223444c8bf711791f7611f804900be00dc08b8bd50fba13b429b87cf85aa0b4c1c783350f9d2f5644c8129117d27ee5ea89fa8cd30b843344bd5976614fc27f805f154a31dc51e49fb80be1e2c5ec8037145e2f541708615025e29fc5fb89fa97ab017c5ea8a2e97b32f6465a88aa97b300dc44f8a2f17aa139c045859509ea0ef42a0874314fd2f560948a8297630e5c5414ba78f16017c455805f196a29b2240c1ad09012e8643e8bc9117d2e66091858c96e7073420384b117b12db61898ba696b7045c66e4a1982362862584c12313e527de52b812313ed29be62b8c5a8feb03e434747dd806e32740c98c828f17017c4b94589835a137a28ec2b5084d08760f2821c858f08dc5ea41e985c20ca2036c12f0b35017e5c2806d00be301c0f44221846208d40bb41e980da017c0e18a25198a0c640f38cff18ea29bc3f987f50b122dcc0c980f080bf06ec03683e3006e0e4c16a85350a7e2bec2a084ff0a3a06b40f4805f17e2177408b8481138201545838b3f03b62724223822080bf01b40dd803707260b5429a85410a3a06b43c3878b12da0b8458480790096017c59f80f512ea0b1c2238224845b0b8458441e9835a010c51b89590fa21f4c02a8b3f147e111c651822103ca07a41168ba08a3b00dc1c982d50a7e13fc0e18c7d18ee29a226fc2e1199908760f4826280db087401b839305aa14fc27f806d18ee229a241c129024a21e210ec89100db0f8c01b8b230a7e13fc03d806d06321f7428e8c55170a06ec5ad80ad15e2002c00c804b00c6018426f8b6d032608740bb82b31762120c6444b5b83d62a9c59185350a82031c54c451d964601b43ee851d006e14fc27f809116b62bc40318319015a1f443e98a39050e048c4d189f3173206ac2a94b5b8302330228ec31903762d6c6608af100c601843e887d3147e111c651851d04c533060f58a3e96b72c8c29a8541018e28da3eec06d07260f8c1d18b850376330433c842f16b62bc4111822100c61f725adc1eb16b53306193866898fb070c512406d964614fc03d84ff07260f8c01b8bf1170a045c0dd8c7d198231542ee811b00da01345f98b6d029e064c5b08c9d138133061c98b230a7e01ec5f88c7d12b22c8c29f807b009a2db40c98b8503762fc408b83e30902268c5e48a3892a70c5c181406d928e12040c9806d01d21a3c4a94c7d89e62894279803718fa2fcc0a78b6114cd0d2e06c834a976308c45d84c9d806e327411f8cc1071e008416a8bbd0a7e03a403d8bf29a0707140b34481809208fc64e8cc10042057424080d299ff13cc5fc89b297332e6464e4c2981b603fa0c0c3d1072610bc0c04c0785c2301a5b9cc2914cd2d6e0e18a6e8f93))) (q (q (ReplayFast.packedGroup 6 0x91c0fb815f036a115c29581d108ba01bc1cb81cb0d5907de037844903ee0fbe0e387fe83ef01f4037842d07a22cc40e3873a80fb074440c406f84a207440fb831904a60fbc12881d103ee094c2a68327100e01bc1238253036e01f430884570a56163c1fe86aa8b1f119c12986988b0307c405643ef801607c4596407d87de1f02037c06f00fa1db40e88845100e07dc216846704a60ec441783ad07c21d2c66285b103b6153c59587fe87c300ac602407d84a607440fb825103e23314334806f100e1cfc405875d101e163c03e84f519da2042037c1f7010a0744233846304a6094418381f107c201bc0fb831904a2074412981f1015a2bc40058c7b0212118c23483748a9b07c466244e98056208c04641f783ee201a1f7c3fd044107de129825103a207dc22b824704aa1b9460383ef09d21b443c544e983a21b94603825304a207dc2c0880a87df10b40e886e10dca0fbc2748c0704a609440fb83e310320c542a68083007e16045ae879d0ff116061d6864a8a9b310c2b9857d0a9a322427f8ccb000202343b044e98dca0fbc370825304a207440fb878d180e07443ca83ad0d661b540cd87830fee0e3c1fe87931996305c2c043ef8dca094c12881d103ee115c12383ef0c5a1e4c29586e309d118b6370825304a207440fb880103461b8c316480187de1b94129825103a207dc22b82470e9a1d2c0ef86d18a5613a619386d087df074421684e910022ca43a683930e6e0f441f785730afa2bec27f8b1100020232594c1a3009a028c3b78c07165120063ca873907261d3c5b88af501f913a60e883e30dc2094c12881f708ce115c400839f09d120060e8842d0c222d8c5be83951002322c0514b7d83a20f8c22b84670742184460386b096c71e5439c87830cee1e32372c1d108b91b861238253036e0b8412981d104a207dc37086e3980e201a370c1d108ba115c22584950da31b8c36886e507fa0eec3704b3b860e334a051c1df062a028a411cb9502f11fde02187c08cd30f4440c41d18886204c22381d116760c1c1238253036e119c22b866919a60e843fb8741072a18c2334c24708ae14ac1838253036e334c233845704a618441d083b30c650746233845703a2111c2218823073e0e4c3344b5d8b4a028c0258b5c8d370e4c31841d19676115c12384430a5607440fd824704a606c422b8467073e119c129869a9677111c403844310262e9c584c81b0fa22e8c40749f780861e72319c6370c660eec318461183463032274c0470f810ab615680d709d1183e01b8b6305ad07f630881fd0c1d23be260863a91cf0ac410b82ca908f245454781bd14d11c6e0948b088233047c38d88ef11be046447f471d83822a3a0d3c043034d1c6e38d88e711a91c6e093811d11a51c0659d81bf120d1a9642389f686030c0417d80268d472df459d41a7834e05ea350c141054d1a760218b7900e9136612f84d883fb07f4306469b85c21a661d98c6282f7056c0bd43c187821a7434c83bf0d351a761e586a087831a7435283c10d451bf61fd839e8d870f0434045cf871e1b0c2e746c98a661c0437e83bf0dfd14ce299866a8d870f241e285cc8b9f173c2fe83c70bed1b0636086c90e3a1b0c38d418980c632520c2c1890309158e64e85629a2f049c60a4d15895a317a689c50919f12db609f8b6c9a232bf45fd4bdd806e2f745fd4d0f983a343608284e687d306ec1f4811701352e2e1eb80ab03d62e2c25180ad084e2c0420240d580aa0c3c06a4b7f98aa04a45bf4b1d827e2f1a0c2c185004d127e24f84b8962b0cf458e431b810a0c6c58a471984ca0afc0a3814d171a037c08946c78d8e29d40d1889c8d8f066c0cf88b28d8b119422f83748d870f04362406f863201bc57846c18d821c6436183bb0d8d1c661e483c30e311b061e583bf078a1b02517c393072e28ba401c133100534260268cf3806233ca5d7c02b175e1d0a683c4270842063c1d94d038236163427a8c9a87cf01f41b4831307cd33a619e8d068e4307bc39048038612075c674472b9006320a378c6f30de21cac37a46f3896a1bca5d6c1c11759328e0e28ca29a030c1c6774c1f816e307a11dc475047533fe24f830299d7013457b40d5884e10840ed83ab01a9338e189807f0a5d337616a855f0701335e0ea8408972310845a78b8c887f10fc5c84c33886e077c595464f8882193a5e3c31518652e9622480c88e2f0b14220865c83c70e4c1e885750a6e14c40f18cda8e2b07045e34713801e2e92376c7130dda1bbc26887168ddb130c26586ec8e271c4c37584c50e292df60e08b7c999b33dc55b4aeb999e2bac665c42f075a0f44186841a9773316c0f8472d8e561bc437bc72b0e591bce37b86f10e561bca37bc4c70996130c37b472d89a21cb2395c4d309921caa379c4c709821bca395c4cf0e55243e01b8bb905ad14861c98397121d028e29080a29983049c5ff4ca5845e04a460a85630002327627f8c5299132bec5884b3582662cd2636c03f0f452e8e0e08cd709fa13ec15c8b1b17460ba46364c7d805602421c6c13119a106360c6838d076508ee13380c1047505fe024823f02fd037606d80dd015131d6260866098b72cb415d80a8987f048c0454c19809a33aa11ac253048e06dc60c417d846a08c4024817c8e83067c3a04c19846a08c402381d502ed30360cd873a8e83) (ReplayFast.packedGroup 6 0xfec1c784e7046a0b5429a853b15f62c6c1c1833d109e2334470859111a508d60218047126e214c48f844107f6068c0b88634844301940fd8469048e094c11a81b704420124291875103460d1c3b28773067a110435f45238f3e2f9440740a3926e23dc08e8904800310cc0e080a303be000429146699a221772119c275046508e606082388c9b09bc10d8a108c9711e41cf464991b6049c48f42eb994e0baa159c2b3056202b2133c2b104260b2a11cc267047118ce210818f084d06360c683b3059e009a316c62d0d462462316c6a30e01184627c85391881183602f86a48467061c119441f833627820c8c3b5083e06445784547896e0c441d68547018d166e1cf86c08b1f32c457e8b10888b1114630457d849a09240a6457587f210041814481890203322b5c13319a1159e2058551895e12c4173454d8886102a280c40b081212a41c78cdc88530cf41bf85590aba14bc29c83cf177e1f621f0cb750a6231641c0432d86d2338a113c00b04222cb20d3c4ad15da345207ec1c101fa15cc2be8afb09fe2c440008cb082cf0e1c0ed84b5084d02e62b58590814f070451e81bd144a029c51f8037017222446028a36817328fc3e987d103f6010c170842912b207cc0ef8648814f029c1c781bd144a0c141ce87d30fa206ec1eb8443062e102c51c84af197e0b9c5f284e71346012411f80b9022e048c06989f3065a2d92053c1bd0376117451f80a7063228dc6178958814f289422e8a39014e12bc0b38891147e0f8451b416788ba069c0b38501147e07ec4ac81f303be0b843244167948228fc0fd81f1097633144ac81df0c9a12dc51d40a7844e029c27c84ef0a7232dc19a833d134608fc5a580f902ce2242053c0370fa61f440458c6718d2045c4f989a30b361a3c60f823f02fe029c5e6450180b6316a23dcc5b029111761828b128847013464185011621105e0a482bf0846109c1c583b287df0c5c224830517150e9e3068619040a184a1d0c2730a550bb615a8b8c84870aec5d5423385761cd2073c47b04da090a070c0e701c1086611f80d082cb0864403806f08ce115c1298251048e09540b2823305da1d5438481c7039e0e945e142ed8466059418c83a7006208640e2880708ce115c12982470eba071c1d281b5074220fc1f78793033e2122119c2370466059417b825504a20c640a6811505da201c06487d1063a01f42a8845d09cd059620b846704a615341d983a70432118c12887d106a60d741af8aef101600c4037825304a2091c12a8c4f02ca159c3da842107ae1ec22b3c04f17a208c411b80cf01a2045c0248d0f0ff9105e2a6846704a60ecc0e2880700de115c123875d038e0e940da84168a9b0e9c0188219100e01bc12882550a9a05342b38c790e9e1d545ea876900fa212435383cb0d51159e40382190a9a00c4064830500fa117416a84e70a6a045c57d8bcf0aa21df43f285910f7d1546094811b0f8911760e2880700de094c123838f0a661ad422e8bc103691536037825304a2091c12a8b0f1a0a01f41838709106e1db409484e70cda0f1433743a7838a1cfa1d0c06f08ce094c0e78bc30766105c6824219838a201c10c81c704a6091c0da846708ae0f8c1d3806f07660e8420bc35d0d810e86037837780fa1ad210ccba1100d07461e883150aa1071617081d1082201bc22e846708ae08641d28247038908664038bb5035a27da0e8c80b0fa2204440381d105c208645a2876e843334043ae41f785c234020e8c80701e21e1c118823700aa2fec28184f703a2010407c80cb03d3045c60e41d198ee17743d541c58a561b220b2c3ad18361a041e5867e82c712dc2b34161860e07a2057c6f30e5a1bea03ec457048e14aa037c07d04a609440b181c5088607c440c806f198a202c617878680df01bc0dd816300fa05846058253048e08c40db8011071e0fec2738117015d058e03e880702c201bc0e0881282c3094c128824704aa05840b18a1b00de01f40dd8253048e330c0db81650fe5071603e880682c7058403781bb00fa1fcc3ae8cc30469058612381c504a2110c03e806f0376094c0f8845d02be06c4119823105960a8c1fd816103a21b8a0b0c2310c2205840b186ae83a30714221845d00fa091c129815f0362115c295825103e233143a08632838b204c03e806f037e201a03ec07d0eba01bc2248bd90892118c22b84b3089201bc0dd823304621fcc0b2821b05450596233845704621eca03ec44908ae119c0e383a100de06ec1298247198606d429584470a9901be0b2806f048e115c29581d10892117403e8467075a07dc10c81c50742105a0fbc3270db105960b2806f089220ba0b2c16500de0ddc07881f682cb01bc0b2805f0ec10596037816504220ddc578804b00fa0f442168b3f0a8615d458f416587c6119c22b839f00de0ddc0788253048e0c641188165036a115c29581d10a9b117420bc32718c50dde03e806f03a2119c231845704a2091c2a6844908ba12ec295837713f6330c1d0858f0c5a0e4c36d86df0dba105c26486d3042e1b5a1bbc06f06ee112422b846707420864123852b04a60c9c34c462d830220ca1bbc06f0432153402183768c23091c22b852b0d621ba41e186e68a9b01bc22481f70a9a163e064876c8a9b01f41e8842d166201bc22481f701921cda0fbc46708ae07dc0af83a504a6)) (q (ReplayFast.packedGroup 6 0x942dc814f0b66131c011414f804a0b3c0a7847d0df9053e21585b500260f242d64023840616d2009c0250b42004c0fa85b9003e16cc01280a3098e0c7200fc3270b51004e2d082cf0026062c17740138026053c57f8024803700dc270401385fa004c00f801b05ea008c319818d0841009601285b683ff132c0ff421f806e0b52101c477074107d615a81f4804b12a401240b1823602c20ffc42d0ded04060898118804b00941938202804b080c215823b004a028c00d82870562133410f82290bae09fc14885d903fe0bec1af85bd0202171c38285930e3108a6158820301461334114835f0b7908a61588203014600942158287069e13342f9821f091e07ec0b2823b066611b424382cf047214a42aa83530be20cac06083410956177c1148451073e17d211cc2390781087e05184cd047600942158287056a087c16542b1885616d2101c42b0bd6080c05184cd0bd10a1e30284cd0c01080e215823b0146080c3268286840710ac15885c9075e080a158c42b050e028a0a0c14113e508ee15885a682df0ff40b783a2804b00942db82ed0145009620780a3098611e41ae85ed047600941ae85e484770d7411d83550bc108ee24b848908de0d8425e83510b7617542f1832b045308a41cb8391089a08ea207c35d0bd90ac620785b6804b0ac466c802488f30d742f4440f881e10ae1ae85a885630ff41584423857e2bba207c0a3099e16d217dc2fb0046099408942b1859e192a0a7c2fd05ea0ac428e41018202053c4f9440186ba0ca21d7c2cf075d0a1614285b087f7173c200421f859e092c13783b3043d0f061a985f0875f10741d742e7891e1264173431d96a216d2177c2fd05ea193413788e708550bb626085b4850f17ac2f684c10bdd0a162b385a0804b0b3c0128013081e11e41d2421f8bfa17e41e185cc840717ac1e185e683ff17142e084cd0b85028e10f83c1050a24fc0ff8a970892080c1e0828510aa00c410f893f0eea1dcc55080a305fa0bbc16682f50812102c50c838f197e126429182ed12810a1614281ff152d0a1610f8aa1050a111c2248ba503220a1c5744285843e0b3c00d82f5050a032457880a90b66164c1db8ae90e0a108a142caa103f60594142804f006e028c17e82ef059a10242058a19071e0b5429a8541167e0c7465f84990d022ad2142c203115d087e10f805f07f5099e09f8bf4843f2a8410183c1152e087c5858854843f2a5c05181c10b45080e10180f107f60bd41708d050191080e1708a970146004c10f881b103a0b44101897703e62ad40ef85d2843f0b8405183fb152e17440e08ab284070bf417785510a9907fe05185a90b460c9c2d9820303fe08042d385a50b42054e13782668147087c1e0893d0902167410f83c1126e24bc3ba8773120a004c2d588d105a221540188ca11a1613c4472851b050a23dc051813b02a516ae10f83c1126e24bc482805517fe3304051828511c912062ce821f078224dc009802301d21204472833d0b55167610f83c10026006c2ce88550b9603a417080728b970d5c10f83c10b3a215417085ba8b3b0cd410f83c100620b4c29f807b0b9623dc2ce83c1043e241417d8013004603a407688e50f0204bc60745cb843e0f04482893700620cd4169853b163604741b6837e8b3b0f0410f8c91125d087e10f82e10b510a1617d801300461e04097828501a5087e2ce85cb043e04dc2fb81bb191e13ec28d84f90a72004c0118c87066a230c0948bc511021a8c0a945cb954217dc0dd8c8f09f214e427780370026008c6278ca1190e0b540748335090204144f5459d8b3a1a640dd8c87066a1a9c2e58a9719ee2f7c51181d313fd1a9e2ce8aa10bee06ec64784f909de00dc0098023189e32844cf86a381d212022cec59d037633ea2cec5f702361a8c1e081350b391a8e0098023090206ec6478aa1006e13e427780e9194203e44574699954206ec64784f90a721a6435181d3176625a2351c6990376323c27c85391882262234cc5f70376323c27a8afb006e2fdc61b81371416087e17d821e8bef06ec64784f90a7217dc6208a628bef06ec64784f90a72074c5d98a328b970734078805f1195159e1e185b489cb01545ee44238b62104c2dc43fb923a0f061fd8b3b074616b41c983c0880317d42e583cb0bed0fee00987a2863b0bf417a831c87f316545d783bd09cd0f061cb8a8a86670bf417781cd0acd0c76642884a8513068c2114287875a16c211ac19f0e55087e011810f051204520bac305039213920b8c1ad00f101f61b4837c801b0e3c1fd847d08060fe410f800d02ea1a62023c681075d003603e8049008605c4023801300520034007839b07f2100423e83fb09520c74181849b06ce0d7414383c1026a04241468c73046a2edc41a87491a1e20aa143c11906e232fc11a82870fc204943d64287825604a43cd42358ece1d5c40b875280fb0fec0b88235001e0e6c5828cbb075e0a1c1aa835100fa0ccc2578cbe8d331a041cd83ae8d030c5c291c633094610821c1c33d101a1f6211ac49104690bb63bc82d4846b12341434221834621220bac40308fa0fec1c78175043f010c0b282210e7d05d624c848f02ea004c006800b07f210042018cbf1672254c17b8371171a0bb413282bf057a1c84150811702e2100c1fd821f0092010c0238013005200341fc84010806) (q (ReplayFast.packedGroup 6 0x157e2af8c2a8bdf0e4c5f24523862e0c1422183d70783148c1e082008bdb0e5c48445eb862e110c1eb846f039a11722cac31708860f5c2108b4f15fd1636256807c88c3115423044ff957629fc38a8bd28247281c557812306da12b45db41e98876069a0aec1e90a7e00c4026806b0b2a13b408b84f702ba2dc20f4c4ff03d200c427f807b16e2320c5f981bb0b1917a6018804d09fe01ec5b88c1d17e601ac0dd81170b1a26fa2f3c0a717950f0e386870707861af22f2ca45112e342452b45e3810e16b400943ed895a10ec1f643cb862605046498629079618aa2b8c1bb0ae1178644c8cf71125177e05284f48bb30c1422183d708ba0a7c20245d7862e110c1eb85d508de074c28f45d58a460f0457f4175862e0c1422183d702ea11bc2024571871e1172052c31308862bec2a580a5070e076c25a85708ba730dc56745d183822ac22e7c5cf023a04a447a45cf8fba24d22e6c139027e287a2e5c3270c31172650e800315a5171e08e87cf0ab7156c0ab41ed8c521884102862480ef07b423680768b8b342443945a78b4e24f22b0c561185515e62bc8b1b0f9d170e39385fb055d170638e8b8482bb06ec0ae45bd836a1b022ddc9a7045a26822dcca43045a289a2dbc9931a0627422dac1290c9116ce1fd86348b632bd467345ad86e20dcc65f8c5688630e6421845ab90e21a8444145a983961cf22c6c0e90b1908a6096822881430c4c05042f785fe0bda2b8c31718891116182844489b3092c26c451f860a318228cc3051781135e1b88ca881c3007407042b5860a0ad221bc43909ad0abe14884b285131584218418d80620a220c1c13f027223c202cc397007a0eb418683d1085e160c02c8ccb0fc615c420c851f055e060c02b818c848b10d428c41f983f208920f0cb33086e091451240598b06332c186842f075a0f4420c82af0fc6015402c81e08b070e4c2c145a7926e195447245a58fc6235a2d1c0f708d915566638ce482a305443034223993604e42aa41f983f2088a2d0c19d1839167612e87848b2f086c10144a782823062252c4a5094d07e639481f88b1b064c19d44a7894e0a1a2c3c59716d22f1a2bac36d023a09fa2b3c80d05ad15960e0860e81fb070407e808c8aab2bf45e343418682140a2a8c1df153d0d160ef8aea81fb03f427e424184820d121eac4370489023e5d8808e87a716344f940fd8b0e03f2050c14101410ce61ea83d3067107460e88b1c8a9f0c4c244450985320432244c02b091110ce0158caa88370c4c0a740e18042038207ec43307a2077c18a80fd00020ef420d41d18a1207422a6c03703821f0c6584529862a304228ecc6b169a326a270c037195512e624f84b909420a1a24bc1bd092d0dae34284c10d110bde17b8b90867f0dac19f419d81120672040c08116cd038600780e089b3094c26c42198092086219bc48b066d011e1c4804683a301fc0e844d984ba13621a1c34316b10efe1848cd6865f19b433783bf0cd5038619780e089a7138433840e181c20d32267c4cf0a3a1344269868a8a3b197c26686608993196c33d84c90cf91466342868909821a1a176c65d05da1a1a26ac6130c36132430f43c7878e135426984cb0d19135634284c90d11133e3438685099e1972101c4d5040631d432f45158c7223bc31b44f1857e0802270c66f098219ca1a2c345019d0f1e32e865f098e198a1e2c3c503eb07d41e583c70cf50aee15f82bb084d07fe1a18cbe815f1bcc05786f103fe133437c44ab872e09fa251c12704fd126e076804d198112662208634892f32645b84489809a053a243c19b0c9d11ee23d80a88903146428b851315f6320213fc7d90abe09fa23cc44f164111be07183c115de148a236c1850361050609f8140867f12ac1c0433986720cfc2b240bf817e32da235c1290b2911360e9823f169510ae071842a868f11fc401834688571b141ba84550749107e14e8404883b02dc09780d2881f0c1c59a43fd83962bca1fdc7a907961b0a1e2c6350c620f1431b43e1809e0f260188c3d05a90f0612b84a3169d0ebe19e8af68743070445142c397b60a1a106cbb9165906860d082c304190dfe0078c9686b731fc2a1434183760f8211ac031046a26f2199c0f112dd0cc64f68c7110fd0cae2758c90863b1fc4281431b95822ccc53a4303911631c450e430186620c0217ec12d17d10bee599889a85eb074c3bb42ef983e098a176c4c50d110b9e0768b6c859f003c6234013802615d2166c0131751090e009824281c3004c07041858026061215ac01306350ac6009854e8523004c24d428780260c0a013c013004d0a160e08a3484ff0cf41bf426787c2140a122c03d083d00be017823484772e6c10f4239814e323a114c0b7008a1f2c0878c1f029a036c6074203898a1324345400380aa0c3c28a800317ed08060098b8d19fe2bba0fac7b90cf106760ce811b12f906765b589f2831b0674122418b81a60d6c065414f8252099a051c7531a161daa012c43d085e2b0a00fc24704a2007a011c1df006e2f8200fc16503f60b2a009c01f0146004c01285a70b66008c26985b508ee0b9c1288afe8047028c00985a70b66132c2dc4013804a008c0fa80130326053c2d9842b083a0a120a7c02500461264247801303260b3c166842d029e11ac23e847707f5053e012816504020a5c2d140238146) (ReplayFast.packedGroup 6 0x3e4020868f025e033419a8917027e241c61c85351892244a03ec85103f60594223831700a20b8407c8cef197601e45ab82f3035206bc0d6805d190a098c10e852107460aec21382650f0223e40c1862680a7083c028c05300fa02cc028831708860f5c2eb845d03762dc427a8bd713b20c4c4eb8489134d01f6059805300a2110c1eb80bf11c226ac1be89d100fa266409c89d900620c3c5b08c93071e06641df89b880fb0f5c182831701060a1c3d78443190a01f401789b8817f02cc0298051017e0c4c01880f50282324c06a81a31399035618980310282324c25385070ad20c5c22183d701aa12d40d189a5100a264a07ac03107ae110c18b8c85060a021c143837301ea269c46e89cd0f4a21240cc807d136903d61eb8305062e00c42218bd701aa13ac29a8c8305aa064c1c7845d080a17fc0eb844311aa236c09f842303d902fe18980b300a601441eb8443062e0df446a88df19f204fc1b485050a0e15142b48387096a10841d58cb311b902ce02980b300a22f2454c831708860f5c5eb80f50a6a02e605f83f88167067c0298051023e27cc05980b906fa07dc52786a1149907de018831708860f5c5eb84eb0a6a2f145c38a44817327cc48081190171067e08f8053009a01440cf81f706fa29341d78a4286fb0c5c22183d7039e071c237845c83ef0144029811f11fa067e1eb8305062e021c1438031088632145eb84eb0a6a320c5e287df11fe01f40cf8a2a823f014402980ed01ea00c41d482e7159503d618b844307ae07da029c05300a20df407a887910f621bc09f83690bbe31da07ac051062e0b8468283e5023e307427a83d3023e307427d851b09ea02242db80f5133227ac09c815687cb014417083171a0a0f5c1828087050e0dcc1b883e507ce269c1b3803701120f5c2218317190a0c140948c77176e13f427a84a90a4a03d420284db0f5e27ac4e88cbf0376121c4dc43e780a20c5c1708d0513ae0f9602883d7060a0c5c0438287006e110c64283e513460154187814f13890f963d589df1352273c27281bb037a16b44db437d80a60df443c805100a621ec43b886f027e0da41eb83170626110c61b85070ad20e1c25a80d486fb01441eb8443062e0c141708d0518f2236c47088d511be239409f8369014a145c0ab8527050e0bdc46e83ab186e14142a2874281eb0c1418b83d7027e02941b38287010e2d042df405380a2014c58282e101e905d618b844307ae17ac0ba85d50a3101f60ea85ac80a7014418b844307ae2c141708bd70a6a1f52028c053138e014c028804d00fa0f941be855714b90df6026809f0cd2032452485e7153901f603e83e707d20cf4675837c87d300c403282e70bc901f62238d01038e0e8c1a9835d00fa0f9e52e8c2315b501f601882e714ae28bc531833d0e1e1c44266807c87cb00c449c82e712050df6524849b15890ce62af82d285d312b421d83ed07d20fca029c053138a014c1748050865730d467c42e980620e4c16a853515f633e44d1405380a2014c17485ef00be342455f42e980a6014417482eb9a122a42174c05100a62a8c223833d05d2071c68083a30726308c530835308761c3a174c3a9120107de5eb832a80a7014c1f381a780be1702029c31300a200c403f8053034e0cf41b481f71a12126c51a41f7888e071c68083a307260bac1be83e506a61c3a0eec03105ce29120d3c03105ce28e2029c051122a126c47c405180a60144455405380a633dc0298051013e0324451405380a222940d3805300a2171443a41a780a2224402a88a90bea229a029c05110a2014c43b80f5917222ec685889080a721cc1838083112200ec1878447062e01fc1c982d50a6a14ec2a08b1b0e860eac17b8287079e14bc453833d06d2049c61588c880a303d402889a302e2014a0b3c313027e0da40b38c4c80a7271c67b8cad139d014607a8051147a05c467b8a3480a303d40b881a7153a07dc2f781c10bba13d457d84fd0a4a0ae40928acb104e20a41898669189a10f41c98b1f0342014402981dd067107de55b8ab9067a32920d3c0f517f201543348aaa82e3027c06440f581ea05c45f58cc303ee069c4e982e1135a0ba44f741a7860e2fac66184250376045c1708b03085a0a7c251855b1356069c4d8455b99862fac14a8b931395128e54b89d1034f0e4c0d34425939e0b844d489e505d30a540f241f782e2330c5f580f503ee0ba45f5811719860b8414a842518622972212c33d084a128c5698ad9027e156c32a44a380aa30540f28ae4884b342c56242e995820b8414a8a5703ca2b7a0fbc17101ea07dc51c8cc303762fac08b842500760e4c62582e904fd10966188a4683ef07dc66181bb060e0b84581842d072615dc17484a283ef0b846618beb052a2a3c55481e5858a19620b8c8d902e224ac481893300aa0cf468b893882e323e401d81e502e20cf402a8d17122d0796493805507260b5429a8afb17f624c207ac0f503ee235401d88ff12062404482833d0b1903d60fb88d9088e0c5c1708cef05e603d44998d0b127103d607a8171924e24a40938369072609fa07acc85007607ec0e2839305aa14d429d854116361d0c2d383ab087610945a786ff03ca0e8c07a81708beb0cf468b45f3945e1f221e9c3d3135517c609f815689bb223c44e88a1024e0cf42f8433989ba0ce448745f18fb2))))) (q (q (q (ReplayFast.packedGroup 6 0x38424a8364804303e411f868f004205fc1c7860f121e1c0c053402181f2008467a8bbc8007000407c868f033a000c600844c800703e4347838f033a139a000c0fd000206bc0a681c3146a2a3c50080031519070e07c868f175905360d7814d006e2924560814b158906be000814d01fa03e404481c1014e088c504868f0c590006170814d01fa06bc0ef8023191e13f427a852515f62c440258b3d03260004103843915b106be549857b029b053408180150ba1053600a8a3f035e323c27c8539002a05320d7cc8f09ea2bec00a84e5189a154455e414d98822b8a07ec033137e00dc019814d01fa00dc01980550b1e271a0a6c015029903f607e89da830b26e43ac89d882cf03d460d414f830a059c0d7854f0066270c0b38185035e153c0a780b3009a2f4453441af829e059c02681af01662f445124185829e059c0268033138a02cc5e88a6a829f053c503814f02ce27cc2a78a05029f059c0a7818509ea2bec2948591147506be01989a2830b059c0158c3f193628e20c1c033137d05c61b48c6e82cf229402a814f185a22a402a8bfb1121053e00a8aa7014a059c00a804d062600ac0a78a3e82cf00540b3812914bd059e052801507f22b520a6c0331391052e629814b09e902e658e8a8e806705340ba817102ce031c2a185370066152403d80b917e505c60a68891029a05d40b88185029a060c51b4185829a28dc1708015030a067e0dc8cf0830b0b8404f807906c22e9435a417182ce05340b88175030728d4053802282eb005451f4171802a0e3c0a6817117ca29620b8c171089200540b3838f029a2f9452d8cc90ef5059e0a68a368297152c57d8315029505762f88bfd17f505360a685dd09ea1504667815d17922b2a0aec5dd09f62c6c27a8afb027e195461b8a98829b177427d8b1b09ea2bec00a814d027e19542e9414d802a2f2456e414b86d204fc19683b9189904e60638ad2823f005454f4103802a2a5207bc3d1085e151a07ac1f519920fea06ac35b167d029600a88ac814300d40e183950b62024202bc2dd05b2015c19b408781da0b145bf407782622faa028c07f0626344c5ce403d816e021c0208138802b01dc22380a1007a110c02880bd002a03dc55d8a51159a040c45e4015888e110c00a8ad91576294456680e5025213ec28d85f115a5005617080f90082111c01b839309be01cc00a8713030a012c0528565066a03441358219036102965218ab908362ada050c07701aa00f422383170886014407a809f18822fc40508535022e029457d8541160e30dc3a181db026e0eac2aa40a180aa33dc620853515f6028454840d580ee00f40288443088e03e4170804101aa33dc3898aa501ca13d427c85410a720b6c65b8349066a0d9425e80d081ab0154187803701aa2924560814f1589035607c84f317e203540ce407780ee014408ecb0506be0d4c086c30507ae175c22e84050bb21fea047c12900aa0c3c03f813f06d22fec1a0808e81cb31dc11c4077821a01dc0b281fb01c9043601e8077046208dc028804101f20b1c0658335022e243c1c988128207068c2354077823e01dc07240f799ee22c45918cb50a7e17a453940e5807a014407280f7117a2aec02684ff0346057207bc03d01eb0c3c07a80f70bce178207bc055061e00dc07b8129029e0fe446240f795b6088445f40f5958a2b0445a848914910396072839309ce333467b81291485039618b809f18822fc467b8535023a067203bc051007a047c18b80e500ee29445668c7709ea03dc569407781ca0c5c04f807701e903de2a58afb065a0f3c0b340f581ea13f427a82b915f62be42a5810d03822c9c17283cf01ee29344f98b99149d03de07b81670206285207bca131a062b2a072c0f700aa0c3c01b809f00ee0394352814117e903de04f8077029503563478a6480ef0b8418b80f90082021c05b80b3025e029407b80d5190a01da0a5c61101e904e6097868f0b45047e0b8803c823b02945eb410d956e28345cc8ab881eb00dc65885a081cb29742e48ada81ab09ec15d810c819b045c19a890e817f0c3c64940b38d1e0d5c271405388fa2d0a01ec05100a6200c0298443007a00c404f80cd028e02cc582835d017e0f2c48040bf860a0c5c22183d70306167c1e0845d080a0a5c05f40cd807a014c182831708860f5c032808701662c141ae83c108ba101414b80bf120a0f141e3852d040102fe05f89210e2e24f205fc03103ea2122059c17500a700f4059805300a2083c51e8d091469014e059803d00a602fc1758aaa817f014c19580311092068c54940b391f200f448b8cf90a0614dc5918918814b04bc5e782ff00da307c0a6841504c20394120834316ed01f65918932807b01f401e880300a100f603e885111f20b8418b8d0500a203e401e8917013e02cc0c1814705c224541b480a50a2e02fc08b85f1123902fe0a58696816703e4020831707ae110c6428305010e02dc0978287090a032c5e782f705520e2420f845c807b0c1418b844307ae0144490891f12a204fc1b48287014a14d42ac803d11d604741c084a90a3e10140e9842a807b010405b87f5025e03344848335007a17b416b407d80fa0c1c59a805080fb01f442888f90166060c05f8933124623cc49c8369023a0c4c2408157127d02fe0598183122a244447485c7123902ce48c8051016e) (ReplayFast.packedGroup 6 0xbc0008935126e10bc25b808f124d009601e80510102050404f814703f600a400a802f0172009446083931986137c314816f0c4d02e60ef8029005e02e40658a4c817300a40a08307005e07442c3836f19a627e2040c051060e3352033c04d19e600a202cc029005e05d433b8a4c80a3014403340558e8a1d1c02c88b880a300f4028808100aa01340768bff022e16a202ac03d00a2015400a802f168a230202acb45007a01440408313005e230c0b186031111014602a803d010200a4017805103ba22cc66180778376060455b405180aa020458e850509de01440268b8880ab005402a405180a200f4040802f00ee02e42818513184a281205cc02f0171023e1e883ad0b061062040c02f1385014601788a6805300a401788a700a231b401e4029802a019c0408cf90a0a13bc014804d162d020602a8029005e1d645654067805e28e2028c02f154900a6028802880ab00bc5534051967600f60178001122900a60148001120d00a60178029150600bc00a803d18da227201ec02f150a063453a402994da00bc515802f150200f424e802918e200bc173889c807b083c4db802f80fe00f41838081005e0c5402a820f038e019c028808f137631c40e78be7089221c44dc811719f20da413340c587261372028c02f07a2019c01e8055038e083c040808f13720144062408f811e020424d80c580ce00f402a81c7041e2d1430185aa811f00f402a81c714d6019e04780c500ce00f402a820f005e279c01c833d072e0b5c29a8541199e2b4a047c0c5007a0154107802f01020e544e281270aea0cf404786031441031604080c5063a33e2062c067007a0154107802f062a01fc06280e1007a2d1402a40e186d2265c43e40c5810202fe093814a80cf00f402a820f005e0c5400a830700fe31c40e78be70892045c033840b080e0f3c24f8cc9017e0da4062842901ab21dc5f18880818b014404040bf810200f402a820f038e00bc05f8c230309019e01e8055002a027c03340bf807a0154638802f045a22ea033c44917ce073c63881c7053207e202ac055005e30bc0178055031a00bc02a81df0102019c00a803d013e22ec56b8cc317d60b1414a81f30c8d0276022812d04520272052c0ed0189023e1448c2a80cf020409f802f002a00f4183809f00aa077c0338b3503e6188c0a3857d16a6023c61481510c8d019e0408055005e04fc0ef8015007a027c5f581f30262051c3114055807a0c1c02a8b35137d0156546805501aa00be00a802f152a00f40e3820f002a019c052887f13d20cc44de8cc317d60e640dd80fc814b00f4040801500ce0cf401d81271a16231c5738c7106722b8a033c0bf0102126c0178015158e00f4052802d009a03b403384ed0a2613ac57d82e30c06287a05fc0e1017d02960c9802f002a020405280fb116e137c5638d0b13a903ee0528015007a083c07d887f0662330c5f58393037627a407ec11703d227c207dc0150102342c55640e1807a071c1078015046902fe040802f002a00f4563849b00a2275440187bd15910296052802f0205029600a8081007a083c0e38c23195d00be05281a301c2047c0528081002a00f40188d09005e02fc4248ae315120bf42e640e181c2005455640e18102029424d80151391029600a8081007a02945f58117153e015455a815d15590206070817501f6020418a807f03c6150c6678a431a122252040c17501f60f4418a803d041e071c2dd80810c0627ca07dca3d01fa05d401e80fb1486083c0e38be70b7628a408b8a4f02970e5c1b4827e81f703ec07e8a3502ea00f410781c70b76013406a40fd81f606340ba40fb9122038600a8a3f01c228f451b803d18e2330c0ea81e10b7103861c98015147e0f4401e8cc3037601fc6738573181228ea05dcb2f0175033621c872e807b000401e8015123500f6000891300aa23e418a8917027e00f448e40cb8b06332a05dc39319b5023e0988b9e806702dc09780fb05dd008e4e989db079a071c4dd401d969a055a000c14f0046005401989c90046005454f8001013e03240008589003a008c00a8449060a02ec518808f151102ee00a8a3f006a3264629401d8046000417080150066027c4f180410b1203e426f8a850e2606e41cb80c9003a112425e832e8047008c54c8023002a0004019809f05c202ec4f280c9086a112433640bb875a0b8426f81b90cd5008e0008033004602ec0658c7709ea15040198ccf13b1032e0198001004602ec170800116ae012c2c48c7709ea15040658b3f14f9032e3f18a9a81770b844d5858916ae28b402587e3149d008e01180cb146d00f65fd856d02e1008e02a80010066008c06589b10b121f8c5194023804600f405d80cb806e052a05dc00105c200cc04f85bb019206b40e4869c807b0b8400a819f09bd008e21a83ad002a332425b867f064a19fc34185af063e12e2010cc2702e1000600a80330002008401e8183139200cc01181bd136500f60108033017600f44df40bb8042005401989dc807b00840008033186626ca010c0f90002137c01e80150042015405d80cb185e2992065c037002a27f45fb8a3081771f8c5ef8a94804300545338a8d18662a7a00ec0cb019a0342000c0010066060c4e08015006630bc4e44003846e007405d82a90585000600182e1000203e40e98021066a113410c839d059e)) (q (ReplayFast.packedGroup 6 0xbc014816f00ce060c09482c50882007c2e58295170500a601b8029029500f667b844300ed00be0d18bcb0ae20f82014cc05013d007e2eb845c800f119c22b8165000e0c141cf801f05c20c1401481fb00de094c12381f3056200f2014c43d072601bc33c401f8e7e0594129824703f606dc22b8467000e0c141cf802902ca094c128824704aa33dc5ef87e9106e1ffc1d4817d0f61001e0148165009a0b8400381ed00b200bc028818d191a00ac0d18c53020a0f22003c25308ce0ecc014808902ca001c18b806f010a0bdc00f82b510250136003806f160500f60d8837680530944129824704aa286c0b281fb000e0c5c037846708c6115c1298251048e0c1c0b08329036e0d7457783b31a0e0f5c2cd401f88ae0f8c1578b09048e07ec12882cb00de1d543b2843f0ee5001e12884630976007c0f6803d005e013425b8006803f094423184bb003e206c3e8816500de094c128824704aa08c40fd82c50596033441c836901da00a419e87b5058e1d34090876f0a3a2dfc3e380e903f1048618c830708020f1a014c839058a01bc23184570dde1bac37684c309661384014876e81db20e4037846308d20d5405784a912ca13841a3876e803f007c4218165108210e43f282c51705001e0378165003e0b1400340e38002052a06ac0c9029d029615e8200811f00a41ed830903ae12bc2068b3301c5020e62e84bb057a02b2014c0391666020c1ec83d705f232e43d1813100162bc462d80a9026e11ec25d824d04ba036c12c84491a0a0edc65c8131022e31b440181d707c606d4112835d05820a64203838f024203d40aa808f1392342c0148a0501da04ea047c0a5011e03b406a8028811f023c4e5415582aa02940bf89eb011f10d4047417f81da00a42ba830282ab2b744f48575143d035668580d4824327cc0908155054e296452d8be3149905564d889af17c6269a090ca55024226aa047c6cf0d961304366408380720c240418319050e023c22a846506e205520bac20d00c205242c0415580720c643d1800b08f609740ba844902a905d60eb8b3306120e9420441558632110c10640e1804a2302047c309010600e418c8287197204c41ba407f88560a1a01cc03903ae11740418522805b049c19e86550aba13bc285802c8073052c01c820f025a00e40e3820f18e2180c03f808f0386060c0b783970ae9023e01c8603028200542868d0b035901fe047817f02ea06bc286807e807300e40a380310346306c09f40a58d2a1a4420986928073075c661809e800f10e437a400182aa027c00380a5033207ec0aa815f03660f8c00083a30c6100b601c819901da30ec0164007814a055400381d50cee0382003c6030302083c0a08015038a049c0034181802a05040528399041e15d40e885790861001e1078141002a05540e2833d000e06b2052c22103020c1c2b58141002a05540c781c3044602920c7c3070ad6050400a818f075207120c7c141002a063c111c3930ae9063e183856b0eb6063a110c307071a0602003cbbb0ab2157457c80070a162e5c0e1802d038905561838155166a04b20aac221067a330c0dd8beb022e0554050422180ca0092099c13317d508762a5859880a71c2c02986fe840f11fc15741f9825e033a003c0070e6507de0e0814683eb158c11741558ac20fc209dcc2502760552000c0010d7507ce000879283db00043c841e9800221a20f1c00110d50786000898283bf00044bf41dd800225720eac00110c10746000894c839f00044a541c58002250a0e1c00110b106be000894e835b00044aa419f80021e220c7c00112910636000878c830b00044314183800221920c0c00112c105fe000885c82eb00044a2416f8002216a0b1c00112bd0576000895a82a30004426414f8002233a0a6c0011315052e0008974828f00044b541418002256209fc00112d904b60008946823f00044b841038002219a07ec001130903ee000898681c300044bc40b980022602052c00110ad02860008976813f000442f409d8002259a047c00112ad0206000896880ff00044b1407d8002262203bc00112e5019e000886c80b3000439c405580021dfa028c0010f1d01360008796807b00043ca402f80021df2016c02d0149009601288a7005200044bd8821038a0b841688a4518a200fc02189cf123e29d4092802f01422b02017c00112f6071441082d1008629d41708c51139e00fc5228585063202142088305065212e454b8397157e0c4425b8163141e00bc084828707ee0fd442386de805f00044bd81c510420b4401f891f148a0b8462889cf024a1a7a014c0010666229a012c8a7002a10440fd8cc500b60c6462d81f1031e2a641d682e10cd500564b78001804a00040148015005e2b741a28aca804b000400a802f15ba00f40178025009a2a3c01781c71456016444b4025804a0136000802f168a2afa012c025005e180c5474025805200bc01288890eb6284a012c02f004a013402881c7116501460148c350a5101360178a75113a083c60989b6804b00a401780550a52140c29b8b190051000601280670052013401283e3005e000447f8cf90a0614dc03e404d80a2083c1838025009a0c4c0148015005e01fc04f8ac3148a0f4467c850316de14c45078367013900960408051041e01140128029002a00bc561807715e502061898029002a) (q (ReplayFast.packedGroup 6 0x116c2278491073e318c2cb8091800203c4014805f010724bc3ad8940810302ec48d407780322a94000801900ee020402b808501e200a462a84f50a82020c01a8a9c810b000418c84d9088e07ac05683df0766117c1ee8378810704e45714081803228f203bc60300ed01f61ae80ae80ef006448c405d8016005c097823c80970004030814301510066000801506320c1422480190286073430183ef00a2020c68284d901e2001c1a7835309ae01dc025824f059209ac5b981070026042406282a0809700040c983b50052154c0da804b09c6017403e802b183620ac3d38ce9105901f6051876680ef00041f7831909b211241da8d0506ba0d7c1a98007003207343018051010603c40148215044a154c025881d00ee0a6414980cf00ba10d42d94077880e11e4271824500bb20c43b88c4f0f6d0146000830506e60142010c3110042317a025c0770fdd006600083190152018402b844909b200640258ca3000e098a025c00106321124054805d039a005c02584db080e2d6c087404b8002006418c8305089202a4682834f01e200a402e802b039a012c00b84d9096201f41128193036a091c1a98a6f071e08ec035406d86ba0f1a00cc0010632112405481cd002e0fbc26c80ad01e2093c036881d003206d4112807d8506142200cc001002a123418c83050972006400583c702a60a4c0bb40778fb61f9c5f187ec80db0004246831900ae0c1422480a9039a005c05680f10052136c03682810426025c41e87ef07521eea02ec001063202a4005849d07de13641da844900ba123c3b187710ed62f8c3ba405d802a000418c80a900161274030804b00ae0fbc26c83b51a0a112418281fb02ca0d4c1af82630e6212e4651807700ba249c49a8be3126d017602e88f880ef24a449d87e31219017668588dd0b4a238a02bc0010632079c0a280ac80ab2c8c679853f148a26344e74053800203c40298a8314f6032c542405380522a9c3ac8a98807300041838038804710b4153802313d900ee4ce898f133619dc4ca403998f6089c04d4033947a006e14288f8802b0214000c07d00360f8c071814f019201f400d803307c6005400082e108962a5c1c984ad0876014a019c0e3029e00540e0803301aa1ae409481628067038c0a780d50299006e00a807d0002006c01d814e8037005403e800105c200e407c805700ee006c0dd814708921624682807916ae32ec5e1822b0352017401b838f19b212a423e8033074a11941a68365066a159a00dc147002a01f400082e1007203e4020844900f21c4c5ab8cbb035206e402e801b006700e40208015000e04a438d80550065006e01b8039012213e429c82d3066a034425e8533003501de06481de80af005403e800100ae027c01b800900fa050400a8129012213f427d85250a3601dc16280a080ef028400a81290002019401c80bd0882193c0ab8159034208240ca80d701de143c0cf82ac80af06f40538077002a31dc27c8539006e00240fd803900fa000407c8041027e0b5465b838f07220cd42268731013a06bc1d6830d010231dc27c8539196e13ec58d84f50a8204a419f851d00ad01f605c807700fa02540a780cd01aa10ec1c98015095a00dc0ae812903ee1e641f940d588760e4c00a84ad0a9901f604a814f0172005403e8cad02c5025605c80a100ee00e40228015095a0e4c21d803b00522c8c29e82b907e606ec04a40cd817200e410780d48173110c08e8038813f00ec0a7801503ba04a404f403b826600e600a8039029e047c674812c8073005401d81cf178a14f415c803901fa0e4c18382e901f500ee096803b00720cf468581630b1a077204fcbf100ed020654b80b9029a0f540404097815e176c100407f87460fd403f4001805200040a7811f027e00d40a04001829600e40008076806b00ac62981291a1900a604f8097170a00d401483a11155031615b810b0291027e01488aa80cf129413e403580ce2144014805f115500a60338891018a2144070812900ce027c01480ed10a200dc18c84d908920c1406288ad1152072401a83690a020f641d880cc81db22440338851115e22a406280e106d2228c09482c5005231dc58a851d09f621cc442851b027a1a3a062c0c5013d00d6182809f006a1284028c3db00dd00d604f8319010500a644d806710a2027c0148035114610440af81b306320c1404284b9115e22a425b819b0c7500d618c802908220c1404284b9089213641da88a500a222a2014c8910052228c01a80ed0306078c0e684450952158c0948c5f020503b606288ac805300d40fd81bd00520384076809109f214e41cb821e81db04a444840cd80a22292062c3ef005101361888170805300a4042831707ae110c18288a300ce2c141a9835f0782224422e8405052e17640e9810d0366214424183a68053228c02683050052061204bc06710a101be0428319050d019e04788ab00ce228c037809f01c20c64107860303962bcc442800b015204dc153887280df027c183806719a6226c45183990b26002c1838b3500ce026404b81cb0262224445988750aea221a033c06f00ce2cec44f8307166a0314438406f85f6019e453808f115606fc1cc8b190a7a0ae41f588ae80b311dc259405197c622ba026c03902a100f618c8c78805333dc014803d160601340f481e1171e2e54072404d8052) (ReplayFast.packedGroup 6 0x1ca028c05b00e9013e02d8070806b068c002403184de028a00dc10f024604940614009802e02d409040058012103c0024009801201ea002c005013d0026002809f0136022400d809b009e00140328009013a064c0288c1d0afe139c27a84f908e604141de854109de0b7c1a58c908013026c027803100122f4404581d3003e02b40338c1a8013315427c84ef02f204a400480f68037006c0d380e0803700d406c80bd003615ba05ec39301b100d601a8c5509f214e462080d6813b13a41f081bb071e11740188c1b018d014608e805102ca032407d82f503fe138a004cc1d09f213bc64884fb1636002419f80eb183a13d42a084e70afe013c1c883bd020a0cdc16f4005813a035404d8005013a031462780a081771c146708084800b0c2c02780bb17da13ac2a08cb3060e013c04e80bd00ca00140788cd301c2047c04980fb0bae33f205dc0bb013b04c406683a90139033661080cc82632f1429d8b1b0caa0282097c4430a3d01f6035807d0651015646b88dd0eb2238a002c00500a900ce0028032800300140ba8000825b00141068000824700142da4015802a0014236412188f6000208fc00506350476002819c8037001400d4115800a2dea087c0050c91004e00a8012821b0014316410b85660002084c0150599041e00a82428207001442340fd8312000207dc0050d8d03de0028a9681bb037400040f598b60002078c00513e903be00a8290815702ac00040ed965a0002073c1450001038e00287d680c7018c000406180c20002070c005158103660028a4881af001456240d5800a2afa066c005148d032e00288248193001441040c7800a2b0a062c005123d030e00289ce8177001452240b9800a1e82057c00513a902b60028a4a815300140f840a583de0002051c005059502860028a34813f00144df409d800a290a04dc0051519025e00281b0812b00140db405b80b60002049c005036502460028a76811b001453c408b800a289a013c015004d02160568000810702a4000408195e2000203fc005124101ee002891080ef0014492406f800a23ea035c319000101a6002844a80cf001401581930346292c52180c7009e150c2a484f700f6022c0468069022e06ec074833a80bf00541034053800200140bd8b79041900f60008063030e2bc201dc005101100e6002824b04ae0b2a011c015000213c405280ac80330764002c005007a00ec00c8039000203c40148023183a139c0828a9c80732b8c01c8ad2803300040788029004600ac04584fb1636022400c809b01223454091403d80460064306400580020c64682835d002a00041f7844906320c1425c803d01e200a4011802b000a059c00083ef0892001451f800101e200a4011802b011200642e780f512162c32002ca3701ea2a6400080f10052008c015801918aa13e4277806b000a2fbc501403d8002008c00c80f100522abc01e8ad5142a293c565836d086a0dac219403d8002008c0788029007a297c56e80f51046315201ec00101e200a4011802b02cd00e600080f10052008c02f802b00321a9444640238002019c01183ef0072246201dc44700fd00e6000802300ee164a011c023122e0004047820f0046019c00c80f100522b6c4f38a1d0a1a2972011c06f011e000403781c7041e019c18c801901e200a40fd803d0072025408b813707fa002c57881db00a60da42498023007500f6000806f063200f4054807780160ff201ec00100de00f40e3831909b20064078835d00ee0ed4042406f9226246c033806f060a2462037c001063213641da891d002a00041d68067063212dc21a84b90e4a112448c40678002019c037807f01e200a404b800100de03c403f808100ce00a42568082810301bc03f800100ce03c4040802880ff000418c84d9003207ac2c980ad00c2105a037c00100ce03c4014844700fe024c48d83d100de207a049c001088e019c0788083005101fe0008067088e24ec07880290eb624a2037c001003203c4014806f11da03dc47a406f84162d7c49640678002005418c84d9003203c4183820f038e01bc2238039012a027c0c883fd00fe01dc0058093036a2bc462d8c63042e019c04e409f864e01ba04ec0e7168e0a8a037c001038e0c1c1f1831909b20064078803d07fa002c5788593015201bc03b835d010b0e8c2de406f80020edc1c586c500dd01de1268c0280af0454146810e803301dc00c860300ae021204dc00101e2026c0144085800203c401480850137017c04bc9350eb6249a00cc603003102560008319015202b4005821115e5006603b8057012a021425f801906ba0d541b0835104e609dc13681f9012e045c04884ad000203c4014805f072602ec1c188e2812f185400080f10052182433386510c5e199433986590916036406184750556065a00cc001012e0c9c18c84d900ae02141da8095049e01dc003804b012212b400c81a518c62d241e14019800201dc02b808501220c6404b8327072613641da84bf00320e8c631821b0991025e000831909b2015c04283b5097e025403b8019012e0244360826f078d025e65183a2812b000400c83190096015c26c8617000e098c22784b3091a116c2488077010a02541cf80910d9210ec25683210b861c8c1dd871e812b000400c80770632012c26c800700ae098c30b8aef089e12cc0428327091a)))) (q (q (ReplayFast.packedGroup 6 0x24016830500d603bc0dd800f00322d5401180070116007c000810b00d9006622e803f0259005e004800f095201ac00c8005014e0b1400e801b02520394043843316fe04dc27d836706da03a40418b1b002e0e1419a80570432264200ec0190056007460e84f909de01cc54c401d8012006400280a7001e046c0928a050166270a00cc00f00320094003809d017a0294582883a8033003c00480070032029c07180bc803301ac02d8083026e003c254812900360dec094800716360e1419e8029017202f2007c00900d60084081803500b6020c09b8041001e006400dc129003a307200cc00f001200840818041006a00b4254809d160a006448d400f80120084020802d006a040c254801b001e0274582401b801200b4094804700d6016c0418137013a00a4582801b0121011e1cb83830052027a020c093014100d60108009000a024c004802d060a008c0dd803508860f5c2ca804708b900d600480210206001416281bb00d600d40858039007600c414c8271000204b4054805d03fa04a40938054806b0024016830500462e0403640218012023c016401b86d2008405784ab01190066035805b010604dc0148019024e238421b821d00990066035805b010604dc0148021121a23841cb8382801f12a4035800500ee01bc062805b0052020c00d8137004201fa004c0bf00120c14011800f00320ffc0364019801e0024182802300320c9c03e400f80120c14011800f0052001405f806b0062016414b8044801300640078029017e01ac0048031052e0164002803500460c8c06a4035806a1452004c04f0032003c05f806b0066012c14f80410012062a025c00f003200cc02780bf00d6012c1ac836300120192011c06b0045013e00c80bf097a0a3c14e804b80d6133c10183230045006600c809b017d00660258361001e01ac02580590032002405f805f00e20c141aa804f00cb0104068404f801e00a400280bf053a01a401e804e80bf003c0358029000a012c02c842d0cb20b1447c8355097a003c03580090052001406780d1022e002c63e808109fa076c59240198096003c05f848d000e01ac004802301760c14055808501e600641aa82188097003c05f800700d6012c247805f0012008c05d8305015602140798019047e2ef414a807880bf01ac064404b801e02fc03584d3052e0f1c14f829d07fe0c94004805f01a60106024801880530274014400f801e02fc04d806b0096019401180bb04ca0c14042801915de114422f804100f30c942674041860a0bc404d806b052a00c414783210c2a01041cf837e80cb012c007806b040600ec01882710a2a00d4030c09d00f1012e00780bf00d6123402c80cb012e0184063836106ba0d5414d804b01ea019402d404b80d6026c09a804b0536001c131803d00f2019632c8005058a268c03284c50ce1019632b860b018219d2030c097019601ac02c848d001e02fc04d8007004602ec18280ab010a006405b8263026a01840328081010605cc0b58106812f032c246800706c20d7406680bd00f200f404b40cd800a01ac02c835d017e026c32c82c511f2268c0958a38819709dc13c835d00f200d4317406981960332032c2a504ca031a02cc2730075003e05f828b053e0a5c04d806b019201941788305014a003c002832503560f1c08c805900960444073806901ab00d424c4069807a09dc30b400f800e01ac02d80ad013a020c07a8051001e010408984d50d6e030c03c406580d603bc05f809b052e032403683ff00b2029414f800709aa019405e801880cb01ac04d811900960c9c07783ff0966114c02f805908c22d5403480ab0766318c1a6806480d30ffc034406580ca0d92036c06d00e1019606e827500c903361768639040a1982065c2ed09a2130c33140a5889e11642594085857e029404240c999be2c0404240c78c3e184c262861c8137075c0194041822e0402014c09b008200a2061c03d000e123413b8037017a025a05fc0bf0c8a030c31e84cb0c820c9c31f40c3817e1914035803b04e618fc32184c7064e190205fc06b00460c8431f40a3811e00ca04cc24f04b6028a049c0a711f101160d18514807f018c02d8c6516f209ac049403b8216028a018c10b006100de01e8092806700cc59d83a3006e0056183806b00b600fc04180f518f6026400a8652806f00140d180670d3500ce51e840f138e2cec5368aa5017e2aaa016c03303762bcc59b803f008a001401681bf136628945348c2114cd00b601981bb15e600fc0028045166e29b44e38a3d154a00b45554033818e030c086803b154a001c40a80bd01ca13e429c84ef006606ec1d489c7047e2a7401b8179197a0b52063c10d018600ec00380cb018d00ee00381c10076031e00280bc81872464489810d0eba1d7c03d80bd80d6016c056809d00860144041404f84d605b42384015849a037c06d8109009e05a400a40b7809602ac13140b58496092405440ad80d6016c076409580b6010404180ed00a30144119802880cb019407f409380ca0252033c065012500a6033802880a30144014404f809e00a203cc079005102761708028813703e4014403f807e00a2020c0410051010e021802880b7016c014408b8806178a017c02f0009002605b800881132f2c002407b9616001203ac035183501ce01a8b0c80e301ac194406780b6) (ReplayFast.packedGroup 4 0x25402185f31359001600080030142029c035805b010602b400380050016010c3f780508017001c0358a2b0f9a02542f989a0800b000c05080a707320012004c02514b1001651c87c9000e01ac3e980951345000e00a88f8800301ac00481bb000200b4097800300b602b407a8115000a0d8403040058006003c0564003800a00240168305004600040358003006201640224003800a0024016830500460004001820306ba019c0d186590c72131431d4003801a000c0058081001f000400481bb00d600b4182812f004602d401d82028007000c0008009037601ac016812f00a600f400c400d800600240dd80c3097a0042001c00903760004035802d060a04bc1ce8023001e000c0058081025a02d401c852b0019003e004802d060a008c00081bb025e01ac01e8495025a016c01b826f0405000e0358001001206ec016812f060a000c0968511097a003c134803a801f008c006c0010405000e0358009005a0c141cd839d00c6097c0ad80270006167407e4001801206ec035800f005a0004031825f015600f4009815b001a014a009c00104962d1c01c8009005a0c1401180170376003c59b8043000a0f1c19381e511f10036035830501de001c0068cbf0602004a000c06b001200b418280ef004606ec007801916aa000404c806c8003)) (q (ReplayFast.packedGroup 3 0x2b44017807515c1002e0028003081e002c000891c801700040058129193e29c2005c00101ee00a424b8a868013000456881f5066a10740588a16800f0004002840f0052001c03d892e800f000467b80f6800b000c0028007002a000449b88e51a162aba003c001000a001c05188e4800f000c00280090066000400340098002023c003c3a9126d00160008aaf000a33a400089ca800b000455440038006028c47c40038006028405380010112294a001c001000e01ac050805b015a020c00180a7000a027458280090fde014404a80431362162c5194005813a000c05080a700d6016c04180ad000e00143f58a5700a2) (q (ReplayFast.packedGroup 1 0x14207891d000a000c00580290056001c62984f909de01cc00080290056314c27d851b09ea2be411f804900122aba003c001000a00a4015800715be) (ReplayFast.packedGroup 0 0x2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18390 : (runProg 6 (evenMask 217) (s18390,get4 s18390 0) p18390).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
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
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [24, 58] 0 1 (by decide))
  have Z5902 := (m.poolC false [20] [24, 58] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 20] [24] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6117 := (m.poolC false [6, 20] [24] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 20] [58] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6181 := (m.poolC false [9, 20] [24] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6229 := (m.poolC false [9, 63] [24] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6297 := (m.poolC false [15, 20] [24] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 20] [24] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 20] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6397 := (m.poolC false [17, 63] [24] 0 0 (by decide))
  have Z6401 := (m.poolC false [20, 23] [24] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6705 := (m.poolC false [53, 63] [24] 0 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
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
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h34 h36 h38 h52 h72 h85 h94 h98 h99 h104 h108 h112
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u48 := (R u112 Z2435 112)
  have u111 := (R u112 (R u108 (R u104 Z2466 104) 108) 112)
  have u110 := (R u112 (R u108 (R u104 Z2472 104) 108) 112)
  have u128 := (R u112 (R u108 (R u104 Z2478 104) 108) 112)
  have u80 := (R u112 (R u108 (R u104 Z2479 104) 108) 112)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s18390 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z6394,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1214,(R (R Z7320 u21 21) u85 85),Z1214,Z1214⟩,Z2796,Z4720⟩,⟨⟨(R u37 (R u1 Z212 1) 37),(R Z6763 u128 128),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u94 Z1529 94),(R (R Z7552 u110 110) u111 111),(R u94 Z1529 94),(R u94 Z1529 94)⟩,(R u121 Z2980 121),(R (R Z4895 u8 8) u72 72)⟩,⟨⟨Z621,(R (R Z6941 u80 80) u111 111),Z621,Z621⟩,(R u101 Z1902 101),Z3382,(R Z5776 u36 36)⟩,⟨⟨Z935,(R (R Z7144 u99 99) u128 128),Z935,Z935⟩,(R (R Z2353 u38 38) u48 48),Z3820,Z6113⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z6472 u110 110),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1250 u72 72),(R (R Z7391 u111 111) u128 128),(R Z1250 u72 72),(R Z1250 u72 72)⟩,Z2853,(R (R Z4768 u8 8) u72 72)⟩,⟨⟨(R Z322 u8 8),(R Z6805 u128 128),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u94 Z1547 94),(R (R (R (R Z7604 u21 21) u85 85) u99 99) u128 128),(R u94 Z1547 94),(R u94 Z1547 94)⟩,(R u121 Z3143 121),Z5183⟩,⟨⟨Z678,(R Z6977 u111 111),Z678,Z678⟩,(R u112 (R u104 Z2048 104) 112),Z3545,Z5863⟩,⟨⟨(R u52 Z1007 52),(R Z7188 u80 80),(R u52 Z1007 52),(R u52 Z1007 52)⟩,(R Z2589 u116 116),(R (R Z3988 u8 8) u72 72),Z6188⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z6682 u111 111),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u94 Z1352 94),(R (R (R (R Z7422 u21 21) u80 80) u85 85) u128 128),(R u94 Z1352 94),(R u94 Z1352 94)⟩,(R u52 Z2877 52),(R (R Z4809 u8 8) u72 72)⟩,⟨⟨Z475,(R Z6872 u110 110),Z475,Z475⟩,⟨Z1606,(R Z7675 u110 110),Z1606,Z1606⟩,Z3265,Z5403⟩,⟨⟨Z739,(R Z7036 u128 128),Z739,Z739⟩,(R Z2140 u44 44),Z3642,Z5982⟩,⟨⟨Z1111,(R (R (R Z7218 u21 21) u85 85) u99 99),Z1111,Z1111⟩,(R u52 Z2654 52),Z4176,(R (R Z6241 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z6736,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u91 Z1392 91),(R (R (R Z7482 u80 80) u111 111) u128 128),(R u91 Z1392 91),(R u91 Z1392 91)⟩,(R u121 Z2940 121),(R (R Z4857 u8 8) u72 72)⟩,⟨⟨(R u91 Z554 91),(R Z6912 u111 111),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u108 (R u104 Z1862 104) 108),(R (R Z7842 u110 110) u128 128),(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,Z3322,(R Z5545 u36 36)⟩,⟨⟨Z896,(R (R Z7082 u21 21) u85 85),Z896,Z896⟩,(R u112 (R u108 Z2268 108) 112),Z3747,(R Z6066 u99 99)⟩,⟨⟨(R Z1169 u21 21),(R Z7280 u110 110),(R Z1169 u21 21),(R Z1169 u21 21)⟩,(R Z2748 u85 85),(R Z4556 u36 36),(R (R Z6328 u80 80) u110 110)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),(R (R Z6404 u21 21) u85 85),(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨(R Z1225 u8 8),(R (R Z7329 u21 21) u85 85),(R Z1225 u8 8),(R Z1225 u8 8)⟩,Z2802,(R (R (R Z4741 u8 8) u36 36) u72 72)⟩,⟨⟨Z247,(R Z6773 u110 110),Z247,Z247⟩,⟨(R u94 Z1534 94),(R Z7559 u111 111),(R u94 Z1534 94),(R u94 Z1534 94)⟩,(R u57 (R u27 Z3012 27) 57),(R (R Z4900 u8 8) u72 72)⟩,⟨⟨Z648,Z6947,Z648,Z648⟩,(R u101 Z1941 101),Z3390,(R Z5783 u36 36)⟩,⟨⟨(R u91 Z970 91),(R Z7171 u128 128),(R u91 Z970 91),(R u91 Z970 91)⟩,(R u121 Z2516 121),Z3835,(R (R Z6119 u21 21) u85 85)⟩⟩,⟨⟨⟨Z35,(R (R Z6579 u99 99) u110 110),Z35,Z35⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z7402 u80 80) u99 99),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,Z2857,(R (R Z4780 u8 8) u72 72)⟩,⟨⟨(R Z348 u72 72),(R (R (R Z6813 u21 21) u85 85) u111 111),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u94 Z1552 94),(R (R (R (R Z7622 u21 21) u85 85) u110 110) u128 128),(R u94 Z1552 94),(R u94 Z1552 94)⟩,Z3158,(R Z5274 u36 36)⟩,⟨⟨Z686,(R (R Z7004 u99 99) u111 111),Z686,Z686⟩,(R u104 (R Z2060 u72 72) 104),Z3569,Z5870⟩,⟨⟨Z1021,(R (R Z7196 u80 80) u110 110),Z1021,Z1021⟩,(R (R Z2593 u98 98) u116 116),(R (R (R Z4012 u8 8) u36 36) u72 72),(R Z6209 u110 110)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z6705 u128 128),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u91 Z1379 91),(R Z7431 u80 80),(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u104 Z2901 104),(R (R (R Z4816 u8 8) u36 36) u72 72)⟩,⟨⟨Z497,(R (R Z6877 u111 111) u128 128),Z497,Z497⟩,⟨(R u94 Z1643 94),Z7685,(R u94 Z1643 94),(R u94 Z1643 94)⟩,Z3271,Z5409⟩,⟨⟨(R (R Z773 u80 80) u111 111),(R Z7044 u99 99),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,Z2170,Z3651,(R Z6008 u110 110)⟩,⟨⟨Z1134,(R (R Z7225 u21 21) u85 85),Z1134,Z1134⟩,(R u52 Z2662 52),(R Z4276 u36 36),Z6288⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z6745,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u91 Z1421 91),(R (R (R Z7495 u21 21) u85 85) u110 110),(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R u121 Z2944 121),(R (R (R Z4862 u8 8) u36 36) u72 72)⟩,⟨⟨Z565,(R (R Z6919 u21 21) u85 85),Z565,Z565⟩,⟨(R u37 Z1885 37),(R Z7852 u128 128),(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z3341,Z5574⟩,⟨⟨Z910,(R Z7094 u128 128),Z910,Z910⟩,(R u37 Z2278 37),Z3754,(R Z6082 u111 111)⟩,⟨⟨Z1183,(R Z7285 u111 111),Z1183,Z1183⟩,Z2760,(R Z4576 u36 36),(R Z6338 u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z6430 u21 21) u85 85) u111 111),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1231,(R Z7338 u111 111),Z1231,Z1231⟩,Z2806,(R (R Z4754 u8 8) u72 72)⟩,⟨⟨(R Z272 u38 38),(R (R (R Z6780 u21 21) u80 80) u85 85),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u94 Z1538 94),(R (R (R Z7573 u21 21) u85 85) u111 111),(R u94 Z1538 94),(R u94 Z1538 94)⟩,(R u121 (R u91 Z3040 91) 121),Z4947⟩,⟨⟨Z668,(R (R Z6959 u21 21) u85 85),Z668,Z668⟩,(R u37 Z1972 37),Z3441,Z5804⟩,⟨⟨(R u91 Z982 91),(R (R Z7175 u21 21) u85 85),(R u91 Z982 91),(R u91 Z982 91)⟩,(R u52 (R u34 Z2544 34) 52),Z3866,(R Z6150 u111 111)⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),(R Z6596 u99 99),(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z7409 u80 80),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,Z2861,(R (R Z4793 u8 8) u72 72)⟩,⟨⟨Z406,(R Z6820 u99 99),Z406,Z406⟩,⟨(R u91 Z1584 91),(R (R Z7630 u21 21) u85 85),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u94 Z3202 94),Z5334⟩,⟨⟨(R u94 Z705 94),(R (R Z7022 u110 110) u111 111),(R u94 Z705 94),(R u94 Z705 94)⟩,(R u121 Z2109 121),Z3575,(R (R Z5902 u21 21) u85 85)⟩,⟨⟨(R Z1037 u116 116),(R (R Z7201 u80 80) u128 128),(R Z1037 u116 116),(R Z1037 u116 116)⟩,(R Z2642 u116 116),(R (R Z4032 u8 8) u72 72),Z6222⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z6718 u21 21) u85 85),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u91 Z1383 91),(R (R Z7458 u80 80) u99 99),(R u91 Z1383 91),(R u91 Z1383 91)⟩,(R u121 Z2931 121),(R (R (R Z4828 u8 8) u36 36) u72 72)⟩,⟨⟨Z509,(R Z6900 u128 128),Z509,Z509⟩,⟨(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),(R (R (R Z7786 u99 99) u110 110) u128 128),(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38)⟩,Z3279,(R Z5421 u36 36)⟩,⟨⟨Z789,Z7056,Z789,Z789⟩,(R u112 (R u108 Z2255 108) 112),Z3670,Z6034⟩,⟨⟨(R u94 Z1138 94),(R Z7233 u111 111),(R u94 Z1138 94),(R u94 Z1138 94)⟩,(R u37 Z2703 37),(R Z4332 u36 36),(R (R (R Z6298 u21 21) u80 80) u85 85)⟩⟩,⟨⟨⟨(R Z188 u72 72),Z6750,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u91 Z1426 91),(R (R (R Z7500 u21 21) u85 85) u128 128),(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R u57 Z2953 57),(R (R (R Z4866 u8 8) u36 36) u72 72)⟩,⟨⟨Z593,(R Z6927 u111 111),Z593,Z593⟩,(R u101 Z1891 101),Z3355,Z5747⟩,⟨⟨Z925,(R (R (R Z7102 u21 21) u85 85) u111 111),Z925,Z925⟩,(R u101 Z2320 101),Z3799,Z6096⟩,⟨⟨(R Z1196 u85 85),(R Z7292 u128 128),(R Z1196 u85 85),(R Z1196 u85 85)⟩,(R Z2777 u38 38),Z4608,(R (R Z6349 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z6442 u21 21) u85 85),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1240,(R Z7385 u110 110),Z1240,Z1240⟩,Z2827,(R (R Z4764 u8 8) u72 72)⟩,⟨⟨(R Z296 u72 72),(R Z6790 u80 80),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u94 Z1542 94),(R (R (R (R Z7599 u21 21) u85 85) u99 99) u110 110),(R u94 Z1542 94),(R u94 Z1542 94)⟩,(R u121 Z3132 121),Z5083⟩,⟨⟨Z672,(R (R Z6968 u21 21) u85 85),Z672,Z672⟩,(R u104 (R u101 Z1988 101) 104),Z3470,Z5853⟩,⟨⟨Z1001,(R Z7183 u111 111),Z1001,Z1001⟩,(R u34 Z2560 34),Z3887,(R Z6173 u80 80)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z6666 u110 110),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1330 u30 30),(R (R (R (R Z7417 u21 21) u80 80) u85 85) u110 110),(R Z1330 u30 30),(R Z1330 u30 30)⟩,Z2868,(R (R Z4797 u8 8) u72 72)⟩,⟨⟨(R u65 Z441 65),(R (R Z6850 u99 99) u110 110),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1592 91),(R (R Z7655 u99 99) u111 111),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R (R Z3258 u111 111) u128 128),(R Z5378 u36 36)⟩,⟨⟨Z726,(R Z7028 u111 111),Z726,Z726⟩,(R u34 Z2126 34),Z3635,Z5958⟩,⟨⟨(R Z1041 u116 116),(R Z7210 u111 111),(R Z1041 u116 116),(R Z1041 u116 116)⟩,(R u52 Z2648 52),(R (R Z4048 u8 8) u72 72),(R Z6229 u128 128)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z6732,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u91 Z1388 91),(R (R Z7477 u80 80) u110 110),(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u121 Z2935 121),(R (R (R Z4849 u8 8) u36 36) u72 72)⟩,⟨⟨(R u27 Z522 27),(R (R Z6904 u21 21) u85 85),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R (R Z1786 u33 33) u36 36),(R (R Z7795 u99 99) u128 128),(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,(R Z3290 u48 48),(R Z5468 u36 36)⟩,⟨⟨(R (R Z803 u8 8) u48 48),(R (R (R Z7069 u21 21) u80 80) u85 85),(R (R Z803 u8 8) u48 48),(R (R Z803 u8 8) u48 48)⟩,(R u108 Z2263 108),Z3742,Z6046⟩,⟨⟨(R Z1144 u85 85),(R (R Z7260 u99 99) u111 111),(R Z1144 u85 85),(R Z1144 u85 85)⟩,(R u101 Z2732 101),Z4500,(R (R Z6313 u80 80) u99 99)⟩⟩,⟨⟨⟨(R Z192 u72 72),(R Z6758 u110 110),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u91 Z1430 91),Z7510,(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R u121 Z2974 121),(R (R Z4890 u8 8) u72 72)⟩,⟨⟨(R u108 Z606 108),(R (R (R Z6933 u21 21) u80 80) u85 85),(R u108 Z606 108),(R u108 Z606 108)⟩,(R u101 Z1896 101),Z3375,Z5751⟩,⟨⟨Z931,(R Z7109 u99 99),Z931,Z931⟩,Z2336,Z3814,Z6105⟩,⟨⟨(R Z1200 u85 85),(R Z7314 u110 110),(R Z1200 u85 85),(R Z1200 u85 85)⟩,Z2784,Z4696,(R Z6366 u99 99)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z6397 u128 128),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1216,(R (R (R Z7323 u21 21) u85 85) u99 99),Z1216,Z1216⟩,Z2797,Z4722⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z6765,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u94 Z1530 94),(R Z7554 u110 110),(R u94 Z1530 94),(R u94 Z1530 94)⟩,(R u121 Z2981 121),(R (R Z4897 u8 8) u72 72)⟩,⟨⟨Z640,(R Z6943 u80 80),Z640,Z640⟩,(R u101 Z1904 101),Z3384,(R Z5779 u36 36)⟩,⟨⟨(R u27 Z941 27),(R Z7160 u110 110),(R u27 Z941 27),(R u27 Z941 27)⟩,(R Z2354 u38 38),Z3821,Z6114⟩⟩,⟨⟨⟨(R u65 Z32 65),Z6482,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1251 u72 72),(R Z7396 u128 128),(R Z1251 u72 72),(R Z1251 u72 72)⟩,Z2854,(R (R Z4770 u8 8) u72 72)⟩,⟨⟨(R Z323 u8 8),(R (R Z6806 u21 21) u85 85),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u94 Z1548 94),(R (R (R (R Z7618 u21 21) u85 85) u110 110) u111 111),(R u94 Z1548 94),(R u94 Z1548 94)⟩,(R u121 Z3144 121),Z5184⟩,⟨⟨Z680,Z6979,Z680,Z680⟩,(R u104 Z2049 104),Z3546,Z5864⟩,⟨⟨(R u52 Z1008 52),(R (R (R Z7189 u21 21) u80 80) u85 85),(R u52 Z1008 52),(R u52 Z1008 52)⟩,(R (R Z2590 u98 98) u116 116),(R (R Z3992 u8 8) u72 72),(R Z6197 u99 99)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z6686 u111 111) u128 128),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1357,(R (R Z7425 u80 80) u99 99),Z1357,Z1357⟩,(R u104 Z2888 104),(R (R Z4810 u8 8) u72 72)⟩,⟨⟨Z478,(R (R Z6873 u110 110) u128 128),Z478,Z478⟩,⟨Z1623,(R Z7676 u110 110),Z1623,Z1623⟩,Z3266,Z5404⟩,⟨⟨Z761,Z7037,Z761,Z761⟩,(R u108 Z2147 108),Z3644,(R Z5993 u99 99)⟩,⟨⟨Z1114,(R (R (R Z7221 u21 21) u85 85) u110 110),Z1114,Z1114⟩,(R u52 Z2656 52),Z4180,(R Z6269 u110 110)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z6739 u99 99),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u91 Z1393 91),(R (R Z7487 u80 80) u128 128),(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R u121 Z2941 121),(R (R Z4858 u8 8) u72 72)⟩,⟨⟨(R u91 Z555 91),Z6915,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u37 Z1879 37),(R Z7846 u111 111),(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z3326,(R Z5546 u36 36)⟩,⟨⟨Z901,(R Z7089 u110 110),Z901,Z901⟩,(R u108 Z2269 108),Z3749,(R Z6068 u99 99)⟩,⟨⟨Z1180,(R Z7281 u110 110),Z1180,Z1180⟩,Z2753,(R Z4560 u36 36),(R (R Z6329 u80 80) u111 111)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z6414 u21 21) u85 85) u99 99),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1226 u8 8),(R (R (R Z7331 u21 21) u85 85) u128 128),(R Z1226 u8 8),(R Z1226 u8 8)⟩,Z2803,(R (R Z4750 u8 8) u72 72)⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R Z6774 u111 111),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u94 Z1535 94),(R Z7565 u128 128),(R u94 Z1535 94),(R u94 Z1535 94)⟩,(R u57 (R u27 Z3015 27) 57),(R (R Z4901 u8 8) u72 72)⟩,⟨⟨Z660,(R Z6950 u99 99),Z660,Z660⟩,(R u37 Z1969 37),Z3415,(R Z5784 u36 36)⟩,⟨⟨(R u91 Z971 91),(R Z7172 u128 128),(R u91 Z971 91),(R u91 Z971 91)⟩,(R u121 Z2525 121),Z3841,(R (R Z6120 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z6580 u99 99) u110 110),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z7405 u80 80) u110 110),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,Z2858,(R (R Z4781 u8 8) u72 72)⟩,⟨⟨(R Z349 u72 72),(R (R Z6815 u21 21) u85 85),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u27 Z1560 27),(R (R (R Z7624 u21 21) u85 85) u111 111),(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z3161,(R Z5317 u36 36)⟩,⟨⟨Z689,(R Z7006 u99 99),Z689,Z689⟩,(R u57 Z2067 57),Z3570,Z5871⟩,⟨⟨Z1026,(R (R Z7197 u80 80) u111 111),Z1026,Z1026⟩,Z2594,(R (R Z4016 u8 8) u72 72),(R Z6210 u110 110)⟩⟩,⟨⟨⟨Z88,(R Z6712 u128 128),Z88,Z88⟩,⟨(R u91 Z1380 91),(R Z7432 u80 80),(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R (R Z2907 u116 116) u128 128),(R (R Z4821 u8 8) u72 72)⟩,⟨⟨Z506,(R Z6882 u128 128),Z506,Z506⟩,⟨(R (R Z1657 u80 80) u128 128),(R (R (R Z7782 u99 99) u110 110) u111 111),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,Z3273,Z5412⟩,⟨⟨(R (R Z774 u80 80) u111 111),(R Z7048 u111 111),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,(R Z2193 u44 44),Z3661,Z6018⟩,⟨⟨(R u94 Z1135 94),(R (R (R Z7226 u21 21) u85 85) u128 128),(R u94 Z1135 94),(R u94 Z1135 94)⟩,(R u52 Z2665 52),Z4292,(R Z6293 u80 80)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z6746,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u91 Z1422 91),(R (R (R Z7496 u21 21) u85 85) u111 111),(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R u121 Z2945 121),(R (R (R Z4863 u8 8) u36 36) u72 72)⟩,⟨⟨Z570,Z6920,Z570,Z570⟩,(R (R u37 (R Z1888 u33 33) 37) u38 38),Z3351,Z5721⟩,⟨⟨Z914,(R (R Z7095 u21 21) u85 85),Z914,Z914⟩,(R u37 Z2284 37),Z3756,(R Z6084 u111 111)⟩,⟨⟨Z1184,(R (R Z7286 u111 111) u128 128),Z1184,Z1184⟩,Z2762,(R Z4580 u36 36),(R Z6340 u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z6438 u21 21) u85 85),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1232,(R (R Z7364 u99 99) u110 110),Z1232,Z1232⟩,Z2811,(R (R Z4757 u8 8) u72 72)⟩,⟨⟨Z290,(R Z6781 u80 80),Z290,Z290⟩,⟨(R u94 Z1539 94),(R (R Z7575 u21 21) u85 85),(R u94 Z1539 94),(R u94 Z1539 94)⟩,(R u121 (R u91 Z3041 91) 121),Z4948⟩,⟨⟨Z669,(R (R (R Z6962 u21 21) u85 85) u99 99),Z669,Z669⟩,(R u37 Z1973 37),Z3443,Z5812⟩,⟨⟨Z989,Z7176,Z989,Z989⟩,(R u52 (R u34 Z2553 34) 52),Z3868,Z6158⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z6598 u99 99) u128 128),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z7410 u80 80) u128 128),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,Z2863,(R (R Z4794 u8 8) u72 72)⟩,⟨⟨(R u1 Z411 1),(R Z6823 u110 110),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u91 Z1585 91),(R (R (R Z7631 u21 21) u85 85) u128 128),(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R (R Z3205 u110 110) u128 128),Z5335⟩,⟨⟨(R u94 Z714 94),(R Z7024 u110 110),(R u94 Z714 94),(R u94 Z714 94)⟩,Z2112,Z3613,(R Z5918 u99 99)⟩,⟨⟨(R Z1038 u116 116),(R (R Z7202 u21 21) u85 85),(R Z1038 u116 116),(R Z1038 u116 116)⟩,(R (R Z2644 u99 99) u116 116),(R (R Z4036 u8 8) u72 72),Z6224⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z6725 u110 110),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u91 Z1384 91),(R (R (R Z7460 u80 80) u99 99) u128 128),(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R u121 Z2932 121),(R (R Z4833 u8 8) u72 72)⟩,⟨⟨Z510,Z6901,Z510,Z510⟩,⟨(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38),(R (R Z7788 u99 99) u111 111),(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38)⟩,Z3282,Z5425⟩,⟨⟨(R (R Z799 u8 8) u48 48),(R Z7062 u110 110),(R (R Z799 u8 8) u48 48),(R (R Z799 u8 8) u48 48)⟩,(R u112 (R u108 Z2260 108) 112),Z3708,Z6036⟩,⟨⟨(R u94 Z1139 94),Z7235,(R u94 Z1139 94),(R u94 Z1139 94)⟩,(R u37 Z2706 37),(R Z4384 u36 36),(R (R (R Z6300 u21 21) u80 80) u85 85)⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z6751 u21 21) u85 85),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u91 Z1427 91),(R Z7503 u99 99),(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R u57 Z2954 57),(R (R (R Z4867 u8 8) u36 36) u72 72)⟩,⟨⟨(R u108 Z595 108),Z6929,(R u108 Z595 108),(R u108 Z595 108)⟩,(R u101 Z1892 101),Z3359,Z5748⟩,⟨⟨Z926,(R (R Z7104 u21 21) u85 85),Z926,Z926⟩,(R u101 Z2322 101),Z3810,(R Z6098 u128 128)⟩,⟨⟨(R Z1197 u85 85),(R (R (R Z7294 u21 21) u80 80) u85 85),(R Z1197 u85 85),(R Z1197 u85 85)⟩,(R Z2779 u38 38),Z4636,(R (R Z6350 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z6446 u21 21) u85 85) u128 128),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1245,(R Z7386 u110 110),Z1245,Z1245⟩,Z2829,(R (R Z4765 u8 8) u72 72)⟩,⟨⟨(R Z297 u72 72),(R (R Z6793 u21 21) u85 85),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u94 Z1543 94),(R (R (R (R Z7600 u21 21) u85 85) u99 99) u111 111),(R u94 Z1543 94),(R u94 Z1543 94)⟩,(R u121 Z3136 121),Z5084⟩,⟨⟨Z673,(R (R Z6969 u21 21) u85 85),Z673,Z673⟩,(R u101 Z2000 101),Z3472,Z5854⟩,⟨⟨(R u52 Z1002 52),Z7185,(R u52 Z1002 52),(R u52 Z1002 52)⟩,Z2574,Z3891,(R Z6176 u80 80)⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),(R Z6668 u110 110),(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨Z1331,(R (R (R (R Z7418 u21 21) u80 80) u85 85) u111 111),Z1331,Z1331⟩,(R u52 Z2870 52),(R (R Z4798 u8 8) u72 72)⟩,⟨⟨(R u65 Z450 65),(R (R Z6851 u99 99) u111 111),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1596 91),(R Z7657 u99 99),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R Z3259 u128 128),(R Z5379 u36 36)⟩,⟨⟨Z728,(R Z7029 u111 111),Z728,Z728⟩,(R u34 Z2134 34),Z3637,Z5974⟩,⟨⟨Z1095,Z7212,Z1095,Z1095⟩,(R u52 Z2649 52),(R Z4084 u36 36),(R Z6232 u128 128)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z6733 u80 80),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u91 Z1389 91),(R (R (R Z7478 u80 80) u110 110) u128 128),(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R u121 Z2936 121),(R (R Z4853 u8 8) u72 72)⟩,⟨⟨(R u91 Z544 91),Z6905,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R (R Z1787 u33 33) u36 36),(R (R Z7834 u110 110) u111 111),(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,Z3317,Z5494⟩,⟨⟨(R u65 Z859 65),(R Z7070 u80 80),(R u65 Z859 65),(R u65 Z859 65)⟩,(R u108 Z2264 108),Z3743,Z6048⟩,⟨⟨Z1148,(R Z7262 u99 99),Z1148,Z1148⟩,(R u101 Z2734 101),Z4538,(R (R Z6316 u80 80) u99 99)⟩⟩,⟨⟨⟨(R Z193 u72 72),(R Z6759 u111 111),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u94 Z1476 94),(R (R Z7533 u99 99) u110 110),(R u94 Z1476 94),(R u94 Z1476 94)⟩,(R u121 Z2976 121),(R (R Z4891 u8 8) u72 72)⟩,⟨⟨(R u108 Z607 108),(R Z6934 u80 80),(R u108 Z607 108),(R u108 Z607 108)⟩,(R u101 Z1898 101),Z3376,Z5752⟩,⟨⟨Z932,(R Z7112 u110 110),Z932,Z932⟩,Z2348,Z3816,(R Z6109 u80 80)⟩,⟨⟨Z1201,Z7317,Z1201,Z1201⟩,Z2790,Z4710,(R Z6377 u110 110)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z6401 u21 21) u85 85),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1219,(R (R (R Z7326 u21 21) u85 85) u110 110),Z1219,Z1219⟩,Z2800,Z4728⟩,⟨⟨(R u101 (R u65 Z233 65) 101),(R (R Z6766 u21 21) u85 85),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u94 Z1531 94),(R Z7555 u110 110),(R u94 Z1531 94),(R u94 Z1531 94)⟩,(R u121 Z2982 121),(R (R Z4898 u8 8) u72 72)⟩,⟨⟨Z643,(R (R Z6945 u80 80) u128 128),Z643,Z643⟩,(R u104 (R u101 Z1934 101) 104),Z3385,(R Z5780 u36 36)⟩,⟨⟨(R u91 Z964 91),(R Z7164 u111 111),(R u91 Z964 91),(R u91 Z964 91)⟩,(R (R Z2355 u38 38) u48 48),Z3823,(R (R Z6117 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z6484,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1253 u72 72),(R (R (R Z7398 u21 21) u80 80) u85 85),(R Z1253 u72 72),(R Z1253 u72 72)⟩,Z2855,(R (R Z4773 u8 8) u72 72)⟩,⟨⟨(R Z324 u8 8),(R (R (R Z6809 u21 21) u85 85) u99 99),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u94 Z1549 94),(R (R (R Z7620 u21 21) u85 85) u110 110),(R u94 Z1549 94),(R u94 Z1549 94)⟩,(R u121 Z3149 121),Z5187⟩,⟨⟨Z682,Z6980,Z682,Z682⟩,(R u112 (R u104 Z2051 104) 112),Z3550,Z5865⟩,⟨⟨Z1016,(R Z7190 u80 80),Z1016,Z1016⟩,(R (R Z2591 u98 98) u116 116),(R (R Z3996 u8 8) u72 72),(R Z6198 u99 99)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6702,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u27 Z1377 27),(R (R Z7428 u80 80) u110 110),(R u27 Z1377 27),(R u27 Z1377 27)⟩,Z2889,(R (R Z4812 u8 8) u72 72)⟩,⟨⟨Z481,(R Z6875 u111 111),Z481,Z481⟩,⟨Z1626,(R Z7679 u111 111),Z1626,Z1626⟩,Z3268,Z5405⟩,⟨⟨Z764,Z7039,Z764,Z764⟩,(R u108 Z2159 108),Z3645,(R Z6005 u110 110)⟩,⟨⟨(R u94 Z1132 94),(R (R (R Z7222 u21 21) u85 85) u111 111),(R u94 Z1132 94),(R u94 Z1132 94)⟩,(R u52 Z2658 52),Z4184,(R Z6270 u110 110)⟩⟩,⟨⟨⟨Z141,(R Z6742 u110 110),Z141,Z141⟩,⟨(R u27 Z1396 27),(R (R Z7489 u21 21) u85 85),(R u27 Z1396 27),(R u27 Z1396 27)⟩,(R u121 Z2942 121),(R (R (R Z4859 u8 8) u36 36) u72 72)⟩,⟨⟨(R u91 Z557 91),(R Z6916 u128 128),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u37 Z1880 37),(R (R Z7847 u111 111) u128 128),(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z3327,(R Z5548 u36 36)⟩,⟨⟨Z906,Z7092,Z906,Z906⟩,(R u108 Z2273 108),Z3750,(R Z6078 u110 110)⟩,⟨⟨Z1181,(R (R Z7282 u110 110) u128 128),Z1181,Z1181⟩,Z2755,(R Z4568 u36 36),(R (R Z6330 u80 80) u111 111)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z6425 u21 21) u85 85) u110 110),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1227 u8 8),(R Z7334 u99 99),(R Z1227 u8 8),(R Z1227 u8 8)⟩,Z2804,(R (R Z4752 u8 8) u72 72)⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z6776,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u94 Z1536 94),(R (R (R Z7569 u21 21) u85 85) u99 99),(R u94 Z1536 94),(R u94 Z1536 94)⟩,(R u121 (R u91 Z3029 91) 121),(R (R Z4902 u8 8) u72 72)⟩,⟨⟨Z665,(R Z6954 u111 111),Z665,Z665⟩,(R u37 Z1970 37),Z3417,(R Z5786 u36 36)⟩,⟨⟨(R u91 Z977 91),(R Z7173 u80 80),(R u91 Z977 91),(R u91 Z977 91)⟩,(R u121 Z2529 121),Z3854,(R Z6134 u99 99)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z6584 u99 99) u111 111),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z7406 u80 80) u111 111),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,Z2859,(R (R Z4785 u8 8) u72 72)⟩,⟨⟨(R Z350 u72 72),(R (R Z6816 u21 21) u85 85),(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R u27 Z1570 27),(R (R (R Z7625 u21 21) u85 85) u111 111),(R u27 Z1570 27),(R u27 Z1570 27)⟩,Z3172,Z5321⟩,⟨⟨Z702,(R Z7007 u99 99),Z702,Z702⟩,(R u121 Z2096 121),Z3572,Z5872⟩,⟨⟨Z1027,(R Z7199 u80 80),Z1027,Z1027⟩,(R u52 Z2600 52),(R (R Z4028 u8 8) u72 72),(R Z6212 u110 110)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z6713,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u91 Z1381 91),(R (R (R Z7455 u80 80) u99 99) u110 110),(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R u57 Z2929 57),(R (R Z4825 u8 8) u72 72)⟩,⟨⟨Z507,Z6884,Z507,Z507⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z7784 u99 99) u110 110),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z3275,Z5413⟩,⟨⟨(R (R Z775 u80 80) u111 111),(R Z7052 u128 128),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,(R (R Z2222 u99 99) u111 111),Z3663,Z6022⟩,⟨⟨(R u94 Z1136 94),(R Z7229 u99 99),(R u94 Z1136 94),(R u94 Z1136 94)⟩,(R u52 (R Z2670 u36 36) 52),Z4300,(R Z6296 u80 80)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),(R Z6747 u128 128),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R u91 Z1424 91),(R (R Z7498 u21 21) u85 85),(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R u57 Z2947 57),(R (R (R Z4864 u8 8) u36 36) u72 72)⟩,⟨⟨Z576,(R Z6923 u99 99),Z576,Z576⟩,(R u101 Z1889 101),Z3352,Z5723⟩,⟨⟨Z920,(R (R (R Z7098 u21 21) u85 85) u99 99),Z920,Z920⟩,(R u37 Z2285 37),Z3757,Z6090⟩,⟨⟨Z1193,Z7290,Z1193,Z1193⟩,(R Z2774 u38 38),(R Z4584 u36 36),(R Z6344 u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z6440 u21 21) u85 85),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1234,(R (R Z7365 u99 99) u111 111),Z1234,Z1234⟩,Z2821,(R (R (R Z4758 u8 8) u36 36) u72 72)⟩,⟨⟨(R Z294 u72 72),(R (R Z6784 u80 80) u99 99),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u94 Z1540 94),(R (R Z7576 u21 21) u85 85),(R u94 Z1540 94),(R u94 Z1540 94)⟩,(R (R Z3100 u116 116) u128 128),Z4951⟩,⟨⟨Z670,(R (R (R Z6965 u21 21) u85 85) u110 110),Z670,Z670⟩,(R u37 Z1974 37),Z3446,Z5813⟩,⟨⟨(R u52 Z996 52),(R Z7179 u99 99),(R u52 Z996 52),(R u52 Z996 52)⟩,(R u52 Z2554 52),Z3875,Z6162⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z6656 u110 110) u111 111),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R (R Z7411 u21 21) u80 80) u85 85),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,(R u52 Z2864 52),(R (R Z4795 u8 8) u72 72)⟩,⟨⟨(R u65 Z434 65),Z6826,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1586 91),(R (R (R Z7632 u21 21) u85 85) u128 128),(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z3211,(R Z5376 u36 36)⟩,⟨⟨(R (R Z719 u80 80) u110 110),(R Z7025 u110 110),(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,Z2117,Z3632,Z5946⟩,⟨⟨(R Z1039 u116 116),(R Z7206 u99 99),(R Z1039 u116 116),(R Z1039 u116 116)⟩,(R (R Z2645 u99 99) u116 116),(R (R Z4040 u8 8) u72 72),Z6226⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z6730 u128 128),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u91 Z1385 91),(R (R (R Z7474 u80 80) u110 110) u111 111),(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R u121 Z2933 121),(R (R Z4834 u8 8) u72 72)⟩,⟨⟨Z511,(R Z6902 u80 80),Z511,Z511⟩,⟨(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38),(R (R Z7789 u99 99) u111 111),(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38)⟩,(R Z3285 u48 48),Z5426⟩,⟨⟨(R Z800 u48 48),(R Z7063 u111 111),(R Z800 u48 48),(R Z800 u48 48)⟩,(R u112 (R u108 Z2261 108) 112),Z3713,(R Z6042 u80 80)⟩,⟨⟨Z1140,Z7236,Z1140,Z1140⟩,(R u37 Z2708 37),(R Z4432 u36 36),(R Z6301 u80 80)⟩⟩,⟨⟨⟨(R Z190 u72 72),Z6752,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u91 Z1428 91),(R Z7506 u110 110),(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R u57 Z2956 57),(R (R Z4875 u8 8) u72 72)⟩,⟨⟨(R u108 Z600 108),Z6930,(R u108 Z600 108),(R u108 Z600 108)⟩,(R u101 Z1894 101),Z3372,Z5749⟩,⟨⟨Z929,(R (R Z7105 u21 21) u85 85),Z929,Z929⟩,(R (R Z2325 u110 110) u111 111),Z3811,(R Z6100 u128 128)⟩,⟨⟨(R Z1198 u85 85),(R (R Z7301 u80 80) u110 110),(R Z1198 u85 85),(R Z1198 u85 85)⟩,Z2780,Z4680,(R (R Z6352 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z6448 u21 21) u85 85) u128 128),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1248 u72 72),(R Z7389 u111 111),(R Z1248 u72 72),(R Z1248 u72 72)⟩,Z2837,(R (R Z4766 u8 8) u72 72)⟩,⟨⟨Z298,(R Z6800 u110 110),Z298,Z298⟩,⟨(R u94 Z1544 94),(R (R (R Z7602 u21 21) u85 85) u99 99),(R u94 Z1544 94),(R u94 Z1544 94)⟩,(R u121 Z3137 121),Z5085⟩,⟨⟨Z675,(R (R (R Z6970 u21 21) u85 85) u128 128),Z675,Z675⟩,(R u112 (R u104 Z2042 104) 112),Z3495,Z5857⟩,⟨⟨(R u52 Z1004 52),Z7186,(R u52 Z1004 52),(R u52 Z1004 52)⟩,Z2585,(R (R Z3980 u8 8) u72 72),(R (R Z6181 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),(R (R Z6672 u110 110) u128 128),(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨(R u94 Z1345 94),(R (R (R Z7420 u21 21) u80 80) u85 85),(R u94 Z1345 94),(R u94 Z1345 94)⟩,(R u52 Z2872 52),(R (R Z4802 u8 8) u72 72)⟩,⟨⟨Z459,(R Z6853 u99 99),Z459,Z459⟩,⟨(R u91 Z1597 91),(R Z7658 u99 99),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R (R Z3260 u111 111) u128 128),(R Z5380 u36 36)⟩,⟨⟨Z729,(R (R Z7030 u111 111) u128 128),Z729,Z729⟩,(R u34 Z2135 34),Z3639,(R (R Z5977 u21 21) u85 85)⟩,⟨⟨Z1107,Z7213,Z1107,Z1107⟩,(R u52 Z2651 52),Z4108,(R Z6233 u80 80)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z6734,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u91 Z1390 91),(R (R Z7480 u80 80) u111 111),(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u121 Z2938 121),(R (R Z4855 u8 8) u72 72)⟩,⟨⟨(R u91 Z546 91),(R Z6908 u99 99),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R (R Z1788 u33 33) u36 36),(R (R Z7835 u110 110) u111 111),(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,Z3319,Z5496⟩,⟨⟨(R u65 Z866 65),(R Z7079 u80 80),(R u65 Z866 65),(R u65 Z866 65)⟩,(R u112 (R u108 Z2266 108) 112),Z3745,(R (R Z6050 u21 21) u85 85)⟩,⟨⟨Z1156,(R Z7263 u99 99),Z1156,Z1156⟩,(R u101 Z2738 101),Z4542,(R (R Z6325 u80 80) u110 110)⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z6761,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R Z1499 u85 85),(R (R Z7534 u99 99) u111 111),(R Z1499 u85 85),(R Z1499 u85 85)⟩,(R u121 Z2977 121),(R (R Z4893 u8 8) u72 72)⟩,⟨⟨(R u108 Z611 108),(R (R Z6937 u80 80) u99 99),(R u108 Z611 108),(R u108 Z611 108)⟩,(R u101 Z1899 101),Z3378,(R Z5774 u36 36)⟩,⟨⟨Z933,(R Z7113 u111 111),Z933,Z933⟩,(R (R Z2350 u38 38) u48 48),Z3817,(R Z6110 u80 80)⟩,⟨⟨Z1202,Z7318,Z1202,Z1202⟩,Z2792,Z4712,(R Z6382 u111 111)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z6402 u21 21) u85 85),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1224 u8 8),(R (R (R Z7327 u21 21) u85 85) u111 111),(R Z1224 u8 8),(R Z1224 u8 8)⟩,Z2801,(R (R Z4737 u8 8) u72 72)⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z6767,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u94 Z1533 94),(R (R Z7556 u110 110) u128 128),(R u94 Z1533 94),(R u94 Z1533 94)⟩,(R u57 (R u27 Z3003 27) 57),(R (R Z4899 u8 8) u72 72)⟩,⟨⟨Z647,(R (R Z6946 u21 21) u85 85),Z647,Z647⟩,(R u104 (R u101 Z1935 101) 104),Z3386,(R Z5781 u36 36)⟩,⟨⟨(R u91 Z967 91),(R (R Z7166 u111 111) u128 128),(R u91 Z967 91),(R u91 Z967 91)⟩,(R Z2406 u48 48),Z3824,(R (R Z6118 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z6577 u99 99) u110 110),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1254,(R Z7399 u80 80),Z1254,Z1254⟩,Z2856,(R (R Z4778 u8 8) u72 72)⟩,⟨⟨Z346,(R (R (R Z6812 u21 21) u85 85) u110 110),Z346,Z346⟩,⟨(R u94 Z1551 94),(R (R (R Z7621 u21 21) u85 85) u110 110),(R u94 Z1551 94),(R u94 Z1551 94)⟩,(R u121 Z3150 121),(R Z5273 u36 36)⟩,⟨⟨Z684,(R (R Z7003 u99 99) u110 110),Z684,Z684⟩,(R u112 (R u104 Z2054 104) 112),Z3563,Z5869⟩,⟨⟨Z1018,(R (R Z7193 u80 80) u99 99),Z1018,Z1018⟩,(R Z2592 u98 98),(R (R Z4008 u8 8) u72 72),(R Z6200 u99 99)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6704,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u91 Z1378 91),(R (R Z7429 u80 80) u111 111),(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R u104 Z2895 104),(R (R Z4815 u8 8) u72 72)⟩,⟨⟨Z484,(R Z6876 u111 111),Z484,Z484⟩,⟨(R u94 Z1634 94),(R Z7680 u111 111),(R u94 Z1634 94),(R u94 Z1634 94)⟩,Z3269,Z5408⟩,⟨⟨(R (R Z772 u80 80) u111 111),(R (R Z7040 u21 21) u85 85),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,(R (R Z2168 u98 98) u110 110),Z3649,(R Z6007 u110 110)⟩,⟨⟨Z1133,(R (R Z7224 u21 21) u85 85),Z1133,Z1133⟩,(R u52 Z2660 52),Z4240,Z6286⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z6743 u111 111),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u27 Z1397 27),(R (R (R Z7492 u21 21) u85 85) u99 99),(R u27 Z1397 27),(R u27 Z1397 27)⟩,(R u121 Z2943 121),(R (R (R Z4860 u8 8) u36 36) u72 72)⟩,⟨⟨(R u91 Z558 91),(R Z6917 u80 80),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u37 Z1881 37),(R (R Z7848 u111 111) u128 128),(R u37 Z1881 37),(R u37 Z1881 37)⟩,Z3339,Z5572⟩,⟨⟨Z908,Z7093,Z908,Z908⟩,Z2276,Z3752,(R Z6080 u110 110)⟩,⟨⟨Z1182,(R Z7284 u111 111),Z1182,Z1182⟩,Z2758,(R Z4572 u36 36),(R (R Z6332 u80 80) u111 111)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z6426 u21 21) u85 85) u110 110),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1228,(R Z7337 u110 110),Z1228,Z1228⟩,Z2805,(R (R Z4753 u8 8) u72 72)⟩,⟨⟨(R (R Z271 u8 8) u38 38),(R Z6779 u80 80),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u94 Z1537 94),(R (R (R Z7572 u21 21) u85 85) u110 110),(R u94 Z1537 94),(R u94 Z1537 94)⟩,(R u121 (R u91 Z3038 91) 121),(R (R Z4903 u8 8) u72 72)⟩,⟨⟨Z666,Z6956,Z666,Z666⟩,(R u37 Z1971 37),Z3432,Z5803⟩,⟨⟨(R u91 Z980 91),Z7174,(R u91 Z980 91),(R u91 Z980 91)⟩,Z2541,Z3861,(R Z6146 u110 110)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z6590 u99 99),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z7408 u80 80),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,(R u52 Z2860 52),(R (R (R Z4789 u8 8) u36 36) u72 72)⟩,⟨⟨Z352,(R (R (R Z6817 u21 21) u85 85) u128 128),Z352,Z352⟩,⟨(R u27 Z1571 27),(R (R (R (R Z7626 u21 21) u85 85) u111 111) u128 128),(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R u94 Z3193 94),Z5327⟩,⟨⟨(R u94 Z703 94),(R (R Z7008 u99 99) u128 128),(R u94 Z703 94),(R u94 Z703 94)⟩,(R u121 Z2106 121),Z3574,Z5874⟩,⟨⟨Z1032,(R Z7200 u80 80),Z1032,Z1032⟩,(R (R Z2641 u99 99) u116 116),(R (R Z4030 u8 8) u72 72),(R Z6214 u111 111)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z6714,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u91 Z1382 91),(R (R (R Z7456 u80 80) u99 99) u111 111),(R u91 Z1382 91),(R u91 Z1382 91)⟩,(R u121 Z2930 121),(R (R Z4826 u8 8) u72 72)⟩,⟨⟨Z508,(R (R Z6888 u21 21) u85 85),Z508,Z508⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z7785 u99 99) u110 110),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z3277,Z5414⟩,⟨⟨Z778,Z7054,Z778,Z778⟩,(R u112 (R u108 Z2254 108) 112),Z3665,Z6030⟩,⟨⟨Z1137,(R Z7232 u110 110),Z1137,Z1137⟩,Z2700,Z4304,(R (R (R Z6297 u21 21) u80 80) u85 85)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R Z6749 u80 80),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u91 Z1425 91),(R (R Z7499 u21 21) u85 85),(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R u57 Z2951 57),(R (R (R Z4865 u8 8) u36 36) u72 72)⟩,⟨⟨(R Z589 u44 44),(R Z6926 u110 110),(R Z589 u44 44),(R Z589 u44 44)⟩,(R u101 Z1890 101),Z3353,Z5724⟩,⟨⟨Z922,(R (R (R Z7101 u21 21) u85 85) u110 110),Z922,Z922⟩,(R u37 Z2291 37),Z3763,Z6094⟩,⟨⟨Z1194,(R Z7291 u128 128),Z1194,Z1194⟩,(R Z2776 u38 38),(R Z4588 u36 36),(R (R Z6348 u80 80) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z6441 u21 21) u85 85),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1236,(R (R Z7369 u99 99) u128 128),Z1236,Z1236⟩,Z2824,(R (R Z4763 u8 8) u72 72)⟩,⟨⟨(R Z295 u72 72),(R (R Z6787 u80 80) u110 110),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u94 Z1541 94),(R (R (R Z7577 u21 21) u85 85) u128 128),(R u94 Z1541 94),(R u94 Z1541 94)⟩,(R u57 Z3106 57),(R Z5063 u36 36)⟩,⟨⟨Z671,(R (R (R Z6966 u21 21) u85 85) u111 111),Z671,Z671⟩,(R u104 (R u101 Z1987 101) 104),Z3469,Z5816⟩,⟨⟨(R u52 Z999 52),(R Z7182 u110 110),(R u52 Z999 52),(R u52 Z999 52)⟩,(R u52 (R u34 Z2557 34) 52),Z3881,(R Z6166 u128 128)⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),(R Z6662 u110 110),(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R (R (R Z7414 u21 21) u80 80) u85 85) u99 99),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,(R u52 Z2866 52),(R (R Z4796 u8 8) u72 72)⟩,⟨⟨(R u65 Z437 65),Z6827,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u91 Z1591 91),(R (R Z7654 u99 99) u110 110),(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z3219,(R Z5377 u36 36)⟩,⟨⟨Z724,(R (R Z7026 u110 110) u128 128),Z724,Z724⟩,(R u34 Z2122 34),Z3633,Z5954⟩,⟨⟨(R Z1040 u116 116),(R Z7209 u110 110),(R Z1040 u116 116),(R Z1040 u116 116)⟩,(R Z2646 u99 99),(R (R Z4044 u8 8) u72 72),Z6228⟩⟩,⟨⟨⟨(R u1 Z103 1),Z6731,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u91 Z1387 91),(R (R Z7476 u80 80) u110 110),(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u121 Z2934 121),(R (R Z4837 u8 8) u72 72)⟩,⟨⟨(R u27 Z518 27),Z6903,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R (R u34 (R Z1737 u33 33) 34) u38 38),(R (R (R Z7790 u99 99) u111 111) u128 128),(R (R u34 (R Z1737 u33 33) 34) u38 38),(R (R u34 (R Z1737 u33 33) 34) u38 38)⟩,(R Z3288 u48 48),Z5458⟩,⟨⟨(R (R Z801 u8 8) u48 48),(R Z7068 u80 80),(R (R Z801 u8 8) u48 48),(R (R Z801 u8 8) u48 48)⟩,(R u112 (R u108 Z2262 108) 112),Z3718,(R Z6044 u80 80)⟩,⟨⟨(R u94 Z1141 94),(R (R Z7259 u99 99) u110 110),(R u94 Z1141 94),(R u94 Z1141 94)⟩,(R u101 Z2729 101),Z4456,(R Z6304 u80 80)⟩⟩,⟨⟨⟨Z191,(R Z6755 u99 99),Z191,Z191⟩,⟨(R u91 Z1429 91),(R Z7507 u111 111),(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R u121 Z2973 121),(R (R Z4889 u8 8) u72 72)⟩,⟨⟨Z605,(R Z6931 u128 128),Z605,Z605⟩,(R u101 Z1895 101),Z3373,Z5750⟩,⟨⟨Z930,(R (R (R Z7106 u21 21) u85 85) u128 128),Z930,Z930⟩,Z2335,Z3813,Z6101⟩,⟨⟨Z1199,(R Z7304 u80 80),Z1199,Z1199⟩,Z2783,Z4684,Z6354⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z6469 u110 110),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1249,(R Z7390 u111 111),Z1249,Z1249⟩,Z2839,(R (R Z4767 u8 8) u72 72)⟩,⟨⟨Z300,Z6803,Z300,Z300⟩,⟨(R u94 Z1546 94),(R (R (R Z7603 u21 21) u85 85) u99 99),(R u94 Z1546 94),(R u94 Z1546 94)⟩,(R u121 Z3142 121),(R Z5156 u36 36)⟩,⟨⟨Z676,(R Z6976 u110 110),Z676,Z676⟩,(R u112 (R u104 Z2045 104) 112),Z3539,Z5858⟩,⟨⟨(R u52 Z1005 52),(R Z7187 u128 128),(R u52 Z1005 52),(R u52 Z1005 52)⟩,(R (R Z2588 u98 98) u116 116),(R (R Z3982 u8 8) u72 72),(R (R Z6182 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z6678 u111 111),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u94 Z1350 94),(R (R (R Z7421 u21 21) u80 80) u85 85),(R u94 Z1350 94),(R u94 Z1350 94)⟩,Z2874,(R (R (R Z4803 u8 8) u36 36) u72 72)⟩,⟨⟨Z472,(R Z6871 u110 110),Z472,Z472⟩,⟨(R u91 Z1598 91),(R (R Z7673 u110 110) u111 111),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R (R Z3262 u111 111) u128 128),Z5386⟩,⟨⟨Z733,(R Z7035 u128 128),Z733,Z733⟩,(R u34 Z2137 34),Z3641,(R (R Z5978 u21 21) u85 85)⟩,⟨⟨Z1108,(R (R Z7215 u21 21) u85 85),Z1108,Z1108⟩,(R u52 Z2652 52),Z4122,(R Z6234 u80 80)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z6735 u21 21) u85 85),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u91 Z1391 91),(R (R Z7481 u80 80) u111 111),(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R u121 Z2939 121),(R (R Z4856 u8 8) u72 72)⟩,⟨⟨(R u91 Z550 91),(R Z6911 u110 110),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R (R Z1789 u33 33) u36 36),(R (R Z7841 u110 110) u128 128),(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,Z3321,Z5498⟩,⟨⟨Z883,(R (R Z7081 u80 80) u128 128),Z883,Z883⟩,(R u112 (R u108 Z2267 108) 112),Z3746,(R (R Z6052 u21 21) u85 85)⟩,⟨⟨Z1158,(R (R Z7278 u110 110) u111 111),Z1158,Z1158⟩,(R u101 Z2740 101),Z4546,(R (R Z6326 u80 80) u110 110)⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z6762,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u94 Z1527 94),(R Z7536 u99 99),(R u94 Z1527 94),(R u94 Z1527 94)⟩,(R u121 Z2978 121),(R (R Z4894 u8 8) u72 72)⟩,⟨⟨(R Z612 u80 80),(R (R Z6940 u80 80) u110 110),(R Z612 u80 80),(R Z612 u80 80)⟩,(R u101 Z1901 101),Z3380,(R Z5775 u36 36)⟩,⟨⟨Z934,Z7115,Z934,Z934⟩,(R (R Z2351 u38 38) u48 48),Z3818,(R Z6112 u80 80)⟩,⟨⟨Z1205,(R Z7319 u128 128),Z1205,Z1205⟩,Z2794,Z4714,Z6390⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18390 ok18390)
