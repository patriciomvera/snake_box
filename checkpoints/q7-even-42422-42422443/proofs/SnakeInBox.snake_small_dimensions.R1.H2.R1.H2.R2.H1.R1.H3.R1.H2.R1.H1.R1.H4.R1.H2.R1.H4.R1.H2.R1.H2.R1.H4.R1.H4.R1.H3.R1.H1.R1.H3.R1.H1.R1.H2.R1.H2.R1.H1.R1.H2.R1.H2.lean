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
private def s16354 : Store4 := (node (node (node (node (node (node (lf 1138823) (lf 8412724190796216795166) (lf 1138823) (lf 1138823)) (node (lf 11363716797751741530148) (lf 999907975236288582) (lf 11363716797751741530148) (lf 11363716797751741530148)) (lf 128108608413863) (lf 3408255)) (node (node (lf 117110136283283) (lf 9298194964217533874272) (lf 117110136283283) (lf 117110136283283)) (lf 17114325151) (lf 70926084186193) (lf 107213927350316)) (node (node (lf 88521357615247) (lf 999876089398984716) (lf 88521357615247) (lf 88521357615247)) (lf 7584096337) (lf 8389615675) (lf 1008923977362178134)) (node (node (lf 1035923583015338118) (lf 990876586591420442) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 69825498701911) (lf 141304359002305) (lf 8264916049926136627228))) (node (node (node (lf 10134610055) (lf 125351842578472) (lf 10134610055) (lf 10134610055)) (lf 1564851) (lf 62129454227529) (lf 1135014318682636312)) (node (node (lf 14429642899) (lf 990890334245060628) (lf 14429642899) (lf 14429642899)) (lf 869299194036617376) (lf 2007219) (lf 963877534721294388)) (node (node (lf 1318945) (lf 8117234003248553295886) (lf 1318945) (lf 1318945)) (lf 134155184283796) (lf 14020102025498824900700) (lf 1035953271707844708)) (node (node (lf 97318390243469) (lf 1153009474127659040) (lf 97318390243469) (lf 97318390243469)) (lf 70925010329693) (lf 3178773) (lf 7822230220953321111580))) (node (node (node (lf 10470137994) (lf 1135002771931398190) (lf 10470137994) (lf 10470137994)) (lf 4362543129) (lf 16040960235) (lf 1035935127148740636)) (node (node (lf 8043492070650799079562) (lf 639588118269378572) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 4899528773) (lf 8389566517) (lf 1135014320964337722)) (node (node (lf 123705863938201) (lf 120955809267726) (lf 123705863938201) (lf 123705863938201)) (lf 8120885273) (lf 115457138711704186634616894) (lf 1144050654123114616)) (node (node (lf 131404458745999) (lf 1062939679261229092) (lf 131404458745999) (lf 131404458745999)) (lf 123710025212065) (lf 3440955) (lf 8412670146501176623132))) (node (node (node (lf 5436219405) (lf 1008916275210747976) (lf 5436219405) (lf 5436219405)) (lf 4362592315) (lf 69826572574767) (lf 107214463729704)) (node (node (lf 121506572230805) (lf 90169349013516) (lf 121506572230805) (lf 121506572230805)) (lf 663621) (lf 974951) (lf 1144019867797536832)) (node (node (lf 99517413499043) (lf 8117360107336654782484) (lf 99517413499043) (lf 99517413499043)) (lf 1810525) (lf 70927023808577) (lf 9150296715071022415900)) (node (node (lf 4362477609) (lf 15570108484) (lf 4362477609) (lf 4362477609)) (lf 128108474425509) (lf 3482023) (lf 9371972895929856196636)))) (node (node (node (node (lf 1204363) (lf 95665028186152) (lf 1204363) (lf 1204363)) (node (lf 134702322458773) (lf 1153042459476590672) (lf 134702322458773) (lf 134702322458773)) (lf 9076870068535266394278) (lf 702645114081869848)) (node (node (lf 810733705035423890) (lf 9298276029010826690656) (lf 810733705035423890) (lf 810733705035423890)) (lf 11806492703664705568816) (lf 62129454063665) (lf 878304193596047406)) (node (node (lf 122606352326799) (lf 1152998479011282956) (lf 122606352326799) (lf 122606352326799)) (lf 14698602707) (lf 16980599003) (lf 1135024766928781398)) (node (node (lf 10920940896786848227366) (lf 10737975328) (lf 10920940896786848227366) (lf 10920940896786848227366)) (lf 140202833862871) (lf 141304224751809) (lf 9297933718055750565916))) (node (node (node (lf 13356032135) (lf 136347495825448) (lf 13356032135) (lf 13356032135)) (lf 1564823) (lf 57731139051561) (lf 85771235426332)) (node (node (lf 88520954929301) (lf 135801497747504) (lf 88520954929301) (lf 88520954929301)) (lf 9445602264933327044768) (lf 2056403) (lf 107214464221236)) (node (node (lf 6509830175) (lf 8191075022739054264334) (lf 6509830175) (lf 6509830175)) (lf 122609976533143) (lf 141304224719085) (lf 1135032463510175844)) (node (node (lf 96768634421388) (lf 9445732852826087604256) (lf 96768634421388) (lf 96768634421388)) (lf 70925010329681) (lf 3408169) (lf 8412553052910864777244))) (node (node (node (lf 927828394254614662) (lf 1008908578629353530) (lf 927828394254614662) (lf 927828394254614662)) (lf 12953526453) (lf 16846282987) (lf 1116999920441557020)) (node (node (lf 1286173) (lf 666609715228344332) (lf 1286173) (lf 1286173)) (lf 15638012103) (lf 16980582645) (lf 954870336271843392)) (node (node (lf 1008911880453079196) (lf 891790796914212878) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 8120868889) (lf 9445881521099734106334) (lf 7896161310237346398232)) (node (node (lf 1071961176731410574) (lf 96762392510512) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 123709958095008) (lf 3440961) (lf 9371900838335818137628))) (node (node (node (lf 10134659219) (lf 8265105231896812109908) (lf 10134659219) (lf 10134659219)) (lf 4228341791) (lf 1144045712696983726) (lf 116561319460904)) (node (node (lf 121506840682637) (lf 7305703363693911605260) (lf 121506840682637) (lf 121506840682637)) (lf 761925) (lf 2023655) (lf 109964249923656)) (node (node (lf 125355869642914) (lf 81369229721620) (lf 125355869642914) (lf 125355869642914)) (lf 68725718556701) (lf 70926889590897) (lf 864776894657396764)) (node (node (lf 106114751783085) (lf 14764703824) (lf 106114751783085) (lf 106114751783085)) (lf 134706081079461) (lf 3424633) (lf 1116978477548830748)))) (node (node (node (node (lf 1597587) (lf 1026930672914726952) (lf 1597587) (lf 1597587)) (node (lf 516153) (lf 9445732885811436437596) (lf 516153) (lf 516153)) (lf 62129454243941) (lf 878300893584719896)) (node (node (lf 954862087519273109) (lf 1117018059967430756) (lf 954862087519273109) (lf 954862087519273109)) (lf 11806492703664302850080) (lf 111225898279995991730552880) (lf 1026927929101942830)) (node (node (lf 122606218076303) (lf 9445624755439914237964) (lf 122606218076303) (lf 122606218076303)) (lf 1744981) (lf 16846250171) (lf 123154631360608)) (node (node (lf 1417261) (lf 127554087092256) (lf 1417261) (lf 1417261)) (lf 8265145767599913156766) (lf 1157564759124410560) (lf 7895990175650529263644))) (node (node (node (lf 1638534) (lf 8265096202707324796972) (lf 1638534) (lf 1638534)) (lf 2023575) (lf 66527500509225) (lf 864776899690758172)) (node (node (lf 12416393365) (lf 135802974240838) (lf 12416393365) (lf 12416393365)) (lf 1859779) (lf 9224480056518695862450) (lf 878307492936286266)) (node (node (lf 4362346521) (lf 792711604306575374) (lf 4362346521) (lf 4362346521)) (lf 1108007568553853078) (lf 1153060609606975724) (lf 1135033563021803622)) (node (node (lf 3288719375) (lf 8117360116132747804708) (lf 3288719375) (lf 3288719375)) (lf 8657838173) (lf 3522863) (lf 7822284264148849655836))) (node (node (node (lf 2214715405) (lf 9298167925027583557696) (lf 2214715405) (lf 2214715405)) (lf 16711688377) (lf 138554371817700) (lf 878300893987373086)) (node (node (lf 51129237069845) (lf 84671790792716) (lf 51129237069845) (lf 51129237069845)) (lf 1925327) (lf 16980549861) (lf 1026927930309902400)) (node (node (lf 11208532131) (lf 693635711039127572) (lf 11208532131) (lf 11208532131)) (lf 16846135515) (lf 9408965512754617893054) (lf 9150548914451132366872)) (node (node (lf 35737416622121) (lf 990888681219424304) (lf 35737416622121) (lf 35737416622121)) (lf 15504007331) (lf 3457381) (lf 1008892085954936860))) (node (node (node (lf 14161240211) (lf 9150593983432754987092) (lf 14161240211) (lf 14161240211)) (lf 12953575599) (lf 70926084202605) (lf 13087146024)) (node (node (lf 990879889489084556) (lf 108861046964236) (lf 990879889489084556) (lf 990879889489084556)) (lf 16040714439) (lf 141303956185273) (lf 1008922877850550356)) (node (node (lf 3154452519) (lf 8191345242015231868948) (lf 3154452519) (lf 3154452519)) (lf 139103322218653) (lf 70926889525313) (lf 1035913683047612444)) (node (node (lf 12886352046) (lf 108857020432452) (lf 12886352046) (lf 12886352046)) (lf 1099008066820260004) (lf 3187075) (lf 9372062967922403770396)))) (node (node (node (node (lf 1171591) (lf 1135023662652096552) (lf 1171591) (lf 1171591)) (lf 1564857) (lf 62129454243881) (lf 1008913529116033048)) (node (node (lf 10671562903) (lf 1144052852273938544) (lf 10671562903) (lf 10671562903)) (lf 106115288670369) (lf 2023669) (lf 1144021519413788718)) (node (node (lf 8191210140627843104918) (lf 9445723834631716569100) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 134155184283858) (lf 70926889492573) (lf 1135030260728823904)) (node (node (lf 3020201997) (lf 1062937480237973536) (lf 3020201997) (lf 3020201997)) (lf 9371950412022486253726) (lf 3318163) (lf 783712104586002460))) (node (node (node (lf 1171595) (lf 1116987273641852972) (lf 1171595) (lf 1171595)) (lf 3825639465) (lf 136904835899593) (lf 963856091493089308)) (node (node (lf 1270031589472165906) (lf 6493893502061884063756) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 127008023060679) (lf 8121131093) (lf 1026927929907249210)) (node (node (lf 106113677910173) (lf 8560081961807954444302) (lf 106113677910173) (lf 106113677910173)) (lf 8120885333) (lf 1153060609204256988) (lf 138551552344176)) (node (node (lf 131403519221927) (lf 127554355527716) (lf 131403519221927) (lf 131403519221927)) (lf 8657838161) (lf 3473717) (lf 7822320292945868685340))) (node (node (node (lf 5436088335) (lf 1144019866925006912) (lf 5436088335) (lf 5436088335)) (lf 137451705688242) (lf 138554371768492) (lf 1116999920575774750)) (node (node (lf 51129505521677) (lf 720652910756888588) (lf 51129505521677) (lf 51129505521677)) (lf 1925339) (lf 16443547829) (lf 1116998270033264704)) (node (node (lf 29140078370853) (lf 8117288049742616723476) (lf 29140078370853) (lf 29140078370853)) (lf 14967070875) (lf 70927023841377) (lf 7895918118056491204636)) (node (node (lf 62126769446959) (lf 8781695110963702595632) (lf 62126769446959) (lf 62126769446959)) (lf 107598678076773038304280612) (lf 3424615) (lf 8486529180390187106332))) (node (node (node (lf 46732801187861) (lf 1008923971792142422) (lf 46732801187861) (lf 46732801187861)) (lf 12819325087) (lf 70926084202545) (lf 878300894926897196)) (node (node (lf 52229017165851) (lf 130851279847436) (lf 52229017165851) (lf 52229017165851)) (lf 16040714383) (lf 1121531563521933496) (lf 1117009268907638868)) (node (node (lf 15503515811) (lf 7305631313796454940698) (lf 15503515811) (lf 15503515811)) (lf 1135030266232520860) (lf 70926620958785) (lf 1144000075715117084)) (node (node (lf 1482931) (lf 130849266335812) (lf 1482931) (lf 1482931)) (lf 108203214755541699262988326) (lf 3441021) (lf 86868935114782))))) (node (node (node (node (node (lf 1204359) (lf 9298167906335885885470) (lf 1204359) (lf 1204359)) (node (lf 11363716797751741530132) (lf 1044943972181082182) (lf 11363716797751741530132) (lf 11363716797751741530132)) (lf 131407143526599) (lf 3441023)) (node (node (lf 99516339658901) (lf 1117015860944175200) (lf 99516339658901) (lf 99516339658901)) (lf 1581121) (lf 62129722499121) (lf 1116999921515298860)) (node (node (lf 122606352326811) (lf 1044912086343778316) (lf 122606352326811) (lf 122606352326811)) (lf 5839167571) (lf 8523833403) (lf 1026938375871692886)) (node (node (lf 89464347826477860678582308) (lf 792721500716531744) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 53332690001951) (lf 141304358969537) (lf 8412490002516081475612))) (node (node (node (lf 11208351879) (lf 1117018059967332392) (lf 11208351879) (lf 11208351879)) (lf 1466535) (lf 62129454227497) (lf 1144021517937393688)) (node (node (lf 14429708439) (lf 1112510064172433428) (lf 14429708439) (lf 14429708439)) (lf 1153027620231119024) (lf 2056439) (lf 1008913530995081268)) (node (node (lf 2214846493) (lf 6493974567954688507918) (lf 2214846493) (lf 2214846493)) (lf 6376054855) (lf 141304224768237) (lf 125353654616164)) (node (node (lf 130304007577765) (lf 8191345248612301635616) (lf 130304007577765) (lf 130304007577765)) (lf 53332690051105) (lf 3162395) (lf 8264952078723155656732))) (node (node (node (lf 11543879818) (lf 8265096210403906191418) (lf 11543879818) (lf 11543879818)) (lf 8120705081) (lf 15906726115) (lf 85771236016156)) (node (node (lf 8043618172539944263818) (lf 8117206980551277395980) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 5436416069) (lf 7852564565) (lf 1144021520219095098)) (node (node (lf 123708011454621) (lf 130851414065166) (lf 123708011454621) (lf 123708011454621)) (lf 8120967253) (lf 141304358887647) (lf 1144050657881211000)) (node (node (lf 855780697969049742) (lf 990882084149657636) (lf 855780697969049742) (lf 855780697969049742)) (lf 141302345490593) (lf 3522875) (lf 954848890426392604))) (node (node (node (lf 5436219425) (lf 1026930673720262728) (lf 5436219425) (lf 5436219425)) (lf 4362592303) (lf 69826438291503) (lf 107214866432040)) (node (node (lf 121506572230797) (lf 738667309266403340) (lf 121506572230797) (lf 121506572230797)) (lf 761937) (lf 974935) (lf 1144021520621748288)) (node (node (lf 125906229436579) (lf 9932668948) (lf 125906229436579) (lf 125906229436579)) (lf 68725987057749) (lf 70927023743073) (lf 9371657643955939688476)) (node (node (lf 62126769446953) (lf 15838576708) (lf 62126769446953) (lf 62126769446953)) (lf 130307497681061) (lf 3359091) (lf 1035913683719208988)))) (node (node (node (node (lf 1335435) (lf 954865381221548072) (lf 1335435) (lf 1335435)) (node (lf 828761849185206420) (lf 1153043558988234832) (lf 828761849185206420) (lf 828761849185206420)) (lf 9076843046387410583718) (lf 878287699444989976)) (node (node (lf 954848893111279762) (lf 9372063005305799114848) (lf 954848893111279762) (lf 954848893111279762)) (lf 11806492703664705568800) (lf 70926083956785) (lf 878307492130979886)) (node (node (lf 122608365609119) (lf 891789697402585100) (lf 122608365609119) (lf 122608365609119)) (lf 14430134419) (lf 16980598971) (lf 1144031966183538774)) (node (node (lf 10920940896786848227364) (lf 10738073632) (lf 10920940896786848227364) (lf 10920940896786848227364)) (lf 140202833862815) (lf 141304224555201) (lf 9371720694350722990108))) (node (node (node (lf 13490135175) (lf 138546787516456) (lf 13490135175) (lf 13490135175)) (lf 2023615) (lf 66528037642313) (lf 878296495806578716)) (node (node (lf 10268893333) (lf 1466436) (lf 10268893333) (lf 10268893333)) (lf 1153027619828400288) (lf 2056371) (lf 1116999922052169780)) (node (node (lf 2214830105) (lf 8560009904213916385294) (lf 2214830105) (lf 2214830105)) (lf 1108007568553951430) (lf 141304224719069) (lf 1144039662764933220)) (node (node (lf 129754184655012) (lf 9445804910420125663264) (lf 129754184655012) (lf 129754184655012)) (lf 53332689952801) (lf 3457321) (lf 837755300114546716))) (node (node (node (lf 927837190347636870) (lf 1116994970223247418) (lf 927837190347636870) (lf 927837190347636870)) (lf 12416622745) (lf 1941613) (lf 1134992877333479452)) (node (node (lf 18143888236557) (lf 8117234002149041668108) (lf 18143888236557) (lf 18143888236557)) (lf 15570903238) (lf 16712114405) (lf 963877535526600768)) (node (node (lf 1008911880453079192) (lf 9445624756539425865742) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 8120967193) (lf 9445881521099734106302) (lf 8265096191712208519192)) (node (node (lf 1450033) (lf 990888681219326000) (lf 1450033) (lf 1450033)) (lf 140752589668512) (lf 3522881) (lf 8265105201110486532124))) (node (node (node (lf 10403094675) (lf 9150548947436481200212) (lf 10403094675) (lf 10403094675)) (lf 8523341883) (lf 1076488969238724782) (lf 123158389325864)) (node (node (lf 121506572181645) (lf 792710505600253964) (lf 121506572181645) (lf 121506572181645)) (lf 892997) (lf 2023639) (lf 1117002668079775816)) (node (node (lf 125356406513826) (lf 990873288056537108) (lf 125356406513826) (lf 125356406513826)) (lf 139103322218715) (lf 70926889590881) (lf 954848888546983964)) (node (node (lf 105564995961004) (lf 14898937936) (lf 105564995961004) (lf 105564995961004)) (lf 1099008067021611234) (lf 3449251) (lf 1134992876326748188)))) (node (node (node (node (lf 1597603) (lf 109958679560232) (lf 1597603) (lf 1597603)) (lf 466983) (lf 66527500755045) (lf 878307490654584856)) (node (node (lf 2080579607) (lf 1117019159479058534) (lf 2080579607) (lf 2080579607)) (lf 106115691323553) (lf 1007733) (lf 107214061568046)) (node (node (lf 122606218043535) (lf 990868890010124300) (lf 122606218043535) (lf 122606218043535)) (lf 6241820741) (lf 9372081034554964132026) (lf 123158389456992)) (node (node (lf 3288703013) (lf 130852622024736) (lf 3288703013) (lf 3288703013)) (lf 9371954918371161194654) (lf 1157564759124213952) (lf 8264925057125391384604))) (node (node (node (lf 13423018118) (lf 1008900882047959084) (lf 13423018118) (lf 13423018118)) (lf 9076653869361316282518) (lf 136904835916005) (lf 878307490923020316)) (node (node (lf 12416458905) (lf 135805658841168) (lf 12416458905) (lf 12416458905)) (lf 55531042054213) (lf 2007157) (lf 954870335869190202)) (node (node (lf 6509830169) (lf 7305703364793423233038) (lf 6509830169) (lf 6509830169)) (lf 9076798001593970114710) (lf 1153060609606975708) (lf 1144040762276560998)) (node (node (lf 7449485359) (lf 8781442902787499622436) (lf 7449485359) (lf 7449485359)) (lf 70925010313297) (lf 3375413) (lf 8265006121918684200988))) (node (node (node (lf 3288457229) (lf 9371954901322555981888) (lf 3288457229) (lf 3288457229)) (lf 16711622809) (lf 130307833233580) (lf 954870333990141982)) (node (node (lf 51129237069837) (lf 693631312992616460) (lf 51129237069837) (lf 51129237069837)) (lf 1695883) (lf 16980549845) (lf 1035935129564659776)) (node (node (lf 15235063971) (lf 7305604288900155785236) (lf 15235063971) (lf 15235063971)) (lf 14832853147) (lf 2105473) (lf 9150593950447406153752)) (node (node (lf 3288719401) (lf 1044931877553176624) (lf 3288719401) (lf 3288719401)) (lf 15772442787) (lf 3539301) (lf 9150593952646429409308))) (node (node (node (lf 7748434236364146507923) (lf 1026937270790029396) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12953575583) (lf 62129856946257) (lf 136352529055784)) (node (node (lf 990878240020267148) (lf 9395896332) (lf 990878240020267148) (lf 990878240020267148)) (lf 13893165199) (lf 1153058410315284712) (lf 1026937276360065108)) (node (node (lf 6912548903) (lf 9445723839029763080212) (lf 6912548903) (lf 6912548903)) (lf 139103053717661) (lf 70926889394241) (lf 85769423487004)) (node (node (lf 12886352044) (lf 1044943972181000260) (lf 12886352044) (lf 12886352044)) (lf 1099008067021611172) (lf 3375485) (lf 9372080982320913285148)))) (node (node (node (node (lf 1237127) (lf 123152819290152) (lf 1237127) (lf 1237127)) (lf 1515687) (lf 66527500755017) (lf 1035935126880305176)) (node (node (lf 10268893319) (lf 9372081032898448162936) (lf 10268893319) (lf 10268893319)) (lf 141300197695665) (lf 2056437) (lf 878304193998700596)) (node (node (lf 8191210140627843104910) (lf 8781695091172493295628) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 120960574963860) (lf 114852675792889672658419804) (lf 1135030264486920288)) (node (node (lf 7315234853) (lf 990879885126402080) (lf 7315234853) (lf 7315234853)) (lf 1843297) (lf 3547567) (lf 9150368772665060474908))) (node (node (node (lf 1269899) (lf 1144008871808729132) (lf 1269899) (lf 1269899)) (lf 3825639449) (lf 136355080093924) (lf 963877533110681628)) (node (node (lf 102815008792731) (lf 78074720927756) (lf 102815008792731) (lf 102815008792731)) (lf 7896134315035445444742) (lf 8121131061) (lf 1035935129162006586)) (node (node (lf 106113677910169) (lf 9530015758) (lf 106113677910169) (lf 106113677910169)) (lf 5839167513) (lf 2089087) (lf 139651063988336)) (node (node (lf 131404458762415) (lf 129753378816036) (lf 131404458762415) (lf 131404458762415)) (lf 6510223393) (lf 3522869) (lf 8265042150715703230492))) (node (node (node (lf 5436219407) (lf 9298276011418640646208) (lf 5436219407) (lf 5436219407)) (lf 1126004372998078618) (lf 1957999) (lf 1144021518340046878)) (node (node (lf 51129237020685) (lf 720652911562194956) (lf 51129237020685) (lf 51129237020685)) (lf 1794187) (lf 16443416757) (lf 1116999922857476160)) (node (node (lf 55528357437477) (lf 738671707312914452) (lf 55528357437477) (lf 55528357437477)) (lf 14698569883) (lf 70927023841345) (lf 8264852999531353325596)) (node (node (lf 7583703087) (lf 655428) (lf 7583703087) (lf 7583703087)) (lf 107598382910851810972958756) (lf 3539303) (lf 1026906484464451612))) (node (node (node (lf 83418980732527781374738436) (lf 9150593984532266614870) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 17114325179) (lf 62129856716849) (lf 954870334929666092)) (node (node (lf 52229017165847) (lf 891789696731480076) (lf 52229017165847) (lf 52229017165847)) (lf 925777) (lf 1153058410315186360) (lf 1135023663659057236)) (node (node (lf 11745419399) (lf 10335420442) (lf 11745419399) (lf 11745419399)) (lf 1135028616763703452) (lf 70926084087873) (lf 6420241642551826022428)) (node (node (lf 1532083) (lf 1062971565098647620) (lf 1532083) (lf 1532083)) (lf 131407277777123) (lf 3539325) (lf 1116979577059868702))))) (node (node (node (node (node (lf 1335431) (lf 1116979577060458526) (lf 1335431) (lf 1335431)) (node (lf 93091568007182266614972436) (lf 1153030364848586822) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 131407143297191) (lf 3473791)) (node (node (lf 117108525703317) (lf 1135030259722092640) (lf 117108525703317) (lf 117108525703317)) (lf 70922862469153) (lf 70926084153425) (lf 1144021519279570988)) (node (node (lf 88521357582479) (lf 1062926485121695756) (lf 88521357582479) (lf 88521357582479)) (lf 14430150867) (lf 17114833147) (lf 117660831318102)) (node (node (lf 10920940892388331929636) (lf 8191147090228696973344) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 69825498701855) (lf 141304358772929) (lf 774704905331245084))) (node (node (node (lf 13355835527) (lf 126451354222632) (lf 13355835527) (lf 13355835527)) (lf 1466519) (lf 66527500738633) (lf 711654512359882780)) (node (node (lf 7895918115861830975622) (lf 12013928496) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1153027620231119008) (lf 2023635) (lf 1026927929504596020)) (node (node (lf 35736342749209) (lf 87970459942926) (lf 35736342749209) (lf 35736342749209)) (lf 122609976631495) (lf 141304224768221) (lf 125357412712548)) (node (node (lf 130304007577741) (lf 9445723845626832846880) (lf 130304007577741) (lf 130304007577741)) (lf 6510338129) (lf 3293467) (lf 7822257242551085383708))) (node (node (node (lf 3154370575) (lf 954865383100809274) (lf 3154370575) (lf 3154370575)) (lf 3825541145) (lf 16846266603) (lf 107212853608476)) (node (node (lf 8043618171440365453450) (lf 8781289767206029213708) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 7047028805) (lf 7852564533) (lf 900825487919087680)) (node (node (lf 123708011454617) (lf 990869989521653774) (lf 123708011454617) (lf 123708011454617)) (lf 6510256153) (lf 141304358887615) (lf 1144052856904466556)) (node (node (lf 1071961176731410598) (lf 11811717168) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 141302345474209) (lf 3375425) (lf 9150539909450900865052))) (node (node (node (lf 1225023082331373580) (lf 9150611991234194735176) (lf 1225023082331373580) (lf 1225023082331373580)) (lf 4362592287) (lf 140203773452463) (lf 107215269134376)) (node (node (lf 88521223348365) (lf 8117306059743079727116) (lf 88521223348365) (lf 88521223348365)) (lf 893009) (lf 2040055) (lf 1008916280780783688)) (node (node (lf 125906229502117) (lf 9932767252) (lf 125906229502117) (lf 125906229502117)) (lf 53332555767837) (lf 70927023743041) (lf 774704900767809564)) (node (node (lf 7583703081) (lf 15972810820) (lf 7583703081) (lf 7583703081)) (lf 134706081112293) (lf 3375481) (lf 9150620974244193681436)))) (node (node (node (node (lf 1597579) (lf 1008908577555300392) (lf 1597579) (lf 1597579)) (node (lf 1098979476296319140) (lf 1071984262045827152) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 9076870067985174806694) (lf 107212584583192)) (node (node (lf 954862087250813074) (lf 1035953266137808996) (lf 954862087250813074) (lf 954862087250813074)) (lf 11806492703664705503264) (lf 111225898279995991999184976) (lf 954870335063883822)) (node (node (lf 87421577519247) (lf 8191246158425383026700) (lf 87421577519247) (lf 87421577519247)) (lf 14698569875) (lf 17114816731) (lf 1026943873429831776)) (node (node (lf 3959808045) (lf 120957017227296) (lf 3959808045) (lf 3959808045)) (lf 140202699579551) (lf 141303956119745) (lf 6862972507520915324956))) (node (node (node (lf 1245318) (lf 139646433361960) (lf 1245318) (lf 1245318)) (lf 1368215) (lf 66528037642281) (lf 878297595318222876)) (node (node (lf 10805780631) (lf 2023492) (lf 10805780631) (lf 10805780631)) (lf 1630403) (lf 1859795) (lf 1135014320561684532)) (node (node (lf 4362346525) (lf 6493992582353198022670) (lf 4362346525) (lf 4362346525)) (lf 1108007568553951382) (lf 141304224653533) (lf 126456924340326)) (node (node (lf 129754184654988) (lf 792723698934480932) (lf 129754184654988) (lf 129754184654988)) (lf 70925010329633) (lf 3522857) (lf 9150422815860589019164))) (node (node (node (lf 927837191354310794) (lf 1008911877164236864) (lf 927837191354310794) (lf 927837191354310794)) (lf 16711622837) (lf 68727060930661) (lf 1135014318951071772)) (node (node (lf 51129505521691) (lf 9445399575458545303564) (lf 51129505521691) (lf 51129505521691)) (lf 1695939) (lf 16712114389) (lf 1008911878976176192)) (node (node (lf 1008911880453062808) (lf 1044913185855504398) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 14967087323) (lf 9445881521099733975230) (lf 9150539907251877609496)) (node (node (lf 26941189365801) (lf 891809488611885104) (lf 26941189365801) (lf 26941189365801)) (lf 6913040483) (lf 3547567) (lf 9371909845535072895004))) (node (node (node (lf 14161191059) (lf 8412724220483030745172) (lf 14161191059) (lf 14161191059)) (lf 8523341871) (lf 1144045712696787118) (lf 125357412614184)) (node (node (lf 720662262378037388) (lf 8117360102938608271372) (lf 720662262378037388) (lf 720662262378037388)) (lf 565261) (lf 8658034793) (lf 1135017070347386952)) (node (node (lf 125356406571173) (lf 999880487445495828) (lf 125356406571173) (lf 125356406571173)) (lf 139103322218709) (lf 70926889590849) (lf 1008892084880736284)) (node (node (lf 11879694508) (lf 15838576720) (lf 11879694508) (lf 11879694508)) (lf 1062977070778040484) (lf 3473785) (lf 1144000075715706908)))) (node (node (node (node (lf 873787397950750854) (lf 1117002666804314152) (lf 873787397950750854) (lf 873787397950750854)) (lf 93696104730989123072213014) (lf 57731273498665) (lf 954870333587488792)) (node (node (lf 5838675991) (lf 1135043453861691504) (lf 5838675991) (lf 5838675991)) (lf 141300197744817) (lf 958563) (lf 1116999921649516590)) (node (node (lf 7010483411371519295630) (lf 1071933684510752780) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 6241820693) (lf 2072701) (lf 1117015862219309152)) (node (node (lf 3288702989) (lf 891800691847757856) (lf 3288702989) (lf 3288702989)) (lf 9371954918371161129118) (lf 1157564758855778496) (lf 8412499009715336232988))) (node (node (node (lf 1638552) (lf 9150593961442522431532) (lf 1638552) (lf 1638552)) (lf 1515577) (lf 128108608659657) (lf 954848892238331932)) (node (node (lf 828750302635278484) (lf 1112519964609069148) (lf 828750302635278484) (lf 828750302635278484)) (lf 1630279) (lf 8389599349) (lf 963877535123947578)) (node (node (lf 6510092321) (lf 792711605111881742) (lf 6510092321) (lf 6510092321)) (lf 6510272597) (lf 1153060609606910172) (lf 136348770959472)) (node (node (lf 91277957943850287122137102) (lf 11006410788) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 53332555735073) (lf 3391797) (lf 864776897878818844))) (node (node (node (lf 5435940877) (lf 1116998268758130752) (lf 5435940877) (lf 5435940877)) (lf 11585104751532957909018) (lf 138554371817644) (lf 1008913529518686238)) (node (node (lf 18143888187405) (lf 6493974566855176880140) (lf 18143888187405) (lf 18143888187405)) (lf 1794243) (lf 16980549813) (lf 105562445316160)) (node (node (lf 1017911383462019235) (lf 87970862596116) (lf 1017911383462019235) (lf 1017911383462019235)) (lf 14967070931) (lf 70927023841401) (lf 6420178592157042720796)) (node (node (lf 62125695688745) (lf 1071953475720052784) (lf 62125695688745) (lf 62125695688745)) (lf 8634112179769926238370) (lf 3359079) (lf 9298167905236374257692))) (node (node (node (lf 1220629) (lf 9298185950421209350228) (lf 1220629) (lf 1220629)) (lf 17114341567) (lf 62129856946225) (lf 138551552344104)) (node (node (lf 990879889489035404) (lf 120955675049996) (lf 990879889489035404) (lf 990879889489035404)) (lf 16040845519) (lf 9445854497302812360888) (lf 1035944475614822484)) (node (node (lf 6912598055) (lf 6493974574551758274586) (lf 6912598055) (lf 6912598055)) (lf 1135030266232520916) (lf 70926621089889) (lf 1116978477548240924)) (node (node (lf 434227) (lf 120952453726276) (lf 434227) (lf 434227)) (lf 1892455) (lf 3391869) (lf 954849988058611742)))) (node (node (node (node (lf 1368199) (lf 1135030259721961512) (lf 1368199) (lf 1368199)) (lf 1515671) (lf 66527500754985) (lf 107212585173016)) (node (node (lf 14429659287) (lf 1112497969007476748) (lf 14429659287) (lf 14429659287)) (lf 141300197695649) (lf 2007267) (lf 878307492533633076)) (node (node (lf 8191210140627843072142) (lf 81373390077966) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 134154714497172) (lf 14020102025499227619420) (lf 1144037459983581280)) (node (node (lf 7315234829) (lf 999887084515360800) (lf 7315234829) (lf 7315234829)) (lf 6510338141) (lf 3383707) (lf 9297942725255005323292))) (node (node (node (lf 1155085) (lf 9372062976718496792620) (lf 1155085) (lf 1155085)) (lf 8120639541) (lf 128108541542600) (lf 1008892087766876188)) (node (node (lf 120407194837147) (lf 639588117464072204) (lf 120407194837147) (lf 120407194837147)) (lf 8486430125394151096454) (lf 8389566565) (lf 107214866874426)) (node (node (lf 123708011454623) (lf 108861181181966) (lf 123708011454623) (lf 123708011454623)) (lf 8120967255) (lf 70927023726687) (lf 1135043454868357240)) (node (node (lf 131403519221903) (lf 90165322743844) (lf 131403519221903) (lf 131403519221903)) (lf 70925010214945) (lf 3359031) (lf 9298059818845317169180))) (node (node (node (lf 3288604685) (lf 9372062987713613070400) (lf 3288604685) (lf 3288604685)) (lf 137451504287898) (lf 69826572574823) (lf 107213926793256)) (node (node (lf 88521223397517) (lf 8191075021639542636556) (lf 88521223397517) (lf 88521223397517)) (lf 1925259) (lf 991351) (lf 1135012668542779456)) (node (node (lf 55528894308389) (lf 8117306064141126238228) (lf 55528894308389) (lf 55528894308389)) (lf 16846119067) (lf 70927023808625) (lf 8412426952121298173980)) (node (node (lf 3288703017) (lf 14764703812) (lf 3288703017) (lf 3288703017)) (lf 107598678076773038304034852) (lf 3441009) (lf 9150611967044938924060))) (node (node (node (lf 99516071190675) (lf 9298167937122211463254) (lf 99516071190675) (lf 99516071190675)) (lf 12819226783) (lf 70926084186217) (lf 1008913530458210348)) (node (node (lf 52228882915351) (lf 76971183210508) (lf 52228882915351) (lf 52228882915351)) (lf 6510223433) (lf 2056315) (lf 1135023667417153620)) (node (node (lf 15503581351) (lf 120956614574106) (lf 15503581351) (lf 15503581351)) (lf 1135030266232471708) (lf 141304359002361) (lf 6862963500321660567580)) (node (node (lf 1466531) (lf 1071984262045827140) (lf 1466531) (lf 1466531)) (lf 131407277777095) (lf 3359103) (lf 8265096195010743402526))))) (node (node (node (node (node (lf 1597575) (lf 9298275992726942973982) (lf 1597575) (lf 1597575)) (node (lf 101716973625493) (lf 999920069864292432) (lf 101716973625493) (lf 101716973625493)) (lf 9076870068535266394310) (lf 3539327)) (node (node (lf 117110136316053) (lf 1144037459111051360) (lf 117110136316053) (lf 117110136316053)) (lf 11806208975238511067168) (lf 70926084153393) (lf 878300895061114926)) (node (node (lf 105014166282383) (lf 1071933684510654476) (lf 105014166282383) (lf 105014166282383)) (lf 14698586323) (lf 16980599019) (lf 1117010368419266646)) (node (node (lf 10920940896786378440740) (lf 8560081971703559094304) (lf 10920940896786378440740) (lf 10920940896786378440740)) (lf 69825364418591) (lf 141304224751841) (lf 9150359765465805717532))) (node (node (node (lf 13355901063) (lf 1117019159478976552) (lf 13355901063) (lf 13355901063)) (lf 1564839) (lf 66527500738601) (lf 878288799225069596)) (node (node (lf 2214797333) (lf 98418102403120) (lf 2214797333) (lf 2214797333)) (lf 1153027620231053472) (lf 2056419) (lf 1035935128759353396)) (node (node (lf 4362346527) (lf 720654011073822734) (lf 4362346527) (lf 4362346527)) (lf 118211661586583) (lf 139105067180253) (lf 1117018065000661092)) (node (node (lf 130303739076749) (lf 8781650066171335786528) (lf 130303739076749) (lf 130303739076749)) (lf 8657838175) (lf 3375401) (lf 8264979100320919928860))) (node (node (node (lf 783713206178758790) (lf 9150539925943575281722) (lf 783713206178758790) (lf 783713206178758790)) (lf 8120639529) (lf 16040943843) (lf 1116978478823964700)) (node (node (lf 8043618172539877081226) (lf 81373255860236) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 7047094345) (lf 7852433461) (lf 900827140743299136)) (node (node (lf 1008894837821505688) (lf 1062927584633323534) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 8120868937) (lf 140203773386943) (lf 8264843990133075312664)) (node (node (lf 1071953480082833550) (lf 11811815472) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 140752589668572) (lf 3408193) (lf 9298113862040845713436))) (node (node (node (lf 1812111379) (lf 1117002666804641864) (lf 1812111379) (lf 1812111379)) (lf 8523358271) (lf 1144045712696983758) (lf 109960491499560)) (node (node (lf 121506840682645) (lf 792710504794947596) (lf 121506840682645) (lf 121506840682645)) (lf 663565) (lf 2089207) (lf 109960491827272)) (node (node (lf 98967590576290) (lf 120956211920916) (lf 98967590576290) (lf 98967590576290)) (lf 68725987057693) (lf 70927023611969) (lf 783712100156768284)) (node (node (lf 7583834161) (lf 17180917828) (lf 7583834161) (lf 7583834161)) (lf 130307766132901) (lf 3408249) (lf 9298194926834138529820)))) (node (node (node (node (lf 1335443) (lf 1116994970222805032) (lf 1335443) (lf 1335443)) (node (lf 1098979476296319124) (lf 1071986461069115472) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 1908841) (lf 878297595049787416)) (node (node (lf 954862087519248530) (lf 9150621013826612281444) (lf 954862087519248530) (lf 954862087519248530)) (lf 96718788228421268019740704) (lf 111225898279995991999184944) (lf 1008913530592428078)) (node (node (lf 105014032031887) (lf 8560181039900245147660) (lf 105014032031887) (lf 105014032031887)) (lf 8043744303020015894674) (lf 17114816699) (lf 1035951072684589152)) (node (node (lf 163830319906850) (lf 122056528871456) (lf 163830319906850) (lf 163830319906850)) (lf 9371954918371161194702) (lf 1157564759124410592) (lf 7822203199355556839452))) (node (node (node (lf 13423018118) (lf 783720900679024684) (lf 13423018118) (lf 13423018118)) (lf 2023591) (lf 62129453998121) (lf 878300893853155356)) (node (node (lf 10805780629) (lf 135805658841156) (lf 10805780629) (lf 10805780629)) (lf 1728707) (lf 1728691) (lf 1144021519816441908)) (node (node (lf 6509830173) (lf 738668409583337486) (lf 6509830173) (lf 6509830173)) (lf 1108003719927611542) (lf 139104664527069) (lf 1117019164512288870)) (node (node (lf 129753983254668) (lf 792723699739787300) (lf 129753983254668) (lf 129753983254668)) (lf 6510321745) (lf 3309867) (lf 9297996768450533867548))) (node (node (node (lf 7600842271574514024582) (lf 9150593972437638709312) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 12953526425) (lf 139104127590573) (lf 1144021518205829148)) (node (node (lf 15944730714125) (lf 6493947545257412608012) (lf 15944730714125) (lf 15944730714125)) (lf 1794255) (lf 16712114357) (lf 1008913531800387648)) (node (node (lf 303139) (lf 84672327663636) (lf 303139) (lf 303139)) (lf 14832853203) (lf 9445881518900173848766) (lf 8265105198911463276568)) (node (node (lf 3288719405) (lf 8560181059691454447664) (lf 3288719405) (lf 3288719405)) (lf 15504023779) (lf 3391845) (lf 8412724189696705167388))) (node (node (node (lf 10403111059) (lf 1008922872280514644) (lf 10403111059) (lf 10403111059)) (lf 12953575611) (lf 1144045712428351662) (lf 126456924258344)) (node (node (lf 990879889489084564) (lf 9395798028) (lf 990879889489084564) (lf 990879889489084564)) (lf 761869) (lf 113643749955258445950943288) (lf 963886881576763476)) (node (node (lf 1368103) (lf 990873288056635412) (lf 1368103) (lf 1368103)) (lf 123709890928797) (lf 70926889525345) (lf 1026906483658653724)) (node (node (lf 105564995961004) (lf 15972810832) (lf 105564995961004) (lf 105564995961004)) (lf 1099005867797004452) (lf 3539321) (lf 9298275991627431346204)))) (node (node (node (node (lf 4630683653) (lf 1008922871206674472) (lf 4630683653) (lf 4630683653)) (lf 1515699) (lf 66528037642343) (lf 963877532842246168)) (node (node (lf 5838725143) (lf 1144050653250650224) (lf 5838725143) (lf 5838725143)) (lf 141300197744801) (lf 111830139851395718072385586) (lf 1135014320159031342)) (node (node (lf 8191075032088930599054) (lf 8191345237617185357836) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 5704818709) (lf 70926889607277) (lf 1117015865977405536)) (node (node (lf 7315267629) (lf 87966299488288) (lf 7315267629) (lf 7315267629)) (lf 9371954918370892693662) (lf 1157563659344150720) (lf 8486285986010308657180))) (node (node (node (lf 1155211) (lf 9371954890327439704108) (lf 1155211) (lf 1155211)) (lf 4362543157) (lf 136904835915977) (lf 954870333855924252)) (node (node (lf 32437673631771) (lf 5903597691702104670220) (lf 32437673631771) (lf 32437673631771)) (lf 127007486189767) (lf 8121131109) (lf 1008913531397734458)) (node (node (lf 88521357631641) (lf 8117360104038119899150) (lf 88521357631641) (lf 88521357631641)) (lf 5839167561) (lf 1139548161054703836) (lf 136352529055856)) (node (node (lf 97318524477583) (lf 11006509092) (lf 97318524477583) (lf 97318524477583)) (lf 70925010313249) (lf 3424565) (lf 9150449837458353291292))) (node (node (node (lf 3288604687) (lf 1135012667536048192) (lf 3288604687) (lf 3288604687)) (lf 104466155454618) (lf 1135037413930598572) (lf 107212987826206)) (node (node (lf 51129505521685) (lf 87970325725196) (lf 51129505521685) (lf 51129505521685)) (lf 1925315) (lf 16443547861) (lf 107215269527616)) (node (node (lf 1351717) (lf 7305631310497920057364) (lf 1351717) (lf 1351717)) (lf 16846151899) (lf 70927023841393) (lf 7822131141761518780444)) (node (node (lf 4362477615) (lf 8191345257408394657840) (lf 4362477615) (lf 4362477615)) (lf 1876069) (lf 3408231) (lf 9371954881531346681884))) (node (node (node (lf 46732801155093) (lf 1135023662652325972) (lf 46732801155093) (lf 46732801155093)) (lf 12819325103) (lf 70926084202577) (lf 139651063988264)) (node (node (lf 1302559) (lf 127552744914956) (lf 1302559) (lf 1302559)) (lf 14966972559) (lf 1153058410315284664) (lf 116561319690324)) (node (node (lf 11745419427) (lf 87971265249306) (lf 11745419427) (lf 11745419427)) (lf 1008927827197329564) (lf 70926621089857) (lf 1134992876326158364)) (node (node (lf 483379) (lf 129749620490308) (lf 483379) (lf 483379)) (lf 108203214782563847118798886) (lf 3416479) (lf 1008893184392364062)))) (node (node (node (node (lf 1630343) (lf 1035953265466703912) (lf 1630343) (lf 1630343)) (lf 2023609) (lf 66528037642341) (lf 1116999920173121560)) (node (node (lf 10671546515) (lf 1112497969141694478) (lf 10671546515) (lf 10671546515)) (lf 141300197630113) (lf 2007251) (lf 954870335466537012)) (node (node (lf 8191210140077751713934) (lf 666610814739972110) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 1098999269653364884) (lf 14020102025499227553884) (lf 1144037463741677664)) (node (node (lf 26941055082509) (lf 1044923081460154400) (lf 26941055082509) (lf 26941055082509)) (lf 53332690051153) (lf 3457297) (lf 9371729701549977747484))) (node (node (node (lf 3020136461) (lf 8265096203806836424750) (lf 3020136461) (lf 3020136461)) (lf 4362543145) (lf 136355080077512) (lf 1008913529384468508)) (node (node (lf 6862900449933387776138) (lf 7305550241306580729868) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 8486466157489704943750) (lf 8389566549) (lf 1116999922454822970)) (node (node (lf 106113677893785) (lf 9530114062) (lf 106113677893785) (lf 106113677893785)) (lf 6510272537) (lf 115457138711704186634747966) (lf 1135043458626453624)) (node (node (lf 131403384938639) (lf 990882084149559332) (lf 131403384938639) (lf 131403384938639)) (lf 141302345490653) (lf 3359035) (lf 8265096193911231774748))) (node (node (node (lf 5436088333) (lf 9372081002112122585152) (lf 5436088333) (lf 5436088333)) (lf 1564735) (lf 62129856897071) (lf 107214061027368)) (node (node (lf 86322065875085) (lf 8781370831999322030092) (lf 86322065875085) (lf 86322065875085)) (lf 1053962173398139018) (lf 1040503) (lf 1135014321366990912)) (node (node (lf 55528894341157) (lf 792714902841458708) (lf 55528894341157) (lf 55528894341157)) (lf 9224371956933029675162) (lf 70927023808609) (lf 711654510547943452)) (node (node (lf 7583703085) (lf 14898937924) (lf 7583703085) (lf 7583703085)) (lf 130307766132963) (lf 3457393) (lf 9298185919634883772444))) (node (node (node (lf 99516339626131) (lf 9298185957018279116896) (lf 99516339626131) (lf 99516339626131)) (lf 17114325167) (lf 62129722695761) (lf 1026927928967725100)) (node (node (lf 88521357615255) (lf 990868890010025996) (lf 88521357615255) (lf 88521357615255)) (lf 7583965257) (lf 8523849851) (lf 1144030866671910996)) (node (node (lf 15503515783) (lf 130852219371546) (lf 15503515783) (lf 15503515783)) (lf 1826911) (lf 141304359002337) (lf 7822194192156302082076)) (node (node (lf 1466515) (lf 1071986461069115460) (lf 1466515) (lf 1466515)) (lf 131407277777063) (lf 3383707) (lf 9150539910550412492830))))))
set_option maxRecDepth 524288 in
private def p16354 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x14ca55ac31d06f52ace26b83f0945b0bd451643e182a60f82558c15100292abe03580c0955b06f451b4aab803a00b254dca9b00592a0611981b903e10aee17882ba87c30f841fd83d4809b0be4026482f836620ba53dc2f3004a013a0c0c3ff03010ff61fe82bc94df0bcc01280488a8b0be42a24a1585f229ba509c2f515010e5e2708396834300dc0d0474986961d222fbc4e114250fe627083f887ef13841fb44ef89ba13ba2a0c4df0a8114fe26f853e840307d4100420583ea08122f0c261142917360fd8a7a877f0bd41df45c38b9a170a2d8c5cd0b6116b62e685ac8ba317842e8459f8bc2167a2fac5f70be9173e2fb85ce94cb037451d471589ca29922f1c26d0e290cb6185832c8393139c0e444338866178a523c4e9148d16162738584946b139451a474189ca1d02061c03b018502fe01d80be818b00ec06240c78076031a15fc2ad057d011e01c8046944300e4510404f8072013a2a4c4e70a91154627385508a97139c2a540c180760302187c2af061d13e627284f889eb139427a44f389ca13ca2a7c4e70a9d01ce0ff8072841f07e4107440b89d2102a449c4e911251036274840c880f13a42034a19898a2862204c4e908110aee15682ba87ab0ac41ea415583fa0552024c0390091010e01b8042942f13ac50b432b89d60caa199c4eb06650cc6275833080970be40254aa9880a0602553c20701112a9617882de94fb0d4453e4aa3815e00b2550c0b300592a7e0578a38953b0b3c1bb41b7836e08ca54dc299003b006c00e4a99852606ec0f8401d803a08ca51eca3d0305010601b8040809700e401181bf00952a5e268853694fb0d3c2584977849e092404640d38b2629f42ca40cd81a6235c46880cd11e9034e06980cb01b225f2069c98d01a625da54ac2af05bd14664ee851913cd1436286854c952702340794a39803200b22a2c545038211b212dc1fb04f2096a2f5c4e5147109660fd8258865f13ac19745d98bd61762548c0b100592a3e278859081d700dc0754a8d918201744934a8b84520a822c7c5930b1e09441504a89803228da535c34d14d52a1e00c8030948b13ac5224a858892111c2584a6f821229ba026c03900992a0e0b58207046525264858053129129be1e18a6e9503151c1ca4a7f8a8611b253ec4c90a6d29ee285825894f30ac42584a77849e0a8253ac0b104650efe1a68543077e0e52538c03714e129ce01c8a7180320122020c0e9008129be2a1839494db0a5c14e8232877707fc0fe801487730ebc1dd89a2873b0ee41ce83a5075e28421cec3b914120e7450543b9874e0ee41d88a068e7b04140838232872f05cc5094393872e0b3c1c9432d81420cb22dec4e704f616f22a6c4e70a991c5627f84df0aae118429f46d983f2020c125820e82371b6408d873d0e2929ae1e0837889ef139427b4a6984ea0a8a27dc4e509f5299e0e1817d08cd298e127802c94af0b6c169839514c60e3a2feca570bf928ae2728a2a8b8f171c1014a6584a628aa531c03b007209cc051811484ab07dc05b825494c307dc12a4a5f843a086408a45ff8bfe17f249ac8b900be24d236cc11b0db129460a182a6948b0c1419745b78bd616da2dfc5ff0b7d290602a899692a3034c4a8473587be12c2388c6dd04051b562728a448d9b09fc23545bb8b761c4439a85790da916ee52085bb0aea1b322ddc5770af21c42190c5bb06411b860948045125116ee52886e08b37166c2dd420383ea080a52ec4e70a0a152252dc1f9049213541074a59885a10c43734a578bfe179252aca4f031116ae2f085aa8e3b070c10d82a28dc31b842bc871c94a717242f4c5eb0bd129462af85610d99293e2d585e10bd929360fc8249041d1b762da85e68237046c38c856d0d99046e2b585790db9045e08b82290235253e4a780d312cd292e26a85328b97166c2e54a49879e0faa2f1c4e50996291c10d84f48b3b1394267824d09e9125e2ce85e3092d291e1e7840a8b8f171c2dac5f70b6916f6287854c842b16742de82148bab17fc2ea4a45899213d22efc5e10bbd290e28284b0850f17141434a418db215ec38a4a3f83f6139c28784b0841b07e4106473d8ae61cf251ec5d50bfe169a0e4c5050a95071e0e38227039114e60a88180841707e410545358a72126c29a425d83f6142c12e425783f6095a44bc4d30a6d1d3e272874e87e713a40bc83d108110fb61f6849d07e50aae189831712410a9e1558219054d225642988870aee222a42ac855112a156c44b45858b0a09d42a640e581ca28ee01b80408ea700dc0d380428ea3089c15140eb81d601023a0c25109f50af615682bc86431d0438a85670db10c6e18d849f06411d3624d84a9063106860d080428e971d2c3a68751066a1d4a51cc25309f51d3e12984f88e971d243a783390e951d2619e83430e9128de01c804a946b132c2794a3384920a922d7c4d1096116662cc85ae9463110416f435586aa12c2517c27d046528b61ac82de831f06cc0c74a2b899213da514c24f0551289e10a85b30bfe16f2511c2810a0a288a2f8c0ad0465168e2f885a2944b0d8c25f851c9447139c1c5857f0a99288617c804e943f093c09f80b4943b139c232889382fa1032413ca1d1126108c4134a1d882210544144a1b88220f341ec4a19846e07d40af8200942f02741964a15846e0a22509c3cd07ed) (q (ReplayFast.packedGroup 6 0xf041a68a12857b0064023410788ca10ea048c207012100d617982bd14de100408380348e7b2a8456e41c98b020722196cb13041e13541be417780720ab417989c714de041c39e817702fa0cb415f4b2f84e20a8a2a7c2750a9d2cb620282be95a30f3456883f6954f079436b4a4f81622a9a089ca4f09dd04360fc81fd02d503e607c810d02250c9e04c8232814b02ac03480a482270c9c08c40f98032044c07c402585e60092088c2f7003204421ffc3ff0a712c961038166877700e400c83ba935705b44d4ca5b03e5269e103816c931b03d459280f081d70084075402589d213ac01282be92ab263406d8954876726ac1d489a6873f0e7c1d989a8965713a415f4b29859600c2508c1ff03f6031204fc09f013202221d5c3ab077a2842088c11100910d6e1ae835a964f004c0b34b2580d6031a591c4d904192a6e39e8a9a961b06f40f64afb89d6028c11945a389d2168a579c4d107dd0c9e0558a388143028419346dd847a1b7255dca3515f5276e12489da804f009c55d446f84e611ba2fbc4110bed291611e8b0c945f09ac579442b899a10aa1cbc415072d1b362c38714888f027452243e1888e0f82196c4eb06590b461688454864f02741938a2e81671b342334035816600d2590c3e702d12c7e12984f6963b0b8c00b4b1b80fa00521b5c36b05bd29e61578a7888af069c22b4b1988d611a41408449071615324f3c9e7162f0b8400b4305860a0caa237c13b102511a623782d108d11b7658686dd00cd2c5603580be95630ab40148ab08a3b140428e4b1389b6021c57645f782ea117c2fb4a5785b60b4c52b813b07292c4625b8427161f091c2774af188b614fa533c26b15e10b7616e82d30072299c0e342038982080a586c4bb04012c2e1248b0989aa0832391c58904a228aa17dc01705f61c8a583c04512492c1604180b49607020c0764b018602005a57fc14500592bf623085650a0627a22a0c4ff0a812bee0058af995aa05aa57bc5c515eb17fc29f4af38a061502578c503070a1502552c4cf15492b2e13982a4958f09341074aa5849a13e237dc24d099e0832325c64b06ca0d9c37d464b8c6a0d8c3254a99855a0abc40845eb8bd600b2548c0250029082e125820a9333018c4cc4a89837a271a517cadf0632022a07fc3cf080d01be03780ff018127be0a8816690f701a4055808c90d70fa41f184b087f30f341fc486987ce069c54c486787ce1162053c027014d2196509840c90c7003c046482984ea204a40ac2ad1549204e12782a49023027419747e387160a042a7474b834625ea210c4211021019e25d80668e9310743f144318b7e17ca217c4e909ce119a215c43709f110963a5842508560cfc19d8870885721ac1a2887a884b0d243a4834110d1053e048808b03f2053a210c425085610bc2108822885710944148429112110962158431084a2082408c8111026218c21388669027108c21688649023204c40a841f102102ee28580ba84f3031413c80c093db0b2c01a49eb85f22a222a4c54f0a9208642c2c49b09ed142628283890b090d661ac80c282ef00541dd8177046512ae25584a302fa28ba283c5070a120b7a4f4c26d0a7d0ff6164801f07f9276e0a182a4938f0094563498b89fe14fa36cc2670515096e26a86d8817702ec12d497b888211524b2c5050a9924fe1a682f505bd17c62d585b8834b069455745a9830616a41ec427984f217322e7c2d908a516a62e785a88b4b0b641bb45a389ca10ea2d0c1a303e5166616c845085d70a7c0f9419186b2047200bc5f1002e063e0648a3a82cb110423640e389b2038a0a7c069046503e6548823281ef06dc075c1130091005e4ed80170be20ba407589e881c7059410640b994e209f4544407b81c628ea00bc0170be2276c1748a3b01c627a2033c23d09dd005e565898b12ca276c4bd8067127e17c403d801714e101ee2f8804313b62594565898b05ee0be44f589ef01f216942cc82eb13da069c0a781910be2043c0c7406793b62b2c4c58057138e17c408782eb13d9005e07b8067002e01ec2d085a3017103e603380f8834b09e4062410f834a010a086c10d021e08cc0588a38836f01240db8a3695df0b2c5434aed8496083a0c7c18f138d06de13e81b686170c2c197451185be0314288825895d70c94187416382c6005207cc0f9017128f60b98a3d072d143e13d850f04b12ba6002816a95cf08542d3818895cb0ab4572407b862e01ea053c029046501ee053807a945b110401d8a2c95972b2c51d85f087fb0bc41fe4ae588822a9256ac4cf15a92b8e00f803095c3001456b4adf8112136c045410982120bdc5394add85f2012c39e8a72955b0be45564adb889e07ca56cc0890116136c1064ad782ce05a41f4820e888b29f4258844505bd26de01c82f908820f9c4db4ad5849a13da569c00f02d126de1f08ace829f053c4db404f8202013a1adc35b09612b462eb85cf07b12b3e2288a958a5e149c53e8a95096109de13b85cc959b11040d18452959717c407489e905d2276a564c2f914e12b1e1798a36958b04dc0164ac38a5a1142560c0b3005923ce0d188f2957f09ec28785508e6b0f9439a4abd8afa14ca55cc2d108a52a6e024802104652a66220845291e707b454c81f3037202cc54d45f1957223ca059c0b30be12aee19480a495730bb44ed4ab789a6) (ReplayFast.packedGroup 6 0x2c540c780cd06fa169454e852d08da032e0d688e3105a065c1dc897f1326032c47c43b988ea20ba1d8c3a507710c3e187836506ce21d2187c86d06d221fa03ec20900fa07e458d89c705aa0b5c54c830e874f20b400b805b12490cb602789ba836328d448e8912809f0ffc13988ad1682069414b80af019228ec02740db80b620b2027c0c9065a2c4c46f80bf01860d6400182cf009e0e9c0d880db11c220b20d8c82d117620fc46488cd06260ec40d8483f93ce277c1d0888b03610e9e51a88cb122e23b448c88ff11860c5c1d381b1836220fa51ac94100a620b21ffc24b16820a841ff84990f7922b613888ad07fd0556125820b041a2c6c24e8154946304ec139811882f709c40bd83fe903f092c03e881e8c6b18d4323402980520bc459647a58f4a1eb41a187a68c6b18d41a1863c91bf03241968442918b231402c88de8fcb092c3f2494f85aa0dda221c443129e033e06d80ce9047005c51c88229443277447780db12c51f96196814501691ef6057820e8a33146447147bb94de11b23dcc7b90f7a0d8c3dd4405880a11041788a1f08d91d263f287490ee2105c3b94749885a1d223f2c7750fd210643f244ed89da279a289c17f003e102a187c30f0a2612c250fc4e704ea0ffa3edc7db085a1dba4fac07d138e2c6c156840a832309c4274817d07fd04560c881148f9704fc582442387ae1f2c21149bb849602d246cc0511481224646c88fd00b222f2447c083143d209e1c9838313bd207e107849f00e51fe632384270c511f363f284150ee906460c880be8eb305e43ac47cb884e107c33844238ce61cdc21187268ec7207c41388910ff2223a3acc17f1635069613781a504962d0415041a5827604fc4dd826f034a2abc12b41a5859e0b540d243838eb20e0c3e583870fad0e0e1c283830f991d663ad875907021d8a4ddc24b04de083c24d8258923b23b402d88c291c3014c48e48998046011a446c2b9065d219e28185ff036627a242cc44905bd20b658b89c4904b02cc4b244f389e628d426484509047235c02c88ba904312dc20f84ee903700e417c8a3090130dc429a43d3893621620bbc01302aa12b425383d302ed1fe620c88228dc3206c41688090ff20e14370481f903e219c41084131049219e213841d1119207e2168417083e207a42dc41110a9216625383f090ab117421445dd8852176622d88928a431184214c53f0922177c30243f788be12442ee85d90bd20fdc24a84ee86bb10a40ae89b8834b095c12c806b06ba069228fc1c1144110c62ec85dc852310c4530428d8a3e124c290421185220844146471189761c4403345118512294c03344a1876a215444c88588337238c4dd819b11c10ed629d885a873f0ed41cf43d587c60f52179c4c709410b9e17389f48217042c17940a580360292222c1a310cd069601d8510810f01ac0d2808688070e0c4ef43df87be11121eac15308060f520d3c1a708a50a1614289e696b32b5404444a5847212925abcb5103892d56138827d02952d4e44c88551137226444d485b90b6215444c8b5290b715742b2855710b5226e2b8889a913315dc2b0889896a715742aa8856913315b444c43d182f20f44205430b813a0ae4185840b005605e400a4b4384a2132c2c684f6894b08042f88186894308ec03b8204833f27140cf89b4810f0c6c0358a4f00761294250874d003a2d0c04380ab046605440b5801509ae29e25a1c31b00d61d3456f8319060e2d0a252c499094923464e288ef00a624ea445c317062a2772429c85311a2213c2b2888a91a3158c2bd885c90a715dc2ba855d10a5026e04c809b0091110e47a88c701a223421eac44307a92d4651b827d009125ee296897a969f133427b4a9184ea09bc2894a7f85ea29fa0ffc1a307ce05b20fec03903fa07fc1568a90927f110449f4b4d815e0c725a5c1fd03f2282e1f3816a9413113c1f84a01834628022e3c1bd05f2110423544af846e171c2f044a1894212bc18c49f585de0bb44fa444587ca11121d1ca090746282a5a4c5f104012d1e167837a968b0bb406c4b4384b20312196c24b065903de17b80f6915b2c5c45648ab962e22aa471cb1713c519fe0cd819d11c519e633c815d0cfd2d0659e810f162e278c172c2e5002d277e58b89de866302741984b3f962e23ba59ecb17140f23bc173801681d70bdc075497985620b5c22a8af308a5036617082e91225033e067897c81ab035406c896692af204c01643ab876a0eaa1dbc3b7140d254e4ab80d50196254a4abc979019e255a4ddc19d13752cee06380f28323064406249bb833226ea4d5c1a307ce26ac4334b398a0a2cde2648532966b28e400b4b3385b20dea598c0ab1555129625283189473017c51c4aed95aa13dc265816a950709d42364a3980aa2492200c1b9080128060fc81fd02cd10060dd8232821b28ac27b84cd06f50086086800500422a0a1ffc1f908010d7e01183fe8587161c56a417786be0b7a056ca39059602b40bb42c185860b045004ae38902005a56ec4d915d90afe0538329057d2a161748940858b0b0c16282c11405173627284e70b2905360a680990291164e2e6850f0b2529ce1648ae282ef00645508109055a00941dd817694df0b641878a848e7b006439e49c78562054c00a45fd89a20fc2232c5fd0a7d1006124823282030be40808a7285e7))) (q (ReplayFast.packedGroup 6 0x1c40238427085a02bc10784d910e5011e2a98367096a2c3c2f385f50a3a011c42240718fea202c13480b70a020a4428e400184962d040158227054204fc58980010ed6032c3e1400184962d040158227054204fc0a28b13000214541be807d00e21f443b680cb83ca20b2038c36306861fa43ba8047860207944e8400180fa092c5a0802b044e0a8409f8145162600043e187e906861f42000c07d008e092c5a0802b044e0a8409f8145054608bc589807101f603f45848a5b0b02054400080cb163605ec3c7879306861e6a07ecb13058103ee1258b410056089c150813f1626064407d879c80e3092c11382a1027e05145898071058203ee09f814514b618d43ac80cb8c6e18fc1a1864880e3092c11382a10546154c09f814502de01c43f787770faa1f9c12381d306020fda03ec24b168200ac11382a1009f133c3de4001844e000416e8538808f103c552807d04962d040158227054204fc09d81451626011c0c88899009e01c60578a5a809f032c1be8071009e0d0c3b5407d84962d040158227054213643de402b81f6103c552802a809f109c3ef87950eba1f041b18045009d01c63e287ef0f360e9c3ba8363009f074c49b4047808e1f343ee4047808e1dbc2098770808f107421387d8805703ec03887cb104e013c456802b09b203f2015c04f00e21f2c41380fb0e92103c125842102c2011c106849d0056102c1568154808f013c03887cb104e03ec0b084210e92103c1ff8273115a287c1258047041e1f9424e840908160bc415c846d05b20e6405a8145052e0e740654047808e03ec2078071103e0ffc11588ad143e0694589802b00f905863fc82fa80fb08240fc807d138e004c1e883f306160adc3dd404781f601c43e58827009e22b45a084d5031a03f40658b131682013c03887cb104e063431a88ad07fe013c038881f0f96209c07d84d504962c2452d8b41031a03f42108749081e09cc50f802b138e011c4fa80af0026169418587db0726107c21386e081fb103c3a48a47079e10242028a4881f7092c07d84d501fa162427b40fd968203ec0c680710f96209c02783ff04e608ac4568a1f034a07e407e816114da154c1258b0909aa2c4c0e782bd04be0cb45398331032e063c1c9832f095212b41848a1306ee103429b83e70875073e0e78a7b14e60cb21c1c46113d10cc63d384650fad065e09483430ead05865a080fb02c2296a0c6c1450b160a9a0b0c0af054d03f602780710f96209c4568b410f3620b43f481d50ee903ee03887cb104e013c1ff827304be22b450f8b41034a2c4c125818d01c603f40cb816107060cc441680fb0f8a1eb43f787f10fa60d8c1dc88670be6147207dcb411626069450f83ff04e6013c03887cb104e092c0c680e301fa05841c18331115a097c0cb822b03f20e1c3d387d50fae15544f38a6d01f50e1e589804f00e21f2c4138161034a03f43d28b411626069450f83ff04e6013c03887cb104e092c0c680e301fa05841c1882d066222b412f8197058214042b5838710ce0d0c3e443878ad617942f98b0f144a1daa1c1c7c10fba0d0c3e74331896e130c3e240fb8eb61f4c3b680fb0fad0b0623a87c6839f0dfc198838282c303f4125818d01c601c43e58827009e0ffc139822b143e2d040d28b1303f2133c37d820f02c213dc5368aa514e60b041988383039d0b06139822b14ae0e4c03e8811005612b418488650879073e1be81cf1346245c02e89d6839f073c03e801900561ee416088d0839f192c31e41978f1e1d543c6879f0f3a1e543c984c30a020e142ac83630a8218042fa851b089a1e6207ec24b031a038c03887cb104e013c1ff827304be22b450f8b41034a2c4c0a282a70aa616340cb80fd0f1e1d543cf879b0f2a1e642618767161e17942ff854113160dfc1c3845b08ba1e443cb8a17066212b415c843f081103f61258b1304be038c0cb80fd0f521d743f087c10fba20bc07d876e81fb092c589825f01c6065c25e81cf0fd21eac3af87ed0ee603ee0fb84dd02e2091c58785e50bfe08542a0898b01f603f40d98974839f092c589825f01c6065c25e81cf0fe21de40b88247161e075452a41cf889a11842f186050bbe076c24741978f5e1fcc3ce87c70fbe1fac3f785030986118429f86030bd22c3c3bb418d80e21f2c413804f115a2d040c6882d07ae1dec0cb845911c5063603887cb104e013c4568a1f1682069441681cf0df606343c3877b8ef61d940ea8784831b1ea43ca818d0f05073e4168b1304961df43ca81cf0f051df6591877d0f0f065c47183e7032a23da3bec7890efe1e2c3be877b0f0e1d9425f855510ce1794587482f897212fc3f74827827e2c0a3e5c88f1475119628187d70f261efc3e987d10eda12e423084650ec310b458745a58ec20e9c094892488eb1fbc1a187d4877315ac2ac87f0874f1d84022879a865b0cb41d3805700b6267a1d3c94d00c624aa1acc017105a018c1d3407184961f2c038432d930e24e402c89d2831f26744c2805b125101c60d283ff04e602fc1258b1500e20d640278a1f142e02d41398145104d032e3e987cf084e1db2027c3ff04e6069412580c9009e05140658b150169032e1258b131682287c456804f028a0a9c2c5818f019203345998b4708da032c56180e308a9013e06483ff04e622b450f8b41034a2c4c02782a7065a) (q (ReplayFast.packedGroup 6 0x6120adc67902b2056c35245c3968227122e0c6c7087211d2276c1d9168213b22d6c3390e0113b60f089c4896b004c50541d98b5a076426484e505ae0ac4157800d059a00445158ad50e2a085c3068a950cc20c64334808d00ee258a0ecc1d9090e0ac415684b509da287421d45bf81fa1bda276c9e70b7e19cc2b08676896b16fc27689e7096a16b424382af09ce141445587348b7f13b433240fd89a603f22d6c4ed13ce16b433241d989da279c33281d90b5b19d42a5c5710ce107664f38b4109da19942d684e50cbe1324338856503b219dc453854a8b5b199433985770ce1169627282d705620034166850b152a2cda27ac68b03ce1a4a276c4f50cee13b44f3855b8ce2157428ec7230ce513d627a8b4114d113d60038a6289db279c33a82d70ce211442b4856f0ce62d0c33544878862278210dc21b0ea10e261c4832a890b1cbc20f872088632d044f38485081e13b45a082b1055a1cb4205821b044e13d4211843105461b5a242c487090a2722276c4ed0ab61086210851d0e6d156e20784f504a21b5c20c866489db103c16b84f309d9105620884150ce113b6218841308221cda218c2831682279c276840f055e1cdc23a8727090e125422788a7115210c22a6c4e70a97141453c416f846e05ba2a0c07712b514e6021819f833e23ba27bc4f70ce91486397855d0e65147620e86708a371a4c34a85690d2d13d616b86d509ea132c228450185961ba227bc6650ada19ca229c2d7055e114c25485050e69137616b82d504a22a44152447588ea1ce439b856d0dad136600382cd03d228da25bc4b70e2e1c6c2b48712899f0b540088137167512de25b87390aea1cfa25bc56f0ad61cda22fc45f0c8912d624a873b0ac21cda256c6a30ace1aba254c6850d0215743414495892a15942bb8742893f127c2b285710e89127e39d855b0e711256371855d0db511d623a86df0ad21b6a23ac5770ae21cfa232c5770e2d117e22f85690ae219240a186da88bf193439f81430aee1b7a218c9790a0a21aa213c2d5059a2a641cc4421882e1064339440989aa05aa202c10f054d0ffe1b7808506350fe6392866d085a1c9a1fbc4db06390f6e16a849b07b50fce378833d0df10d2e00385ea867b0abc156834b067a185440886ee87bf0ce41a4861685ef0bdc01c835710b1009e055802687bb00ec1a98ae487b712a42938ab4879f25cc1d48970819f033c4a8896a87730b645238466832716240c943a7874e0ee441b855d10690ee62b1857510790e9e41c883b0abe20ca1c9c19710590e1e37d808c813b0274446437d94be2b2a136c505099215f4298424584da076c2904215847a2082101c0770405035e592800f149d035610a80d501ae23d210ac95511ad044e089818a81ff10d407f40938126099410a4187848a061c2f882f286cf094427b43638252011449341518402054450d40b5816a08a41524331825a0842196c44f152d0c9e1b98896861f04fc53b430b885a056436e42fb84920a8216ec243051e294c410423b88be17dc2188490840708ec10142db84920a8a054c0a900010b66233817d08d9035e06b88c6859f0f4420582b100290b062208466857b026451842b987b612541ee42b78522206a14bc883110a15b44264219843a086408e4291869e0b6c16783de84d309240b5425f800e00c212ac23d0e21083e26983188417148c2948a788107020c10542098b06152a0e7c935124506c65a88118834b01844164197832e07940f087b4832f1dcc0f38768832b07d41328a2702dd064e12884f4831f09f4193416f898208020b0c4cd163d05562678ac682a317442dc413b81e2022a07ec36d063103ee1da8b5310bd03462d685ef161d032e0ab81aa8187016445c40bf817e23940c988ec817f06540cc89b080fb09d42a6407191a623fc06888c8809f01844fb4047919625bc03089608057017c0308055124500061258b410056000452d8227015e0a82000c24b168200ac11382a1009e011c0008b41034a01c4407882d03ca212a038c24b168200ac11382a1028a06940388343101901c61258b410056089c1508145034a0d0c41681e510910006023824b168200ac11382a1028a00041518553027601c41b484bf0a0214742fc85f30bd216fc057820f09b201f405f83430fee2c4440040bf968220b4125802b044e0a8409d87fb03ca201203ec26904a901c60fb804704962d0401582270546154c150813b028a05bc0388889103a1c6c401871909ba12e4123826900fa1d64440841d161e17942f685d5042a16ac04b887d017e08340ab8186817f127c26c832f10fe0ad41fc407d848e092c105820f02ae136443f8427162217b42d5818680e3011c1258b410056089c150813b00e20d0c40340718002011c05b81a51682092c0158227054204ec09f814516260df41b28071162e2602038c365017e030c00182cf009228ec0d8404796822c4c0238819105a079443b404784962d040158227054204fc0a28b1306fa0004151855302760694023881710e21ff442184b504d202dc2808a61105a17042e181dd0bd217ec4188b110a3a038c18740478002092c5a0802b044e0a8c2a982a1027e04ec0d28b1306ce011c3ff884704d202dc2808a6112fa170c58a85fb041e12cc28e404780020d9c1258b410056089c1518553054204ec0d28b13096a) (ReplayFast.packedGroup 6 0x19ac2b3867684271cec2b38712838b06cc073810d06e2020c019813d13ce09b410984ac8367020c1eb803300de279c0e286ad057206cc156867502ba0f5c158849f0e7210f40f18a1d03e226b215cc675006608dc09e89e702ba270415c89b9086e1ce439881e308e228f215cc9e708fa1ce20e2c0830066279c0e2857104261aa20e2c0330a96279a041c033021a039c09e89e701060ac41b881c50bfa1c342bc8726838b0714386856704da1caa041c03313ce020c39485710e49020e037813d13ce071423a403380de04f44f382b10066020c1f883ed038a134426b85c10db60d1c364408380de199403786d1006601bc04186df01ce04341b886cf0572084c34e42b980de04f44f384d50df614c436d85050abe1b8a041c033021a039c03789e705721b6c2b586cf06de1b2433289b502ba1a7404183490c250ae603780330cca26d40ae86fb0d3900ce1c4806f0066279c15c847487130434073806f027a279c1b886cf0dae158c2ba86e304da1b6a019c10d01ce01bc09e89e700660dc426885310d9e14140dcc6e30ac61b5a019c06f027a279c1588007006611d2086c06f027a04340dc85350dbd043609e851902190d9e15782ad0711043609e8535021a279c0378474821b04341ae86fb06ba1ab411b86ad027a071439484c513ce0abc156867502ba27044df836704a6058437e84fb10221c2419b83150dda081421b85b30e721cc41c3c5d508e20e5a1b3c2af06ce0dde266831886cf188400886fd070e15020e2c2b103890d7609e82b1000e0ae4019c4cb00660faa15cc01315f1071626583f0821b04f429a40e7821a039a0dcc13d0a3106060938b06821b01bc31989e7021a19242bb8644821b01bc31980e9027a279c086863f0ace09b4327410d80de18cc07486cd0c160db431b82d5055e0ab4086821d065e0cec31d40e993ce0b5415780110c9a0dec2b6864902c22b54266808981120c72073c13d0a6a1464326406f838a01bc070c1450153001c01640718e6e1cec2aa873880df279c03780a90302039c03880e10e261cec1b985590e71039e0548181027a279c29a85190e721c6c2b1874481c30714037813905aa0b340548181072a04fc073815500e21c4c32b861d0dee1aa439d8077070a25b2038c0a9038a01bc073815501d2060409e89e700e20382054c1c500de04fc09e89e7096e14d4073837314b606e405487170c320d2437840a98aea1aac30f80a90df106e6389873706861bda0c0c1c5027a09b4128806f027e0b5400882db0df62d3c1ba808d0a321ce4356871b0c421bf4054c30100ee25a2037c1c5027a279c16b82cd002201bc0dc80e1085e0ae40fc82490152022c56f8a79030214145a784b68303279c09e82cd0372038410682b904920a8c008806f038a02a456c80e505ae004c156846708da060421981e902d10ae64f3813d0372038403781c501ca0044044808f045e093c0b084d30a6214140c041b980de071409e89e700221c4c15c8089011e08bc0b084d30a6214140dc42b980de071400380a9005906e639d819d8abe1cda0c0c13d13ce08340c082a280df0b54037813d0a6a0ddc0ccc4d3055e0c720c0c2cd05ae11b40f4819d074d01c616682d708da119c106813d13ce004c156825108660a8c0b581e9033219f42b1868480df07142f5813d13ce0b540098007096e0de4272825114760ae403880e1142201bc1068233054606e40c042b994421912038c2d506f201c4326856f0c7d08be4f380110112023c0a28161096d0716117813d038a08bc15381e90d26136415c82511596195c022893a857308bc15c873913ce001c39b85550e7609d44ab42db8026094457642b9854e13640ea813d0a6a08bc15381e90d2613644f38a3b00f620241be87130cae005c1de8b068553004c2688408833319fc0cc422f93ce2b8c09e88e2841b0b5c16681d984e22a0a070c0e1090211c44fc40e193ee11dc4ff40df81be03841528acb04de26320eacb35112107361c585bc833324140cc89c0838b010c0ce8680809f013c482419d93c6067447741b38cea1bb4394835d0d59033e21183f880e3033c038413d890e13b416b81cd08a20f941b382d7039a11441f283e709da170c5a089e7055e12dc0ea81c5027a06cc39a413d93ce12dc153820d028a04f20e2c4ed1682001c1108aff055106ce16b82cd045608bc21788af038a06cc28d41d589da2d0410f8217049e092453c813d93ce12dc16a8011054e294409e80c1011228ec1ed844308bd07365a089e703aa178c15c81cd043e085c29c8452839b13b42e181d9168207940e642b983aa07642e181e509da09442e181d91682073634081cd165e1a4a0eac4ed0e462d04276821b03b2113c2d184310896279c16b82b10026003416682ad08760754206816504e22cbc16d8217046a09a454a85f105721cac39284b58aba1c9a15cc2af02ba131415c89bf0ba6166c1028075062a12d4269831e8be31aa4355855d0d5d12d637c86f70aba1bfa0eac1d9089e168c27685c316820b5c158800d059a004415682750a0a287416d82a3096a085c1278a95156e02342f981d50e4a1aa430e85f10ded17ce008808d0d221a1c307868d0be305742a0403388722c7c01945eb800e0ab459445e380262c82276c5c309da2a9c0ec421382ba26d20c5c007010600b20c2c18b0426)))) (q (q (ReplayFast.packedGroup 6 0xb2c207843902c210dc228820503c601c40f281e70cca16340b883010cd5081633887250d521cb40ae84bd02e612920b0c6750e721ab439481e5047213140ae8b4902c107de207841b0a0106ce00382cd0365071e13881c683eb07d439b81f50e5a104c39241f5890a104420b872680af015c38982fd0dd1015e17f83010dc9014e02b805311b5014647580511305075e27a81d703b61b5a0f1cb411059056e1f9815b06920d1438b415b8c32056c30f41c983c6185c0e4861483c7078c0e4833f0de1078e38083450ddd028e16a82af059a0ab4195832f01460e520e8c2af055a028c19941cd8e860e0438b41c986760cd430c41c7861e28ea0dcc1b9026204cc36741b98c2604d430c41b396ae071a0d7c5cb0511066e1218510832b055c22583f08327139437c418b8d7e12bc3554187821e208a0b8c67100e20b5c1668583087210dc33b866d0cde119c22e844d141d05be43d811c82c3103c0c24095844a02520afc39b0371056e1a1833c804f01a401341518aca226a0a0c58b101104e60df835e81f313240c940e784ea0722038c51500e1008e54f80f88043008c0104095843a0afa049ca0111e501e60ae872a80e3279c04a809300e2039c13a8079000e255a073c7430ad21cea04ac09304a2139403c807105620ab426e82a50442089c13a820d14f22b5420684b309960252070c15b0cda19840af865c812b1cec33b87330e561abc226823902ba0542049c09313ce0254073809301c21a7426089e70dae04e4363834b0872103c21b86650da21b4c11c815d02e611341e685a908f22b4209cc09300e21b8c1b386cb01120cdc36440e986721b22070cad501cd031e1b383390d9501e604989e7018e01e404ac6cf0ade1b5a03cc0710126031c371809506ce1b2c03c80890d9205040704079818e024c04a80890d9200cc16a80110c660dec1b48ad50d3a023c51d807905da232a070c33b0c25031e070807105aa0abc16682ad018e08a413a82730e3e196c1ca833308061c2a063c0c7012a094415140c7800e031c51d813f0059031e4f3807102720a4c04a8251018e161410440c7812a0b5c16682ad018e07a4235843308a2025406382db035d031e07480c682731cec2b7871e81d3025456a8b26818f0b5c22a809504a201c416a80110df6058428780e9027e04e40638b4f05aa00440b740e980e20b5c22a80950df6058428782d506f208bc074416f811a0dd4079416183361a12074c2d5002203140cd84430c55025604a80e6812f0d8418f409593ce038425b407193ce14ec04a809700e103260458442812f15742ab873e812b00cc4f38095012e02240748ad502c21ab426387411686103c39482b301921bb20b0c9e7012e022407484bf0aae025401987411686103c0e686e9019310dc06440e98dfa155c37b40c98066279c06487290e721ab433a87310472057422e83970bae0c5c2da82048193137c2ab84ff0d521c94338872d03ea08e40ae83cd02e6032454c87050606125c2d9820081931aa40c3861c812f025c2ab85590e25025e39c85630e35025604989e70dbe155c36b409393ce024c29d849e812706cc049874513ce0ac415782ad012e132c2198675147e1cc40c58739047e078c0b986c109c210641b38b1f03ee09843848621012a2b9a04bc0930066279c394818b0e72022437e84c305661bb41a5840f086e19d456a8731047e078c0b986ad079a05740c185a9070e169a044c2af002205842668b4f04260934044409393ce062c04980c90366025c07489e70ae20ac4156849f0dee1c941b38a1d097e1c1439684e3060610541e6867115aa1aa40fa815d02de16cc2dc84970ba2145c1ec40e993ce15c42658b1f093e1bdc30e836706761c12049c0c90366279c04980e9012e127c4f3857100660b5c16682ad0fc606540b8843308d50656166834b086e2c620b8c1cd0dd103a60c589e68127279c049818a812f0abc266821301d20c62049c1b313ce15c415882af093e1a4c32b836704c61c142718097032a1c942658671163e28fc11f817103a2187435e812503ee024c143419593ce15c43388ad5047e05c4354815d0329084e157836f06ed039e23a89e68193279c14180e708ea0324008821302c22b540474213819200445ac40e781ce06ce4f3828308e9039e07380c913ce15c400981b306362b541a5825f08721c940b586f70d5219c40ae836912b9073639282b30ded039e0e68ad513ce15b401980e704260c5c37c4213855e136c18f40e781920b5415780e6839b03244f38283039a06cc23a41cd93ce15c418d81c58dee01e435441b9827a06e2019c033019228ec50341b385aa0abc1bd84cd0639062e0c587390af61c6a0c5c5710ae61c4a086c2d5002203140e680c081cf0fdc1bd408389a60abc18c406f86920ce43098a990d9500ce03789e701ce0434019808308ea0dc40c581c50e2d062e4f3806f01ce0434019808308ea0dc42bc85770e2504f6109857b0aca1c7a041c35d0106062c073408380de279c041813d03660ae435589b502ba13da15cc0830366279c019856d0d5a26d40ae867484db07142328712838b15ec2bc87368367279c019813d01ce04341b88373010607142bc86ab136a05740d941c58de21c5c1a483390c322a6438041b38cd615e4339413d80660434073813d13ce06cc1b881c504da) (q (ReplayFast.packedGroup 6 0x1a02045c08b13ce039c0d580fd0ac6157438b40fd833a1c4a073c08b115601c407384d30a9a279c38f873b0aea1c8c3a140e7811622ac4f3803300e21bc437b85630aea1bfc37c80d189921532045c079147600cc03880070022022c07b86ff0c6e09d40738965021a0344556808f08860f0441140f780e202d615780fc8117279c07b855d00e202d40458534816b00cc038836d0169022e455803300e20b5c158800d059a022c1b681931529022e4558079147600cc03882d50022050437c86370d9a169404580c508850506041807081ef00cc03880df855e16fa03cc071055e004407b80df1156050c1b8814100f210140a289db1026083c0464143828601c401980070de203fc01640df828601c401982af0b16037c378414585ae0b54158800d059a08ac1378273152a26320a1c0a9073603dc038803301fe050c0a2858907e5051637f839b05aa0b3423783950ca604a41c2898e8287160441440ff810a03fa09fc38513bd03fe26980aa81ef01c409f8143055e1c8c0ad80df89a60dcc18c40b58e461be2055c2af06e60c7a019c007006601c4055825b005902ae038803314b60c44008808b008f02ac00040338622004406f808f016a253c51d803300e2001c32281c50e2604bc1b280ff119625bc02389591142228c02a83cf053203dc49040df816a00cc03880ff000e037c01640ff8b121c4c1a1873681bf04fc127846f054a09d4213827504e2089c1668007009202d401982b1055a1a4c32b820d0e761c4c094840d03b60ecc1b140b5862201c416a80110b1602d40a18371028201e420280f112ee037a05ac31100e2004405a8a5b01a2022c1148000816b0c440038011011e00b4038858b049e051405a409d8d520564340403380e21c8c019407980e2162c0a183710282101407a405783060bca019c18900e2015c019840f115601e404e80ff0d5608e40f28173030716e42d5818482e7131c10040ff80e2015c188800701a208a4000802c81a3296c2c5801113b628cc0a2808a813b01c402b858b13ce15742c5809d04ea14240e383de80f3162c4f382b102ae2c2c068807909a20fc42a6844f0be2056425440d182ae0ac4355815d02b21c9c34184d1141100ce0c4807100ae162c45589e701f200cc0ab8b0b01a2134403c86ab02ba1c9a03cc1571616162c4f3855d00f2142407f815d06721c0a07fc3390d4101e603c85f081a3055c158854d07de17c40ae84b50e5500ce038818903ca015c2c588ab01f2033c4f380d10065033e15882af044a033c274821309a2290a019c0710b1603e445589e713720aa42a68743040a084c290845d13b2068448d80710b160bb401940d1885a15744dc82a90a9a02761a4862306722a6438540578312079403888ab0356077c216824709720274101811300e2062445581ab03be027402b8213040612e4158815716162bcc0f280d10e420574353405783be0d0c0c481df097201c40f288ab0356027410187610bda177c2d585e50bfe091c21682b10e3e08bc12a828700ae1c3c0b9845d03060654247405785620abc15684e901fe224c25880570d1e13f4122428785ae0b3422d8467092210d402b425585620abc15685a3087612c427e850b07061adc347826b15e2224a117c18903be12e403881e5115606ac04e8203048e10b426884d50e1a1a8c104c15d0225080e2ae85750e3d02762168311055e16042a689e70066134426a82a90aea1c3435182b302ba1b944dc843b02b60ce404e870083bf06ac0c481e5115601c400387170602077c2c080e70a9a134426a82a9019e1c9c355815d137226bc0838aad0d2a24bc022865908de02a20efc1ab0e2e0c040c481e5115601c415882af0e86158c4f381df09d2084c2078209040616bc21f421385620ab41028406841306240f288ab03561c5c3a1856313ce01c418081df09d20ac4157840f086a1c9c10184b10a56135415486ab02ba270c18989bc84070ac415684fd0a16091435f869504d617720efc743115601c416b82b1059a119c112872f08ba27544598a0d13f2082c21d84d105da0fc40d0891483b71184231872c83571c8c0384189831206ac33580710ce215d428e41ab835619dc13a81890aa6001c01681c7828a204a0d5c1890ab601c20c4c07113ce162c2c4866b068619ca071c20b035503461238173083a03440c4407180e2078a04bc73706721c12038c07105ae05c412480970ce2077c32e80e308a219b410488e2812f05c40f281d30d2609c404b8a3b002e05860308b3e812f05c45a08007061e00b2038c1e3052608bc03885530bd6103c0b0828700ce179c2fa85b502e22d0415882550dba01d40ab82b9057e07940ed81c70c1a080c334809711c6084c559866c812f01c42a982d7055e112c22883e5012e0a3215fc1e302e22d042f5840f045e058414382b9000e19c40e98693038e00b215cc0710aa60a4c36e8157057219c40ee81a90d010ae603885530dba055c0ef81e503521972149c66103ca1aa2143c67303ca1cda12fc211025a1922018c435006109360a28a28845f19d40f2873883b707940ed865e83031a5436d81810cb10896210866f0e5a10b4397421384120574354844d0d59082633a844d0ce1081616b800d000e0b3400882ad05b20b3c233417182e219c40f086d682e307940f3866482c30b5c00382ad0062) (ReplayFast.packedGroup 6 0x1c427586cb0b0e1b6c1b680e8802301c4008803d13ce1494295800d05620abc2e68032807b22ac0684033915612c2008c071002228ec01981f909aa096c2a68074806701c4008800d007a00cc37184e7011600fc03c810f0246279c1058543044622940d981d680f3003401e8071002228ec01986e301161b6c2828078808700340b8403f855e0ab4195800d007a00440388a3b00661b8c2828043007e1b3a021c00d007a1a740388011008600cc371808b0db608f4282832d0da21b3c22586d70602048c4f3841f104205042f682210bbe154422d848c811714142648abc8067003401e86cf00e20b54166853b015203244f3852901460e3c019808a815314ec006803d0d9e004451d82d5059a028c1c78033007e126c045c00d0d9e01c40088a3b0dae0c0404580ab01fe03940dc899c8117003404586ce807f01c40068327011500f601e803f0d4501e6193807880cb08dc2f082010396032a01fc0c513ce019411b80710e26079c05486b704c2238c00b847f0a221c5c264857d0a6e00fc38f40a9818a279c0328071001a142c05480d2818b01c400885530a6a0344389810f03ce229201ec071007a154c2b385790af61cec59c8736807b01c40088a3b13ce019401e85050afa0c9c00b83010e6e04ac0ad40a9801a09ec2c9408d81fa1aa203ac0a30106072201ec0a913ce019401e807480cb22ac0a0403d80e2004409a803d05620ab427e850b0252019411b808d025e1af4361828f0b8a17fc1c1853f0d12116c22e88930d75019609a86a90d5e079c18080b10c0a167c032408d826a08dc14580170b8a0c042ff873b145e028c1c0870480eb04d403880111476003400382cd0a6e132403a86ab011a1afc05d82770092060406e825c811b08dc3a186d90b8a17fc5178a6706fe0734062865880eb01c42648011025628ea01fc4fd0119004607381cb001a01c445580d113ce050400880d309fa142c01f81030d9e1c4c38f86550252049c03a410385aa004401f82cd072a005c1808657027e1cea045c6cb066a1b2201fc07101ce072c45580d113ce00340a082b10022034c28584fd0b2a1324156803f02061b5c37186b1060209ac08f840f048a10a442a868b08b6022a08fc6e30dae0ac410983eb0da6216c368410381ce004445580d113ce00340a0807101a613f4285803f0206028c04186b5066a1aca081c0e70022072c45580d113ce00340a0807101a613f4285803f026a005c10883010b8a1cec2ff83a5145d03f635780b185620ab41c1853f0d0e116c22e88930d4d00fe0e588ab01a2279c00685950b9a050436787130e3e04a401f8075802e01d4108408d8bc2005c03ac8e30b8a11cc57a403f801a22ac00382cd024206e41298099036e208a008c0e7039622ac06889e7001a01c42be854d09a213540a180110e2e1c4c351870d042a17bc2e585e10d6e09dc0f8401180e222ac06889e70282141444b8011007e03f2008c0711156153426a80d113ce0504282889705aa0b34008807501620e4408180f515320232081c2d5059a0e440068a99029502c603a80e7115603444f38071001a17340a08505112e02c40a580af0a1e133a058c0711156153426a800d05aa004407a898d011a21ec058827b15022afa03ac2cd000e01240068149104500fe03880e71156153426a80d113ce05042828897000e0a0401f8551155a01d4411800700e214141408551155a003416a8011029a09e408f4075800e2b140b780f4807f050c03880e7039622ac2a684d5096603444f381410a0a225c2be8011071a051405d810301ea01d4046803f0315040e008813702062a4a0a2c011011e051406a81030885051632483390c75050e03888ab01a2279c00681410a0a225c2be86cf0db60d0c36440d1801a01c406480d10245050600680710b9a082a09ec01702670584416412f801a01c40eb81e704ee1af2095c0ff007d04a613382610d85048e13686cf0db615d436b40e7801a05c441640c982be04f436740c583a21c1a05bc45b08ba022e44986d280f3056c01fc3f315320d0c2d640338d960e04371400d80e2004c03c8a3b0116039c1148273016e00fc0d481ad089e00340a3800102d5003600682b105ae039c1158221059a01c403c8a3b04de022c01f81ad152a004416a80c500660634064403f800e022c038803f031a00b2064c0830022032431b403f81ce02dc1378273011601e451d803300e20abc0a3803f09a62d3205bc07901ce001c1668b511476208a01fc01105aa031431b86530d6619ec05b803f119e077433440e7811601c400380e70b16093401640e78116001c073810d94ee00b2073c03301ce1bc407ecb010ded039e07380071545039e0cc8070811701c4045858b053e160403c8a3b0066001c07384d903d200b407e810d124a048c17688d88247048c18088da821b01e451d8071011616042c5829f01ce13640f480fd025e0432091c2d5059a0ab437b873b0c8a111c097838f0e0a0e0446e40fd859a0b5c236871f0e261a3c23081d505da231448a40e780e2022c2c5829f0b0201e451d803305aa0b3400882ad01ce18fc378867d007e235c09581230c3203f432a40e781160a7c03c8a3b01ce2c04322410d806601e431b808b00e2162c2c082d5059a004415681330252182c31380fd888e0e3c13c82bc81cf04bc46b803f1602))) (q (q (ReplayFast.packedGroup 6 0xbe401c82b7159d00ce17c844103fe06f40d1846d03d614142c08a4a806300c44e5831712c100c6189831512bd004e003817902fe0052008c0551265003610e8a8a800f0034003840f00e222ac067400d800e103c009834a800f00c40098011001a01c402180070d3a1b4401980890d9a1b243098171007a1992019c00d000e00cc00989e70022125436d803f018e1b22003c0330026279c2bb8071002200c402180571446079c455854d0992196439386ab059a001c024800d05620ab4154867302ba26e421d8a1d0d2a07c4022892c80af079c00989e70aca00440068071092a1cac35780890d9a1bfc311803d0ced010e019801313ce00440068071000e1344455854d092a1b340164033801a1b5c008801313ce00cc39b85610e7600fc37b8367012d00fe07b8010806700c435480130022003403880890d9a1bdc30e80330e4a05c4338803d82ba015a019c07100221b3430e801301121bdc26484e500621aa400682b1055e05c433888ab00ae12c40ab809d089e0f4a018c01313ce0044006807103f213542a680310dae1cec2b082c30e6d00c603884d503f2153400989e7002200341618494802701c400885870026108402180330062090c2a9803d04ce0a242e285ff0b9217a401982670062090c00980710022154c2778493097214fc22e80de807b00f4019803104860044038857f0aa61cec0f3803f00b217bc2e5828f025a04c4327825b0c4501660188013002201c42bf873b082e00cc121855309de12e405a86fe807f01c401980110afe098c09482770d3100f6018801300660044038857f0aa600f439d86af082e079c03385ef0b961784361819b04ca196c05d83310c9d00f6021803304ce00f401f803304ce00c4121801300e2154c15680590d7a019414785c90bd207dc0334065825a049c32280bb0cad0166018803304ce090c0098553082e144201fc0330062090c009801100e215fc2a986a90d36105c01f808d092613bc2f785cb051e04b4093862f0176194201fc2430c06181c2f485cb09de0a3c25c812d02621a7c31783ff0c2100f601982670062004c1fa801100e2161c2a98503007e1aa401e80b0807f090c15885e10a22172420781f50b6e13441f78157148900f612181af0c0d00c60098033002201c42bf85870aa61cdc3a181e708ba099c01886ab007a1afc2818af70bc100f6019801100e2161c01886ab046e15fc3a1826700261cdc22e81e707ea154c15882af03f6142c13b869502ea00f425884d103ea1c9c11d85f70bb6172c2d8828f00b206d2018c01100e215fc2c3874300261cdc22e803303ce154c15882af03f2135401886bf0a1612c401ec22b04b100c613385030a7e181c2e582890482187c12d825e802700cc00880710afe161c2a982b1055a004c39b87430e5e079c133803d09fa142c35f8673047e00c4144403d802201c42c380130e5e13a415882af007a1aac0fc84d5096100f600880710b0e004c39784e900661cdc0f3857f0e86154c15882af007a1afc0fd84b104ee004c00880710b0e134439380330e6e079c2bf8743001a0b5c166846d0d2a118415481f10ce605744d9403d84ce0ac415685e10a0600c62e285ff15fa14fc2ec8694802700cc00880710afe154c15882ad00621cb439d821304ce103c01e86a90976019c2f285e70bde17fc2da85cb007e004c0fd82230d7a10342818af0802701c435484e90066154c15882af041612c4268872514321a0403286bd025e09dc009403f806601c42a9800d0a161af40b885e0807b01c4008857f0426103c019873b04ce13a41218553001a0ac415782ad03f2135425884fd0a4a00f42f285ef0bfe172c29f828908b6224c0eb403d89de12e43a686f6806300cc00880710afe154c01e803f00de01d403c80830d5e198413380310d4a2c4416e85e5025a049c2ff862f0ca2023405d85030d3500c60038030810713a403c8033048601c42a982b1055e12ec03385ef0b96178404184d11156082c25883f10a16055c08986628107154c03a808301c21b72041c0790066154c03385ef0b96178425d824300e2004c13b866304121ae2009c01302d613a4038800d03e22294071407983ce00ca03ac00d02e20044038857f006613a426a82b1055e07e4258850b0252090c2a980750bca17bc2ff85cb051e13a426a82b1055e07e4258850b025213f4156812d0262049c03c825b0c460e0c29f85d90c1d01e627e864f0c16189c1c1824b013212ac316407580e213a426a82b1055e07e425885250066090c2a98007104213bc25c874d00621bca037c03d0066090c00880710afe154c39981e704ce066c353806f051e17242f484ef097202d437a403f807a00cc121801100e215fc2a982130e66079c133819b0d4e135401f85ef0b960a3c037c12d0262190412d861a807f154c158882109de1c8425c83eb0dea14b4041403d802201c42bf840f085a084c3374033801a154c03880110dae15fc37180330b0e1b6c01f82b1055e01d4258852500de00f203ac553001a004403885870db61b5c26a869d09a21b4411e841f096605c41048664807f07e40fd869d0d6212ec01f86030bd21d84332403f8a0609ac15882ad070614fc05b868a8067003400880710afe1b8c36b82d7059a13a421786d308ba22bc01988b5001a01c4189803d81061b22019c00d0022) (ReplayFast.packedGroup 6 0x242039c7d30fa215dc3d94003808e1d4c0014069819a0e4a031c59700ea1642001c003007f0bc400f804b002e20b406e806100c600fc46b4065852e0194444857710a101962b8856f0ad2213a025c4eb165500fe0fe873c805700fc032802b00c6030a01dc04b1535009e140827d08d9000e00b8047019e000a00ac00b02cd003e4298895110615844264003802a2a24455804703460f5422080cd01e2000c00783e9004e01a456b816714be055456e8a4d007601e2034c441001601e2013c047001e0fa4001801505e201bc0d18069019a03c401383b107921e043d1874f0fa61f440f988130eda154c185406982aa2b741d880e08077182432386430c4a18a4318842d024a2642013c3b106360f243df87470f4601dc4b1831312cd003e001803b008d000e00a804705e22a24037825701e20334220842f1156068c04b8003001e01a400f80d7004e021c042840100162aa2034c047034622ac1788441085e01bc0018a5f022a029c1168329012a026404f80730276022421586470c720d04304400f822e0282001c003001e01a40b382070466100455440a19156035c04383b1079218f204bcacd008d021e558808480df01bc0234085846602840524015812e0052035c08513cd00ee035803a802b011c0678014810b0ed407d84a102a215a442e406f834602d2035c1a31352116201dc1a302d90056023801501ea00ec03781a315a601aa037c1a307d2034a035c06f08b100ee00a80f515120bc4220842f1156011c0d183d513de059c05a816d001e0fa41ad80c104322bec08e831b01320f2427c8424802b00ec1788441085e22ac02381a300d62ac405a8015040e036a00ac2f1008e068c05a801f002a00ec0358ab1088210bc455808f008e0f5445582f1088210bc0d1816d07d20d6c043801f010a00b2047c86310f629d2043c06b010e023a070c0f501aa0c6c1e487bf0fa60d243a340b58376059413a81ee80e70bc4220842f00e606ec05a407395f6029c15d4071875601c202ec4410a8a163a02cc061139d011e00b804700ba016403980e50172078a024c1b1009100fe01f8a8d039d036e598823280370a9c1e5801a81b3008c00840d1858e0b144f94047808e043c00b82e1105a016c49d4053802e011c0878023105a016c49e4047802e0344029804681a3014c17088bc817f03644774043808622c2057ca4708d1004600889491399004600888bf00b623a2008c0610021010e44e8055113d008e15a802315de010a04dc09b155500160028b288087010c1ac81870087010c00b405f8786017a021c4411156010c055c2f900ff10bc39e4043808602ac0d24043815e010c3a9807e815f20b4055c04300460ad4051c0af01a101fe02d88ba80bf0bd42208a7f0a860b040be8b550385010e0218b3d00820394039405d968204ca021cb410085011e176893a80870374020805100fe2502018c07b1495008e02183e71696168c01181a3135616840f681bb008d008e02183e70b462d2c3a981570146103c02e80bf05f2012c4db8019146e00b40248b51031e008c11a8253049e092c18d80d501ea065c01887c50f421ec43e1876b097615dc089405d8086028c5a583e70b461cf43a988bb008b069400b4043968202ac021804514ca0d62021c0ab01b6040406f805d0086018c02f88e705d223b202ec0ab01b6037c02e88eb05de274202ec0ab01b6040402e80ab01b62d1406fc3530139036e05188d101b60bb445c40db81be028c06d40df91a2028c17688c081bb2c5c468405d932e017447e40ab8156005c0218063105902fe0e78a8d0173018c02140ab814602ac072804100e624ec059c041150902ae00b80a301562a7c05940ab817203cc22180bf033e06a405540bf8172110c07981a901560ba405f40db80c222ea05cc017014602e4059c1a5117502ae18d87850eca1dfc0f2803081470144087801700a72c5c02a88ee80a3036c00b403f80a60142019c03f006502462ba87b680b3010402c4067936e019a03cc079015501ce039809c802b00ec0358014810302cc286407f85d224ea010c153007200844e3816b014601fc0408090817b05ac1e8876280e70be401c801913d629c451d81bf017a03bc084810502ee005418680728167089c52380b281a729340f940af815e27b2068c1a301262ca410f8ae0819f068c22080930932128c21782eb0a660b42065c599016314a4058401380260b3a064c97b13cd031e140851e818b251c08489fa81770c14195834f06e902e64558066816f151c23640918122053a03cc2f500f102d61408164803702d43d94005800a006c0bd816680f30d5c224807880cf0be4220803f085e019a01ec441007a0be421740b5850a20b2058c2f500f602ae17a842f06aa01e2003c00705ed02a6003836a8147001c58d409d800e206a04bc00714590236003893e8113001c0b14083800e0eea03dc0070a0d01e600382de802b001c00a40758a860f22038c39f134901be2e78278808f068c1f381ff134e011c5554067800e206c14881a90b9d019601588d500b622da02cc00700f60be405c8019159200dc49f8119013600b202bcb17132901160038ac9103602f451d404385c2262201ec0070882206c17c8037127e00f414883fb08a22b0c41282c0807f110417c85c7085e0fec01e40338066111201ec0070882)) (q (ReplayFast.packedGroup 6 0x20ac0e981e11082215c138871c80070e741e38553000a14d4442400193ce0144003800f01ca000400183c30082005c084893b063620b44a0800d08f6250a007c0030786001c020801702120dfc072805100220c6c49880c5128a247c241800e8023014400181090166001a006c2ab0019003e18a800d875e21ba003c00302120372001c0170006010417182e113b9000e4168007008a003400180171156003c1708909120e24041e2852d08f60e94468801111f60c8c05d8878801f011405f4007905a01140068003002e2c5c00789091202240c1d282c711a2001c1e280ad10c1004600c82c9004a00d2007c47b091227f2006c82d001a2c5c172804f13ee01044cc400d962e2c744ee400993be005c170800903c6010403088ee8013003423b83a90a7a154c00083c70012221c1418a5d0a920192006c01700020b844f2400b85c224ea004c8870a9e2132003c2e7017d0006220804700020f84455800b0072000c00480b10002011c1f383e11156002c0018009001e00cc17c85430582110453f8007085e0044006819115d20432008c54302722a3c0758232801f00e422080cb1429002600080471156002c019800f054e110400182f9085e0024434811101e201a2007c00b0212000a003c2f9038202da001c001001622ac22082f9085e011c01983e10006076400780070a52148c2c585890962004453b809d060e0c2421240078002011c455800b00660f9c007844105f2000c0ec842f0012004415082fb04a22ba41e4800700b90046220800f1156002c17c803b0005003e000800b0006011c45580330055000e000800b1156110417c842f0012011c1f380110032000c0458007820e28da001c001001622ac22082f9085e0024001800707920b04007859480070044000800b0006008c455844105f210bc0048047006604e401c886907ce001c0388057009a05940e0803100f605ac55b808f01ea035400d4011808e000400582f9088222ac2178009027200442a2802f00c613c401f82328023011c000844100160be4217813911560f9c0088019005a00fc0638a370466094c083401180d6002c00082f90582003e21b8a868017000c0294009807a019a003c0830e7900162a985188003011c3a98003004600540238753008e068c0018001000e110402a8581000a2ae423383d102d1001600380550046000c000858108820ee417c8043000e000c45580010b0211041dc82d3008e0a6c14a81a30a4621ac002801d08d2004c1e8806d15ad001e0238753115600240238029000d0026000801f000e03e4023800f011a002c0048acd00e9002601180031156011c165802700420022007c0230006011c0078acd0021003e0018001003e149c003807d0096003c10d8a47038611a2007c003008e028c007401f808e22ac003801f005300a4015c2f9088210bc39e82a68053068c586401f8046000c008801f05ea001c00180470882068c0ec842f019e0014519846b07a2059a010c44107c60fa403c86eb14b2199a00fc0230006004400380470882068c067800f157205b40ec8a32801f011c0d180070046000c000804b12ca28cc0b383d108d2010c0024007808e1d4c00780230006011c003808d007200a455d82cb004e1b1437585770dcd001e00780370046000c0008047003e008401c800700b20bd401880bc8043008c001801f0021001e26480070a65007e01b80230006011c0d1816902da0f442ce87630011003e01b8023000600040238441034e017c015803905f210bc02489e7009a0b640b284670816070424e84a7004214cc06f80a901da003c0398953003d01364b2828104fe0132024c2f90072011c000859d0daa1324574821d00f614cc06f8048805711040238037034e00aa02fc8ab088202ac015c02b00ab168402340378882008c00188ab008e0f8c1f4805500f200e401b805f0021015602380030046017c02a844105f2027404083b880bf2b6c0004059940601644874037888200dc03c40558ea60042025c22704ea09c4057403b83b210bc14e803a807f00645a8821d0462026a000c0470ea60002017c2f9088201fa000c00315de0004015c00301b100a6502891100aa252a013c0d1058a27c200fc90d0752242a00ac017034a23c2000c003008e11040d182d108b210bc1f181f3000a11ac1e8840b0a26059c11682cb000200ba002c0470346000c0024009921e0bb44f9400387fa22ac0018015011a011c015852d15760bc41ee85270a5e002401c834d003e012c1ea84b1064a2bac1b68391004e0df401f402788820bc400a801f0096000c01585270a5e011c1ea84b1064a0d340138029158100ae0018015011a00e4023874b006e00ac00180470e9600540468039003e29ac550806f00be04dc1df406f82160f04023874b011a2aec151811b13cd00564558014807f16ec4f34015807e00dc00a403f80061104178801f0096011c1ea8a95102a0d441a7886b008e110422b8015807e0bc400f804b008e000c1ea844103462804049874b002a01bc4bd8a9512ca0f2c2798321019101d613482a702160a8a00ac2f10882068c566842f03b225ec1f482a507aa085c1248a7d002a2b92038c07100ea01dc1db899c804f009c2a3839880e301c41d189a080ef0eb41d0899a80eb0ef41cf83a9134501ce03980750fd215e43da40758af6) (ReplayFast.packedGroup 1 0x1703c6072c05c882d002e016c0018001001204240054003905a005c000848b027a01042a98535162e00140018109000d000e2a98002800f)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16354 : (runProg 6 (evenMask 217) (s16354,get4 s16354 0) p16354).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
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
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 4] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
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
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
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
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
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
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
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
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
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
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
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
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h8 h21 h30 h38 h44 h66 h68 h84 h85 h94 h98 h104 h108 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u45 := (R u38 (R u37 Z1875 37) 38)
  have u53 := (R u38 (R u37 Z1876 37) 38)
  have u5 := (R u38 (R u37 Z1877 37) 38)
  have u102 := (R u38 Z1905 38)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s16354 := ⟨⟨⟨⟨⟨⟨(R u65 Z24 65),Z5292,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1329 u30 30),(R Z7771 u104 104),(R Z1329 u30 30),(R Z1329 u30 30)⟩,Z2630,Z3882⟩,⟨⟨Z495,Z5845,Z495,Z495⟩,(R u91 Z1598 91),Z2873,(R Z4356 u120 120)⟩,⟨⟨Z752,(R Z6996 u98 98),Z752,Z752⟩,(R u8 Z2031 8),(R u57 Z3112 57),Z4624⟩,⟨⟨(R Z985 u84 84),(R Z7356 u98 98),(R Z985 u84 84),(R Z985 u84 84)⟩,Z2388,Z3294,Z5095⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5404 u84 84) u120 120),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u91 Z1383 91),Z2659,Z4116⟩,⟨⟨(R u91 Z554 91),Z6210,(R u91 Z554 91),(R u91 Z554 91)⟩,(R Z1653 u94 94),(R u121 Z2934 121),Z4440⟩,⟨⟨Z777,Z7047,Z777,Z777⟩,(R (R Z2169 u98 98) u108 108),(R Z3184 u30 30),Z4676⟩,⟨⟨Z1133,(R Z7467 u104 104),Z1133,Z1133⟩,Z2438,Z3412,Z5118⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u72 72) u102 102),(R Z5582 u120 120),(R (R (R Z295 u66 66) u72 72) u102 102),(R (R (R Z295 u66 66) u72 72) u102 102)⟩,(R u27 Z1400 27),(R u101 Z2729 101),Z4172⟩,⟨⟨Z666,(R Z6893 u104 104),Z666,Z666⟩,(R u44 Z1820 44),(R u57 Z2953 57),Z4508⟩,⟨⟨Z816,(R (R Z7122 u30 30) u94 94),Z816,Z816⟩,(R u44 Z2233 44),Z3234,Z4726⟩,⟨⟨Z1194,(R Z7528 u98 98),Z1194,Z1194⟩,Z2465,Z3593,Z5159⟩⟩,⟨⟨⟨(R u8 Z369 8),(R Z5770 u120 120),(R u8 Z369 8),(R u8 Z369 8)⟩,(R u27 Z1554 27),Z2815,(R Z4264 u84 84)⟩,⟨⟨Z704,(R (R Z6948 u30 30) u94 94),Z704,Z704⟩,(R u38 (R u37 Z1906 37) 38),(R u57 (R u27 Z3014 27) 57),Z4550⟩,⟨⟨Z914,Z7232,Z914,Z914⟩,Z2329,Z3271,Z5070⟩,⟨⟨(R u8 Z1218 8),(R (R (R Z7693 u30 30) u94 94) u98 98),(R u8 Z1218 8),(R u8 Z1218 8)⟩,Z2571,Z3830,Z5182⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5336 u84 84) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1353,(R Z7807 u104 104),Z1353,Z1353⟩,Z2642,Z4050⟩,⟨⟨(R Z506 u66 66),Z5850,(R Z506 u66 66),(R Z506 u66 66)⟩,(R Z1628 u30 30),Z2878,Z4376⟩,⟨⟨Z759,(R Z7000 u98 98),Z759,Z759⟩,(R u121 Z2102 121),(R u121 Z3137 121),Z4644⟩,⟨⟨(R Z1014 u4 4),(R (R (R Z7434 u30 30) u94 94) u98 98),(R Z1014 u4 4),(R Z1014 u4 4)⟩,Z2414,Z3303,Z5100⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5412 u84 84) u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u91 Z1388 91),Z2663,(R Z4126 u84 84)⟩,⟨⟨Z592,(R Z6456 u98 98),Z592,Z592⟩,Z1657,(R u121 Z2940 121),(R Z4456 u120 120)⟩,⟨⟨(R u8 Z786 8),Z7077,(R u8 Z786 8),(R u8 Z786 8)⟩,Z2214,Z3195,Z4688⟩,⟨⟨(R (R Z1142 u85 85) u94 94),Z7482,(R (R Z1142 u85 85) u94 94),(R (R Z1142 u85 85) u94 94)⟩,Z2443,Z3509,Z5132⟩⟩,⟨⟨⟨(R Z348 u72 72),(R Z5689 u120 120),(R Z348 u72 72),(R Z348 u72 72)⟩,(R u91 Z1421 91),(R u101 Z2740 101),Z4180⟩,⟨⟨Z671,(R Z6907 u98 98),Z671,Z671⟩,(R u68 Z1854 68),(R u121 Z2973 121),Z4520⟩,⟨⟨(R Z827 u72 72),(R Z7137 u104 104),(R Z827 u72 72),(R Z827 u72 72)⟩,(R u44 Z2239 44),Z3258,Z5021⟩,⟨⟨(R Z1198 u85 85),(R (R Z7644 u98 98) u104 104),(R Z1198 u85 85),(R Z1198 u85 85)⟩,(R (R Z2483 u104 104) u108 108),Z3616,Z5164⟩⟩,⟨⟨⟨(R u65 Z434 65),Z5789,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u27 Z1565 27),(R Z2854 u120 120),(R Z4280 u84 84)⟩,⟨⟨Z712,Z6973,Z712,Z712⟩,(R u38 (R u37 Z1910 37) 38),(R u121 (R u91 Z3040 91) 121),(R Z4576 u120 120)⟩,⟨⟨(R (R Z932 u66 66) u84 84),(R (R Z7249 u98 98) u104 104),(R (R Z932 u66 66) u84 84),(R (R Z932 u66 66) u84 84)⟩,Z2348,Z3275,(R Z5077 u84 84)⟩,⟨⟨Z1229,(R (R (R Z7706 u30 30) u94 94) u104 104),Z1229,Z1229⟩,Z2585,Z3860,(R Z5187 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5376 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u27 Z1363 27),Z7836,(R u27 Z1363 27),(R u27 Z1363 27)⟩,Z2648,Z4072⟩,⟨⟨(R Z511 u66 66),(R Z5857 u120 120),(R Z511 u66 66),(R Z511 u66 66)⟩,(R Z1632 u30 30),Z2884,Z4400⟩,⟨⟨Z765,Z7008,Z765,Z765⟩,Z2117,(R u121 Z3149 121),(R Z4658 u120 120)⟩,⟨⟨Z1095,(R (R Z7440 u30 30) u94 94),Z1095,Z1095⟩,Z2430,(R Z3312 u120 120),Z5107⟩⟩,⟨⟨⟨(R (R (R u68 (R Z190 u66 66) 68) u72 72) u84 84),Z5474,(R (R (R u68 (R Z190 u66 66) 68) u72 72) u84 84),(R (R (R u68 (R Z190 u66 66) 68) u72 72) u84 84)⟩,(R u91 Z1392 91),Z2667,Z4146⟩,⟨⟨(R u68 Z605 68),(R Z6572 u104 104),(R u68 Z605 68),(R u68 Z605 68)⟩,(R u101 (R u65 Z1704 65) 101),(R u121 Z2945 121),Z4472⟩,⟨⟨(R u8 Z794 8),(R Z7108 u98 98),(R u8 Z794 8),(R u8 Z794 8)⟩,(R Z2221 u108 108),(R Z3206 u94 94),Z4704⟩,⟨⟨(R u21 Z1151 21),Z7506,(R u21 Z1151 21),(R u21 Z1151 21)⟩,(R u44 Z2447 44),Z3543,Z5139⟩⟩,⟨⟨⟨(R u8 Z355 8),Z5736,(R u8 Z355 8),(R u8 Z355 8)⟩,(R u91 Z1427 91),(R (R Z2800 u102 102) u120 120),Z4204⟩,⟨⟨Z678,(R (R Z6921 u30 30) u94 94),Z678,Z678⟩,(R u101 Z1896 101),(R u121 Z2977 121),Z4532⟩,⟨⟨(R u65 Z859 65),(R Z7178 u98 98),(R u65 Z859 65),(R u65 Z859 65)⟩,(R u101 Z2310 101),Z3263,Z5033⟩,⟨⟨Z1206,(R Z7661 u104 104),Z1206,Z1206⟩,(R u121 Z2529 121),Z3780,(R Z5174 u120 120)⟩⟩,⟨⟨⟨(R u65 Z450 65),Z5799,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u91 Z1584 91),Z2861,(R (R Z4300 u84 84) u120 120)⟩,⟨⟨(R Z721 u94 94),(R (R Z6983 u30 30) u94 94),(R Z721 u94 94),(R Z721 u94 94)⟩,(R u101 Z1996 101),Z3096,Z4596⟩,⟨⟨(R u27 Z941 27),Z7278,(R u27 Z941 27),(R u27 Z941 27)⟩,Z2371,Z3279,(R Z5083 u84 84)⟩,⟨⟨(R (R (R Z1252 u72 72) u84 84) u120 120),(R (R Z7733 u98 98) u104 104),(R (R (R Z1252 u72 72) u84 84) u120 120),(R (R (R Z1252 u72 72) u84 84) u120 120)⟩,(R Z2592 u98 98),Z3866,Z5191⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z5388 u84 84),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,(R u91 Z1379 91),Z2654,Z4096⟩,⟨⟨(R u91 Z544 91),(R Z5871 u120 120),(R u91 Z544 91),(R u91 Z544 91)⟩,Z1649,(R u121 Z2930 121),Z4420⟩,⟨⟨Z773,Z7026,Z773,Z773⟩,(R (R Z2164 u98 98) u108 108),Z3172,Z4666⟩,⟨⟨(R u21 Z1101 21),(R Z7450 u98 98),(R u21 Z1101 21),(R u21 Z1101 21)⟩,Z2434,Z3326,(R Z5111 u120 120)⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),(R Z5503 u120 120),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,(R u27 Z1396 27),Z2687,Z4158⟩,⟨⟨(R (R Z640 u5 5) u45 45),Z6889,(R (R Z640 u5 5) u45 45),(R (R Z640 u5 5) u45 45)⟩,Z1799,(R u57 Z2949 57),Z4492⟩,⟨⟨Z806,Z7114,Z806,Z806⟩,(R u44 Z2226 44),(R Z3210 u94 94),(R Z4716 u120 120)⟩,⟨⟨Z1181,(R (R Z7518 u30 30) u94 94),Z1181,Z1181⟩,(R u44 Z2452 44),Z3568,Z5148⟩⟩,⟨⟨⟨(R u8 Z362 8),(R Z5749 u120 120),(R u8 Z362 8),(R u8 Z362 8)⟩,(R (R Z1495 u85 85) u94 94),(R (R Z2805 u102 102) u120 120),Z4244⟩,⟨⟨Z686,(R Z6936 u98 98),Z686,Z686⟩,(R u101 Z1901 101),(R u121 Z2981 121),Z4542⟩,⟨⟨Z894,Z7196,Z894,Z894⟩,(R u101 Z2317 101),Z3267,Z5065⟩,⟨⟨Z1210,Z7683,Z1210,Z1210⟩,Z2563,Z3787,Z5178⟩⟩,⟨⟨⟨Z478,(R Z5819 u120 120),Z478,Z478⟩,(R u91 Z1591 91),Z2868,Z4320⟩,⟨⟨Z728,(R (R Z6990 u30 30) u94 94),Z728,Z728⟩,(R u101 Z2000 101),(R Z3102 u108 108),Z4612⟩,⟨⟨(R u91 Z977 91),Z7298,(R u91 Z977 91),(R u91 Z977 91)⟩,(R Z2379 u102 102),Z3283,(R Z5087 u84 84)⟩,⟨⟨(R u121 (R u91 Z1284 91) 121),(R (R Z7746 u98 98) u104 104),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,Z2618,Z3876,(R (R Z5204 u84 84) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z5296,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1330 u30 30),(R Z7772 u104 104),(R Z1330 u30 30),(R Z1330 u30 30)⟩,Z2632,Z3883⟩,⟨⟨Z497,(R Z5847 u120 120),Z497,Z497⟩,Z1606,Z2875,Z4360⟩,⟨⟨Z754,(R Z6997 u98 98),Z754,Z754⟩,(R u57 Z2067 57),(R u57 Z3118 57),Z4628⟩,⟨⟨Z1011,(R Z7426 u104 104),Z1011,Z1011⟩,Z2389,Z3297,Z5096⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5405 u84 84),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u91 Z1384 91),Z2660,Z4120⟩,⟨⟨(R u91 Z557 91),Z6212,(R u91 Z557 91),(R u91 Z557 91)⟩,(R Z1654 u94 94),(R u121 Z2935 121),Z4444⟩,⟨⟨(R u8 Z779 8),Z7070,(R u8 Z779 8),(R u8 Z779 8)⟩,(R u44 Z2175 44),Z3186,(R Z4678 u120 120)⟩,⟨⟨Z1134,Z7474,Z1134,Z1134⟩,Z2439,Z3441,Z5120⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u72 72) u102 102),Z5673,(R (R (R Z296 u66 66) u72 72) u102 102),(R (R (R Z296 u66 66) u72 72) u102 102)⟩,(R u27 Z1401 27),(R u101 Z2732 101),(R Z4174 u120 120)⟩,⟨⟨Z668,Z6895,Z668,Z668⟩,(R u44 Z1829 44),(R u57 Z2954 57),Z4512⟩,⟨⟨Z819,(R (R Z7126 u30 30) u94 94),Z819,Z819⟩,(R u44 Z2235 44),Z3245,Z4728⟩,⟨⟨(R Z1195 u85 85),(R Z7540 u104 104),(R Z1195 u85 85),(R Z1195 u85 85)⟩,Z2471,Z3596,(R Z5161 u120 120)⟩⟩,⟨⟨⟨(R u8 Z373 8),(R Z5775 u120 120),(R u8 Z373 8),(R u8 Z373 8)⟩,(R u27 Z1558 27),Z2824,(R Z4268 u84 84)⟩,⟨⟨Z706,(R Z6949 u98 98),Z706,Z706⟩,(R u38 (R u37 Z1907 37) 38),(R u57 (R u27 Z3015 27) 57),Z4552⟩,⟨⟨Z918,(R (R (R Z7238 u30 30) u94 94) u98 98),Z918,Z918⟩,Z2341,Z3272,Z5072⟩,⟨⟨Z1219,(R (R (R Z7694 u30 30) u94 94) u98 98),Z1219,Z1219⟩,Z2574,Z3833,(R Z5183 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5354 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1354 u94 94),(R Z7811 u104 104),(R Z1354 u94 94),(R Z1354 u94 94)⟩,Z2644,Z4052⟩,⟨⟨(R Z507 u66 66),Z5851,(R Z507 u66 66),(R Z507 u66 66)⟩,(R Z1629 u30 30),Z2879,Z4380⟩,⟨⟨Z760,(R Z7001 u104 104),Z760,Z760⟩,(R u121 Z2106 121),(R u121 Z3138 121),Z4648⟩,⟨⟨(R Z1015 u4 4),(R (R (R Z7436 u30 30) u94 94) u104 104),(R Z1015 u4 4),(R Z1015 u4 4)⟩,Z2418,Z3306,Z5101⟩⟩,⟨⟨⟨(R u68 Z176 68),(R (R Z5413 u84 84) u120 120),(R u68 Z176 68),(R u68 Z176 68)⟩,(R u91 Z1389 91),Z2664,Z4132⟩,⟨⟨(R u68 Z593 68),(R (R (R Z6494 u30 30) u94 94) u98 98),(R u68 Z593 68),(R u68 Z593 68)⟩,(R Z1658 u94 94),(R u121 Z2941 121),Z4460⟩,⟨⟨(R u8 Z788 8),Z7078,(R u8 Z788 8),(R u8 Z788 8)⟩,(R Z2217 u108 108),Z3196,Z4692⟩,⟨⟨(R (R Z1143 u85 85) u94 94),Z7488,(R (R Z1143 u85 85) u94 94),(R (R Z1143 u85 85) u94 94)⟩,Z2444,Z3512,(R Z5134 u120 120)⟩⟩,⟨⟨⟨(R Z349 u72 72),(R Z5702 u120 120),(R Z349 u72 72),(R Z349 u72 72)⟩,(R u91 Z1423 91),Z2753,Z4182⟩,⟨⟨Z673,Z6911,Z673,Z673⟩,(R (R (R Z1865 u98 98) u104 104) u108 108),(R u121 Z2974 121),Z4524⟩,⟨⟨(R Z828 u72 72),Z7144,(R Z828 u72 72),(R Z828 u72 72)⟩,(R u44 Z2242 44),Z3259,Z5022⟩,⟨⟨Z1201,(R Z7646 u98 98),Z1201,Z1201⟩,(R (R Z2486 u104 104) u108 108),Z3619,Z5165⟩⟩,⟨⟨⟨(R u65 Z437 65),Z5793,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u27 Z1566 27),(R Z2855 u120 120),(R Z4288 u84 84)⟩,⟨⟨Z715,(R Z6974 u104 104),Z715,Z715⟩,(R u38 (R u37 Z1911 37) 38),(R u121 (R u91 Z3041 91) 121),Z4578⟩,⟨⟨(R (R Z933 u66 66) u84 84),(R Z7251 u98 98),(R (R Z933 u66 66) u84 84),(R (R Z933 u66 66) u84 84)⟩,Z2358,Z3276,(R Z5079 u84 84)⟩,⟨⟨(R (R Z1249 u84 84) u120 120),(R (R (R Z7707 u30 30) u94 94) u104 104),(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,(R Z2588 u98 98),Z3861,(R Z5188 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5378 u84 84) u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u27 Z1364 27),Z2649,Z4080⟩,⟨⟨(R u27 Z518 27),(R Z5863 u120 120),(R u27 Z518 27),(R u27 Z518 27)⟩,Z1640,(R u57 Z2915 57),(R Z4408 u120 120)⟩,⟨⟨Z768,(R Z7010 u104 104),Z768,Z768⟩,(R u44 Z2128 44),Z3155,(R Z4660 u120 120)⟩,⟨⟨(R u21 Z1096 21),(R (R Z7442 u30 30) u94 94),(R u21 Z1096 21),(R u21 Z1096 21)⟩,Z2431,(R Z3314 u120 120),Z5108⟩⟩,⟨⟨⟨(R (R u68 (R Z191 u66 66) 68) u84 84),(R Z5490 u120 120),(R (R u68 (R Z191 u66 66) 68) u84 84),(R (R u68 (R Z191 u66 66) 68) u84 84)⟩,(R u91 Z1393 91),Z2675,Z4148⟩,⟨⟨(R u68 Z608 68),(R Z6624 u104 104),(R u68 Z608 68),(R u68 Z608 68)⟩,Z1726,Z2946,Z4480⟩,⟨⟨(R u8 Z795 8),Z7109,(R u8 Z795 8),(R u8 Z795 8)⟩,Z2222,(R Z3207 u94 94),Z4708⟩,⟨⟨(R u21 Z1152 21),Z7510,(R u21 Z1152 21),(R u21 Z1152 21)⟩,Z2449,Z3563,Z5141⟩⟩,⟨⟨⟨(R u8 Z356 8),Z5737,(R u8 Z356 8),(R u8 Z356 8)⟩,(R u91 Z1430 91),(R (R Z2802 u102 102) u120 120),Z4220⟩,⟨⟨Z680,(R Z6922 u98 98),Z680,Z680⟩,(R u101 Z1897 101),(R u121 Z2978 121),Z4536⟩,⟨⟨(R u65 Z866 65),Z7179,(R u65 Z866 65),(R u65 Z866 65)⟩,(R u101 Z2311 101),Z3264,Z5039⟩,⟨⟨(R u8 Z1207 8),(R Z7663 u104 104),(R u8 Z1207 8),(R u8 Z1207 8)⟩,(R u121 Z2532 121),Z3783,Z5175⟩⟩,⟨⟨⟨Z455,(R Z5803 u120 120),Z455,Z455⟩,(R u91 Z1585 91),Z2862,(R Z4304 u84 84)⟩,⟨⟨(R Z722 u94 94),(R (R (R Z6984 u30 30) u94 94) u104 104),(R Z722 u94 94),(R Z722 u94 94)⟩,(R u101 Z1997 101),(R Z3099 u108 108),Z4600⟩,⟨⟨(R u27 Z945 27),Z7282,(R u27 Z945 27),(R u27 Z945 27)⟩,Z2374,Z3280,(R (R Z5084 u84 84) u120 120)⟩,⟨⟨(R (R (R Z1253 u72 72) u84 84) u120 120),(R Z7737 u98 98),(R (R (R Z1253 u72 72) u84 84) u120 120),(R (R (R Z1253 u72 72) u84 84) u120 120)⟩,(R Z2593 u98 98),Z3873,Z5192⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z5399 u84 84) u120 120),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,(R u91 Z1380 91),Z2655,Z4104⟩,⟨⟨(R u91 Z546 91),Z5872,(R u91 Z546 91),(R u91 Z546 91)⟩,Z1650,(R u121 Z2931 121),Z4424⟩,⟨⟨Z774,Z7032,Z774,Z774⟩,(R (R Z2165 u98 98) u108 108),Z3179,Z4668⟩,⟨⟨(R u21 Z1102 21),(R Z7462 u104 104),(R u21 Z1102 21),(R u21 Z1102 21)⟩,Z2435,Z3339,Z5112⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),(R Z5505 u120 120),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,(R u27 Z1397 27),(R (R Z2695 u84 84) u120 120),Z4160⟩,⟨⟨Z647,(R (R Z6890 u30 30) u94 94),Z647,Z647⟩,Z1813,(R u57 Z2950 57),Z4496⟩,⟨⟨Z809,(R (R (R Z7118 u30 30) u94 94) u98 98),Z809,Z809⟩,(R u44 Z2227 44),Z3211,(R Z4720 u120 120)⟩,⟨⟨Z1183,(R (R Z7519 u30 30) u94 94),Z1183,Z1183⟩,(R u44 Z2453 44),Z3570,Z5150⟩⟩,⟨⟨⟨(R u8 Z363 8),Z5750,(R u8 Z363 8),(R u8 Z363 8)⟩,(R Z1496 u94 94),Z2806,Z4252⟩,⟨⟨Z689,(R Z6938 u104 104),Z689,Z689⟩,(R u101 Z1902 101),(R u121 Z2982 121),Z4544⟩,⟨⟨Z896,(R Z7205 u98 98),Z896,Z896⟩,(R u101 Z2320 101),Z3268,Z5066⟩,⟨⟨(R u8 Z1211 8),(R (R (R (R Z7689 u30 30) u94 94) u98 98) u104 104),(R u8 Z1211 8),(R u8 Z1211 8)⟩,Z2564,Z3792,(R Z5179 u120 120)⟩⟩,⟨⟨⟨Z481,Z5820,Z481,Z481⟩,(R u91 Z1592 91),Z2869,Z4336⟩,⟨⟨Z731,(R Z6992 u98 98),Z731,Z731⟩,(R u38 (R u8 Z2027 8) 38),(R Z3103 u108 108),Z4614⟩,⟨⟨(R u91 Z979 91),(R (R (R Z7345 u30 30) u94 94) u104 104),(R u91 Z979 91),(R u91 Z979 91)⟩,(R Z2380 u102 102),Z3284,Z5088⟩,⟨⟨(R u121 (R u91 Z1293 91) 121),(R Z7760 u98 98),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,Z2621,Z3879,(R Z5205 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R Z5307 u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1331,(R Z7775 u104 104),Z1331,Z1331⟩,Z2639,Z3884⟩,⟨⟨Z498,(R Z5848 u120 120),Z498,Z498⟩,Z1626,Z2876,Z4368⟩,⟨⟨Z755,(R Z6998 u98 98),Z755,Z755⟩,(R u121 Z2093 121),(R u121 Z3132 121),(R Z4636 u120 120)⟩,⟨⟨(R Z1012 u4 4),Z7429,(R Z1012 u4 4),(R Z1012 u4 4)⟩,Z2392,Z3300,(R Z5098 u120 120)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5408 u84 84) u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u91 Z1385 91),Z2661,Z4122⟩,⟨⟨Z560,(R (R Z6450 u30 30) u94 94),Z560,Z560⟩,(R Z1655 u94 94),(R u121 Z2937 121),Z4448⟩,⟨⟨Z783,(R (R Z7071 u30 30) u94 94),Z783,Z783⟩,Z2207,Z3187,(R Z4680 u120 120)⟩,⟨⟨Z1137,Z7478,Z1137,Z1137⟩,(R u44 Z2440 44),Z3447,Z5129⟩⟩,⟨⟨⟨(R u8 Z308 8),(R Z5676 u120 120),(R u8 Z308 8),(R u8 Z308 8)⟩,(R u27 Z1402 27),(R u101 Z2734 101),(R Z4176 u120 120)⟩,⟨⟨Z669,Z6899,Z669,Z669⟩,(R u44 Z1832 44),(R u57 Z2955 57),Z4514⟩,⟨⟨Z822,(R Z7131 u98 98),Z822,Z822⟩,(R u44 Z2236 44),Z3246,Z4732⟩,⟨⟨(R Z1196 u85 85),(R (R (R Z7633 u30 30) u94 94) u98 98),(R Z1196 u85 85),(R Z1196 u85 85)⟩,Z2477,Z3614,Z5162⟩⟩,⟨⟨⟨(R u8 (R Z379 u4 4) 8),Z5776,(R u8 (R Z379 u4 4) 8),(R u8 (R Z379 u4 4) 8)⟩,(R u27 Z1559 27),Z2850,(R Z4272 u84 84)⟩,⟨⟨Z708,Z6953,Z708,Z708⟩,(R u38 (R u37 Z1908 37) 38),(R u121 (R u91 Z3029 91) 121),Z4564⟩,⟨⟨Z927,(R (R (R Z7240 u30 30) u94 94) u104 104),Z927,Z927⟩,Z2342,Z3273,(R Z5073 u84 84)⟩,⟨⟨(R u8 Z1220 8),(R (R (R Z7695 u30 30) u94 94) u98 98),(R u8 Z1220 8),(R u8 Z1220 8)⟩,Z2578,Z3858,Z5184⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5356 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1355 u94 94),(R Z7813 u104 104),(R Z1355 u94 94),(R Z1355 u94 94)⟩,Z2646,(R Z4060 u84 84)⟩,⟨⟨(R Z509 u66 66),(R Z5853 u120 120),(R Z509 u66 66),(R Z509 u66 66)⟩,(R Z1630 u30 30),Z2880,Z4388⟩,⟨⟨Z761,Z7004,Z761,Z761⟩,(R u121 Z2109 121),(R u121 Z3143 121),Z4652⟩,⟨⟨(R u21 Z1044 21),(R (R Z7438 u30 30) u94 94),(R u21 Z1044 21),(R u21 Z1044 21)⟩,Z2427,Z3309,Z5103⟩⟩,⟨⟨⟨(R (R (R u68 (R Z188 u66 66) 68) u72 72) u84 84),(R (R Z5414 u84 84) u120 120),(R (R (R u68 (R Z188 u66 66) 68) u72 72) u84 84),(R (R (R u68 (R Z188 u66 66) 68) u72 72) u84 84)⟩,(R u91 Z1390 91),Z2665,Z4136⟩,⟨⟨(R u68 Z596 68),(R (R (R Z6496 u30 30) u94 94) u98 98),(R u68 Z596 68),(R u68 Z596 68)⟩,(R u101 (R u65 Z1698 65) 101),(R u121 Z2942 121),Z4464⟩,⟨⟨(R u8 Z791 8),Z7083,(R u8 Z791 8),(R u8 Z791 8)⟩,(R Z2219 u108 108),Z3198,(R Z4696 u120 120)⟩,⟨⟨(R (R Z1145 u85 85) u94 94),(R Z7502 u98 98),(R (R Z1145 u85 85) u94 94),(R (R Z1145 u85 85) u94 94)⟩,Z2445,Z3515,Z5135⟩⟩,⟨⟨⟨(R Z350 u72 72),(R Z5734 u120 120),(R Z350 u72 72),(R Z350 u72 72)⟩,(R u91 Z1424 91),Z2764,Z4184⟩,⟨⟨Z675,Z6916,Z675,Z675⟩,(R u101 Z1894 101),(R u121 Z2975 121),Z4526⟩,⟨⟨(R Z829 u72 72),(R Z7148 u104 104),(R Z829 u72 72),(R Z829 u72 72)⟩,(R u101 Z2304 101),Z3260,Z5026⟩,⟨⟨Z1202,(R Z7652 u104 104),Z1202,Z1202⟩,(R u57 Z2490 57),Z3620,Z5171⟩⟩,⟨⟨⟨(R u65 Z441 65),Z5796,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u27 Z1571 27),(R Z2856 u120 120),(R Z4292 u84 84)⟩,⟨⟨(R Z718 u94 94),Z6976,(R Z718 u94 94),(R Z718 u94 94)⟩,(R u38 (R u37 Z1912 37) 38),(R u44 Z3069 44),Z4584⟩,⟨⟨(R (R Z935 u66 66) u84 84),(R Z7252 u98 98),(R (R Z935 u66 66) u84 84),(R (R Z935 u66 66) u84 84)⟩,Z2367,Z3277,(R Z5081 u84 84)⟩,⟨⟨(R (R (R Z1250 u72 72) u84 84) u120 120),(R (R (R Z7709 u30 30) u94 94) u104 104),(R (R (R Z1250 u72 72) u84 84) u120 120),(R (R (R Z1250 u72 72) u84 84) u120 120)⟩,(R Z2590 u98 98),Z3862,(R Z5189 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z5379 u84 84),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u27 Z1377 27),Z2651,Z4088⟩,⟨⟨(R u27 Z522 27),(R Z5869 u120 120),(R u27 Z522 27),(R u27 Z522 27)⟩,Z1641,(R u57 Z2916 57),Z4412⟩,⟨⟨Z771,(R Z7014 u104 104),Z771,Z771⟩,(R u44 Z2130 44),Z3158,Z4662⟩,⟨⟨(R u21 Z1098 21),(R Z7444 u98 98),(R u21 Z1098 21),(R u21 Z1098 21)⟩,Z2432,(R Z3315 u120 120),Z5109⟩⟩,⟨⟨⟨(R (R (R u68 (R Z193 u66 66) 68) u72 72) u84 84),Z5491,(R (R (R u68 (R Z193 u66 66) 68) u72 72) u84 84),(R (R (R u68 (R Z193 u66 66) 68) u72 72) u84 84)⟩,Z1394,Z2676,Z4154⟩,⟨⟨(R Z614 u108 108),Z6668,(R Z614 u108 108),(R Z614 u108 108)⟩,Z1765,(R u57 Z2947 57),Z4484⟩,⟨⟨(R u8 Z797 8),(R Z7110 u104 104),(R u8 Z797 8),(R u8 Z797 8)⟩,(R u44 Z2224 44),(R Z3208 u94 94),(R Z4710 u120 120)⟩,⟨⟨Z1173,(R (R (R Z7512 u30 30) u94 94) u98 98),Z1173,Z1173⟩,Z2450,Z3564,(R Z5144 u120 120)⟩⟩,⟨⟨⟨(R u8 Z357 8),(R Z5747 u120 120),(R u8 Z357 8),(R u8 Z357 8)⟩,(R Z1470 u30 30),(R (R Z2803 u102 102) u120 120),Z4228⟩,⟨⟨Z682,Z6934,Z682,Z682⟩,(R u101 Z1898 101),(R u121 Z2979 121),(R Z4538 u120 120)⟩,⟨⟨(R Z878 u85 85),(R (R Z7191 u30 30) u94 94),(R Z878 u85 85),(R Z878 u85 85)⟩,(R u101 Z2313 101),Z3265,Z5059⟩,⟨⟨Z1208,(R Z7665 u104 104),Z1208,Z1208⟩,Z2537,Z3784,Z5176⟩⟩,⟨⟨⟨Z459,Z5805,Z459,Z459⟩,(R u91 Z1586 91),Z2863,(R Z4308 u84 84)⟩,⟨⟨(R Z723 u94 94),(R (R Z6986 u30 30) u94 94),(R Z723 u94 94),(R Z723 u94 94)⟩,(R u101 Z1998 101),Z3100,Z4604⟩,⟨⟨(R u27 Z954 27),Z7295,(R u27 Z954 27),(R u27 Z954 27)⟩,(R Z2376 u102 102),Z3281,(R Z5085 u84 84)⟩,⟨⟨(R u57 (R u27 Z1258 27) 57),(R (R Z7742 u98 98) u104 104),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,Z2594,Z3874,(R Z5199 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z5401 u84 84),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,(R u91 Z1381 91),Z2656,(R Z4108 u120 120)⟩,⟨⟨(R u91 Z548 91),Z6068,(R u91 Z548 91),(R u91 Z548 91)⟩,Z1651,(R u121 Z2932 121),Z4428⟩,⟨⟨Z775,(R (R Z7042 u30 30) u94 94),Z775,Z775⟩,(R (R Z2167 u98 98) u108 108),(R Z3181 u30 30),Z4670⟩,⟨⟨(R u21 Z1105 21),(R Z7463 u104 104),(R u21 Z1105 21),(R u21 Z1105 21)⟩,(R u44 Z2436 44),Z3341,Z5113⟩⟩,⟨⟨⟨Z247,Z5507,Z247,Z247⟩,(R u27 Z1398 27),(R (R Z2696 u84 84) u120 120),Z4162⟩,⟨⟨Z648,(R Z6891 u98 98),Z648,Z648⟩,Z1814,(R u57 Z2951 57),(R Z4500 u120 120)⟩,⟨⟨Z813,(R (R Z7119 u30 30) u94 94),Z813,Z813⟩,(R u44 Z2229 44),Z3219,Z4722⟩,⟨⟨Z1184,(R (R Z7523 u98 98) u104 104),Z1184,Z1184⟩,Z2455,Z3572,Z5155⟩⟩,⟨⟨⟨(R u8 Z367 8),Z5751,(R u8 Z367 8),(R u8 Z367 8)⟩,(R (R Z1498 u85 85) u94 94),Z2811,(R Z4256 u84 84)⟩,⟨⟨Z699,Z6941,Z699,Z699⟩,(R u101 Z1903 101),(R u57 (R u27 Z3003 27) 57),Z4546⟩,⟨⟨Z898,Z7209,Z898,Z898⟩,(R u101 Z2322 101),Z3269,Z5067⟩,⟨⟨(R u8 Z1213 8),(R (R (R Z7691 u30 30) u94 94) u98 98),(R u8 Z1213 8),(R u8 Z1213 8)⟩,Z2567,Z3828,Z5180⟩⟩,⟨⟨⟨Z488,Z5821,Z488,Z488⟩,(R u91 Z1596 91),Z2870,Z4344⟩,⟨⟨Z737,(R (R Z6993 u98 98) u104 104),Z737,Z737⟩,(R u8 Z2029 8),Z3105,Z4616⟩,⟨⟨(R u91 Z980 91),(R (R Z7347 u30 30) u94 94),(R u91 Z980 91),(R u91 Z980 91)⟩,(R Z2381 u102 102),Z3291,Z5090⟩,⟨⟨(R u121 (R u91 Z1295 91) 121),(R Z7764 u98 98),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,Z2626,Z3880,Z5278⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z5310,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1347,(R Z7803 u104 104),Z1347,Z1347⟩,Z2641,Z3886⟩,⟨⟨Z501,(R Z5849 u120 120),Z501,Z501⟩,(R Z1627 u30 30),Z2877,Z4372⟩,⟨⟨Z758,(R Z6999 u98 98),Z758,Z758⟩,(R u121 Z2096 121),(R u121 Z3136 121),Z4640⟩,⟨⟨(R Z1013 u4 4),Z7430,(R Z1013 u4 4),(R Z1013 u4 4)⟩,Z2401,Z3302,Z5099⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5409 u84 84),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u91 Z1387 91),Z2662,Z4124⟩,⟨⟨(R u44 Z578 44),(R Z6454 u98 98),(R u44 Z578 44),(R u44 Z578 44)⟩,(R Z1656 u94 94),(R u121 Z2939 121),Z4452⟩,⟨⟨(R u8 Z785 8),(R Z7074 u104 104),(R u8 Z785 8),(R u8 Z785 8)⟩,Z2211,Z3192,Z4684⟩,⟨⟨Z1140,Z7481,Z1140,Z1140⟩,(R u44 Z2441 44),Z3508,Z5131⟩⟩,⟨⟨⟨(R Z347 u72 72),Z5677,(R Z347 u72 72),(R Z347 u72 72)⟩,(R u27 Z1403 27),(R u101 Z2738 101),Z4178⟩,⟨⟨Z670,(R (R Z6906 u30 30) u94 94),Z670,Z670⟩,(R u44 Z1835 44),(R u57 Z2956 57),Z4516⟩,⟨⟨(R Z825 u72 72),(R Z7134 u98 98),(R Z825 u72 72),(R Z825 u72 72)⟩,(R u44 Z2237 44),Z3257,Z4914⟩,⟨⟨(R Z1197 u85 85),(R (R (R Z7635 u30 30) u94 94) u104 104),(R Z1197 u85 85),(R Z1197 u85 85)⟩,(R (R Z2482 u104 104) u108 108),Z3615,Z5163⟩⟩,⟨⟨⟨(R u1 Z411 1),(R Z5783 u120 120),(R u1 Z411 1),(R u1 Z411 1)⟩,(R u27 Z1560 27),(R Z2853 u120 120),(R Z4274 u84 84)⟩,⟨⟨Z710,(R Z6972 u98 98),Z710,Z710⟩,(R u38 (R u37 Z1909 37) 38),(R u121 (R u91 Z3038 91) 121),(R Z4574 u120 120)⟩,⟨⟨(R (R Z930 u66 66) u84 84),(R (R Z7242 u30 30) u94 94),(R (R Z930 u66 66) u84 84),(R (R Z930 u66 66) u84 84)⟩,Z2345,Z3274,(R Z5074 u84 84)⟩,⟨⟨(R u8 Z1221 8),(R (R (R Z7696 u30 30) u94 94) u98 98),(R u8 Z1221 8),(R u8 Z1221 8)⟩,Z2580,Z3859,Z5185⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5360 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1356 u94 94),(R Z7815 u104 104),(R Z1356 u94 94),(R Z1356 u94 94)⟩,Z2647,Z4068⟩,⟨⟨(R Z510 u66 66),Z5854,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1631,Z2881,Z4396⟩,⟨⟨Z764,Z7005,Z764,Z764⟩,Z2112,(R u121 Z3144 121),Z4656⟩,⟨⟨(R (R u21 (R Z1065 u5 5) 21) u53 53),(R (R Z7439 u30 30) u94 94),(R (R u21 (R Z1065 u5 5) 21) u53 53),(R (R u21 (R Z1065 u5 5) 21) u53 53)⟩,Z2429,(R Z3311 u120 120),Z5106⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u66 66) 68) u72 72),(R Z5427 u120 120),(R (R u68 (R Z189 u66 66) 68) u72 72),(R (R u68 (R Z189 u66 66) 68) u72 72)⟩,(R u91 Z1391 91),Z2666,Z4140⟩,⟨⟨(R u68 Z602 68),(R Z6564 u98 98),(R u68 Z602 68),(R u68 Z602 68)⟩,(R u101 (R u65 Z1703 65) 101),(R u121 Z2944 121),Z4468⟩,⟨⟨(R u8 Z792 8),(R Z7087 u104 104),(R u8 Z792 8),(R u8 Z792 8)⟩,(R Z2220 u108 108),Z3201,Z4700⟩,⟨⟨(R (R Z1146 u85 85) u94 94),(R Z7504 u104 104),(R (R Z1146 u85 85) u94 94),(R (R Z1146 u85 85) u94 94)⟩,(R u44 Z2446 44),Z3524,Z5136⟩⟩,⟨⟨⟨Z352,Z5735,Z352,Z352⟩,(R u91 Z1426 91),Z2797,Z4188⟩,⟨⟨Z676,Z6920,Z676,Z676⟩,(R u101 Z1895 101),(R u121 Z2976 121),Z4528⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R (R Z7177 u30 30) u94 94),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R u101 Z2307 101),Z3262,Z5029⟩,⟨⟨(R u8 Z1204 8),Z7656,(R u8 Z1204 8),(R u8 Z1204 8)⟩,(R u121 Z2516 121),Z3776,Z5172⟩⟩,⟨⟨⟨(R u65 Z443 65),(R Z5798 u120 120),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u91 Z1580 91),(R Z2857 u120 120),(R Z4296 u84 84)⟩,⟨⟨(R Z720 u94 94),(R (R (R Z6982 u30 30) u94 94) u98 98),(R Z720 u94 94),(R Z720 u94 94)⟩,(R u38 (R u37 Z1914 37) 38),Z3074,Z4592⟩,⟨⟨Z936,(R Z7266 u104 104),Z936,Z936⟩,Z2368,Z3278,(R Z5082 u84 84)⟩,⟨⟨(R (R Z1251 u72 72) u120 120),(R (R (R Z7710 u30 30) u94 94) u104 104),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,(R Z2591 u98 98),Z3864,Z5190⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z5383 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u91 Z1378 91),Z2652,Z4092⟩,⟨⟨(R u27 Z531 27),(R Z5870 u120 120),(R u27 Z531 27),(R u27 Z531 27)⟩,Z1642,(R u57 Z2929 57),Z4416⟩,⟨⟨Z772,Z7022,Z772,Z772⟩,(R u44 Z2132 44),Z3160,Z4664⟩,⟨⟨(R u21 Z1099 21),(R (R Z7445 u98 98) u104 104),(R u21 Z1099 21),(R u21 Z1099 21)⟩,Z2433,(R Z3316 u120 120),Z5110⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z5493,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,(R u27 Z1395 27),Z2681,Z4156⟩,⟨⟨Z621,Z6886,Z621,Z621⟩,Z1797,(R u57 Z2948 57),Z4488⟩,⟨⟨Z804,Z7112,Z804,Z804⟩,(R u44 Z2225 44),(R Z3209 u94 94),(R Z4712 u120 120)⟩,⟨⟨Z1180,(R (R (R Z7514 u30 30) u94 94) u104 104),Z1180,Z1180⟩,Z2451,Z3566,Z5145⟩⟩,⟨⟨⟨(R u8 Z361 8),(R Z5748 u120 120),(R u8 Z361 8),(R u8 Z361 8)⟩,(R (R Z1494 u85 85) u94 94),(R Z2804 u102 102),(R Z4240 u120 120)⟩,⟨⟨Z684,(R (R Z6935 u30 30) u94 94),Z684,Z684⟩,(R u101 Z1899 101),(R u121 Z2980 121),(R Z4540 u120 120)⟩,⟨⟨Z883,Z7193,Z883,Z883⟩,(R u101 Z2316 101),Z3266,Z5064⟩,⟨⟨(R u8 Z1209 8),Z7673,(R u8 Z1209 8),(R u8 Z1209 8)⟩,Z2541,Z3786,Z5177⟩⟩,⟨⟨⟨Z475,(R Z5812 u120 120),Z475,Z475⟩,(R u91 Z1590 91),Z2867,(R Z4312 u84 84)⟩,⟨⟨Z724,(R (R Z6988 u30 30) u94 94),Z724,Z724⟩,(R u101 Z1999 101),(R Z3101 u108 108),(R Z4608 u120 120)⟩,⟨⟨(R u91 Z973 91),(R (R Z7296 u30 30) u94 94),(R u91 Z973 91),(R u91 Z973 91)⟩,(R Z2377 u102 102),Z3282,(R Z5086 u84 84)⟩,⟨⟨(R u57 (R u27 Z1267 27) 57),(R (R Z7745 u98 98) u104 104),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,Z2616,Z3875,(R Z5201 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z5403 u84 84),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,(R u91 Z1382 91),Z2658,Z4112⟩,⟨⟨(R u91 Z550 91),Z6136,(R u91 Z550 91),(R u91 Z550 91)⟩,Z1652,(R u121 Z2933 121),Z4436⟩,⟨⟨Z776,(R Z7043 u98 98),Z776,Z776⟩,(R Z2168 u98 98),(R Z3182 u30 30),Z4672⟩,⟨⟨Z1107,(R Z7464 u104 104),Z1107,Z1107⟩,Z2437,Z3395,Z5114⟩⟩,⟨⟨⟨(R u8 Z261 8),Z5552,(R u8 Z261 8),(R u8 Z261 8)⟩,(R u27 Z1399 27),(R (R Z2699 u84 84) u120 120),Z4164⟩,⟨⟨Z665,Z6892,Z665,Z665⟩,Z1817,(R u57 Z2952 57),Z4504⟩,⟨⟨Z815,(R (R (R Z7120 u30 30) u94 94) u104 104),Z815,Z815⟩,(R u44 Z2230 44),Z3233,Z4724⟩,⟨⟨Z1193,(R Z7525 u98 98),Z1193,Z1193⟩,Z2464,Z3589,Z5158⟩⟩,⟨⟨⟨(R u8 Z368 8),Z5752,(R u8 Z368 8),(R u8 Z368 8)⟩,Z1553,Z2813,(R Z4260 u84 84)⟩,⟨⟨Z702,Z6944,Z702,Z702⟩,(R (R u101 Z1904 101) u102 102),(R u57 (R u27 Z3012 27) 57),Z4548⟩,⟨⟨Z901,(R Z7228 u98 98),Z901,Z901⟩,Z2325,Z3270,(R Z5069 u120 120)⟩,⟨⟨(R u8 Z1217 8),(R (R (R Z7692 u30 30) u94 94) u98 98),(R u8 Z1217 8),(R u8 Z1217 8)⟩,Z2568,Z3829,Z5181⟩⟩,⟨⟨⟨Z491,Z5841,Z491,Z491⟩,(R u91 Z1597 91),Z2871,Z4348⟩,⟨⟨Z751,(R Z6995 u98 98),Z751,Z751⟩,(R u8 Z2030 8),(R u57 Z3106 57),Z4620⟩,⟨⟨(R u91 Z982 91),(R (R Z7351 u30 30) u94 94),(R u91 Z982 91),(R u91 Z982 91)⟩,Z2382,Z3293,Z5093⟩,⟨⟨(R u121 (R u91 Z1296 91) 121),(R Z7766 u98 98),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,Z2627,Z3881,Z5282⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16354 ok16354)
