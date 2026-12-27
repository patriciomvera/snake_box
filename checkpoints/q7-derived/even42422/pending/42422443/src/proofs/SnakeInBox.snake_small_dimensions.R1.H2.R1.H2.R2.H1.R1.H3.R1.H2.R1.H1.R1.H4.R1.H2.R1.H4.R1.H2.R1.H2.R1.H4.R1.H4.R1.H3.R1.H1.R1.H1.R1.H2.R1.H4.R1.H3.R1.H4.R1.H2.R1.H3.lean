import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1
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
private def s43768 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9482761497348356702400) (lf 57349) (lf 57349)) (node (lf 8486285992611741450374) (lf 1080971124227833896) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1459221260487163973) (lf 7084387488397454164012) (lf 1459221260487163973) (lf 1459221260487163973)) (node (lf 7852564549) (lf 6493920521460625080328) (lf 7852564549) (lf 7852564549))) (node (node (lf 1269899) (lf 3359031) (lf 1269899) (lf 1269899)) (node (lf 35737416605737) (lf 1080966174479351866) (lf 35737416605737) (lf 35737416605737)) (node (lf 778319) (lf 98418102820912) (lf 778319) (lf 778319)) (node (lf 139104127590605) (lf 8707655914397899292686) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1253401) (lf 3359091) (lf 1253401) (lf 1253401)) (node (lf 9076653869361316282518) (lf 1135024766928781398) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 15101255881) (lf 846758097833058324) (lf 15101255881) (lf 15101255881)) (node (lf 8389599349) (lf 9445525683944693301274) (lf 8389599349) (lf 8389599349))) (node (node (lf 34636696870927) (lf 954870333587488792) (lf 34636696870927) (lf 34636696870927)) (node (lf 139100906021045) (lf 136350985551916) (lf 139100906021045) (lf 139100906021045)) (node (lf 9298167940976811344076) (lf 1112496872717058108) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 141304224522429) (lf 8707863109667572662340) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 1204363) (lf 3293449) (lf 1204363) (lf 1204363)) (node (lf 7181033517) (lf 1116987274916986924) (lf 7181033517) (lf 7181033517)) (node (lf 1468229559387750406) (lf 8855464070661142249516) (lf 1468229559387750406) (lf 1468229559387750406)) (node (lf 6913040457) (lf 7231916385199915925512) (lf 6913040457) (lf 6913040457))) (node (node (lf 927828394254614662) (lf 3547567) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 132504104607913) (lf 1035933476740448320) (lf 132504104607913) (lf 132504104607913)) (node (lf 132506252353737) (lf 806241099449761800) (lf 132506252353737) (lf 132506252353737)) (node (lf 17114456239) (lf 9445669792535699652622) (lf 17114456239) (lf 17114456239))) (node (node (lf 10268876937) (lf 3178881) (lf 10268876937) (lf 10268876937)) (node (lf 12953526425) (lf 1035953271707844708) (lf 12953526425) (lf 12953526425)) (node (lf 1117015867253227720) (lf 1153002877057654804) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 16443547829) (lf 8191345245313766752282) (lf 16443547829) (lf 16443547829))) (node (node (lf 122606218076303) (lf 878300893853155356) (lf 122606218076303) (lf 122606218076303)) (node (lf 9298023808194401632412) (lf 136354475212896) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 105785658228184424664121374) (lf 1153024867290767420) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 17249067231))) (node (node (node (lf 13221568645) (lf 3227925) (lf 13221568645) (lf 13221568645)) (node (lf 7315365933) (lf 1135002772938129454) (lf 7315365933) (lf 7315365933)) (node (lf 14027399305) (lf 8855301948771138011194) (lf 14027399305) (lf 14027399305)) (node (lf 7583899689) (lf 9445615746041636225032) (lf 7583899689) (lf 7583899689))) (node (node (lf 46731190509587) (lf 3178833) (lf 46731190509587) (lf 46731190509587)) (node (lf 1482805) (lf 1026930679290298440) (lf 1482805) (lf 1482805)) (node (lf 51132995625029) (lf 1062947927477813256) (lf 51132995625029) (lf 51132995625029)) (node (lf 7583965233) (lf 7674638249566820237332) (lf 7583965233) (lf 7583965233))) (node (node (lf 102815008792731) (lf 13087703092) (lf 102815008792731) (lf 102815008792731)) (node (lf 1126004373065261234) (lf 1144040762276560998) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 14832853147) (lf 1112510064575086618) (lf 14832853147) (lf 14832853147)) (node (lf 2056315) (lf 8117504237917893689392) (lf 2056315) (lf 2056315))) (node (node (lf 1008911880251736216) (lf 810734803673841694) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 12819325103) (lf 9371720694350722990108) (lf 12819325103) (lf 12819325103)) (node (lf 1585337444088922204) (lf 1112510068198965328) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 70927023611969))) (node (node (node (lf 1122313) (lf 3490079) (lf 1122313) (lf 1122313)) (node (lf 3154436111) (lf 1080962875944468532) (lf 3154436111) (lf 3154436111)) (node (lf 1925315) (lf 9150620998433449492552) (lf 1925315) (lf 1925315)) (node (lf 62129722712109) (lf 8191020979543525720078) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 7822230218758660702340) (lf 3318163) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 417815) (lf 1035944471856726100) (lf 417815) (lf 417815)) (node (lf 16443416725) (lf 936847138313863182) (lf 16443416725) (lf 16443416725)) (node (lf 111830139851395718072385586) (lf 8117504222524730900500) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 6241624093) (lf 16107266160) (lf 6241624093) (lf 6241624093)) (node (lf 35738221977629) (lf 102265050841116) (lf 35738221977629) (lf 35738221977629)) (node (lf 12839492374438441861204) (lf 1112503468981616688) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 70926889492573) (lf 8191291220809935880252) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 1026919682362589316) (lf 774711504212951080) (lf 1026919682362589316) (lf 1026919682362589316)) (node (lf 12953575613) (lf 8412616109902717845544) (lf 12953575613) (lf 12953575613)) (node (lf 15101305041) (lf 1112518865231642718) (lf 15101305041) (lf 15101305041)) (lf 141304359002305)))) (node (node (node (node (lf 286727) (lf 3252619) (lf 286727) (lf 286727)) (node (lf 3825541129) (lf 1144006673658003496) (lf 3825541129) (lf 3825541129)) (node (lf 1459221260487139332) (lf 9150449846254446313516) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 15369789637) (lf 8117233999950018412552) (lf 15369789637) (lf 15369789637))) (node (node (lf 17985536028) (lf 3359035) (lf 17985536028) (lf 17985536028)) (node (lf 11216124826914795126824) (lf 1135009370007896122) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 1712335) (lf 639585917299965960) (lf 1712335) (lf 1712335)) (node (lf 8855504637150434525356) (lf 8117414147233648443406) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10330428896601853558792) (lf 3252619) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 3825639449) (lf 1026943873429831776) (lf 3825639449) (lf 3825639449)) (node (lf 14430052505) (lf 882803943187972116) (lf 14430052505) (lf 14430052505)) (node (lf 8389566549) (lf 8191201130125690634266) (lf 8389566549) (lf 8389566549))) (node (node (lf 10551960982613777367054) (lf 1026927927625547800) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 106115557138589) (lf 105565196386356) (lf 106115557138589) (lf 106115557138589)) (node (lf 9298154428528259072156) (lf 1112503469786923068) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 139104127525053) (lf 8707854109065387671632) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1597587) (lf 3244301) (lf 1597587) (lf 1597587)) (node (lf 7181033507) (lf 1144008872681259052) (lf 7181033507) (lf 7181033507)) (node (lf 598085) (lf 9298239971626505338924) (lf 598085) (lf 598085)) (node (lf 7584145449) (lf 8707655911099364409352) (lf 7584145449) (lf 7584145449))) (node (node (lf 1204243) (lf 3260741) (lf 1204243) (lf 1204243)) (node (lf 1080969475564880044) (lf 1116998270033264704) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1080987069898670284) (lf 1112492471180820488) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 1144046262452601006) (lf 8707863079980758712334) (lf 1144046262452601006) (lf 1144046262452601006))) (node (node (lf 1515673) (lf 13087473688) (lf 1515673) (lf 1515673)) (node (lf 16711622809) (lf 1117018065000661092) (lf 16711622809) (lf 16711622809)) (node (lf 1117015867253129368) (lf 1112485875318915098) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 974951) (lf 9445732849527552720922) (lf 974951) (lf 974951))) (node (node (lf 10671595673) (lf 954870333855924252) (lf 10671595673) (lf 10671595673)) (node (lf 4362592303) (lf 6346382606463792283672) (lf 4362592303) (lf 4362592303)) (node (lf 9371954918371161194702) (lf 990899682174271556) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 17114587327))) (node (node (node (lf 1105927) (lf 3424537) (lf 1105927) (lf 1105927)) (node (lf 7315267629) (lf 878304193998700596) (lf 7315267629) (lf 7315267629)) (node (lf 876635) (lf 9150593972437638709312) (lf 876635) (lf 876635)) (node (lf 13282196226605658472488) (lf 9445669789237164769288) (lf 13282196226605658472488) (lf 13282196226605658472488))) (node (node (lf 46732801155093) (lf 3342673) (lf 46732801155093) (lf 46732801155093)) (node (lf 11363716797751741530132) (lf 1080973874818842696) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 12544308438262509879316) (lf 806225706689396750) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16175177905) (lf 9445525680646158417940) (lf 16175177905) (lf 16175177905))) (node (node (lf 8043618171440365453450) (lf 13087801408) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1548349) (lf 1135039060579942512) (lf 1548349) (lf 1548349)) (node (lf 14698569883) (lf 1112518860668239898) (lf 14698569883) (lf 14698569883)) (node (lf 17114833147) (lf 8191345257408394657840) (lf 17114833147) (lf 17114833147))) (node (node (lf 1335331) (lf 954849991749959710) (lf 1335331) (lf 1335331)) (node (lf 17114325167) (lf 9298113862040845713436) (lf 17114325167) (lf 17114325167)) (node (lf 141302345490653) (lf 1112511167710609488) (lf 141302345490653) (lf 141302345490653)) (lf 70926889525345))) (node (node (node (lf 9740205152082650513412) (lf 3309867) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 105015240155279) (lf 1135006071473012788) (lf 105015240155279) (lf 105015240155279)) (node (lf 8634058124478226382986) (lf 9298240000213807661152) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 13429788193594314408036) (lf 6936669404126758780942) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 2080579607) (lf 3514795) (lf 2080579607) (lf 2080579607)) (node (lf 1564857) (lf 1117009268907638868) (lf 1564857) (lf 1564857)) (node (lf 134704470204565) (lf 1112510063769780238) (lf 134704470204565) (lf 134704470204565)) (node (lf 2007251) (lf 8191345242015231868948) (lf 2007251) (lf 2007251))) (node (node (lf 14832345243) (lf 16912572540) (lf 14832345243) (lf 14832345243)) (node (lf 68723839311901) (lf 136349911810076) (lf 68723839311901) (lf 68723839311901)) (node (lf 12839492374438441811996) (lf 999895880608145456) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 114852675792889672658419804) (lf 8707854098070271393852) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 3154452519) (lf 864783496760524840) (lf 3154452519) (lf 3154452519)) (node (lf 12953559217) (lf 8855446054063609479208) (lf 12953559217) (lf 12953559217)) (node (lf 2105569) (lf 1153051258992459884) (lf 2105569) (lf 2105569)) (lf 141304358772929)))) (node (node (node (node (lf 1138821) (lf 3416479) (lf 1138821) (lf 1138821)) (node (lf 97318121824393) (lf 864785695783780396) (lf 97318121824393) (lf 97318121824393)) (node (lf 7822338331541218279556) (lf 8855337969871575646252) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443547845) (lf 6936669400828223897608) (lf 16443547845) (lf 16443547845))) (node (node (lf 43433863667727) (lf 3277117) (lf 43433863667727) (lf 43433863667727)) (node (lf 97318524526761) (lf 900827140743299136) (lf 97318524526761) (lf 97318524526761)) (node (lf 1695887) (lf 666607515064238088) (lf 1695887) (lf 1695887)) (node (lf 17114734827) (lf 7674728318260832927758) (lf 17114734827) (lf 17114734827))) (node (node (lf 84122774184073) (lf 3506553) (lf 84122774184073) (lf 84122774184073)) (node (lf 8120705081) (lf 1080987068958376032) (lf 8120705081) (lf 8120705081)) (node (lf 15101239449) (lf 936847138716516372) (lf 15101239449) (lf 15101239449)) (node (lf 16980582645) (lf 8117450182627737239578) (lf 16980582645) (lf 16980582645))) (node (node (lf 14966579355) (lf 1116976279800709144) (lf 14966579355) (lf 14966579355)) (node (lf 139101174472861) (lf 131953878499386) (lf 139101174472861) (lf 139101174472861)) (node (lf 53332690034719) (lf 999902483382517820) (lf 53332690034719) (lf 53332690034719)) (node (lf 9445872513899808129212) (lf 9445795929609149972560) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 73733) (lf 3162383) (lf 73733) (lf 73733)) (node (lf 1342130966160048162) (lf 954858787842981934) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 598025) (lf 9372080991117006307372) (lf 598025) (lf 598025)) (node (lf 8121098341) (lf 8117414143935113560072) (lf 8121098341) (lf 8121098341))) (node (node (lf 10134659219) (lf 3227975) (lf 10134659219) (lf 10134659219)) (node (lf 434227) (lf 1144019867797536832) (lf 434227) (lf 434227)) (node (lf 5704933395) (lf 936847137911209992) (lf 5704933395) (lf 5704933395)) (node (lf 8657969261) (lf 6936669407425293664276) (lf 8657969261) (lf 8657969261))) (node (node (lf 50029859676187) (lf 13087522846) (lf 50029859676187) (lf 50029859676187)) (node (lf 4228341787) (lf 1144039662764933220) (lf 4228341787) (lf 4228341787)) (node (lf 6241869907) (lf 882803943590625306) (lf 6241869907) (lf 6241869907)) (node (lf 2023655) (lf 8191201142220318539824) (lf 2023655) (lf 2023655))) (node (node (lf 15100797081) (lf 1080949681804935196) (lf 15100797081) (lf 15100797081)) (node (lf 8523341883) (lf 6346391615862070296604) (lf 8523341883) (lf 8523341883)) (node (lf 9371954918370892693662) (lf 1062957276212330564) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 70927023841393))) (node (node (node (lf 2617368583) (lf 3195163) (lf 2617368583) (lf 2617368583)) (node (lf 130304812916909) (lf 900827139937992756) (lf 130304812916909) (lf 130304812916909)) (node (lf 1794253) (lf 9372026958916594040896) (lf 1794253) (lf 1794253)) (node (lf 1007723) (lf 8707863076682223829000) (lf 1007723) (lf 1007723))) (node (node (lf 99516339658901) (lf 3408215) (lf 99516339658901) (lf 99516339658901)) (node (lf 12685058197) (lf 1135017070347386952) (lf 12685058197) (lf 12685058197)) (node (lf 121510330785989) (lf 792711603165724686) (lf 121510330785989) (lf 121510330785989)) (node (lf 141303419347153) (lf 8191201126827155750932) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 33537051025429) (lf 14228676692) (lf 33537051025429) (lf 33537051025429)) (node (lf 68723839311931) (lf 1135043458626453624) (lf 68723839311931) (lf 68723839311931)) (node (lf 53332555817045) (lf 846775148047990832) (lf 53332555817045) (lf 53332555817045)) (node (lf 17114816747) (lf 9445732861622180626480) (lf 17114816747) (lf 17114816747))) (node (node (lf 12148121763) (lf 1035914785042776094) (lf 12148121763) (lf 12148121763)) (node (lf 70922862567473) (lf 9372026939125384740892) (lf 70922862567473) (lf 70922862567473)) (node (lf 1843423) (lf 1112518864292118608) (lf 1843423) (lf 1843423)) (lf 70926621089857))) (node (node (node (lf 110512261243017) (lf 3244337) (lf 110512261243017) (lf 110512261243017)) (node (lf 12819226767) (lf 864793392365174842) (lf 12819226767) (lf 12819226767)) (node (lf 14832738501) (lf 9150621013826612281444) (lf 14832738501) (lf 14832738501)) (node (lf 13429788193594314358828) (lf 8191048001141289992206) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 10671562903) (lf 3178861) (lf 10671562903) (lf 10671562903)) (node (lf 1564851) (lf 1144030866671910996) (lf 1564851) (lf 1564851)) (node (lf 12618104422856248672278) (lf 1112518859862933518) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2023635) (lf 9445732846229017837588) (lf 2023635) (lf 2023635))) (node (node (lf 12684861589) (lf 878287699444989976) (lf 12684861589) (lf 12684861589)) (node (lf 95507501207548606221221916) (lf 131952670539816) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 139103053766813) (lf 1112518862144634928) (lf 139103053766813) (lf 139103053766813)) (node (lf 139105067180253) (lf 9445795918614033694780) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 11745435815) (lf 954870334661230632) (lf 11745435815) (lf 11745435815)) (node (lf 17248559289) (lf 8855473075661373751336) (lf 17248559289) (lf 17248559289)) (node (lf 15772459235) (lf 6936615357632695353352) (lf 15772459235) (lf 15772459235)) (lf 141304224686273)))) (node (node (node (node (lf 1138823) (lf 3383707) (lf 1138823) (lf 1138823)) (node (lf 101716705222793) (lf 1035922481624170540) (lf 101716705222793) (lf 101716705222793)) (node (lf 6912925769) (lf 9371909854331165917228) (lf 6912925769) (lf 6912925769)) (node (lf 15504007335) (lf 8191047997842755108872) (lf 15504007335) (lf 15504007335))) (node (node (lf 1216014783430770703) (lf 3375425) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 132504104607919) (lf 1008911878976176192) (lf 132504104607919) (lf 132504104607919)) (node (lf 1513271052884099144) (lf 693629112828510216) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 17114734799) (lf 9445615749340171108366) (lf 17114734799) (lf 17114734799))) (node (node (lf 10268876937) (lf 3391869) (lf 10268876937) (lf 10268876937)) (node (lf 12416622761) (lf 1135030264486920288) (lf 12416622761) (lf 12416622761)) (node (lf 16711950537) (lf 1062930883168067604) (lf 16711950537) (lf 16711950537)) (node (lf 16980549861) (lf 8117504225823265783834) (lf 16980549861) (lf 16980549861))) (node (node (lf 14966579343) (lf 1143997877564981272) (lf 14966579343) (lf 14966579343)) (node (lf 139100905906333) (lf 131955623329876) (lf 139100905906333) (lf 139100905906333)) (node (lf 69825498701855) (lf 1062952874139287612) (lf 69825498701855) (lf 69825498701855)) (node (lf 14093889002893577470014) (lf 9445795937305731367006) (lf 14093889002893577470014) (lf 14093889002893577470014)))) (node (node (node (lf 565253) (lf 3326223) (lf 565253) (lf 565253)) (node (lf 4094042157) (lf 1035923581135798318) (lf 4094042157) (lf 4094042157)) (node (lf 5436416009) (lf 9297996781644673400884) (lf 5436416009) (lf 5436416009)) (node (lf 8120999977) (lf 7674728314962298044424) (lf 8120999977) (lf 8120999977))) (node (node (lf 14161240211) (lf 3244363) (lf 14161240211) (lf 14161240211)) (node (lf 1482931) (lf 963880280748900424) (lf 1482931) (lf 1482931)) (node (lf 14430134419) (lf 1112510063367127048) (lf 14430134419) (lf 14430134419)) (node (lf 70926084186161) (lf 8191048004439824875540) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 10404368998033204142098) (lf 13087637548) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 105016045559963) (lf 1117019164512288870) (lf 105016045559963) (lf 105016045559963)) (node (lf 8255135771) (lf 936833392875012122) (lf 8255135771) (lf 8255135771)) (node (lf 17249018101) (lf 8117450194722365145136) (lf 17249018101) (lf 17249018101))) (node (node (lf 15101075613) (lf 1135014318951071772) (lf 15101075613) (lf 15101075613)) (node (lf 12953575611) (lf 8264916049926136627228) (lf 12953575611) (lf 12953575611)) (node (lf 70925010329693) (lf 1153057307447263300) (lf 70925010329693) (lf 70925010329693)) (lf 70927023808609))) (node (node (node (lf 11208302727) (lf 3326235) (lf 11208302727) (lf 11208302727)) (node (lf 3288719399) (lf 1008913530995081268) (lf 3288719399) (lf 3288719399)) (node (lf 1794255) (lf 8486529204579442917448) (lf 1794255) (lf 1794255)) (node (lf 1925347) (lf 6936642382528994508814) (lf 1925347) (lf 1925347))) (node (node (lf 117110136348821) (lf 3277149) (lf 117110136348821) (lf 117110136348821)) (node (lf 9002857885867424759956) (lf 963886881576763476) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16443482325) (lf 846775145766289422) (lf 16443482325) (lf 16443482325)) (node (lf 1153054011597390000) (lf 8117450179329202356244) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 51131384569883) (lf 15301959780) (lf 51131384569883) (lf 51131384569883)) (node (lf 33539064438813) (lf 1144052856904466556) (lf 33539064438813) (lf 33539064438813)) (node (lf 68725987057749) (lf 1112496871911751728) (lf 68725987057749) (lf 68725987057749)) (node (lf 16846119099) (lf 8191237177614407335996) (lf 16846119099) (lf 16846119099))) (node (node (lf 15369412781) (lf 1116999920575774750) (lf 15369412781) (lf 15369412781)) (node (lf 11806492703664705601584) (lf 8486276985408123666472) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 15101305041) (lf 1112518865097424988) (lf 15101305041) (lf 15101305041)) (lf 116061638510497148659695680))) (node (node (node (lf 7379454317793297612932) (lf 3424565) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 62125695688749) (lf 954870335869190202) (lf 62125695688749) (lf 62125695688749)) (node (lf 1695823) (lf 135799215906830) (lf 1695823) (lf 1695823)) (node (lf 132507057823949) (lf 7231916388498450808846) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10671546503) (lf 3309933) (lf 10671546503) (lf 10671546503)) (node (lf 1564823) (lf 1035945571368353878) (lf 1564823) (lf 1564823)) (node (lf 15101255893) (lf 806229005626982420) (lf 15101255893) (lf 15101255893)) (node (lf 1859763) (lf 7674638252865355120666) (lf 1859763) (lf 1859763))) (node (node (lf 990895282651873428) (lf 878307490654584856) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 95509714830349899516968988) (lf 109962706092076) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 139103322218701) (lf 1153057306105086000) (lf 139103322218701) (lf 139103322218701)) (node (lf 141304224719069) (lf 9445669822222513602628) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 15503515811) (lf 1026927928699289640) (lf 15503515811) (lf 15503515811)) (node (lf 1728707) (lf 6862999537914772619308) (lf 1728707) (lf 1728707)) (node (lf 1876069) (lf 8190993954647226564616) (lf 1876069) (lf 1876069)) (lf 9482770506747171700960))))) (node (node (node (node (node (lf 155653) (lf 3162371) (lf 155653) (lf 155653)) (node (lf 1384489) (lf 1116999921246863400) (lf 1384489) (lf 1384489)) (node (lf 1459212463588810756) (lf 8855274919476792344620) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 13134604257418382426180) (lf 6936642379230459625480) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 3020136453) (lf 3408183) (lf 3020136453) (lf 3020136453)) (node (lf 62125695672361) (lf 1080971125435793466) (lf 62125695672361) (lf 62125695672361)) (node (lf 647183) (lf 135802302988339) (lf 647183) (lf 647183)) (node (lf 139104127590573) (lf 9445525677347623534606) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 13745439023113) (lf 3391859) (lf 13745439023113) (lf 13745439023113)) (node (lf 1515577) (lf 1144031962425442390) (lf 1515577) (lf 1515577)) (node (lf 16711950551) (lf 846775146168942612) (lf 16711950551) (lf 16711950551)) (node (lf 8121131093) (lf 7231970438291049119770) (lf 8121131093) (lf 8121131093))) (node (node (lf 52228882915343) (lf 963853892469833752) (lf 52228882915343) (lf 52228882915343)) (node (lf 139100906021037) (lf 138550008840236) (lf 139100906021037) (lf 139100906021037)) (node (lf 8265136760400524181660) (lf 936852081955274803) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 139104664527069) (lf 9445732872617296904260) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1335435) (lf 3326217) (lf 1335435) (lf 1335435)) (node (lf 3959791651) (lf 1116999921515298860) (lf 3959791651) (lf 3959791651)) (node (lf 1468229559387799558) (lf 8855473077860397006892) (lf 1468229559387799558) (lf 1468229559387799558)) (node (lf 6913040425) (lf 7674638242969750470664) (lf 6913040425) (lf 6913040425))) (node (node (lf 927837190347636870) (lf 3178821) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 864788446912544936) (lf 1035935129564659776) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 8855446076609906966728) (lf 1112485874110955528) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 1144046262452797646) (lf 8191345238716696985614) (lf 1144046262452797646) (lf 1144046262452797646))) (node (node (lf 12416393365) (lf 3211649) (lf 12416393365) (lf 12416393365)) (node (lf 16711688377) (lf 1080989264223535204) (lf 16711688377) (lf 16711688377)) (node (lf 1008923978503880856) (lf 1153019920830693396) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 16443416757) (lf 8707854079378573721626) (lf 16443416757) (lf 16443416757))) (node (node (lf 122608365592731) (lf 837755301926486044) (lf 122608365592731) (lf 122608365592731)) (node (lf 9298010295745849426076) (lf 139653010145376) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 140202833862871) (lf 1153057306910392380) (lf 140202833862871) (lf 140202833862871)) (lf 17249067199))) (node (node (node (lf 1220741) (lf 3277077) (lf 1220741) (lf 1220741)) (node (lf 892973) (lf 1135014320159031342) (lf 892973) (lf 892973)) (node (lf 114362699776136) (lf 9298023806540972556346) (lf 114362699776136) (lf 114362699776136)) (node (lf 8120770601) (lf 8117504215927661133832) (lf 8120770601) (lf 8120770601))) (node (node (lf 29139004497941) (lf 3211601) (lf 29139004497941) (lf 29139004497941)) (node (lf 11363464596172608782356) (lf 1035937874786959432) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 64327672045637) (lf 1112518859460280328) (lf 64327672045637) (lf 64327672045637)) (node (lf 70926083956785) (lf 8117360107336654782484) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 6862900449933387776138) (lf 12483387450) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 9224227824150620029082) (lf 1117024658312331376) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14967070931) (lf 999897533902471194) (lf 14967070931) (lf 14967070931)) (node (lf 8523849851) (lf 8191291214212866113584) (lf 8523849851) (lf 8523849851))) (node (node (lf 123158188507292) (lf 878300893987373086) (lf 123158188507292) (lf 123158188507292)) (node (lf 12819325087) (lf 8855301932278463594524) (lf 12819325087) (lf 12819325087)) (node (lf 1585337444088922192) (lf 999913472794427443) (lf 1585337444088922192) (lf 1585337444088922192)) (lf 70926889590897))) (node (node (node (lf 40134926082057) (lf 3457321) (lf 40134926082057) (lf 40134926082057)) (node (lf 4228243471) (lf 1080971125033140276) (lf 4228243471) (lf 4228243471)) (node (lf 1925339) (lf 9150666034429723279432) (lf 1925339) (lf 1925339)) (node (lf 68726792478821) (lf 8707529813608332689422) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 7822230220957683957892) (lf 3375457) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 516119) (lf 1035944475614822484) (lf 516119) (lf 516119)) (node (lf 134705007206597) (lf 1112503466699915278) (lf 134705007206597) (lf 134705007206597)) (node (lf 2023669) (lf 8191291198819703324692) (lf 2023669) (lf 2023669))) (node (node (lf 10478164998020038606868) (lf 16107724912) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 68723839311925) (lf 105563585773596) (lf 68723839311925) (lf 68723839311925)) (node (lf 12839366271999406669852) (lf 990888681219186736) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 70926889492541) (lf 8707800054874742849596) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 1026919682631024772) (lf 878296496611885096) (lf 1026919682631024772) (lf 1026919682631024772)) (node (lf 12953575601) (lf 8486403086197690269736) (lf 12953575601) (lf 12953575601)) (node (lf 17248821469) (lf 1153043562411065438) (lf 17248821469) (lf 17248821469)) (lf 141304358969585)))) (node (node (node (node (lf 286739) (lf 3318163) (lf 286739) (lf 286739)) (node (lf 10920724719606218145800) (lf 1144021519011135528) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 125908377215173) (lf 9298023798844391161900) (lf 125908377215173) (lf 125908377215173)) (node (lf 134706081079493) (lf 8191020976244990836744) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 147337511141380) (lf 3440955) (lf 147337511141380) (lf 147337511141380)) (node (lf 11216124835161333678124) (lf 1144016569262653498) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 14027448463) (lf 806222407751811080) (lf 14027448463) (lf 14027448463)) (node (lf 9298240007368015970476) (lf 8191201123528620867598) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1261038683667218440) (lf 3375481) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 8120639541) (lf 1035951068926492768) (lf 8120639541) (lf 8120639541)) (node (lf 16711868569) (lf 882786898811584532) (lf 16711868569) (lf 16711868569)) (node (lf 8389566517) (lf 8707709964190497603610) (lf 8389566517) (lf 8389566517))) (node (node (lf 10671579287) (lf 1035911486507892760) (lf 10671579287) (lf 10671579287)) (node (lf 139101174472885) (lf 131953475846196) (lf 139101174472885) (lf 139101174472885)) (node (lf 9298167940976408625308) (lf 990895278289027123) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 9445872513900345131228) (lf 9445723872015111913552) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1597603) (lf 3260685) (lf 1597603) (lf 1597603)) (node (lf 7181131823) (lf 1144021519279570988) (lf 7181131823) (lf 7181131823)) (node (lf 4899512329) (lf 9372026947921477763116) (lf 4899512329) (lf 4899512329)) (node (lf 8121016393) (lf 9445525674049088651272) (lf 8121016393) (lf 8121016393))) (node (node (lf 1812111379) (lf 3342661) (lf 1812111379) (lf 1812111379)) (node (lf 1080969475564880040) (lf 1116999922857476160) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 1080987069898670280) (lf 882803942382665736) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 1144046262184165550) (lf 9445732842930482954254) (lf 1144046262184165550) (lf 1144046262184165550))) (node (node (lf 1269787) (lf 10470121500) (lf 1269787) (lf 1269787)) (node (lf 9150449853405299277976) (lf 1135032459752079460) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1117015867118911640) (lf 846761396367941658) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 974935) (lf 7231970450385677025328) (lf 974935) (lf 974935))) (node (node (lf 12953313437) (lf 963877533110681628) (lf 12953313437) (lf 12953313437)) (node (lf 4362592287) (lf 8855139800492854706200) (lf 4362592287) (lf 4362592287)) (node (lf 8265145767599913156766) (lf 1112510067393658948) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 9445881521099733975230))) (node (node (node (lf 1006706695) (lf 3490073) (lf 1006706695) (lf 1006706695)) (node (lf 7315365933) (lf 864790093830291508) (lf 7315365933) (lf 7315365933)) (node (lf 181426532859982) (lf 9371954901322555981888) (lf 181426532859982) (lf 181426532859982)) (node (lf 1925227) (lf 8191345235418162102280) (lf 1925227) (lf 1925227))) (node (node (lf 46732801187861) (lf 3391829) (lf 46732801187861) (lf 46732801187861)) (node (lf 12685090997) (lf 1117002668079775816) (lf 12685090997) (lf 12685090997)) (node (lf 14832804051) (lf 693632411363393550) (lf 14832804051) (lf 14832804051)) (node (lf 17248952529) (lf 7231970434992514236436) (lf 17248952529) (lf 17248952529))) (node (node (lf 8043618172539877081226) (lf 13422911560) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 35738222026805) (lf 1144046256076603504) (lf 35738222026805) (lf 35738222026805)) (node (lf 16846119067) (lf 1153006175592538138) (lf 16846119067) (lf 16846119067)) (node (lf 16980599019) (lf 8707854091473201627184) (lf 16980599019) (lf 16980599019))) (node (node (lf 1368227) (lf 954870333990141982) (lf 1368227) (lf 1368227)) (node (lf 17114325151) (lf 8855401011470265925660) (lf 17114325151) (lf 17114325151)) (node (lf 15101321437) (lf 1062963868517138483) (lf 15101321437) (lf 15101321437)) (lf 70926889525313))) (node (node (node (lf 9740205152083657170950) (lf 3326251) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 12819243183) (lf 1135014320561684532) (lf 12819243183) (lf 12819243183)) (node (lf 14027432133) (lf 9372026976508780085344) (lf 14027432133) (lf 14027432133)) (node (lf 13429734148749317144620) (lf 7231817309306648477710) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 5838675991) (lf 3539297) (lf 5838675991) (lf 5838675991)) (node (lf 1515687) (lf 1135023663659057236) (lf 1515687) (lf 1515687)) (node (lf 9003002017000365523092) (lf 999877188910473230) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007219) (lf 8707854076080038838292) (lf 2007219) (lf 2007219))) (node (node (lf 103914386186389) (lf 16913031292) (lf 103914386186389) (lf 103914386186389)) (node (lf 33538661785629) (lf 109962437656616) (lf 33538661785629) (lf 33538661785629)) (node (lf 123709890978005) (lf 999897535378866224) (lf 123709890978005) (lf 123709890978005)) (node (lf 141304224768237) (lf 9445723861019995635772) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 6912548903) (lf 878307491728326696) (lf 6912548903) (lf 6912548903)) (node (lf 141300197728433) (lf 8486529186987256873000) (lf 141300197728433) (lf 141300197728433)) (node (lf 17248821457) (lf 5460875831733246869512) (lf 17248821457) (lf 17248821457)) (lf 141304224751857)))) (node (node (node (node (lf 1204357) (lf 3449251) (lf 1204357) (lf 1204357)) (node (lf 12416589993) (lf 954857688331354156) (lf 12416589993) (lf 12416589993)) (node (lf 8412634141899923931268) (lf 9298059827641410191404) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1099008066820260036) (lf 7231817306008113594376) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 1215997190170861574) (lf 3309885) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 106114751783085) (lf 954868683447631936) (lf 106114751783085) (lf 106114751783085)) (node (lf 1712209) (lf 806225706286743560) (lf 1712209) (lf 1712209)) (node (lf 16175161519) (lf 8117450176030667472910) (lf 16175161519) (lf 16175161519))) (node (node (lf 10268893333) (lf 3539321) (lf 10268893333) (lf 10268893333)) (node (lf 3825541145) (lf 1117015862219309152) (lf 3825541145) (lf 3825541145)) (node (lf 16711852233) (lf 1112503467102568468) (lf 16711852233) (lf 16711852233)) (node (lf 16712114405) (lf 8191237158922709663770) (lf 16712114405) (lf 16712114405))) (node (node (lf 10671546511) (lf 1116999920173121560) (lf 10671546511) (lf 10671546511)) (node (lf 103915996946589) (lf 138551351017536) (lf 103915996946589) (lf 103915996946589)) (node (lf 53332690001999) (lf 999902479355985980) (lf 53332690001999) (lf 53332690001999)) (node (lf 9335178535360133824700) (lf 8707863122861712195676) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1409359877) (lf 3211535) (lf 1409359877) (lf 1409359877)) (node (lf 1342130966965370924) (lf 963865987097739310) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 5436416069) (lf 8264979110216524578862) (lf 5436416069) (lf 5436416069)) (node (lf 7584129097) (lf 8191201120230085984264) (lf 7584129097) (lf 7584129097))) (node (node (lf 10403094675) (lf 3342663) (lf 10403094675) (lf 10403094675)) (node (lf 483379) (lf 1144021520621748288) (lf 483379) (lf 483379)) (node (lf 6107619411) (lf 1112503466297262088) (lf 6107619411) (lf 6107619411)) (node (lf 7584194641) (lf 7231817312605183361044) (lf 7584194641) (lf 7584194641))) (node (node (lf 50031738724379) (lf 11275427880) (lf 50031738724379) (lf 50031738724379)) (node (lf 67624193450011) (lf 1080990363735162982) (lf 67624193450011) (lf 67624193450011)) (node (lf 6241869851) (lf 1112496870435356698) (lf 6241869851) (lf 6241869851)) (node (lf 2023639) (lf 8707709976285125509168) (lf 2023639) (lf 2023639))) (node (node (lf 15101075615) (lf 1080971123422527516) (lf 15101075615) (lf 15101075615)) (node (lf 4228243487) (lf 6641602571436743295004) (lf 4228243487) (lf 4228243487)) (node (lf 9371950412022486253726) (lf 1062957272185798724) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 70927023841377))) (node (node (node (lf 122887) (lf 3244315) (lf 122887) (lf 122887)) (node (lf 15906349229) (lf 954870335466537012) (lf 15906349229) (lf 15906349229)) (node (lf 1925325) (lf 9372062987713613070400) (lf 1925325) (lf 1925325)) (node (lf 1941739) (lf 9445732839631948070920) (lf 1941739) (lf 1941739))) (node (node (lf 117108525703317) (lf 3424599) (lf 117108525703317) (lf 117108525703317)) (node (lf 16443220149) (lf 1144024265844047944) (lf 16443220149) (lf 16443220149)) (node (lf 121510330785941) (lf 806241099852414990) (lf 121510330785941) (lf 121510330785941)) (node (lf 141303419347121) (lf 8707709960891962720276) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 51129237069845) (lf 14362894422) (lf 51129237069845) (lf 51129237069845)) (node (lf 33539064504365) (lf 1144050654123114616) (lf 33539064504365) (lf 33539064504365)) (node (lf 53332555816989) (lf 846773494955343920) (lf 53332555816989) (lf 53332555816989)) (node (lf 17114816731) (lf 9445795912016963928112) (lf 17114816731) (lf 17114816731))) (node (node (lf 12148121769) (lf 1080950781316562974) (lf 12148121769) (lf 12148121769)) (node (lf 11806208975238779568176) (lf 7895981169550786134046) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 141302345490641) (lf 1153035865829670992) (lf 141302345490641) (lf 141302345490641)) (lf 70926620958785))) (node (node (node (lf 756688309476966532) (lf 3309873) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 855780697969049742) (lf 878307492936286266) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 15906480325) (lf 9150666049822886068324) (lf 15906480325) (lf 15906480325)) (node (lf 139104396091627) (lf 8707556835206096961550) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 14429659287) (lf 3195245) (lf 14429659287) (lf 14429659287)) (node (lf 1466535) (lf 1008923973604081750) (lf 1466535) (lf 1466535)) (node (lf 14967038163) (lf 1152999578522771470) (lf 14967038163) (lf 14967038163)) (node (lf 2056419) (lf 9445795896623801139220) (lf 2056419) (lf 2056419))) (node (node (lf 14832345237) (lf 810731505138958360) (lf 14832345237) (lf 14832345237)) (node (lf 95509714830349899919687724) (lf 136350717116456) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 123709890928845) (lf 1153018270220443696) (lf 123709890928845) (lf 123709890928845)) (node (lf 139105067180221) (lf 8117504248913009967172) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 11342766215) (lf 1008898684836642856) (lf 11342766215) (lf 11342766215)) (node (lf 17248559281) (lf 9150620980841263448104) (lf 17248559281) (lf 17248559281)) (node (lf 15772475619) (lf 7231763262812585050120) (lf 15772475619) (lf 15772475619)) (lf 141304224555201)))) (node (node (node (node (lf 1204359) (lf 3178761) (lf 1204359) (lf 1204359)) (node (lf 828759099802173576) (lf 1035935128222482476) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1468229559387799624) (lf 8855446056262632734764) (lf 1468229559387799624) (lf 1468229559387799624)) (node (lf 135255434215590) (lf 8707556831907562078216) (lf 135255434215590) (lf 135255434215590))) (node (node (lf 9961593105864873598982) (lf 3408193) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 106114751766697) (lf 1008913531800387648) (lf 106114751766697) (lf 106114751766697)) (node (lf 1513271053890756686) (lf 806229004821676040) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 17114734767) (lf 8117504219226196017166) (lf 17114734767) (lf 17114734767))) (node (node (lf 12416393365) (lf 3416479) (lf 12416393365) (lf 12416393365)) (node (lf 12416622745) (lf 1144037459983581280) (lf 12416622745) (lf 12416622745)) (node (lf 15101141145) (lf 1062947928283119636) (lf 15101141145) (lf 15101141145)) (node (lf 16980549845) (lf 8191291202118238208026) (lf 16980549845) (lf 16980549845))) (node (node (lf 14966841503) (lf 878288799225069596) (lf 14966841503) (lf 14966841503)) (node (lf 7084401006900703232156) (lf 125359358771296) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 52232909938719) (lf 1112518862949941308) (lf 52232909938719) (lf 52232909938719)) (lf 115457138711704186634616894))) (node (node (node (lf 4630683653) (lf 3358995) (lf 4630683653) (lf 4630683653)) (node (lf 401453) (lf 1080959577409585198) (lf 401453) (lf 401453)) (node (lf 14027399365) (lf 9298023803242437673012) (lf 14027399365) (lf 14027399365)) (node (lf 6778593321) (lf 8117450172732132589576) (lf 6778593321) (lf 6778593321))) (node (node (lf 1220629) (lf 3260747) (lf 1220629) (lf 1220629)) (node (lf 1532083) (lf 963880284506996808) (lf 1532083) (lf 1532083)) (node (lf 14698569875) (lf 999873890375589896) (lf 14698569875) (lf 14698569875)) (node (lf 62129722499121) (lf 8707556838504631844884) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10404369013426501156891) (lf 11678081070) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 138001528627387) (lf 1135033559263707238) (lf 138001528627387) (lf 138001528627387)) (node (lf 14967087323) (lf 1112503467505221658) (lf 14967087323) (lf 14967087323)) (node (lf 16712114361) (lf 8191237171017337569328) (lf 16712114361) (lf 16712114361))) (node (node (lf 15101075609) (lf 1144000076588236828) (lf 15101075609) (lf 15101075609)) (node (lf 12953575599) (lf 8855211860285916020764) (lf 12953575599) (lf 12953575599)) (node (lf 70925010329681) (lf 990906273405468723) (lf 70925010329681) (lf 70925010329681)) (lf 70927023808577))) (node (node (node (lf 10134610055) (lf 3490077) (lf 10134610055) (lf 10134610055)) (node (lf 4228259887) (lf 1026919680415924276) (lf 4228259887) (lf 4228259887)) (node (lf 1925327) (lf 8855464086054305038408) (lf 1925327) (lf 1925327)) (node (lf 2056427) (lf 7231790287708884205582) (lf 2056427) (lf 2056427))) (node (node (lf 6641530511650192507012) (lf 3293533) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 516153) (lf 1008922874092453972) (lf 516153) (lf 516153)) (node (lf 14832803989) (lf 882803942785318926) (lf 14832803989) (lf 14832803989)) (node (lf 958547) (lf 8191237155624174780436) (lf 958547) (lf 958547))) (node (node (lf 4093878293) (lf 15302418532) (lf 4093878293) (lf 4093878293)) (node (lf 68723570860077) (lf 131951596797976) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332555767837) (lf 936845484885434416) (lf 53332555767837) (lf 53332555767837)) (node (lf 9372081034554964132026) (lf 8707746011679214305340) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 810742502202294404) (lf 1134993976845107230) (lf 810742502202294404) (lf 810742502202294404)) (node (lf 11806492703664705568816) (lf 8855211866882985787432) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 17248821469) (lf 1153042459476590643) (lf 17248821469) (lf 17248821469)) (lf 141304359002361))) (node (node (node (lf 900812294652502150) (lf 3473717) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 35737416622121) (lf 963872584167505978) (lf 35737416622121) (lf 35737416622121)) (node (lf 663631) (lf 98416223772692) (lf 663631) (lf 663631)) (node (lf 132507057823917) (lf 7674638246268285353998) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 14429708439) (lf 3342701) (lf 14429708439) (lf 14429708439)) (node (lf 2023615) (lf 1080981567642140758) (lf 2023615) (lf 2023615)) (node (lf 14430150857) (lf 792714901700608020) (lf 14430150857) (lf 14430150857)) (node (lf 1728691) (lf 8117360110635189665818) (lf 1728691) (lf 1728691))) (node (node (lf 1302559) (lf 900803497686532120) (lf 1302559) (lf 1302559)) (node (lf 106115557187765) (lf 123156845821996) (lf 106115557187765) (lf 106115557187765)) (node (lf 139103322218653) (lf 882808885621522483) (lf 139103322218653) (lf 139103322218653)) (node (lf 141304224719037) (lf 8191345268403510935620) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 11745419399) (lf 1035920282600914984) (lf 11745419399) (lf 11745419399)) (node (lf 1859779) (lf 7084360466799689891884) (lf 1859779) (lf 1859779)) (node (lf 6778806341) (lf 8707502788712033533960) (lf 6778806341) (lf 6778806341)) (lf 9482770506747171569856))))) (node (node (node (node (node (lf 286725) (lf 3195139) (lf 286725) (lf 286725)) (node (lf 2751782921) (lf 1134999474403246120) (lf 2751782921) (lf 2751782921)) (node (lf 1459221259681832964) (lf 9297996777246626889772) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 130307497681093) (lf 7231790284410349322248) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 17985404932) (lf 3424567) (lf 17985404932) (lf 17985404932)) (node (lf 62126769446957) (lf 1116994971498381370) (lf 62126769446957) (lf 62126769446957)) (node (lf 6375989263) (lf 107764152983620) (lf 6375989263) (lf 6375989263)) (node (lf 9298240007368016167116) (lf 7231970431693979353102) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1261021641035644936) (lf 3506547) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 4362543157) (lf 1144031966183538774) (lf 4362543157) (lf 4362543157)) (node (lf 15101255833) (lf 1112492471986126868) (lf 15101255833) (lf 15101255833)) (node (lf 8121131061) (lf 7674692296060883664922) (lf 8121131061) (lf 8121131061))) (node (node (lf 52231030431759) (lf 1008889888743620632) (lf 52231030431759) (lf 52231030431759)) (node (lf 139100906021021) (lf 139649520484396) (lf 139100906021021) (lf 139100906021021)) (node (lf 9298167940976811344028) (lf 936852088599216188) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 139104664527037) (lf 9445795923012080205892) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1597579) (lf 3178765) (lf 1597579) (lf 1597579)) (node (lf 7181017123) (lf 1135001673426501676) (lf 7181017123) (lf 7181017123)) (node (lf 1646665) (lf 9150620983040286703660) (lf 1646665) (lf 1646665)) (node (lf 8121098343) (lf 8117360100739585015816) (lf 8121098343) (lf 8121098343))) (node (node (lf 927837191354310794) (lf 3195205) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 8855301943827497320616) (lf 1080969473014235200) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 1008921229322191048) (lf 846751500763291656) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1144046262452797614) (lf 8707854072781503954958) (lf 1144046262452797614) (lf 1144046262452797614))) (node (node (lf 12416393353) (lf 3309953) (lf 12416393353) (lf 12416393353)) (node (lf 12416524441) (lf 1080989267981631588) (lf 12416524441) (lf 12416524441)) (node (lf 1117015867253227672) (lf 792718200235491354) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 991351) (lf 9445723842328297963546) (lf 991351) (lf 991351))) (node (node (lf 122606218043535) (lf 878307490923020316) (lf 122606218043535) (lf 122606218043535)) (node (lf 9298023808193998979228) (lf 138554572243056) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 140202833862815) (lf 936856486645727300) (lf 140202833862815) (lf 140202833862815)) (lf 141304358756543))) (node (node (node (lf 13221666949) (lf 3375385) (lf 13221666949) (lf 13221666949)) (node (lf 4094042157) (lf 1144009972192886830) (lf 4094042157) (lf 4094042157)) (node (lf 745551) (lf 8265042167208377647162) (lf 745551) (lf 745551)) (node (lf 13282196226605658701896) (lf 8191291192222633558024) (lf 13282196226605658701896) (lf 13282196226605658701896))) (node (node (lf 46731190542357) (lf 3244369) (lf 46731190542357) (lf 46731190542357)) (node (lf 11363716799950966136882) (lf 1035937878545055816) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 51132995510293) (lf 1153057303420731400) (lf 51132995510293) (lf 51132995510293)) (node (lf 17248952557) (lf 8191147083631627206676) (lf 17248952557) (lf 17248952557))) (node (node (lf 8043492070650799079562) (lf 13087752250) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1126003273486450842) (lf 1117024662070427760) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 16846151899) (lf 1112511164086730778) (lf 16846151899) (lf 16846151899)) (node (lf 8389615675) (lf 8707800048277673082928) (lf 8389615675) (lf 8389615675))) (node (node (lf 123158188507288) (lf 878307491057238046) (lf 123158188507288) (lf 123158188507288)) (node (lf 17114325179) (lf 8855337961075482624028) (lf 17114325179) (lf 17114325179)) (node (lf 15101321437) (lf 999913478498795600) (lf 15101321437) (lf 15101321437)) (lf 70926889590881))) (node (node (node (lf 9740061028098481635332) (lf 3162411) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 97318524477583) (lf 1116991672963498036) (lf 97318524477583) (lf 97318524477583)) (node (lf 1794187) (lf 9150612004428334268512) (lf 1794187) (lf 1794187)) (node (lf 68727060930661) (lf 9445399576558056931342) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 7822230220957885309060) (lf 3408225) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 93696104730989123072213014) (lf 1080980468130512980) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 121510330671253) (lf 990869989521514510) (lf 121510330671253) (lf 121510330671253)) (node (lf 2056437) (lf 8707800032884510294036) (lf 2056437) (lf 2056437))) (node (node (lf 10537361557) (lf 16644137080) (lf 10537361557) (lf 10537361557)) (node (lf 35738221912093) (lf 123155772080156) (lf 35738221912093) (lf 35738221912093)) (node (lf 12839492374438441861148) (lf 990890336124108848) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 70926889361469) (lf 9445669817824467091516) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 1026919682631073924) (lf 810740301231980584) (lf 1026919682631073924) (lf 1026919682631073924)) (node (lf 17248559295) (lf 8855337967672552390696) (lf 17248559295) (lf 17248559295)) (node (lf 17248821457) (lf 1153057309192093790) (lf 17248821457) (lf 17248821457)) (lf 141304358969537)))) (node (node (node (node (lf 1161947396767268868) (lf 3326211) (lf 1161947396767268868) (lf 1161947396767268868)) (node (lf 11879653543) (lf 810742500255236140) (lf 11879653543) (lf 11879653543)) (node (lf 125908377247941) (lf 9371810775139363586092) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443613413) (lf 8707529810309797806088) (lf 16443613413) (lf 16443613413))) (node (node (lf 1171471) (lf 3506491) (lf 1171471) (lf 1171471)) (node (lf 11216124835161333678120) (lf 1144021520219095098) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 1827023) (lf 639585921863368712) (lf 1827023) (lf 1827023)) (node (lf 9298226494919463764140) (lf 8707709957593427836942) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1261038683667202056) (lf 3424633) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 4362543145) (lf 1035951072684589152) (lf 4362543145) (lf 4362543145)) (node (lf 15101239497) (lf 1112496870032703508) (lf 15101239497) (lf 15101239497)) (node (lf 7852564533) (lf 9445579727140221845530) (lf 7852564533) (lf 7852564533))) (node (node (lf 10671579279) (lf 1080947482781679640) (lf 10671579279) (lf 10671579279)) (node (lf 106115557073053) (lf 138550545711156) (lf 106115557073053) (lf 106115557073053)) (node (lf 1826911) (lf 990895284127760444) (lf 1826911) (lf 1826911)) (node (lf 9445872513900345131196) (lf 8707863116264642429008) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 7158066364012550996100) (lf 3293453) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7181131811) (lf 810743599766863918) (lf 7181131811) (lf 7181131811)) (node (lf 663625) (lf 9298276000423524368428) (lf 663625) (lf 663625)) (node (lf 8121016361) (lf 7231970428395444469768) (lf 8121016361) (lf 8121016361))) (node (node (lf 1812127763) (lf 3162439) (lf 1812127763) (lf 1812127763)) (node (lf 1080969475564863656) (lf 1135012668542779456) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 1080987069898653896) (lf 1112496869227397128) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 1144042963649282222) (lf 9445795893325266255886) (lf 1144042963649282222) (lf 1144042963649282222))) (node (node (lf 17044376608787) (lf 13087506460) (lf 17044376608787) (lf 17044376608787)) (node (lf 1531963) (lf 1135032463510175844) (lf 1531963) (lf 1531963)) (node (lf 1794139) (lf 846775146571595802) (lf 1794139) (lf 1794139)) (node (lf 2040055) (lf 7674692308155511570480) (lf 2040055) (lf 2040055))) (node (node (lf 15100797085) (lf 1008892087766876188) (lf 15100797085) (lf 15100797085)) (node (lf 8523358271) (lf 8855211858086892765208) (lf 8523358271) (lf 8523358271)) (node (lf 9371954918371161194654) (lf 999906881429028932) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 2105473))) (node (node (node (lf 73735) (lf 3522841) (lf 73735) (lf 73735)) (node (lf 12685025453) (lf 878307492533633076) (lf 12685025453) (lf 12685025453)) (node (lf 1695949) (lf 9150666030031676768320) (lf 1695949) (lf 1695949)) (node (lf 893035) (lf 8707854069482969071624) (lf 893035) (lf 893035))) (node (node (lf 83418980732527781374738436) (lf 3490133) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 103916265447573) (lf 1117002671837872200) (lf 103916265447573) (lf 103916265447573)) (node (lf 14295916741) (lf 806229005224329230) (lf 14295916741) (lf 14295916741)) (node (lf 17248952497) (lf 7674692292762348781588) (lf 17248952497) (lf 17248952497))) (node (node (lf 1286173) (lf 13423370312) (lf 1286173) (lf 1286173)) (node (lf 35738222026797) (lf 1144046259834699888) (lf 35738222026797) (lf 35738222026797)) (node (lf 9224371956933029675162) (lf 1153057304628690970) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980599003) (lf 9445723854422925869104) (lf 16980599003) (lf 16980599003))) (node (node (lf 1859747) (lf 1008893187278503966) (lf 1859747) (lf 1859747)) (node (lf 1581121) (lf 8855446047466539712540) (lf 1581121) (lf 1581121)) (node (lf 15101321425) (lf 1062963873282097232) (lf 15101321425) (lf 15101321425)) (lf 70926889394241))) (node (node (node (lf 9740205152083657170948) (lf 3178801) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 11879702671) (lf 1144013270727770164) (lf 11879702671) (lf 11879702671)) (node (lf 14832771277) (lf 9372063005305799114848) (lf 14832771277) (lf 14832771277)) (node (lf 13429788193594314407980) (lf 7674539167076483022862) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 2080563219) (lf 3539301) (lf 2080563219) (lf 2080563219)) (node (lf 1515671) (lf 1135023667417153620) (lf 1515671) (lf 1515671)) (node (lf 1761367) (lf 999897533097164814) (lf 1761367) (lf 1761367)) (node (lf 2056439) (lf 9445723839029763080212) (lf 2056439) (lf 2056439))) (node (node (lf 121506572230805) (lf 17046790270) (lf 121506572230805) (lf 121506572230805)) (node (lf 68723570810925) (lf 125355600674856) (lf 68723570810925) (lf 68723570810925)) (node (lf 139103322218715) (lf 1112511165563125808) (lf 139103322218715) (lf 139103322218715)) (node (lf 141304224768221) (lf 8707863105269526151228) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 6912598055) (lf 900827139132686376) (lf 6912598055) (lf 6912598055)) (node (lf 17248559293) (lf 8855464068462118993960) (lf 17248559293) (lf 17248559293)) (node (lf 6913040483) (lf 5682236760618164142088) (lf 6913040483) (lf 6913040483)) (lf 141304224751809)))) (node (node (node (node (lf 1335429) (lf 3514795) (lf 1335429) (lf 1335429)) (node (lf 11879653513) (lf 1008900883859898412) (lf 11879653513) (lf 11879653513)) (node (lf 8412670170696942895236) (lf 8265105209906579554348) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892455) (lf 7674539163777948139528) (lf 1892455) (lf 1892455))) (node (node (lf 1216014782356905990) (lf 3326269) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 106114751783081) (lf 954870336271843392) (lf 106114751783081) (lf 106114751783081)) (node (lf 12396716473473078771784) (lf 666607519627640840) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 17114734823) (lf 8191237152325639897102) (lf 17114734823) (lf 17114734823))) (node (node (lf 10268893321) (lf 3187075) (lf 10268893321) (lf 10268893321)) (node (lf 8120639513) (lf 1117015865977405536) (lf 8120639513) (lf 8120639513)) (node (lf 14295834777) (lf 990873288056397844) (lf 14295834777) (lf 14295834777)) (node (lf 16712114389) (lf 8707745992987516633114) (lf 16712114389) (lf 16712114389))) (node (node (lf 14966579351) (lf 1134990678310223896) (lf 14966579351) (lf 14966579351)) (node (lf 139100905971885) (lf 123158724870216) (lf 139100905971885) (lf 139100905971885)) (node (lf 69825498701911) (lf 1112511166368432188) (lf 69825498701911) (lf 69825498701911)) (node (lf 9445872510601273245884) (lf 9445732885811436437596) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 4630585349) (lf 3244303) (lf 4630585349) (lf 4630585349)) (node (lf 1342130966965354530) (lf 1008901983371526190) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 44535120437257) (lf 7084387492795500675124) (lf 44535120437257) (lf 44535120437257)) (node (lf 7584129065) (lf 8707709954294892953608) (lf 7584129065) (lf 7584129065))) (node (node (lf 14161191059) (lf 3162443) (lf 14161191059) (lf 14161191059)) (node (lf 417827) (lf 954873081494143048) (lf 417827) (lf 417827)) (node (lf 14430150867) (lf 990866690986631176) (lf 14430150867) (lf 14430150867)) (node (lf 7584194609) (lf 7674539170375017906196) (lf 7584194609) (lf 7584194609))) (node (node (lf 50031738740763) (lf 13087604776) (lf 50031738740763) (lf 50031738740763)) (node (lf 8254873627) (lf 1080990367493259366) (lf 8254873627) (lf 8254873627)) (node (lf 6376087579) (lf 936833390257528858) (lf 6376087579) (lf 6376087579)) (node (lf 2039929) (lf 9445579739234849751088) (lf 2039929) (lf 2039929))) (node (node (lf 12953297049) (lf 1116978478823964700) (lf 12953297049) (lf 12953297049)) (node (lf 8523341871) (lf 6862963500321660567580) (lf 8523341871) (lf 8523341871)) (node (lf 1843297) (lf 1112518863486812228) (lf 1843297) (lf 1843297)) (lf 70927023841345))) (node (node (node (lf 9597689991) (lf 3277083) (lf 9597689991) (lf 9597689991)) (node (lf 129754989985965) (lf 963869285632622644) (lf 129754989985965) (lf 129754989985965)) (node (lf 1679499) (lf 8855446071655795523656) (lf 1679499) (lf 1679499)) (node (lf 15906726115) (lf 9445795890026731372552) (lf 15906726115) (lf 15906726115))) (node (node (lf 117110136316053) (lf 3178845) (lf 117110136316053) (lf 117110136316053)) (node (lf 134702859460757) (lf 1144024269602144328) (lf 134702859460757) (lf 134702859460757)) (node (lf 117112149942421) (lf 792711607729127438) (lf 117112149942421) (lf 117112149942421)) (node (lf 132507057660081) (lf 9445579723841686962196) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 4093878299) (lf 15033524320) (lf 4093878299) (lf 4093878299)) (node (lf 33539064504349) (lf 1144050657881211000) (lf 33539064504349) (lf 33539064504349)) (node (lf 51133398294557) (lf 1112492473865175088) (lf 51133398294557) (lf 51133398294557)) (node (lf 17114816699) (lf 7674728343549600366652) (lf 17114816699) (lf 17114816699))) (node (node (lf 15369347241) (lf 1080971123556745246) (lf 15369347241) (lf 15369347241)) (node (lf 96718788228421268288241712) (lf 8264916051025648255006) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 15101321425) (lf 1153057308252569680) (lf 15101321425) (lf 15101321425)) (lf 70926084087873))) (node (node (node (lf 900803497552822404) (lf 3375413) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1450033) (lf 900822189384204346) (lf 1450033) (lf 1450033)) (node (lf 15906611405) (lf 9150666050922397696102) (lf 15906611405) (lf 15906611405)) (node (lf 139104127639781) (lf 9445426598155821203470) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 10671546515) (lf 3244397) (lf 10671546515) (lf 10671546515)) (node (lf 1466519) (lf 1008923977362178134) (lf 1466519) (lf 1466519)) (node (lf 14967038103) (lf 1153019920428040206) (lf 14967038103) (lf 14967038103)) (node (lf 2056403) (lf 6936768489915630878746) (lf 2056403) (lf 2056403))) (node (node (lf 14832607389) (lf 878300893584719896) (lf 14832607389) (lf 14832607389)) (node (lf 95509714830349899919622172) (lf 98967589650476) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 139103322218709) (lf 1153019922709741616) (lf 139103322218709) (lf 139103322218709)) (node (lf 139105067049149) (lf 8191291225207982391364) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 15503532199) (lf 1008913530189774888) (lf 15503532199) (lf 15503532199)) (node (lf 9445602264933595545776) (lf 9150666016837537234984) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15504007331) (lf 7674485120582419595272) (lf 15504007331) (lf 15504007331)) (lf 141303956250817)))) (node (node (node (node (lf 1335431) (lf 3211529) (lf 1335431) (lf 1335431)) (node (lf 3154485283) (lf 1080958477897957420) (lf 3154485283) (lf 3154485283)) (node (lf 1468220762757857286) (lf 9298167914032467279916) (lf 1468220762757857286) (lf 1468220762757857286)) (node (lf 7584145509) (lf 9445426594857286320136) (lf 7584145509) (lf 7584145509))) (node (node (lf 96217938911367) (lf 3440961) (lf 96217938911367) (lf 96217938911367)) (node (lf 132503030833321) (lf 1026926277485690944) (lf 132503030833321) (lf 132503030833321)) (node (lf 1513271053890756680) (lf 1112473779482869768) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 17114685615) (lf 8191291195521168441358) (lf 17114685615) (lf 17114685615))) (node (node (lf 1253525) (lf 3359103) (lf 1253525) (lf 1253525)) (node (lf 16711622837) (lf 1144037463741677664) (lf 16711622837) (lf 16711622837)) (node (lf 16711950489) (lf 1062930883906732052) (lf 16711950489) (lf 16711950489)) (node (lf 16980549813) (lf 8707800036183045177370) (lf 16980549813) (lf 16980549813))) (node (node (lf 122606218076311) (lf 774704907143184412) (lf 122606218076311) (lf 122606218076311)) (node (lf 9298023808194401697964) (lf 126458870415456) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 69825364451359) (lf 1153024867290284083) (lf 69825364451359) (lf 69825364451359)) (lf 14093889002893308837950))) (node (node (node (lf 10000343173) (lf 3391763) (lf 10000343173) (lf 10000343173)) (node (lf 7315267629) (lf 1080971124630487086) (lf 7315267629) (lf 7315267629)) (node (lf 114912455598217) (lf 8486403092794760036404) (lf 114912455598217) (lf 114912455598217)) (node (lf 8121098313) (lf 8191237149027105013768) (lf 8121098313) (lf 8121098313))) (node (node (lf 15944596496403) (lf 3293515) (lf 15944596496403) (lf 15944596496403)) (node (lf 1466531) (lf 1008916277022687304) (lf 1466531) (lf 1466531)) (node (lf 8043744303020015894674) (lf 999897532694511624) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8657969233) (lf 6936768486617095995412) (lf 8657969233) (lf 8657969233))) (node (node (lf 10404369013426366930962) (lf 13087653934) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 138001394393243) (lf 1135033563021803622) (lf 138001394393243) (lf 138001394393243)) (node (lf 14832853203) (lf 990876586591281178) (lf 14832853203) (lf 14832853203)) (node (lf 17249018041) (lf 8707746005082144538672) (lf 17249018041) (lf 17249018041))) (node (node (lf 105563720745112) (lf 756691608145297438) (lf 105563720745112) (lf 105563720745112)) (node (lf 12953575583) (lf 9150359765465805717532) (lf 12953575583) (lf 12953575583)) (node (lf 70925010313297) (lf 990906279244038224) (lf 70925010313297) (lf 70925010313297)) (lf 70927023743073))) (node (node (node (lf 11208351879) (lf 3408159) (lf 11208351879) (lf 11208351879)) (node (lf 3288719375) (lf 1026927929504596020) (lf 3288719375) (lf 3288719375)) (node (lf 1695883) (lf 9150611991234194735176) (lf 1695883) (lf 1695883)) (node (lf 1941613) (lf 7674512145478718750734) (lf 1941613) (lf 1941613))) (node (node (lf 7822122132367603810436) (lf 3342685) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 466967) (lf 1008922877850550356) (lf 466967) (lf 466967)) (node (lf 16443416773) (lf 1112496869630050318) (lf 16443416773) (lf 16443416773)) (node (lf 958515) (lf 8707745989688981749780) (lf 958515) (lf 958515))) (node (node (lf 6241361941) (lf 15436177510) (lf 6241361941) (lf 6241361941)) (node (lf 68723570860061) (lf 94568469331996) (lf 68723570860061) (lf 68723570860061)) (node (lf 68725987057693) (lf 936847140595564592) (lf 68725987057693) (lf 68725987057693)) (node (lf 2072701) (lf 9445615774628938547260) (lf 2072701) (lf 2072701))) (node (node (lf 1026919682631073954) (lf 1144001176099864606) (lf 1026919682631073954) (lf 1026919682631073954)) (node (lf 11806492703664571351088) (lf 8855247895680004816936) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 1843421) (lf 1153042462899437660) (lf 1843421) (lf 1843421)) (lf 141304359002353))) (node (node (node (lf 900812294652502148) (lf 3506485) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 62125695688745) (lf 1008908580441292858) (lf 62125695688745) (lf 62125695688745)) (node (lf 6376005711) (lf 135800021213210) (lf 6376005711) (lf 6376005711)) (node (lf 139104396091565) (lf 8117360104038119899150) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 14429642887) (lf 3285391) (lf 14429642887) (lf 14429642887)) (node (lf 1368215) (lf 1080981571400237142) (lf 1368215) (lf 1368215)) (node (lf 16711868629) (lf 806241100255068180) (lf 16711868629) (lf 16711868629)) (node (lf 9224480056518695862450) (lf 8191147086930162090010) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 17044242358287) (lf 900827138058944536) (lf 17044242358287) (lf 17044242358287)) (node (lf 106115557187757) (lf 125355869110316) (lf 106115557187757) (lf 106115557187757)) (node (lf 139103053717661) (lf 882808893070671932) (lf 139103053717661) (lf 139103053717661)) (node (lf 141304224653533) (lf 8707854102468317904964) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 15503581351) (lf 1035935127954047016) (lf 15503581351) (lf 15503581351)) (node (lf 1613893) (lf 8855247897879028072492) (lf 1613893) (lf 1613893)) (node (lf 7852630117) (lf 9445372551661757775880) (lf 7852630117) (lf 7852630117)) (lf 9482770506746634698944))))) (node (node (node (node (node (lf 155655) (lf 3227907) (lf 155655) (lf 155655)) (node (lf 3288670217) (lf 1135014319756378152) (lf 3288670217) (lf 3288670217)) (node (lf 11953940565910847266820) (lf 8855301941074556616748) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 15906676963) (lf 7674512142180183867400) (lf 15906676963) (lf 15906676963))) (node (node (lf 17985536004) (lf 3506487) (lf 17985536004) (lf 17985536004)) (node (lf 11215908654132681343016) (lf 1116999922454822970) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14966989007) (lf 135803645329459) (lf 14966989007) (lf 14966989007)) (node (lf 9298240007368016167084) (lf 7674692289463813898254) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1261038683667218452) (lf 3539315) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 3825639465) (lf 1026943869671735392) (lf 3825639465) (lf 3825639465)) (node (lf 16711868617) (lf 882786895388893204) (lf 16711868617) (lf 16711868617)) (node (lf 8389566565) (lf 8117414153830718210074) (lf 8389566565) (lf 8389566565))) (node (node (lf 10551960982613777399830) (lf 1008913529116033048) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 106115557138605) (lf 102266661453876) (lf 106115557138605) (lf 106115557138605)) (node (lf 9298167940976811278492) (lf 936852084572684348) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 139104664395965) (lf 8191345275000580702288) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1335443) (lf 3195149) (lf 1335443) (lf 1335443)) (node (lf 7181131821) (lf 1135014320024813612) (lf 7181131821) (lf 7181131821)) (node (lf 5436416069) (lf 9150666019036560490540) (lf 5436416069) (lf 5436416069)) (node (lf 7584145481) (lf 8191147077034557440008) (lf 7584145481) (lf 7584145481))) (node (node (lf 7600842271574514024582) (lf 3227973) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1080961229026328744) (lf 1080971125838446656) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1080978823360118984) (lf 846775145363636232) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 1080992568866095278) (lf 9445723835731228196878) (lf 1080992568866095278) (lf 1080992568866095278))) (node (node (lf 1253513) (lf 10201686040) (lf 1253513) (lf 1253513)) (node (lf 16711622825) (lf 1117018061242564708) (lf 16711622825) (lf 16711622825)) (node (lf 1117010369560772760) (lf 806241100657721370) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 1040503) (lf 8707863086577828479002) (lf 1040503) (lf 1040503))) (node (node (lf 8191210140077751713934) (lf 900805696709787676) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362592315) (lf 139654083887216) (lf 4362592315) (lf 4362592315)) (node (lf 140202699579551) (lf 1112503470323793988) (lf 140202699579551) (lf 140202699579551)) (lf 17114816735))) (node (node (node (lf 1613957) (lf 3408153) (lf 1613957) (lf 1613957)) (node (lf 59927477755949) (lf 837768496066019380) (lf 59927477755949) (lf 59927477755949)) (node (lf 876623) (lf 8855446067257749012544) (lf 876623) (lf 876623)) (node (lf 13282196226605658701864) (lf 8707800026287440527368) (lf 13282196226605658701864) (lf 13282196226605658701864))) (node (node (lf 46730922074117) (lf 3293521) (lf 46730922074117) (lf 46730922074117)) (node (lf 93091568025198314593337364) (lf 1080973871060746312) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12544308438262509879364) (lf 666610813599121422) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16175177937) (lf 8707655917696434176020) (lf 16175177937) (lf 16175177937))) (node (node (lf 8043618172539944263818) (lf 12886040640) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1126004372998078618) (lf 1135039056821846128) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 14967070875) (lf 1062947928685772826) (lf 14967070875) (lf 14967070875)) (node (lf 8523833403) (lf 9445669811227397324848) (lf 8523833403) (lf 8523833403))) (node (node (lf 123158188490904) (lf 900806796221415454) (lf 123158188490904) (lf 123158188490904)) (node (lf 12819226783) (lf 8855392004271011168284) (lf 12819226783) (lf 12819226783)) (node (lf 123710025212113) (lf 999913474472263760) (lf 123710025212113) (lf 123710025212113)) (lf 70926889590849))) (node (node (node (lf 9740205143286557491204) (lf 3195179) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11879702695) (lf 1116999922052169780) (lf 11879702695) (lf 11879702695)) (node (lf 1925259) (lf 9150666047623862812768) (lf 1925259) (lf 1925259)) (node (lf 62129722662957) (lf 6493947546356924235790) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 1677910035) (lf 3440993) (lf 1677910035) (lf 1677910035)) (node (lf 1515699) (lf 1080980471888609364) (lf 1515699) (lf 1515699)) (node (lf 134705007206549) (lf 990890333842407438) (lf 134705007206549) (lf 134705007206549)) (node (lf 2007267) (lf 9445669795834234535956) (lf 2007267) (lf 2007267))) (node (node (lf 12684861595) (lf 16644595832) (lf 12684861595) (lf 12684861595)) (node (lf 68723839311917) (lf 131951865233436) (lf 68723839311917) (lf 68723839311917)) (node (lf 12839492372788973043740) (lf 1112510066051481648) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 68726792364093) (lf 8191345264005464424508) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1368103) (lf 837761898996252712) (lf 1368103) (lf 1368103)) (node (lf 12953559225) (lf 9150485872852442087464) (lf 12953559225) (lf 12953559225)) (node (lf 1843409) (lf 1153051255569743923) (lf 1843409) (lf 1843409)) (lf 141304358904001)))) (node (node (node (node (lf 1106053) (lf 3350935) (lf 1106053) (lf 1106053)) (node (lf 11342766217) (lf 837764098019508268) (lf 11342766217) (lf 11342766217)) (node (lf 8412670172896167502018) (lf 8486403088396713525292) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906676933) (lf 6493947543058389352456) (lf 15906676933) (lf 15906676933))) (node (node (lf 25840603750407) (lf 3178813) (lf 25840603750407) (lf 25840603750407)) (node (lf 11216124835161333661736) (lf 900825487919087680) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 14966972559) (lf 1112467182413004808) (lf 14966972559) (lf 14966972559)) (node (lf 9298240007367613317292) (lf 9445579720543152078862) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10268893333) (lf 3449251) (lf 10268893333) (lf 10268893333)) (node (lf 4362543129) (lf 1080987065200279648) (lf 4362543129) (lf 4362543129)) (node (lf 16711950549) (lf 936830091722645524) (lf 16711950549) (lf 16711950549)) (node (lf 7852433461) (lf 7674728324857902694426) (lf 7852433461) (lf 7852433461))) (node (node (lf 12819095707) (lf 1080971123154092056) (lf 12819095707) (lf 12819095707)) (node (lf 139101174472877) (lf 105565599039546) (lf 139101174472877) (lf 139101174472877)) (node (lf 53332690034775) (lf 999902477677985843) (lf 53332690034775) (lf 53332690034775)) (node (lf 9445872513900345000124) (lf 9445732879214366670928) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1089541) (lf 3326221) (lf 1089541) (lf 1089541)) (node (lf 1342104577880981538) (lf 900815592314437678) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 5436416009) (lf 9372062976718496792620) (lf 5436416009) (lf 5436416009)) (node (lf 6912811049) (lf 7674692286165279014920) (lf 6912811049) (lf 6912811049))) (node (node (lf 82814444134824463330082835) (lf 3211591) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1466419) (lf 1135014321366990912) (lf 1466419) (lf 1466419)) (node (lf 5839167571) (lf 936823494652878856) (lf 5839167571) (lf 5839167571)) (node (lf 1974385) (lf 6493947549655459119124) (lf 1974385) (lf 1974385))) (node (node (lf 32437673631771) (lf 10604339230) (lf 32437673631771) (lf 32437673631771)) (node (lf 4094124059) (lf 1144039659006836836) (lf 4094124059) (lf 4094124059)) (node (lf 6376104027) (lf 1112492472388780058) (lf 6376104027) (lf 6376104027)) (node (lf 2089207) (lf 8117414165925346115632) (lf 2089207) (lf 2089207))) (node (node (lf 12953313433) (lf 1008913529384468508) (lf 12953313433) (lf 12953313433)) (node (lf 4228341791) (lf 9298239960631389061144) (lf 4228341791) (lf 4228341791)) (node (lf 9371954918371161129118) (lf 1062957271447273523) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 70927023841401))) (node (node (node (lf 1543626759) (lf 3162395) (lf 1543626759) (lf 1543626759)) (node (lf 15906250925) (lf 900818890849321012) (lf 15906250925) (lf 15906250925)) (node (lf 1679555) (lf 9298239982621621616704) (lf 1679555) (lf 1679555)) (node (lf 876643) (lf 9445723832432693313544) (lf 876643) (lf 876643))) (node (node (lf 83418980840616371454885892) (lf 3359063) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12416622741) (lf 1135017066589290568) (lf 12416622741) (lf 12416622741)) (node (lf 14295916693) (lf 1112473779885522958) (lf 14295916693) (lf 14295916693)) (node (lf 16174948529) (lf 8117414150532183326740) (lf 16174948529) (lf 16174948529))) (node (node (lf 1946378261) (lf 14228217940) (lf 1946378261) (lf 1946378261)) (node (lf 35738222026781) (lf 1135043454868357240) (lf 35738222026781) (lf 35738222026781)) (node (lf 1810525) (lf 846773490995847216) (lf 1810525) (lf 1810525)) (node (lf 16980598971) (lf 8707863098672456384560) (lf 16980598971) (lf 16980598971))) (node (node (lf 15369314467) (lf 1008913529518686238) (lf 15369314467) (lf 15369314467)) (node (lf 35738222010417) (lf 9298239962830412316700) (lf 35738222010417) (lf 35738222010417)) (node (lf 17248821471) (lf 1062963869255565392) (lf 17248821471) (lf 17248821471)) (lf 70926621089889))) (node (node (node (lf 110512261111943) (lf 3211569) (lf 110512261111943) (lf 110512261111943)) (node (lf 11745419407) (lf 1144021519816441908) (lf 11745419407) (lf 11745419407)) (node (lf 15906513101) (lf 8855473108646722584676) (lf 15906513101) (lf 15906513101)) (node (lf 13429788191944845590572) (lf 8117261024846317568014) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 5838725143) (lf 3309929) (lf 5838725143) (lf 5838725143)) (node (lf 2023609) (lf 1144030862913814612) (lf 2023609) (lf 2023609)) (node (lf 6376054807) (lf 1062947927880466446) (lf 6376054807) (lf 6376054807)) (node (lf 2023651) (lf 8707863083279293595668) (lf 2023651) (lf 2023651))) (node (node (lf 121508719730843) (lf 17047249022) (lf 121508719730843) (lf 121508719730843)) (node (lf 68723570810909) (lf 126455112319016) (lf 68723570810909) (lf 68723570810909)) (node (lf 121510733455517) (lf 1062947930162167856) (lf 121510733455517) (lf 121510733455517)) (node (lf 141304224768189) (lf 9445732868219250393148) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 11342766243) (lf 954855489308098600) (lf 11342766243) (lf 11342766243)) (node (lf 12953526449) (lf 9150611973642008690728) (lf 12953526449) (lf 12953526449)) (node (lf 15504023779) (lf 6493893499862860808200) (lf 15504023779) (lf 15504023779)) (lf 141304224686305)))) (node (node (node (node (lf 1597573) (lf 3547567) (lf 1597573) (lf 1597573)) (node (lf 12416524425) (lf 1008913530458210348) (lf 12416524425) (lf 12416524425)) (node (lf 8412670172895966150788) (lf 8855401020266358947884) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 843815) (lf 8117261021547782684680) (lf 843815) (lf 843815))) (node (node (lf 1216014783430647814) (lf 3350935) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 132503030849705) (lf 963875882702389312) (lf 132503030849705) (lf 132503030849705)) (node (lf 1513262256791076936) (lf 1112470480947937288) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 16175128751) (lf 8707745986390446866446) (lf 16175128751) (lf 16175128751))) (node (node (lf 1253527) (lf 3219847) (lf 1253527) (lf 1253527)) (node (lf 12953526453) (lf 1135030260728823904) (lf 12953526453) (lf 12953526453)) (node (lf 16711852185) (lf 990890334245060628) (lf 16711852185) (lf 16711852185)) (node (lf 16712114357) (lf 9445615755937240875034) (lf 16712114357) (lf 16712114357))) (node (node (lf 12819095695) (lf 1135014318682636312) (lf 12819095695) (lf 12819095695)) (node (lf 139100905971869) (lf 131954818023496) (lf 139100905971869) (lf 139100905971869)) (node (lf 53332690001951) (lf 1062952878165819452) (lf 53332690001951) (lf 53332690001951)) (node (lf 2089087) (lf 9445795936206219739228) (lf 2089087) (lf 2089087)))) (node (node (node (lf 172037) (lf 3293455) (lf 172037) (lf 172037)) (node (lf 1417261) (lf 1008913530592428078) (lf 1417261) (lf 1417261)) (node (lf 4899512329) (lf 8855274923874838855732) (lf 4899512329) (lf 4899512329)) (node (lf 8121000009) (lf 9445579717244617195528) (lf 8121000009) (lf 8121000009))) (node (node (lf 10403111059) (lf 3195211) (lf 10403111059) (lf 10403111059)) (node (lf 417811) (lf 954873085252239432) (lf 417811) (lf 417811)) (node (lf 14698586323) (lf 990890333439754248) (lf 14698586323) (lf 14698586323)) (node (lf 70926084186193) (lf 8117261028144852451348) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 10404224882845128286226) (lf 11543863340) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 94905178124558541550665754) (lf 1117019160754192486) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6107586587) (lf 936847139119169562) (lf 6107586587) (lf 6107586587)) (node (lf 13872528070710259515448) (lf 7674728336952530599984) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 15100780697) (lf 1116999920441557020) (lf 15100780697) (lf 15100780697)) (node (lf 8523341855) (lf 7084324429206577840156) (lf 8523341855) (lf 8523341855)) (node (lf 53332690051153) (lf 1153029268759904324) (lf 53332690051153) (lf 53332690051153)) (lf 70927023808625))) (node (node (node (lf 10134560903) (lf 3293467) (lf 10134560903) (lf 10134560903)) (node (lf 1433647) (lf 1008905281906409524) (lf 1433647) (lf 1433647)) (node (lf 1695939) (lf 9298167929425630068808) (lf 1695939) (lf 1695939)) (node (lf 16846266603) (lf 6493920524759159963662) (lf 16846266603) (lf 16846266603))) (node (node (lf 99516339626117) (lf 3195229) (lf 99516339626117) (lf 99516339626117)) (node (lf 16443154581) (lf 963886877818667092) (lf 16443154581) (lf 16443154581)) (node (lf 14832804037) (lf 846754799298174990) (lf 14832804037) (lf 14832804037)) (node (lf 141303419117745) (lf 7674728321559367811092) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 6241361947) (lf 15033983072) (lf 6241361947) (lf 6241361947)) (node (lf 68723570860085) (lf 1144052853146370172) (lf 68723570860085) (lf 68723570860085)) (node (lf 68725718605853) (lf 882803945067020336) (lf 68725718605853) (lf 68725718605853)) (node (lf 16846250171) (lf 8117450201319434911804) (lf 16846250171) (lf 16846250171))) (node (node (lf 15369412777) (lf 1116979578335592478) (lf 15369412777) (lf 15369412777)) (node (lf 11806492703664705601592) (lf 9371720695450234617886) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 17248821471) (lf 1062970470351863900) (lf 17248821471) (lf 17248821471)) (lf 116061638510497148659695712))) (node (node (node (lf 900812293645844612) (lf 3391797) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 26941189365801) (lf 954865384912748602) (lf 26941189365801) (lf 26941189365801)) (node (lf 1062970472298815684) (lf 9372063014101892137072) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 139104396091621) (lf 6936768483318561112078) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 14429642899) (lf 3260781) (lf 14429642899) (lf 14429642899)) (node (lf 1564839) (lf 1026938375871692886) (lf 1564839) (lf 1564839)) (node (lf 1108007568553951382) (lf 693635709898276884) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2056371) (lf 7231916395095520575514) (lf 2056371) (lf 2056371))) (node (node (lf 121508719730837) (lf 864774700667502616) (lf 121508719730837) (lf 121508719730837)) (node (lf 95509714816837451367415836) (lf 102266124582956) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 123709890928797) (lf 1153018270221000752) (lf 123709890928797) (lf 123709890928797)) (node (lf 141304224719085) (lf 8707800059272789360708) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 11745419427) (lf 1026913083346157608) (lf 11745419427) (lf 11745419427)) (node (lf 1614019) (lf 9298239969427482083368) (lf 1614019) (lf 1614019)) (node (lf 8634112179769926238370) (lf 8117206978352254140424) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 141303419248833)))) (node (node (node (node (lf 1597575) (lf 3227913) (lf 1597575) (lf 1597575)) (node (lf 3959808045) (lf 1080971124496269356) (lf 3959808045) (lf 3959808045)) (node (lf 1468229558850879494) (lf 9371954890327439704108) (lf 1468229558850879494) (lf 1468229558850879494)) (node (lf 8121016421) (lf 6936768480020026228744) (lf 8121016421) (lf 8121016421))) (node (node (lf 783713206178758790) (lf 3522881) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 132504104607917) (lf 1026927930309902400) (lf 132504104607917) (lf 132504104607917)) (node (lf 132505178579145) (lf 792708304630841352) (lf 132505178579145) (lf 132505178579145)) (node (lf 17114652847) (lf 8707800029585975410702) (lf 17114652847) (lf 17114652847))) (node (node (lf 101715094446217) (lf 3383707) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953526441) (lf 1035953267949748324) (lf 12953526441) (lf 12953526441)) (node (lf 16711753881) (lf 1112518860265586708) (lf 16711753881) (lf 16711753881)) (node (lf 16443547861) (lf 9445669799132769419290) (lf 16443547861) (lf 16443547861))) (node (node (lf 105014032031887) (lf 810733704162213916) (lf 105014032031887) (lf 105014032031887)) (node (lf 9298023808194401697948) (lf 131956428636256) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 69825364418591) (lf 1153024870713393212) (lf 69825364418591) (lf 69825364418591)) (lf 17249067259))) (node (node (node (lf 1122437) (lf 3424531) (lf 1122437) (lf 1122437)) (node (lf 499757) (lf 1116999921649516590) (lf 499757) (lf 499757)) (node (lf 13490495625) (lf 9298239976024551850036) (lf 13490495625) (lf 13490495625)) (node (lf 8121098281) (lf 8707745983091911983112) (lf 8121098281) (lf 8121098281))) (node (node (lf 46730922074131) (lf 3342667) (lf 46730922074131) (lf 46730922074131)) (node (lf 1466515) (lf 1008916280780783688) (lf 1466515) (lf 1466515)) (node (lf 1744981) (lf 1112511162878771208) (lf 1744981) (lf 1744981)) (node (lf 8657969201) (lf 7231916391796985692180) (lf 8657969201) (lf 8657969201))) (node (node (lf 10404369013426501148690) (lf 12080734260) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 855787295844221082) (lf 1144040758518464614) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 16846135515) (lf 990890334647713818) (lf 16846135515) (lf 16846135515)) (node (lf 1153058410315284664) (lf 9445615768031868780592) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 123155906789528) (lf 774706006654812190) (lf 123155906789528) (lf 123155906789528)) (node (lf 17114341567) (lf 9297933718055750565916) (lf 17114341567) (lf 17114341567)) (node (lf 1585320401457348688) (lf 990906275217506384) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 70927023743041))) (node (node (node (lf 747680011046158471) (lf 3440927) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 26941189316623) (lf 1035926879670681652) (lf 26941189316623) (lf 26941189316623)) (node (lf 1794243) (lf 8855473093253559795784) (lf 1794243) (lf 1794243)) (node (lf 62129722712165) (lf 8117234003248553295886) (lf 62129722712165) (lf 62129722712165))) (node (node (lf 7822230220957885309074) (lf 3162463) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 516147) (lf 1026937276360065108) (lf 516147) (lf 516147)) (node (lf 14295802005) (lf 936826793187762190) (lf 14295802005) (lf 14295802005)) (node (lf 1007667) (lf 9445615752638705991700) (lf 1007667) (lf 1007667))) (node (node (lf 51131384569877) (lf 15436636262) (lf 51131384569877) (lf 51131384569877)) (node (lf 35738221977645) (lf 98966515908636) (lf 35738221977645) (lf 35738221977645)) (node (lf 68725718556701) (lf 936845487502917680) (lf 68725718556701) (lf 68725718556701)) (node (lf 70926889607277) (lf 8117504244514963456060) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 1026915284316078212) (lf 1144021518340046878) (lf 1026915284316078212) (lf 1026915284316078212)) (node (lf 106115691421873) (lf 8265042157312772997160) (lf 106115691421873) (lf 106115691421873)) (node (lf 141302345474257) (lf 1062971569863491678) (lf 141302345474257) (lf 141302345474257)) (lf 141304359002337))) (node (node (node (lf 1171595) (lf 3522869) (lf 1171595) (lf 1171595)) (node (lf 62126769446959) (lf 1035930178205564986) (lf 62126769446959) (lf 62126769446959)) (node (lf 5436465167) (lf 135801497608240) (lf 5436465167) (lf 5436465167)) (node (lf 132507057627309) (lf 8191147080333092323342) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 7895918115861830975622) (lf 3482023) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 2023591) (lf 1135024763170685014) (lf 2023591) (lf 2023591)) (node (lf 14430150809) (lf 1112485874916261908) (lf 14430150809) (lf 14430150809)) (node (lf 2007157) (lf 8707655920994969059354) (lf 2007157) (lf 2007157))) (node (node (lf 52228882915351) (lf 954846693215076376) (lf 52228882915351) (lf 52228882915351)) (node (lf 139101174472891) (lf 131952938975276) (lf 139101174472891) (lf 139101174472891)) (node (lf 139103053652125) (lf 882808889044140092) (lf 139103053652125) (lf 139103053652125)) (node (lf 141304224653501) (lf 9445723865418042146884) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 15503515783) (lf 1080956278874701864) (lf 15503515783) (lf 15503515783)) (node (lf 55531042054213) (lf 9297969755648862617644) (lf 55531042054213) (lf 55531042054213)) (node (lf 7315693637) (lf 5682263782215928414216) (lf 7315693637) (lf 7315693637)) (lf 9482770504547611443392))))))
set_option maxRecDepth 524288 in
private def p43768 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x271c1d58973860e0ac41028fc90591212640c888105c9204e07582ed05d21cac040807f021237ac6ff88451032233c7d4858d0306069c4e343038e5a24cc22a8025004200640088a330e7e0ca418e83030a1e140c28c80e108222b5c52a8983157201e44e943038e5a28cc39f881305c60b8418e832906460c0c49988490a26141c56b8a55152e260c579870f019229ec3ea87c106962bec58182c710ee204434d889b12fd21263968a330e7e204c1948323126600640088079109213f454b8af315721f543e08afb16061a543178af890931cb439f831d06521154012802100220384208884914ae2b6c4c289d315792126396873f0652148c18e832305da0ba4040807f1092274452589730f8203a45369031138127460088455004a1044010872d0e7e0c7419480e1064627445498977151e274e064904e93a3004422a802508220084396873f063a0ca407082ed05d2020403f87d50f82274c07489d1139240c457749d38652412c317897a93a303a406489d1209e2b4a4e8c7490f56169c4e389d30c5e1a544e8484980420044070846508aa020403f902d0b0203a45458aeb0192212455689db0f82069c2d38b5690931f342ac8849151d2bae57587cd15252a2e53487cd149528ce0118717002228b638981e09093018c7044815804600643d5869b0d2a13d481a481392660c0c1918329145a205428984fd0a1e2ae454b898314f62bcc03183a706961f543e08afb1606042c42488130d3622744bfca8b146520564998a2d06520c8c18182e905ce020440a897f15ae2a4c2838503156a2b6c03187d50f9a1f045728aeb15de042c3a48849068e204c53b869b113a0e9c1a58a31151709ec1e94a2d863a0ca4191830305d20b9c0408973149629542838503149e295c03187d50f9a1f045308a6914da042c3a48845068e2064523869b0d2a220415983a7145a297c0f4872905c920560108011063a0ca40708323126600643878a8b0e52412c06488150a0e01e48138c94902b0ac41818a97102a29ea57fc8771022211c0834a8b864624cc57f8a8b152e29ec82381e914661a5c34f8afb0f7e2c0a545c93315fe004418e873b0646115401280230a0e10445458a8f0c8218ec5528a9d0bde414e309867b03b52a2e4998aff05d61cb454590518de6186a826c7cd0f82212c3a78b5695ff2bfc0108011063a0ca407082ed05d2020403f904d034e4142545c2e905ce02041a3850312662bfc82580c90e1e0c0c829884b163629f43df9047161e07a434b8a3490970ac43e08a8b102b041c1a5884b058e205443e505385d20b9c008831d0e761cb401187ab09e61bf42f781e0a0970ca419189771316260c2819049930a1f543e0898d0d2a266257fc1eb2092411c8258a7b85d20b9c0408a7b068e1d543a78b030f6a2bfa828c0190022262c57c89d10192141c03c8ac300c640e2826c02100220c7419480e108aa009400c904d13162be4064850700f21044561904f80c610a4702504d83d64124823904b05d20b9c232845d010229ec1a387550ba216a2825c2e905ce020428385030c5e2af453a87c1068e1d54569504986462a5c283862f151d411e38782b106060e9c1a582e51102206443a82c4a08b041c7e3c2e51f8e2112821c7110e7d41061df874920761eaa522ca451452087c545503f929e249c01080111256037406285d1036640e4497503d8042006427a819501fd40ee232845d035e16aa81cc08100fe37ac70581831bfd40de55487d5162540d61008300a06720544254b4f969e406454250318b4e069a7d1c2bb1f4540be15d872f0eaa1bf2816c985132a1f344bb502b9e7a1d8479c5029824201e27d1c7551f45409e031894aa04b090c326866ca047247c46750218bba047480fc173038d407606688a9108723f4421501b8a8205123cac7950dca1e4280cc2bb0e9e0d1219fc2bb067d405e38d8792a02b0ea4809c3db05ca40467e3889898d7312c63587d118d9403e75181611d1540360b984e50b0523be38f86128fd31fa41df87aa9017202c477500b9fd23fb4804c8f5200f24244535005863e086c801c2f707e9400648788849fff2d4c58987c115513ff618f832503893fee15f80f51f493fe603f80a2943317542d849e1943218b44f04ff7810e3fd61448ff3904e245c4374fcf88623f3a7f8c6b51fd13fbe48a8864901f203c4594fed8bfe00d42024feb810e20264148809114e10127f4c5ff0cd53f9e2b28fe590563f8e47e88d89fc3194c7f0802b002a186c30786a3082e1a143a9871b096e1bf27f0c1f903ee1a9a7efc7190df921a640588689fbb194c2344fdb8232036a7ecc6d509513f5e36386530d11219e48b88669fab025c7d7cfaf10cd3f4e24584a69fa3151c2344fcf809a01a2468c4f10dc223447e6c91b120522b648a88ac9f9719343354fc985ca21d47e3c91f11013f1610a80769f87219448a88249f83014c04b4fbf88de1b1c7dec489094d3e9e1e587491f4d3eee22382309f7320947dbc91510613ed608a83009f6724544274fb190a23ebe48b88329f5b23e4470882c9f57122c05144ad88a6116c25244ab895611342564fa9895e13c27d3c72f0b4a1f7c3d54fa58e6207d41804fa3878a0d1a7d0c3c50eaa0d0a7cfc491014d3e761d583da9f373e6c63a863517e53e6e30e862317e90f56182834b07a9) (q (ReplayFast.packedGroup 6 0x2d2c14f8a288d3f042439a82810a4a115423285810b061a7c52b8a7b12aa1f3c49b8a7704aa1e0c52d8a7094f729fc53d8b1b1026071253dc023002228bc38e871903c1295e1c8839914ad1a7e08482810d3d25ce07489728d3f1a7c3dc89548d3f115423285810d3e29ec4aa4a93821640cc4884a7b846e008c00887cf0fa62a4c372874914f62ac2549c237004600445498783152e2a94550c67703bd2a5e11b8023002229ea549c78d0e3a28e611b80230022076a512c63912b10a0608484db09ae13641408a39144a2a2e53f8a8b0f9e1f4c4f48aa51562292e34a8a4a9517042453f89f315322c6c52ac7d1161e1a5452a4a7f8f721eec54c4a25804600441c5838f03b50a060118011144a08dc1408a7b94b6076a53ac7490f190a060408a310afa406453a8a9905021f443dd8b0f16361d24364878c94eb1f3c3dc87d3156227a455287490f1a19dc31c8a9c850302044f98a99135a29f4140834d1d7a053c77a4a2592aa119422a87cf0f8a1ee45178a5b144a05342c38a75126e29de14f896094eb008c0088a5f0e921e340ed8a718046004434181e094bf2d2c5348a28944b297c5124a5b85720c5c16c4a2f94b628ba512ca250afa26c44ce8a698cfa0952512c023002228945a3825514c319ec0f04a5f94be15f4512829f168d297e4d8829f1339296e3e787b90fa62ac45088aa50e9219f43c64a5794221f4c50a4a558c5a2c2a525c62d154128e623284550b0e28c4519838913a128ce4f987c5140928c65178b170f8e2a62517c7c50fa62ab24e8c63f0c5a18e451787c5160e2c3c4e88b0a945f2d1c59589d1167528b626d80e293a317bc4e849db8e5e41024e8c0230022414a4e4c7190cee184c379878a90270f2c4094991936a2994040899106de0d545a74991936a299404080210022264406d80c313833ac40ab8ece93171c743c7489f902e227a4bdc11d01b925de2ee85829203049c039484b8bb2160a409c08100fe03ec8184303862e1c8c15c802300220c0a084c10912c90c0e1c582d909b61e5433b867d03bd0426499872d02120c1c18185130e2a143c527873f14ae0c8c3178a4b14be1f543e08a610d2a29b2181c30702120c0c39689331026295c42587130e7e0c8c5258a8b0faa1f045308a6d0cee1d243c5869f0f19212e1838a5709da00940108465097a1cb4233802314b6212c39f82e70646292c54587d50f82298453687490dfa1a542fb484b8e2229a43e487b314c229b434a862314bd204e1838519149e18bc52f83290c76296a194c72d0e26274c175873e860f1cb438b831d0e7d0426396802300220b040848a2d0e7d0426499830705820c0c395872d0042004417382e906461cec19488130a32144c070810910962a4c54c89770e1e0324075890114e225ec558898b0e921eac2c68fa91033233c40c898d908a041a4c5ca930e1e2a6423284550102160455685591d6e0cc44b9497b8e560ec44b9490181020d1c3a78755155a1ecc558484b89da00940108465097a0ba4173872b12f603ac4258adb0e1e03244c586f3120229f43a7902f162e1ed458d49018e1e1cac480498b81020d1c53e8901874e25ca440c81912021b82425c0eb05d60ba417383070e5613b404087d50f822204828834710962b9434a8aee909703ac395870f0192041c42588450f5620642c688cf1f5122063e080250042119425e830713161bcc4c6870f01922204817904c931b2bac3a48aee91031f3418382b10e1e0324083884b108a1d2440c8b3b151222040f589c0931700940108465097a119c0408023068e1bf42fb87cd00c2262c5448aeb074e1c3c06489729317117422a898d13161e324c6c45d08aa1a7c3c5898b8c0a19dc25484428d3f119422a869e92f700940108465097a119c22a8023205a2614824898c82130c0c2768025004211944098513097a1464194873b06460b9c49983070e5a119c22a802312f6262c084902d130a26363ea87c1131a26643a486fd0bee19dc3c5878d0d3f05d42c1410985d20b9c18382b10e560204075810915b61a7c57587c102162bbc422874910320d1c4408a7713830e9c172410981d60ac43958081095e1c3c0648109108a211c40c8811119e21dc4658fa9058e13241a4834b0b720cfc53e498b8e562a4c54c8977095e1c3c06480eb0212211442388191022233c4658fa90b7213224bdc2eb05821cb4011801113a60782409c32906460bac17482e706061cac39689331026143c4bd80eb131618bc4e08aa113a618ec54e49c180c60bac4e489c113a2274c58587c1167d274e2f7861a93a318ec59787c1160d27263208b330c3617bc31d8b2293830ba417383070562020434a8b0b0f9a042c59d88450e9220641a3888114fe1a6c1d38a3903d20b924c5c307056202045478abd0f9a1f543e08acf158e2b4c3a4834714ea1a5434d83a706962b0c51781eb04f60b9480883d292f725dc4c2897b0faa1f044c689990d2a18bc4c54813860613b400c8011065201e4191893305821cb401080e10a46204c4934983923621da409c01108aa009420882e9060e0ac439580eb10262ad454980630d3e042c422881911020b941d683a707562bbc53b89c90b4a25fe3aa87aa8d3f07ac0f48ae114621a5c34f8ae50f7e2bba409c0eb05da0ba4183872b010201fc38780c9209e2a3c40985d1034e) (ReplayFast.packedGroup 6 0x1f4c4a34999863e0efc15083f492e725cc0318023002206bc1508999036a14ac8028441132b265436c4999835e020480c846508aa160c4ed89bd0f2906be0d78ffe92e7008c008871b12e615f43c787950dda1d244f3899913c927be53b87cf0f722d2a4f3c9e700c52796011801116262d4c3de8995168525ce38d80812032018c4b989e512ca1cbc4f349e580c627947ff89e98e5a279e193873e93cb018c18f89db13bb1cb439f49db863e119422e808116262a1453289b516a60d543de8b4305420fd41de89d70b5e27462cc812f1e11267608e80da92e71c6c4b9878f0f2a1d244de497380c61c6c4b9831f010240644ce87490ee2274453e8b1b0f6e2c3c15083f504aa0eec34fc69f1429274618f87cf0f722d2c15083f504aa0eec522499d8e3625cc04090190f1a26744dec023002226664cc87cf0f7226545a549998046004458d87b713312676031831f077e0fd414a86c9053626744d3c7cf12a925ce0d787490f1a008c008897315321f444cccb0f132b19dc33e81e292e7008c00887cf0fa628bc5528237119f19dc0f1481581aa160a3c8c8ff119d0426364878a80c71e44084806315150c0e0c3820185ca400442f41af94fe2952031c063023a08043c88109138e06d40d7881506fe24ac181897292d329b40658aee86070474232845509fe14242c1830312d1205603182010f22042440a897393b625543dc896c902b018c0da8201023a271c3c8810908ca115427f85830f2a20544aa87cf12c125a604089f313de27944de8a1113cd205601180110cee0782100c79100c604245188a3315722a24190872f077e25a408b81af102a080418082b913a108063c881091572080454442c785620d2416380cb129d25a61df872f0642045c4b4903b0f561bdc100830092d31154012801109fe142420848158e5e119422e86e50dd61eac40a85aa90ff0f145064817902e21fa465c2b1058d1e46031851b021224cc181c64312950a0648d88ca80c70424140879100c625cc18187af12d10c0e1818a0916ae1f1c55889e915de265406281b9137526560dc8aef16ae119422a808100fe16244dd855f1d6e397c2e881b31dd2060c4ee497382121e440318281004200444b98a0916ae1f1c55889e9132925ce084806305021eec3d78aad004200444b98995837203724b9ca050a1a190c5674303932a1ebc4cc4063924e0a044ff81b90f22042439289a700c6271c0d9893f0e0a24cc495896d125e030c1db897280c70a044ff81b90042004406d89a713fe1e441408109004200440dc80dd0a1a0c0c50780631265269e4ff8281003200444d384bf037201cc81f49c785720e2c18b871d05b1269e499828113fe1e4408489a7138e2bbc3db8ae4938f14344e34a138f6e25b2507cad30f6e2b1a4e3c63f1425269e00c801100e606cc0dc85d10042190c4a7850d0606293c4e389a701b6030c81c49ff8f2204244a389fb8f7625b24fbc73113a527a6286864315a51e4614085dd02120a043c889f70ba21d2439787e90f560f141e489fb13d21f444ff49fb93f61c643c58683141e1f444ceca81133a28ea507c63f154927ee31f8639164527de3a4872f0ba21eac17886950bba283c38c8a2513f6187c4fb4a258e322892507ca0f08ce1194012802300421e2c33b85f70dfa12f4280894b126618ec4ac4a0f8a1a252c499862f12b923fe48f890a8f231e4447f499d843e287247fc10911fe26743e387c3154926765a387d1155923fe4b481090f8e28e2431c8ff10c51e463c8893702122674507869b1275284e3218ac6941f0efc506821f1285283604089e185761d541a34791924e1e44140810913c2258431f893293c30e1c1c689330022008406d83bf0e5e00641f385d103661eac03986f704020c04495893f125e03fc06190390a02409a4dfc31707e91e4608483bf0f220c5c1fa829f13391e464ce829f0f2209524cec9690f8625823c8c02300222982140c955146a04243e787b90f220a045388a4114520e3c52f48138cfa1e52140c1090f8a25a43c881090f9e28d4140802300221d244098a1d071e1e543c786830e3a0782409c7910e9228d414081090e6a1a5440985250e361e3c1c789e090271e443a48695146a0a040848813137e267438d878f071e24da4dfc3bf0e5e0ae418b8814933b008400880e1133a1e5433e89e0933b020452b837f071e284c4ce8a0f137e2834508c0cb0ab604bc75b479182121f4c3dc87cf146a0a0439a8a3114222a94558867d0e921e443c583990e36149440981c0946b042451a8a7f1496295655887d31635292e0848a35149627cc52a8a98952f2274486c90f1219292e08487cf0fa62a9451cca4b13d128d61408109152e2ad45448a3906f628d24e6c0eb01d22bcc40989cc9513290458d87af162d29063e287b916ad28d655c8a350f8a2a2434d821f148128d653e821f0d3628d2100c02300321a5434d820095732ae458787c5168d2ae63e187cf162d2ad60848281152e08dc01180110716076a54bc237004600444aa87cf0f8a1ee454b8ab51542281255ac23712aa1f3c3e287b9152e2ad44b487950cee1a543168639163d2ad611b802300222d5c550caa10f292a5e233845516962d1c3ca87490d1229ee38c878e94ef2c3c3db8b1a8d3f087c51a428188ca1154140858302e61a7a538c7cf0f72))) (q (ReplayFast.packedGroup 6 0x112a4f9c3db1185279e01c89e5810e269e24b89a3905e225c464496d877e0fd248ec909103d23fe47f891c9277245c47940198f5a0062497c5290a461f8c493c71513d10cde159812f066d229615983369113247c48e487f8a6a060c09c479d815604e20dbc051010d013e0db892f009e1e740d6892a8f3b06dc497804f01023c040ab85dd1e990f6e48b88a484c3402420241b781023c0403f8e8303063d440be81811aee35cc43f85cb1e9a055c49581b70372249c4a3830f07b6227444c890f123e221448e82e503ce098449d827307921e744b6487f81023c0403f8e8303063d440bd846508aa11744d189a70b5e21fc4a1832f1e6a05c47648037010a20bc4128897122a22fc418888912761a6c2548f4708fe3f02444c0911111276e3c48586911304d4444404f934605ec03f8e831aee02047808d73134e06a40d58947124e0c3c4ed8e2b11ca10fc79f803900a6013a4edc9a70352249c0d58947061e268c0bd807f1d0635dc0408f011ae600c4025804f809e24544e9c8250109013e418884f009e024c2228261027202b480a49cd815602144dec13913773ecc41249b5932a02124d3c92b13470204780846508aa05340a781571d923d3426d8582932b100c028c82f112e22aa027c095013201440279014932302544b4c8b1121220d2444c22b089521e60ba858690ef120c029808910233ee404a45bf824201d20d7c90f10f1042606488ca8047247c44440198032252c03181af0b7e25a440885dd140a119401280210a0212f443b8991053a008c008872f0e921a5408489b5129f1c640f1487792d200940108465035e140425e85bf0bce177401180110db219dc33e88770e5e1d2434a89b503c521de0d785bf00c625a44088a05132120462f38023002206e415085ef138e265200cc1af0bba018c502801912c90b1e0ab8eb2803306bc00c83150622251c0dd8926803310944b485bf035e018c01080190022269c28289bb134606e415080dd138e06cc03a894f127e24bc4958703018603a40838847102221dc1639004937706bc4d38505124d26d6233802500460ae438e8a0d0f1526b61c09018934f018c4b48a05084a149c0d781bb13471094012896900c616fc00884550822268c4d3873103ea274c31b8a9c934725a42df87bb0022115401284250822268c34a89a79392269a4d1c01108aa00942128411139218dc5974969835e179c03185bf140a1c6c2ba850d08ba119c4b489a2934f18ac31b8b1e82131d2408449a392ca256431b894a9323251c4fd896492f707d430d49698cee1e2c36c86ed0e920a5c4f286ac8b7f16fc4b045ef804200444bd45bf835e018c233845d08aa01fc2df85ef0a1e1c6c2ba8969134526161dd898492d31cbc3a483bf0f1e1e2c4c2838f13ce1a222f7c5bf035e17bc39787490ba21fa22f7c0630b7e06bc0dc8021002228142f789c7037603722f7c5dd037217bc233845d00fe06ec4b4899107c2261435449698bce008400881b901c6119c22e87b712d21af435f8ec1052a1aa24d1ca1312c917be4da87b7137516fe2df81af00c6281455487b7156217bc38c8631153917be5028aa90bde18f454745ef8ba21434012802108ca140425e85ee8b7f06bc0318465004a00843e885bf0e5e1d244d3850d0a0212f42e887ab13460bdc2f786e70c3517be397874908ce11543d589a305e21bf42f785dd0e921e3c4de878a934f1cbc4ff874908ce11544d381f50bba26b43c7878b13a626f61298688935b2b2c38c8633164d269e5658627166d268e3a4872f08ce11744f945a38e5e168c3d582f909ed267e57f88ca8b7f1efc3e88063140a2d4a0d7c063035e16fc50289da930b07c414a82728b7f06bc2df806291cb006400888cf824e01d22dfc31f12c216fc34fc72d208516fe4d38964835f06bc4de838b071e008c00888cf035e26f41c58391071e0dfc03182a1063e1a7c1a4846708ca117422a802300221b6424983e1142a086c0f182ff03e207d438c86ad0e921eac3c5858d0a9e160c510851511ca268c52382b10b7d2396159899f127e16fe1858705058a21dc408884711ca16fc4c289cd0186041a4cfc9ad133e16fc1858705058a260c4724a2188ba11542524a1588ba1154508c4410949283e09381c0937b26f434f4a0d8dfa19dc2fb49d78882086a4e8c4cb0df925ce38c86770f151a7e0318a0512c906be4b9830700c625cc15c83190e3a0b642328455035e1d24506878e835f283c4b9806305720c6438e81d305b2020480c846508ba06bc15083f5023a0be417d83bd077616bc34f80d902e6284437a878e8d3f117423285af148a275c4e887b90d3d275e54287b914f927460408a211626275c4da835913a1284627b8524941f018c4b982b906321c740eb81d305b2119c23284550d121e54506c4db141305cc2c1497380c625cc502c72d13ff0c9c82149f38f5627be1e486a692e725944ff806312e6276c18f8023002227bc4f983bf07ea0a6c0f149ff80c625cc4ed831f004600445a189ef077e0fd414d89ff03c5276e4ed8b0f16861f4c55249dba06e276c3e78a9893e7018c233845d13de276c3e7872f13e62a624ffc06308ce11745878b430fa627bc552872f13e70c7c1df83f5052a279e35389e583ea274a4edc7d10fa62c3a174c2f705d2086a4b9c97300c626644b289bd92aa) (q (ReplayFast.packedGroup 6 0x175403f8199014a09c484b832121220284007801b210e1a6c2288547143212940bc84fb023a07144df80e0a12f409c2288864a12b0f4401880871fe60a2a849c0e102f1424603f81990baa11b429d9087095101b60368f7aa11f015401e80728d2701fc349508d8d961e843fe87ff0e221e4c2a285070b512b8622384450ece2b82845c6f30cb6186c35650898eba0dd2843c0a50d3616ba349c0a1014a007c349434385760d0a842c7630ece3a9a841c3f708d610f42085079962e19b2542c0351f9d295623d8a551ec62a140a6847b08f2120c74384811ec206645618e2f00fe09240188ab5010e1d744178897115641e47af815702ba3c1455e8ecca0f311ec23c84831d0e12047b08199158638bc03f8d891b0a172c29d88f50b0a3d5425f905a950b11ec52a8a851ec541760cc85d720f12a1623d847909063a1c2408f6103322b0c717804d049200c40448827122e20742188ae494ab120c240847b20ba3a7474f8a55032239b40aa8a84a1031e9c2d44a8588f6120c2408e9d032239b40bd824715092956241847b20ba29540a6815502b605847368e5d15963a6a52ac48308f6417474f848114aa3a7283fc119037d41f609381c4a0f704740df4a55848e111c52a8a571d35295623c844715a62954750507980fe028402d805d0f42142c2d6873307c92c9e5938d36a0e701fc05282710142016c02e90791b9a37447c483010eca41cc1f88f90a0f301fc050805b00ba1d8c3b38dc11b7a3e2c1f2850b80fe029413880a100b601742eb87a1204e16b42a2850aa0e701fc05282710142016c02e8dcd1ba23e4418085d720c704a40e2505d890211ec82e817b0332063478d823902aa2a162228a84a0bb01fc240847b08f22b0c839814d20c641740aa815b1c2a2b1c7035063a0c605847c35063829a05540ad816120c541760a6807f20ba05540ad8f1b158e3b8a82ec07f20f611e4569907920b941ee0a6815502b63c745638ee4a0f308e483bc76315690c860e181bf06420fd282ec14d02aa056c82e507582c23e22839c479158611ec11c8481088e41cc7228e4720ea295c721507588f22b0c2238ad31c9229563b18a54a0e708e4838c03120df0224836c827122e20748354ae195c219b2835c2071f9d240e48186e0a0d304f40058234a0cf0cbc70a506595f23852831cf19157a3b82830c01d03bd417e00e81da90c323a4430505d9dce2b1c78f505b8856100a82cc5f90cd52d2e3d086cb08a2114c53f8b4b0d4606540fe83e4a0af00e42ff8feaa0ab158c46bc8d71185411e47989171185288625f858891eb11c482348658ba62882036c4471fd217fc47888f5122a242443288a704620014202406b80da0004035505382020712828c46b095121c612b8a44903f0a3c40f890910e109867f485ff04c1411e1fb90470b01413627184d12059412e01c85870b02053425f8995932a022a824c045082d411e27184d12061410e06790419212210281fc0ab0279243648688e6a077213c48a88a291a7243c469503985760d0281bc089105a238447c84471fd1283629d8a0ca06b176c2c3503188d240b632d86590df9409e0cc8a7ea02b13942c55011827a0d5c0674adb81163f0c56d5001a002021a806c1e1059e0c02800c82d11c223e47f44fff847a19b27fbc46d0bc21292774c02908d13b3e08080dc94ff175c53f4eb18f5216ba64ac03f024a085c03e4b5788da2d4e2f08a108d271a4c2344b4f84aa0cfc6014b4b8d962d1e3d086a8968709545dd4b3f8e221e4a59dc47120192cde0a481450b0e0f0c599c74f06812cbe1fd86fc965709741454b27865e2b6c1ba8865122a223a591c5b90ac92c7e27280dc96370c7c1fa4b17888a23c447c891511c2213c41681390006022a56dc44715b52c4e16780e0961f0f940e24b0b9fde23c2583c5eb14411e76222879c96071b2c57fc25516fd2bee47b8375112323f44484af9865e0dd2579c897105d2bbe0aa808895d7135c2c148d7922e235a285c733038a142c09487fb06021bac3c94ae5840e01a2570c8f71fc6159256dc32f04652b5e29d85ae95a714ec3d085c90b5d2b3e38d878c95970204563c0b320352b0e03f8ac2956b00c455a4ac380aa028255ec0b30a8e051255cc031010d2ad62238a4695631ccc39785b2955b12fc4da4aa988a21134552c7330e5e16a254ec085104a209c48a8917109e207409c800700d12a660ba81c6951f053c3ce49cd829e2732545c03100d12a26121808890ab23f442a4a858112209448a884f065e04ea540c199032239ba100c6cd0d5103b609d813d01da08040c44a7f8f4216ba53ec04100f11dbe3b7877b0df929de13986ac948f291c0434a71823a29b626f80dc94cb09341514a578ece295a52fc11d09be02cc02280dc94af092c0b08a558cda3eb404443e587ca0fc41804a4f857e0af40164a4b810a291e7d6866c948b00c41038ff694831cf44004a3b865e2dda439c8e110e528e60cc85aa936b00e44da4a35808a11c427284109467064c0cb8300946300dc0458a2f9f5a19aa514c8e111f116c602384148b5b16c422c85ac8d33116c23185aa8d231a64348846892ff1cbc1e2897e8f571cbc3d54a25808210fc20a40d18572034418d82d894431b2c2544a1580ce20c641889151035284e08e81c6941b172c2c349ff905e193444b89fb917e) (ReplayFast.packedGroup 6 0x2b4a479c7fd167e1ffa428c91710a1236601380e090cb1f247c843418d6a01b6241806d068223cc7448cd91d1a12047458a5508f2111c22282490baa21947478761156a19b46f888f711f223f447088d9105a2c0c2b3808b097e00bc01c90831d092c6e1fb846b08212c0e0a6815702ba39a472c819120fd23ce241806d0682295423c846d09023a2c2e384a51d1a0924479814d02e640dc72c8e85006e10f40458b171be10d060368a55090211e403f8b03029a2cdc7b68d91047a2c6c7b3815702ba3c24768818d016602940a2814304e20d0258dc14d08f211b42f08b0709522c6c768814f1e1206342a08692963711e47fb84250bc211b413a8b7f1c662b0c08c8197038e2c6c8474b7f888e2ad4805875d202a3d625a7c07f0a8e06845a74b0380da295459b848116fe3d9c7b6824904ea111c044882d11c223e4336876116063dba5bfc4811eda092423c8ff7206e3d6421e8b7e983b20745fbc917104d2dfe0448b171c652d2e1fc8468966f295413a84792132095411d8b7e962f209c48b881d12492af62e684a295030fdc023841294333d5c3b08f5c924b00c48354379a0da0212036ca550906120403683791d5224940a68ced201e05540ad846d0bc239c473080810a8202cc59b4925848e12042418447088a249475187670cda23dc47e88d90ace12fc223866d11f223844168ab5011637e4017803921063a52492c46d048e120424184791fee2c1c75583d1206e2a7474a843d1bf10de61bc814d00da2954241847911e605840a6815502b62a047378e5f1247020455e48658baa1b2c43284ab15522d2c84648f38baa11b429d8ff7141a160c432871b09f642043c647d985763e822b8ca9b15661ee4555449f91b223f445443798906295403685d508f239944798ead048a0f4424f81911ce615c41bc87d8909f14ec2c1437982f61114236846b1d4a3a5c01c808b105a20bc41288e1112e245444988dd109e0de42b3879d02720b0425f8e630152047460e457187a209142ea84790eba1d94752846d0a763fdc212904b1d2e2a7421e8dfa893f01b4732848311e63ab41e8824514aa175413a84790ae2127c3ecc4a5153a11046fd449f9d5a175423c844508a211b423585af1d621e547528e970f2e00e4045882d105e238444b8925115623743ec85670e6a12fc2628e63023a071429583f5084a127c7fe84050c722fda2b8cead0baa1d743b28ea508da14ec7fb85710b5523ce732848314aa01b4479817b0322286412385d508f2111c49184a5162e1d745069084943306440bd8a18983b010c0704a19848e175423c84471246129450c8b178cda2ad458b8ded087a40dc7354a19848e1754842853b02e63072491c44708da11ac842866d11f22c5c4708e6b105a00e404548f38baa09d423c88f3037e0c843d48eb11432114428484a491e7120c12385d508f2111c6a190850cda2ad447c88e1105a022c01b80391cea28442238247210a19b447b88fd11b223cc48b89230baa11e4222845108d616bc7498e5b1d321e5c2b3811907a21f6425f8735088214aa73ac479214a37ca732c48314aa01b42ea8479088e1e843658865095611442368aa914fe16a4846817b032213ec0d58b4b178e2f346778ce7199a156412390789a87091c2ea846d0a7605cc0b48c1d888e1114044882d104a20a44708915121223e442788410cda1d743b185811cea399425f80ab006e40422b8c4fb0b0101b652a848104ea11e4036814d0ae23074790818d1a8605547934d43831a2b6c2f0807f1a863eac02a824702aa386483b8f289a87091c0c6814d04ae09bc0aa815b2136350c6a28eb90232423c519831f038d426e0aa8a451c313c860a6807f014a0284138801b0642178456d8143028a0aec1a0c54b068130760a6807f08f22c1c228846d15b606345a7c1450036028256dc15502c23c82563c18d158d15c603f85d5033202940df81c307760c842b884a9094a1f9c84e45718baa11442d785ab0fce1424255406d94aa120484d857100da12047c98275048a2b6c3ca8f990eca2bfe12a8b8295b7120423c85eb0d962c1c255846b1f0200e40458827122e2074220906b1ca106b63a987aa80db091c240857100fe09d423c8adb00aa2b0c051817b032e063412a806d0f2a2bfc34d8b4f0ec630740d68bbe969f111c7ca8f290ece41e257fc255169e2eec61481ab06a2301a036c47900fe01540518257158606340bd84470bd61b2c25484ab08d6109484f806d15c31d9c3364adb848e12042b8847915b642847258aff15c211ac2da90a2a143120485050a588d6428e21d84a4a143091c2238ab514ae1d8c7ca4affa06e38f256dc6cb048e09d457f457180fe11e423685e11fee12a436585711f3209141e88a9d1ca20154561843d014606347c082571e4e00e456d4a9d8062081c0438ff3051d15c623c85e108da12a43658ff7088e091c2b88ac3087a05ec0c68a9d0ec619b484fc8f911c220b458b808b00723c4a54ed0371f0515c612384790bc211b425486cb1fee1094223857102f6063454e8e531c321d8c83c4a9d848e41dc2228a9d1e5115c6123847904ea01fc052869304ae09c434d8255064215c460e8a451ca53076123827507a21d8c6058c31183a0fd43dc832318592a761038031153942762848a18a13711e452a827504aa426411c8b7ea133)))) (q (q (ReplayFast.packedGroup 6 0x1234569484d9142213241fc90f107d20f6487883c901b225c4064895912e2252435c89710d5216644b88589073225c41c4887922e221a006c9170019233647488cc90b723a442d48bd9236240a402c91b100922ee48d8918815f247c057489391c2224a403c909100d22c648488b0910724544414803922a200a45cc91511bd1b8648386e0916f2414370444b9176112a45ac8b90895221e45b844a910b22f42254883916a112a172c88705c920fe44282e49077220c17240af907602ba41ec83f015d201641e80ae801b2014006480d901a0032403c8070019200e401800ca01710dc8054fc189063f0285dc041082528961fb8a2492f71cc44bd45b187ee16c281ec117207926663f389988fd31cbc3f4501b8102406a0a3c081028d050e0408142829302040a4414b8102052a7f6c4371fd93e7e03f8f9e814f01fc053434785760d1a1a2c2bb068905160408144897b0fe425e441187ee104216cc2b905b1186e398861a8bef0fec2fb440f87ee103a20bc3f7082d10561fb841488270fdc20940a580fe0292050c07f01413eae03f8faa89ef1ccc27b4aeb87ee2baa2bfc4910afd28d61fb8a34a173122c56150b78fd62812031c7ad00c542d625f8582937b053c05589bd011542ce180811b059e036a858c3db103942be1218f62a15b150447c4aeb808e11c42718611082d23e62ee8826847314fc11c4841823200f4417c21500e5209e2388aea8e7f00fc03a409f9e5a36246c288271d0e01fc39f8055105e05344078ecd029e3c140c6901b013e004c05b826904ca0c04092821900e520be6c48d8511f2203c766882f1b12361445f480f8232423c10c82111466203c0de482f9ec620bc238804107ee3c14055803700aa0854824824300e617e40458101082e20a425f89091082033247ccf6302e63b34732882f9eaa17fc824473f9ec636246c2873f105e053447c90ab81463b32563c07f158d028e03f85dd2042047426d83ef037e28cc02e82650146429622684590b0523e60a68d891b0a053c78288bf8bba42a2417ce2f009a00c47aa842b214a1774121808b105a20bc470889711f222ac45f8403097e1934225866d0a5a1d742c250a980fe063480d81c3003602dc1f183ef013e429e1328300a14b05a47828243011620bc44b88bf1166107427685dd0c9a112c29685351ec228e62478a388e7f3d8c39f83f30bc642940a681c703860634782814f214d42962f183f3008e428c85281c7213a429e08e8ecca14b05cc84e8ecca14711c4850c3f709ae105a84ec5f9209319341218a308e7f38bc21890490e7d4046247853b0b9628e2581c491114f09b4353473f8e7e011c23883f70bba135c2c1858b082e14fc581473f9c5e05cc02381691e0a11c42ee84d71d9a02ac1fb84170bf23b34018804d00fe3d8c6c48d850c22229c39f8213041a28cc40781c5022e0c0413484910149203e519807f07c60a54180805b013d1cfe39f826d05451cfe1f781b514b61cfc0ed8525039213b4006841d101e2032453c2370c9a28c2413c8a70bc63cb41f98f63104e427c808814d210b049c0e350119cca3d548368f629ccb010423883f709ae10fc20848279c5e209c7324fcd922e4212413c8270bc6135c23883f7029a36246c285830b16150429f853d0ef23c1437e814f1d9a01143048416904f38bc4138e65a1323d52413ce2f006202144138917103a20bc44b88b300a640442188fcc914f39947aa8f2d213a229c84fc4251cc13e8608c8fa0a0f30fbc83b48a79eaa00e47b185ff080a229c484882920f142767b190991c5d426e02181dea13310ac846c24320ad42164139072a10720744198067012a0404840c17b037d39960468f632092399283bc05720ed41e67b190738486021a824c47107ee05342ee84d70b16160c2a0853f1e0a1e340a7871920923b3281bc3e304d60aaa7e6c41d00ce13b408085dd09ae148a732ce651cee3a1c5bf8df11cc23a1c7e690731d093f365bf843f1be139967328fcd206d41de02c83009f433e8406e50379cca40dc7aa9073884a41b601c8085105e225c45585ff08094176121808aa06f3f34808d011087e38ba80ac48d0b554046212805300620214416882f104e238444b891711f222fc459881d083e2a2c23885dd09ae188c326866908961d742968580a01f123429d85cb0b553f3621284991186245c4138a889f43006c0394e659cca3cb457f8b3f1e55399657f8e649e431014804866a9ccb39947aa8eb980723a8e042882f112e22ac73ac5ff1ce310a42024e6596fe2cfc7168e61824e350e10a807a967f109c01c8b3f09312dfe0188b7e9047225c4114b7f80fa2cfe4618b3797ee0212593c42d093101f6217849880f701ec007807c96071c643c64aff87ee11c426b8047082123f623685df095123de3b3856486830134545406d80da11ec1a08f6290cb173c3ff41e585ca1b847e6888283bb079400a81dc8aff01fc02e826f0145142e38c8792847314f437e406d847201b423d84810d6a3e3211cc4790332142c23d857f0f2a41cc11c827515fd15fe23c81990a1601fc05282710472028400f82750a76172c2d7825506421a74234857f170601b4285847b04ea09542e58239068221945bd450b88f201fc0cc80a504ae11ec47b8a7f0a1608e482e90730a8e0f3469b8dbd02b22c9a47bc4790332) (q (ReplayFast.packedGroup 6 0x3a1a04fcf63013e3d7c12190e521ee3b3484b8ad31b0a362455c80891c5e05340ab8f05031e062c05990e721ad43968729096a1d3434486b50979ec6027c7af8ad3048643a455c90f71c5e3b3408c8089029a1ad4796909722170fcc0de50e99ec61934874510987e6071287fc6330c6a01a2874cf63013e3d7c4128ad3110643a484b50eb82ca41fa869c5d10b552b4e87f8e8721d6434c87590ff15a5441e35685ad220b1854881c4ed084544061349038a1ff120c875c09f1ebe3d8c6c28d89048643ac87290f715723b34717803d010e022401c814d02ae3d5478283f70102063c0c580b3216601640e5802ca1cb027c7b190e5104943f6299813aa1f7135437e50e59ebe193487250f987e61b3415550eb9ec6090c04f8f5f1b0a36248758ab91c5e43dc766803d0232021c0448039029a055c7aa8f0507ee0204059907f0286037406d87590a9213a416786fd039a00b483b83b9037943de0ae8037011543d60228416a1e7059486746118c12184437e50f18a8e241a877c4c5081143ae04f8f5f1ec6090c32690eaa1db1e8c08ac11520c543ae4168a2915e619b43b08f6513f643a6296852f120e3d82873c119007a418c03980592167010c85950e5a1ca438c78250e583223d842978882a1c714cc44150af8a6640fa417c03f105d421e1968234a0ff02cc0a2507987c641e2758ce2f079300c4042409f9ec63ac486b9087013e437c843817b013e11147b184851ec2090c0c885cb0a763c1448d8ecd16763d5401c8087013e12147b0853b0b963d8c1218445210e05ec0c88f0512363b3459d8f551d620f24414900720fe3fb47175087a15e3ac604f90871d62437e74390d3833212047b050c988e201142728416a18f09b47fc5087813e3ac4569ce8715a6421a758c483013f177404f8f6321ae3ac4864809f07923d8c1218ab920fe38ba758d0c9013e0f247b18eb121ad42ae32688829d6320947db90c71d0e06347828d851b12090c75890aaa18f05ec86f907f218e3cb283fc6af048641fc6c28d89038e03c408c81251d9a438c83190d2a1c705ec0cd818f1ec23c14870c5351235437e71790dd80960252857c3c91ec642bc2f19096a1b741e403950d984922ae2857d0af21af1ad479650d5821e046c18050c98bba4322869c30104ce0aaa864c09f1ec61ad486450d184da124405250c99ec60f2404f8f2d215f070c83fc3f3212d2c1e0258096813f36146c490af21923a1c04f818d1e0a3ac47668b07157238bc08c908f041e28cc18f9020960f027c8648e87031a3c140cc8f610a6a27fc7b1409f8bba42bc1e4809f1572021c717803720fe3b3204fd0c91d0e027c85783c91ec620b44128af310d212445618e2f160e406c2a0814700360cb47cf82570c9a08ca583c8ad04ea3d8c78290d104ae09c419f8b070c9a08cc09989faa1a33c142488f631f3e01248688f610a6a19344fd50d18a7616ac276841d0856209c7aa50c9a15e0f248648ab9010e38bc017803700723b347aa811909ca11c407280dd082e006c0eb8072a19343240bd809f104a3edc86350c98bba4322867c0b301b943268578d851b1243244198bf7010e00bc01b80391d9a3d54272847116762bac20b90cd8a7a14fc30486fca193027c8648f61219a15047828183218d433685790cf21a242bc04f83c9105a21cc866828b079a283a868c09f166638ba867c087006e00e47668b3b1ea943261e4809f0b9614ec86450cd84ba027a865c0870002025a864c275038612342d783bf0f420c82863c25d01314316326825d0465430e2d787558eaa0f1481c50c1830621fc0038094a17f009c06d50bd8112422e7f08824960f3d8c12a864d176a2ec409ac13511051e762e5853b091a16ba1e4cf630f3a0f2435a816902e63b347968b071e0a2b4c1218eb087931e747b186b51ec605cc766824302d23c141e4908b1e5a0f240a68f6302e63b3401b879d0486022c4128fb31f6e20b443486af02d23c140558d851b1221fc7b0864d217a05ec0cd81ab032a418c15582570462002404d50bda17a3d8a831c21104320c021e4cf2d029a3d8c0b98ecd006e090c0458af302d23c1485f8e871d6219346c28d8913f614b429a8f610b96123c2d780a1014a0f2402d805d06020fbc83150bf829a3d8c0b98ecd006e1e74121808b104a3edc717804b012a05ec0b48f051f6602ac43f8f61217b225c84bc6b11ec92dfe02588251f6e025a3cecb7f0f3a421e52a8f2c96ff05cc76690af02d23c145bf908721173a1c75884911585421e3ce8f2d029a3d8c0b98ecd006e42bc04588251f6e20b4434864d04ba409e04b800904613f867db8fa984ba3f025bfc79d1e5a42bc5bf4eb182f6066448d85351ec12dfe0a681731d9a00dc0458b171c5d2d3e7db8b3380962c9e12e80968f3b05340b98ecd006e42bc04588251f6605a47828275013e1e740bd8ad3160f120c7434ad388f209b40524ac788b23f8253fc491210d26f6376908a923f00e47f5491b806e26f248cc47b16fd245e23d8b2680fb11ec03e469389221a4a48ac2491569243e2448b069213123484b4907891a29fa482c491204d240e2468eb089e31cac27848e98e563ea239bc7250e6d1e6e393879a8f331c9c3cc42c385620b0a162c2b105890b2615882c887ab0e9c1ea48e182ca2b1a46fc2bb166522862478b4e912f) (ReplayFast.packedGroup 6 0x17418048b788e63cb229cc04708a2152c2a48611082d14de29b85390992233445b51cfa36211a28e6d0c90c122bac11c847107ee136c03f848f0b8a11a42c0874b0c2202d48d151cb849e077a8e4c04508e6471e26f8410a38b184485d51c3803a07828ddd02d1fa140a601e9028a37305b486751b5816600f426d812101b946b61e19038a34713cc25e4fb9812a3ee4042519188ea1e0c2738588a12f194c7e8c0811fa13d7e0a48f558786237a796c60f227d3c1630790c89d9b012c0334e879012021219ac5b90ac10796198833503c9362602890ee86f3060c48d40d7a36a3f0204fc379024e0de404f805501ae1cfa04fc379024e027a6a1c01d233d027e7438d431e5a027c8d64d4381ae350c1bc4d8581b61c8c06e409f813e463406bc379024e46447aa91bb1ebe46e41bc91a3084a035c6c28d891e0a3b348478055042e083c5198f9f037a06fc1dd85e907e93c1601c80d7212e05742628403114622a47d98fe30ac616d40df817b031a447478251c18332123c56151bf892215fc5198ac2a3770de409391baa37b14d454751bba3720de48d180d71b0a362402a803f00e60154107821714663e7c0de81bf0776178c1fa51b986f244ec8d150c78922431a8dbc127105d46d641991b397ee021a8d8c657235f195437e51a39d0e468c7969191235b3d548d5c039235309748bf8fc0a34f1d748d2c52d0acd468e1bc809f1b0a36248a851a18156053c43f519f83b6077c30682d8a33b049c2ee81c723370f8c1f79077105d466620f919784ae464e30a86a6a32310fc1bc4e2f84721bf432b846886f30de48c991911c5d46562fc8404a327027c6c28d8921a209b4364857f14660fbc12782a8a3233cb48b8d1711249463e4fb86a692ef12fc4bb4f6180860372758c485160d0de67b08e8706f23ac2536c04514d93ac67af8e2f0862120c02580d7013e194c8c68f5522c23b348c88fc104ba3cb4364918f089a11447585191886200c4419883507b6247445891309d63120c717804b1f82025412b817b0d4e41fc30a8f05083e055c4578bf71d61463e364824f0ca610c4241804b006244fc34585f9080a228c4558fb7115a208c7e0841f0682095c314862d04060a9463183f307de1a7a8c6c4731501462e28b81c6a2ab12148aa5189804e077a540c60f1501426e84d82d89ec33d847435187924a3f8440d518588b223e27b0ce2f0862027c8998f611ea9039620f89691f81037e072801301bd460e55c9181983a2a2a8bfc83322fb2fdc8bdc23b010d45e611b8688a2ef08dc0434f619c5e012c01880d7013e11d42ee91771e5a081c89e825d151612fc40d85831f6e14ec04b84851ec145de2ee809f08ea035c6c28d89227e45ae23a860d0c0e45aa8bac4730c0a182c20582390b1219d423451738a921bf28b8c81d17ee45921bcc37908852d2e3c1877104722d2c37e516f831a43aa8b6c04303be009c06e516b8472161c2c1877113a145a61e088dea2c7458c492516782ae04ea8b2c23b15710de604f860f08e6011c20b8e2f0062428c26f8f5f1d9a057489f83791e5944fe329824f227d458e60e8ab8a2c3057426289b4a143011c8504a71808a29c28aac183012944ce023860f214506a67dc8fc081af44cc8aa8e8701ae36146c484910afe2b0c519817b035206640c68f611e0a14d448d8ecd22bf085c847515d887e01d28add06300e545663be8684a04f20b441288691f6e409a8abc009012d455689980d7029a027c6c28d89217a45447965153898a100a8a8c24f1b0d453e5fb8088a28720940455133a266450c717514d808e183c20b51438062035c0a6808b105224748a189251e59450e127809ea26738bc8a18f5522663cb406b814d20e144de3ed878ea267035c0a68e2f0062022c4149007123a2094456809f226644dc743514b889a116c3445133a26638ba8a4c2570511451e050805b0601451626f8416a28738bc01880d7029a450c8378f2ca287027c239860f008e105c6c28d89226a027c239860f227d4506329913f8d921a2289ec207086e01a48588402a27700fc02a9123842a240206bc0d7224544e624785ae81af035c7438237013e44de86886c904da06ac15451358cae1954892c4cd09ba1bf206bd1251eaa027c11b8d851b12035c6c39122a1b714cc09e4d87807e1b2410a82a7206e0ab41338fb521b5035e04f8653046e08ec79686c9029a3ac44149007123a20947db8e2f009600e404f8d831b0e10dc20289b500d2019c2fc8203040a082434481dd08ea3d7c2628ecd02ca035c78281df0392201c0738107108a21240c08263012544ce0258039090610ac898c41f225f0d0431184049f6b04947da512d915644ae5798084a25310944675127884a1012892c09f0ca611cc11b860f0d121b24891c23b1e59443e02084df221d2cde59b88aea2431c6c3c7503ba076447288fc7a10b5144760558153027103d607a80f90059446e7db8094a2331d74337511784060a2288ac7610d7219c2889c6630acd40ee81d90eea223006c03a4fd1891a3f42887c43f082144362318906a1d31d8435c866ca0a70f3482950e78c9a221a872d0b108094316456841c9fab09747ea90c4a1bf049c03d50d7910623c284bc5330a5e3c144508f609ec741dc0394ad390d627ea04fc09f15a6120c86f4ad39ec62b4c04f848321d2))) (q (q (ReplayFast.packedGroup 6 0x209404352d989121b2c25152d78d76126a408c04b102108063d08200a5ab05ec2d552d382e20fb40e052d182f60712967c15d254a4b367f28562a59714bc23e8886a59320a45fb90071186100c24b84bf0b6a16122c5c053083d16162c284510b154b1e03a807703e23ed2962c24314954b0e24584a4a58305a480d52bf80a6107295ec547032216aa95dc24321c14476299911c912b225446e52b98bd20fb40e352b790b2237295ac4032567127c2b152b1831a0282957c18d21714ab64d1849aa557047c954c2cd01b54a9e3268234a54b00dc0ae8084a547013420e52a193e6100a94fc157253b00e4042529b89223fe2347c30703b51a1e34384530d1d23ae42688eaa53303ac1848107108a211c811898309e21b6c46552978a8e051a0fbc02d149e07dc180474b8e961d3423443b5876a1e6294ac00f003a078a0cbc271032e0292949c427092d4a461fb847108d14a3e23685e109514a363a388a4a5171c24187836302114a2623590ba81a30e5c0685287a50e2f9c5f1861f17c14a1e94386390c5a3162943cc610c463172942c7c706221cdc54bca9707ad4a0e7f6900b200e111c4628498a50311fc24c9239012d49fe329868aa4fb1d243d5527b88de128a591c52f164548560c18535242a025293cc53b091a11a293bc6c909221a9a93ac4470cd549ce91c8fc0a4e316dc24a526f897a46ba682c5db1a0949b602480a0a4d7014c04a52698b06162c296875d24cf220c478866ca3e347c483f52658b0602e428084bca4c706640e2526182e6028a92fc169215149762318688a4b705a42a08582a4b3095c7e0525788c6160a92ac5c9223d43ee27490faa4a7488424b41178252045c180511f891a447a928d11b1035421e4338bf70c9a090c44380870a5a001484381488267219c5fb864d0486221c04480870266001411a524f88963f8c2b0524d82ca064483f524b831a06fa924c1c9001946be34786890e9646ba923c8071051490e2478199014149060cc81c2a47f095c052523d89a21bf291dc3f3055948e641c88c8a44f088404b522190462322402c805107546ce0bd90d099531e842d64c65a442107a131c443008e098a46bc47b24722462131c44304c6489c212809f09be105c46b860f1c69235e23d803109be105c0269135236632a446b8829118a021424b814d18ca047444380dd044a48de054800ca36744d4026803109be02ec48c8917029a230c46088c5115a247420e834100ce082408080eb020e037442280a92046003411288830a5a12cc47c84f10a5e48fa682c77d0b0132a623d8ca884c7489c221842504c634128c7c61d083d341604f8d05226b11ec01892332366235a796c60f0d11396645888c4907b194c364826d092215fc8c7868884c7489c221842504c620f4682ce1f1e5a38d241ec09f0d5e11ec018804d11ae2fdc0428ca9106a20f4462888718ca125a41ecbf7010a08dc3258225044200340548fc1107a428c3448ed302ba3da241ed23d107a490c0a7815d247e150429f853d1a5e34b4308483d88ca0fdc01682bd2476053c0ae883d0a8214fc29e8d2f0c2132a6026891d116248da632c5b5029a14b42a988271e5e3da491f913e91af013440e88af246d098e04f847b046e110c21282631952380c70f8e35194e183c85184171c6212fc89a815d0d121a34369875d1c6e16f424a88d70ad1098e04f847b046e1094018804d1232245c46188c1118a3edc456891d083a107c1a080670c4618b41318887044a08840068b07017a340c6828ebd1cb228e692090c684c713b404f847b046e110c2968263247a428c20b850d0a2631942c785531ece28e47445245891e16aa91ec14d11f248f491f815d2487340c6828ebd1cb2490602e9228a47f183c7b4523d829a23e441e815d24773af48638e58907b3cbc8638e8884c712cc0758fc1012a098c10e859b0262061c006885f056e02f441e5239809a02144128829115a247491bc41f245f18a41a052278886109404f922709be105c2fc8243245d48d6018866b1f5b3eb404352338062245c918c9a3010d48be3598917118624ec7e5522d8a66221a913c09f0d66090c23d9226a45706648685139833244e2914d0d104da28cc1f782130545489e24c88c317ee2ae47019225806e021a911c499229e230a910c6231f9d487e7db886c801300248fd521d8bfe1ad4790521b91463edc9014fd5847a120c7ea521990660f6c201521791463b3a90ac83913f5248e0d0892286871d3c1a1521389be0382908c121211d47de32689fb10b221ac8fb51e9847a47a2907c203054d48364118068a41706940505209803603828fbd1f70271481e2a285430c154816326823d21af435c335520380a6120c04a4ecf806a100c03384bf1d9d48061838524a3ff42ac46a51fd84ba08ba8fdc64d047a08c28fcc64d04613d560a48f55028947de0058230a3eb161c2c1871b0e961bf28f9c80d115610128f8c3c30291454e01d9152a3df18a420f51ed8a961524305c6050c161bf22e2c5c50b0147ae326866ea3d319347f850a78142429c7fc51e786360b628f2c809011509be13782710601478e02a882ea3c314ec8efc5c50b05429e1e390a6a3bb095c7fc51db82da02cc0a451d988d205243ab9038a3af20745fb83c8a3ab021441490071fd9474e29a81389627048c58951d180b6) (ReplayFast.packedGroup 6 0x4d8e58381e900960254018806701d20ecc9b153b1829a05540ad81611e2a3b745658f7c8b431b3c7bb847f0b4236c46da93891dba00dc9529225010a3df411b814d029e056c78a8f5b0a820fa41518257013205ec0de81470782099c7da5389807a04640398049012e025412b817b20f20a8c0de8237029a02228f1cf5b1e2a0b4405992f2a37b118401642658d9e3ddc2d086af1b6236d49c485b5276238fc8e080551f0211f424a88c310a246f47cf826904ca3ed48f151bda3823e040bd81b1031a423c78a91bd1db94ec69df93898d9e3ddc35793cb00624e2424e88c3118a2fdc48e83c927624f0e080804d00cd4ec60a681c724960fa478a81551eb54e263678f7727961abc9c493b11f0211f42dd84991f0a230c1f98bf72786071a9e5d13b1c7d4f26090807aa78f070c025810102f649469288066a7630664931848f053202929c4c0310d9e3ddc357810127123e04921804900ce488497d53898d9e3ddc2d086af1b6236d423e85bb276212647c28f7d11860fcc810812917ee4e2476e9225046e0a8a9e2c5dd1ef94f0e0a683c8a78308fc7ad53bf8d5e1b3c7bb85b51b6236d424e88c317ee00c404382371471418600790609173437c2d0c5a10d9e3dda2d0c5a1042a38fa2d0c2a1052e080c35793bf1d2e11ec21793c10932230c46088c5115a22e448e93870c2a4f0c2da93c5037a05ec0cc818d1f023c5429a88870b42192c3cb84910d594f16217810100d54f0e6d88db5038e070c192820d14654f06357814d12314efe10186af009611fc9dc53bd88fe012c24c93bba44201a29dcc439276f12649108a8aa76b10bc03e922106814ece02a8faaa76316dc2dc8f770dae3e127facff501114ebe3b2837495330fa454c53ad831e06f29d5c50d00f54ea6197815902794e9e05b818b02894e9616881daa74705c41f683a4a7433f94044539f842a0ab2324c60d0c0e1bf2322c735060e192432282030bf207729ced2ad25494e6e2db847d09354976228925ca733010420a430b86160b229cbc38f0f2944c601a88c3118223141ed88ad123a44c2774c0810a960cf4774539581020fe405c8549028a11a40bd847901294e3e241938ea63311bc3c485e102ea1a342c3860d0c0e08e283ec5e720f94c0e2199303263146660298fb7115a466404b48858c9a0904197844b110a2154434813d00164a9a9a8c5cd26a148fe7d98fef027608bc0bd923ea72700d421a8402a72300e4201440f89ae103a9c7c8ad1f6e014c95f8095271b13b496a538b88da1764251538984d2099408b8a33038919ce23a84630ce616229c3c04d083d4e1612e8a44a70711e47fb53818b8e12929bfc249010d4df611c8580a16b053485a4a218eba28822b0c403093e15829bdc5e509554de67e4928aa6ef179c252512b8aca44ac46e537588a2129225ec0b909794dce4dd80849a0b1dfc34342dd8a7611d4682410d81de23a2082c10d05ba04129b8c30b0e6d494e0189252a6df00dc04289a325f54db617e821aa6d743044125369890e13da9b3c23f010d4d9621a804b08fe20944148fb7123a025c04a8069264e03a41d981e926c70c4c822535f8e361c749af536182aa43029afc17326bb047406f5253809611fc9298066a6b724749935359824214aa9abc04d0856019a46cc04311b2078a9aac19f207145de5fb9176934f269c0424ee99dd205229a9c435092d4d4624384a4a69f11c420b534d88fe4d028d6c149235a05129a5c04301c24d2601381e0a68f00f49048072a68b120c95f53438dd61b8c51990b8a68310cc24c533f88fe125a43fc0ab10fd4cf62a090eaa677060c86e533982b60212207c471081d4cde0bb80dea66b1c0c39b53338aea1c6c3c547258e4a0c54074883e98c31aec35b8f3497f718441b2c047082d0d661b2836b06b230d25fccbf9069e0d545fd4be798c22f9c3128be2a623093c93f4c05809649440344c019d3e44d46fd4a2d85720afc5164bff815600dc988813c97670ae4602933317fe0d745d94bf9976a2fe41b08c00a66730141ab8355177d301615d82b9180a2fe41b78bb4a6370aec15c931aa66338d40aa8e1aa65f4cbc6058bff06963012997d32f18020d5c5fd532f86a20d8c5fc532d81e2069a995c03521ca4c9a994c17309ca01140715327886a00d403353258072021a50ac47f0096285404b5323886610e46555321885a10c471c531f82ea4c763c08584a63705d41f68781073d4c1e983847d093143067d98fb7090a430298cc5ff0866101298bc6c524fd4c568588fce9d0f00e474340f781ee00b2989c6b50d823dda988c8551056022a987c46308b21cc439786aca61b012c04946e1902e1b82985c59511d1026e029848301354c2612292fca60f3a54982c47f09314c0e4f98498a5c700ec2014c5da5c63172980c46308a21b143424c618c7e18a463052ff8c4e18f43208bf2a5fb00e40db8402a5f711ec24c52f988c6116497bc7310e5e1a8a97ac04b00d14bce02180daa5e302c406d52ef8d6a2912976c15b136944f601c913ca5d7415c77b52e9a0ae39e2941c43525054b9e7d8887ea5cb3f0467752e3a5c64b94320863317dd4b969718bf50c7631ca971c63d0c8618dc5f652e1a0ee01e262ed2e118ba316c31c8c6298bb18d431f8c5ca5c32f945f3863117c14b7e3608916a5bb004c00780fea5b7)) (q (ReplayFast.packedGroup 6 0x11d413884bf09a6139c97e8237235d09c65408f5d011e028c786849912463dac7b8847502e61abc24b85b50bf200d42c1925d046e09c40434923806a4a7c138c829123a43fa051c08f01463b540b282711d1e248c4708f6f1ed6237e23e85b7092d09c676a80b302ca17e45408f5d1b3a368498286af025a08dc3338f710d0e49747af907e825b00d49b280868147023c5408f5d22c23dac2ee80a31d1e4c14138812d0c6a475a138d2850cce3dc2096c035010e4bf441480c526b5028e2a0816915023d746d18d9f031a42a40a281471e6a006c7cf827111be08ec2c284bf25f9023e5408f5d006a101474388ab029a2bcc411808700d2023c76a814f22c23c347b585dd08f62a047ae91611ed6368c6cf849905063cd48548e8f250a1acc7b8408f95023d7401a84051156208c0348af3010e228c7db8e87029a368c6cf812d1ede11f424b84990b6e0a0c7b58f3501463a3c04780951e1a05ec565412d95023d7401a840511562bcc09694111ed504b65408f5d265600d420281011d0e053445185cb0a764934786808f1d1e06640df408f9f6e11fc5838095026204b40475425886e508e1249056965f0fe4597541f886e507aa10c623270d507e103920d1fd940c69e6881a8ad70fdc268856b206150761218f70a83312647e688c2a41f095c9074a81a832027c5408f71283710bc1219134a83310ec2358a811ee23ef4a0b8f349f7b1b3c7de541780622494a0acc1d26fd504e2978481110544062a580a522024fe2a06c5a50f552a06307940d280e10c4026847300c2451476a803300d2081c1318a80a28b01148a254118792055c786940f8a8e4932a06c431280e027c23d881b115a4e1c30a891d118a194c8998f6b092e01f42db86af1ede12348cc86a71d1e09b43608f34a81715040b488f8a8133edc5934b6b88762daaa03c43b231950162978566a29b11cc8a6427d914622ac8038fb71046231404b806904fa1262a01d153020d500629d814d029e3b542e58583167612fc97e8f5ca7ff02347b793e9272b121404a5285846e012c23a8da31b3e05a49ff8653272a08ec79a9141250a4c429ffc1690a8220cc1ed88f90bba3d742c184bf27214ff68ca86889f7709747dd8b26a41b483445553fb890e12a2355c6b3122d12b602a90b9095a4eca352c6ab08b61a929fcc0b302851a8627a85aa8d3b1a74350846891971c3446540d58e4603548f353f7862a4cd29fac5e709514fce4168086913b145c06d42c381d6041a0d7c89d035e0b0a9f8c70b11954fbe0ba93e0a6e31c149b853ed842a077a452c74511491e6e3a1879aa7d70f5c16253e99d1e060c7b753e787821aa29f2ca292049456e0ca819b22b5204640883c88f3322243cc43d79306226c1eb42339fde3ecc119822f0892002c09e52858ee21922048c7012509023e0478091100608a444153e3884a4bf29f0c7810b0d2c7e0088021163d1d1e3a3879aa3af00c402591d700d14c463649310a7bf10c49c753db8bf23a1a7e3cfc702154f663608498a7af0c7416c53cd89064662983c155065e22460458377112220aa52dc6cf251d036639180d914b54b1e369877f0d15457e1158882a17b119422a884a9fe724740324c958f121a2a4edc17513b52e7611d90bc9423057482449918c9a292a4b6c95712aa00b22dfc3230fca25b2256c3c7258d126e01e85be84cb126c244849b279a38fc6d88db5173a3e042ea82650d3612b425284510b5216bc07d819b024e01ec0f88c95060112b624d93cd088238fa132c49b173a3e042ea93cd1c7e09942288a1084cb126c9e68e3f0882126c9e68e3f173a3e048e08e970baa099479e86af095a049c03d820304762644356892f0b4e41f40df83cd029a0a3c7f980889323014c24186150d2a16a42d784ed02f6264421147a58f4a066c2d74b9d89364f3471f84410bce049c7fb8f7d279a38fc03d849b0d963e142dc8b95260e2e740fa915ea60f18ac3108ba11736478e38989e8a2bf27dc4bd8b9b0dce18dc4f48ba089373ddc23d91e30936172c29d848d22be3a5c35793d889373ddc8af847b23c64f5c9e68e3f0d5e3e049ed882511820224912849b260e053476e85b50b76109408c8f8509b614ac3f58584a7b73ddc8af8e9708f64f5c1328f3d0d5e3edc9ed93dd97ee230c48b53db84ba432a9ecc42d122e4e3c460515fa7ae4f3471f84911b6236d48e091bf15863e04092817b031a3c5429a891b22be3b728f1cf771efa4f5c9e68e3f04ca3cf435791e30b6e3e048e08e97273b097493951e3a79a38fc357849b273a230c76e8bf7023202240a6815702c2478a9ebc26527ab08ec79e5273a4e6245a9e9c24502c202229e8d17d11854ee623f804b040e4ee29e7c7870df94f1629d848727892cce95288251f6e121459940ad815a03a409c5373a6e604f29e6c2651e7a00c48bd8829123a09949e5c9251e794f162e385aea677121499d53bf84ba4eee593921f05114ea637e902d07f649e291fc533065e4ea4005923ea76317a436c53af88c21ab26d9c3d1275d36be026842f277601f245cc7f1038d099613286cf1eee22e421c8e3e9173099421288b88b4314cc9d442658d9e3ddc3578db31b5e099474b847f0932230c46088c517ee3edc48e85a11c7e00c41e4804b277a053404a806702f604049d88f5b07d207049b192a52789) (ReplayFast.packedGroup 6 0x410c6c14c9982c2055c0ae814d084a00e415b82b51932200c40d88a311824e442ad933f1a1e34d465780b300863b3a64cc425009632bc6488c99194a503c65d811d11be230c1ed9391097e4c0e16880dea57f00f408c90f2a55f0adc15990daa513014c923c2b7056a00e4923929c93df27bc351524d807e4fb28fec2b7056a00e42ff842923e5472e0c783e30385471e08c92ab20ee01d28bcc43b15fd440e0258802a19f17740938a98a17311c42728b3b216b14f429f8bfaa153014c4014fc580720adc15892a5098a3f12847c0432749362601c8d89254941b63599302a08702cc168903b82324bca7ecc47f1fb13d96434823b1ec93f160ae8fb5a08620a27b8d391216a4a72464c045238d203623f82b7056a012c21a8035093220344644f6f90d24fca7b5c43d25113d9615982b523f93d7615b82b510053c3602693269c6f11ec21793869b3f11b42ec92c28b8b14ec2e2480f82ce0ce40c78142822b203c03a811500ed203e02c80571f6a418c03d45638322151c0b3814482fb203c7b2856302fa38dc6cf8f5d1dab10f423593508e3f14bc967456382fa38dc0938fc51daa203c7b2817d1c6e3dc47b58f0d1ede14bc6cf8f5d087a4a240208b1b0e3e12fc03a807b00ae27a481d85630b6a14a426684f6a0773dc47b588dd15e64a927e2c80f1eca05f471b8d9f1eba11ac8874f0d901e3d940be8e371b3e3d7421e9289008205340ae81571daa3c3408c80b300f6075c06d4f719b3e41b47ae4f3588523a1a747c5c70951367e4078f6502fa38dc220817d1c6e367c7478055101e3d949218f6f255e3c3429a90b902f6122c01c849b1fee3b547b584c502ba2a3c81d8fb30bfe23547b8856308de16d49614d9f901e3d940be8e370882367a6d1c5571105367e4078f650072367c79a90a926fe423a6cfcd9f02fa38dc01f8fc49b3f014c2418429007205f471b8da31b3e006c007801d219e3cd483c91032396228c45588ad15e645e404551cb885200e40be8e37080a17e42ff821523963dc28bcc14d101e3d9420f861509123ef43678ff708a2114c2558f6b0d4617540ab897f02923c32881c237283a203c7b2817d1c6e1b549cf50cf807245ec854c4290072203c7b28829200e10142ff908f9f7e3dc26c3c615220616aa45fc05121ed203e216817d1c6e203c46188bf1eba361c747805524863dbc46f90a89b0f203c46193050d5e11fc24b88af10661acc7b8865300a63f0495f858b012a095c30a85970d4e12347b748bf901e230c0be8e371b46367c01c88bf219e3a3c982908f010e08dc3598d871ee1433e0be913b1c6d423e01c8829200e10149c88825211e3dac45f85ff22f2093c7b8508f901e230c98286af08fe125c46f85511ede220c2468c618c96466245fc80f11863cd40be8e37117e3a3c02a92431ede11f49ec48bf901e230c3609304901f2fdc8478f6b18c2433c7ae929d101e49ac79a480f829a05f471b8da31b3e203c76a814f117e3c32630d24d1e6a08ec63052858d8249ca630d08f1ed62fdc747924d1e6a49ac7ae847102fa38dc01f922501123b540a68119146a139406e914d01663dc47868c6128024fa2935c03922f549368478f6b07b62fdc8678f5d00721014043823722f1464601e8fa0a2f317e42ff8f7108ea4502867c17d1c6e423c854ce651ed5423e5fb817d1c6e4a9476a811921523d7484788df1ede4704747847f092e16d426f843f144a14ac38989e900f5423e5fb88c1219e3edc9528ed502fa38dc6d18d9f211e45e4747508f8232423c10b91bea2f33ea479a50cf9f6e05f471b92a51daa368c6cf847b22763a3c10a9388a15305f471b8bf7254a3b5401e83db253a4a7c9c8814d1e1a12fc867506d82fa399471b4c6188fe1094630849911823edc9354fe180aa233a7ecc6b309313d7e02b93690a5136867f088c0801323047db88c310ce09740048b2695031164050417d95023d7421b817c924711bc7ec417d811e3d942f3808f1eca12240478f6502fa248c23784a8924705f404786c71ec9239e29d938e84e31b1c254417d811e3d945408f5d006a3dc41388ed511ce05344918da11ed611b40be80430b0a160c29f878d0e321c7406f80e30202009c0f181e1046e080c0438c1d00d536867b888e7029a2a047ae82711daa010c0ab8f0d016604740be80dc9b3b012c8414923811e179c7b248e79ee22a048368f5c907f16142c1853f0f1a1c749ae427195023d747b8808f1eca45847b5846d0bc241b48b08f6b1ee205340a78f0d0a82160c0bec4bf04864bf2051c56d08d1023e5408f5d006a023c46183db080a17e49c984bf17ee021c11b8085029a231448e804d06824c9c1018101018a45b476a408f809a2a047ae80351b3a368404780a31e1a09c4747847f260a125c49185b51ed63d7c7b7853b215220944148fb7123a2c1c04a932700d20ecc0f4817d062620fc47385c0a1531abc2fc8da31b3e0214043814d029e08dc3338ed51ee211d48c8858309a646ba7afc6af0bf22a047ae80350b1a48549ff864b0cbe20cc7b88bf708ea45e4043427181463c340478a811eba00d41388ed5029e4a74414891d15cb11ec87f849884e32a047ae803504e211f47b7819921a23cd48bd8acb905224745724271811e2a047ae85ff15023d7404780a31e1a12644918f6b0d5e17e46d18d9f1ee2))))) (q (q (q (ReplayFast.packedGroup 6 0x26ec16f8d2b11221d943628d4a85bf3f14357818d05be340412281611122491c3ae80492712029c5618257148a324216fc18d007245bc0b2940f01661164228846315861a343ae88911b1e32942db84351ec227ca0c4c7d705c20adc36f82df0dba0acc158865d0072362c1228087105a20944498fb310e234f40aa8137027a0ddc1b8853507a206243b488bb10b921c601c82b5056e362c1228087104a200c024882d11261abc15982b1031a45a468a815b06ee1d749c48ac3014e21c465a5169831a00e415a82b71b1609140438825100601248b7816508b2114423193f9014e45a434652898072353c6b193e919f60584a07928901094e969d293f293e7100c24ec9f309394fce60186af24ee0adc15982b500724fcc6ad8dbb137634d40c69400a7e74fcca08941d19ef26ec7e28cf6a83b0adc15980391a7a34540a78085104a3ecc09e8445167d504693b8cfb031a0adc15982b50072500611d917b105a20944348803045e01249ffc2571f3d33ee67d8fc51ac54fce0b8804305a2078c9f6c027023a4bca9f4cd251376358a7e1c2b3056a00e411d8fc322f54d9e22884630d194a265fb8d691a43230c9cd4c03a4ee4974343875d18064a2469089bb1f8a4bfc4488d0122de34aa448c2b3056200e444852ff9a4a45bc67d4891848a05844485289a4ee0acc15a803908ea1a2432592891bb708ec11f8d4e9a430acc15880391b16358c1228087105a224c1bb815b02aa34548b78d3c98071a1c92e8789180636ec4dd8fc525fd300e343877f24ba49dc6ed89bb1f8a34846a58c031a4934863bf82b102ce06348b7814719f634841c086c326cd376e343877f0f12358c6ed8c038d8608ec15982b117fa0e04601536784762ff2983cfe3164549de36493670fae4fa466b8f6f260e322415b82b5007249dc66f846f0d1217e421b93ec9edf00e4325823f1ede485a93bc7d726ce4c1c64482b7056a00e421a93f324ed3d8625f811d1ec149de343875d0fae4d9c9f48cd705660ac401c914108ea33940b08085105a224c93b53e98d924c1c3eb9367191210dc15b82b500724fa49f9c5f927db1014451804d10054fa69f4846f227d4fa63eb9367260e322421b803919be4fa434385f9080a401c32988c5192a33944dd8fc511be332c663940f19d54fa63eb8cdf05621e243bf8ce519e63f1435e8cc705a22e2a9dcc48f033202929b3c6c926cd4eb600b802b03b54e7e16581dca713113422d868ca6cf0abc3a3514780fe0c047d2805b0162115c0164fa59466451a3a3c26d0922194c3a390c70d520a9c15480a501f20f2c18f8fa4a6731ccc07d8300a65705c486a81bca63f11d43c4817514194c1e89d87d718f20abc8a852278072245c2139226a5ff34d48b78d0ea557049c0de528da826230293bc23f06ed485616881dca3fb08fc98341af86a606ba865c485242929fe03f8a7e97f311fc865435986b22fe28f9c43526550de629a837897ff053c5ff48d78062235a7eac0531fa9468e36093b88f4b175c3d2513580764ce2577c24b15dd2f9e97f8be6a20700f495550ef886244d23a3c26d24ed02be15b80ae8e0b00ec877458b8906162a1d8c3b10e8d0c2e382830aa1e3178c98f50af87624a320cbc491032d41ee2a191a29b870644878415382a642ba06cc38901b1034638e80d0993f116c345480d88de11d46dd47d7a3fa00e415b82b527121f5c11b8251010e203488188248faf47f43eb907b08ea1e24329927f0d1a1abc36385f926cd20366e18c9e8faf4e243eb8039101a17e49cf82b7056a47cc65a480da71247f43eb914108de11d46dd8cb5101a1abc35e86870efe376a9c4d1fd04a647f49c4907b0f1211d493f93ad0bf24e2435786c726cf00e46e193671ab54eb68fe938920f64e963c484750ca61a329cfc65323fa1e2423a82510d921a2a9c4d1fd04a21b2410a935aa3e7012c21b91f2a6cf11fc9b34c7d855e31f4324536788664d769138498992b11d464a535b87d20ab29a6c6c12699426e84d81dca55f41e40e35289810e3f0e7e18234a44f27cc20251fda3fa00e415b82b500a6200c4129366a42f0acc15a823f046947f66e18d4f049e370c6a787d71b1600e48fe51b582da46d28fec6c908ea45042fc82b7056a014c40188a3080a1094213809f0bb212aa8e3c4870baa248a854c433259141ee3eb8dc31ac5410e2a081690b0d3d960b4854112ed3b3e01c82b705623ed494e4a2186ee28840674de784764bf26e1c0391eca20b48bd4d83900e20d264cc5e720f51f5e3eb9288924305940c793f9077207023ebc4290fad22d61f381c68e431c8430947d79932122401c82b7056a014c24191fd1006201c00688a3124220d44578403080a3f0420f855b0abe155412b86150c3a187c45a864b0d4e1ab436386cb0f2e1f5c6f34caf9036485a64ccc9908fe00e415b82b500a6109c401924711462304201855b092d32664dd8fc5193200e415b82b51a1e34d40598ecf029a05846c18563101e370c242852f208632bc0258803100e209441a88b5244e021a821cc87055e00f48e34ecf9f8a343c64c92470092012c24d8cae9377055c94f89bb255d32ee01e849b0232059408a907927593266944842500720adc15a8c9919764e442ad933f1186014c0064cbb856e0ad485488a299334a2464c816102ae05740a68d0f1a6a) (q (ReplayFast.packedGroup 6 0x1bf2767c16b029139c607883009c5f0b3c979480d901a23026edc111016203fa585c5ff0c9a08f458580051e41362e299815911092c2e8f48b0b23f534f601f82171a7935a6168933685bf123c0d082df0295358e11e8fca9a9728a48f445058b6614142d74afb848e1ae43b18afb0cd934f616781da9a5702cc0b592f29a4b15040a34d15a3ea11a2687cd010b061e1c11c4d018b0e161426c823899f715048ed4cf780fe015401f8a4e99e709a405283bd055133ae009918899cb0ae415e81e299bf084c16781dc99af00e40ab8cc719a33f940454ccb80b6482a663c53302ae159265ac72f0e6606642d94ca585a205c46484c9f88862532648c3e90749322622884630d15321e02e90a6990706340a3467388ea1a1c339868c98fb1314959915298f305540ad8dfe97bb14cc2978e188e8f09b49dc81970ca6124436486a90e8e0aa437b83f30f5522fe45f9152834b48c424c411380b6069427a80b1022603fa5bac2511929288623a8e2e93e711d434284630b0126ee2268c9e92ef11ec448c04d2261203623e87d78a6a220a36fc1dd252a0a5c7fc45699052247441288ad090250841a0437784264e7a1b9c5330a5e3c6a15bc5650ad211141ff849684ff0afc15d8148845f10d402181dd03c6080c01392f301c6040425f806b21624e4a09fc7d7056e1b7c66b889119be11bc4bb813f046e0acc15a82b10072021c7b7882d10d2224c11786c706e60ddc1b8875d04f609fc34281d903aa2f721b9c46f029a05840aa8ce519960dcc4064891912225de3eb82b7027e093c6684891827e08dc01c808717ee230c7e1844710e310cc9ec4807884e4bea36fc253027d0ade01c82b5056e04fc11b8087104a200c024882d10d20acc1178257253504fe403813f0fae21c467285e108de49dc66886df19ae091463c82af00723dbc043882d1052224c80383730d1a17e420484bf0c1a181c9be437385660ac43ae877d06e60f446794871900e11bc93b87d7027e334436f8cd7048a0acc158803902c2022c41688931b660ddc679875d0da23dbc3454807a4ee1f5c09f8cd10dbe335c122803919be3dbc043882d1126201c6728475112221c4346868b0bf21abc9134891900e339466882450072337c0438bf7118620a48039041105a224c04081690a822244663940f236a33ac644847d12724e4c9a98469097e16d48524891856e0acc158815b1441201e668824502c226ec7e28ccb198e05945ae46df8fae04fc63c82af0dbe339423a878902ea201c66f85e10b0e118c98c4807827e1f5c36f8ce50f1211d40ba8a0d19d611f401c88072152021a403c13f0fae49dc11d8cd08dbf1f5c09f927719a20ac47e28b75198d0b860b4818d20360b7e00d80a08313085c039413f85be122c09f86c7251d04fe09f82df08de122c93b8977031217e41708c870dbe26ec0b08d2a8dbf362c0aa8d3c85c30adc15782b500720634050801b0092201c9238829029a021c0a28143048a15243ac8c830c91062693b82df091604fc4bb846f0dbe02840c682e10d121a340c4875d1376224469546df827e0adc15a80390092201c41486de92ef353c6b193e902c206349369246827f0b7c237848b056e0acc15a803912ee17843c481751fee16142c38425097e12dc231852d0a8214fc201868d11463ecc4018049014205ec09f8c7c92ef0b7c23789f30bf225dc643ce8718ff1094601c5e7258525de93b82df091625dc60182b118fe2dd6168823b16e931fe67b8c86980727cc2fc82df09160adc15a8039031a028402488031146449c7df49f3a4ee0b7c245897708de01fc15b82b3007227cc170868d0ee6300c234852d18fe33dc69e9373190f34f40a78d1498ff0acc15882d1252a2e1c1a383c11ff1300e15982b112820e044a249f385be0634a0890eb0d8e49724bbc2af18fe4fa467d8167031a02cc050880f001e007402e914721aa0f9c0de485d8f1211bc0b7880d8a8217642c34769816605ac02182d101c50b863258fc285bf49dc01c82df0bf21da41708d5b013e09140438829200e39c2170c76905c20b7a3b4c2df0bf249dc157803910ba356c643860d0c0e25dc4068dbb0f1205d411c87690b1125de64382af13763f1469a8d0f22de22ee2a591728937015424d485d88660b7c2fc885d0dbb00e436e840490bb0b7c2fc92770072217423a878902ea28346b4847d08661e2423a8405200e231424c84970d5e16d464a84630b0d217693b8c7f05be0abc9f48cfb22de152c2a4864885c317e493b8433007210144558af305c11da625f84090dbb01448bd42dfa4ee00e49d282df08ea1b743b4809f048a021c4168869112622ec4708d0f1eca056c7674769a4ee4e9416f86dd08ea00e43b4885d048a021c4168869112622ee438868d0c96485a438c24505660ac43ae877d06ee0dcc0aa83d11a95217693b82b7056a00e469586df105a20944348fb3100601246ed885d05660ad49ff822e90bb0adc159817b033204fc29a8d8e8ed30b7c2a08169274a11d401c86df1052401c2ee8583097e109c20146dfa4ee00e417046dd88ea0adc15980391a9e1b746928155010a20b441288691f6604f422492168dbb04ac0b4854125fe056c4bb8ece85c3376c04342dfa74a49dc16f8d5b013e36ec44889bb1f8a1d7469a8d0f26ce45ba16fd3a518061abc93b92890312) (ReplayFast.packedGroup 6 0x3f6aa83c8331f6e0f6c46084030ab64cfa24ec49d0809154e2a98882a41f228c4558fb71046483a556c157155954162da8496a9c300e4a70820325e9540e98286af241d5406766847f267e025408094698b6a51a2a7fc78908ea1a32907d2f5241e2c1aa7ec5bd10563f8c66354fb84ae080c15254f98f4205f29e4c2152791068e0d18902a9ef0efc35454eb880a100c2fc84bf22d9099e13394eaa87b0afca1e545b849a00e41fe94df242a0534a2d416b82d641faa7ac3eb055953ce15c82bd03b553c699e94ef82f6480a9e4c441279153b62209350a9d709ac18054e991864c12861d0c305bd539e20284030bf212fca72c043049a0b440bb9168a01b017415583bd00863f1400e805b2019538ea1a80e09d1f11b47475435857250d2a70c039242a0b4484785f9004e101497988ab0202208c76654df80860b4490a908f004e073447780e2a03709340b78ceb20355376276842082470b3c0919188a9b70cbc953800b026d53660808d2aa98f109ca6354d782ce06f2a6ac8ad2545534e0b081551e31525e0b29496a9a3193480552638a6a05544424377849a0dda134d3b904d217440cc93a92486017424781171f4a0fbc93154cf91aa2c8a532c3e914c9014687b80510e0953363b08f64a8f751ec33554cb8eba3d96a3d8f64a60f4c1c41554c9890a220aa63c4371c91531618381e0a987093415254c182f64a5aa5fd0a91059005600e801500e952f67f18566a9771bd43c554b9842a46de83091b6a96f12fc3ae94a0a96b41e415554b3842a41844204a138bce284a82fc0430232085482f882ea96317842368586a4a3012c92854af8e5e1a92a56c6cf09124fd2a55ce6d029e3972a54c48914b5529e2de8cc6a94b17e425f8ceb03ba52841c08148a947009c00a80e2a9431774a1c549f82e645b2a4ec7611749526e15c82bb0735526623f930524720262a4bc0b3216552560b98fa0a8f31754a3c54938baa12aaa48c76302b6292aa47c0b326e552362f0928f02e64292a45c15b01155226126809ea90f2ae460e8ecca42b093490a5485897e43caa35c3e928d53fae2fc8feaa9071cb439787fea8cb11fc0d2530da61a08dc15682a90406095ca3254818bfe19341218f20a8ff090c55c547d88524232a3dc0391f5903c607881c6a8cb012c8eb8a8b029a206c0e18fb728c94c3601c8ab9009620944148fb7123a019c034810104064c32078c0f1038551e624381950952071422880f30b5551de36b937aa8eb0934652547388fe41b2a38c7ef038d51be6fb81611be1409e8138086a2af021c416882510d23edc8ab91f8a8db4a8424c501f8232407aa35c24d0559446e0bd911aa61b0714155817b04ae4c32a34c17b038108ce19781550466450aa33cbf707b63dc2a32c17b0125518e22b844f0951274626c89d0a8c315040b78586a8bf00f42564d2b85a234aaa2ec14f0109462601c8405272217e48c4545b811617e44045443865e08ca98ec177263914de29985369ceb00e473a4e2f9c5e510c7a282431c5e510ca208f44a8b317a43fe4d2582d23492a2bc3ed02ce0702a2ac5dd09b61612a29c1730b0951460b485411905513e05884f6a6e7047426d9372a89b0574a25c761149551261c781c0817f02fc0335443a876510a589c04316251f5e24087d6a887510c7178e47288f00e458b917aa88b08ec8705443a88601542488ff904ae50442128b0aa88738bc6e88dcd26f951062ff8429123d50fe1fd81cd005950f615c80e09953173c654543b807250de9bf8d4b9a9620b296ec4f525b938be2198e2ea85f17740df5231824235a290bc243242d38bea179437211a38ba917d23125f538be7148e2f007250ec20288a3115622b4411922f1c6d50ee02690ff0c3a206c4568e36a87305d42c253d1a7a21262a1bc6c1283b00e4a0e5435862e0c02a17d43500721934121942ea86b509c6b794339ae24df602a937ca86304cc461542f8d660982a16c03920d9451e01c9146a85713b430e841aa2ef00e491392fb0bf2230c8bb81dea85308ec5bc542788f6508601c917b134621c2a0ed3d125f5504601f8fe0a803172c29d8902a7ff06646e48dc514654fce2478199014d4c567f6820726294fa6050801b01b60c5c0de4b0f8bd22c3a9ecc32f16c14876326823d24394ea6399872f0b594e962bf819709220ae418b8fa4a73f091c3b38670a71314340e3537d831246fa9b9c17301b94d2e08e930382e24c0a99bc76702b21592632c04d18c925de4bb88de98cb00d4632527188fa49c297fc18d2581062601f812503114ace1dd83f4a5371cb429452898eba1612941c17b267949de2fc81e291a3130c26088d0917b019c034810104064d2a267c4cf117935a626d8d68a4db1db43bc93a8a47f056491f52178d664a0a905c757068947ee2c084fd0ff147d61978151207d22f605a907a84b322f412c51db839a17da717c47b1c5d3ffe3268ffea31312fc9a5517389e6447a57dc3d115f510062fc8400a2d3038c01381e2817f02fc401514788f641b2717c04d226201f2585c6b51615047e08f8e2ea24f0e4c0f050a9945219c2853c8f1000a3fbc8fd4fc585720af40f04fc38c9a504a7b7c5ff12b53d962ff867090cb1e844324f6185720af437586f90c260782088c03d022202c406e483b842e083c180425984b2096c41d44e789ce))) (q (ReplayFast.packedGroup 6 0x5340358d1902b62d948b0908d042a51ac86786cf1f112d968b08237211a00fc10a94f316ca3da46cd919c9a33423410a8d191dca5444367946a9a330534846951116cb08541f48a6528d6095c357949902f64aaa0e5c06b211a398c0498237042a072c74385f9236d072e84691611d4a056c8678e8c812701ac04981ca948319142954093a11a024c5b29519148200e40428bf7118626d425f908d21024c1487886bd1ca92d9601c809316c92da601c8b65810a20944568e8723ae2ab6311858a812708dc846814d01263834a8c815b029e38d470d80e7148352a472340e7a11a330466186010a824e9c64c83e9007217740739007118a4c1435786bd054a290472a40e78a821014a5284028127423404980e72a3e544c0ad94a9013d039e8469511029a00e40ad80e7200e540446283f3260a1af40be40e781ce100a049d08d07d22ab40498b6322c23e242f386cf26192d8e0a6908d00723b942f381c7038604040bd848324a1024e0a6823707d2012c846803916c6053c5b28b690bf2101445188ab1f6e208c7668101017a200c2ee81c102f608740494b698a820fa40258b690bc211b40e381c30b06040428a817b270649425b4c541274e18041f4949b1ba2177464c81dd19d6406c2b1814902f63e341c084852872025425f921896cb52a478e4b63a9523b92556c3e9029a423401c847f2a02100c0738d191a3a2ab477595070ab64cfc92988c5160e247497a40e78096039a556c03907d2540420184bf21e210142fc847f0096423477986bd277a4c1410188c1118a3edc48e80951d9a05ec080901b03823aec2e581831ddd072e84681cb29ba42340358e6322c23a944da85dd097e3a1c2fc83e902ea0ddc87894a10d3e3ab45b18b650fa62da20e5d08d00d6398c8b08ea5007205340ad814f1d1a39cc0e594a91d3d072e6778cf10a824e9c3008c99046e2ab40e54c99842608341804aad8bf2101480388c51bf601342a093a707d233c467791f3020217740e081911d5211f424c86af0d7a0a947568a4184ce1e0452041cb8c0215049d38cf119de08dc1bb8301041a072a300c18f067234920e5c5dd0a824e9c6788cef03ba33ac169880f02920c0419e8381039650e4a3084cb08a61bf430c85f681cf03040628a151d9a545440e40af880a100c2fc84bf22d101ae021823707fa01ac10a94b320be53cc2fc82d71d0e184c0a686ef1f4101ae11b806b045e42345568c9920ea545c01c8085104a3a1c30085fb0bf208dc11780430176423402591d70406082410281df0392200c11f8039010a20a448e8ecd01ce012c9239007104a3ecc4da8d991ed202bca015075a11a41d48418e4d02c238d2841c14d0086423401c804b047e3da40ab811d0bce3c2c879940f097e3db4201848507b6420a83ad075013d32660358aad046e08bc02181732a4211b408e84db1932284c9b990f323360f8c05881a6955b08dc1178043211a00e4840814d155a4cc40ab81611e160474059940f01ba3db425f92a111bd4cc6846823f1ed1420623f908d00723a1c042882917ee247446184990c6a4bd4a8b4aad846e08bc021908d0072047426d91b92662136c0b9811d01be515438e85dd08fe0ff4556949f29d6184ca8086f307e61e32556c20321023012117d08d07fa05c41f4952d29be080c106822f155a284c7238f8923ae055c08e8d2b1e392ab60b883e905a20e6ca4d908d0072539c455882329c2330c72385e103862a641e190d4845f0ff40b8952d05a20fa4846803929b208bc726811d1a56037c5568e1a845f54048ca822ea9b304746b4547188da1504425c4db109532960b893aa80d74234a728ea5046e01ac6fd94b320be17e41688e8702c23a32035d08d29ca3a9411b8ca529ba010c8468cf119de0ff40b883e905a2537c1cd8203041a01ac2fc81e3004e4bcc15483c121a901ae01c84051d0e22ac0ab88231ce653640354ca5a11a539411b94dd02e20fa465282d128e2284c74f547187fa08bc4e4811d28e153968468cf119de05cca7282151f41539684694dd02e642346fd94e523be3a7c11b8ca505a21e041178ead0bf21af4913552d842a537aa72d08d29ca3a7ca6e81732755539635784db211a537491385f929c954ae20284030ce717e425f867296f3049ca4a844100f60a745bc552988f64a4a0fbc1f703f60c02a93c5e7124554963be85e313e5548e11f817caa1f11d43438c892a1e161aa90c23f013d04b668c8ee51a3a04b2a8fd51b22c254760ad8f68aa373b4c0b08eeaaa3338348b08e4caa2f08fc71a5515843a0032a89d08d2a2308fc76955018096228c45590071f6e208c4629500a9bb08fc74654958bce523622084aaa08b27a429548e7890e171c47348d18ca22342583c31300962c1c04a81e9208949be388878ea35f02cc0b28148888f46bc05a926e888b11142239068a3bf136ca46519b8a7605cc8ef5167807205846688536910305c41f481c6908f16f43b282b68a6f1d9459144c988f63192258d4dd0a490cce1288d04850304648cd4181807a5252057c4b1108a211c42480af11020a040c085370666459c264504581d20ecc822546988fe4cfca348094aa1f05349ed484f8b8e213aa86c0b32a17059406d53ab87d2284a937d25d24dd4abe0908d2a9f43046401e8073255e046401e93ab1f415426168908f004e) (q (ReplayFast.packedGroup 6 0x365a037c04700de2d9617982e72a2254ec127821a80df011c037495d829a3f6a4acc2bb05720944a8a4933808e2d94a8b8cef1266322c037c6f905e6183c8a6918d2a7601bc289861b236e25944ae861f12b124ce21c806119a60fdc17982e7057a0afca9f821b040e24cca5c9182aa2f011ca969516a32711ec917841f0d5e464aa9fc2372a2154f6360922eaa770af415c860f03c154b615e92c905e60b9c15c860f2a59545e02392c91982545ca98c23721dd545e17982e7057a54c25b2c047057a0ae4a9d913b2a2e3304877823703b6080c9da86af0d7a37a41368b64aa77011ca8b8ceea94f0aec15c825107d254dc1ce839b19ce1d743bf816719ea529c66655398322052aa9bc2bb05721e240ba83a2a31f0aec15f918eaa6b06340a1552f8b6e1c7aa6ec27505e60b9c15e82b9046e011ca9752c980fe53725fcc8c311822fdc7db8bf8a43f00e47438087029a4b22143d21f050d54ce23d8fa91f6e23044385531857254be10d81da97271b041038dae971f0aec15c8b89171e0d5c5c9552d843607829cec6c12739547e2248566aa3b184c0f1551b91861aaaa8cc42700d5536e15d82bf1a8e536c6ef5517849e5442a8ac77f0739544e1278f06aa230af415c860f03c5540e018847f104a20a45fb8fb7123a230ca814f07842a3c1aa7ac7a10b9e1ff2909c2b9057e484aa72c26d0922194c36486a6934f00dc4d354e189b6535a16fc54705bd537602a91b6a9b7151c0a554d7807a0484a1e54b9809200b2a59c2431add52962a0827ea93f3ecc2d051198bf244642c04ecf81660cf4767549b81721842844c3cd2111526605a80e2a8b711642c454038c1e11cc8a253cf80620b44021804d0682019c1018101217f42fc8475271a596230c93853838cae0d1a9a3c5af09f216ca851c047214536666cc8828a66300c40338c1d244949162a381a124893c3646188c517ee0f6c48e83c927260314786530d817241ea968c77d13e54ab623a8b70a55717e44f952a1800a47e2923c5f9219148660599086a3e753cc1278f609fc3010421f8fe0a36f0fdc0208a4ea31f06340508459029546260bd90e0a2d3010421f8114a1c71104256508383ae0e92840c041087a12b283ac42d26dd417e37a878ca0370904a6d4fa19a3e346c1804ccb891e332a783c03f29e5366680384089a3b053c7834d198882517a678c4411b3d33aea8d815d2a3931e60c694d698c714f427b4c61824e17a48844c018e6614924e0c9c102aa058475b4bbd8a7e1922339c03917ee0f6c0428405080605343394b7984a22de25dbc14b028a059c81c4b798da653d25b8c78928c12d8e3ba93ce86ff0dfc0a44a09a55a021a423c17105a20e6a41fc4d3016a0372057c2d1015d20be5f38c6318be18b45f2437188ea2822117cc791c22053c70140af808602ba09bc1710f125152035c06b01ce2de4091400b826e04ec00584490469048e073812300d642341b8882f045e3e2445f8ee4905f01ac09180e70072021c4149007080a17e44128fb7211a049c2ee803f042a20bc7e2822f1ba241e4968920286e300e40438829200e101441288ad25fa12fc08c8215268e162c30f861d0c462dcc5b886cd060d039e09180e700d6211c8468039010e20a448e9007080a0dc4a54951925ea188c01c8087104a22b42c54371907e010c01c8087104a3ecc416886925fa12fc84683711c6a39340b0811d21e6386c8608e51090e0cbc22286cf18c2438a1b8c039010e20a48038405123a20944568370955b2ab40aa81611e452ab678581571ed120fe23692fd097e477c0b985e10dae20fa423c06b0246423401c80871052401c202891d104a22b41178e4706e32ab497a422f8072021c4149007080a20944569465025b18742c5412380d642340968123045e3a9445f93c91cc508bea548123825a42340738e8d00d600e474f8087105220ac5fb90071fc6230c2028215045e3a9445f81611cc60484091918905ae33c467788df108e3aa4756848d099e1b343d0902d0d5209ac1339077032a13d46ed422f825a00e4846806b01ce3a340438829200e101410a8403097e20944568e9f0302398c0ad8127105e01249b7847b231d04b6846806b025a398c45f8d191d49072e64c8cea825b42340738e8d00d600e4021812d1a323a940b0808b105a209441488931f66401c20184bf0bce04748798e730b420cbc05490fd01c205ec16081c5079a0dc2096d08d00d63002073c06b01ce0854a2d8d1d039600e410a946b0d5e51948468ee5117e433c7c440e79a3a01ac8468039025a039c45f8e4d290e2da406292fc81cf01ac68e80e7194a124c1f4908d1c1a2d8c5b4412d80d63474a5480e7849a423401c8087045e20a448e9007080a04b407388bf2a323e2402590ff28c9039e84692fd049a00e40438829200e10142fc8377097e0fa40ba90f10bba528434f80e716d22edc5dc8bbd0fa63952073c175211a0934117812d25fa00e40a780c5290e391c0738e1a825b04b47064d1da11a01ac68e821528b6398c45f90cf1d493476846806b1802346475288bf194a398a68cd08d00d652a46004a1382e2284a0e5c4411cc1024e23688e70b8e20944518f7080d7024c0358e870bf2072a5b2c3f30551072e11b94b880d7072c049806b211a053468c916102b62d9468e809f29523da268ec0930396) (ReplayFast.packedGroup 6 0x1ba5c3c06f0c9a11fc15f930514ae230c5fb8b8d02662e1c69f4c3780de51f415c82bf19b6193467a86b715a633643b18c3702b60584664932919cd30de037902511f62bcc435824314960f24002803719164a9c664832f01da3332569c06f0cba1bdc37582bb05720fa40d7824d02ea1e2c1ce435980de51f415e82b907e61b341ac8cdb0c9a011c3598ad3199a30dc66c81af049a05340b881e3213a332261bc24305760ae41978155188230dc1b18c7ba04a292c47880051fde4a9a569c06f0d6619342778a8f19ce49c467641358c9a001409a92a692b311fc09988330c9a090c8398089000a000404a812f02622b4c953435988fe01bca3e8359118623045fb895902662e1e277806f05720afc69893290486489467c495992762fdc03782bf12b22e1c5c6cbf708fe090c044814d210d2e1e23f806f1a7e090c32686b30112368c336495988fe04cc03743599fb201ba15bc173023a0ada157c851027103b601e80ec84472b4c11a412d85760afc0c68165028503b615c82bf0232542a037c42d025a088c03782bb057203b411b823b047e355c6be9513170e0fa45c68cab1b520e744ac814d02ce00c43ae8db7010a53f469840ed825a088c03780ed006e43bc65595132a7a355a076cc85055e3424021865318f6021c416882510522fdc4348fb71f6624744618359195632046d488df1b5a2a3c69881570a6632dc0b88d7d0b420cbc1198007088a43f4033918306260ecc0f48b0701d932de15c82bf1339320615f937286b30ae415f811906b205cc9794c7b85720afc001803119560464979814d02e205cc0b280891afa36a4698949f10490d660438bf7118636a446f8dad091a20948e08cdb08fe51943579198856f136c06f412d844604b401c8359056e10cc6409161196e340c04382af057a0ae4a89824f03c6010c6498c7b26ca3322681c2bd057208dc0f18043047e340a65bc223025a329e12787469903088c0968359056e32046538d8c99033204111812d06b208fc15b8433196e00e437582e7057a021c414891d194e093c84d874704064bd46734cb7996e329e23a913e9903088ca89812c856f10cc01c8b8d029a02145fb88c310563f8c0b8825105760ae41f4839d0eba2e1c4ac82b71bba1af49828747294d0ade01c80851052401c2028bf7118620ac7f19161056e16f4691435980de088c09685f906b20534743951326450d66111812d049e088c0968b8d00de0d641f985f90072544c99184051156401c57988c5010e08fc653808f0d7a4c146404359844604b45c685f900de00e415d82b92a264c8c2028e8706b2329ca808c818e8e33625c6c2bb05720fa4128839a970f0944a9b4a8f8a8e0aec15f95388c2f12345a3412d8c2e1b0415d8223025a185c35782b9194210d401a8c810d7a35d42f48b8d170e2a3c67e92fd22c212fc9688d6499030bcc173821a951f0af415c8237047e078c6a880432a6e2a3a5c6c5f9080a22ac5798087046e08fc6a8877f07da0e725a7c7892871185e0968b4f0c2d2e1e15e82b9008607825a7c2f305ce086c21982bd008645da30bc12d0446185c2198b8719fa2d3c8b08cd31aca519411b823f2a6e35425c3c43328392d3e21982bb19fa45846b294511a4e053c83a46fb84a654da30bc0350076324a096c03f025913be0b494a48663194c23a9278825b04b403086f905e60abc37d82f505760ae4a138c8119a6015467b91c10866463c4a284f71ad62504480894d0c36349c198895300e2257c27789290c2e0c247e3412d85720afc096811901b650f40a684bf086626d2096c223025a11fc15e82b904a654dc0f185f9086600e42029007118a21c4547ccfd22c23592096c433007204b467e81a9847654f2096c12d151e06a489a4a8fa50a3542096c03b025a056c12e8d50825b3a1c042882517ee22b4461812d2609088e249806f1b62088c66089332a3201bc6d88493044633044998cef08fe35bc12e8a8f17f221c2547c23b1add24ce89d8e2e844701bc6d88061086a24cc073822308fa48ac6ef422380de36c44998061086a039c111814d253a2fdc46188251f664d4c5a78b8702f606640d58ddf0a6a16dc5478dd72042346a5c3c06f1b6224cc030843521a2039a5a7c2bf1a8e063497f94db0b6e375a499c4931ade38bc5c38cef104a11fc5a7422380de36c421a806105760afc07382232a6a351a111c2bb035e365c0aa93d8835f0aec15c83e9049a0e6a037c93308fe01bc0d78d6f04ba088c660804b012e20cc5fb8b87a2ca35ba111c06f170e088c68d4b899f6e4b925c3c93300de06bc6b7825d011a4b9401b917e835f01bc499808d008e0fdc17982bd05ea0ae415f81af127e00b402f8d831a8e2e1c5af94a51bae05747ed8d1a970f0ae415d8b870dee1bac0b381691b2e375c3c98b8d06a21d945c483f31bd1360e03782b9057606bc5c382f305ea24cc046804707ee0af415f893f005a017c8db8f06835f24cc046804707ee0bcc15e82f5057e06bc016805f1e0e09340378d971e0e08dc499805308fe0bcc17882e705ea088c7d0922502b6209410a8fb7012e095c83a90f90d7a37a2111c0470232484a0d7c93300de014c13a808d057602044a18d47065e0cc46cb83e9128e0c141e994b9126e087c0d7822325ca00dc0558d82a97301bc15d89430102351c8dbc32f049a)))) (q (q (ReplayFast.packedGroup 6 0x10ec7ad84411c6a00d4212806b1e66249440e8bf71f754a4e21b806a9d1b10dc8b04e8b81ce027c2f3929308da3da42358f5b08a211347468e8b107a10a42558b950b721b2c0be4e8b81ce027c2f38e8aa3ef209494e4e8b9ed210a48b0938f1d1620948fb929d1eb547de073809f213a2bfc8fb529381ce027c2f38489094947de76992a51ed14726214806aa33312fc89e4f31809644f2675cc5317ee230c21c88de8d33151c0d0890681cf33ac7988f69085a235c71a80e71eb63f84746843f0d3202247308d948d33014c23d882517ee3edc45688c3012a107424b849911be05ec27685b50d5e20f4246869923313cc66758f311c6a235e21788d69e63039c7328f5a99d7039c7ad8f311c6a39946758aac950301540c68a8122dd42b62a0804509ca4cf459d81b121e53cc6018806101ce3d6c2498ceb1e162ab40a784711da628d45c9826299d705348568ceb0247011408e84df21e5039e0918e35086a124c79880e71b36365c8c9c57f21de08dc9145131a2624a4a7ddcd95010d3db60bd92c08247124c499843302463ccc01c8e8d0d823654a324f678b2e20f27acc0530f421234072c6a90d46095c30a80e49e633ccc04f8e2f1d1a4d34025847f281223024e6c42f090214d4a2e89cd104a165ca6a4f09830647da768c4910afe065c7d24201891a0802745ced3281e2ab26cac24304763cca6c8c001000a3eea52fd40f1e0520f652f8f591e123db4239883d00824ddc04f8d951b2210fc20984110c0a449474586af0d821af4798817d0ed61e7c1f994589d173a2c7b38f091eda297c7ac883d087e4724768815d26ee41d404f4f09a6ee027c35993dd1d163d9c52f8f59107a4a9476884df048602240ab92bf1e113a2e41e8a5f1cca3d6252fc83d1b2a364452f937d1d15297ea819377013e10cc41e930511862fdc94e814d14be4ddc04f84332a064c1446183db007210142fc847f20da3db4a32823708ea45048c95503a6ee027c41e86c11e6244ec74586bd02fa1acc7b68433007253f4043929d046e053467c8a5f9ece458494f8ed114be3c22a7ec825105222b4803858b0c3a1012a6dc039084e48baa5cc7a30ff9529e093915ca44318a471b519384763cc27ecc6d31c671df4644903486070ecc18981e902060c0a6c7c49924423b3241ece33107a00c48c98e8b1b1e3db49bb809f0486021c5fb88c31b2710e47ec4d8f80964ddc04f847f08a2363c6c9847508e63d9c7ac8031086a4584768936507924a7c0a68f0920fe05eca838094a3274ddc04f919308e63d6421a94a71e624ddca0e809ea94f00c4a5c94a5846e1d1a8c9c453089a4ddc04f8f6d0062529479890c704da090c0248087104a10bc4569192a94b4ddc04f946980624dfc35d920f97ee230c03e5195806210bc0d2483d907a3d64a529469116e3cc241ece3328d23cc4a5294db046e529c9bb809f006a20f4745847f0d9245049079194907b08dc41e54dba94a51a47199377013e10e49bb809f0062021c79894db1d16093ca8154db806252e69bb809f010e20944568653218e09b42488049232552969bb809f1eda1acca528f6ca94f4ddc21c809ea94b38cc9bb809f08724ddc04f8e330062527e121922ea8d34ddc04f8e33283b00c45c953d993de09ca9bbd3d904764f649bb91631c654ddea34941d09123db49bb93d90492109421e90571eb151462209450a5b3179496c54698d8e5252a28c6d10bca49eaa0ed3d908d611bc7ac943b1ed9505621593cca7b34f6479853e18c52162a84ec04521394f6624485e712463db4a3e8f5922af11ac8ab5395840e505497a538da81220929c0c0310486521a996c48b05c14c5e27b90b70a514c1e23d88918856224252fc47f281e046495f84bf260e297c7ac929300a64a1421393410b7a228c97e817d1f6e3f04a34827907e63cc2983d2bf097e503c46183db14be3d64942c42727214576020915ca223004c8885271898a057496690f6a4db04640b881bc9fcf05747f390f6a427484c7c286bf1e79484e35a86b11e7d47ee4b4934481371144226809b271a4d128e1cef71e76060c73c5127a24e077a8dbc3c72659463e0ae90f70ec24c1a8bfc3bb078e0712896c3c726710a5614a831f2565366601c8d99011541f601c912d08110a5e093844100f6179c255829703e241f4a088272a0fb0eec1e3907c850f09741438b26a13b10ec84e515788764dda87ec183223a3ec4901509d89be2c6a767c54b1d9d273601b89cca06b1df481a40bf806602fa84dcc890b0d421e13690f8a0d3092412e91569fb700e42998fdaa09b13948cd4fdb910620946764fc7890e4e027dec5c90a76447c3d084f324da47ea7d0c43b1f793c1e8268d829bd31dfc98b4c6d8ba64b62629c157079117d6018808a83f307e42fa861a989713940c042c9861203241644c499896314c62487bf18d9314e3de87d518a5312e3e887cf0f6e312a6ebc04305a2078a6d1d29d19da3d5a6c6c6550bed21c6026847b086a44c44384d8387ee11c493c4d1b807e470c03c4d038c1e011c0ef4cf988ea1df498b4ced82ae0212666c155048a022a642c5db27c1320624584a8986f012c9ca486b88a24fd242cc85910d641a25c3c42d06b12b4e3268a568b6312fc2d8435986b230dc6208ad300de51f498288c308fe01bc15f8b87171a04cc6964c418d66) (q (ReplayFast.packedGroup 6 0x314c1e48ab909323d340aa86611b9a05f43c48f52859b013c764910f1cca11cc7a68f530d664e6a116c22d1c5610bc240845b1e7e0b3424c8497081a3d7a166c04f1d92047402284df21e63c0421788c311822fdc45683c918a64a8c0a681551e9a13b406f817d0bba149416a82cd13b9116e1168e2b009a10bc24984811c5e44c4206c22d1c5600c40278ec90b6e3d3415b88e11b9a04dc1608f010eba47f40be422d9aea35e49be404f809e3cfc4108fbb009e3cfc4108041087e3f847418fb11e8e4a944128c151ea217441168c19082508b61168f01182a3d440c88821009e3cfc21f80411aea35e47b4840d0be2116c3a89124881b013c79f8f69081a08b47808c151ea20fdc7e84f69904230547a885d1009e3cfc7f08e831f623d1c9528825087e01042088c19885a306260ac821009e3cfc7d88f47254a2fdc461843f008254bc7b4939a845b20840278f3f087e08b460a8f46845b20840278f3f1fc23a0c01b847b254a2094029822c9f6310f460acc151ed52c6e8d08fb1267520864108f4d009e3cfc8028afe904338ac0278f3f104211ac80285e725863a0c9528825163614b42978f51090e4f7a58dd0051042013c79f900d097e011c58d500da00a20842f38e2b009e3cfc23592c31d06012c95288250906220c32580331f6e08b47808095115a0fdc9678431083a165c7e88f50845b3ecc29980ab045920867158f4708f610bc4108f510b6e05744d348219c5601347a3842f08f640342e890111d064914276815d10420f22808cf47201a151c2e88e2b085e05741e48825091a4e3a806cf011e8e11ec715804d015614cc0198c53104a3ecc116c803110608b40a950059c56013c79f90051e8e235c0ae814f1e9a502c7805005809e10ec79f4fc788d610ec9a84fbb9cca3d327b4c4bf082211cc7afc6b31ea5360e8168d8297af4e3c251c46327990dfe24384a2809f0dfc715804f1d0613e47a68bd71e02053c94e882521823d4429d842b012630e47a34bd786fe38ac0278e8309f23d3401d816917ae12fc2ee925b08ea11b47a98f47086a11fc7e68d9c97af13e47a6816906fe38ac0278e83007617745eb8f47086a4b8c23f83db1b392f5e27c8f4d06fe38ac0b48541296210dc4da92fd02b605f43c48bd697ab019ca33881c889702ac01d814f203a4e42027c37f1c5613e47a685dd009e11b4245928f04e22f52027c4911e8e0dfc71584f91e9a112c7a8847d1c5e10d401d8d75009e35e47af8f01029e27344d34f5f88ea17742a092ff24b600a405c84d9239d112e71784751e8e10d42ee853b202213b4a33804d08f622bc20e437f89f23d342258f0102d20dfc741818d19e3049ca17437f86fe3d1c21984f91e9a0dfc7a3844b1e0200ec2ee94731ea611d4956925b02fa12fc9764c3988fe00ec43fc08510a753f459f444b86fe3d1c01d814f08963a0c0428bf71186109ca7e930488970dfc7a3843323823d4429a837f1e8e11f427c8f4d1c5e02ac0a7803b10fe05ec8e990e110a6215411b90070896101432585f929fe548a43fc0550bba049c7cf81c5037e0eec0ba818907e90dfe27c8f4d06fe3d442438b5686ff0dfc61c8fb30b1a13e47a68cf11d063d7c43f8f009ebf13e47a685d9088211b42a08169024e496c2558587274e01ec265931686ff13e47a6846d029a056c0a785e102fa3c04a3085410882049c0e3911106fd30e627c8f4d114630e40ad814f0bc205f478092ad1eb530e6451882509f23d3401d808b046e08fc0be817518723d6e73a8f5298731e24214952a986b3d4c60fc46f04e113e6214916088b7116c22984630b6616bc27c841098331144226938e982b010458d84cd0bce049c8ab807b22ba478c7af4bd597aa2f5e1218f5297ab1abca688f5287bb1a6c2d643d983e244b21b6c729061a07ac809431985720c6418042db87ba0b6c1ec435b86da0d6c61a4bd397a630545ea859f183d2f4e60c8bd30b2a2f5a60cc5970b3230621afc34d06ce0d7c61c4f3388e24132785c23f1b293b4e23a903496cb011c5b24e8f806e5172138c48904e11c3e05991f085931c3c1644e8b88da3f1a71ad2c921011b4e2438e8e86671b4c1994ddb833650026e6c17328a9368e02b8dda996b123c65a4d9b80de3732563c473158d15ce24691068ad715cc2b54d97810247620f2c2b303c90a361fb91748273094c98c40e781ce027c09c8f330d9e039c04f8d9708763d6c74581391e6644ec245928f1ed238d4212828d1b36431c13680a522c2368c7698829123a401c5428405040617e48064da381ce027c6cb843b1eb63a2c94e818d1559365e073809f1d1604e47998d9f1ed244ec71a8d970bce09a49619477107a11ac0be85b91eb610dc5ca4821a18a209214bc75108d104e674580e7013e04e471a8297276504e6073809f0bce0a3409c440788d64b0a146c0e7013e00d40198f5b213a3b4a09cc2071f9e206c456881d07b621445fb8431009a018413a828d107a120420f92a309da039c04f8e8b0916366c6cb81970afe3e9408b813907e2101a09cce8b01ce027c0e381c5029a05ec0c68f0b0a6a04e40558ed3213a40846d1440781ce027c19190050a5214945b9843b097e187c2038f5a851b208443982071d16039c04f8d9b1b2e06649dc8197121215fc12b811702fa071435f83cd05193a2e073809f1d16) (ReplayFast.packedGroup 6 0x53e42d64fcb8cb611a2430c54705cb10a49c7422b8ec22c8a081c431254a20947db92031f820ecc2418829123a22b47d9815d009600c48eb8ecd083a07a40808313020613b4172852310c212fc7e5883d030e121c299903f045642027e5c52f0b2e4b3a632c6b31f95098e1318f2e89631144258449b9e5600e4a0785cb093641b407342639cca124c51a847104c526b62ee89ad1d7a46d424d4c398b6a26b40738c331e5e0574359936e986726b4073847b006e39948368f2a944310bc4d349ad88f626b4795842d14423cbc0ae89a726de16dc2de86af1fc220f40be8e770ca63d62510c9ad1cca3caa4d6cd551aa2109c8b08f2f08ea26b40a6814f1dea15042c394671da61e0c3b888c302fa2cbca9485bb212e20f24d6c42722c23cbc23d8c39134e2cfc4da8e871cee1abc25f85f923824b44632883c8937307c04f8427183e027c77a849b097e26d40ab904c8937046401e8ef5007226b47978ced02ae2fdc42988c3093639da4d6c47b007235546a8847506e205cca29883f1c56466c22c846508be14b406f80dd0f061df44d68a21107a009c0be85bb2a52279c461823707b6221c20285f90442089c34485f70d2e30ca883cfdd2509431689690c5220e3bd2896c437006a021c11b929d029a39dc896883d225e206c4518ecd25ea100c2028101040612fc06285f922da3af2897c485006a021c0258fb7267630dc04b8ef502f64b04054821d100544b60498e76a20f39dc4128fb7267620f421588e6a19700c473b8d531a9e33b441288291f6e247421590caa18b179c8628e7708da441a862c829200e39dc86291079e5e10dc871c829123a20947db80311aa6353c865d1611d9a4bd42418b06a18b496c25f84372721404e235846f20263caa840cfb71106025429692d4a0c7122c947504d89b63cba81ac0351036228c897501d89064d147ac84ed08c6447a809cfed01cd314e745842508763cac0498e7715cb06649e293b90d361b4a049c53b012525de2f08c1e8ccf455c79544479c3e25dc04f8c5312ee027c23d842b006a013497d84970b6a111c75e8667103a22bc80980688ccf2fdc1ed80871d1e4a142028ef5097e199c92d847501cd111e04f847b0856125c2da92fb0d5e25dc01a8d551aa22b9440e881b17ee0f6c4568087250a10149518237097e17e433384ed28a6039c23a8783088d2b96026842b006a01a404f847b25f62b9420288a3115a404e314938695cb0134215803515c931962dd817c98a710ac01a804d118623147868bf707b6247475e8087080a01a40b9811d09b608dc2fc820322d925de04f842b1e5e25dc21591611d7a11ec41e940f1dea314c0ab8c64a02312248ab500d914639d2404c03510122ae2072c05309060392802c48b1245126e24d91c1084a237c41e4fdd88fe228c8038fb7115a23147ddd203268a165c24b4f699f6e24745838a8a9eb711ec216848d1eb24f340be88c10d7a245a6bbc09f0d6610b47ad941b1c5a44ec742930511862fdc6bb9073171a00dc0598eca9eb7451c04f41ef83de00b27a8c4750a761df416e85871e9b12fc0a689b49e8f137c9ac4f3f8d8e49ea780c03902c24792764ce651e813a0e03f84911fb9129e21d84a687c7178c3be858484331acc0734211824e437c10c821107c6066c0ca93392536418a1f1d0df024e4ea40e2907907c601d496e90629aef42347428d771e0538ae22992569ae718a45f74c15982a35cc5f6861f17e135ce31c862d18dd305631f86250c622faa258c33f207202cc2a58d9688b7012c01a941e845b216447d404f88b63d346b9822d1ea212c47a38c151e7e109c0278ec908f6503c78088531d06470471583c918cb3a1c4128829115a2474632485388f600e44298cec9af305ec2da9203247254a2258c04f1d9212c47a6846d045a3d446bac4db233512c61168f510b9a3d6c7418d73182a3cfc01c804f1d9235d46bc8085104a20a4456891d200e10a42028403097e010c25890e31c5512c62fc804d1516019c45e862302020c1c2584f5b845a3d4460a8f3f1ed220a480388250906013c764940f1e0214cc441864b1eb608b47a8848708521b1c9e64f699ae6305494e8f3e9ebf06547a9c19b107535ce1168f51009e3b240ab940f1e0130d68eb882510523edc48e8b0700cd305660a8f4d009e3b2484e8c34966f00c459b858a986b3d1c61a84731ea61acc216822d1ea2013c764940f1e0235cc71591c11d0635de23f943125f535ce9078c52986b3d1c0278ec9045a3d44a078f0102ae30d446b8e2a986b013c8878ec898331aa435181fd0c3530561168f51009e3ccc7644821831a2b0a330c3070a5508b61168f47009e3b2484e8f3f08b63d3408e8661104a4a7494f81611e0234ac0be4661845a3d1c22d8f4d0cc2504a3a8c165037d19862f3864d186917c60e280a1014a006c00781fb00b645fca71445b809e3b24166c173081908b62c6804f1d9204741668f3f084e08b4715803d08b63d34088c2b709b605cc2ee8111107e13dc900445b8072013c76488df11862fdc1ed929f08065214780422d859a3cfc01c8427045a3a0c0278ec91aee35cc9b283c9029a10344bb8f4c881b047415b8dcd0bba40840df838b062e0ef41fa42cd809e3b241168e83023a014c240804509be43cc78081832196480c4198fb717ee23041668e2b085e))) (q (q (ReplayFast.packedGroup 6 0x32c46b190470d552dae17382f304ea086c7178fc5008e31ca2f8c27505e60b9c5b585f116e6363e10d8f6096e71be417985f10c362dac375861305ce1b2c4ee807f00aa293c5b7c95f12b62db630f89668be300fc00782e705e609d410d86eb0df22dac30986cb13ba12447fc869716da081c2f84b6d96e62dbc30f8b6c96d7011c9648d731b1e19345b54d8f85ce0bcc13a821b1f892dae37c82f30c360b9c13a92c904361bac36589dd259217e43578b6b0cd623ec5799225213a324a5b5c20716e62dbc3158b6a9ae712443578d9b22ae35cc66082e705e609d410d8d9b148a095c7b0800f1f5535ce6cd92c9276636c412b803922f620b4439803f0512080c7b04d55842a315a6a9d13b19d5353e3158b289a3b24cc9648da499d724cc9648d568be3330432682f30d5e1be43758cab0c2617fc01c8f21084a17c266cc06f19621b1c6604c8799621b3c6504c75a4663282639ccab24663692638c25d19c12e3e67a8cd907a22e3a637c82d036e28a425f92890ce1169e2d383cb01f61eac37a84f698bf0ecc074884898b738940ae8e00836f00e40db840898b30fe41fb844f0b0e13aa629c75b165d31161df87aa987310a49904c339dd6053c7914c1588fe363a602ce2f1e792fd623391bc97e700fc830807697e30bfc6434bef889e11843464bed80ba028219bc3af066d0ede2cc83b70f35243648685c097d7115c9d748ff80aa3e7a2f8c61b0be10ec647f83b097cf1134a2d446588aa11942c14be5839a1bf25f1ce1702aa38c25f0c16102052f7e22684510b5d2b6e56d883c979308fc1194bbf9b0205846d54a21889e117c2c149c1823a18ce31989c102ba34724e6c32f188904362cf810c935b26b450c80e6935b1d943b18f7c91530fdc309482f98aa18a45ef449f893e20bc5f3862b0c862fc2421c3f70c6f19dc309449f905e2f9c63a862f17e9126e2fc849f093518ce0ad89c08be34a1c258c4b10c4218ec31b8bf2896312c4315862f17dd12c65f5864318e1127e31c86311401126e5018b450c6a2ca2225cc151f3631cc6b98c70888f157c2ae8adc881b00c4a43428d851a10342238bf10c422f92223c6230c76317a206c28d17da316c3178c6e851b0a3420686290c823162206c28d17c2189c5f5428d8c3a18d43198be284c71a2c309421984961d9c5df41fb88be12c20f9c3b92071057e3b3815f098a2f220f7c1f303dd040e2068f2b03f620f410c8e1f0062040c79782631d7a0a3404f847d28163bd40a789cd14410a361318ebd081a3cac0818f2f08e207ec41e82191c3e502c21d8c031dea2c6c73b4263881a3cac0818f2f08e235546a88173146a43242728263013e178485e90a51676514c146853f0e32243c3c64263881a3cac1318103881a3cac0fd883d0432387c0818ebd023a011484e84df21e6027c6758ef4820707ec41e82191c3e05742408103013e16dc5104103881a3cac10c8e1f1aa6353c235843b0bce300c0818e76881b086422382191c3e10dc6a78d530432387c0fd883d081a3cbc2f3844b093639dc2f8817d0bce103479781fb107a086470f849f183e039a24fcfed093e08aa2f8c48b0bce103479781fb107a086470f86cb095211bc80980e71f86228a24dc035090a475c8b088430109112e2068f2f0432387c01a81fb107a05340ab815d1dea3af408e81bf02f6063473b848521c630146ce808704060f6c11b94ea881b086422382191c3e43149968ef520c61abc4bb80e7081a3af42ff814f209110360b98dcd20421fc420641fb8936027c24381fb0896126c04f88a91e56503c77a82191c3e432c8628f2e893708644548f2b0926111a0fdc1fb21223cba0fdd243003a003c9dc81fb199606644548f2b0896126c2ea84870432387c01a940f1dea35546a88157023a45fc0e285f1161e50d414a84bf080622ac579808b046e076a454c44b1152427404f48a98432387c225940f1dea3ccc797815711ad210e414891d104a3edc9b1444b9d7a112c10c8843088e3caa421cebd0896027c10c8e1f1086174410c8e1f0a76209c0a688d690873cbc333c15d11ad112e24386670936210c2258e77012645847974843898a314c797444ba486007400793b903f6332c0cc82191c3e126c2ea80331aaa35449c888a91156210c57989ad1dea112c055814f0202033c04581c5161e0b0411b829503b526b60cc85d5090e151c861449b843210ac70f4219986626b48e08e7709363b5404f843f085a3d6c5cb8653043130ce4d691c11cee126c76a809f087e174409386af085a24bc5ca84ed1872148c26f8ebc925f10b448b8e592689126e4d685d1024e3cac24d809f0882121ca7684ab1f7e01ec22880e7125e13b421489ad238239dc9a288ad201924be49785a889373cac4d691c11cee120c2138c331d7a503c24d8ef51e5e214e0ab8852986726b421391c11cee17448268c331e5d315e093843f00f526b64d6809f088220f4897817d1f7e039c2448ff71e5e1e542dc87610bce455c62b84291e5544be4d6809f088244b6365937a935b20f46aa8d51135a4df473b49ad892600fc21689ad1e5610fc732918d1e5e039c2db86b3172a4ec45cb49ad824e10b47ee847d007241b49c880e7097e26b479784c511be3af446190f317ee4a7c77a504da2a6228c8038fb7115a23149019345267e17440bd84ed0b7a) (ReplayFast.packedGroup 6 0x122402f814b170e36b45fac5f1026a23cc229805f16ca052c655803116fe36c437c82f30c3648ac353824319b6095c3268483204d2e1e02f814b1b5217c415d82bf0bce12a45c384511a62059c0a44b87826a17c425484530a5e017c5bf814b1b621be417981570c36120445386a70486336c12b8f0896ff017c0a5865d00de36941b5c46f0bce09c20d7c42b270d052e5fa805f170e51f40378437026a366c5b285f10df20bcc15d82bf0c36110ca728b7f049e194c0d790351f6e4f349018459091a05ec6e2814b030634da0d7c135057230f459b8c0f029a0dac0d7809e98e312fc2fc952497eb04d42f886f905e6179c255861b084a307c035848b0952114c4534b87a8fa2d940378cb109122d94a3e806f1962179ca3e8b65198201bc658892302692dfe670843306b12dce9e6882496cb017c09a9513042a00fc7b0405f826a355402f4aff8be2525255ec487157923ce2ea93fa88bb063486842f58a5e16dc89542bd8f4223ca02fc13516fe17c42538b6507ee0bcc17a8aff04ae011c15e805f08b92bfe0238aff170e10946588ce116e63f025b2c5f1094e0aec15c804716ca2e1c6cd8cb11b7a3384121864d00962ae44168829145224745fa866b0cde1ac43ae87671ba6027c1f98c1d849a0e725fac0310bf243fc6728a5729112dfe09a85f10df21bdc37582f305e22dfc248826d218e48ac007861b29ca1a9c35284530f560fcc84382a903aa093420983650f26144c2868800971f19349334b7f826a13bc15c82bf265217c42388b7f171e32c464d8c9300de48ac8688cbd02f64aea5c7c5f108e22dfc27782b9057e4ca45c7941b00dd2e3e37c82f30c36344469b922b21a253946e2817b2576366a5bfc43b1fa5129e2f3843b095504d62538d5d00de197409a8ca105e60b9c10d90ef046e2dfa5b9c04b106620d45fb891d15722a2c11b820329e504d62538d5d00de197467582430d6604d2253c5e7094e32842f8948c894f129c6ab842b16e635946ab916119fa010c5c74b73894e355c2158b731ade00d42f8906309de1bec6698d271aa2024c11f81551ad64dac0434b7396e6010c67e84a71aae00d45fa8d6509de349c0a791d497eb2dcc0218cfd094e3a346ab4b73894e19740308b72971f35946ab82b9057e458467e811d196e3d340704b7385e60b9c6c744a7891211ac2f884a6857b17c437c82f3057a0bd415f861b00be2fd43534b57a8262092530c1b3014117c62f8823b16ae298432e806f0d8e35725abca610be252cc11d85f094c32dcc36b86d50be208dc5ab823f14c2039a5bfc6f90dd60af415c81db03ba011c3094a6187d229825b9c6c91b362d5e12185f094c31bdc37582bb05720e741cd81750f15293e5bf8ab892bb00c44ae808689ff13fc208495d983a2a1222ec45d149d21be15c82bf207521b64b7880d8f76259a2f8c6af0be221b4406886f19c201bc15c82bf29b611ec21686ab19b606944618041006e2fdc664895d011121be357886d14c2203412e805309063ea49dd883310de2fdc4338d9b25424dfa406ca6110da17c4357880d00de33646388a44901b298443685f10d5e20346388a451961203635785f114c20b9c179827504362d5c645880d1aa52d5e21c90d90062468c41681a518ea28a493a4a6190da17c43578b5714c235746698ca108fe4652530cb5710da29842f886af0d9a366c5b98b89196242646d24b89a6460d625b9cd9b170e374c658864d00622ae45b98a4696af21b45308d9b0be21abc09a886d0be235545c391c91b4904d66ae8cd308fe10b4355922f1186230401b88671f6e33f490180ed026a349a436c6af0d9e1b1c639886d1ade2d5c0438829200e20b45148e750c9a355c33585f91ed52d5e01b803919fa42746ab486d98e61b2c36386cf0be21abc4368203190d21b6244886d171e2d5c68b8cf51bba348c0ae8b889a2f1bdc375848916ae1e2c68e882d26fe489401c8d171a12321c3b08f6b03aa2e0a68eca2910e60a2468e825d19cd34763b09024971f1bdc37582f105ce0ae415f803d0232036c0a6817302e21e2c1fa8b8f171309747fa486d99de0974643820305122e244364c87807e3ec47b04c738d8e1b3c2f886af18e6321c66c938519dd321e17382f30436321c68e8c8b1aa7358c47888fb1f6e3fbc5798d9126fd347686c882d1452358a643cc75270a20362fc85ff101a32aa63ac5f90bfe203466d4c7385ce0bcc367821b0d8e124c3578d6f190e2ae441688291452401c7f68d570c9a19ac2fc880d808e3f122f8c6af05e60b9c15e82b90be2203424986cf0d8e35bc3268c73190e086c018900b010e355c4168047145241640f04c739ade1be437592c919ee184c7b78d56901b17c45308d530be229846cd86af18e631d424886f90dee0bcc17886cd04da48ac86887ab031a186c356864b21de32f464d880d0d5531ce2f88a611b361abc6438d5d213200c432686cd1b4a021c5238dd316e720b43b18a29008e027c335824d0bf23392530c65d0d9201bc6ae45f1892217c432e86c714c245c466c4b6ba2fa2072530c65d00de1abc02a92c91b4a00e48bd882d10e621bc8ee828890df0af415c8203007e29840ed45f184ea12443578d730be238bc5b58055259234744108ac323823fe4698817b1b5a095c23e90e102663424437911724212dae5b585f9282e)) (q (ReplayFast.packedGroup 6 0x45e421286b70272511c78a46b7809600dc565937e894f46148ab41398f1204e423194b08873134411c8d14886b0974977427d9e0651f4073408f82ba053c047807d1e3200dc2f3827d1cde10d460f8f22886b122c8ab8f11262a3bea13ec14f02ba01f478c808f1df600dc13e8207282e3c8c21884890ca6307213ec14f02ba01f478c808f1df602ec357827d1e22501c6198249270909f60ae814f00fa3c640478efb086e508c3638f22811f057403e814f1e3202ec3198037029a0fa404786d5186651f4788846b0bce10ec8ab81c703864b0c23c810102f639bc2189250811f053c0ae807d1e32023c2538f10811f02ec319814f07d2057403e8f19029a51f479191c704a20aa42f381c7038640148db407d84fa02ec0478633086a053c0ae8037029a10bc03e84391e2209441f486bd1e4a1d1c1998e6f0bf2540420244398d5e094423986bd1e4a1dfc93f407d885e013413e80bb011e18cc21a825102ba053c01b807d276a230c4628f0d040624747888067017a00340e48d02886b053c0ae808f1df600dc5c9427d8872023c0ae80bb18661acc047815d006e02eca4f8c32811f053c0ad814d04fa023c0738c0b242e3c0a047c14d02b6053c13e8d2d1a5e11d404786b71e05023e0a6815b029e09f421a8c41107a14ec65e8c15011d31060ad827d1e1a31c260ac43508ea17746968d2f28ce161c46187710f0600646388b2f066220f2605cd2d1a5e2ad623886b791f2135c85a427d829e053413e88f909ae14f429f90f129422ad462084d708e2302c35b8d4d17f5302e3c4847118292ad60a7827d09ae52843c4875d029a23e429f853d0a7610e42388037156a302c124806f182b35245fd4c0b829e00dc21c814d04fa23e429d84d729421d743c48ab50a7e14f42388233181634a45fd4ab5834a11f455a8f26981717741f48d6509ae52843c488f90a7e14f423882371816333c5fd427d887235740a78037029a09f432e8789263e01bc50a8ef71e26177423e8c150d82069260ac4750b0e34cc11b916b26cd285632e806f263e1e2423a85dd2872161c25f846325fa33f411b86af26ce51b423e8d4522d509f62ee8d5d029e00dc6b5814d19d609f477b8eff28e6399a13ec037029e092478a8e7304fa4e4c0628c1504f22852675cd6b010e2fdc6758e6b20ae39ca6b5c4931c5e3bdc78a86bb049248ba6aec14f006e357411b80871052247421c85dd27862a626b2c47f0096305498281011182446c0e04c0b87d2023413a826d218e0a8c024820323064edc23e8c0a9abb35746b2843907d235ac0358e6b1e2a1acc6b7c04b250253ec9de4d6b84da0aa26b2c3e91aba1abc21c8d6504da0a8c1018dae9acb01ac7358f151ac7090ca324d5d88ea09446a9c78918631b2493f4c2d8472134481692909817090c7938e7324563bfa340c3db17ee11d42e5853b1ee119d633a868108d130266168c0b0f5e3022616c7bb0f6a30b2606cc31181a1f1c6174d519a461a2a693cf5520311dde1298dd68ed71dac3bb8b2e9a471dcc3c28b2e9a3b1b1c34543358a5e1d8419a4d178e3a0b62567c74b159d33f601c8789192a1a1411b8fea81e703cc27b40918752024267ad2ff031a006c7cf4cf38a764fba675c47f1b39336629794c8998f00d4026922100d108462e882108947123445184a3198d334e64c82aa999314bc8954b8d81662e32638c47d086a4d4c24c85b50b761abc0be877d2a1e08dc97e8c71243d09f6025847f006a10d413e44c9a2de06340b2845922010f7e21a88ad09910cee90192390d5502c616880452946038c6eb908f016a02c43088c9907be0cec1cd42af855e20ca663c4271146401c9c788c50b6a54a2269c0b5008605dc16884d301c532f62e48f50992700e47d691e891fb1b2c47e4c3d807230f2643c46f1fad31d601a90e525e9125682a849498e710cca11456f892215ba004c6c108fe002424c4c3da79a4b6a570c64d04822b822b7c5770ade15f447a456b89c615aa2f9c6a50d5217cc30d4c1d809a40c40344b4793fe41ca3c8ca851c6e072e3148916816f02dc0e54703891a1b145a342a79ff2016c1538cf31931028e2bc80a2821b1c0c08687910e6d2a5e3e98a9697eb0c8c4ee4a9786222a5c99a4b89878e39c2162c70b06c60b120f7c04103de29f25c3c5450b51042e075810a96ff1f841c583f481fb1c5c9eb40f781fa03da1c2c38b0fda0fd21a1c38506852a3e002808a85eb1e2484d423380be052c15c82f504660adc684423380be2d940a58233170e2e246d242338296017c17a84ef1a622e1c6d28b7f1b6217c40a782331afa4c6c0ba8db70d6e2d9a119c14b00be2d9465582f509de34c474788251f66053c0198b7f1b62092c1978233207e095c29a93b91b590bd609a82bb05722fd41f48c1d0296017c5c38da516ca32ac09a8da9187a342495288251f660574018875d05ea36b45478d31223a05ec868814b00be2e1c6d28b6517132e2409a4c3d826a2fd41f48b7f0dee1bac15d82b902e204741cf878b0bd222025fac05f029636a45c38da516fe36c45b28cab026a17c437b86eb1afa1e4c3b380310496058417a80891b5a20ac5478fe31a62331c2de8db707e653d25c3c1352952017c0a58b871b5a121c5fa4b8780be052c6d48b871afa05845b28cab00622dfc6d8824b0116303e7e18824970f) (ReplayFast.packedGroup 6 0x384450a825305a2010c3b9846f193a326c32986890c9202d44ce4a1581623854237814d00fa37fc2538e1702c238441688253074a0e8c34583e12705231e707814d00fa37fc0588e15094e385c0b08e11118e386c504c77f05a2094c9d148c7829a01f46ff80b11c2a129c70b8243036f211c70986b50bfe00e49bf81b7105a157c854484780fa37fc058909d1c291e160f88b888e7f094c34344a7894e477a36ec42520ad129e25394d90bc211b426d90bd28a6429451084090d964d7c3c644a78d8e536470884a71c1e091464d8c9d0bc242e4709803920c637b48458086894f326c64e85e12172384ca3e8e1b1246136c852449da192134c30844098a7e1d2c2c440b1829a01f46ff84091c2e058470880b1093a1cfc2538e13086617e4a3a86dd1c1d127639f8e130072129c2fc877f1c3a16f421986bd09391cfe30784a68df706640e0468185a2528c3bb44a785a24fb43bb447f8ee61e148a6860f09aa2f943bb40b1829a01f46ff84091c2e05847088e1b0d6611fc34084a71c36327464d83e928fa0934a3a8e13108e02c43a784e90f151a063598681049a129e70790251452129a340c2d100860fb464e8c9b108e4e8c3a786811c1e31cc70986fb0c221354a4c46fb85a2077417483468d030b449d183ed108e1d3c64e8c9b28fa384c05884d50ede18440e68dd688ff102470b81611c2201f46ff814d0eba15743b08e1d08fe08dc16893a288ff1d8470e83ed0eba11fc331947505a2383c1cf832d0d0211ec37d4681800a08d443484a7918e4b7a23fcc651452231ca3a92df1c1d102603e8dff029a11fc0a6840888ff11fc7078c9d193604742ee82b71b9a498426d877d1bda387418386bd0a4a13b4497447f823a17746e684db08ca429451084a71c361df470e847f00723c1470944a7993a326c6398e1321920114238883f0e96184223fc6c308ea04dc6ba8e111c32091423e85bb14110a8e3268a46811f135ca50407d80fa053c04782a3017608bc0d4814d006e10243c48e152942135c3408e128813386c64e8c9b28fa2ad470942a38352023c0a7803702b611fc04f84a71df2399478782a31e3a1cfc12486b50bfe20b44148a29200e19c4a5b84088547023c23f814f029a06a40ad809f0f12528425f85dd0546399478789a388524bf239fcef926fe3c7223fc47f094f09d4119814f0352056c0a690cf1a5e467223fc6d50e7e31cc0a784a70daa1cfc0478e2f006e39cc360843308fe4f4239fc6d5094e06a40a7803702b6053439f8e650bc63c0c1f6908492671a543fd473f9cca3c54909873e8df74dfc4d192d68dab129c0d4808f029e00dc77f86fb1cce11fc83686d4916b0fb4a7a46fb92661b52253c037094e1b049ee917a894f053c0d4814d02b6129c36ace651ded129e01b84a70d02040a253c4a7006e1a062198a14894f00dc21986c1094e20f423e93d0894f470434094e91cd106a60a6814f02ba02ec319807d1c2e023c78c84a7006e1b540d48f110df622d48c68f22916b3bec39fd3dd26fd1bee0ae807d029e385c0a680bb0c66023c78c86d503523c442538037227639bc8c68c33085a358a36ac6c10d661af477d8f231e4a0fa419982510efe420c5bc41a982ba023c0a78f19029a02ec319807d1c2e129c01b84331cc206a477d44a7806e049c21f8f11094e3bec89d83e91cde071c6bc81bc894f10940d4408f80fa053c0ae80bb029a023c3198e171a8234fc09384410bce06fc0e383e7077a09f683b873e827315fc290408f827211b40a7807d029a023ca3e84a71c2504e60a7807d017605340788c9b045e327409c8e1a81e311b4047c48916a501f60a7815b029a023c13e807d0bc211b40788e690916455c781947d04e2039a078c97701e239cca3e84a71cd503c62f0848b20c617c4a5481970afe14840788d488a433e9408b88b481e3505c694407d84fa023c03e814f02b602ec0a694ab013e17740788789287212fc26b8f0f054610dc97e42a39a7634dc11b82a281e3177469d8d371e3a14841f4947d1532070c0788f0f025223e4519845917e1148669d8d371c5e2ad4787427d811e01f40a7803702b6053413e809f0a423be436a8f1d26fe20b451486fb294243c43ae8f1f0d72409237dc4bf09ae3cc478746d580964c7c78d848504764e3455c45218bba34ec69b824d05463c74a3e8f0f08e2011c26b8acb0c124d3a151c4750f1245ac9b3858684fb023c0a7815b029a17848bc82a31a5e34b4290810304fa248c8b586d50d6f093c8a54521829e05340ad808f22f20a8c7818d2d1a5e1784025843728463cc407380c522d64cc411b8c86854705340a78037011e45e423685e100c21adc15182750df6148437781390096081c605843700d2206c24194089817505c78a45218096302c56587330e5a466429046fb85ce0bcc37586f90be24c6c37d821b13ba186c309844a981734c46998acb9a02343c2658b6285471adc0a6814f006e023c8bc8233159611b42f0804b011a302c60a824d07d22a649a881c3020205ec8db8095054620d41018ff2982b10ac77b4acb88da17846058acb0bc20fa49e38a98981711e425246b7829a053c04791790d6e08cca548425159734a409c8eff04864baa35bc425029e023c8bc85e100961adc6058acb1a66352489e8789097e50e2605c6fb1a8d2b2e0a6814f011e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x187ca628a028c1b19ec3068e711a4d3bb6316862f1599183630691e30cee19ec30a83fb07f23bb45f5902f127224f410f89449ddb09c434d896f1d7b25ac3d789669d6f2b3456887af15a9387e70f8a069a4f349c49a4e778886146c0394e718056005c3474e378a3e01ca70cc61f1599345601580171a2936468f181da986318b4500429185221b2418388cf064e093c9d648cf88c2113c34f89dd0e261a12453c2e70dd62772148c45708c21b2497b88cf089e0fdc6c886150d4e229c35187551c6e18a4312861d1652280c5438291130a30c45118e19155538de22b86c91b22185446784610d461d5445386a725ee113c1fb8b451506187c3168b2514020a444c28c31143e2a9c70cca7b069a35f26c8c8cf04ea08cc22b84610d924bdc6c88e1914f630ba70cc44f227d364613888cf04ea08cc6c8845708c21b2497b844f07f62cd44bd861b093607f45928a7b26211fa62e887e894f7118422783fb004a115c5a5874914f5233e2308457119e1b2497b4a1b9c322cf24f1ca23143618b44f148cf8d92233a70fc9eb0f8e280a70ccb390f8e2a8a6eec44318722a4456687c715a1233e13a8233119d37563a48dae9b5b36b45a48b450f8e2a9a6e9cdd3162a2c643e18b109ba7374c5a487cf16a1374e3e487c5168936e63a48daf169a1eec5a24daf9b5e1efc3e88b549b6f36dc3df87cb16b136de5a687b5169136be55987b7155536b66d68aaf0f862aaa6d6c7d10f962d426c8c9670f8625aa668ccd10f861f2c4db81b9155533464dc8b5103721f44557456599a215926c7c1571e0535e63a486489ae711ec44893409acb120c1184d1d88c2113c6918d1c9abb0cbc0054d5192f6257a693c62d12cd141622f84570a09327e3128629140527f631f89fc934b25ec4f5436f88be00a44d2836f1a4e2aba5fccb2513f218fc5944a938c462b1253bc63f12cd21fe39882fb05fe1cbc53b4501884e120c01c887e886709745fc92de84e309c41fb8a931ef2140464f8433009e005c00f9122952710cc0278271002e007c8918d5c919f118422782511aa1140613883f70a02531c2178e408a03005c00f9128886709c400b801f0866358c4678017003e240403080710a321404286892912ce254c4a893f7062a03ac5494d6387ee30e464f443384e2117c1fb802b002e007c22b802908663de46db8db90d8210b448b896d193e23047db937d1d3224bc9c792030b2e3e0a219c27107f6005c00f8d5d120210cc4bd896312be1874312895b23c6259a6aec3f7298e327a219c27104ea1b642f886af002e007c4808203086637549be8ea100a6120c11d93be8867005c014801f005625b413a8433129a01c44948039002e00a423d94db28da2cfc61384bf029a156c0628b4f01ba3bb2138c27d0bce35746b5804f1aca113c22b84a5084a09c46b14d659ad635946ae4d6b889e52b26b2d447009d358ea118e549abb0fdc13e8e410bce113c22b84a907ee1b3c138804f282e3e126a6c11d1a5535267f2856693a74e3c4e94d47934a29cc1ae8aae9a8b123c03f85451f951ba6374905e91d723ac0824d418b96407a69fc16703224a5a69ecd01235934be2ee858099fb11bc3688cfc9a5b010c168825302e242fa68ad1e30d1d343e90490289a030afc05c864899fb17ac6404ceb9dce16e47714ccf84763b02163c6bd009d06a60d482c71db1127e4fb849e998f228c45588ad1046331a617c1fd13ee1a8a5ecc64913a241ea313cc2f17b6189c5ec4c2f8c8218bc6114c2b8c522e5a613c17d048a013a3cdc79b16f61ef43e78c2e8f37309c61587b918351e1617b861b13dd07fe0ff861a864b0c943c242e38b2a2224811879b05c64c2a64dc57d224131ce0648c0885330e2c3f8831705324aca638c74f0f25290e3898612933f090c772473794861f1c51f470b9a7a009c08f43ab81d20eac42447018e021f1439b450b8612030c385836f133d0f0e3f68bf486871a0c285414182820f0c1a14c658bd20c1a452c53b0b0d161626b85848db710fc53e42c3862a1ee407582c3108a2134811891309e21b6c39b4163914a058c42d888c98831c545fa4c159c12505c76140118042004406d4c0d80fa3ada605c07d02c5029e8e880a698130c249f84be58abe3ada5bcc0cb018a25d25a9c317070e0fd20fec6a303fa1aa255ac4731e59249e3d086cd223e141c3ff48c788e61042425c1f90c360fec01644078876101a3b9c16d28e11a26236884a8463092412e90690c9a001400082311f5e2c9a13ec1270bce1104253807b0d123ff425585f10ee609f2344c441024e01ec2f388c709561b2c34448c78bce110425585f1024e01ec25389270dd203ec46349278bce110425586cb124d288679c8b9d1d25285601c808b1052401c73a492781f6179c22084ab0be2049c03d84a713d214ac25a88c79ea613da423cc0918191dce2f381b705ee0bc417d82f9038a2c3c1df86890ee61ba425a90448ee713dc9b485ae8d13148c4938528894f1ccc94d41b788b24dd205ac65308ea124497b8b2f04723a0a058c07d029a37fc0588e15094e385c0b08e11275602d40588e15036e1b1c70d41b7829a01f46ff80b11c2a129c70b8243036e383a05ace0f108e384c0a6807d1bfe02c470a84a71c2e231c70e80b51c36090c35c94cc816b053403e8dff016238542538e1702c2) (q (ReplayFast.packedGroup 6 0x2acc34a8aa30c5a18ac70f8a9113fa128436c439387ee09dc1fd8a4304e209dc1fb839304ca1d844d683070b7e00ac00b8a9f224e078c101829d0c8640ac36c8621282e2a442208e3a872709c413b83f7135a0c1c2df8aa704ee0fdc01580172426093468a81e285a709c445487cb12c624b41fb827104ee22a44d682d3072627ac12681710f9600ac00b801f08ae09943b08ed9144241247fc85f903c20c9c4f481f10db24d0c10d49eb84e21f1c4b342d387ee09c413b89ad0056005c4f582d3224d27ae0158017140e478c4f54a0784e21f1c3ae85bf04ee0fdc6d68a2304860992454c92d0b7e09dc13883f70056005c454896b0f2a0e5c1cc81e30e3227246dc878a94072cb430f8a1a93fb36b41fb82150d9e3772454c8a912d527ae18381e2915324b413b802b002e1e5438883970732078c1fd88a89373117c38a8c58936f34245b1498b84864f524bcc271002e00a406d80e30376145c6e9469788c2115c1ddc3bb29ed16fe13b827108be0fdc00b80290b7e1a5c4bc826507d21b644f589fd070e0df41c78149296226dc0dd80db131526de22f94b107ee005c01489b7133a06a24dbc9b9136e1f144d749fd92f209dc1fb8265048624e24f5c38d072206e41218a23144e1f1450b49e38b4a25fa4ebc3f70a221a7e2ee81a88a23005c01480db0a22038a34bc3230d3e16fc34b838d07ee2fd438a844f08be1624014837d0292005c18380e3131706a4496469797ea1c4c183802b002e078a2dfc3f712f216fc14f82770f0a24e22dfc27712f216fc959832313160fec34b861b07ee09543c289e28b7f0fec34b861b12f2262c23084570d5a16fc4d2cd2712bd262e1fd897b1e0925e6138827707ee258c40b8d6b04ee0fdc9098962902f1ac435e8f768f0b090c9e0473b940e2b4431d8b2c8937126c5fc42d387f60fdc01580170c260b4c0ed468b803e115c530467d8e3613aa33bc12f1e0518363068b590f822c62306c7cd0f6a2c72148c29116a21f4c58c460396aa1ed45a845ed8e5a118422783fb004a115c3a78b4b24dd0a6679c825d1d250a563e28a9a85231f1c3e68b1484ef0a542f6860304ee19f433b829107f600ac00b8b3912f6077a148c5ed04ee19dc33e85f1052a0a44230844f07f600ac00b802508ae183431c82990e5e1d245a58d231316078a14cc6770cfa17c4138868b0f76190c39d8beb0056005c14c81e28e770fec398861b1a461a5e17590028d170fec5a0897b1415190e1fd89a51545183633b85f104e20fec59087310c361a5469182eb05ee2cc41fa87bb153d09de30185ed052a09c41fb860d04061a2c34a86c704ee190c39d8eb68c8718ec3218b2884ef17b414882950c06183434586c70d2e080c1fb867b102e28fc51182771e6e10b43c28acc902f0a542f686030c1a1a2c3638695040609c43218eb70f0b0fdc39dc443002e007c480468b840609c41fb8017003e2ce459e86430f8a2b1458684a11ced183630185ed052a09c4306895e8d070fec590897b13f118361fd897b0d2a280c50387af1415180e1fd802b002e0c1c301897b06520782301c29512bd17b614a829104e211841fd83f708ae1a0c4b186bf1aae17b446782eb06461cec30d8b2f0d462a8c3a487cb167917b61fb829104e2258c35f8d570d060a541fd85ed1b5a36bc6918a7b0c1a25ec24d8603153d183659c8631164117b614883f704e2258c35f860d0d7a3cdc341829507f617b4175831f0c3627f459c460d88c20fec22b87848bdb0fdc1488d5704e2117c00b802907ea348c68e8dd316a60df41c68cd1037617840a480db03510a562f68979102e183413885ed0d0625e440b89eb0c2a0a4423083f708ae0a5435f86bd0c4a355c79b8aab165227bc18f83f503aa347214ac5ed0d0625e440b89eb052219741fb8b25168a2a9c315831f15921a2c14a82f300de275c6d2468b88c2113c0ea868a8d07118422b92f6852b1a0c50f87191a462cbc14a874f147a087c54149eb993e30c45a24817919e205c1918aa70c5227aa4bcc5ed04e225e41838817275a2fbc6bc86290f9627e43418a069af32fbc5928a010d0618bc5a48ac90f9a14645884bef8c3a188c50049798bda180c306c61f0c3a2d12301c3cd052209c4301860c902f0c9c467460d87ee0fe45a28dad16521afc6d78d571ab235e2301c3cd0cba09c41fb83f90e6a1f443e987bb1b5a2c945888b4d0e5e1d2432482f100de36942e687aa8bdb09c401580170be2183473885ed17de078c502871d0c061bfc40b861f0f762cc4476c72f0e922cba40bc60d1ce217b45f78a0512cd1bfe555861f153d180e30685ed1ce22fbc015801703c618541c58f048bdb39c4306861504e219f412985ed0c3e2cb43e38f05153d17b64b389790d8e39c40e982530cfa183413885ed165a29743e683631612027c28c842d158117b673889e90dfe25e40e9867d0c1a1974138802b002e007c01486210bda180c47688171c3214644b587cd12d9386670c8a51058b0c1416249798c2a39c41298f0503a618345558a9f0c4217b44bc4f05852a26645f5497985221974230845713d21bfc38a860311da205c4bc85bf052a1ab24bcca4d15222a54164851f12f13866596862115a1353e70c8d4f158138663108e189deb2adc3108ade9ce3183401580171ce2188c31694c5165139c6015801713f2) (ReplayFast.packedGroup 6 0x6c413d80170052036c14e827704e20fdc3e5829504ca3b7453180c3131d0a7622f844f0b0e143c2c4429583b60da41fb878714310a460ed814d04f6005c01480db0b7e113c1fb899714d6030c1b08ecb073e25fc2b18a0d0af509ee18381b0843f087c5a487d51631087e3e587cd162106c64b3827b043e0a440d884c705721c74476429184f609c43e3821f0052076c0a6845f052a05242df82771b5a0a4434a8a1b0c3e2cb439089d684f7087c01481db029a117c14a81490b7e09dc13883fb07ee2aac13d8dad155e351c13286950ebe1d843e28a1b1536216c4e283cb0b4a1eac37286130dfd09ee2df8aab043e09dc13887bf11da1c6454f86390c3e190a0d8c1db029a005c01481b10fb1087e01481db029a117c14a81490b7e09c41fb821f15562acc3d78aaf04f60a7431681a8853b16fc10f827b149a2aac1388ab30f5e2abc2b881db029a005c014857501c60dba13dc2710b7e087c5558ab30f5e2abc0d88676843f09c42df85710c06087c2ee827b0c5a131a13dc02903b6053422f829502920fdc0d881a8843f09c430185bf0ae236bc01481db029a117c14a814907ee2a1c5a2834f0be20a7410f827b05a206a213dc14d07ee0fe413d871b0a2213aa10fc1db029a0fec1fb801707f200a410f857516c6299c0718ae90196343214ec1db029a09dc1fb801700521e5410f857514ce038c57480cb1d950a560ed814d0b7e09dc13883f7002e00a414a8daf0ae20b4c301874f07024ccc07184c715d2299c5a280cb06c20a741628eca85a709c42df82950ae236bc0ed814d04ee005c0148aab154e2acc3d78aaf0e9e0e049998a4d01c60dbc4b982d28ae3282c2b842958b7e09c41fd83f9205e25fc431887b05222aac14a8aae90f7076c0a6827708be113c1fb801700520e0438d80e30b061e542b181a890c7076c0a6869f1f45216e539812f066e223442d8c0a8d3f117c014814913c60512301c6030f8e1eec5ac46778b7e09c415c871d11da2acc3dc8a9b0052076c0a6845f04ee0e040a483f70d3d06c613b838103b616fc13881b105a21e520d8c94905721c744768029029a117c0a483f7002e1eec5058a8d0aea037416886770362277a3ecc0e309b618b239bc72f0e9217c4597462d83b6053400b802901c61c6c2df827704e21e2c2888749141618b454d436f84e209dc2df81db0f7e05341fb873715661ee454d8575152a032c1628ecb06aa0dbc53947bf87ee17c46d88aa70d7208ca39bc7490e5e053422f844f07f60fdc1fc802916c62cbc38d8a950b06032c7d38ecb028a0d543ec8a72898f09c41fd83f707f21f4c3dd87d1098e1c6c275857514162c4439787490be22742263c1db04ee131c3ca8737078a1e1e0ed814d08be00a42bd81490ac625fa39bc1db07ee06a413b83f71dba1e540ed814d08be00a40a483390706158c121927d145515ee1fb81a8898f076c0a6845f089e0fdc2c184c70af63b2c1b0834f14de29242e5897e8af7053422f83f700520f147d381450fb215ec33b8a49019629e233bc34f0ced15ee4e180cb1395131e22f844f029a160c1fd83f707f200a43c382c5078a1cbc7d3902f16c605142f88d3113aa04bc54143c595e2032c53742c587f60fdc1fc8d0d136d087e13881db0b7e2aac10f857515d2053413b845f07f60fdc1fc802905720e040a48a87069e0b141e28993018a34345b18eca878b1c7415c83fb07ee0fe48f38b631a66053c68642c5829a005c01482c501b90e0638e874f07021e32162c21f029a117c1fb802902922a1c1a782d11e0604bc0d889d884f7053400b802901c609ea14ec2770f2a076c0a6802b002e00a43c589730e3a038c13d838303c509ee1fb814d08be00a40a481a8843f053422f844f07ee005c0148a0b162a1cbc3a48a1f0be22cbc38d871d0b06038c5748a670ab6082e0658ed883b71efc263839303b624b42df827704e20fec1fb829d0c261b9438c8dad052215ec5338b510c060c1416286950d3621ec50d873710c6082c70f81d51446087c5438755078a05bc1a3420b83da0fdc13d820b1dda018425084428af709dc1fb8271053a0fec309871914410a763df84c70726076c49685bf04e20fec015801703c225ec14e87c714061f4c1fd897b0af6285c454429d8f7e00ac00b81e303c2131c1c981db125a09dc138887d0af60e6458a8a1f053a095243ec3fb002e1efc01581e112f6131c59c81e3072616fc13b82711b5a0a4414e86d90942353a3dfc4c7144d1c861fd83f70e41131e13b802b002e131ca62870d87f60fdc5214577940e1f543df8b1c898f0c1c13885770726080c4fe91e303b6153c496896b0f961f34263457783b6117c22790b713d21c5469744c794c62c44592870d058a15dc281887d15ce2bf446684af098d28f601580171b22078a513c39303b624b413b827112ce1f1c4b582710af60e5c38e8a75141528861c987c712d5287e3ea87d31689285e30f8b0c9417282c58e87bb1629282e3e987c116a927f649681db0af60e4c1388a0513f9281e5a687c1162127f650087d513e922a658487d3165118b63dc8ab2872716fc4a442d3953e0fec015801703c225ec30f8aa283b724b42df827704e20fdc015801705a60e4c5578795072e0e640ed81e30e3227248f1878b1baa2a9a1c9c39304e209dc3ae85bf1b5a2aac3e28a9b0f5e))) (q (ReplayFast.packedGroup 6 0x38e4ad894d07fe2542065c0cb02122522065c1ed08be113c065850f0372162407181b301fe1bdc3f441b383d625ba07fc3e1069206e4014850f0376117c0d9814506461cb400f850301fe0c040f389e1128a0c1c014801701ba117c0a281db138625d44d08a53025e03145f241db856600a400b80dd08be05140f0820b043e157c4c089cb15b20c240748c09075e076a10fcc0d025e24c20f0c2b31352266c4b889ab075e0c240748c7303b71cac7e440e3837200a400b81bb01ba117c0d981450b6a18cc14e40cb83da07ac22f83f908ae032c17c82f1077e0ef41dc821f07c22c7454689df0b5e1c5c27b8a6f160a0d5c7b340cb84f607b419183f5002e00a406581db071a2d4c071838d03da26e4014837d08be0524149834904f6094c1a78323089e0fec015801708ae07844bd89e90db21b9413e821b03e22fac62284a50b1a147c283829514b226bc4c3829115e90a5614a855d1866082c60a429592e226844d489ab01924a62149c45f089e21e20edc1ed03b60e2451e41db83da09ec0ed83070745076e14a8a3c819707b4158827b03da0c8c1fa845f089e0e345a9858712f226e419181b104e22fd4467871301961f244d981db164a111c2ff8eea81972c444d780cb1612111c3328eea84f707b413d846108ae0b2414986a7065200ac14d801729890b260f682b1860e28f213dc1ed0056005c1a7829f0542077a0f6c109129209c44b387c503d600ac00b801f005225b413887c5053a053422f8029036606ec0a2893112de24a40f6827b128907b613887c312c60acc3a2835d075e0cdc44587250d2a1a6c4af81ed12790a7614e81b912590a760158017003e00a44b6429587720c5c1bd83f484f70efc4f041eb84e207ac75e421f88c2117c17d83b918a507ae13881eb043e143c14a827b0362140c28c8b0115a20ffc596832908322cf213dc2710f6207ac10f850f0362140c28c8afd159209ec194841916690a5657687b115cd087e10f87b10f662c4210fcb490f7a2c620f5c21f03d6147c28c8513132e141c58c830715da2c04535859501d60324184881911d107ae1a7821f03d62b4210fc34f0be2087c3cb82710f660a54584850f056214741a78a5d0a32143c00b802901c2143c56f898901922b042818af7053a1064341429d87ee005c00f820300f2413a14ac74304e21ecc39381b10e0e0a7428f85190a26261c283830715ba2bd414a8a58853b09c43d9821f053a0b241698c4115b90b4e28783fb0c7627c44bd862115c50b2655f850f156d0a763a182710f661c9c0d883ff053a2afa158c72d08c2117c00b80290a3a1c5c597875b06f606e406e80fc853b06c41ff87070a3a0c1c281897d14a22aec14ac4af056217ec37082c8843f1e5c08481b104e22abc16987b10a1e2a9c54a834f0a322a7c1ff8a90821306c413883cd02121e5c3da82d30c0636dc28c850f069e2b4457683ff16590426084896a83d72cb40d8842507fe2bb438a89e90e75042613882950212183434d821e82130a544f581b10a1e04240f585190d360e020f5c10904e21f2c0d8827b06d1042613887cb07f60fe48f18713065214741a78db715ce28044c78b350a0640bc384830d0e5207ac57e8a8301d60acc1d38351109221d4084830714c50a564f5827103620a741b7850f052a0e4c6db8519069e0e021c9c2710f9606c423084570a320e4c194834f0d4d0e4e1c98ac913da2b0434a8a92872709ec34a839307fe27e43178b2087273bd457142958362478c28c8381052a1b944f4438195aa2cc41ff8af086df09c43e681b107f6183451b85a707522bd4395836f23c60c1c4f4897b1612296438a8b0d05620c1456e81ed07fe2afc28f898701d64de21b7c271043e0e04306429d93d609c43e6829d0c1a087c51b89cf06de0e061c08b09069f0d3c68a438193ea1a543118b0c86df0ea413887cd03620fec8f1830713d225ec5848a590e2a2c34158830515ba1ca40f683ff157e147c4c3928b01d23f221b4c51915910d3e33d870c853b27ac28c81b10852253214ac3cb28190a46075850a84f72c941ff8ae684ef0fdc1fc872309d5032e52c80cb15b9082e5bc8a53018626020edcae70196298a0d8c27107ee09dc2df81db029a06c4105827b05220a5414e82d3072636dc132834f16b21d8476c850f07890d3e13b81b104e2082c14a83931b6e1c341fb826503b60534148829d04f6117c01487b5075a29ac596830506c20d3c4cb80c31196260c44d857b07a605140c68d651cb50d3e0d8827104160a542df851d05a718345598aaf0f662a6a14ac291041606c439681db029a16fc13b827108be0fec1fb83f900521c4414a82d3069e2cbc5b1874f02920b121a7c5f10aee1efa169c5dd05290b1603e8ecb02aa3aca14ac1b10e220a440ed814d04ee118422783f708ae1e543c58ee903510a4613d81b103b6053400b802901c5082e0d883070362076c0a680170052082c071c89d01c5082e2df82950522293455781b103b6053413b827107f60fdc1fc829d135a0e7c8178715152a157c105429583621c4445388ec852306c40ed814d04ee09c422f844f07ee005c014827b0522145c2c480e3058a1f2c14a82651efa157c57342c583b6053400b827b005206c4148851701c6113c22f858907ee29ac57680cb1db2156c58c869f0af50a4614881db029a) (q (ReplayFast.packedGroup 6 0xa7e188810c853b01c4065839914d10366012829d129203644ab429d80e21c44142c1b512ad09fe49c828512c509de0818939069a2512085c0391321032e01280cb038d041e01289488197032c038845f07ee00ac00b801f005224b44b68107036a09c43bf810b0be20b4c13f896328c6366c65b86bb00fa3442085c02b0052005c00f896d020e06d4138802512920d2403883fb07f21dbc476872d12de259c1d68a9712a2047413b810a836b00944a480710faa1f044b181498e6e25ba083c025129201c43bd871104e203663e98966819701c422f80291eaa032a06ac02b0052005c00f896d00e2117c1fd83f908ae23b437e896f154a024441e40cb938224b2012c107019601c40158017003e00a44a88149004a03544e38317072624a405d896f01b20e141fa89670fe21fcc4b1896d01220b0c4a984fb0c7a253206cc10700e2009418b839312de271c0a480cb12a2035406c892d08be0fe422b82f9077a1c3c9a381bf126213dc2ba82e312a500960a480710196254438d80d9125a041c227801708c20fec0158025003e115c0148941021615d44b6829d036a0bec17883b91696251412a83551b2a24e214ec02b0052005c00f80710196254406c871b021615d44b6854f12821eb43f0896f012224341b341b5829201c406589510e36041c13883f505ce0c8c47689670f7225ba0a4c0710196254438d801701b20fec1fb802b07160e3c08587892a39042e1fb801707f200a44ce84ea820f0fcc13a80710362052c085871b11da25bc083814905420a7c138801700561ee43478966820f041c4ab41498292041c13881b512ad052613a81b1029601c4085871b11da25ba083c0cb12a2052408382750362052c038871b11da14342148ad48293036403883f70056005c1fc829f0542042c2ba871b09d614441c58aa0820f09c408387b707d201c414e81490f290a7606580710aea25420a4c2750362052c065807108c2113c1fd802508ae05242ba83b71695052613a81b10296005c06c80cb00e2117c014829d15d226a428e85ed01ba0524319429d8362143c28684291599041e0d880cb15ce14342148ac881a7034c08341b58f7a258a085c0cb12a1041e38d810a81b30c7c0d581b500e20e440a680cb12a20a74494893112c6036438d810b01d2250405d8309020e213448983670f5a1ef464d874912dd0d9e038827126e21fb44b3431f835606e40388391029a032c22f84570fe2254414e8931193603642be874f0e922504409894512de16bc49c859906a620f2085c3f707f215f427540cb819601c41fd802b002e0fe400f8029021609c418f872f0e920efc1da896d0786258c1b387cf0dfa0f4e3888966878701c43a4872f04060fec1fc85f10d2a1bf44af87111a4d0ed618f810b0196080c25f83b512c60ebc34a89a4876b01c418f83bf02161d2439780cb04060fec1fc86af06ce1bf438c871109350d9e0d8807105ce052c13a828307ea0e3c49c431f821609c4038896f06ce258c3db831e86cf01c41fd83f706ce1c6431b4367897e042c1b38957075e259c065863912b50ebe0d8834f0a32038a1b3c27100e21ee418fc30d12cd042e06580710fe21fb453b89628123024418f40cb926a01c41fd810b0be225ec3f890b704e2259c1b380cb11d90d9e4b78beb0f7226143458956821724d4131869700e211841fd801f08ae1f8493e9243130a042a084c23f0205032e038871d0e3200ac00b8999071e078a038c071002e007c480810912d6032c3658d62812316342ca809112a50d8e01c91e486af22b49c3410992c60d5c084896686af01c431f8934863f1664498426388c2005c012801f08ae00a40fe884b0d4504264b5807101960ebc1e18d6280e301c41fd810904c6258c4b386251aa1042608481f100e2256c18f89630c3a257a18fc3fb0c350c567178f7685c7167c56d410b92f61a9a084c07108ae118408486a680e301c44b540fb85da4db2038c0710d96032a048c3f901f613da038c0cb0f5a00ac00b801f005202443cb8071021617a43fd85130a0e25b44a889530b2a156417188e30b81042e04883fb12f617c43cb8461002e007c22b895f129a358c03a810b062a0c94356431592be1e5c1fc850501e610644a9410b8e5a111a038c0cb07f625ec3fa84a501961fdc3fa831f01221d0c3d685f107ee00ac00b801f0052110c038806112ce25b449483150e02242c488888920660d5c1da8931127a0f6408589528123032c1e9809080e30fdc0388442812325bc06587e30d36259c4a4893d01220d9c1b1893903a62502252c95f129a111e315896687a71f9c4b7426388c2113c1fd83f70e26075413143c5842a358a1e1c017003e38dc03b43b78e5a2ba21d7c5e528c50a0643782808417092c10543a3806a4d5a171c7b305c50e7e0ba8c8487270efc5bf4385863a0e121c6c251258d0e262e48cf286f710fc7a3435b86ce0d6a1b7d4dd00bd0da601c840486af1ecc1db435189164ac219bc4891e7d0ca6236884e861b1c441e142d38296355a164cb651941032e3ae80ca85634be4563429b884e45da14ac4831eb10a4e22c886a8523046c9f4427b9f6648fa10fc42929f9082e01b949083db00dca2641eb886215a20f3c47b167d078623a8fd883b711d471940ed81da32ea0ddd51322a106ce277925e82130fec4bd40ff8362) (ReplayFast.packedGroup 6 0x14da2acc6530e05155e88686168a63137c95f43b180a63edc45680970762480a28ec8c3118a2fdc48e8ab905062a2a18bc249062d10e621c8ea48a3302f400645119dd63bcc46f8dc31ddd143e0bd901a8a1719644e845058bba1482281c659159513d66028e8089e338f498f8e2c857b111c15e44c79db238ec0198b931e7112be3148498894b439c76e44a38ca6128c9fe42c380a60b0a250c83f289d127e9ce8f3c84e31234138449b9bde38bc710447fa74e525a234c427085e38ea230d28d11bd111e246844688bf15141a144578b6a3672227ce6b1a563a12223c5450cb60d0a21cce2f1ef9106627a826687f70fec71f44098ca645621ffc8c31182219c7db92a724060cb4a6043fb9d2e44ec79e43f9852a118c88f83f9120d0d56394872b08350ace059870f06a908d6159823487f313b40bd92a312d2480a1fbc48d25f22a921fac0070b410f6621f87a1120e2f7c2a2854323890ee621f804107710f56517922487a708fc04443c5a21a08021e1c48d08f6021c4f288250b6a2f5a1dcc4df0242289403d911103ae03821dbd11114d90ed6129847f0d190ec60bd82570ae5005e00b8d44875f005c33a43ad802e10221c9c017159d028e00b80a281eb005c07a41ef802e07ba0fbc01703ed03de00b80f68723005c741438b802e425a198c01706610e1600b8cf68703005c34e4367802e1d2a1b0c01724f10d5600b8d96869f005c8dd434d802e3f421a5c0170d210d0e00b8468805b005c016432382c2058a18fc43f2319060e00b868d0e96060a12dcbf72a35058e433893b1ffe04cc87391f9254e155c12d8162862f1aec0d243098f120bea182c251042a00f4a8442fb88f60bec11b94db25fa279c90f86af097e16d495542fb8ce6230c40395290d5e16d4a8742f985760222171c8af07b60da216dc6150c46452435342bb97ee0aea169c653084e11ec403935d118217e48a593cc85874b9c8aa42bb91864b7a150c6530d8a0a5214fc75906890a7600b8aeb08e2124403f8413082218242b7856b08710256026853b112e172488f817b09da02544b492a2852f1cc4a5742858b2e4a8a13fc7810b0909de1df87e124f909c63d08c2e84c7119c2298fbc830f061c298885f11a613c20e5c53b24a906d667c804e8363058447b41ad8eee0504847418383be07740e687230df905260b293f8828307d44fb410d830612140ab8fb8820f005c0d682970f5503fe18783ab131900a623d8029122d03ce38984dd2731038e39e907681b3127c62e40d7806e01f404540d588d610ec96c40d192662002048c42d0396162a039c031183901c61248ebe805711eca9480299cb2107a012c03901ad007e1f68800802f00940158029003e005c4a880250be201c438d88ed020e00ac4368270803f143c1d74017820e00940158271002e007c1a78072803f00a401284a1097e00ac07f4017897e00ac0d880170052007c28e809101c5007e00b8029003e140c0688091097e041c01581b104e2256c1c083ff0f762b32068c02b005201c41fc87490b450246083802b04e201ce406802500e21c640a4401f802e12fc012802b00520ebc29340178052146428d8071002e007c38c895a803f041c012802b04e201c41fd83f7003e1eec31b8b28803f00942f8807111da0244598401787f60fdc00b801f088601cc4bd8b6d12bd0246012807107f6210a012c02b04e200a401280711292258c13187d112ce1c4447682f10ba249f2015c02900e21f7c3f78262805300944a4809100e200ac00b801f005225b406a82710efa034206ac071036a1f4c1e940d1812201c406c857d12a20fec1fc82710ef21db40688941060a03541a589450576050481786fd126225bc399872d12a604344b340d580e202443b687790f020fdc06a40d9812201c422f844f07ee24b42c1871b050a09c43c0876d0efa03444a0836101ab03546be80e70be2052ca3189630d76027a068c07101221db43bc878107f60fe415c86fd05de345c06884db01a71cb460040d188be113c068881481971d2438891368123009403883fb07f2024413a894901a61cb4388828504e21fac3ed946312de08cc1d686fd0e821d3c4a280cb12820f1415680d903b2256a06cc07101a61c4414282710fd6258c31a893481a700ac0148017003e25b4012894904ea01c44b387d304e2034c4a082b90e3a23b436687fe81a700944a4896706221f4c03893711226227c7ce83d5126225140a0892d06c20b6a065c3d50f322262048c0251292009406c82710122520ca3180cb00e2034c1cc80f30206027c4b186bb01ce01bc3b540f380e2032c069802501b209c4048948301e609dc3b58071073225144b1874f18e20d0c388895b0c62259a13bc2bb128903ce048896301a60d2c4a081d303b224d431a895a81a7009406c82710122520c03883fb07ee0fe413f82d30ede1dac069871d18e209da069c09104fe009406c8271290601c41fb82d30ed600ac00b80d30e1a078a069c27f004a09c403883f705a600ac00b87ff129e23b2048c0d904e2032c03883fb0fd61f74083829d12f60a84012807108be0fe422b8091028207142d780d301e6259c4b7893112a20a7c4a940918056005c00f802912da259c4b78945012225041d893708543075c5b7429d853a01c41fd83f70056005c150871d0c6e077a150c29d2759)))) (q (q (ReplayFast.packedGroup 6 0x3edc7e08257296a2402227c2150d3e113c0c0c4db0301113e34f824f0ca61b2464a82f9849e085401f81bb12020bbc6a1400d801a0c7c26a82f90c7e05740ab844e8a6314c455642f9a73a0be226ac2f9001a0c7c26a86250c7f39947a54625885a1894763863f1e1611ec0449223104a2fdc35788c30cea4cfc7a785b50c1918fe09086908c4b11ec4d3936f254a16d42db86af104a18347a744d5973a0be6037800d063e0be4a198e8085f30034732806f001a0c7c26a80e705f2039c0b0863e85f3091417c44d5801a0c7c21684d5029a1a0431282d109be048406f468180de057431fcea51bb24df2312c06f1cc6347c9be44d588f61352274cecf21f61da226ac6c10476488a1e9c16107a50ed68a684e909aa46c4239860f0769127e9be86ed093d16ce342868d0d5e08dc911449fa6fa12441c891c10de220842a643f582c205740ab80e71dba4abc78a429b82ba055c76e940f1e2903060b0815d02ae20f452f8eca801b03040068f3d273a36d4037937d1d2d0036060800d00de00fc030842d053635641fa8e79093e3afc0b98119107e04dc081823f0b661af40278409177a3b4a2d9c47b25f6488c46081551f6e53c477b449f8ca611ec01b849f0206056c4d3936f010a16d4357882517ee183433a8f3a893f094c64a86af0c4a4dba1facd5926f90a6e21686c125be230c4608bf7115a4e741fa829b039604640b9847b093e0694000841d09da1a6a24fc237048a1c2c7428d81237d0fd614d813703950a6e01b917a839734349be8e5a8183003424f83f50a0254cc06080e702b605542d940c19ae214040a68053084e01bc01f92311d8e01f42a08601274e20ec06086bd009e072c8788f4f097e441a060c039084e11ec97d946d0536230c06092488b673bfc8da8ec687eb109c17d877d061254cc1fa449f801a124c24f942709e9127e21382fb0efa0c24a1383f58206013c35e823f29b500361fa800d093e00341fa806f085a4e7479c863f1d7e16cc35e804f0542282479d81030cea058411f914e8b6710b431f8ebf00a6023423d92fb125e49cc01488c109da095c30a8fb7240616cc0818161047e488a2d9c17b1b4604646ac8d2b1a5a470c41d87a90b6518fe23d815d254a269c9b788250b6a16dc357860d1e7500361fa800d2a6614042138f4b10a64584227c1611dfe3b1c9578102801b54cc2278039084e003435e821f009e4c941508237047e3d243218102801b14040a68039084e014c23d92fb24e6536c913946d1186087411f85f9097e0034081868101823b0a227c63f009e1af4227463f8a0205840818253084e45841508a090c6e18fc76245559fba0da2227c501084e00e423d92fb24e6536ca3688c10aaa088444143f580de11ec24983f509ea10b4a1387011d2d0fd623d842d07ea1c047498e790d824b7c4618bf7254a396c08c823b244605840ab844e8e034df42488dab1ab22084360823b1a66055c91143f5885a194c23d87010e061b0435e8e7d009e458472b8a090206058474389b5253a187425f8825257e3ecc4568e6707ea107a381c6530e024beca6d81e711860f6c381823b1cf91c0e8b081610476040c72b811908011c069be849125ee208435792fb29b6230c5fb8701253e08ec6b34701847634a237fcef71a56040a37ec7890e7d139e99e935519f512f626987691d9e139a1a7c53b08e202041a78f0709791b8686484e5146a05dc2698d69075a146c308930f0b051b6e238854102de4a4432c902d185a499224ec4e5075a127230fc25329fd0ad65ca8443229a183c2898b9b0c3e2e8211ac2b504691b568c6850d229919de2bf90d10d9a0fcc2f49483210e084c519459b8cee4cfc4608fb7115a480c2cd93448cef16442c786768d3f093c36486530376085437186ed25ee48eca35878f13751a7641d8062881311d436284088d3717746e682b709b61df43c182cf13ba149234bcaeb008e4d3c8ed923c8d2b17443d391388d23137c9814141828207fc36d468f8a9645ba200c2d102e24bcc06f8027097e10043bb468b82e21a022bbc533266d061e1d980ef0c9a439c9168577030d0cf60b3833d028d195e009934888bf195c22f46558caa476a341c1e301f60c622e2c6c1173d006619880190b8916ce24685b308c61ab20e5c897039605ec2768677a3f6480a33ac47b106622bc4618fba8b3f01bc23d808713ca0f0c41285b51f6e22b47e092030b164d1412b817b0b2e18547cc8de10b3e1a922c2c8d7281601f2186c4d7020217742c28525061a071a339ccc7272119962fc8cc706d1190e31b863f9fba18f62fc83688c6f1b14682463384760422318c5b713c918bea8c83fa8c5b11d46a98e2c8c573bdc75f8e21236a3ce2312c5dd1c423cf409b92ad0daa3afa305c60b22890abe15792028c1b12345eb42859f6e22b414292028c0705340268039084e3c3403e9529031a0b842a085b5037e11340808bd48bdb440c83b45c982e60a046a045c184ea017c8b445bf82ba3ee22d3cd870d4d16961018fb724b20a922d1c491091a3a4c46f8e948b3f43e487691088b0f15041cf457d9f6e2c1a0d9c1b300f90c2621383088af702ac1614577a59634822bac1571e7115ce3b3951f14ad15c6412848d00a63edc45680972406095c0bd86a7220a403a2b7d40b1c3515ae41292a48ad305ec875455d82c2) (q (ReplayFast.packedGroup 6 0x9a446b814d1ae61abc0fd823308f6093c6538ce90d7a43bc4488ea72a5216d411f8e8906661dfc1f583a50ffa0e8464482cb03ae1e8c3cf94c3068e4e9c133426983f601c40068df7001a109c8468ca71c9907ee0fd8181881606046b98427089d07ee213916100e2423400681fb02c20a6c1348e0d06ba039a14dc161084e45840068deb06ba37c2134c47b084e01c40fd94a507f507ee213908d04ea08cc006929d17ee230c46f81fb0c5e08061348e5083f711ec94e8825084e26d45fb88c32a521544441864b0b7a16d446f81e70d5e3a1c2fc9161001a093c92e87471bd6323c6fe8df919be080420c911e80e3003423d829b00e20b1c0a683df1e723a4c7ab8e3b08d209140ad8155009a00c44f281a51db23c442da851d016606348b7811d1242168c0fd814287bf01c414d82c7001a0584716941d02050b1e46b8071053600347108e2d048a02245fb88c3001a4b7c7104071858e485c16380710536124c1ef843902c2039a1efc3df1ae61abc2868871020639f40ad81551d863bec8b7953124b90f7e213847b02c20fec6b9840b02060a0c2ad8a8521624e42163c07105360b1a18bc31709350b1e006842708f60b1c7128e31048a0ceca6d42c782c20fec11d810280e301c494e8bf7118654a42da847b084e20944568e87136a12fc0f3800d09260474221942b0a450aae7178dfa80e3235c03881e7001a0cea14dc00d05360b1c1ef82ab02ba05340ab8495008632dc08d9469030f04740c344959c0a51a475f42ab85360b1c46b82aa87bf3ce4a348e3a8557003423d84931c4230e415542c785361974006847b0926109c01c8e2f062e126c73e916103020d7472b429b801a0f7c0a682c707ea0a6c7be8f391c7611a4129803116d64f3a14dc14d00de003423d8157023610bc01881f705363e044c5863083ef10bc23d825314124f3c48e88c5092e16f46a68f168237010c6f98cad1c2601fc0c6916f016634ac22c880f021e046c053c1f7014d0fd600684c702ba0fd4a0e8ebe858f0f7c0a6800d0926109c01c82c706ba10e412980af1156401c41188c5279e0cec403435d8072109c0a6800d08f6055c1fd8237015e22ac41193cf1a9a02c2163c3df0926125421c825306ba35cc357850d0d0e1dfc43882c68a1b109c332435d84a6109c0068c5b0476536c48f835d0bf218da24ac00d084e458423d83fb00f635cc205844f8ab619ca205c47b112254a21fdd2fd0ab6279a1efc00d07be0fec20588d71c75102e168800d08f604740b88d2b01be12fc46b84931c4238fc7098a090a66390436185bd187212521fdc3df001a131c46b83f5801a388470282bb25490f7e21389b5097e4d2c00681e7084e3a1c2fc86af09260f7c038843904a61a1c3bf90ef06b90f7e00681e7084e3a1c2fc86af092608dc03884390d0e1dfc46b835d9c4a1b0c727433b8d8238920c0c427253a2094414891d07be3a1a03dc23b1c0101c62139161253a2094414891d03ce3a1c00683df0d823802006c00d1aaa01c2006c07104ea2d940069147042a1974249833b089e05341ae8d7702c2055408c88410302464403d801b00b2015c5df8f11216614348e5435d849a537a19dc00d00e2451c10a803f09260d7422783f5120235dc162801b02b6058476c8f6d06750fd60388053042a09349ad8a650d5e095c84f928086bb00340389147227611ec72d842d0d6600dca0c418782c2055c37f407180e20fd40a6811908f6018400680bb06ba0fec081816102aa061ca16862a87eb00341ae83fb0206092c1fa43fb80e204641ae800d08f6113c34881191a5650b477b92310ae90fd612d8088876f0b440b892f286bb01c41fa800d0d7602ec23d86ab06470d7446141cb9cd6503c74a4187887e0eda038c00d0816003435588c11f6e230c35981cb00e211ec732843f1d86504472b8fc12406061c49741cb80e2113c19181cb00190c8e006847b07f6003419186aa86bb09245fb8087000a219c49d8fff254e0d740b14323801a09244618bf7010e001435d847b1cca10fca0883231cbd113e006825b15110fd6006847b085a0aaa038c00d07ea01c475f840b806e11ec21686b328310fee01b842d062d01c60068071039711ec118407180e2053401f83f5039604d475f8e791ab2057403e815b00aa3ce42a08103274e180441d890083970fd4006847b085a0c5c01b8d0903950fd68a3800c85571aec124922280e310b4006847b0d6641d4a1680712445047e731815d1d4904562ee92ac801b003489d844f2a320454155811f07ea085462543f5829a08540378db504ca210481b801b00b2015c859411f829a44eca8c8215023e04648c8807b0816485429842ab822a003489d844f2a320aac732821504ca3b740ad946b01cd0aae006844f022a085489d951918ae047e1fa8f7c822b0aac73281150556003489d806f089e546410a803f1b6a099408c8173108240dc7b1801b023d04561558e65001a44ec037844f2a32085413a803f00c211ec24983fb1b6a099476e903728d600dc08a8785084a488c40b859e8c4b230ca82860c89ab08fc07342ab8556355400642ab801a44ec037844f2a3208546da826509aa40dc420946b00b2015c83c80e70f0a525c15580891e2a095ca21882489ab003489d806f089e54647be82651b6a018413a83fb042a00fc76e92a5104a) (ReplayFast.packedGroup 6 0x230445693870c2a539411f8e84823700bc217804d0062019c0808a8b040605340158071058a046c742815b1cb5046e97f818d0026009c0de83ef233d04562a0847529ca45049888cdd0ee234f207cc091005e0f24015842f00e211ec05a8e9701f2247446284970b6a53646da81b31db903e60158265005e0134217811b151502d60178ab9046e01c423a8d52812300bc1e4802b00e2024405a8e79020605540ad8ef711c23afa048c02f157208dc1e4814d005600c4217807108f6024448e88c50932125c35785b522f63cf423a82f4812300bc55c823707920534015842f00e24f3c4c580b501223afa05ad165005d024608a807c805711eca16802f085e11ec05a808d1ae603e4035802b1122024440e8a8481f302d4280814d005e00c4217847b01f2230c22b952881f300bc6b98bf700564c94785802f085e0f6c9c88bf7264a08dc05a8d730a0200ac0a68031015e12fc05a8501029a00bc0268071234635cc76386af1e1a0314a9493270b6a206c8528e2b282902d601780f9005e35cc05a8bf7264a1354015c02f085e0f6c1b485f917ee4c9411b86af009a01c423a925d28ce16d430e802a81f3207445788c30f2102d601780b51ae61abc07c88ab10462a1408dc20328d503e601788d7029a00c46b986af049a01c4184951900de10bc1b494e70bf20ddc07c95290b6a0fa4a3586031532070c154820d1a3e2e2207cd307005d02d60388309005e124c43884f4805f02d400681871c7e00bc716824b01f21aaa017c0b5001a061c71f849318721acc05a800d030e38fc326824303020934038847b034a4bec01780371186381449d811b05a219ac0e69276830f060405a8071001a061c716824f09261b2467c8e41047e110c61c86bd1821061e12783490c59060600680b50302388207cc0f9016a01c400688c311822fdc7db922515de480c70292831c25060611d843301f302d400680f91c7e090c6f9807108f610b435986ab034a230c01b8bf7026638140c08e1309b61da47164181a44a2bbc70288e11c25046e6568cab17ee04cc9128e13097a381207cc00d016a01c423d84751be632b465584930ca60e4461c853f0a7a15043248e13227e187c7108e2d04761b040aa9222816b02d404680f92a32003423d942d2a6638a207cc0b5084e01c417d84750efa03e4213824f00720034364913f05a6128c2fc86bd0aaa394a07cc0b5001a01c418485012a66040c0ad81551c0202c4021948e816b109c038800d08f602d407c82750466109ca8c811b264a536c4128829115a401c1b4847b0c3a107c02490c68237109c846800d2a3212441368cc3046e08fc073811b0d5e0a9a08dd519084e423401c800d03ce201c46183db29ce383467a807c81f300e42498317055502d603880f9084e0bec3c1877d0ee219740378475001a1b2489f85f90c0e489c05a86bd1bf903e6038842705f61df423a8309001a124ca138def0206013c03f8391066215042b684431c4e383c80c85bb139901c603880f90236060414d807101f2046c0c081870d92194c1278dab1b5200c421788d721de053411f8f5707d235bc35e8f7f071a0ccc504877f08a206a464893a70596075c13382a4830f01c407c811b0302468c79c4181885e11ec6b9889101222a1463a881b0c3a0d5a048c0910c6a0b8a08dc1f7030e093408d807101f2235c0a68181085e11ec13493cf103624744628499092e237c35785b50c1a364c7c0426983ee046c07c88d702ba0604a0d8edc830f01c407c88d7030209a48d1818684d303e446b818107e907de03880f911ae05740b08181085e11ec02980c11afe35ec2db88df24a623047b488c4823703e446b8157029a06040fb807101f2235c0c081a90236093c0ae814d085e11ec36481fb1182125c46f85b50b7a3b6c1fc8ede823701c407c88d702c2046c8d18102823703e446b8157029a06040fb83f481f301c4046800d01f238ec23480390236546412786530d920b4c10f86bd264a393c11f82951c62190c725411b801a46ac71240f980e2003407c82691c7e124c0068c39001a03e408d847b04861934044922308c220945fb86af0c4a38f2134c00d00e2124c61c800d01f209a4710847b0ca61b241ae849711be16f471e82a11c810d7600680f90236230c4608bf71f6e4f340448fc1091a0884a098e3c84d3003407c8b9d023705840ab815d1c5a384c6a68e0481f30234006847b084e1404429814d07f602c411b80f9023654640fdc8ad0b1618547db920302f63f0412b86530d924f343528459229626ec39787491a02051208dc47b084e14041fd816122c2003403d835d2356040a07cc427114623049c8855b2a5101c60388275046607ec08d82691d2636ac46b814d218e43440cb857f003603e40c690b303510a6ea0d8f7c84d3046c0fd88d702c2055c0ae82691d0a39ac6a68e5a84d301c408d88d7085e11ec0fd826902ae053424b88df0b6a03041f4924103860634789426980e2046c2178269009a07ec46188c517ee247455c8a8b040609b4532878484d3046c0fd826911ae05340b0815702ba3a140fb8e5a84d3329c038411b83f601c40068e3b04d238fc006827504661aac4618bf7254a2a24702816102ae046c716426983f601c40068ca71be507ee03882750466109c84681fb04d20a6ca8c82c79bb2464a14dc07104ea))) (q (q (ReplayFast.packedGroup 6 0xac0028aeb012200240468359001a11ec64b895921ce37fc2cd834f1c15001604880050d55025612189590112053490c80b0800b0244000800d08f6230c4608bf71f6e480c0bd807b012a0012099c11d0d2102565fb824312b2439c044852d029a41fc058400591862fdc0488001001a11ec704813d048619348398dff01121184002814d07fe382a048c02b001222dc000808d06b2003423d8cc30122393409984970b6a025485c8e0c812b00ac00488b7001a0244726809510662fdc747856e812b11ec09984970b6a00ac00488b7001a0244726800100a63f04901817b012a22bc33a93451ca213b429d9014826700ac00488b7001a0244726800100a6230c4608fb7115a3f04901934502f613b404a8e0d267a386c8aa900f1ca102565fb800d006e4894747821d1c3648dc9604091801200ac45b800d000211ec0488833118619d47e09203092e394412b817b0b7a0f1472a4091827a06cc0408e1a8013025435580950122000400688c311822fdc7db920302f6002403d8e01267a050a004c001001202560158091001a025496f8132812b00ac048800d012a04ce8998e28812b3684000409182661aac09980010056003446188c117ee3edc7e0920302f6024404a8a89171a02d204ac25704ba017c04a814392b2383a099c1330286058a0b5d4030055050e015800d2806050a0b1c00d02c618cc09992fb0d5e000419d88df02d600dc1e192df1c4d05ae00692df1c01058e0b1813391823edc000809102d600ac00691450c1e04ca0b5c02b001a11cc099cfa91c5102560b58ecf0ed2114425b930f030d02464618bf7001a024401b80950109024600088c11f6e00347d48e0080f700dc83940018302003423d80012a36090c5fb8133011248946f6814d243237aa000c1812a36000404881810056011c006847b17ee431c00d81cb04860224912937300f5072e13a826d0afe33d45fb805f049a072c9148e8f1939072e248807f039611c437041cb892201fc5758047192e0a7409986db1bfd02460c080910d5506d68b7868f08a214e425b81878c224512048c8c317ee0604006847b012237dc952864d026637ac2308ded281e37e2048c8c317ee0604006847b030e090c8398089244a0014048807a830f01fc00088c3030200ac006847b036a2fdc65c82430266489470b81871c1106d600088c30302003423d922b21a206345ee90e683030004015800d030244cc6fd81b525f644cc13a805f0d7a19dc72a41b5801a00ac0008181226637ec4618bf7118201fc006802b2266330c2388aeb04ea017c136849109ae0d9430482390686192c32d902d036a383426991cd09ce39443eb8e1a836b3a3c67a8e1a830300ac000827500be00340da88c3030237ec72688df040106060c08000836b00ac006847b030237ec726807f03672fdc9528e0d198604f470d818707a6039a0c3c0b304ea017c023824d05a213a4a1f8609252904f64288bf702ae14cc9168ced0112089c001813c830322dc015400180022fdc46186ab00022fdc461800d02860604899802a830300340008bf711864bec19d800117ee230c006814308f600040c0882b1fc600ac006860f229a11cc25f81b31bde040c0b0818683670aec00041878ca60e448d385b2830300045fb88c30d5600045fb88c302c74bec357802b001a04c40a1d2df1c5104c6129802f8ca62ad2000c02b008e003423d8001005e2a240a68243010e4894002807b01222bac27290c911f228b42ee811d0c12034c11c4091816a0244a3740b58162055c5f14091829a45bc059818d0a5a050c196864d044501ee015800d045e380c0b0940b1c1100be000802f0486021c912800500f6003416882b7012238940ab864d01621184a078e2681230d2423d86bb25f6058c461408382ae02c203dc00d08f6380435d832325f500be5448001805600340008029005e039c0b0815b02aa393470690ad016100be006802b000200a4319922528064534701816109ae3822014c63301110006037802b001a01ec0008dfb198638a411d92251c1a0b4415b8e4d02ae02c48b784e908a218248a2400180f601bc015800d0c1e11cc129802f010e48940008091228a00ac239914d0c1e003464b865307222ad4346874d0d5e449401486150ca900be041802f017644cc04ad17b18b501ee015800d0112021401b807a8123323c6fd83b51bd501ee0178071847638a2017c60f08e6451403d402b805e096c015402f805e51fc015c02b005e024407c80b5085e2ae423d80bd0932045479e80310792125c02680710d7a3e1404a87851f021e0433a859b050a51d444384a50237206c112851900cd04561418279068220c47e040f9809a10bc23d80f8816b01c4048802f085e11ec1e48ab9029a08dc05e84990d5e076c08a80b50d7a548a08ac02f08f610bc24c802f006201c45c986bd036902f655c83c900620134217847b118623044628fb7115a3d7448e8fc124060d549518a8b00ce07a407483b30626088410e8887100612cc09880bd10090246017804d085e11ec04880f9904a20a45fb88ad123a230c9c384af15150246015802f07922ae404880f90f0a08dc0a6802b005e10bc038847b0302125c08a81e10e8e3a1474c81550b76072a08ac071029a00ac017842f08f60b1408d881b115a4e1c30a8114830300ac017842f08f6) (ReplayFast.packedGroup 6 0x39ec2148039253a26d47438825105212fc2fc88ad123a04e42218e23009a07ac54283a3117a3d0c3118101059e044c210826f09da15641838526827300040038d6104664df208dc0e1000e046c1288001028630e40b194e51d2237d401c813882c707e40d64143800244ec10a83051d2248540a6842927b5046e11980011e6e39ec21480390002094c08d8e23027305c4098d3cf104622ac057411b800235849be40e18002001c05e824f01c2000427c87471d2103863a38e5c817b000476084f91e6d001e00380bd01c2014c2418001164e20d448e8925063e390a07dc43f118d02f600380e1229a4634000831f0daa144c07d918d084a11cc00082531bd208ec8b18b8116f639243e980bc81c3001c00080e123563dca070c0070002038407dc09f02c22e72070c007000203ec61c842901c103ee12980fb088650a207dc001235603865ce815d02ae3b5c9578f0e80534b2402a804108e60e4403f860500520ac408d4007800e10948c68007187200042148e9100df369c6d2937c805311cc329849107224b2497b8c2f0ea6481c8f6854c800f01bc3298001000e11cca01831f0c1e04c455a8685013e08dc3ae80291dc2390c0ad90708053000404f914d097e11cc13a816122c600a46fa882b07223f8c8d240078002001c74d8dbd1b8208ec8b1937d1c85001e037800101f63a4400091611cba047402180390ca608ec8bd92fd105a209441484bf10d2224c7d988ad200e43cc1b484011cda027c0ab832f179216840058db3088a095c05480071d42185c070841f083a17a474e861d0c46165c60d81d317d103ee0378653000212440a18139088617a411d91631c72458497e93251c0e12fc4168825105204740218a0921e621cc4348fb3115a401c291809f1c2a02d41b484ed065e03ec222841a827301bc09c414380de000409c84430476458c71c8e4922c24bf499286bf1c0e12fc4168c11023a010c879889304a6385404f80b5028504e6329849125ee047e1c2937c80df01bc214806f084a00048c68c3928223a42037c11f02720004a01806f1d3637d40b18e5c80df453425f84730d8a17c413a8001072214b411d816b0012094c04f81811c863e2c103806f12490606000809f04ea05848b180291c9220ac3b294bc82d7458c659400988e6124403f860f0ca61a341b3914d099a011c89280090305058e58b92a482730c7c08fc6c5023e000409c8163013e09148b18e431c7239248b08161264a459c3b283d11c0e20b47228893281e41920b1c0010476458c7218e3922c24bf470384bf0d1504e622180010bf219ec4e4823b1826458c7218e391d0e157c97e411f8002047c09386c50be204e424f8e9b1d223a848b080391cba08ec8bd92fd105a20a425f8893200e4afc2008e6d013e055c0a1c32f1b6504e636285f10d5e113433f81391d363a4475091610072397411d917b25fa20a425f9007257e23642008e6d0582027c3b291fc827301549be8ff90e62369c12b823b007204e45be413d8dea1b942754139847645ec416887310160a2431c86230c8a309208fc5f1000217e433c811f013e091424f8e9b1e023a4208fc6790bf217c4093849f1d363a448b08e871cba055c6958e6c823712ec01641158732512207dc61d05b503e630d8094817b014c2418b2704ba0a1c41b883510e622c49f0828a812b4f64353407b892205c40cb85e7027101be35f83d1103d00be23783910d8e0a4a015c7a10ba616ba006c035241a1012004c0fb05d207342fb86190632078a002c2f713ee27ba000c001283600ac00080f9000a2ae4a01823f001900160158005005e0004217847b001203e405e84970b6a0f240a68aeb00de011c26b8585104e4d3c68f90cc800b000400480f9079200140178c33085e2ae423d80bd09323bac0188497009a1af47cb8dc31f2619d42cd82850236221a017c02b000211ec217800901f202f424c86af157208dc017400980de00ac03d8009012305cc08e804708e2139441f8b1f0bba034c85283ad17f50026004809100de00140008ea5058e3d2a048c16b00f700240028001005601ec3578091012a235c03e811528163d2a04aceeb11ae43bc35e814d1de608fc2ed827f01cd024645b913302623b0c081815b11ad01ee0048005000200c4026842f005611ec9da89190932069410188c31182231411b88ad123a4a8c03384ed00f6024403e8095022b502c037800500020b1c75240958b0a3d2a048c14d061a3baa03dc8b72266340c76181c90a310026a0e8000800b11ec000842f0062001446b82430c9a41cc4f2855310490016000842f08f600ac00280f911ae2ae405e816109320454004807b116e003203dc13302050026000842f08f6001407c80bd092e16f446f803119da4a942a7802b001222dc2888eba80130004217847b01f202f424b85b51572126408a86af1d8a0fe40274005800a00aca01800902c2003609980e68013235c0004005800a00042a7802b116e235c08f815d02ae43440c68eba800b0024357800480130004333802b000200c400486532a622ad2004cb931d8d00160378001006210bc015804708f64ed448c81a5040605740ab8237047633fc7578ec71cae0204307914d08e6194c1c884910a92060a000c42d01221aac0488001001a11ec4618bf700f6025400088c1115a4d1427688c317ee)) (q (ReplayFast.packedGroup 6 0x62087c04305a205c408792f0803311d400c41318b7214bc63e411382c2055c73440218d8a1dfc45a4009811609ec412400780121b24329816b0042000404f8009049e22dc3a38e9119c6001c0dd823f0bba044c6fa844302623972010c18100121b24329848d25ee22dc13a82330376001c61c847506c2039489f931100421d243038bd88303002412788b704ea08cc000800708ea177489f81811872044c0c1816924b607ec8b584bf11464e446d341838bf2060c7438f0f1c723dd458d8ed68307053403e8d1322d506060dd812705f21ccc34d416b96ea001a0a9c4c51cb9050e16190c10006450a09cc535027104de08e80ee823714dc44a8db281c301f40aa8eb48013038401f81530286046c00384750002194c73285dd024e06040048e911d3a10a409b925b255a12fc984809e826f000472e8e6d295604dc29a929d0bf2209430f8fb323ea027a004c0e1000e054c01f812703021774732811b08ea00040b5925b255a12fc04f82451346002476b418182e64dcc250869a82d703840038e65023600048d58b9d1e1e053c76b4163806e522a0a9c143023603840038001263e027c12285cb0ca611d41a68ddb06c2399481e8d7502a63a441628b9c82a7123429d8aa50ca611d41a6836100024c9441282e5026e054c2fc840882a7338434e8ea08287046c070800708ea0e4429e91c109222b0c0c984f702f615fc17080550002049c1c281890d364df49ff8d13288a34ea09bc00129563cd208dc0e1000e000408d8e651e6d046e0008d6101c20184164800708524df473d805302363d0c03082c91ac24df473d84750ca6177409b929d264a05348b5861f2a4104de41288291f6e401c8aa93911df212fc92d411b8002038403082c91ac24df473d8429000e11d4329848d263e0d3429d85cb013e3be49c7815523ed038600080e11c46046c79b8443000e17740898ec1026208dc67c8137226a4a7404f92ad00f904de2188031009a20b4414880b123a401c1a083a327220da408084bf21fe188c520413188620134992895d25fa4cc441284bf0202031445685231d0e13b43118420823744cc00340e18002001c08d91331c72110c0988e0701c232c465984750ca60e4411d852d0a7a150429f86491c2a187c5ff832f013d04c62ee8dcd056e047426d877d0cc1046e08d80070bba04c409b83fd088610ac00384750002194c4a58b9506c2050c58b9135253a027c5b8807c8287000472e8ee309060a1440d8924826f11d400083910a8204dc03e8b17253904e61978bfe826f333c8b14131800204dc04f824522c5046e00385dd022644cc00384750002194c61c8ed70886249440e881b17ee046c7488b951296120c14283611ee9046e23a83910a8208ec03e85f48227177423a84db1b9a0adc08e837101a61dc43be82b90a7a0c1c295860b088503ee2be882481df094c1db80271bad03868d58df4819706340a440bd82c236ca057c19b120500260ad8b9c800f032c0008009015e390c01880bd1dc210c40038f41116e093c7b98b69029a038478c81550262027a070c001001202bc72184310196001c7a088b71ee602f40708ee08197001c00080091e82329c74d40bd8002002405e8e9b015e390c21880071e8222dc1278f7316d2053403e81fb1036228c1d180c5272102f60008009000e329c7a040af80020024003869f1e8100a6018810c80130024a018028801300240148007116e11cc24180011d82057495288251f6e3f040578ef907160c7c7a18e2308622cdc14286d5056902be7d9853322be054a014c0090052032c05e844318721b240298653000202bc71c803101de2a2c7668203020234b4127809f02c208fc59b8629182103be000881d10362fdc07d8ced1e1d02be3648653000202bc04f8161253a3a1c41285f90d6e4f32057c0390d920004128817101de02bc0ab81311c2902be0b88039015d03ee7db93cd240611642b440af84a202bc0fd88a281df00e494e821f17890386021824f00a602cc0b281fb195d032e05e8c39088600a436480090002032c04f816101c238e459b8c2b23ad038600084f916d2381a065cc3908861b24000825107d2032c76b8e3902ba4a948eb85a51049032e3648053000200e427c8e0716d205340ab8eb503f6206c4518a8b27220da4101855b0bf243fc0ee8c5d18ca315205ec69f0053002400380011e6e10a405e8e23006a00a45b4814d02c2027c1298130817b00040038f370852356c6af800900a6120c0148039017a027c0b08fb9253a26d47438825097e17ec7db88ad268a03bc95f8ef922aa23447ed40bd885200e4000825302e204640578d2b11563be4579929e8053001c05e4009819622dc00080cb000e0024a018ec08013032c2398007000239ec1c8852d0012027c0b092a510563f8c307914d097e159c3ae87652602013a004c0cb116e001c065805f0002358400483b51d81002600380011cf63584065805f0052094c0044029819611cc00380011cf60e44296865301c203ec02786c50efe00a434240fb8b7247047a140e180824b3c25f80fa8197000408d809f02c203843648001013e093c06584431872329c7488df51d0e08fc608863512b9032e12786c90ca6000489d82151d2210a474385f922961a1c92681f90d46032c22540e18002046c04f816101c2001c1198d611e6e) (ReplayFast.packedGroup 6 0xb240c08ec9030207be24085e9024e3f8473d805302663b040ae90fd006e3ee477c817b28ad060679b8e2f1cf607bc0c04225889a11641cf41ef82ea178c1f68a0f02f6486c73a41819e6e38bc73d8f41090a00e4029810d1df217a4093945702f63ee40ae92af1d81025600f82c928fa000404a8f3702061204a0592631df102560008f370486040c7a0816101121d9c04a8fe11c4600c4414891d104a22b44168a29090201340f58fcf086247bc338409582063d040b08767048602244158fe3280a12fc41288ad1f6e20b4514852f012a39ec24281811c4630dc2cb81d588624a8a0c0ca250bf247aa016cc6f2649007e0168181003e06d60008f76803f00040f78181036a00b41648f791c72092455c8825003e3c3c32687d6803f178c0ea816911c215040c68c831dae0894878801f0a2e515a112c249013e056c12a875517622ee42cc8bc083df00040f74217849248920f7c18103dd08369b0882515dd060616481810419083e5e68bcb0b2a2f42106d43b1c5e07fa0dac02d059206d41068f7d1f0a3ddc2f485b70b8908360008e2f036a07fe8d58e9e83f7047469580e683eb14ac0fa85288133439c12e8833013107d625a80f6836b00041249441036a07be01682c9090201bc1188e90836b07bc717802d036a00b40f782c904924c944129413088607d432f8c39123d07d661c8b9683df00b41648f731c7209246078ab883c714bc124932510563f8c412816b29920bd40ae8d89098a444a0b5c5ff02d507561748e90839f209441594c91fc6198ca0241b59ee6390c22d8e9a83631c3c23f414782e229c2016c001005903362f1817507da007c8c590f0805b00b47c880cd1f1237446cd85e321723b94170809f048a056c8388e651c8d033601680cd02833f8474f80cf973a05840ae815701ce3b949578f1c819b45c4723402d8d6a00b40668141013e091c164941719620244067414185c2505c72440cf9c0e027c0ad8255177605a417c8e14819b505c164802d019e392404f8e4314aa058412385e9028237d40448b9f00a620b4412882b14523edc4568fe3240603342cb8425083905067218cb11966027c52a8141036a362c70a4141813e390c3b38161048e381c01b8990819f04cca0b8e431c0e092417d40cd82c20b92016c6b5005902560b093a10361007e2f18781003d01e60c78339028d00b611e843f028242ec2298455059239947f081ef097e137c11284cd09ba010403c8ce517e6308410b8095039a476c0f180f705b200b4127409585de304203cc43f028242ec22984551cca0b247f081ef097e137c11284cd09ba010404a86f9039a476c07b824f04aa049c11284a7005a01e468d805900ae0c1c1658387072a0944180402d85ea1cd42298455089a049c11284a713d207d410b802d08a611340938057041a41da016c03707da080c1a48615005a02a40fd9225141e20b4414814d10e6202c8208289051e191c06780cd07520c3c2fe93ea812b050421f8127039e42ec229844d051a10fc09381cf1fc2083c04a41cf83fe25ec53e4141847a049c30481411cca10fc16481ef097e137c11284cd008207546088c1b143a17e431381cf01ee305c2c78593240907560f782c9024e010421f8609028217e47328fe109be0bd417e81d50c960f520eac1d500f2016404a42fd88f20bfa177c63b0c422f6c4bd8c22844b16d42f482ef1f1507be512843f008210442298455089a049c7f082c90c12050417e8523044a07bc04a42ff94220bda17ec5e905d23a8217dcc0f24490be629a906717fd0bde1188e9a85eb0ba472e42ef8e3e3b9a174c48504610896013822485cb4e7c2b982e38bf216c2164c00105910b863c0808e85b717fc169c039049252fc9bf42cf849219347ff825d214e291a164cf8d1e86092416491631c890b266e4811f058f359474e42c5847e3572005c155047e0cbc5e4808b04ae20b441288ff10d23ecc0bd800a85870dcc29a8f1881ff14cc7f340e981d203fa0ddcc4903760b0c3e987c118ed0b0e0dd8c4918a21ee462642bb96be2d841a98b5c828f059c0a342b588ea118c29f853d0c921a12158cea123563de2155c001013d06960d2833f01020d0a152c5cf22e50a862798268853b0efc93e41f7a41607da05ec245017909a62478268844b004c112429b8a8a1a5210cc2f3043103ce21f80f2850f11d45a5428588622da2141c5cf124d09fe18783aa83df01640f7421985fa2fc20d3c161043103d607a81a684cf049c13342798dce1bcc3c7426f85de0bfc10d42698332434a133c5d11ebe071212dc5d1227103f607e831d02324b82128c5e92971093e0938528844f2e045c187af1709089625c80f684470b2c1ce40f781ee13da0d9c30717ea06ca110c3bb03c1049610b82cb07ce0494195421f822e149210ecf730b723dd20eec30713d20772106c1d7161d080621b88088397072c04f41fb83ae3fea0fcc039225507de3aa93e7067d07a61e5810683cf00e44ca40df89c2037a0f0c1fd04e61aa20edd4d3013d075e1e583c70d51072e0b0815b1dc107262fc907c837731246358c670f76311a0d9c1b3265e0d6c61d8353188506ce1e6835f265d06b612e804b090a4bd44188096834b1d6481c419383361ea42d64189879649f20c1d0d501bd060623e942082d73a6c0288e5c826305740984019897e))))) (q (q (q (ReplayFast.packedGroup 6 0x16402b883b02ba0094158880f04ce3be47a18b23256e4682012c7610f5a1e541218baf185202640e980c9187d008e35880f28017000407980030f5a049c7f0843f0772315c0128a05047a07c401185d1001500960018fe101e61ae4a4e81f0801708f4005802c80471eb429584dd0f161d243cd93970375002e35c809921ee12fc4169399145217e488a40038002000c7a280f30d62000c7a2824300063d1479b8023001603cc760809f1e8217740ba8024813f1ac42628243013305743b090f703da20ac22494bc812b4f944164023800603cc79b8f4504861ac4a668f4129963732005c00301e63d1435880f300063d1404f876304863d9479b40038006002c18a8e9e8017000c124800b004605d491880950bba049c71791c124963b5c7878f75231233c204ad43b1d21008e001800b049203cc35c8477004603cc04c80951c5e470410e8f731dae3c3c3b080fe812b3a4474d8e5d1cda52ac04a87610a66352487b4099824e03cc0b380991c5e3dcc76b80c318f102660b58e908047092407986b9024e05c406f92af004638bc8e08f731e1e3dd43b081571f86533a011c7ad1d223a6c736876102ae335c5e789b10b721e2c2238e9c801703cc04f8763048e0f4435c80030f5a008c04c80c701c2042c7488ed71e1e00dc00540c78bba049c2a08169274e492c097809f1d3a39740ad8bcf17861ba414e84f7041d026604f80f30f5a031c0b991b5238239b40aa8b42804703cc04f87ad0f2a02640e5802303b502663b18c4f179e06e46348099238228547484099942a0872011d40f15023a7474891671d35000e04c80fd000603cc35c80230ba209240988175059e1d744528453034e041476b9325090615c2098c0f30d720234167876103e1030e3b080c2825f1744093819102d206fa07ec0f30d72027c3b182ce8007008c09380fd1ad2008c07e808d01e607c41248171281e1ae42e8876105b63c3c299815717762f3c1c7800281fb503c01e80f30d7217443d6809f07a2091c3b1812f29c235d46e682b7089a2aa438e878d0e922e1c56b819b137e06ec60381d30a0e03f2097c0f30f5a076c16a4023804635947728111806e46a2061c111071e271c5d68bbb01862ff2088cbaf18522f3c0618387187d041635c8249042e01f44168bcd10e61f34595402d85ea3b8a012c5ff0059008e01180f30f5a031c7c486b9004603cc3d680c71ee600e46dd8dbf0176049c030824926fe00945ad882d104a097c08288731f6e2114901827f18be0c4c14740c7807a049c088402381e6008c09886b90046023409380f3018e05340f140c781e61d84011854f024e1eb45ad8ba5018e04bc3ca83970592050c5c580c9173104be2a787ad174a031c0b38794804703cc01186b90131008e0118099a3563dda011c0bb0a9e11dc09380f30f5a01843b081f906e60b640a681db29a6037c4b08b5b174a04143c5884506ce1d243a7802308f22e9c5c890af025e026216cc7610a9e1eb416acb67174a05c43ca41f98ec2153c3d692bf09c22e943ca8ecf0f15050e7718eb50492050a063c7ad018e3b8c76b8ceb0a5e07e20f1c1310ec2078c0ae80c78a9e1eb45d58bcf05922f1c26280c7043a33247ba42c98cfa1c6ca5d41e38a9e3b8c0f18ed682633ddc7c6842902623b9215ed2a51e710ac61f383e1060103ce000800701e50abe2389119269d09ce2eb8191024e515a138d1c11cf6503c77c85330007120c029811902e207040bd82af00063ee2131c19103c3059c0e141a79a7e0cb47ea41538bfe0d8a079c1530ba2470424683f701e6069c13987a103e2376c13181e083e33e247a08e9b09060bda0afc17b10ed03ce0a985d107ee12348e080f3034e1e840af83ed10ca53d439c875d04e60ac40f081f104e2075c4818193029a2f7c296850721764a9415e88251cf6120c1d842bda54a20ac7f18567098a0aee7bb8d651d210ac623182a5205909ce6cd8b651aca33820afc1532382069c6e180f30176153c0bc815e834f013c7c88d651d41057e12a809f01e6153c0a9815f1f221e540d3415f84aa027c2a785d107ee12348e087a103e2196c32c815f08a6010421f8411224a405c11f8bb282bf17448e0848d0f4207c423182a50cb6119c6e181f704aa027c05d854f03960fdc23b82bd07e2057c81687390ff2345c15d41f183c208840eb8a0e83570f9439e886482bf027c05d854f0dd6366c6d284eb0f26057a079c153238203cc7728ec11aca3972079c54f02a6503c07981ab1e8a3be479b81571d7103ce01e85d1024e10fc88784df06f6105422982c901e609c44ee41ab82a6133c2e883f7091a049c8e082b10f4206ac1f68171141e21bc06f819b205a07820d5c15323820ac423b940f007a1744093858d00c2076c04f82550356091416a41ab8ba20fdc09391c1035645fc13982f305d607c47b141ab8aae185c0d5846705790b565dc8ba911d6170a164c03d063a0c9c68740df85aa037a144c2891eae0554788428982c2363a0a9c007003d02560a98e9a803f007c04a825180023d12127d0ff0cdd060685588a2812b000404a40cd93fe4a9204ac01f012a013c1648181019a093c1708f40849f14bc711803109022d1a066ce2300623cdc7178e7b0096093c0668f40849f17a424283ed021a3be40b392b9038604740bd85bf1d81060600f8095009e) (q (ReplayFast.packedGroup 6 0xfcc29682cf050608420afc1b5219e0aac125815b0c9a0ec4163815f18c1102e13e840a839f13146c492a50a5e073a207c8611e4510162e68489157a114422984048817000c204c08d2391101602984831f6e22b49018fc102f6095c2d3416f855a05bc2814279847e079a13bc279183100166178005020d088613b8220853f482c14f834288031abc35c801e87ff1d8c3b382f487fb1b3c47943fb9aca0bea1fcc533104a0fde24188830c964f32020c19104ea08cc02043f5849619341978c7a87e305ec16243ed800606ea1f5c00305b50f9621e8ff687c313bc1ec43df8c9a090c523433f8c9a090c3b086b1148d0a8e13f833f0ec21ac415143d988e2020492d82ad0cb20dca1eacd651c41026e41288ad17ee114c04d91970b150f4e36788f308a61754255842504ea08cca5484891c764f341e488250f0a2ae21e6c2750466163404283c901810f2e6b2804e86b7359479c426b86b6071a087c3e9049a043c13543c98baa1b3c1fb83e9049a51e413543c79fd21abc369436188da0d821e2c1712551015e3658056878700c49ca405789121e842e98056877f090c7808102877749ac02583ba8053012c01443af81020e641d743bd8ec21ac433443bb840e46021dbc0310ece093c52b43b58d6207b21d9c20703590ec6358820a875708dc1d542ad810215041a142a9800e12241bb86530762094c1c8426b85520ab41358c98876330bc002927c875717e41c643a9840e01ca092c46d091204921bec45b03c507ce1be81f2852b134c5b14057852a407423188b300ae16ba1cec23f0be90e6e0a58caa873315242a5864924b90e5e0188d9c8017193c00541db890e076a06fc73301bd027e1f3809e858b055416242a18a860a82175c3551bd10866175821887230d5493f438d990e001a1c5c35507210cde19b8006870f0d541c54385983e001a1bdcfbf000d0dde363800686e7138c61641b182ca06c21aec46f06b90dc66c582aa86bf491c147433d8a960cf2020c5470082158a1aec6d111e5026e41988af01350d6e080817b006249421acc30928fa0b621abc24b01150d56237800686a71224003434f8b8e22920edc5c706520e4c45240018002076a0e5c0010395038600080e0869b00041b943418002419a19fc001133d0cee0008d388673000469a4333800232c2195c0011b9d0c9e0008cb28647000469d431f8002374218ec0011b890c6e0008dc6863300046df4317800236ea18ac0011a210c4e0008dca861f00046e4430d8002338a184c0011c8d0c160008f8c85ff00047c842fd80023b9217dc0011e810be60008d6085ef00047c442f580023e2a177c0011f0d0b960008f8e85b7000472242d9800238e216ac0011ee50b3e0008f74858f00047bc42c380023a4215dc0011dad0ace0008da4854b00046d3429d80023b8a148c0011dc10a3e0008e0684ff000477342738002344a138c0011d81099e0008f4284b70004787425980023ad2112c0011cd908760008f1c841f000469b41ff80023c6a0fcc0011e3107d60008f1e83e3000470a41ef80023be20f1c0011c85074e0008e488377000471141b9800239720d3c0011d3906960008e9a83370004670418f800237d20b6c0011d3d05ae0008ea082c7000473d40ff82ee03fa098cbdf026104661f4926d02e204640cd915b003617b20a1d13b000505066aa8002812b025404441318b5e16b42a1854501bd04be2a182a481eb003c9f940dd8bba05cc81084db023a010c2f780dd037e46e401383bd01e9049e050800f052104962a0816d056502c60aa80b0821705cc08e8024820b0cbc120844481ff11c424e40fd82ea4782079c24b02c5038e0ba850480f3158c03c40df808e2fec30884fb0825034647890248193075c07a40c391b602de5148ae0802b1d5c00a409f87360c6c0e34099a0721d5c0d240798a8e0b7c3aa825a80830cf405c8611049a151c03c80b70ac500563ac83428017194412c40038002002c7f0800300460264020809f1cf63d0c77c800b002a031c7a085d707da030a063c4710711030e0038f45090600540ab853304e23b0401b8059a156209482e40418132000c0118015001609cc02c80411e8502660018023013e0264732800a813f0054001802307da002c2f8804108e21e0411290f1073e178c26884630a7e21fc308840f0d2e144c06840999e8200540f7800a80b311c42c34041813200540018023001617c402c809f0bae0104093843f094e0f640cd8f5f0185016602c80030046031c003800b019209240a08f88819316341618481000e032474f8e9b1cba033e4ff90f68193001c0f884810191031e00a800b000617c42f480c6819308c406740c782ce0fb40208127087e129c507818b031e20ec061d2e10e7a049204fc007058e3e3204ccfe1001501661dc800a80af20e4a7740158006008c00585f1087e049c2f484a71cca0104a5388e5002a0ee402c805707ca2c3c0e381790322063c07181f4805b14cc0ab92cd253d002e016800b00df000479b402d80160004003803900061abc7a2864d04864002005c001001500963f788b88047001c36c400b800e002c717806e80170aec11d8c9303fd000e003800b04a200040018e6500163e240a080028017000c73280010016000c01180f31e821d847f08e7b1ac210fc09381350772457462b91111d82) (ReplayFast.packedGroup 6 0xeec18440cd972e06c4a07818b019a3ae4a11815703dd06c6358801e826f03b4087c27d000503b608781370bce122425484530956109402b811d110252a404691c901da38fc7be80e70062058412740ed8906043c09b85e7091212a422984ab084a0a4c02b811d110252a404691c90f0a09ac0768e3a835b362c70940ed9c5a362c0768e12826f02348e48057088630e41ac803103160b5409b848d281e096c1fc8cec826f06d4018804b00ae0b3c086825b1a9a1e1455c81371049062e08e8173056e177426d8dcd1c56429429580e50fb60c1a087c08d2392015c13e81b5054a01a4241825b02de0b541b8827d054a043a0b7c5c901b90526046825d25c904de167864d19b1049627684831f6e3f041149080820b05cc26d832881670ddc32992f700860594059892101da54346c280990732076445d814903a2363430c818b292d032609b8a090551009e02185e7091204740b982b709b611b40928dcd26e60b5c7158465075a1e3401386cb044203240e040eda5ee06c48d7875503f903361be82fa80d3059408e828101da4e2495f4065820a362a031ccd90779015e0b78069019a0194003846f09120ddc3298abd084a471c1378065000e05bc8e3846f06ee2af4212838700fa097c032800708de0ddc0b78abd084a471c0348653263e0d8424488e700ae01cc41282030bea018c613416f80d20334032800709120ddc32985e712460cdc21281ad02de09be1d48ebe82df01a4032800708de12243298b1b02de0ab412fc069019a0194003848906ee194c03993cd040e209415e41ad80ca001c1bb84890bce248c19b842500d2033432983a91e7505be03480cd00ca001c24483770ca60ea477b406980ca01a41c3858d019a001c237848906ee194c55e84250882381470993cd104a471c7108037254a33342788e3a80d30334032800700d209f47024069819a0194003846f09120ddc329827d0bce0cdc2128069279a15ac71d4069855a01a4709807d0af638f2066c065000e12241bb86530bce0cdc212809b987a4f3411b88a30c7a0e32034c441271500b601689b50b6a109419b4065819a01a40328edd013609940da806101d2209440d92a507a64f2a04dc1b51b6a36c47c08b1b1e2a057c7be92a5104a3e046da81b51b62057c7be852f0912099421883f680cb01a40b781ad1db20334018806505761734246941708623afc1fe86cf01360f320d6c0cd02de01a403282bb0b9a09ba0b7c0cd00ca01a42e8816f035a09bc019825f104a03a435786cb0c9a090c1ad81ed079509be246853b04862ae49ef882484bf4a949bf8f38835b05bc2e8848d00c20ff436784ab084a0f4c04d92a482df1744246806102de209412f82d502ba00cc03081ad090614b402c425f8ba214ec0d6cc39271d05be019907281d312341da840508c60a0a032c069019a012c0b78d0b1a0e3b6c01881ad1d7e436412482070d6a2a744128829148a3edc48e825f186e03a403241ad82de01a476d80cd006206b415d416f819a01a40b7826f1e76092421a426f859e179c24494a90d9e3dec25584a9254a10942298b7282df0334019806902de06b4242824315722094137808d149e0a6429790aa84df09bc03e8397102109be23685e700c213bc0af925b0e621bbc396826f1ab223bc25883c2872f023411891c2835b179c244848500d2033436784ab0952109422981ad0f0a09ae5b98ab8835b0fa40d6814d049f2dcc04241ad84d6070a0b7c485019a01a40b7823100dd05be58d825b00661934839816f104a336416a416f82d21774242804b0c9a41cc121882510523edc48e8c3702f6349485585910b3a05bc885810127020194320863b246905be4bf8ba28127093c8124069819a012c046803502de01a421b83c725262a2c5b58ec680d306b41cb816f019a175424480350096023421b929322c2024c7a5820700d2475c40d814f081d024e21b8092835b05bc0668035011a0ecc7778437078e4a4c0d68ec6878f10dc103806b1d8d0ece1cb816f019a02341d98ddf1bc24a4c21b8f4f22c2081c7c991d702be01f21d9cb1b006a0234949843722c20ecc04692930bce11b41e382071e62475c25f925b00f90f1e0a58d7102be3bfa1d9c3b31e950e5e0b780cd0096023417e8397091a10dc8b0806b05ee09442e8853b040e2a2c9c7881a872f05bc17e80cd006a02341828485086e2c6c8b0806b043a0bdc12885dd02d245f41cb419d833a1a82181c4bf01f9073e9018fc11d9a0c0c97a418183023fb20b7d0990199057e2ec846d09120204821925b055a0d9c28540cd82be05bc71f8e05019a38f40e78e3b07aa057401b82d90b9a122436783fd0956109404d905c839f0b6471f94a907a903360af816f1c0a03341ea8e3e819b120c71f81cf1c7614bc06643bd91e20ef20e7d4a905b105be0af816f081246ac714416f807250dc0e7816f02be02341e3840b23923802205c4091c4a10a412188be878f1934121839b9cea40241e341cf82be02348e481ba82df50ec0af839b06b210247008e2702de389462d81ce82df179c651848908da39d445188ab1f662bcc8d080f31c1e05bc08143b58b9a12249c7842508090a0e21293cc82bf102c13e815e8457193412183b4842347fc115415f8006120c15d81b502be0b540ae803705661934121905d076a209416390ab19b2))) (q (ReplayFast.packedGroup 6 0x20b441288691f6600a40ff806505dd00a602382ab041a0014014804707720aac1258041008a07e40f88767009600c40434047805204cc0024029808a01040028141008e026c14e828f00520a4204dc24306f2010402282ef069a01f4029c0370119011e0ff825903f201f401b852f090a0162022c0051cca0114799847109ae03f4155824b0082023c4168a290bba0aac125853b008e0322022c00509ae17740298045023a50f406990b880a7001426b85dd1cca010402982ab0496023c4168a29017e001404d8471008e2bac1b286090472032632682ae811f035c55c828e80a701040028e65017e026c26b8471011e05d43ba8052817f0c9c191830f163609ca04dc31506de0c741bc820e80c704cc155405391f214f45fd4041800e0014091804100a60bf4088825080a7018c2e8848d257a13b42a38dc300820014a05812300a6026c05f8825115a120c0ea409b800a502c02083fa80a7000c1f681e3051e074c12482170906014c4168825145222b49c781d12229018e0208003000a502c09180070192010406680630062026a031c041000a502c03140cd80820fb417483ea81930c1417e82f704a22ccc18440bfa1b24a94138409b890608c4326907316ae099a031c2ef05d20bea020c0052816048c0038063091a17440c8854701362ac42e0804105fa0bdc184803702ba10c44e94041800a018c2a3848d0ba2067404d8191257a13cc2d787a71b86502c0918007017e00c4064804105461094952938f10490106064848d0a8e06445588dc304ea017c0038047008232643088415176e0a8c0e584bf0152195c95282c11f690326246854703222ac46e182f500821ac415583ff07bd02fe031848d032217442a38ab1000a026c2e092bd09da370ca05812303c6074c14782430ec243dc2418053105a209451488ad268a108c35886210ce1018e002940b0246001c0318425087e120c064830505fa0bdc184852f006e05740258085102220944148fb7115a504c48e8eb1268a08a42cb80bf259d03260028063087e1094a05812301921eb42f483f30d9a03ac06684830062012c121864d20e64e044168825105204045148fb7123a43740bd9457076e0aaa066c03104ea0c5c1778fcd0199032624180c90062039406d40c98192078a043c087012720a448e882d1452193404940e581d214bc072829c81d301640ae807304fd032616d828f0486463c0e94063800a09d402f940b0246001c7308063060a0c7c17e82f70612121401b815d102202140bd8bf701d20bfc2f486cd019103a60ae8037010a20ac7f1852f008e16e42ae92cf055612fc0b3833d0a721054a4d814480c73984002940b0246090c32680630d9a03ac55c882d10d208d42f48e6102562ae4414891d104a3edc01880e928260c6c14e80ed8862073a075c1e305b60a3c297803702ba0232074c29105de078c01b922517ee0322031c64d04863984002940b0246001c03180311572036c15188252826039611582e480c7078c16d806303a5036e326824305220bbc0f182f5244a07ac358923480c716e43b0852f090a018c171924e81a3193486b40cd80a6120c40e8833115e4bd40338c3703aa162c07581850b2e0db43148c46819320cc61b88af103a120c2188fcf03aa162c1018597105d026e2a381a2811b120c02c40738d6242ac3b080d080d32c1c2064057881a03ec8eb404389de057a01ec37704c9009600381b4800b001401286cf008609f4046805706ee009c13281d90d9e1b2c1bb82651c42013c79c8031067d009600283770086099402b803d05b2009416a807300620ddc13286cd067e0b1a012c11d02e60adc2ee84db1b9a01a401282cc80d31b342218660807b010c24182a5000a0ddc13285f10d5e015c046803d00061b340b78069058e0b5412d876102ae026c08c83f50555026e299815704220b3a039cd6500dd010e002804300ae0ddc367827d0361010e0028377011a47240018c390086508c0c5404384a242641f6400580ae033432980070912036c04d8005195610c40398203040e04d402191f2800b026c06d80cd0ca6001c24480570bce248c19b8425279a209440d8005070e0414064803101ee33b48358ef681930e1c7108e3b01062e72002c0cd000e122432980db0136179c19b8425279a20940728057023a4bdc23780e9019200c400280ed010a02cc14440f7a0d63ce2076ca0900ad001601880ed000a0a2404240ed800e11bc32982a9071a1a140c481148193001c24485e71246388471d80c927a638b2002c007091211bc32980811242001408382770d0903a62f3811d02e60adc26d8dcd07c617bc3448307050e14f429281cd008603da04dc09b0199036e066827d000d026e3298007091210a404d40cd81d2036c0668db11956505c11940cd81b603a402b814b04ea033206dc0e905720afc02b803d0242535c06d84bf029a03b413e82b281db2d9483e929d104a3edc2ff814881d303a40e0813701da461c71f40ed81d203b40e0813703b3505c1ea40e9811a015c07681c1026e076401384891e7a3ce4710843104423cec07481fa844314bc1fb81fb904a51fa0ecc443187201bc9898b9683a3188421141c181da015c09b80cd819a06c6a3e91ab011a38a414280271e96055c0b081fb1dfd009e08e81051ad2009a066c057088630e406682510317) (q (ReplayFast.packedGroup 6 0x194c97b8391071a010c2fc83af000a3a1a00cc039003245ea021c2eb05520e3200cc429284609d4416882911262474803892506d24e440e5815f02da17e425f92d10dfa010c4f980f702d618cc0c2875d07a202c457c40118852508c8b881cb002205b46ba8cbd263e03fc07b816b02b6006413c401182be121c01c805f22c203fc08e940f099e00440c2816b19da0cbc5e4882d04ae224c2ac80bd01ed017e2f8805f090e1734254823308de2bfc2f8805f00d203a417982e715fe09d410d86eb08de1be42f8805f00d2184c228861b0be2112c146850704d103a6074819b284a073202fc4890be2179c828827d00be09d424485f10df20bcc0a580e9033610dca1181cd0ca603e20a5c2f305ce017c13a827d0436179c24485f10df21bdc37582f11902114c1aa84ab0c26186c60c86a70f56095c21285f10896147c3f281c7029a052c11d91631981052e35a8249148a054c655405f8df20bcc30d813500be052c0cd826d0be21bdc1788b030d4a114c48787aa842310ec106420f84fa455c106c125282e04ba0ffc48100b1078e13e812f03464274124809fa1ee03fa04dd47d060900a619781e2804f00a49968233004d00a611b932d0bc208cc1218f0b1ae205d4768819707ce027c16583470eea0e92013c09b09124a3c3578ff70bc211b40ba81a70486193401381210a760e6c1a7812500521d7459d8031149601f40c74027831214d40d382430d5e12045c7875d004d026e10181750bc211b496184250916026c166857f032e14846ac8cff03fe35c2101c5e1080d009e21281a70bc250e401384d7031e04940ffc07d02a500a6a5481a3005204920fdc27d00050036026800c83db02041b984710cb20ab2047c23b011d078e3268ae10a6608b20ecc6b90049075632e84008227044c03780ab05b20746a0b8024822706740e88113057607543b484c883ab009432680ab05b2074455c882d1452044c15d819d092207540ec86af0cd617e412682d10dbd07660ea819d092209b415282b3049a0a9a0eac25b01560b640e88ab9104a3ecc4168869033a0aac8d982c483a3090c0124113833a4344915817b031a0b3c870825a800b001408941cf800a4ba20e6c00519dd072e0028dfa8393001475241c1800a39ba0dcc00519a906de002830c8363001474b41a7800a3a020d2c0051cf9068e0028dee833b0014161419b800a336a0c8c0051cc5063e0028e56831700147354189800a399a0c2c0051bd905c6002822482df0014744416d800a37da0b5c0051be1058e0028c8c82bf00146474149800a39ca0a2c0051cb5050e00281b8828300147424137800a3a62097c0051be504960028e788243001473f4119800a069a08ac0051bf104460028e94821b00147544101800a3aaa07fc0051bd503ee0028eac81ef00146fe40ed800a3a4a075c005034903a60028c8a81cb001467440db800a339a069c00503350346002818e819b00140b640c9800a05aa05fc00502c502ae0a180028153001c053c6bf0d620942035c17709ca432430480ff052a2f9a001c003000a085486f8141084a0b0c003806a80c7001c031835880db04a40e281bf07ce05e2031c063000e0c22031c06303c601b4147803702ba0b6c3268b5720b9018e03681e305b6029c29794030612048c0f88481110a018a053c123010501b600281e3000e0c240c780a70376092405581f10a66193405481d30d721d840f68b8f051e04cc03640a9825e1e842e78007061207c429981bb04920ccc054828f123605ec4838ca917be151406f40a9800a020c0f881bb031e001c18480a906820aac2e78199023a4b4a054c64d0a660924003885913f601b405d90db0152051a05dc85710aa21a44158a8f254d02ae0028007061206ec124818f03c6151c34c81d322de1ae4147864d03d9029e002922b031d026e2ef839f257243c428a81b6812f10eca3b401182e20b4400880ef08be1922047c24304a102363ff90890ff102269a582aa810f12fc9a54085888251da034c46b08762af202bc43b1d15014e266930c8097090c068404780fa12fc0e4404582ba055c12c404180fe029a014c00309120f92002c00520220014003804100520cac189821d008a0504184804b0906011c17e8f3305ee10c40188157186a0212023c0070052001424181410612012c020821d015600cc02382f70a664a944128fb71006220c1148096808f001c0148005008a05041848431008201f42e8848d08e2135c07e853b05564e3c412839c808b01040038029043a366c18f8005060a01141dc8309009600c408682f70bba42e2022c00700520c14020821d000a0bf458d8141061100a600280290176014c155824b008201140008141008e015c55c882d104a21a47d98065157220a448e88251f6e00c418c8317090610c40348fce80af078c29984831109011e19d833903e22ae4241843100ad00a60238041000a00a40a080530556092c047882d10d2011400088251f6612340328141010e078a029c243000a04cc0238041008a00a4246814100a6023c043853302ae00c40464087904a22b4018804b0ba20a44055848303aa04944014053800a04cc0238141008a078c14781570a66014a023c005005205042c6804500820cec19c825903f207c401b92a5104a20a47db891d01d900a602382ab0496010402280010112) (ReplayFast.packedGroup 6 0x8600b801901d651f4010846b01d9010600b80190d9603aa010c6d711e5007600b80eb1daa05b400e94170391007600b80eb1daa05b40188019124a00841c3881d02de07045fb8ccc8033005c00c80eb0baa0e1400b801903920074a3e80ec803b005c00c8fc701d5006600e801908da0ff200cc0450486007474580190102010423685cb0a7624dc4aa8255069205d407e94b11256144c1c18395071e01f44b28943127e251c188830b074e1f4c1eb4019803a11b49a880a9003a121c236853b068652a42e5864b008a010400b80a303b6053494786af09f6083c2c0875d003102a600e848708da14ec2e585a9069623ca051c46d09f603f203cc039006201b2022c0170082007402281a72392015c0d84045802e010407d801d08da1afc02b81b1008a017613e81ca808b08ec54e843707a2379c18180e68083172c1c2401d802e032400380cd0c9a00740a18f330049007600b801d004b51f40ce401d88e2135c07e83b10555006601c92c4802f028c2e88199275248ac0128095000e006400b92430036123c09887a70f5201740228041003a0bdc17d80cf03f1007600c8017004a007404a80452456001c04791c100c6458c128804f006202a4074405d8a8e2eda00ec0250332123c2eb87a12752028c0984017802e114465a802508e6490c02e801d001e006c91591c10ba20a8414d80a3028e02bc12a861101e9005e012801701b201e465a82a10146061a06cc0bd004901e62a18017004a48ac03c823305f2061a03cd1c10032018c00380d900f2505c17b40d9800e503ca0b821c80f3470400c806300620094921804919da20a448e820715161094464402580320094003922b1c5e01bc8e081d100c50096012854708a20064921800f003606642ea8c8125864ee49d485f107ba142427d80f91da1009600c9243001e006c0cc8cb501b200942ea807900be3b4409480f9837e07149d283e7212503a6326944a80cf00c455c882d105221cc48e828b20a6019a012c90507160064921801b245647040318e2f058e009403782d503b21d8403c864d1ffe096c4788533122a220a06cc5d10332123c2d584fd09f632d4921805d015e016c074838b245638bc159830103323ff453f80d881d3066453f9492803348ac8e0807f06622b9471780e9004a0064a0b806e808b01f4022829081eb1a0c0ef40e9814606642e893a9054201fc29d879d08e203a41c080f481d3123c03f853b09ae360c47a8719269d033e11e80070ba20a840cc93a90536028c91580cf055609541a2832f176a18448518178819f016c02e81992752470415886fb02ea505c03140c38f4204c2051d1c100be08cc00380a28083016c007801b033217449d4848f0252033c0618040819f17443d4819317be142427f40c3800e02ac11980a38666505c6cd400b819e3e540518f9900163bc40618e5300660b94080848b1bca378c07c80e9009e09b405282a702ba090c126905d02fa209413d818d1e5103a60518f990186394c08080e905c903e60518f990186394c17281010d9e013c074d425012a3e0a067c0a31f32002c77880c31ca600cc17280cf0d9e013c8bc93151f05033e080906305c9028e08082e5194e013c11d838b0ca60ddc0058ef1091601fc6f28de3070a0dec21280a31f2a22fca038f828147028c15a40c385ca110417281011bca378c01f84ac801704046f28de305ca002c7cc80c31ca644ec9d9945f1c6a013c12b842516163e0a061c00b1f320b9484e90991f05002e172909d1f06378c6f281011a32394c061800b009d030e6538100817b10ec60140b38156074a04ac48b22ad01a62f089da805704bc16c802b00da11bc034406d812a384c71f808d0056006471e82d9025e32b4655824320c63b440148e0521c205ec2f3806c812b02340978cad19563b440b3818d07ce04a40de408d9c5a006471e82d9011a1144237846d1c7e38ec1258481035a006471e852f025e45bc0678e04811b04bc16c802b00d3122c9fa402b8d5e00f40348e3b011a00ac716408d803238f416c86cb1c8201a471d85b9007a1d84297812f0d9e0ddc6568cab13163b447f380291c0901a609782d90afe122c6568cab032e038c09782d9265a1b2c720803d1c5a02c4034402b8186006471e82d90d961574720402987ce284a00cc2d9025e00644848e40803304bc91580951c7e388435c812f199615fc0148e2d012a38fc16c8cad19562b940cc85d5032e0ac471d826326561d840d480188053025471f82d9025e0d2401586af0d961b3c7108247011a38ec0cc85d5032e29fc1908547029a00a4709408d85b22b94097402b8056384c19780951c7e090416c812f09161b4c71d876704f60564014888f11aa0dd42bb85b50faa12a42558e4108a21e8488f8507011900ae04a8e3f0c9a0b64097848b034200ac72080a511420b7c136814d065a2bec710409585b217341c2402b8916151c0d0802a80d31d8c358801984860252008c82d14523fc2006cb13060100162f38004801710a40054005800a10a4a11837700190016214942300be004400c8489000a00368b881ca8017081c8b183ab00190016329813f0852458401c8005046e094c8b1932525fa04540b180ff02d620b441284c30982047405981611e0221a44498fb3282606142fc82c5065e2f24342817f00161d741e78374800b)))) (q (q (ReplayFast.packedGroup 6 0x1abc2f0932d08da00a400a80211c363874240864d041649a40ba8e1080e306340f040658bbe4c72031d09d0081015e101804180c6003401080031c5e00ac238801506ca000c03f801500c600340108e2f005611c424880570bc602cc1848041051e06ec00b81d50c9a082c1558175075a092419983270bf21844518807d01724bfa02bc0210612193400a8063001a00840018e2f005611c492d81f103760c24124801703aa0b6c24087d724d220940b980d7051d0106020802100c600340018e2f00560ccc19390b8808317740314019812a00aa00ac4bf0032005406a802b0d9600a49f1937a80330034010800300c638bc00c4015897e0034010848900be00540e5815f034603dc124804102da11b426b84db09b2132c01580ff205a17fc156807d1b31010601081cb001a068c1248017022a0cd446e8af3264a078a014c00d0042090c038401580be122425f800d0042065c8ab85e70afe00ac03c80451da2045c00a818d038a06fc1f3814d0c66010200ac48922ae00ac0108079008a12fc006801508da00a431980b5008100a600a846d004212248ab802b0afe179c0cb805f097e3b44290802907ce0534164813d068e0204020c42903cd005624491570056008403c857f0bce065c03f805f097e005463f840311562bcc0228ed100ae019401483e705920104040c237044501960068633016a079a02bc4bf001a136c0718633008101160068021198650dc651404183ce035c0a6822f192e148200cc4d700550036010804103960c240068e4d0916296a006c02100820064010804103960c24245807f0b1a1b3c13690c7014a01242408045005610a400688af083e185458186a508a6243c0f4400d804201040e58309008a00ac2148481218e016c00d848b04da0294367852f0432330c66083db110e454c9c8864b1c1a12fc0eb800c808b0084020830908d63e82020c057008a018c23580bd0081015ea3e802a808b01141368040808b010467a804508da0104a3e80bd0055011602080450d5e005c01082db06b207c429a8481048643440bd804b12360d7a022c041008a0c9c19980571da2084c8434057808a00841ac8471008201fc00b849121a209b42bf81e90be501168318041808a000c04b8021008203dc029816d0006427411580fe80a701148bc8002808b00840204015802a0d1a010c00706a6549c0178020805b0d9c7ef402188de0084a038005005500860168021034606ec24581351946059c0c6835117da016c15881bd0386146c1bd402d805a389401081a30376122c23781030c66011416f8e2719fa501c02791670055011604c819f07820292010c021005a389201dc4251b3d00b60dd81a306ee418a010c02d005600847009161084a0dea010c02d005610a40dd81a319fa013c00b8e270b72383c2998083005a00ac01c8021010e4ad2016d4070375008670781a30376122c081863301620074a038e20803b00e40458bc9105a209412b88691f660fc40524019802e3942001c00301a1005e00b803b003a014c016806d0062008400c8925103a0e1c5fb8ced031500b602280170076008400e846f0009008600b801d00a6008400c812504fa068c21b802d22c2063a016c017004200ec00e827d0346014c0928019281e04740c4853302ae00b426184c1031210dc0dc929d1d0e20b441288290bf217ec4348fb3115a24740778a850746040c10482050c4602b411f81e5088a06ba01dc057002e00840298125003a09f40d1843700ae008400b81a70032014c092803b0312090c0ab8153034d00ee00c8021002e015c0d38053024a0074a07818f098a00ec12190f71052401c13e905b0345015e00b8065281e014c00e801904fa015c1248089010222ac57990d9013d0226a0b806c810317fc7f6870501fd019600e801700ca0524040827d0309020600b8053284a062a032c081282e0192040c017003a0194124801902ae014c50a806d84fa04ba032c017003a45c402e405783620644746805c80a73f1c00e4021803a121c8ab801d0042471c00b8041008b09f400e4041839651f40364021803a121c8ab8017003a471c9498031003200842c68141018206c4020818b281e370c0a2822b026d010600e91c7002e06c41ab88251f6620b443480650031008600e827504660f2200ec01701a600740108171010217440298041019a11cc246845f01be4af2020c017004205c400c940f028608ac6e180c88043007400b802102860064299801701a606dc2e88007019a1234121822b123603240bd80c28043006400b8157003a02ac068803109be001c066905d105a20944348fb300ca022200ec017033a51f400380cc803301140108233003a00642eb8017015606dc06880bf00820334949819d1e66031c0a182ab02b603cc416882510d23ecc24683d9112e143c0b84041802e02ac068801d0a76006416e8ed3263e12fc0a682ab226608fc0ce843703cd008600b8021008245c402e804104fa45c400e8019008211b41c4823b002e05ac082805701fe02340ad8153084a31b2022c01d08da243c00c4041802e008406680ab282e0342010c00706ba006200ec019003a175c1c2401d8082005c00c80eb0bae072401081a5003a092407680450dba0dfa022c019002e1e8407584870082039406d85d708a2114c5ef87a5223e07f40ca81ab2671) (q (ReplayFast.packedGroup 6 0x86002800300aa00342488ff700b611b44878197020e109494785f10bc215fca5489bd004200140018491032e041c2bf89bd070a1ab423180250053038c6f094251ad900960028f0b20961e341c986e90dc61c4427b821e8043000c002849108da243c0058197020e4a3c2f885e1070a15fca5487310c36038c3738f0b04aa20f414f878d0366089a00cc0070135005600b82ef002a3d2400c8f930492011200cc003005e0bba00ac00328fa329c7c9400580fe000e02080190052069c11d8041003200ac0128029000a0084001805d086e021c97e4005834e001411d80e722ce0052014c025005600e400c80050ec217fc3588029007a040c1218161297e0d5a01ec029000a1d8401c80210006005c13e8121001a14bc2dc8437010e1582014c6b10bfe00143b082d2804b00ac00c804100520084001909d01f6013c012803c8057006402080210006427409280210006427404481b0803301040148021000642748e481b1026e1ac400c80210006001484e8161194a050200cc021000642740148137036200149e48079003100a60108003213a1794014802b03621224a288923001a04948b18017046e09140218140805700a400185e5225a0e14220800d252645c40d34029800600a4042800d2132000c0148085001a008484e8005009a197403c802b0486050455c8767012500ae0018029194a0082014c00304fa000c36585e5048612ac0148002800b0014010801701b900a6212905704210016001802b00c200140108003213a011c0764005800612242f38021213a03b423789230009008600b8020804b03ec2ff8136804300a40128111004212042978145006e05740208059036101061b58002804b000c01580210006179c1c292931d1a00940c8403d84920102010c029004203b4001848903f6003401e804783924724a0b81a4807b000c2379527000b00140d24029a022000a012d417031d008601091790005008600194a90042000c0148021028a000c2f080250362011c01b8125001a00f4329906f046e091464a8140808f01f40ad92ad028100a6030806c804b0084001827d041900860108029034e00940238437039d011e0158002805300840148025000601162ff8041840200ae13e800c80530094001916300b9009611d8243034d008600b8003004a07ec0068021024200ac11b8029021100ae215804d244a4cc497e80c503d60d8a010c1fb004100a62f0846d00d21e245a7885d008e4d9a012c00304fa063c010c00308da0012001c017004a050c00180310052032400380cd0c9a090c839882d1452008407580030d62426433592470339009600380cd004a001c066802901921ac401080eb15d600ac326820b04860aac1f4824d02ea010447d8af32816035a020c6b10cd619b42fc875d03ba0e844bf88468057000ca0b80be8053008407585e3000e033408c80d3036e000c84c819d21720b840a182ab048604e4a0581708043001c066864d002e04645ab8007019a090c55c80028033090c0744015802e0432008d417001b008400c81cb001a068c35a8021003200540b6801102d62b4c0e540158032014a008c0210032072c326800d034609240208015002203dc35c802902da11b42f0817524b650e42c1875d0a5a19b447d8af301ae03fc0229325005500a60108019039600340d1801101ee19341248017022a43a4a0988f08023008400c81cb0c9a00340d18249002e045400a90f102da004401480fe8023006400a90f102da1da400b8019022a14bc01081cb0c9a00340d182490106012c07f8045005601e4008808a808b003400c81a3002e045401081cb0082005423590f50bf20112025c0190042072c00681a30492005c08a802996ae43da00cc0410032012c014803b891604b40c68165024e3b42014c04b007600640148041002e003401087330dda1cbc6618cbf19461934a0988f121d233142f5818d019605940e181f317a5012e01d8083005201042458017001a0084025825500a238a47288e1b01ce0cbc08d8e550d9607dc5bb40518032010484e804b0076020c3268029004200ac03c808b105a28a402887670bfe19ba028c00d23d2040a025c019002a4d2a01dc03b001a00847128e4d009600ac6a5804b005600a4992404b80c60062022c6b50902012a00cc041003200ec0148041002e00840228e511c9a383429788bf24e210942da85b909561b2c72a4045808a00e401d8029001a015c045882d145217fc8f480511c49015e01c803b001a50dc62d404580720034a1b8e008077003401d806500d6380435a80570056019432685ff008901ae0408041001a0084013804120c61abc6cf842500ca00a4010864d00d600ac03c826080d7005402085e128a61d7403290630d5e3ffc478864d08da02040bb85830a5a01fc00b85f1110601ac2408cbe8103010400a80210afe122c47e846d00fe1784831819702e6514c2f883ad0f1a1b8c38e818280cb008401d8e0d00821dcc010804108da00a4245807f001a386c0328255053e28ec0734065802a0104010803b1c1a019400682cc808b00a4a3d403b808200ec2ec805f006e11b4014848b00fe005c006802120c6243c05e81970afe00ac0838081008a438476880e302f60bb412a869318c62f4a01dc0370082005c00680211ca2389c8bc802b00764872040c04120c6) (ReplayFast.packedGroup 5 0x16a008c6af0142007a000c08300020044003803a8023016c05580108003500c00080630476028a000c091280602ac0068031002e00543d6801f0d5e04cc15581230002092c1ab809b016e20b200ac083000e005c0118091011e026c00a80a28047008c00f40a3815600348b18062802b193400a409b812202ac006916300ad0056055800d002e1d8404d802f00b614bc2dc81230266000400a409b8156003401880170136291a048c0910106028a048c0a50121020e0038082814b0afc15c93288147136c089403b810606d2004c0091e15000e01d800280e301c4001407b80f6000a050c009014d023e004808e813f0024087409d80120b3204dc0090801026600483ec812f00241df409581c6000a00fc009003d024e67e8002811b00245f0408ba0c6000a044c0090205013e004804e810f4cb400140859da2000a041c003001238ba040d2ff000501fe0cb800280f315fc001406f9ff2000a036c0091df901ae248800280d30024763406780123d2a032c0091e79018e004825080c300247a7405d80123d22011c0090045016e004806e80af002417d4055801234a2029c0091ae101460048d6c809b00246b3404b80120be2024c0091ab1011e0048ec2808b002479d404380123ce2020c0091d7d00f60048ec480730024138402f8012099a016c0091ded00ae0048efe8053002477d4027801207ba012c0550005008605080028037063400140198916000a007c0270013008400190d102f6431c00d8ca7002e00640048323061e0c7c29a947d048600a448d82a50556051c1394009804a09340018009004a08dc13a82331da20fbc868817b218e016c00d81970afe09b400c82ab19a61abc366800f029a42cc070400f8006193489d800d006200640458a4b105a20943b188691f660b140fa40098006009411b827504663b441f781970afe045c868817b218e003c00d8ca70922005c89d800d00620064182821d21c20bf481083c500020bdc00482aa804b09d411980248053055419780bb02750086001827504661b3c13682970041009651c80028043431c0cb8ed100b60fbc669401988ba000a002c0050af200b200ac0310ac9002e00a80170016006200ec003047e0072005c00308da00e424894a90bc24a3c48783850d5e002c0108fab04ae0094785883d04fa003484a8bc91df9009600180211f56095c24881971fee109494785e1070a15fca548027004a00340018b0b1bc2047a013c0270005009601294251bc1009600185f101c5008600184911fee109494785f10d5e17841c2857f08da243c0cb94a900920154006802104ae02740148f0b0642019c0a681531e9d))) (q (q (ReplayFast.packedGroup 4 0x400580090856003c00b806100a201740018001046601ec2ff8096801f0dac001400980060dac00580030bce04740078001006a08cc2408009009a00a429a801102aa01ec044401180b2019a007c01b0ea1002600180010032003c015800900a6000c119807a801f000c119800f011a055c02a807a801f000401a8ea28017000c045809d02163732004c08902aa0072003c9770005001600280070012005c02e4009800e001400080090256002a004c0170006021c0364007800a000c00082330bce01e41c28007009a019c0428e7505da22ac57980f301120ac4038824301ad001e00185e7070a00042158087000e000c2f38385001d001e03e8001011200240a981390055001674680008007020c000c0032022012c119801500ae00140008026800b11c4035808102d215041f081ed055a004c05c84170b1219640024001800640440038063002a015c2388017000200e40a78011209217e485040158006404400b802f0a5e001c031800100720264019815d03fd000e02d8003008611b44878017008a016c0018043010e00b429a8481002a019400c8049046601e403f80f1013a02540068041011200cc0a880588007005c02d827d001a00c40248023000600b40ab801e8047010401b815d003f01142978481002a0164032401586d6) (ReplayFast.packedGroup 2 0x32008c0250019000611d8000801f458c002400b804a01d2004c02500ed001e1038005800a000c0008009002e00f42408007008e14bc005804f01260604034400b8012001400b803d000e011c29784810006179c1c2807300d1001e0038005001201a4001846d000210ac01a80190bb212a435794808013)) (q (ReplayFast.packedGroup 1 0x23c121805f00a6001400c80110016005c00980090041002e00c801100dd0026004832500160032004c0090019005e220800c802b027c0064013807e) (ReplayFast.packedGroup 0 0xa80030002003a001c005002a45c40014005802a001c1b5895d0476)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43768 : (runProg 6 (evenMask 217) (s43768,get4 s43768 0) p43768).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1049 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1055 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1060 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1463 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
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
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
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
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 50] [4] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 50] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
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
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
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
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [6] [24, 58] 0 1 (by decide))
  have Z5887 := (m.poolC false [9] [24, 58] 1 0 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5906 := (m.poolC false [23] [24, 58] 0 1 (by decide))
  have Z5907 := (m.poolC false [23] [24, 58] 1 0 (by decide))
  have Z5910 := (m.poolC false [29] [24, 58] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [24, 58] 1 0 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [58] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [58] 0 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 46] [24] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 63] [24] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 29] [58] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [24] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [58] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6229 := (m.poolC false [9, 63] [24] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 29] [58] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 46] [58] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 63] [58] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 53] [58] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6705 := (m.poolC false [53, 63] [24] 0 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  intro h6 h8 h21 h35 h38 h52 h72 h80 h82 h85 h99 h108 h119
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u70 := (R u6 Z247 6)
  have u16 := (R u80 Z777 80)
  have u18 := (R u82 Z883 82)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u55 := (R u119 Z2806 119)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have u33 := (R u37 (R u35 (R u1 Z1672 1) 35) 37)
  have good : Claims4 f s43768 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3316,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z985,Z4300,Z985,Z985⟩,⟨(R (R Z1733 u33 33) u38 38),Z5443,(R (R Z1733 u33 33) u38 38),(R (R Z1733 u33 33) u38 38)⟩,⟨(R u52 Z2555 52),Z6752,(R u52 Z2555 52),(R u52 Z2555 52)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3572,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1212,Z4498,Z1212,Z1212⟩,⟨(R u37 (R u35 Z1969 35) 37),Z5907,(R u37 (R u35 Z1969 35) 37),(R u37 (R u35 Z1969 35) 37)⟩,⟨Z2796,Z7115,Z2796,Z2796⟩⟩,⟨⟨Z565,Z3833,Z565,Z565⟩,⟨(R u91 Z1393 91),Z4644,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2254 108),Z6189,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u57 Z2947 57),Z7342,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z738,Z4088,Z738,Z738⟩,⟨Z1533,(R (R Z4810 u8 8) u72 72),Z1533,Z1533⟩,⟨Z2376,Z6496,Z2376,Z2376⟩,⟨Z3200,Z7760,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3357,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u21 Z1046 21),Z4358,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R u35 (R Z1789 u33 33) 35),Z5495,(R u35 (R Z1789 u33 33) 35),(R u35 (R Z1789 u33 33) 35)⟩,⟨(R u52 Z2650 52),Z6819,(R u52 Z2650 52),(R u52 Z2650 52)⟩⟩,⟨⟨(R Z348 u72 72),Z3620,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1245,Z4534,Z1245,Z1245⟩,⟨Z2054,Z5982,Z2054,Z2054⟩,⟨(R u119 Z2852 119),Z7151,(R u119 Z2852 119),(R u119 Z2852 119)⟩⟩,⟨⟨(R u108 Z606 108),Z3887,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u91 Z1426 91),Z4676,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 Z2270 108),Z6229,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u121 Z2981 121),Z7383,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z765,Z4140,Z765,Z765⟩,⟨Z1550,(R (R Z4886 u8 8) u72 72),Z1550,Z1550⟩,⟨Z2406,Z6531,Z2406,Z2406⟩,(R u119 Z3245 119)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3415,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u21 Z1104 21),Z4414,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u108 Z1862 108),Z5659,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u52 Z2666 52),Z6847,(R u52 Z2666 52),(R u52 Z2666 52)⟩⟩,⟨⟨Z466,Z3689,Z466,Z466⟩,⟨Z1307,Z4568,Z1307,Z1307⟩,⟨Z2122,Z6018,Z2122,Z2122⟩,⟨(R u52 Z2878 52),Z7230,(R u52 Z2878 52),(R u52 Z2878 52)⟩⟩,⟨⟨Z647,(R (R Z4000 u8 8) u72 72),Z647,Z647⟩,⟨(R Z1495 u85 85),Z4708,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u101 Z2311 101),Z6272,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3105,Z7661,Z3105,Z3105⟩⟩,⟨⟨(R u80 Z826 80),Z4202,(R u80 Z826 80),(R u80 Z826 80)⟩,⟨(R u91 Z1590 91),Z5101,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R (R Z2458 u16 16) u44 44),Z6608,(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩,Z3274⟩⟩,⟨⟨⟨Z141,Z3465,Z141,Z141⟩,⟨(R u21 Z1160 21),Z4454,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u101 Z1899 101),Z5780,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2757,Z7048,Z2757,Z2757⟩⟩,⟨⟨Z509,Z3756,Z509,Z509⟩,⟨(R u27 Z1369 27),Z4602,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u108 Z2159 108),Z6138,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u57 Z2929 57),Z7266,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u6 Z691 6),(R (R Z4034 u8 8) u72 72),(R u6 Z691 6),(R u6 Z691 6)⟩,⟨Z1512,(R (R Z4756 u8 8) u72 72),Z1512,Z1512⟩,⟨(R Z2350 u38 38),Z6464,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3172,Z7707,Z3172,Z3172⟩⟩,⟨⟨(R u82 Z933 82),Z4254,(R u82 Z933 82),(R u82 Z933 82)⟩,⟨(R u80 Z1635 80),Z5376,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u80 Z2476 80),Z6680,(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3294⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3322,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u52 Z1009 52),Z4310,(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨(R (R Z1737 u33 33) u38 38),Z5461,(R (R Z1737 u33 33) u38 38),(R (R Z1737 u33 33) u38 38)⟩,⟨(R u82 Z2577 82),Z6758,(R u82 Z2577 82),(R u82 Z2577 82)⟩⟩,⟨⟨(R (R (R u6 (R Z271 u5 5) 6) u8 8) u38 38),Z3589,(R (R (R u6 (R Z271 u5 5) 6) u8 8) u38 38),(R (R (R u6 (R Z271 u5 5) 6) u8 8) u38 38)⟩,⟨(R Z1224 u8 8),Z4506,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u119 (R u101 Z1987 101) 119),Z5957,(R u119 (R u101 Z1987 101) 119),(R u119 (R u101 Z1987 101) 119)⟩,⟨Z2802,Z7122,Z2802,Z2802⟩⟩,⟨⟨(R Z589 u44 44),Z3854,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u27 Z1397 27),Z4652,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2258 108),Z6194,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u57 Z2952 57),Z7348,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z749 u16 16),Z4100,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1538,(R (R Z4827 u8 8) u72 72),Z1538,Z1538⟩,⟨Z2380,Z6504,Z2380,Z2380⟩,⟨Z3204,Z7805,Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3375,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u21 Z1055 21),Z4366,(R u21 Z1055 21),(R u21 Z1055 21)⟩,⟨(R u52 (R u35 Z1821 35) 52),Z5504,(R u52 (R u35 Z1821 35) 52),(R u52 (R u35 Z1821 35) 52)⟩,⟨(R u52 Z2654 52),Z6826,(R u52 Z2654 52),(R u52 Z2654 52)⟩⟩,⟨⟨Z406,Z3637,Z406,Z406⟩,⟨(R Z1251 u72 72),Z4542,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R Z2061 u72 72),Z5988,(R Z2061 u72 72),(R Z2061 u72 72)⟩,⟨(R u119 Z2856 119),Z7164,(R u119 Z2856 119),(R u119 Z2856 119)⟩⟩,⟨⟨(R u108 (R u80 Z610 80) 108),(R (R Z3976 u8 8) u72 72),(R u108 (R u80 Z610 80) 108),(R u108 (R u80 Z610 80) 108)⟩,⟨(R u91 Z1430 91),Z4684,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u108 Z2274 108),Z6248,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7391,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u80 Z804 80),Z4156,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u27 Z1558 27),Z4906,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2429,Z6546,Z2429,Z2429⟩,(R u119 Z3257 119)⟩⟩,⟨⟨⟨Z88,Z3434,Z88,Z88⟩,⟨(R u6 Z1111 6),Z4424,(R u6 Z1111 6),(R u6 Z1111 6)⟩,⟨(R u37 Z1885 37),Z5735,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u52 Z2672 52),Z6862,(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨Z475,Z3696,Z475,Z475⟩,⟨(R Z1331 u18 18),Z4576,(R Z1331 u18 18),(R Z1331 u18 18)⟩,⟨(R Z2140 u44 44),Z6102,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u119 Z2889 119),Z7237,(R u119 Z2889 119),(R u119 Z2889 119)⟩⟩,⟨⟨Z669,(R (R Z4008 u8 8) u72 72),Z669,Z669⟩,⟨Z1500,Z4716,Z1500,Z1500⟩,⟨(R u101 Z2320 101),Z6284,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z3132 121),Z7673,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z830,Z4218,Z830,Z830⟩,⟨(R u91 Z1597 91),Z5163,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2464,Z6612,Z2464,Z2464⟩,Z3278⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3524,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1182,Z4462,Z1182,Z1182⟩,⟨(R u101 Z1904 101),Z5848,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R Z2774 u38 38),Z7057,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u27 Z518 27),Z3763,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1379 91),Z4612,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2163,Z6148,Z2163,Z2163⟩,⟨(R u121 Z2933 121),Z7278,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u80 Z701 80),(R (R Z4042 u8 8) u72 72),(R u80 Z701 80),(R u80 Z701 80)⟩,⟨Z1516,(R (R Z4765 u8 8) u72 72),Z1516,Z1516⟩,⟨(R Z2355 u38 38),Z6473,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3179,Z7720,Z3179,Z3179⟩⟩,⟨⟨(R u27 Z941 27),Z4270,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u80 Z1646 80),Z5399,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u108 (R u80 Z2480 80) 108),Z6706,(R u108 (R u80 Z2480 80) 108),(R u108 (R u80 Z2480 80) 108)⟩,Z3300⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3331,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1021,Z4326,Z1021,Z1021⟩,⟨Z1760,Z5469,Z1760,Z1760⟩,⟨(R u82 Z2587 82),Z6768,(R u82 Z2587 82),(R u82 Z2587 82)⟩⟩,⟨⟨Z320,Z3602,Z320,Z320⟩,⟨Z1228,Z4516,Z1228,Z1228⟩,⟨(R u119 (R u101 Z2000 101) 119),Z5961,(R u119 (R u101 Z2000 101) 119),(R u119 (R u101 Z2000 101) 119)⟩,⟨(R u119 Z2834 119),Z7129,(R u119 Z2834 119),(R u119 Z2834 119)⟩⟩,⟨⟨Z593,Z3863,Z593,Z593⟩,⟨(R u27 Z1401 27),Z4660,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2262 108),Z6202,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u121 Z2973 121),Z7356,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u80 Z754 80),Z4110,(R u80 Z754 80),(R u80 Z754 80)⟩,⟨Z1542,(R (R Z4845 u8 8) u72 72),Z1542,Z1542⟩,⟨Z2386,Z6514,Z2386,Z2386⟩,⟨Z3208,Z7816,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3382,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z4386,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u52 (R u35 Z1828 35) 52),Z5508,(R u52 (R u35 Z1828 35) 52),(R u52 (R u35 Z1828 35) 52)⟩,⟨(R u52 Z2658 52),Z6833,(R u52 Z2658 52),(R u52 Z2658 52)⟩⟩,⟨⟨(R u65 Z434 65),Z3645,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4550,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u57 Z2074 57),Z5998,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u52 Z2870 52),Z7177,(R u52 Z2870 52),(R u52 Z2870 52)⟩⟩,⟨⟨Z622,(R (R Z3984 u8 8) u72 72),Z622,Z622⟩,⟨(R u21 Z1461 21),Z4692,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R u37 Z2281 37),Z6254,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7638,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u80 Z810 80),Z4174,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨(R u27 Z1566 27),Z5058,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2433,Z6558,Z2433,Z2433⟩,Z3266⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3443,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1136,Z4432,Z1136,Z1136⟩,⟨(R u101 Z1891 101),Z5749,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u37 (R u21 Z2720 21) 37),Z6875,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨Z497,Z3718,Z497,Z497⟩,⟨(R u82 Z1350 82),Z4584,(R u82 Z1350 82),(R u82 Z1350 82)⟩,⟨Z2148,Z6121,Z2148,Z2148⟩,⟨Z2899,Z7243,Z2899,Z2899⟩⟩,⟨⟨Z677,(R (R Z4016 u8 8) u72 72),Z677,Z677⟩,⟨Z1504,Z4724,Z1504,Z1504⟩,⟨Z2330,Z6450,Z2330,Z2330⟩,⟨(R u121 Z3142 121),Z7681,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u82 Z914 82),Z4234,(R u82 Z914 82),(R u82 Z914 82)⟩,⟨Z1621,Z5189,Z1621,Z1621⟩,⟨(R u108 (R u80 Z2468 80) 108),Z6620,(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,Z3282⟩⟩,⟨⟨⟨Z187,Z3547,Z187,Z187⟩,⟨(R u119 Z1194 119),Z4470,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R u101 Z1936 101),Z5854,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R Z2779 u38 38),Z7063,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u91 Z544 91),Z3810,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1383 91),Z4620,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2193 u44 44),Z6160,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2937 121),Z7286,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u80 Z709 80),Z4052,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨Z1521,(R (R Z4795 u8 8) u72 72),Z1521,Z1521⟩,⟨Z2365,Z6484,Z2365,Z2365⟩,⟨Z3192,Z7731,Z3192,Z3192⟩⟩,⟨⟨(R u91 Z967 91),Z4280,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u80 Z1651 80),Z5408,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u121 Z2519 121),Z6737,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3305⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3341,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1032,Z4350,Z1032,Z1032⟩,⟨(R u35 Z1773 35),Z5487,(R u35 Z1773 35),(R u35 Z1773 35)⟩,⟨(R u119 Z2633 119),Z6774,(R u119 Z2633 119),(R u119 Z2633 119)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3614,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1236,Z4526,Z1236,Z1236⟩,⟨(R (R Z2034 u8 8) u38 38),Z5965,(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,⟨(R u119 Z2840 119),Z7136,(R u119 Z2840 119),(R u119 Z2840 119)⟩⟩,⟨⟨(R u80 Z602 80),Z3874,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨(R u91 Z1422 91),Z4668,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2266 108),Z6221,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u121 Z2977 121),Z7371,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u80 Z759 80),Z4118,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨Z1546,(R (R Z4872 u8 8) u72 72),Z1546,Z1546⟩,⟨Z2392,Z6523,Z2392,Z2392⟩,⟨(R Z3233 u55 55),Z7847,(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3390,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u21 Z1097 21),Z4402,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R u52 Z1837 52),Z5596,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u52 Z2662 52),Z6840,(R u52 Z2662 52),(R u52 Z2662 52)⟩⟩,⟨⟨(R u65 Z450 65),Z3665,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4558,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u121 Z2106 121),Z6008,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2874,Z7183,Z2874,Z2874⟩⟩,⟨⟨(R Z640 u5 5),(R (R Z3992 u8 8) u72 72),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1476,Z4700,Z1476,Z1476⟩,⟨(R u37 Z2296 37),Z6263,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u108 Z3090 108),Z7646,(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨(R u80 Z819 80),Z4184,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u91 Z1580 91),Z5095,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2438,Z6568,Z2438,Z2438⟩,Z3270⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3449,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u21 Z1149 21),Z4444,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u101 Z1895 101),Z5774,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u119 (R u101 Z2738 101) 119),Z7042,(R u119 (R u101 Z2738 101) 119),(R u119 (R u101 Z2738 101) 119)⟩⟩,⟨⟨Z504,Z3746,Z504,Z504⟩,⟨Z1356,Z4592,Z1356,Z1356⟩,⟨(R u108 Z2155 108),Z6126,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R Z2911 u116 116),Z7251,(R Z2911 u116 116),(R Z2911 u116 116)⟩⟩,⟨⟨Z681,(R (R Z4026 u8 8) u72 72),Z681,Z681⟩,⟨Z1508,Z4732,Z1508,Z1508⟩,⟨Z2341,Z6456,Z2341,Z2341⟩,⟨(R u121 Z3150 121),Z7692,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u82 Z927 82),Z4244,(R u82 Z927 82),(R u82 Z927 82)⟩,⟨(R Z1630 u16 16),Z5322,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u108 Z2472 108),Z6664,(R u108 Z2472 108),(R u108 Z2472 108)⟩,Z3286⟩⟩,⟨⟨⟨Z191,Z3566,Z191,Z191⟩,⟨Z1205,Z4480,Z1205,Z1205⟩,⟨Z1958,Z5882,Z1958,Z1958⟩,⟨Z2791,Z7108,Z2791,Z2791⟩⟩,⟨⟨(R u91 Z555 91),Z3816,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1388 91),Z4630,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2250 108),Z6170,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u121 Z2943 121),Z7335,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z722 u70 70),Z4080,(R Z722 u70 70),(R Z722 u70 70)⟩,⟨Z1526,(R (R Z4803 u8 8) u72 72),Z1526,Z1526⟩,⟨Z2369,Z6492,Z2369,Z2369⟩,⟨Z3196,Z7747,Z3196,Z3196⟩⟩,⟨⟨(R u91 Z977 91),Z4292,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5431,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2541,Z6743,Z2541,Z2541⟩,Z3311⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3317,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z989,Z4304,Z989,Z989⟩,⟨(R (R Z1734 u33 33) u38 38),Z5450,(R (R Z1734 u33 33) u38 38),(R (R Z1734 u33 33) u38 38)⟩,⟨(R Z2566 u18 18),Z6753,(R Z2566 u18 18),(R Z2566 u18 18)⟩⟩,⟨⟨(R u6 Z264 6),Z3574,(R u6 Z264 6),(R u6 Z264 6)⟩,⟨Z1214,Z4500,Z1214,Z1214⟩,⟨(R u37 (R u35 Z1971 35) 37),Z5910,(R u37 (R u35 Z1971 35) 37),(R u37 (R u35 Z1971 35) 37)⟩,⟨Z2797,Z7117,Z2797,Z2797⟩⟩,⟨⟨Z567,Z3835,Z567,Z567⟩,⟨Z1394,Z4646,Z1394,Z1394⟩,⟨(R u108 Z2255 108),Z6190,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u57 Z2949 57),Z7343,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z739,Z4090,Z739,Z739⟩,⟨Z1535,(R (R Z4811 u8 8) u72 72),Z1535,Z1535⟩,⟨Z2377,Z6501,Z2377,Z2377⟩,⟨Z3201,Z7762,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3359,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u21 Z1047 21),Z4360,(R u21 Z1047 21),(R u21 Z1047 21)⟩,⟨(R u35 (R Z1791 u33 33) 35),Z5499,(R u35 (R Z1791 u33 33) 35),(R u35 (R Z1791 u33 33) 35)⟩,⟨(R u52 Z2651 52),Z6821,(R u52 Z2651 52),(R u52 Z2651 52)⟩⟩,⟨⟨(R Z349 u72 72),Z3632,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R Z1248 u72 72),Z4536,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2058,Z5984,Z2058,Z2058⟩,⟨(R u119 Z2853 119),Z7158,(R u119 Z2853 119),(R u119 Z2853 119)⟩⟩,⟨⟨(R u108 Z607 108),Z3888,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u91 Z1427 91),Z4678,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u108 Z2271 108),Z6230,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u121 Z2982 121),Z7385,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z766,Z4142,Z766,Z766⟩,⟨Z1551,(R (R Z4888 u8 8) u72 72),Z1551,Z1551⟩,⟨Z2414,Z6532,Z2414,Z2414⟩,(R u119 Z3246 119)⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3417,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u21 (R u6 Z1105 6) 21),Z4416,(R u21 (R u6 Z1105 6) 21),(R u21 (R u6 Z1105 6) 21)⟩,⟨(R (R Z1867 u99 99) u116 116),Z5661,(R (R Z1867 u99 99) u116 116),(R (R Z1867 u99 99) u116 116)⟩,⟨(R u52 Z2667 52),Z6857,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨Z471,Z3690,Z471,Z471⟩,⟨(R Z1328 u18 18),Z4570,(R Z1328 u18 18),(R Z1328 u18 18)⟩,⟨Z2134,Z6020,Z2134,Z2134⟩,⟨Z2879,Z7232,Z2879,Z2879⟩⟩,⟨⟨Z665,(R (R Z4002 u8 8) u72 72),Z665,Z665⟩,⟨Z1496,Z4710,Z1496,Z1496⟩,⟨(R u101 Z2313 101),Z6274,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z3106 57),Z7662,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z4204,(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u91 Z1591 91),Z5144,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R (R Z2460 u16 16) u44 44),Z6609,(R (R Z2460 u16 16) u44 44),(R (R Z2460 u16 16) u44 44)⟩,Z3275⟩⟩,⟨⟨⟨Z161,Z3512,Z161,Z161⟩,⟨(R u21 Z1162 21),Z4456,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u101 Z1901 101),Z5783,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2758,Z7050,Z2758,Z2758⟩⟩,⟨⟨Z510,Z3758,Z510,Z510⟩,⟨(R u27 Z1372 27),Z4604,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2160,Z6140,Z2160,Z2160⟩,⟨(R u121 Z2930 121),Z7267,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4036 u8 8) u72 72),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1513,(R (R Z4757 u8 8) u72 72),Z1513,Z1513⟩,⟨(R Z2351 u38 38),Z6469,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3173,Z7709,Z3173,Z3173⟩⟩,⟨⟨(R u82 Z934 82),Z4256,(R u82 Z934 82),(R u82 Z934 82)⟩,⟨(R u80 Z1640 80),Z5377,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u80 Z2477 80),Z6686,(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3295⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3326,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1010 u18 18),Z4312,(R Z1010 u18 18),(R Z1010 u18 18)⟩,⟨Z1752,Z5462,Z1752,Z1752⟩,⟨Z2584,Z6759,Z2584,Z2584⟩⟩,⟨⟨(R (R u6 (R Z272 u5 5) 6) u38 38),Z3593,(R (R u6 (R Z272 u5 5) 6) u38 38),(R (R u6 (R Z272 u5 5) 6) u38 38)⟩,⟨(R Z1225 u8 8),Z4510,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u101 Z1988 101),Z5958,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨Z2803,Z7123,Z2803,Z2803⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z3858,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u27 Z1398 27),Z4654,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2259 108),Z6195,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u57 Z2953 57),Z7350,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u80 Z751 80),Z4102,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨Z1539,(R (R Z4834 u8 8) u72 72),Z1539,Z1539⟩,⟨Z2381,Z6509,Z2381,Z2381⟩,⟨Z3205,Z7807,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3376,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u21 Z1057 21),Z4368,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u35 Z1822 35),Z5505,(R u35 Z1822 35),(R u35 Z1822 35)⟩,⟨(R u52 Z2655 52),Z6828,(R u52 Z2655 52),(R u52 Z2655 52)⟩⟩,⟨⟨(R u1 Z411 1),Z3641,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1252 u72 72),Z4544,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R Z2062 u72 72),Z5990,(R Z2062 u72 72),(R Z2062 u72 72)⟩,⟨(R u119 Z2857 119),Z7166,(R u119 Z2857 119),(R u119 Z2857 119)⟩⟩,⟨⟨Z618,(R (R Z3978 u8 8) u72 72),Z618,Z618⟩,⟨Z1446,Z4686,Z1446,Z1446⟩,⟨(R u108 Z2275 108),Z6249,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7633,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u80 Z806 80),Z4160,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u27 Z1559 27),Z4917,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2430,Z6548,Z2430,Z2430⟩,Z3260⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3437,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u6 Z1115 6),Z4426,(R u6 Z1115 6),(R u6 Z1115 6)⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),Z5737,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38)⟩,⟨Z2700,Z6869,Z2700,Z2700⟩⟩,⟨⟨Z478,Z3708,Z478,Z478⟩,⟨(R u82 Z1344 82),Z4578,(R u82 Z1344 82),(R u82 Z1344 82)⟩,⟨(R u108 Z2144 108),Z6105,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u119 Z2893 119),Z7238,(R u119 Z2893 119),(R u119 Z2893 119)⟩⟩,⟨⟨Z670,(R (R Z4010 u8 8) u72 72),Z670,Z670⟩,⟨Z1501,Z4718,Z1501,Z1501⟩,⟨(R u101 Z2322 101),Z6289,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z3136 121),Z7675,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u82 (R u65 Z859 65) 82),Z4220,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨(R u91 Z1598 91),Z5168,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u80 Z2465 80),Z6617,(R u80 Z2465 80),(R u80 Z2465 80)⟩,Z3279⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3525,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u119 Z1183 119),Z4464,(R u119 Z1183 119),(R u119 Z1183 119)⟩,⟨(R u101 Z1932 101),Z5849,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨(R Z2776 u38 38),Z7058,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u27 Z522 27),Z3764,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1380 91),Z4614,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2168,Z6149,Z2168,Z2168⟩,⟨(R u121 Z2934 121),Z7280,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z703,(R (R Z4044 u8 8) u72 72),Z703,Z703⟩,⟨Z1517,(R (R Z4789 u8 8) u72 72),Z1517,Z1517⟩,⟨Z2356,Z6474,Z2356,Z2356⟩,⟨Z3186,Z7722,Z3186,Z3186⟩⟩,⟨⟨(R u27 Z945 27),Z4272,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1647,Z5403,Z1647,Z1647⟩,⟨(R u80 Z2481 80),Z6731,(R u80 Z2481 80),(R u80 Z2481 80)⟩,Z3301⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3333,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u82 Z1026 82),Z4334,(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨Z1761,Z5471,Z1761,Z1761⟩,⟨(R Z2588 u116 116),Z6769,(R Z2588 u116 116),(R Z2588 u116 116)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3603,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨Z1229,Z4518,Z1229,Z1229⟩,⟨Z2011,Z5962,Z2011,Z2011⟩,⟨(R u119 Z2836 119),Z7131,(R u119 Z2836 119),(R u119 Z2836 119)⟩⟩,⟨⟨(R u108 Z595 108),Z3864,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u27 Z1402 27),Z4662,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2263 108),Z6204,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u121 Z2974 121),Z7357,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u80 Z755 80),Z4112,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1543,(R (R Z4857 u8 8) u72 72),Z1543,Z1543⟩,⟨Z2387,Z6515,Z2387,Z2387⟩,⟨Z3209,Z7834,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3384,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z4390,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u52 Z1830 52),Z5525,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u52 Z2659 52),Z6834,(R u52 Z2659 52),(R u52 Z2659 52)⟩⟩,⟨⟨(R u65 Z437 65),Z3651,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4552,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u57 Z2076 57),Z6000,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u52 Z2871 52),Z7178,(R u52 Z2871 52),(R u52 Z2871 52)⟩⟩,⟨⟨Z628,(R (R Z3986 u8 8) u72 72),Z628,Z628⟩,⟨Z1463,Z4694,Z1463,Z1463⟩,⟨(R u37 Z2285 37),Z6256,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7640,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u80 Z813 80),Z4176,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u27 Z1570 27),Z5089,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2434,Z6559,Z2434,Z2434⟩,Z3267⟩⟩,⟨⟨⟨(R u35 (R u1 Z101 1) 35),Z3445,(R u35 (R u1 Z101 1) 35),(R u35 (R u1 Z101 1) 35)⟩,⟨(R u82 Z1139 82),Z4436,(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨(R u101 Z1892 101),Z5751,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u119 (R u101 Z2729 101) 119),Z6877,(R u119 (R u101 Z2729 101) 119),(R u119 (R u101 Z2729 101) 119)⟩⟩,⟨⟨Z498,Z3719,Z498,Z498⟩,⟨(R u82 Z1351 82),Z4586,(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨Z2150,Z6122,Z2150,Z2150⟩,⟨Z2900,Z7245,Z2900,Z2900⟩⟩,⟨⟨Z678,(R (R Z4020 u8 8) u72 72),Z678,Z678⟩,⟨Z1505,Z4726,Z1505,Z1505⟩,⟨Z2333,Z6451,Z2333,Z2333⟩,⟨(R u121 Z3143 121),Z7686,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u82 Z920 82),Z4238,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨(R Z1627 u16 16),Z5214,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨Z2469,Z6626,Z2469,Z2469⟩,Z3283⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3550,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R Z1195 u85 85),Z4472,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u101 Z1937 101),Z5857,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2781,Z7065,Z2781,Z2781⟩⟩,⟨⟨(R u91 Z548 91),Z3811,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1384 91),Z4622,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2197 108),Z6165,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z2939 121),Z7291,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u80 Z710 80),Z4070,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨Z1522,(R (R Z4796 u8 8) u72 72),Z1522,Z1522⟩,⟨Z2366,Z6489,Z2366,Z2366⟩,⟨Z3193,Z7742,Z3193,Z3193⟩⟩,⟨⟨(R u91 Z970 91),Z4286,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u80 Z1652 80),Z5409,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u121 Z2525 121),Z6738,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3306⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3351,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1040 u116 116),Z4352,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u35 (R Z1786 u33 33) 35),Z5490,(R u35 (R Z1786 u33 33) 35),(R u35 (R Z1786 u33 33) 35)⟩,⟨(R (R Z2644 u99 99) u116 116),Z6776,(R (R Z2644 u99 99) u116 116),(R (R Z2644 u99 99) u116 116)⟩⟩,⟨⟨(R Z326 u5 5),Z3615,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1238,Z4528,Z1238,Z1238⟩,⟨(R (R Z2035 u8 8) u38 38),Z5966,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R u119 Z2841 119),Z7146,(R u119 Z2841 119),(R u119 Z2841 119)⟩⟩,⟨⟨(R u80 Z603 80),Z3875,(R u80 Z603 80),(R u80 Z603 80)⟩,⟨(R u91 Z1423 91),Z4670,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2267 108),Z6222,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u121 Z2978 121),Z7372,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u80 Z760 80),Z4124,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨Z1547,(R (R Z4883 u8 8) u72 72),Z1547,Z1547⟩,⟨Z2395,Z6524,Z2395,Z2395⟩,Z3234⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3401,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u21 (R u6 Z1098 6) 21),Z4406,(R u21 (R u6 Z1098 6) 21),(R u21 (R u6 Z1098 6) 21)⟩,⟨(R u108 Z1855 108),Z5606,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u52 Z2663 52),Z6842,(R u52 Z2663 52),(R u52 Z2663 52)⟩⟩,⟨⟨Z459,Z3666,Z459,Z459⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4560,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u121 Z2109 121),Z6009,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2875,Z7185,Z2875,Z2875⟩⟩,⟨⟨(R Z642 u5 5),(R (R Z3994 u8 8) u72 72),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1477,Z4702,Z1477,Z1477⟩,⟨(R u101 Z2304 101),Z6264,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u108 Z3094 108),Z7647,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R u80 Z822 80),Z4186,(R u80 Z822 80),(R u80 Z822 80)⟩,⟨(R u91 Z1584 91),Z5098,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2443,Z6605,Z2443,Z2443⟩,Z3271⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3456,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u21 Z1150 21),Z4446,(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R u101 Z1896 101),Z5775,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u119 (R u101 Z2740 101) 119),Z7043,(R u119 (R u101 Z2740 101) 119),(R u119 (R u101 Z2740 101) 119)⟩⟩,⟨⟨Z506,Z3747,Z506,Z506⟩,⟨(R u27 Z1363 27),Z4594,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2156 108),Z6130,(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u57 Z2917 57),Z7252,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u6 Z688 6),(R (R Z4028 u8 8) u72 72),(R u6 Z688 6),(R u6 Z688 6)⟩,⟨Z1509,(R (R Z4747 u8 8) u72 72),Z1509,Z1509⟩,⟨Z2342,Z6461,Z2342,Z2342⟩,⟨Z3155,Z7694,Z3155,Z3155⟩⟩,⟨⟨(R u82 Z930 82),Z4246,(R u82 Z930 82),(R u82 Z930 82)⟩,⟨(R Z1631 u16 16),Z5323,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u108 Z2473 108),Z6669,(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3291⟩⟩,⟨⟨⟨(R Z192 u72 72),Z3568,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1206,Z4482,Z1206,Z1206⟩,⟨(R u37 (R u35 Z1959 35) 37),Z5887,(R u37 (R u35 Z1959 35) 37),(R u37 (R u35 Z1959 35) 37)⟩,⟨Z2792,Z7110,Z2792,Z2792⟩⟩,⟨⟨(R u91 Z557 91),Z3817,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1389 91),Z4634,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2251 108),Z6185,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u121 Z2944 121),Z7337,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z724,Z4082,Z724,Z724⟩,⟨Z1527,(R (R Z4806 u8 8) u72 72),Z1527,Z1527⟩,⟨Z2371,Z6493,Z2371,Z2371⟩,⟨Z3197,Z7754,Z3197,Z3197⟩⟩,⟨⟨(R u91 Z979 91),Z4294,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5432,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u52 Z2544 52),Z6745,(R u52 Z2544 52),(R u52 Z2544 52)⟩,Z3313⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3319,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u52 Z999 52),Z4306,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R (R Z1735 u33 33) u38 38),Z5452,(R (R Z1735 u33 33) u38 38),(R (R Z1735 u33 33) u38 38)⟩,⟨Z2573,Z6754,Z2573,Z2573⟩⟩,⟨⟨(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38),Z3575,(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38),(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38)⟩,⟨Z1216,Z4502,Z1216,Z1216⟩,⟨(R u37 Z1973 37),Z5915,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2800,Z7118,Z2800,Z2800⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z3840,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u27 Z1395 27),Z4648,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2256 108),Z6192,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u57 Z2950 57),Z7345,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z744,Z4094,Z744,Z744⟩,⟨Z1536,(R (R Z4812 u8 8) u72 72),Z1536,Z1536⟩,⟨Z2378,Z6502,Z2378,Z2378⟩,⟨Z3202,Z7767,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3372,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u21 Z1049 21),Z4362,(R u21 Z1049 21),(R u21 Z1049 21)⟩,⟨Z1818,Z5500,Z1818,Z1818⟩,⟨(R u52 Z2652 52),Z6823,(R u52 Z2652 52),(R u52 Z2652 52)⟩⟩,⟨⟨(R Z350 u72 72),Z3633,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨Z1249,Z4538,Z1249,Z1249⟩,⟨(R Z2059 u72 72),Z5985,(R Z2059 u72 72),(R Z2059 u72 72)⟩,⟨(R u119 Z2854 119),Z7160,(R u119 Z2854 119),(R u119 Z2854 119)⟩⟩,⟨⟨(R u80 Z608 80),Z3891,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨(R u91 Z1428 91),Z4680,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u108 Z2272 108),Z6245,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7387,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z768,Z4148,Z768,Z768⟩,⟨Z1552,(R (R Z4899 u8 8) u72 72),Z1552,Z1552⟩,⟨Z2418,Z6538,Z2418,Z2418⟩,Z3247⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3432,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u6 Z1109 6),Z4418,(R u6 Z1109 6),(R u6 Z1109 6)⟩,⟨(R u37 Z1879 37),Z5665,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u52 Z2668 52),Z6858,(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨Z472,Z3691,Z472,Z472⟩,⟨(R Z1329 u18 18),Z4572,(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨Z2135,Z6028,Z2135,Z2135⟩,⟨(R u119 Z2887 119),Z7233,(R u119 Z2887 119),(R u119 Z2887 119)⟩⟩,⟨⟨Z666,(R (R Z4004 u8 8) u72 72),Z666,Z666⟩,⟨(R Z1498 u85 85),Z4712,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u101 Z2316 101),Z6276,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z3112 57),Z7664,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u80 (R Z828 u72 72) 80),Z4212,(R u80 (R Z828 u72 72) 80),(R u80 (R Z828 u72 72) 80)⟩,⟨(R u91 Z1592 91),Z5153,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u108 Z2462 108),Z6610,(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3276⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3517,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1180,Z4458,Z1180,Z1180⟩,⟨(R u101 Z1902 101),Z5840,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2764,Z7052,Z2764,Z2764⟩⟩,⟨⟨Z511,Z3759,Z511,Z511⟩,⟨(R u27 Z1377 27),Z4606,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2161,Z6145,Z2161,Z2161⟩,⟨(R u121 Z2931 121),Z7269,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u80 Z698 80),(R (R Z4038 u8 8) u72 72),(R u80 Z698 80),(R u80 Z698 80)⟩,⟨Z1514,(R (R Z4761 u8 8) u72 72),Z1514,Z1514⟩,⟨(R Z2353 u38 38),Z6470,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3174,Z7711,Z3174,Z3174⟩⟩,⟨⟨(R u82 Z935 82),Z4262,(R u82 Z935 82),(R u82 Z935 82)⟩,⟨(R u80 Z1642 80),Z5378,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u108 Z2478 108),Z6688,(R u108 Z2478 108),(R u108 Z2478 108)⟩,Z3297⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3327,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨(R u82 Z1016 82),Z4318,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨Z1755,Z5463,Z1755,Z1755⟩,⟨(R u82 Z2585 82),Z6761,(R u82 Z2585 82),(R u82 Z2585 82)⟩⟩,⟨⟨Z300,Z3595,Z300,Z300⟩,⟨(R Z1226 u8 8),Z4512,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u119 (R u101 Z1998 101) 119),Z5959,(R u119 (R u101 Z1998 101) 119),(R u119 (R u101 Z1998 101) 119)⟩,⟨Z2804,Z7125,Z2804,Z2804⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z3860,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u27 Z1399 27),Z4656,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2260 108),Z6196,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u57 Z2955 57),Z7352,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u80 Z752 80),Z4106,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨Z1540,(R (R Z4836 u8 8) u72 72),Z1540,Z1540⟩,⟨Z2382,Z6510,Z2382,Z2382⟩,⟨Z3206,Z7809,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3378,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u21 Z1060 21),Z4370,(R u21 Z1060 21),(R u21 Z1060 21)⟩,⟨(R u52 (R u35 Z1824 35) 52),Z5506,(R u52 (R u35 Z1824 35) 52),(R u52 (R u35 Z1824 35) 52)⟩,⟨(R u52 Z2656 52),Z6829,(R u52 Z2656 52),(R u52 Z2656 52)⟩⟩,⟨⟨(R u1 Z417 1),Z3642,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R Z1253 u72 72),Z4546,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R Z2063 u72 72),Z5992,(R Z2063 u72 72),(R Z2063 u72 72)⟩,⟨(R u119 Z2858 119),Z7171,(R u119 Z2858 119),(R u119 Z2858 119)⟩⟩,⟨⟨Z619,(R (R Z3980 u8 8) u72 72),Z619,Z619⟩,⟨Z1447,Z4688,Z1447,Z1447⟩,⟨Z2276,Z6250,Z2276,Z2276⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7635,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u80 Z807 80),Z4162,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u27 Z1560 27),Z4962,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2431,Z6550,Z2431,Z2431⟩,Z3264⟩⟩,⟨⟨⟨(R u35 (R u1 Z92 1) 35),Z3439,(R u35 (R u1 Z92 1) 35),(R u35 (R u1 Z92 1) 35)⟩,⟨(R u82 Z1132 82),Z4428,(R u82 Z1132 82),(R u82 Z1132 82)⟩,⟨(R u101 Z1889 101),Z5747,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z6871,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨Z481,Z3713,Z481,Z481⟩,⟨Z1345,Z4580,Z1345,Z1345⟩,⟨(R u108 Z2145 108),Z6106,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u119 Z2894 119),Z7240,(R u119 Z2894 119),(R u119 Z2894 119)⟩⟩,⟨⟨Z671,(R (R Z4012 u8 8) u72 72),Z671,Z671⟩,⟨Z1502,Z4720,Z1502,Z1502⟩,⟨Z2325,Z6292,Z2325,Z2325⟩,⟨(R u121 Z3137 121),Z7677,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u82 (R u65 Z866 65) 82),Z4226,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1606,Z5174,Z1606,Z1606⟩,⟨(R u108 Z2466 108),Z6618,(R u108 Z2466 108),(R u108 Z2466 108)⟩,Z3280⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3545,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u119 Z1184 119),Z4466,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨(R u101 Z1933 101),Z5851,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨(R Z2777 u38 38),Z7060,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u27 Z524 27),Z3783,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u91 Z1381 91),Z4616,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2170,Z6150,Z2170,Z2170⟩,⟨(R u121 Z2935 121),Z7282,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z704,(R (R Z4046 u8 8) u72 72),Z704,Z704⟩,⟨Z1518,(R (R Z4793 u8 8) u72 72),Z1518,Z1518⟩,⟨Z2358,Z6476,Z2358,Z2358⟩,⟨Z3187,Z7724,Z3187,Z3187⟩⟩,⟨⟨(R u27 Z954 27),Z4276,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u80 Z1648 80),Z5404,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u57 Z2490 57),Z6732,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3303⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3337,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u82 Z1027 82),Z4342,(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨Z1762,Z5481,Z1762,Z1762⟩,⟨Z2594,Z6771,Z2594,Z2594⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3604,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨Z1232,Z4520,Z1232,Z1232⟩,⟨(R Z2032 u38 38),Z5963,(R Z2032 u38 38),(R Z2032 u38 38)⟩,⟨(R u119 Z2837 119),Z7132,(R u119 Z2837 119),(R u119 Z2837 119)⟩⟩,⟨⟨(R u80 Z596 80),Z3866,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R u27 Z1404 27),Z4664,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2264 108),Z6209,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u121 Z2975 121),Z7359,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u80 Z757 80),Z4114,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1544,(R (R Z4861 u8 8) u72 72),Z1544,Z1544⟩,⟨Z2388,Z6516,Z2388,Z2388⟩,⟨Z3210,Z7836,Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3385,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z4394,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨Z1831,Z5587,Z1831,Z1831⟩,⟨(R u52 Z2660 52),Z6836,(R u52 Z2660 52),(R u52 Z2660 52)⟩⟩,⟨⟨(R u65 Z441 65),Z3661,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4554,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u121 Z2093 121),Z6005,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u52 Z2872 52),Z7180,(R u52 Z2872 52),(R u52 Z2872 52)⟩⟩,⟨⟨Z634,(R (R Z3988 u8 8) u72 72),Z634,Z634⟩,⟨(R u21 Z1467 21),Z4696,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨(R u37 Z2291 37),Z6261,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3052,Z7642,Z3052,Z3052⟩⟩,⟨⟨(R u80 Z815 80),Z4178,(R u80 Z815 80),(R u80 Z815 80)⟩,⟨(R u27 Z1571 27),Z5090,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2435,Z6560,Z2435,Z2435⟩,Z3268⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3446,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1145 u70 70) u85 85),Z4438,(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨(R u101 Z1893 101),Z5770,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u101 Z2732 101),Z6882,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z501,Z3742,Z501,Z501⟩,⟨Z1352,Z4588,Z1352,Z1352⟩,⟨Z2152,Z6123,Z2152,Z2152⟩,⟨Z2901,Z7247,Z2901,Z2901⟩⟩,⟨⟨(R u6 Z679 6),(R (R Z4022 u8 8) u72 72),(R u6 Z679 6),(R u6 Z679 6)⟩,⟨Z1506,Z4728,Z1506,Z1506⟩,⟨Z2336,Z6452,Z2336,Z2336⟩,⟨(R u121 Z3144 121),Z7689,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u82 Z922 82),Z4240,(R u82 Z922 82),(R u82 Z922 82)⟩,⟨Z1628,Z5215,Z1628,Z1628⟩,⟨(R u80 Z2470 80),Z6628,(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3284⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3563,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1201,Z4474,Z1201,Z1201⟩,⟨(R u101 Z1939 101),Z5863,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2784,Z7067,Z2784,Z2784⟩⟩,⟨⟨(R u91 Z550 91),Z3813,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1385 91),Z4624,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2203 108),Z6166,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 Z2940 121),Z7332,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u80 Z713 80),Z4072,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨Z1524,(R (R Z4800 u8 8) u72 72),Z1524,Z1524⟩,⟨Z2367,Z6490,Z2367,Z2367⟩,⟨Z3194,Z7743,Z3194,Z3194⟩⟩,⟨⟨(R u91 Z971 91),Z4288,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1654,Z5412,Z1654,Z1654⟩,⟨(R u121 Z2529 121),Z6740,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3308⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3352,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u21 Z1043 21),Z4354,(R u21 Z1043 21),(R u21 Z1043 21)⟩,⟨(R u35 (R Z1787 u33 33) 35),Z5492,(R u35 (R Z1787 u33 33) 35),(R u35 (R Z1787 u33 33) 35)⟩,⟨(R u52 Z2648 52),Z6778,(R u52 Z2648 52),(R u52 Z2648 52)⟩⟩,⟨⟨Z343,Z3616,Z343,Z343⟩,⟨Z1240,Z4530,Z1240,Z1240⟩,⟨(R (R Z2037 u8 8) u38 38),Z5968,(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,⟨(R u119 Z2847 119),Z7147,(R u119 Z2847 119),(R u119 Z2847 119)⟩⟩,⟨⟨(R u108 (R u80 Z604 80) 108),Z3880,(R u108 (R u80 Z604 80) 108),(R u108 (R u80 Z604 80) 108)⟩,⟨(R u91 Z1424 91),Z4672,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u108 Z2268 108),Z6223,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u121 Z2979 121),Z7374,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z763,Z4130,Z763,Z763⟩,⟨Z1548,(R (R Z4884 u8 8) u72 72),Z1548,Z1548⟩,⟨Z2398,Z6529,Z2398,Z2398⟩,(R Z3236 u55 55)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3403,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u21 Z1099 21),Z4408,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z1857,Z5612,Z1857,Z1857⟩,⟨(R u52 Z2664 52),Z6843,(R u52 Z2664 52),(R u52 Z2664 52)⟩⟩,⟨⟨Z460,Z3668,Z460,Z460⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4562,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2112,Z6010,Z2112,Z2112⟩,⟨(R u52 Z2876 52),Z7227,(R u52 Z2876 52),(R u52 Z2876 52)⟩⟩,⟨⟨(R Z643 u5 5),(R (R Z3996 u8 8) u72 72),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1483,Z4704,Z1483,Z1483⟩,⟨(R u101 Z2307 101),Z6269,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u108 Z3097 108),Z7649,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨(R u80 (R Z824 u72 72) 80),Z4190,(R u80 (R Z824 u72 72) 80),(R u80 (R Z824 u72 72) 80)⟩,⟨(R u91 Z1585 91),Z5099,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2449,Z6606,Z2449,Z2449⟩,Z3272⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3462,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u21 Z1151 21),Z4448,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u101 Z1897 101),Z5776,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2753,Z7045,Z2753,Z2753⟩⟩,⟨⟨Z507,Z3749,Z507,Z507⟩,⟨(R u27 Z1365 27),Z4596,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2157 108),Z6132,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u57 Z2918 57),Z7254,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u6 Z689 6),(R (R Z4030 u8 8) u72 72),(R u6 Z689 6),(R u6 Z689 6)⟩,⟨Z1510,(R (R Z4753 u8 8) u72 72),Z1510,Z1510⟩,⟨Z2345,Z6462,Z2345,Z2345⟩,⟨Z3158,Z7696,Z3158,Z3158⟩⟩,⟨⟨(R u82 Z931 82),Z4250,(R u82 Z931 82),(R u82 Z931 82)⟩,⟨(R Z1632 u16 16),Z5348,(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u108 (R u80 Z2474 80) 108),Z6670,(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩,Z3292⟩⟩,⟨⟨⟨(R Z193 u72 72),Z3569,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1208,Z4486,Z1208,Z1208⟩,⟨(R u37 Z1960 37),Z5890,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2794,Z7112,Z2794,Z2794⟩⟩,⟨⟨(R u91 Z558 91),Z3823,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1390 91),Z4636,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2252 108),Z6186,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 Z2945 121),Z7338,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z735,Z4084,Z735,Z735⟩,⟨Z1528,(R (R Z4807 u8 8) u72 72),Z1528,Z1528⟩,⟨Z2374,Z6494,Z2374,Z2374⟩,⟨Z3198,Z7756,Z3198,Z3198⟩⟩,⟨⟨(R u91 Z980 91),Z4296,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1712,Z5439,Z1712,Z1712⟩,⟨(R u52 Z2552 52),Z6747,(R u52 Z2552 52),(R u52 Z2552 52)⟩,Z3314⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3321,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u52 Z1008 52),Z4308,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R Z1736 u33 33),Z5460,(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u82 Z2574 82),Z6756,(R u82 Z2574 82),(R u82 Z2574 82)⟩⟩,⟨⟨(R (R (R u6 (R Z270 u5 5) 6) u8 8) u38 38),Z3578,(R (R (R u6 (R Z270 u5 5) 6) u8 8) u38 38),(R (R (R u6 (R Z270 u5 5) 6) u8 8) u38 38)⟩,⟨(R Z1222 u8 8),Z4504,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u101 Z1986 101),Z5922,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨Z2801,Z7120,Z2801,Z2801⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z3841,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u27 Z1396 27),Z4650,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2257 108),Z6193,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u57 Z2951 57),Z7347,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z747 u16 16),Z4096,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1537,(R (R Z4826 u8 8) u72 72),Z1537,Z1537⟩,⟨Z2379,Z6503,Z2379,Z2379⟩,⟨Z3203,Z7803,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3373,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u21 Z1051 21),Z4364,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R u35 Z1819 35),Z5503,(R u35 Z1819 35),(R u35 Z1819 35)⟩,⟨(R u52 Z2653 52),Z6824,(R u52 Z2653 52),(R u52 Z2653 52)⟩⟩,⟨⟨Z352,Z3635,Z352,Z352⟩,⟨(R Z1250 u72 72),Z4540,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R Z2060 u72 72),Z5986,(R Z2060 u72 72),(R Z2060 u72 72)⟩,⟨(R u119 Z2855 119),Z7162,(R u119 Z2855 119),(R u119 Z2855 119)⟩⟩,⟨⟨(R u108 (R u80 Z609 80) 108),(R (R Z3974 u8 8) u72 72),(R u108 (R u80 Z609 80) 108),(R u108 (R u80 Z609 80) 108)⟩,⟨(R u91 Z1429 91),Z4682,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u108 Z2273 108),Z6246,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7389,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z776,Z4150,Z776,Z776⟩,⟨(R u27 Z1554 27),(R (R Z4900 u8 8) u72 72),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2427,Z6540,Z2427,Z2427⟩,(R u119 Z3251 119)⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3433,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1110,Z4422,Z1110,Z1110⟩,⟨(R u37 Z1880 37),Z5734,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u52 Z2669 52),Z6860,(R u52 Z2669 52),(R u52 Z2669 52)⟩⟩,⟨⟨Z474,Z3694,Z474,Z474⟩,⟨Z1330,Z4574,Z1330,Z1330⟩,⟨(R Z2138 u44 44),Z6101,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u119 Z2888 119),Z7235,(R u119 Z2888 119),(R u119 Z2888 119)⟩⟩,⟨⟨Z668,(R (R Z4006 u8 8) u72 72),Z668,Z668⟩,⟨(R Z1499 u85 85),Z4714,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u101 Z2317 101),Z6282,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 Z3118 57),Z7666,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u80 (R Z829 u72 72) 80),Z4214,(R u80 (R Z829 u72 72) 80),(R u80 (R Z829 u72 72) 80)⟩,⟨(R u91 Z1596 91),Z5161,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2463,Z6611,Z2463,Z2463⟩,Z3277⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3519,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u119 Z1181 119),Z4460,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R u101 Z1903 101),Z5847,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2766,Z7056,Z2766,Z2766⟩⟩,⟨⟨(R u27 Z515 27),Z3760,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u91 Z1378 91),Z4608,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2162,Z6146,Z2162,Z2162⟩,⟨(R u121 Z2932 121),Z7271,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u80 Z700 80),(R (R Z4040 u8 8) u72 72),(R u80 Z700 80),(R u80 Z700 80)⟩,⟨Z1515,(R (R Z4764 u8 8) u72 72),Z1515,Z1515⟩,⟨(R Z2354 u38 38),Z6472,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3178,Z7718,Z3178,Z3178⟩⟩,⟨⟨Z936,Z4266,Z936,Z936⟩,⟨(R u80 Z1644 80),Z5379,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u108 (R u80 Z2479 80) 108),Z6705,(R u108 (R u80 Z2479 80) 108),(R u108 (R u80 Z2479 80) 108)⟩,Z3299⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3328,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u82 Z1018 82),Z4322,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨Z1759,Z5468,Z1759,Z1759⟩,⟨(R u82 Z2586 82),Z6767,(R u82 Z2586 82),(R u82 Z2586 82)⟩⟩,⟨⟨Z317,Z3598,Z317,Z317⟩,⟨(R Z1227 u8 8),Z4514,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u101 Z1999 101),Z5960,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2805,Z7127,Z2805,Z2805⟩⟩,⟨⟨(R u80 Z592 80),Z3861,(R u80 Z592 80),(R u80 Z592 80)⟩,⟨(R u27 Z1400 27),Z4658,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2261 108),Z6201,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u57 Z2956 57),Z7354,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u80 Z753 80),Z4108,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨Z1541,(R (R Z4838 u8 8) u72 72),Z1541,Z1541⟩,⟨Z2383,Z6513,Z2383,Z2383⟩,⟨Z3207,Z7811,Z3207,Z3207⟩⟩⟩,⟨⟨⟨Z35,Z3380,Z35,Z35⟩,⟨(R u21 (R Z1063 u5 5) 21),Z4382,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u35 Z1825 35),Z5507,(R u35 Z1825 35),(R u35 Z1825 35)⟩,⟨(R u52 Z2657 52),Z6831,(R u52 Z2657 52),(R u52 Z2657 52)⟩⟩,⟨⟨Z429,Z3644,Z429,Z429⟩,⟨Z1254,Z4548,Z1254,Z1254⟩,⟨(R u57 Z2067 57),Z5997,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2859,Z7176,Z2859,Z2859⟩⟩,⟨⟨Z621,(R (R Z3982 u8 8) u72 72),Z621,Z621⟩,⟨(R u21 Z1455 21),Z4690,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u37 Z2278 37),Z6252,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7637,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u80 Z809 80),Z4164,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R u27 Z1565 27),Z5052,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2432,Z6557,Z2432,Z2432⟩,Z3265⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3441,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u82 Z1134 82),Z4430,(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨(R u101 Z1890 101),Z5748,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u37 (R u21 Z2719 21) 37),Z6873,(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩⟩,⟨⟨Z484,Z3716,Z484,Z484⟩,⟨(R u82 Z1347 82),Z4582,(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨(R u108 Z2147 108),Z6108,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u119 Z2895 119),Z7242,(R u119 Z2895 119),(R u119 Z2895 119)⟩⟩,⟨⟨(R u6 Z676 6),(R (R Z4014 u8 8) u72 72),(R u6 Z676 6),(R u6 Z676 6)⟩,⟨Z1503,Z4722,Z1503,Z1503⟩,⟨Z2329,Z6449,Z2329,Z2329⟩,⟨(R u121 Z3138 121),Z7679,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u82 Z913 82),Z4228,(R u82 Z913 82),(R u82 Z913 82)⟩,⟨Z1617,Z5188,Z1617,Z1617⟩,⟨(R u108 Z2467 108),Z6619,(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3281⟩⟩,⟨⟨⟨Z177,Z3546,Z177,Z177⟩,⟨(R u119 Z1193 119),Z4468,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u101 Z1934 101),Z5853,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R Z2778 u38 38),Z7062,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u27 Z531 27),Z3799,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1382 91),Z4618,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u35 Z2188 35),Z6158,(R u35 Z2188 35),(R u35 Z2188 35)⟩,⟨(R u121 Z2936 121),Z7284,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z707,(R (R Z4048 u8 8) u72 72),Z707,Z707⟩,⟨Z1519,(R (R Z4794 u8 8) u72 72),Z1519,Z1519⟩,⟨Z2362,Z6482,Z2362,Z2362⟩,⟨Z3188,Z7726,Z3188,Z3188⟩⟩,⟨⟨(R u91 Z964 91),Z4278,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u80 Z1649 80),Z5405,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u121 Z2516 121),Z6736,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3304⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3339,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u82 Z1029 82),Z4344,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨Z1763,Z5484,Z1763,Z1763⟩,⟨(R u52 (R u35 Z2604 35) 52),Z6773,(R u52 (R u35 Z2604 35) 52),(R u52 (R u35 Z2604 35) 52)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3613,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z1234,Z4522,Z1234,Z1234⟩,⟨(R (R Z2033 u8 8) u38 38),Z5964,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u119 Z2839 119),Z7134,(R u119 Z2839 119),(R u119 Z2839 119)⟩⟩,⟨⟨(R u108 (R u80 Z598 80) 108),Z3868,(R u108 (R u80 Z598 80) 108),(R u108 (R u80 Z598 80) 108)⟩,⟨(R u91 Z1421 91),Z4666,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2265 108),Z6210,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 Z2976 121),Z7361,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u80 Z758 80),Z4116,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1545,(R (R Z4864 u8 8) u72 72),Z1545,Z1545⟩,⟨Z2389,Z6522,Z2389,Z2389⟩,⟨Z3211,Z7841,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3388,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1095,Z4396,Z1095,Z1095⟩,⟨(R u52 Z1834 52),Z5594,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u52 Z2661 52),Z6838,(R u52 Z2661 52),(R u52 Z2661 52)⟩⟩,⟨⟨(R u65 Z443 65),Z3663,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4556,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u121 Z2096 121),Z6006,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2873,Z7182,Z2873,Z2873⟩⟩,⟨⟨(R Z639 u5 5),(R (R Z3990 u8 8) u72 72),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1470,Z4698,Z1470,Z1470⟩,⟨(R u37 Z2294 37),Z6262,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R Z3075 u44 44),Z7644,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R u80 Z816 80),Z4180,(R u80 Z816 80),(R u80 Z816 80)⟩,⟨(R u27 Z1572 27),Z5091,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2437,Z6566,Z2437,Z2437⟩,Z3269⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3447,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1148,Z4442,Z1148,Z1148⟩,⟨(R u101 Z1894 101),Z5772,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u101 Z2734 101),Z7041,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z502,Z3743,Z502,Z502⟩,⟨(R u82 Z1353 82),Z4590,(R u82 Z1353 82),(R u82 Z1353 82)⟩,⟨(R u108 Z2154 108),Z6125,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨Z2905,Z7249,Z2905,Z2905⟩⟩,⟨⟨(R u6 Z680 6),(R (R Z4024 u8 8) u72 72),(R u6 Z680 6),(R u6 Z680 6)⟩,⟨Z1507,Z4730,Z1507,Z1507⟩,⟨Z2339,Z6454,Z2339,Z2339⟩,⟨(R u121 Z3149 121),Z7691,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u82 Z924 82),Z4242,(R u82 Z924 82),(R u82 Z924 82)⟩,⟨(R Z1629 u16 16),Z5221,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u80 Z2471 80),Z6662,(R u80 Z2471 80),(R u80 Z2471 80)⟩,Z3285⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3564,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1202,Z4478,Z1202,Z1202⟩,⟨(R Z1957 u70 70),Z5870,(R Z1957 u70 70),(R Z1957 u70 70)⟩,⟨Z2790,Z7107,Z2790,Z2790⟩⟩,⟨⟨(R u91 Z554 91),Z3814,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1387 91),Z4628,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2222 u99 99),Z6169,(R Z2222 u99 99),(R Z2222 u99 99)⟩,⟨(R u121 Z2941 121),Z7333,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z716,Z4078,Z716,Z716⟩,⟨Z1525,(R (R Z4801 u8 8) u72 72),Z1525,Z1525⟩,⟨Z2368,Z6491,Z2368,Z2368⟩,⟨Z3195,Z7745,Z3195,Z3195⟩⟩,⟨⟨(R u91 Z973 91),Z4290,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5413,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2537,Z6742,Z2537,Z2537⟩,Z3310⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3353,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u21 Z1044 21),Z4356,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u35 (R Z1788 u33 33) 35),Z5493,(R u35 (R Z1788 u33 33) 35),(R u35 (R Z1788 u33 33) 35)⟩,⟨(R u52 Z2649 52),Z6818,(R u52 Z2649 52),(R u52 Z2649 52)⟩⟩,⟨⟨(R Z347 u72 72),Z3619,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1242,Z4532,Z1242,Z1242⟩,⟨Z2049,Z5981,Z2049,Z2049⟩,⟨(R u119 Z2850 119),Z7149,(R u119 Z2850 119),(R u119 Z2850 119)⟩⟩,⟨⟨Z605,Z3881,Z605,Z605⟩,⟨(R u91 Z1425 91),Z4674,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2269 108),Z6224,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u121 Z2980 121),Z7376,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z764,Z4138,Z764,Z764⟩,⟨Z1549,(R (R Z4885 u8 8) u72 72),Z1549,Z1549⟩,⟨Z2401,Z6530,Z2401,Z2401⟩,(R u119 Z3239 119)⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3405,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u21 (R u6 Z1103 6) 21),Z4412,(R u21 (R u6 Z1103 6) 21),(R u21 (R u6 Z1103 6) 21)⟩,⟨(R u108 Z1859 108),Z5648,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u52 Z2665 52),Z6845,(R u52 Z2665 52),(R u52 Z2665 52)⟩⟩,⟨⟨Z463,Z3670,Z463,Z463⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4564,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2117,Z6012,Z2117,Z2117⟩,⟨(R u52 Z2877 52),Z7228,(R u52 Z2877 52),(R u52 Z2877 52)⟩⟩,⟨⟨(R Z644 u5 5),(R (R Z3998 u8 8) u72 72),(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R Z1494 u85 85),Z4706,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u101 Z2310 101),Z6270,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R Z3100 u116 116),Z7651,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R u80 (R Z825 u72 72) 80),Z4194,(R u80 (R Z825 u72 72) 80),(R u80 (R Z825 u72 72) 80)⟩,⟨(R u91 Z1586 91),Z5100,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R (R Z2457 u16 16) u44 44),Z6607,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,Z3273⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3463,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨Z1154,Z4450,Z1154,Z1154⟩,⟨(R u101 Z1898 101),Z5779,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2754,Z7047,Z2754,Z2754⟩⟩,⟨⟨Z508,Z3750,Z508,Z508⟩,⟨(R u27 Z1367 27),Z4600,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u108 Z2158 108),Z6137,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u57 Z2925 57),Z7256,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z690,(R (R Z4032 u8 8) u72 72),Z690,Z690⟩,⟨Z1511,(R (R Z4755 u8 8) u72 72),Z1511,Z1511⟩,⟨Z2348,Z6463,Z2348,Z2348⟩,⟨Z3160,Z7706,Z3160,Z3160⟩⟩,⟨⟨(R u82 Z932 82),Z4252,(R u82 Z932 82),(R u82 Z932 82)⟩,⟨Z1634,Z5375,Z1634,Z1634⟩,⟨Z2475,Z6678,Z2475,Z2475⟩,Z3293⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3570,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1210,Z4494,Z1210,Z1210⟩,⟨(R u37 Z1962 37),Z5906,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2795,Z7113,Z2795,Z2795⟩⟩,⟨⟨Z560,Z3830,Z560,Z560⟩,⟨(R u91 Z1391 91),Z4642,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2253 108),Z6188,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨Z2946,Z7340,Z2946,Z2946⟩⟩,⟨⟨Z737,Z4086,Z737,Z737⟩,⟨Z1530,(R (R Z4809 u8 8) u72 72),Z1530,Z1530⟩,⟨Z2375,Z6495,Z2375,Z2375⟩,⟨Z3199,Z7758,Z3199,Z3199⟩⟩,⟨⟨(R u91 Z982 91),Z4298,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1726,Z5441,Z1726,Z1726⟩,⟨(R u52 Z2553 52),Z6748,(R u52 Z2553 52),(R u52 Z2553 52)⟩,Z3315⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43768 ok43768)
