import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1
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
private def s17152 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1112510066856788028) (lf 57349) (lf 57349)) (lf 12684992677) (lf 1810525) (lf 3195245)) (node (node (lf 88520417992845) (lf 693631313797922828) (lf 88520417992845) (lf 88520417992845)) (lf 846777897163571364) (lf 1639378441198141484) (lf 1035935127148740636)) (node (node (lf 4093911069) (lf 10335420442) (lf 4093911069) (lf 4093911069)) (lf 139101174472891) (lf 17114833137) (lf 1135023667417153620)) (node (lf 2617548835) (lf 1459212463387459588) (lf 3326257) (lf 837761896110571560))) (node (node (node (lf 873787397950718084) (lf 1466448) (lf 873787397950718084) (lf 873787397950718084)) (lf 12819226767) (lf 1135028616360984732) (lf 3539321)) (node (node (lf 5704491033) (lf 76970512121868) (lf 5704491033) (lf 5704491033)) (lf 2023615) (lf 8389599349) (lf 954870334661230632)) (node (node (lf 121506840682637) (lf 792723698934480932) (lf 121506840682637) (lf 121506840682637)) (lf 9298023808194401697948) (lf 3383707) (lf 1135039060579942512)) (node (lf 8412490009117514285188) (lf 1925325) (lf 3408193) (lf 98416625664008))) (node (node (node (lf 4764917767) (lf 84667093172232) (lf 4764917767) (lf 4764917767)) (lf 97318524526761) (lf 6778806341) (lf 107213927612460)) (node (node (lf 18143619768329) (lf 87970459942926) (lf 18143619768329) (lf 18143619768329)) (lf 67624059232283) (lf 974951) (lf 1135014320024813612)) (node (node (lf 88521357582479) (lf 846773491667009584) (lf 88521357582479) (lf 88521357582479)) (lf 17114341567) (lf 3326223) (lf 138548129792120)) (node (lf 31339370061861) (lf 1513271053890756686) (lf 3260747) (lf 9395658764))) (node (node (node (lf 9887652997285959254020) (lf 103358656905224) (lf 9887652997285959254020) (lf 9887652997285959254020)) (lf 8855301943827497320616) (lf 1876137) (lf 878300893584719896)) (node (node (lf 981871590655615122) (lf 9530114062) (lf 981871590655615122) (lf 981871590655615122)) (lf 68723570860085) (lf 2072701) (lf 963877535123947578)) (node (node (lf 10625612834976808796184) (lf 120952453644356) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 11806208974138999439392) (lf 3277089) (lf 864776896805077020)) (node (lf 128654538801314) (lf 1761491) (lf 3342685) (lf 16577200160)))) (node (node (node (node (lf 548871) (lf 16576544836) (lf 548871) (lf 548871)) (lf 97318390243469) (lf 68725987057693) (lf 3342701)) (node (node (lf 87970662170764) (lf 720652910891106316) (lf 87970662170764) (lf 87970662170764)) (lf 516153) (lf 1974449) (lf 1144021518205829148)) (node (node (lf 51131384602653) (lf 738678305187987488) (lf 51131384602653) (lf 51131384602653)) (lf 139100906021037) (lf 17047716080) (lf 131954482479200)) (node (lf 1351717) (lf 12027664488512300269574) (lf 3473719) (lf 864783495485456424))) (node (node (node (lf 4630585349) (lf 14765416540) (lf 4630585349) (lf 4630585349)) (lf 35737416622121) (lf 139652608213150) (lf 3391869)) (node (node (lf 10182836931263069306884) (lf 9395814412) (lf 10182836931263069306884) (lf 10182836931263069306884)) (lf 4362543129) (lf 8389566565) (lf 107213658980392)) (node (node (lf 990895282853224602) (lf 846766894597242916) (lf 990895282853224602) (lf 990895282853224602)) (lf 4362592303) (lf 3260681) (lf 711652313672171544)) (node (lf 3154452519) (lf 1794243) (lf 3178821) (lf 4563820552))) (node (node (node (lf 91269532598407) (lf 87966299193352) (lf 91269532598407) (lf 91269532598407)) (lf 97318524493969) (lf 13134604253569890156580) (lf 107215269789760)) (node (node (lf 10330428900450345598984) (lf 90169483231246) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 105016045559963) (lf 2023639) (lf 1080971124630487086)) (node (node (lf 10671546511) (lf 990888681219326000) (lf 10671546511) (lf 10671546511)) (lf 12819226783) (lf 3277077) (lf 6346391613663047041048)) (node (lf 10920724719606218145828) (lf 14430150867) (lf 3244369) (lf 9529876494))) (node (node (node (lf 918828891648401540) (lf 557064) (lf 918828891648401540) (lf 918828891648401540)) (lf 434227) (lf 876643) (lf 1026927927625547800)) (node (node (lf 1286173) (lf 87971265249306) (lf 1286173) (lf 1286173)) (lf 68723839311925) (lf 16980599005) (lf 107214866939962)) (node (node (lf 88521357598865) (lf 14764703812) (lf 88521357598865) (lf 88521357598865)) (lf 106115557105825) (lf 3522851) (lf 7084324430306089467934)) (node (lf 1417261) (lf 1761433) (lf 3490145) (lf 90165322604580)))) (node (node (node (node (lf 1335429) (lf 1466436) (lf 1335429) (lf 1335429)) (lf 1433647) (lf 12839492372788973043740) (lf 3506547)) (node (node (lf 1204243) (lf 738667309266403340) (lf 1204243) (lf 1204243)) (lf 1564857) (lf 2056437) (lf 954870333990141982)) (node (node (lf 51131384569869) (lf 846764695573987360) (lf 51131384569869) (lf 51131384569869)) (lf 139101174472885) (lf 16913400000) (lf 125357412778084)) (node (lf 55528894341157) (lf 745551) (lf 3506491) (lf 1134999473396580392))) (node (node (node (lf 565253) (lf 693632409685573640) (lf 565253) (lf 565253)) (lf 62125695672361) (lf 53332555735073) (lf 3383707)) (node (node (lf 5838675991) (lf 6051225688587089690638) (lf 5838675991) (lf 5838675991)) (lf 8120639513) (lf 16980549861) (lf 878300894926897196)) (node (node (lf 18144022454287) (lf 11006410788) (lf 18144022454287) (lf 18144022454287)) (lf 4228341791) (lf 3244301) (lf 864783497096069160)) (node (lf 11745435815) (lf 14832738445) (lf 3293509) (lf 16576544776))) (node (node (node (lf 1188972293469052932) (lf 90164517175304) (lf 1188972293469052932) (lf 1188972293469052932)) (lf 106114751766697) (lf 1612353544697692198) (lf 125357412974692)) (node (node (lf 1269787) (lf 846754799835119630) (lf 1269787) (lf 1269787)) (lf 9224227824150620029082) (lf 2056315) (lf 954870335466537012)) (node (node (lf 18144022470681) (lf 11811815472) (lf 18144022470681) (lf 18144022470681)) (lf 35738356260913) (lf 3195163) (lf 7084324427007554584600)) (node (lf 101716705222821) (lf 5704933445) (lf 3359063) (lf 98416626008090))) (node (node (node (lf 9961593097067773902854) (lf 655368) (lf 9961593097067773902854) (lf 9961593097067773902854)) (lf 1482931) (lf 7584178277) (lf 878294296783290396)) (node (node (lf 51129505521691) (lf 792718201510559770) (lf 51129505521691) (lf 51129505521691)) (lf 68723570745373) (lf 16980549821) (lf 1035935129564659776)) (node (node (lf 106113677893777) (lf 14764703824) (lf 106113677893777) (lf 106113677893777)) (lf 12953526449) (lf 3424553) (lf 7084324435803647606824)) (node (lf 4094042157) (lf 6241869851) (lf 3457381) (lf 135801497747504)))) (node (node (node (node (lf 1597575) (lf 974918) (lf 1597575) (lf 1597575)) (lf 11879702671) (lf 995415378645057692) (lf 3424633)) (node (node (lf 14161240211) (lf 96766418878476) (lf 14161240211) (lf 14161240211)) (lf 1564851) (lf 2056371) (lf 878297596123529256)) (node (node (lf 103914386186381) (lf 990879885126320160) (lf 103914386186381) (lf 103914386186381)) (lf 139100905971885) (lf 3252619) (lf 126456924405862)) (node (lf 125905692598437) (lf 12175328519692063621130) (lf 3277117) (lf 864785692898099244))) (node (node (node (lf 1006706695) (lf 990869989521211400) (lf 1006706695) (lf 1006706695)) (lf 91882494649641645491191848) (lf 6913024035) (lf 107212585435160)) (node (node (lf 14429642899) (lf 84671925010446) (lf 14429642899) (lf 14429642899)) (lf 12953526441) (lf 16443547829) (lf 1026927928967725100)) (node (node (lf 10551816850933027127318) (lf 990882084149657636) (lf 10551816850933027127318) (lf 10551816850933027127318)) (lf 8523341855) (lf 3162383) (lf 1135001673762045996)) (node (lf 8486285992611741450374) (lf 5302181903) (lf 3227975) (lf 974856))) (node (node (node (lf 1155085) (lf 96761587040264) (lf 1155085) (lf 1155085)) (lf 132503030833297) (lf 16175128745) (lf 138551552508028)) (node (node (lf 85232590831888008332066826) (lf 9530015758) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 35738222026781) (lf 17114833147) (lf 1135014320561684532)) (node (node (lf 53330676293663) (lf 12617023548) (lf 53330676293663) (lf 53330676293663)) (lf 11806208975238779568176) (lf 3490079) (lf 6862945485923151052828)) (node (lf 828759099802173604) (lf 16443482325) (lf 3490135) (lf 98417028661280))) (node (node (node (lf 927828394321764486) (lf 78074720927756) (lf 927828394321764486) (lf 927828394321764486)) (lf 1482805) (lf 8389533741) (lf 878307490923020316)) (node (node (lf 33537051025421) (lf 10335322138) (lf 33537051025421) (lf 33537051025421)) (lf 95509714830349899516968988) (lf 1720444884832141374) (lf 116561319559252)) (node (lf 864779649745649808) (lf 565315) (lf 3522863) (lf 810740299956912168)) (node (lf 4094009357) (lf 16846135515) (lf 3457383) (lf 12013928496))))) (node (node (node (node (node (lf 548869) (lf 12617932860) (lf 548869) (lf 548869)) (lf 11611185293) (lf 53332555817045) (lf 3244397)) (node (node (lf 97316511015053) (lf 8117261023746805940236) (lf 97316511015053) (lf 97316511015053)) (lf 9002857885867424759972) (lf 1639378441600794668) (lf 1080971123422527516)) (node (node (lf 6241394717) (lf 120956614574106) (lf 6241394717) (lf 6241394717)) (lf 103916399665325) (lf 17114833089) (lf 1080981571400237142)) (node (lf 6644080675) (lf 1459221259480481796) (lf 3391797) (lf 837761897721184296))) (node (node (node (lf 872488965) (lf 974928) (lf 872488965) (lf 872488965)) (lf 855780697969049742) (lf 17114521759) (lf 3187075)) (node (node (lf 3556974597) (lf 990868890010025996) (lf 3556974597) (lf 3556974597)) (lf 9076653869361316282518) (lf 8121131109) (lf 1026927928699289640)) (node (node (lf 121508719763613) (lf 792723699068698660) (lf 121508719763613) (lf 121508719763613)) (lf 9298023808194401632412) (lf 3178761) (lf 1144046259834699888)) (node (lf 8412526037914533249156) (lf 1695939) (lf 3440961) (lf 98417028366344))) (node (node (node (lf 4765048839) (lf 84667764260872) (lf 4765048839) (lf 4765048839)) (lf 106114751783085) (lf 7852564549) (lf 107214061830190)) (node (node (lf 2214797321) (lf 6493992582353198022670) (lf 2214797321) (lf 2214797321)) (lf 11585104751533025091634) (lf 974935) (lf 878307492130979886)) (node (node (lf 105014166282383) (lf 103365904662576) (lf 105014166282383) (lf 105014166282383)) (lf 12819325103) (lf 3178773) (lf 5829873772398985314328)) (node (lf 26940786647049) (lf 184725470445649) (lf 3342667) (lf 12013633548))) (node (node (node (lf 95118293082253) (lf 12616957960) (lf 95118293082253) (lf 95118293082253)) (lf 8855234388183685070992) (lf 1974441) (lf 878304192119652376)) (node (node (lf 981886983952629915) (lf 120955809267726) (lf 981886983952629915) (lf 981886983952629915)) (lf 68723570860061) (lf 8389615677) (lf 1026927929907249210)) (node (node (lf 88521357631641) (lf 573508) (lf 88521357631641) (lf 88521357631641)) (lf 12953575601) (lf 3326241) (lf 8855301932278463594524)) (node (lf 128655344124076) (lf 1761431) (lf 3318163) (lf 846775147242684452)))) (node (node (node (node (lf 77978150488493595035746308) (lf 120952453627955) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 103915728511117) (lf 68725718556701) (lf 3285391)) (node (node (lf 96766755192972) (lf 8117288045344570212364) (lf 96766755192972) (lf 96766755192972)) (lf 516135) (lf 1007715) (lf 878296495940796446)) (node (node (lf 4093878285) (lf 90170691190816) (lf 4093878285) (lf 4093878285)) (lf 139100906021021) (lf 139654890127552) (lf 138551552344160)) (node (lf 29140078370853) (lf 12027736546106338197510) (lf 3522871) (lf 9298023796645367906344))) (node (node (node (lf 106501) (lf 738667307118723080) (lf 106501) (lf 106501)) (lf 62125695688745) (lf 139652608147614) (lf 3416479)) (node (node (lf 10182981046451145162756) (lf 990868890010124300) (lf 10182981046451145162756) (lf 10182981046451145162756)) (lf 8120705081) (lf 8389566549) (lf 1135014319756378152)) (node (node (lf 990895282651873420) (lf 90164651655204) (lf 990895282651873420) (lf 990895282651873420)) (lf 4362592287) (lf 3326217) (lf 774704907478728732)) (node (lf 6912548903) (lf 1925315) (lf 3195205) (lf 12013043720))) (node (node (node (lf 1188963496369373188) (lf 10737680392) (lf 1188963496369373188) (lf 1188963496369373188)) (lf 132503030849705) (lf 16443547813) (lf 116561319952468)) (node (node (lf 10805780631) (lf 792711604306575374) (lf 10805780631) (lf 10805780631)) (lf 12685107355) (lf 206716307161204) (lf 1135014320159031342)) (node (node (lf 12819095695) (lf 11811717168) (lf 12819095695) (lf 12819095695)) (lf 17114325167) (lf 3326229) (lf 6641539518842936737816)) (node (lf 10920724719606218145800) (lf 14295916691) (lf 3260753) (lf 12013649934))) (node (node (node (lf 918828892453732493) (lf 5369282568) (lf 918828892453732493) (lf 918828892453732493)) (lf 483379) (lf 1007723) (lf 1080971123154092056)) (node (node (lf 2214830107) (lf 738675005847797786) (lf 2214830107) (lf 2214830107)) (lf 68723839311917) (lf 16980598973) (lf 1135014320964337722)) (node (node (lf 106113677910161) (lf 120952453726278) (lf 106113677910161) (lf 106113677910161)) (lf 12953559217) (lf 3195173) (lf 8855301933377975222302)) (node (lf 26941055082509) (lf 1745049) (lf 3514795) (lf 90167940087844)))) (node (node (node (node (lf 1597573) (lf 2023492) (lf 1597573) (lf 1597573)) (lf 26941189316623) (lf 12839492374438441811996) (lf 3252619)) (node (node (lf 221203) (lf 8117306059743079727116) (lf 221203) (lf 221203)) (lf 1515687) (lf 2007267) (lf 1035935127282958366)) (node (node (lf 88521223397517) (lf 8117414157129253093408) (lf 88521223397517) (lf 88521223397517)) (lf 106115557073053) (lf 3162371) (lf 1135032463510175844)) (node (lf 88253503491431971867082756) (lf 876623) (lf 3522875) (lf 1144006672785539112))) (node (node (node (lf 4630814725) (lf 738668406630367240) (lf 4630814725) (lf 4630814725)) (lf 62126769446957) (lf 193520556802080) (lf 3441023)) (node (node (lf 2080563219) (lf 6493947546356924235790) (lf 2080563219) (lf 2080563219)) (lf 12953526453) (lf 16980549845) (lf 878304193461829676)) (node (node (lf 18144022421519) (lf 90165322760228) (lf 18144022421519) (lf 18144022421519)) (lf 8523341883) (lf 3260685) (lf 1134999474738790440)) (node (lf 15503532199) (lf 1695823) (lf 3342661) (lf 120958292295688))) (node (node (node (lf 106507) (lf 90165322481672) (lf 106507) (lf 106507)) (lf 97318390276241) (lf 135255434215590) (lf 126456924602470)) (node (node (lf 32437673631771) (lf 846754799969337358) (lf 32437673631771) (lf 32437673631771)) (lf 1548349) (lf 8523849851) (lf 1026927929504596020)) (node (node (lf 35736342749213) (lf 120958090969136) (lf 35736342749213) (lf 35736342749213)) (lf 35738356162593) (lf 3244315) (lf 6641539521041959993372)) (node (lf 11879653541) (lf 6241820741) (lf 3408215) (lf 990890334647713818))) (node (node (node (lf 9961593105863866925062) (lf 14764703752) (lf 9961593105863866925062) (lf 9961593105863866925062)) (lf 1532083) (lf 8389533803) (lf 878297595318222876)) (node (node (lf 1946378253) (lf 96767358402586) (lf 1946378253) (lf 1946378253)) (lf 95507501207548606221221916) (lf 16980353213) (lf 1080971125838446656)) (node (lf 106113677861009) (lf 12953526433) (lf 3457321) (lf 6862999535715749363752)) (node (lf 3288702989) (lf 8255135771) (lf 3359079) (lf 990888681219186736)))) (node (node (node (node (lf 1335443) (lf 2023494) (lf 1335443) (lf 1335443)) (lf 97318524477583) (lf 1135028616763703452) (lf 3449251)) (node (node (lf 945853788618670227) (lf 846753700323491852) (lf 945853788618670227) (lf 945853788618670227)) (lf 1466535) (lf 1859763) (lf 878300894658461736)) (node (node (lf 121506572230797) (lf 10737991712) (lf 121506572230797) (lf 121506572230797)) (lf 139100905971869) (lf 3326211) (lf 1135033563021803622)) (node (lf 125906229502117) (lf 1695949) (lf 3309885) (lf 8855301941074556616748))) (node (node (node (lf 4764803079) (lf 9529573384) (lf 4764803079) (lf 4764803079)) (lf 11216124826914795126824) (lf 15772475619) (lf 107212853870620)) (node (node (lf 14429708439) (lf 6936696425724523053070) (lf 14429708439) (lf 14429708439)) (lf 12953526425) (lf 16443416757) (lf 1035935128222482476)) (node (node (lf 10551816850933027094542) (lf 11006509092) (lf 10551816850933027094542) (lf 10551816850933027094542)) (lf 12953575611) (lf 3211535) (lf 1135002773273673774)) (node (lf 1384489) (lf 1695887) (lf 3342663) (lf 806232303625043980))) (node (node (node (lf 1206980094170578948) (lf 96761721257992) (lf 1206980094170578948) (lf 1206980094170578948)) (lf 106114751733905) (lf 1892521) (lf 139651064135806)) (node (node (lf 85232590957989897477251082) (lf 78070694854670) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (lf 68723839311931) (lf 16980598971) (lf 1144021519816441908)) (node (node (lf 53328528777241) (lf 12617039932) (lf 53328528777241) (lf 53328528777241)) (lf 11806208975238779568160) (lf 3522847) (lf 7084306414808068325404)) (node (lf 12550791341) (lf 134155184283858) (lf 3178845) (lf 10737836064))) (node (node (node (lf 927837190414786694) (lf 5903651734897633214476) (lf 927837190414786694) (lf 927837190414786694)) (lf 4094074917) (lf 8389435437) (lf 954870333855924252)) (node (node (lf 51129237069837) (lf 84667764621338) (lf 51129237069837) (lf 51129237069837)) (lf 106115557187765) (lf 210015244697662) (lf 1026937276360065108)) (node (lf 864779649745617040) (lf 581699) (lf 3211569) (lf 9297969753449839362088)) (node (lf 11879686309) (lf 14832853147) (lf 3506535) (lf 16577331248))))) (node (node (node (node (node (lf 155655) (lf 12013060164) (lf 155655) (lf 155655)) (lf 12684992653) (lf 68725987057749) (lf 3260781)) (node (node (lf 97317584773263) (lf 84671790792716) (lf 97317584773263) (lf 97317584773263)) (lf 1098981675520925874) (lf 1974385) (lf 107212853674012)) (node (node (lf 33537319477261) (lf 6936714450018637217824) (lf 33537319477261) (lf 33537319477261)) (lf 103916399665309) (lf 17114734785) (lf 125357412614240)) (node (lf 10699552943005363372067) (lf 11953940565910645915652) (lf 3359031) (lf 9297996775047603634216))) (node (node (node (lf 73733) (lf 2023504) (lf 73733) (lf 73733)) (lf 1450033) (lf 139652608213198) (lf 3219847)) (node (node (lf 5704687641) (lf 9395798028) (lf 5704687641) (lf 5704687641)) (lf 4362543157) (lf 8121131093) (lf 1035935127954047016)) (node (node (lf 121508719730829) (lf 96768029491236) (lf 121508719730829) (lf 121508719730829)) (lf 1564735) (lf 3211529) (lf 138551552344184)) (node (lf 8412526040113556504708) (lf 1794255) (lf 3522881) (lf 98417296834568))) (node (node (node (lf 10134610055) (lf 10334978056) (lf 10134610055) (lf 10134610055)) (lf 97318524526737) (lf 7852564517) (lf 107214464483380)) (node (node (lf 3825410057) (lf 6936714440123032567822) (lf 3825410057) (lf 3825410057)) (lf 94905178124558541550665754) (lf 2089207) (lf 1026927929101942830)) (node (node (lf 10805829775) (lf 96761721421872) (lf 10805829775) (lf 10805829775)) (lf 12819325087) (lf 3195157) (lf 6198808653873847435288)) (node (lf 31338833158153) (lf 5839167571) (lf 3178833) (lf 9396215820))) (node (node (node (lf 774704907479523460) (lf 4698177544) (lf 774704907479523460) (lf 774704907479523460)) (lf 8855301943827497320592) (lf 131956832239784) (lf 954870333587488792)) (node (node (lf 981886983818403986) (lf 6936696432321592819738) (lf 981886983818403986) (lf 981886983818403986)) (lf 35738221977645) (lf 8389369917) (lf 1035935129162006586)) (node (node (lf 88521357631633) (lf 120952453726276) (lf 88521357631633) (lf 88521357631633)) (lf 12953575585) (lf 3391779) (lf 6641584558137745408030)) (node (lf 128655344107682) (lf 1761493) (lf 3375457) (lf 98417297096740)))) (node (node (node (node (lf 1106053) (lf 120958292295748) (lf 1106053) (lf 1106053)) (lf 103915460010125) (lf 12839366271999406669852) (lf 3482023)) (node (node (lf 96767761850510) (lf 87970325725196) (lf 96767761850510) (lf 96767761850510)) (lf 93696104730989123072213014) (lf 811091) (lf 878300893987373086)) (node (node (lf 6241361933) (lf 792721499911225376) (lf 6241361933) (lf 6241361933)) (lf 106115557138605) (lf 17047716032) (lf 1035953271707844708)) (node (lf 55528357437477) (lf 12027736550504384708614) (lf 3359035) (lf 9371810772940340330536))) (node (node (node (lf 2483134469) (lf 76970377445384) (lf 2483134469) (lf 2483134469)) (lf 62126769446959) (lf 139652339712158) (lf 3539325)) (node (node (lf 10182981059645553131524) (lf 9395896332) (lf 10182981059645553131524) (lf 10182981059645553131524)) (lf 3825541145) (lf 8389566517) (lf 1144021519011135528)) (node (node (lf 990895282853224588) (lf 90165322743844) (lf 990895282853224588) (lf 990895282853224588)) (lf 8523358271) (lf 3178765) (lf 810740301567524904)) (node (lf 6912532515) (lf 1925339) (lf 3227973) (lf 12013060104))) (node (node (node (lf 1188972292462395396) (lf 792723697592205320) (lf 1188972292462395396) (lf 1188972292462395396)) (lf 106114751783057) (lf 134155788370084) (lf 117660831580246)) (node (node (lf 12416458905) (lf 8117360104038119899150) (lf 12416458905) (lf 12416458905)) (lf 16845873339) (lf 1693419988264583224) (lf 878304193998700596)) (node (node (lf 7010483411371519295630) (lf 990888681219342384) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 9371810785588751483038) (lf 3490073) (lf 6862900447727854010392)) (node (lf 97318121824421) (lf 14430134419) (lf 3293521) (lf 792718200235491354))) (node (node (node (lf 918828892453707908) (lf 573448) (lf 918828892453707908) (lf 918828892453707908)) (lf 417827) (lf 1925347) (lf 107212585238552)) (node (node (lf 18143888236557) (lf 738675006653104154) (lf 18143888236557) (lf 18143888236557)) (lf 68723570810925) (lf 139105067049149) (lf 954870336271843392)) (node (node (lf 88521223381137) (lf 655430) (lf 88521223381137) (lf 88521223381137)) (lf 12953559201) (lf 3309861) (lf 6641602578033813061672)) (node (lf 3288703013) (lf 14363033752) (lf 3539297) (lf 12013830180)))) (node (node (node (node (lf 1204359) (lf 573491) (lf 1204359) (lf 1204359)) (lf 34637904994319) (lf 139103053717661) (lf 3375481)) (node (node (lf 1812127763) (lf 90169349013516) (lf 1812127763) (lf 1812127763)) (lf 1515671) (lf 2007219) (lf 1080971123556745246)) (node (node (lf 103914654638235) (lf 103364830920736) (lf 103914654638235) (lf 103914654638235)) (lf 139101174472877) (lf 3195139) (lf 1144039662764933220)) (node (lf 88255274378863047984037892) (lf 647179) (lf 3195197) (lf 9372080988917983051816))) (node (node (node (lf 11074117765) (lf 78069889089544) (lf 11074117765) (lf 11074117765)) (lf 62126769446953) (lf 193520556703776) (lf 3473791)) (node (node (lf 5838725143) (lf 693632412638461966) (lf 5838725143) (lf 5838725143)) (lf 12416622761) (lf 16980549813) (lf 878307491996762156)) (node (node (lf 34636831121423) (lf 990882084149575716) (lf 34636831121423) (lf 34636831121423)) (lf 4228243487) (lf 3293453) (lf 810742500590780460)) (node (lf 15503515811) (lf 5436465223) (lf 3162439) (lf 417800))) (node (node (node (lf 122891) (lf 11006148616) (lf 122891) (lf 122891)) (lf 132503030833321) (lf 1892581) (lf 131954482741360)) (node (node (lf 50029859659795) (lf 103363622961166) (lf 50029859659795) (lf 50029859659795)) (lf 35738222026805) (lf 8389615675) (lf 1080971125033140276)) (node (node (lf 53328528793629) (lf 103358791188540) (lf 53328528793629) (lf 53328528793629)) (lf 35738222010417) (lf 3277083) (lf 7084261378811794538524)) (node (lf 12416524453) (lf 7852433477) (lf 3424599) (lf 10335182874))) (node (node (node (lf 96216999387271) (lf 6051171644292049518604) (lf 96216999387271) (lf 96216999387271)) (lf 1466531) (lf 8389533797) (lf 878300893853155356)) (node (node (lf 4093878299) (lf 846761397039104026) (lf 4093878299) (lf 4093878299)) (lf 95509714830349899919622172) (lf 139104664395965) (lf 107215269593152)) (node (lf 725166411895472272) (lf 12953460897) (lf 3506473) (lf 7084360464600666636328)) (node (lf 4094009381) (lf 1810651) (lf 3408231) (lf 990888683031461936)))) (node (node (node (node (lf 1597587) (lf 135804450734160) (lf 1597587) (lf 1597587)) (lf 105015240155279) (lf 1135028616763637916) (lf 3473785)) (node (node (lf 5704458259) (lf 8117414146134136815628) (lf 5704458259) (lf 5704458259)) (lf 1466519) (lf 9224480056518695862450) (lf 878304193193394216)) (node (node (lf 121508719730843) (lf 10738073632) (lf 121508719730843) (lf 121508719730843)) (lf 139100905906333) (lf 3514795) (lf 1144040762276560998)) (node (lf 6641602578041397330052) (lf 1679555) (lf 3350935) (lf 1080969471202164800))) (node (node (node (lf 1543626759) (lf 792718200033984520) (lf 1543626759) (lf 1543626759)) (lf 11216124835161333678124) (lf 15504007331) (lf 107212988088350)) (node (node (lf 1253401) (lf 720654010402734094) (lf 1253401) (lf 1253401)) (lf 12416524441) (lf 991351) (lf 1080971124496269356)) (node (node (lf 88521357615247) (lf 120957285662756) (lf 88521357615247) (lf 88521357615247)) (lf 12953575599) (lf 3244303) (lf 864790094165835828)) (node (lf 22542605918217) (lf 184724396580942) (lf 3162443) (lf 98415686483980))) (node (node (node (lf 1206988890263601156) (lf 990888681219162120) (lf 1206988890263601156) (lf 1206988890263601156)) (lf 132504104607889) (lf 1974501) (lf 878287699444989976)) (node (node (lf 85232590957988797898440714) (lf 9530032142) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 33539064504365) (lf 17114816699) (lf 878307492936286266)) (node (node (lf 53330676293661) (lf 12617121852) (lf 53330676293661) (lf 53330676293661)) (lf 11806208975238779502624) (lf 3178785) (lf 756690507358601244)) (node (lf 15772016813) (lf 1761367) (lf 3195229) (lf 12013797408))) (node (node (node (lf 927837191354318991) (lf 6936669403027247153164) (lf 927837191354318991) (lf 927837191354318991)) (lf 93091568025198314593337380) (lf 1639371844128374828) (lf 107212853477404)) (node (node (lf 51131384569883) (lf 10335338522) (lf 51131384569883) (lf 51131384569883)) (lf 106115557187757) (lf 2089211) (lf 1080980471888609364)) (node (lf 864779649611399312) (lf 1728707) (lf 3244337) (lf 9371756729744811786280)) (node (lf 12685025453) (lf 1794203) (lf 3539303) (lf 103366106054716))))) (node (node (node (node (node (lf 286727) (lf 12013142084) (lf 286727) (lf 286727)) (lf 103915728511141) (lf 53332555767837) (lf 3309933)) (node (node (lf 97317584773261) (lf 6936696424625011425292) (lf 97317584773261) (lf 97317584773261)) (lf 1098981675319574692) (lf 7583965233) (lf 1135014318951071772)) (node (node (lf 51129505521677) (lf 738678304382681120) (lf 51129505521677) (lf 51129505521677)) (lf 139100906021045) (lf 16980517057) (lf 126456924258400)) (node (lf 1351843) (lf 12027736550504854511682) (lf 3424567) (lf 9371783751342576058408))) (node (node (node (lf 2483101701) (lf 14764703795) (lf 2483101701) (lf 2483101701)) (lf 26941189365801) (lf 119861130412190) (lf 3375485)) (node (node (lf 5704687645) (lf 990868890010042380) (lf 5704687645) (lf 5704687645)) (lf 8120639541) (lf 8121131061) (lf 1080971124227833896)) (node (node (lf 846764701413228684) (lf 846766894463025188) (lf 846764701413228684) (lf 846764701413228684)) (lf 4362592315) (lf 3227913) (lf 139651063988344)) (node (lf 8412526040113757855876) (lf 1925327) (lf 3547567) (lf 103366105989128))) (node (node (node (lf 11208351879) (lf 87965493886984) (lf 11208351879) (lf 11208351879)) (lf 106114751783081) (lf 6778560549) (lf 107214867136570)) (node (node (lf 31338296188937) (lf 738668408778031118) (lf 31338296188937) (lf 31338296188937)) (lf 11585104750433446281242) (lf 2023655) (lf 1035935128356700206)) (node (node (lf 10671579279) (lf 96762392510512) (lf 10671579279) (lf 10671579279)) (lf 17114325179) (lf 3227925) (lf 7084252369413516525592)) (node (lf 31339370061833) (lf 6107603027) (lf 3211601) (lf 135799216046094))) (node (node (node (lf 918820095555379332) (lf 120952453627912) (lf 918820095555379332) (lf 918820095555379332)) (lf 8855301943827363070096) (lf 1925227) (lf 107212585041944)) (node (node (lf 981886983952621714) (lf 8117288053041151606810) (lf 981886983952621714) (lf 981886983952621714)) (lf 35738221977629) (lf 14020088513050675216444) (lf 1080971125435793466)) (node (node (lf 106113677910173) (lf 655428) (lf 106113677910173) (lf 106113677910173)) (lf 12953559225) (lf 3457315) (lf 6641602572536254922782)) (node (lf 128655344124066) (lf 14430150809) (lf 3440993) (lf 135800692441124)))) (node (node (node (node (lf 1204357) (lf 557107) (lf 1204357) (lf 1204357)) (lf 846773498580074636) (lf 12839492374438441861148) (lf 3391859)) (node (node (lf 96767761850508) (lf 6493992581253686394892) (lf 96767761850508) (lf 96767761850508)) (lf 1515699) (lf 111830139851395718072385586) (lf 878304192522305566)) (node (node (lf 6241624093) (lf 96767761055776) (lf 6241624093) (lf 6241624093)) (lf 106115557138589) (lf 17047617728) (lf 1080989267981631588)) (node (lf 55528894308389) (lf 647235) (lf 3440955) (lf 92367030583336))) (node (node (node (lf 4630618117) (lf 9395339272) (lf 4630618117) (lf 4630618117)) (lf 35737416605737) (lf 1144034166482518174) (lf 3359103)) (node (node (lf 2080579607) (lf 120955675049996) (lf 2080579607) (lf 2080579607)) (lf 8120639529) (lf 7852564565) (lf 878297596391964716)) (node (node (lf 1302559) (lf 990882084149559332) (lf 1302559) (lf 1302559)) (lf 4228341807) (lf 3195149) (lf 837761899331797032)) (node (lf 6912598055) (lf 1053962173398220994) (lf 3260741) (lf 12013142024))) (node (node (node (lf 1188972293469052934) (lf 846766893925957640) (lf 1188972293469052934) (lf 1188972293469052934)) (lf 132503030849681) (lf 1892455) (lf 13087408224)) (node (node (lf 101165808427158) (lf 96766553096206) (lf 101165808427158) (lf 101165808427158)) (lf 16845856923) (lf 206716307161144) (lf 878307492533633076)) (node (node (lf 1318945) (lf 11811733552) (lf 1318945) (lf 1318945)) (lf 1581121) (lf 3162395) (lf 6346436649659320827928)) (node (lf 11342766245) (lf 1744981) (lf 3342673) (lf 792718204798894106))) (node (node (node (lf 1171471) (lf 120952453726216) (lf 1171471) (lf 1171471)) (lf 417811) (lf 2056427) (lf 1135014318682636312)) (node (node (lf 33537319477275) (lf 792718201376342042) (lf 33537319477275) (lf 33537319477275)) (lf 68723570810909) (lf 16980549853) (lf 1026927930309902400)) (node (node (lf 106113677893785) (lf 14764703814) (lf 106113677893785) (lf 106113677893785)) (lf 106115288670369) (lf 3375401) (lf 6862963506918730334248)) (node (lf 33538393350157) (lf 1794139) (lf 3391845) (lf 98418102403120)))) (node (node (node (node (lf 1335431) (lf 1466438) (lf 1335431) (lf 1335431)) (lf 1360121175547961382) (lf 1135028616763703500) (lf 3408249)) (node (node (lf 10403111059) (lf 792710504794947596) (lf 10403111059) (lf 10403111059)) (lf 2023609) (lf 2056419) (lf 878296496611885096)) (node (node (lf 121506840682651) (lf 10737975328) (lf 121506840682651) (lf 121506840682651)) (lf 103915996946589) (lf 3227907) (lf 1080990367493259366)) (node (lf 99517413531813) (lf 876635) (lf 3244349) (lf 8412526040109193527340))) (node (node (node (lf 1105927) (lf 78070694395912) (lf 1105927) (lf 1105927)) (lf 11215908654132681343016) (lf 6913040483) (lf 3539327)) (node (node (lf 10671562903) (lf 8117261024846317568014) (lf 10671562903) (lf 10671562903)) (lf 12416622745) (lf 16443547861) (lf 954870334929666092)) (node (node (lf 34636696870927) (lf 11006427172) (lf 34636696870927) (lf 34636696870927)) (lf 8523341871) (lf 3326221) (lf 864785696119324716)) (node (lf 15503581351) (lf 5436465167) (lf 3211591) (lf 1466376))) (node (node (node (lf 221195) (lf 846773490995822600) (lf 221195) (lf 221195)) (lf 106114751766673) (lf 1974503) (lf 13087408248)) (node (node (lf 85231410240267290920763402) (lf 78070023749646) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 35738222026797) (lf 8523833403) (lf 107214464286772)) (node (node (lf 53328528793625) (lf 990895278289092668) (lf 53328528793625) (lf 53328528793625)) (lf 35738221944865) (lf 3440927) (lf 6641584557038233780252)) (node (lf 12416589993) (lf 14832804051) (lf 3473751) (lf 12013748250))) (node (node (node (lf 96217938927759) (lf 8117206980551277395980) (lf 96217938927759) (lf 96217938927759)) (lf 1466515) (lf 7584129069) (lf 878304192388087836)) (node (node (lf 6241361947) (lf 8117414153830718210074) (lf 6241361947) (lf 6241361947)) (lf 95509714816837451367415836) (lf 1139548161054572732) (lf 1135014321366990912)) (node (lf 864779649745649816) (lf 7121298999747529801888) (lf 3440943) (lf 810740298346299432)) (node (lf 3020201997) (lf 14832853203) (lf 3424615) (lf 11811577904)))) (node (node (node (node (lf 1597603) (lf 655411) (lf 1597603) (lf 1597603)) (lf 11745419407) (lf 9298154428528259072156) (lf 3506553)) (node (node (lf 3557007385) (lf 103363488743436) (lf 3557007385) (lf 3557007385)) (lf 1564839) (lf 2007157) (lf 878307491728326696)) (node (node (lf 103914654638221) (lf 120957017227296) (lf 103914654638221) (lf 103914654638221)) (lf 7084401006900703232156) (lf 3547567) (lf 131954482544752)) (node (lf 8412526040113757855906) (lf 1794253) (lf 3375425) (lf 98415686025224))) (node (node (node (lf 4764852231) (lf 84666958954504) (lf 4764852231) (lf 4764852231)) (lf 11216124835161333661736) (lf 1876069) (lf 107213659177000)) (node (node (lf 1677910025) (lf 720654011073822734) (lf 1677910025) (lf 1677910025)) (lf 1531963) (lf 1040503) (lf 107213927415852)) (node (node (lf 10805829787) (lf 846773491532791856) (lf 10805829787) (lf 10805829787)) (lf 12953575583) (lf 3260687) (lf 1026926277821235264)) (node (lf 26940786663433) (lf 184725470322766) (lf 3195211) (lf 98415686500364))) (node (node (node (lf 1206988891270258698) (lf 11811553288) (lf 1206988891270258698) (lf 1206988891270258698)) (lf 7084346957107568115856) (lf 16175112361) (lf 878296495538143256)) (node (node (lf 102815008792731) (lf 990869989521752078) (lf 102815008792731) (lf 102815008792731)) (lf 33539064504349) (lf 9372081034554964132026) (lf 954870335869190202)) (node (node (lf 53330676293657) (lf 120958896275516) (lf 53330676293657) (lf 53330676293657)) (lf 11806208975238511067168) (lf 3211553) (lf 9297915703657241051164)) (node (lf 102266259734690) (lf 1540295949585891350) (lf 3277149) (lf 10738393120))) (node (node (node (lf 927837191354310790) (lf 693631312992616460) (lf 927837191354310790) (lf 927837191354310790)) (lf 134702591025317) (lf 1639378441600843820) (lf 1026927927893983260)) (node (node (lf 2214830093) (lf 990876586591518746) (lf 2214830093) (lf 2214830093)) (lf 106115557187741) (lf 2089151) (lf 116561319755860)) (node (lf 1335331) (lf 1859779) (lf 3309873) (lf 7084387486198430908456)) (node (lf 11879686285) (lf 16846119067) (lf 3178861) (lf 990895284127760444))))))
set_option maxRecDepth 524288 in
private def p17152 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x284630c85e691eb153c31185a88bab186c2ea456387ca109a2aec187034511b61bf846d075d02ce236849c8147028c4b640ad818627740b0854f0c461572051c0a3015a13944b740ad815a028c27083b1016604842a4c3f50839049e2ce856281670edc46e80b3025e051c48d88fd06ae03bc4ee854f0c4615740b080c310d902ce05184e1015a28441d9886d07ea0ec448d8357083a105c074811b079e23f40618093004a02ac2a385490c26182c2be8529047a084403f8037009502b647a80a3024e02cc27083f5083a105c0748117079e07c41ca88a910da017c011852d0a62188c309854f0a8e0e541c888fd0126037417080ac94070d9428840b3824e25b41db88dd1152042c1d9814510da07c41ca839300be14d42f186070afe166c23e843f016608f411f8211037601fc0068017144a0bce1d081a304f20bcc15f81e6816707c41ca805f0a5e1894292852d0c46153c1d98145014613841aa82db06a2280c03f8037004602cc0df804c94070e5402f852d0c46153c29a85e30afe084411d81bf01670edc1cf814f072a0e4440a8819016623f408b8a028c070acc1bb412792da0edc51688dd0c060fd40f880a309c20ecc48d88a906ae244429a85e30afe08f4108812700f928b6112808e824f051c0938a02945704bc03f4a2987fa038a50dc0351435289e1bf849c8147028c4b64a2590da070c49b4a23840626da510c18703bd28360898a0d00cd16563128594943f1e1416a877a85770aec1bb4a1d86ca05ea50bc14500f128361cf80e0940f0d3c11e48f5872a0e4c454898312dd235e00780e4917b0eb40f348b5806a061c50b488987fa039a40bc20303bd180e0858101111116b62ce853681470e4c1db8a11102e23d4469847f0bfe188c2a783b7014622f409f88b501ea0edc09f88b5025e2772051c101076e181430583570b32180c30985ad0c0218942af812f071e058417c80a501460e0446b4911872a283247ac817028a205c0978a11140e24440a388f5072611fc2ff86230a9e03ac4eec3950722277250dc20300d915863058560940f284440b812f028e281a2eec6250bb9281e1ca83930722246c47e847f01de17fc311854f13b9205e1db88dd12b6205c436481b8bee186c31948179422281c1d98a1b010201e403e8047008a08441ca83930722206c40b836508fe05ec0bc85ff0c02180c05e80e90226188c312861311fa153c2bd854701260094054823d05aa037250dca0f115128660408a0b001a01e2503c86d1236284450383b306ae0e4c23f86010c0a1894305857b0b3208f411f82110376070c03f8937001a005c50b827902020be250bc2030339281e11283b312360d5c50386250af608f41088a15811e01f2509c3f5085528460f8895a8ba302d42e84a0f804627da506c10500bd282e1d88081141304840334a078c020e4c23f4a05804626624fbc39313ed10be26484c5085d280e1ca838f083626941e789d494031324262842493ff07e44a149fd804601324ebc3b512dd26961da89628aab03b40a1809313ad036e30585548167036c06e80b3134a04ea275c4eb09e212724fdc187034127de4fb8998930713940fc811108fe260c02f436586ca0dcc15149f984ee09d401049f7930611fa4fac5e30afd27ce0a2842693e3173c2f083bd072210324eac02f13a9050e029802b01fe016a0a0c14102860a8a4b9c1ab12e527be21883c293db00ac030898308f910b62f18606885310b41d2842893d7134c27cc4bf09f127a613882b70509170e2e1839893cf16ac2e349e5805e26641de89e38a6e16742e749cb933214c402685278c26149a317c9cb0c5d27863128600858b09ac16249df8b3e18c6318862e93bb024c06c49db93a626624ecc53b0b5718942d549d781b2261c29649d580b60e044e9c5370b3a16ca4e8c4c112e51636318858c87af0f5c24e4583897a0a9c2c145d1897a12944bf84cd139617424c7c1c9051a263c2b749cf8272269614689a50aad27360878882862309c418882b3096a0a124e5c6310c29271e15784bd138d072e4e281ca8ae718342b949c98b46186630d8618850f09c414349c7839613344e2c5730c1a18724e1c27105660a122fcc2af097a09a4253818b0b07133413e85830c2d169607b887a8a3f147c2d245f38bae168630685f88b0b16842c1c62b0b0514862908585051915c630d85708a9b18c42f9451d8a3a15324e0c273098a137424e428384e20a0a4dfc4d5058709ac16149bd831a07224ddc5f30c6215ba4dcc6310ba126de0c381e0936b0e0405589b38b5e26c63058548935f0fec070428184e20a023adc75b0eea0b7c3bf49ad896613da4d5c37106c60a8a4d4c603134f184c2d649a58c36161a15ec2b9057a05ea4d1c20900d1268601681eb133208ec29786250af514664cc85310a3216b41c1499f8c16177a4cec379088e0e0a4cdc379088e00cc1c1456d8b62178c2b6499980a601724cbc033132b070c4c9c03b0099264602a80728b6b188c2da498f8c6216124c6c211090a098a4c5c03f00e5262629685398c4614e24c3c6230a9d26162a886250a75260e30385e30a69260620284ab09cd17a62f585e892ff0f141ef4347868e13741684159865605641af497d898a25ee0db845292f306bc10b497784a6018c1074975854a0b541ac4973886e1142265c4bd0995) (ReplayFast.packedGroup 6 0x18942b4400b8c4a002a2b5c6250ad517062f585d8830b18340c245bf8c1a17c22ccc62b0b31145631585148b7b18ac31445b98c5617ba2cdc5e30b35145e30985168b13184c2dc45678c46159a289c6230a25123e308848e873317041cc45698b7e0e622b3c5bd07310a362c4828c830b159c0c245658ad2061228ac5650309002e28a800a8a37146c00545178a2e002a289c513001517fe1dc80551315026e13b809a850b09c414245f7898e25ea229c4c708a517860428219027a01f41d389b68b770f3c20c458b83f626da2c3c5ab0a4915fe0fd81a087f3122428740ad87f202b229bc1fb033d14be05e83ec8a5707ec10c818703be26dc1d3846f01fa01f2249c3bb07ea27ca217c087076210ba039c03f00aa0dec292853b0b6e012c026807100e60e24058833503520f9a240c02f03ee111c28c447d89b607920bac0550a4a14ec0258071017a04bc0ba446d810e0ec4090842f83fe01aa1b2c05306c90fde04383b114110f9e4fe804b055a263a10bc28d0b0e186c2bb8216875f13841f78416872b26ec0e4438f935211f20f7c02f03dd0d9601181ee85a3167429541ef83de0efa15ec117135d07be2e3860b00b5077601d89fc80bb01742dd895c834f0754151419f834e00440cf40ef896213da056c3f7093901761d981ef015a051403c8045008e01f405185bb00ba028c2428821104a0d9428784ff09fa0a8c50182bd09ee124c258897b08c901761d9814500f201140238037090a0e541fa8a191426109c217879b09fe0f744388821115a008c15181f100ba0af429b8a030b3a13841f340ad8b7602b44b8891d021225c42728480815b0b442dd81ef01460ecc48e80ad01d203bc1d78900815b24741ab81dd025e051c48080ad10e108de14685a70b1507760f8891d06ae0fd424283b300fa01e42138211001a006401b83dd071e08dc48883b103ba01a211bc5350a6e178c2ce857f046e0f9a1c7c871071e138423a87ff115a008c28c896683df14bc04081ef0b7611b41ca839112e222b40f884e500be14dc2ce85e108220f4c4b345bb81460ed43cd45518c4a1542297c2d1076a07bc4b8891d09ca04241da8971090317fc4b343e787260e3c30485bb09010b463cd80a2846f06ec11b41ef87660fd41f38145084e0f7404080a3090a0e541c9838f0f360ed443888ad0076008c0f7805d0a6a14dc29785e30b3a189430385bb0a4a264c0dd81c312760b442708481890210fc2fb846485a30ecc1fa83b51042051421782d1022e038400a809700fe087c50142d187660fd41da8821028a10ac27e84ff05a2061c3a3854902e214423a3c3b307ea0ed44108145084e10bc1d081e7043e0f8c50143e7945a028c3cd83b5123a07c408083b5123a0d5c43883b30ffe0f9c0978147015a24021f3c91d07ea284c213850307ce1da43cc815707d21d421f3c3f5084e0ec403184190ec21d540ab83e70e8d1ffe1da83b107ea105c20e83cf0236240404989b48f37121c4b643af87fa051c1d7476b8ed6221c43e80f111391dae3b580ed020e23da3b5c91301f623923b1c89f12be041c48a460f8a4a182e312852e8c0b1ffc40082a28c03030c025434784e60d1a2ffc03107220e3c1e984110702177e2ef860b0b5d0ebe070801500f107760ee83ae81fb09cc1a282d081f303e408280ef0212220a07cc0f9022203f443d40f9911603e447345f7889e0e322c0c27305a109fe1ab823c8147028c1da895d01460ee41da827f11c1157e1018547830e079213fc55f028a157c13f80a3076a151a2a7c61b0bed151e1d9808100f201f41088045008e28641c98821104a25c40f884e508fe1804312857b04420a8c50380cd02f509fe051827f0abd11b6085810f11550f262ce858085e702f4055427f876a22b40858393076a07c445683b3028a21c401189990a6a178c303847d087e14c430985470a5a188c2a7859b0afe283c1ca898312e2284c27e84ff07ea109c2708825104217fc11e823f042206ec0e1807f1276003400b8047008a068c17982a304fe105c23683c9093917fe1da839507220d3c16d82e90bfe024c06e45ff9202045c4d78177012202f4054455f8146157c1da895c8b33183c247455f942a1d8c05183b9076a0e4c1c881f10f360d5c40b812f0bfe237c272810908fe180430286250c16157c2cc85df05f2104405281608bff205c1da81470bfe03bc08488fe8bff205c0a3812f03e20ed41c9897109ca11fc2ff86230a9e1daa40bc3b9076a040447083b507660d5c0f8839312e221c4272847f0c021814312860b0af6166411e823f05ea08440e182bf00fe24ec00b88168f3b005c0d0479b946e028a2acc5eb0ab11dae1da89dd12011d8e05183b9076a28cc51a88e1072607c423f86010c4a15ec1da8a31146e0d5c1d9823d042221c43b1812f028e240407780ac8ec7284c03e85010a061e743b5879b02aa018c3b14a37876a247251ac0a303e20e4c519847f0c0e178c29a8911876a247448888ac9467285427080a314630ec41da83f5083a105c48e80e90236240404983cf076a21c44dac96700620e3c06189b4942b028c1dc83b511c20ed445683b503e208941d98395072224741ab89110a6a178c2bf823d0422285409781470aaa2402051c0a312b51516312854480a304bc03c404f80a200040274a2f87ca1092512c6130a8d)) (q (ReplayFast.packedGroup 6 0x1d12569c5a90b66269c29c82d10b922644568c04d04560efa526c3b1149906560ca8382959f0edc51e43e387c6109a3b5c4d509cd03e607c876a959b06bc4e84acb89462b2615784cc958f0ac45464ab786662ada562c58d137d2b0e25084cc958306a40e4427d894e09f255fc4b505051e661db87990c452af62668abb89ce16f430b4a45948a266255cc4f308392776011803913ba013255bc4d709f1283625d89c28c9f193c0104015827a044c5068067002a0e6c03c4595824a165255ac11b00d90366100819e812b025405780d88b2b00d42ca4a21840a01b21e0c43107811656106806c875f0afc51042f58076292a06ec0930a8a15442ca80ab01ba0bd41e783ae956713a424e4aad80762ab42f04a198776051450c472b857e157a306c1ff0e5504ce0ff860c807b00f4099807094932924025479d801a1e72558c1df00360392557c3b700720efc556ca3b0099019608f820b00c9285610289a5823e01923a3c9a5077d183604182190e8e01a400680110c1a01ea3a3c21907360e843a38a1495570fc407880d8955300a41c04aa7805e0e02552c43708d61d444e84aa3830e0b2c0f24aa180760e2a54fc1f3133127de0f989f6953b02d427d4a9b8056016c4f185e0949b046c526452f87ba14ba066c0cd00952a660e489c5099915762ae820e952f09340f04a958492077a549c5b90c2d1e6e1dc879a95230edc1de4a8f840601a2546c4a509992a2e01c8a4900990c8e0918322951300a43aa8a8682f30db40bc45798af217f2543c02900952a16017899895070edc4c84a81824613cc20d4a7f93a601824c7c02f131d02b61ec80ac94fb18c42f24a7b876e0efa53cc9e7077d29de01883809407129c50146278b1a189a4edc02f13b60e0253ac039009929ce1d6839f00da00440f24a7180721502519c23d014627d45194a6f88e6159a3ccc0390f3214b2536ca3d14d7171c2d58800884300fc1c5441b88360e7c21049a981d626a2534c0ed03e6017a083c02f020d01ae092820b00d51e6e01f83888bbf0fc43cd44118bbe1042533c3810bbe1032532c0230072184403889fd00960cd4057822703520f9a531c3a1073e0b2c072801b03c9298601d838894bf279c1c04a5d8946132a064c0af02ae032252dc33709f114661bc851894b30cec2c04a57865a0d6a52ac32b06b50c6e18d89e881fb037c07e4a5393920d6a1c9c3930b920efa528c4870bc115061db83bf0a8226424cec08700d516de298860b134e26742db83828bb300b40fb89988a5717642954a37946e17824d1c20900d9175601a89a2891b153c2ea83df88a212341ef4a47948e06822dbc03b0a4a16dc025804d07160ab44d7417b810a05140bd4a4f87ea28d2526c3fb0831292e0128600820f041c02d40cd94760ef2065c0cd01960a8a524c7990a45291e0bf800a948b145c2984a178776285a521c375148304fc0bc417d86ea05f251fc37504cd15062a085ce947b10c41de4a3b85a2173a51cc03b1313008c4c44a378b12172251ac3bb084d28ce2e683be9463278c4cc456987e215a2516c0290772186c4ecc9d90705282625c8a08800f001c02649978052265a2b6c4db0b0106562b68194942b020c50a4a2b8376098a50ac1ff142905260a48078942b0864034807b0742005c0f04997932e111c3aa4237846e18821c2c033088e0e12507c03f077201c2504c19b0505281e1d5855e94070a9c26649f38b5e16cc4d882d113db27b40554587806200ec2c349ed800a012a2c3c6010b0e2006018880089bf13f426f49a9804a00e430085250a46154429c89a893bb1494305862293ab08445158160931303fc4c449bb87be0e324dac45308c926264c4805a935f06ac1ca85a68a7f0fc4098853f01b126a609889dd00e1262e4c5853a8aff061c2bf49938072012a4c7c97b00b5262e3058142931314c42938600930707840f281b10686088a1ffc3ff0bfd25fe26d80fc92f7274c1c143ff8a76182c4cc42cf87fe0b3c072497580360682488c91103b925ce502860f13f923961bc88e483d707ac4cb89118c1e2812472c10d07a617aa46fc3d30155227e4c485fe910f01e402282a290f70ad414248258686160240bc3cf015520061e983808fff00d410480648f37024c07b80d88f3314e4038453f81b614fc038476988820a323b0c5a907e2159a0f1c1e103c605fc15f85170aa603723aac58707050bce179817a8ea316642fa439788fe0e5c207474780220782315c3d3070918a6086805e8c4b0fc404980dc8c47008c02d461b807201c2309c1f31409184601c89908c1b0e9c0f046078c1600ac4cc428d830a0a322f8c085028a08641dd807c8bdf00e4296853913210f9e01183e68bd7014c4ea455580ae15522f1c05313d91466017851886cb0ed41b245e1876a0efa2c1c4a70b0517660fd85e089030de424045a7898225ca228c4c108a10e061bc8380870b0de41c2438386f20e0a1efc4c307bd13ee261897e899f12f426744cd897a133225fc4bf09f50b1e13582c681af015c06b40dd80ae03721c3c37b070d0e361bd838c87170dec1c540d980ae036213ec26904f901c602a807087130dec1c4459d864e25d202dc05300b5017e029805e80c3014c03045658b4e15922c9c5a70b2515e62d385788ab7169c2ad451b8b3a146a2a5c59d0a9515062ce85408ad3) (ReplayFast.packedGroup 6 0x254198813b086a156c2f6404f95a20e0a003c871000e0eec027807711da051c1fe88fb1272158c526407790e2013c55280770b660b4447d80a880ef2a940148383087e01dc02e88fb077623fc4b5814707fa00ec52585230b6a0e241ee842680ef23ec01a820d148a207447f8147012d013e4388007009e01dc47d893880ef21c4027807681bb119c3954077834e01dc2d982d10153292c01d896a80ef069c04980eb018600d402b802906f20e0c21f896b0076292c2928545001602a40bf827904060692027c077009d001e014899b088e07b40e185b3032a0b44003404f818603742d982d11496013c01d81c31265037607580c3076200a44cd838107061fa43f583cf07aa0f4422081cf00ba04644ae803b03e20d5c52585250a4614a406e85b50ac20b041c48161091e170454e407781a201da47dc029018620041e9810313e5069e40089b3034d0f1645680c191f603041e28751876a253a1e2c0c1078a1d44487494d94f2266a3a8c85f124a266c2d982d101862b644a743c581820f143a8890e926b29ac1df492987ba29823a8c85f0ea228f44a947518b92149c3a843c5921e217c2ca83c512852466223803b01862a221cac0290b8e16ac1c185c90a4e17142da803b15422b6402680c78b4e06ac06383948ea3152c0618ad91299138e1ee83cf07d90f1608080c315c20f3c56e40c1878a0304164890a878b2b6c06083c514a2246a1e2c5c70b560f1448c802909c50f162ca805d0789138e1c1843f090e2b8a1e2c0290b8e16ac1c1844108862aa42e285b513c2121c3ef87db123624545398aad14c22a840f8847f078a169c2718750824f10fc55a40c195be049c1648487018229444f7893481832b6c56f8127018114be2da852e8b9f0f741f640c18592121c060854b1269030601485c70b560e0c55485c90a4e17142da83b5155a2b645308aa1018209fe27d85f30b4d049e2438127077e0ec402e812515cd049e56d8adf0b8e16ac55483cf0b9e049c2e485270b9a27d416484870186292c56c80370776073c49483570202275413f4193800e064a573c4f30a912b7e56d8487154a2b7c52889ef12dd2b961d08a2295c72ad45564ae1805227cc55448df8076237a539c03b14e52b7e01485c70b560e0c21f85c90a4e030c55a804e95bb293403b4adb95b60b2442a4adb890e2b6c50683be95b7171c55285ab100221ca568c43f13f52ad60dd89fb806a080c4fd439783e213940848396954b0ec450d811b00ed027604e851291f723ec44c4a73876a00a42e385c50b9216ac2da852715520e0c5508a61009a12bc0d583c51549298e5658a298b421872164c487059123ee47d888c8a5f29842978ad891f720bc47d85c90a4e0bd445448fb94a222a246fc5e10b92149c5254597862e068a1c9c33f06260dda1c7c2e90b050e161f5841685f32714267427f83e209fa164c99b0066111c0f689a707260e3a0d3c0f10052030c04988de823300a41d883f50186046447d80eb012601dc499838503da0f3c0e7841712ba13841ab827b05f202a451285968233293453183cf070a24ca04bc3fd0232083451480e10592025c0d3897494c70ec4527c11b14350f8e1d88ab487c3061c531407787ea0ec41dd8035030e080c2ca8a1b00d201dc527842b07c60f841a3809b0abe0eac0ef8075004101de101818700ee288c0ef846f01f9073e1d883f5024a10620d3c1cf034d298e165820103bd284e509886e91af0814165811914c629cc46b806c815b1074056841a9547087403e833f04c9239e07980ff021a239a4bac00f12e92916138827503490526022814892270434085891291eb200447a85de941b0ed443641d786de075c13346298c5220024f4c02f13cf28c41df491990022462443c3b51235108e21183ec800b030c52580050151209e13b827301c9209625c89e8903f079441281e0902b0eec0a2807c901f004c00f819c850712e414141418282221a05dc4c901760a8a263c4c708c909ae017826b0bc1065601981948a7f03c429f47f7876a28f23eac4a3099914ae042852a8acb09b42b2418584da061228ac26d0a2918ae018862a8b0709a42c1427d854e09f200ac08100290196043806488430ee421047c984022a8a035c3b100d5189607b8624871f0e3c1c1459587621652187c30f14190c6e25a831a8c0305d43e44553877e09ae4f3838282eb207c40781750f8200ac2a983b704d616a42e285eb870611dc1df426b86f205d43e0802b00aa09bc136826b0a25154e40781750f8200bc41388148a870de42f5451b8c16171c53d4517876e0de402a826f04da00e401483bf0a36173a0bac54304d6207c4078379076e05d43fb805504de09b428985170a46171429e899115a21ed20bac81f02ea150e01287b482eb05d4135c0390f6905d63da805502ea2914137826d0a26145c2a1855304d505d61db805504de09b440783790a26002c29186010fb6021c0ba426b84d603a456d87db0242044c3ea4adb84de09a406180a8948b0de440742f789ca0bda413c03f06f60154137826d14891f563ea8625104d2b6601d8a8693a70ed4550462993a618a256bc4710acd289e00f81e0874b03841d2807893e300e40ba43e7866a06a405783e693db0df45134051806e01422a5c43100520f4c061810313e20b442a589ec945708445154ad58186))) (q (q (ReplayFast.packedGroup 6 0x4ec160802f007228142988527009a06ec0d3c489073502560f78059010a022401780950902099412f85191332069c21f852d090a16d442a81d308ca113c210886c84bf1204112802f03d221540e9826304be121453d85c70b560e0c21f844308f6067c188873b0e6606a44e3874084cb20ec04ac225005e014c1bc848104ca0edc01c809504d614641108a0513b6069c4f289cb055a14b42d684710352072429c85c30aea01c420185e902ae10ca135c265076e12040f78059010a022401781e904d6074c131848514f6145c2e285c902a214e429387df14c909ae0fc81e9076e1204042802f091209ac131836b037624144ee8a8b02a205545484151876e171c2e285c90c1614e429386230c3605444c9426583de01640428089044a00bc1eb81e906de07a41d2848906d609921b7c1d30912098a0f7c059010a022410881ef06de20dc4358849077200fc4c5899086df084413f836f140a14b429c85ff12d90dbe09d827f810a22fc51c88da83df084402c8085011200bc1b7883b03de09fa1b7c21100b202140448225005e02541b783d79332017446e436f8902084404a808503d207e4464814506d6234c51c88ba827704ec0f481f9028a0dac4ae41ef890221540f481f9028a0dac431413b890200e40428989121102de05b80ce812b00bc1db81ef0bde2662042c0950276021440a421d84e609d40f3414583a61224133413b84320252065c085102a08740a2813b142e011c1dd80ca82830abc54c40cb819605041b7817a87a3021429583690432097a1e2c20704c10c1e18381e487871d8440043b38072292206bc12f01ad0e960fb81f911890e7e0c389b703be0e84183841e873707ec13142c1890224ea110ca050c1e264a0e7c4c50a1d069e1db89e6812b02540d3848110a902560d3848906ea08840e781f9012a218a15eca5f077d073e0d381cf09120dd40e9802f03f60984108827f933214b429c85ff10d908860d388e510e50776314886e839f20ec0d3c1a709120dd40e781dd0902088413588e5127108862408039005e0de4502851913b614b4298860b0b6a149c2e3804b017a09fc5488221080624f213fc3cf07da0f743cd89328443014c1db8ad714f5073e0d3848906ea07740e7826b11ca25c20e7c1dd007206242448225005e281428c89db0a6210fc1e785270096073c02641dd834e239447141a7834e07e4244837503ba0884135c03903d200bc0f7821104c206ec557804d08ee1d52110c09512b907be01c802f076e1504308847713b107760d381f909120dd428884f311a9069e01789990a32276c21f81a70a62149c0178039009601341e78481091208940e7c1bb017a00e429685b507da11941ee844f071a00e429885270a5a14e44b683b700e21844300881907cd0176017805c834f120446481d309120dd40d381b783f609820d3c4890a3210fc0e984c7034e276c1e78a8106ea09140cf897504e2143c288846509b20d2c2fb81b70196108c21e843b057a207a0d3c481119212241ba81d303f6099a0c2c3d907ad014610889a0800f01444a8805112da001c0f981a70a3211040178a9f0a62149c0ee81bf132e14b400389db005e00ec02585b500a60de404e83d1017e061428a85d70bea11444dd41a780a221c20bfca391265027604e804a82f30fec073411594de103a07dc4b10899030631784f880ef13e453e843280a3001c028817900ee121442f8481124a03040fc84771286263c08c836d11e6144407d84f312a503063a880c1129d01de003805102f201dc0bf81f909021d441df85c70b92182c2d585270c462a9c08a89231282046407988f082ff1d444f4413d86ca09ac2f0817f0b9204f4553407780a2001c0bc885b032a07dc0fc884d10ae046441e83b500ed06560178a310bc10306017899913b614b429883cf018105fe2d485b30b6a0b444e981dd15b20ab40c689ae82f30144003885f121e28e44a7405d876a16da028c007090e00bc54f860b0b8e0f0c0f989db077e27dc20284e10bc20f3c028805d12de048c20d4051800e121c0178a9f0c16171c1e181f313b60efc4fb840509c217841e78059011e0ecc1c88a0d00ba221c4b7841b023a23f44c480510aa905861df85c70b562a9c017860b00b6172409ec5270229046609e80e2822b028456c407780a603cc0f7406f806a065200acab307b5003e0078014800f0464003811500de01dc007890080ef01bc003811502320054480406f800e0454040817f000e045408c814f00de0584018807682c3282c4b840dd81ba189208ac1191159038e3e482cb022a0eb40714119800e04640b080810ff21fec0d34161810205fc0bc82c9141624f41018160801f00340078081027a044c1d241a78776051450b8149102a011c11080cb143905e62438081028a29ac1df805d023e05e20cac20d134905fe0068a1682c30204034839b142a00540a28a17002e01a41cf83a10856079426e881e8277132426284288233226408c83b5115104664178487115204641df40a9807602a2055c0bd0b8e16ac55483cf0b8a16d405540a9805202a402641198b8a171c2d58aa9079e1724060c5270a5d02ae2e78a60815329841c58ad9016209fa04bc4b9050902562798510800f03041e28951000e247203bc8010b5e267c4d885a9130e0f4c07b809307e223d431280ab081a) (ReplayFast.packedGroup 6 0x241128001000e1784402400180ea1f0c3e58009090e07cc3ee851b133229a4000800300d5039e03a87c281b710c40188a6d07a60e4453340cf876a29b203ac075040a033a03ac075019f0024112814d024901d60048075019e036c1128299051e0ddc14d81d903d204a408a827304e21cb439782d501cd04a63fe82c90fc5036e1128299051e0ddc14d81d90936125413887a30f4a1e9c1ab80db089a1cfa067c00900ea0894046812900c6001c067415185ce1dca094c009044a053404640cf853a0a3c067829b044a07643ec87e50f56070c09480c3101a1d1415180eb0fa10536147829b0012089403a81d9053a001c3ec87e50f5607b40e180cf01861d3a03ac03502a227e40a6820300e90536004822505320a3c0a6837702f21f643fe835703e209aa0bcc009044a001c0aac203024905461398a06829b00d413a8271041a06940a1c461033901d6004822504ea09cc03a4131890e2ab2094c10315a9049614d829904ea09cc11181de822b070c3f6407583be01d404640e784e609c43b8875b00c61cc206dc731031e1cf2004c7f9056e1f7400487ca80fb082401a8206801300240a1807d02620024076852d0a72283c3cc87ac80fb002406d807d007e0dec035c7d7076e0154139827705e603a402f852d0a66182c29c899f0b8e01c4097806b01ce0454165407d801207a403e80050f5501f602c83b7004602240a8807d077a025431140db8fae002417980e901b61eb208ac3ef086204541e040db84e609dc13f879880d709cc13b81788013036c1db800900d600fc01c87ac80d714e413a827304ee01c44c8812f042222f4073400980121f0c035812501b614e41db827504e61e8401c8991042204a410581de824b0bcc3e987a10a961f4206dc06b0a46171456781550f6501ae3e1800905461f5a004c06b02620edc02a80eb0126053421883f10a7e2aac00480db130e172c1cc85db024a0f020a6c9a90f650496239840e80d70a6414e80d1029a1f0c1d8806b026204942ea828f053a09c4067872901861e9c3d281ff05ed04960758131051e09d414e8273019e04941048035152a011a092c27304e20494031880305ee1e94061874d0e920b743a542f784f607d43b3412584e21d4c3a180c30f4e09ec3d2406b84ea09cc138806b024a082c18f824d03bd0bce1fe8826859709cc13b88890fa50b0624d849504e2062413d81f5088e11343cb407d80460edc29685310c1614e429385c700f90ade3fc82b7058204cc3dd42c1800a1f6215bc2b70ff20b0417982cb000a1e7a179c0050f7d0b2e14e828f019e0ed401d8a4b0a4a148c2d585b51552138c1c442c18f561ef451c8804856f04cc3fc42a38236099213fc12f111109e6256876a84d7080c39b426587f6209a12fc12507622ae210cc063025907f625c849c813308640fe809884ab024440b421b8b7e1122103c1d3008d07ee30b84ca83df086c4d5414787fa051c51a41dd889e06ec232411d855e072204cc3fb023a02620e8c4b5050d07360fd83d0834f1ac40c786b882930eec0a4419f81e623da00bc0170fed05fe073812a82ab00e4525414b83a207341514123900216bc4d883d311ea024c09782f281670ed41de409985962ac200dc3fb02460b2c19180e509da13d400d8099016607920a2c47d103d04ee12a824b03c1041e01789990a62269c1c1852d0b6a14e402e89da820b14e42da805c81af074c51f409582aa056c1d9407d94f6121453a8a2b0c21018601c8a75076e29ec4c881bb13190176210879b141e17fc0d789d10be62a7201bc207006d011e1388275033900de1b58144802f278c083400d8c36055c548400581ae017400287af0f6202144248095005e0eec240885303a607bc00b807d00fe21ac01b8047008a003428c89db133209e421f83cf0a6a14b43ce859b0b6a081c12c825712ba041403082a3056e119422783ed07ba0e32030c4ff069a284c15f82f6802f07bc002805d012a021442480d70902214c0e9802f0296051c42180ed00c214c44d38383070210fc1e781fb0b16061c0ef819f075a11bc2c08305073e0772006c017001a00bc0ce81a3040e10fc4ae8383020a29fa06bc05d000a02540f481f703f2214c4ae81d30275001606b817f000a120402e893a82ff035c240805d034e074c0bf41a7812a01740d341ef843202520d3c1f912ba07a409dc219027504f62da852c8277122409d40d780ba021448e405d812a017406b813d005e266430585c70a5a16d428c8441088610fc4ed848100a60de4506885510da1ee43da89e7147a074c24483bb08e221cc2b383f508ca0f1c227838707160f74020842709f6051c2e9884507e6166206bc05d01ad04f606b802f141a050c298860b134e171c2f540d7810a212a02ec0d7090200bc112899900ba04f40028936827b00bc06b8999044a0174042891a800b146421f81d3005e26642988a250a4e03fc00282790a6d035e04a822503d207e40d381ef043204f42c5818712b60e9c0ef83e1057e23f40a180ff1312024c2968037130e035c03f41ef83f208640428225122a246c1f0805d11d203cc31141a7890208940d38937027b12041da803b072a017409e83bd0c4611dc0ad8a88834f1204042890a82770dac1304095812a04ec0428059011207bc240885303a6069a09dc09500b2021404481ef04fe)) (q (ReplayFast.packedGroup 6 0x3c41ad41bf882a26b206fc0df068a01f20afc31906990326501861f0a3a057c1538269065602bc0df80c882df05bc15d432f857209441bb432986520d62190c2b3061a0dda166c2ab06be27243ea4227844e2b0213ac205011503fe26a80fe81a7034c13a42c78cba19d4052867a858b029c0508660832b19c433a818f0cfd053626081af083d03fe204814c806700cc15e40f386da1442015c0ff01e623a40158843107e0b1441e848703e6065442042c5810a20fa160c3b7117100ae01580f31201098e079810d120500ae160805901e600ac07f88e9058a022c074826303e61f3c3e688ef11660edc4f885ab04fe0e0a131c059058a022c4cc860b04c622e2162c00711f10b06079800511f10546101818702a227ea14ec2b30572068a13ac331058a04e42ac8590837f12f40df85210c2a133a0dfc1bf06420d7a030c9a70b9216cc16885a90a720182131c3b713e108e60f68942840300e41db802915a5067615c81b103b1055623782cd0401054e25a828482a321ec0d2414b80521d5453a404580f601141318aa30295053615884a115790496155815314a90366155815d14a62a3203ec30b0ad901de04185d480bf2044001c8210ff2000404287c300021fe403e800303fe1fb4160880280a3122403b805103d2017c3f7407780ee122402881e903da049400387e480ef01440f98463091201440f4827504e2067401a87bd00bf001c09240518912118c41087f900a2121411c87b703861fb43e583b7102227a40aa87c280a31fe42428499092a09c44108001029e054402882d300be062406c820f024213dc214814d086a1394282816704f61df43bb80770ec90536214843b0f15036613982710ede1db416a82e108761dc202fc2d301d2000424c849505360a643f68811000e088c02f87c3024200d427b8829029a011a02fc00900be14d421689f508fe0d7411f405181d200040288803023e0a7413887c30fda178c21f80d8853b0004401811f00a203a43e185e3088e204211cc00710210146000827504e6119c401811f0402079c3e180510fd90546242827504e6054411c8467100608040f381e50fda084410289a10f850546139827102a21d6c21d829d05c20b8c3ab429d84e609c43b982ef0eb108e61398271053a08e43bf87730eb2141428387870f061e143c084d3094e280c2048aba84730a742428349091e10f424b832f06620ccc11c857b13c2154423f82c70f1214143c942c789aa280c30b85bd058e177c13c443d8a0e10f224bc29d0692123c24b89bf0f15125e2828117137e1e52247c58f0b2618643168a030f12141c3ae879104f210243c7434984e21dd43ab85050a0e1df43bc877b0eee135c19984a108120b0c31384e6853b00040a7827304e20a743b983270ef20aac1ad83218b461864267429d8002053c152829d064e0d6c2d1859f0c3216343188a03064214042474321937e1e4214ec34f0002053c14d8299051e0a7413982710ede1d641a487850642126c24b860489370d3c1398001029e0d24139827106421e0c2c181890a920ec4107449784e610243c04349854a14043c387830692295a247cab70f25110e52b89df156d0546139827108860b640a8444384e609c43ab82d50eb1110620484e6887b1e2428084a7075a1e3221dc27304e2141428387950f0a1dec3c883a7140510d613982710eea0b843bf419385de064a214c27304e2287c1aec27304e20b6c174877284ff00a401c83b708ee0efc2a0827f155e17140d482ad0a720d74038856f083f0cd40578520883700e4544440f86fa0e7420e83da83970bdc15781ca8807129426540eb91ce100c44180eb1115103643f80f71145102e45184471125100e08185a484ff0edc13f43398caa190c115863e80ef134c19c807687fb17a421943f3867227aa1f7c2e30ed50f9e26583e1942210ca1ebc6770cf61a2434284a507590f4633f8020879b0abc54643c78c2a18c44f543c1874e29721d6c4cb074f18bc55b43a587460ea4215439f821e25720cfc43d08a504a61ce83a90831042e0858129021a067a094c10b02510e6e0d481408217042c07a89cc8733102c20486f8872f047425089c509950e5626d8a588727252c243896684430094110439183e207cc44d438d805225ec502434d832e0d321c4c337099a18bc25f436f8362088a091c0f70245064e013857b0afa15ac2938192853f124424b844c85230a7c14881d8829b13940a640cd8076033202dc03100b6150c4c781050a590d760d4822713790d3615a8abe84cb06c4132428986c20a241ae43499392280a191c027132909e61708278863f059c1c94003823e000a08bc333022d0bde1578ac280e70ee403941e380ae078a179c0270386013205fc335055a06a405f89ce8597048450d42b78106001a151c431004a030c066427f877e28ec4c942778422288a098c1c3026103361da80cc824700c409142018402151a135c597034109961a480ba843b07dc0f989208417225c0f68890840f04cc003409d804a02720efc007011505e621884870782171c2ee89e1072d05363af80630e6504a644e80f710f9045e26b82c281730f3405c809a822b00d44d140e783fe267203aca3713a501ae08b8264800709cc138820b00050026233821c80070da418f40018012039c0f980010c0e171a000c009090e) (ReplayFast.packedGroup 6 0x7c0098019003a195c15784cf0c2a185c31086310b7a147c0dc83970c9e03ac282865b07e618f403c8ab70c8d01e632c807b0a0a196c05d814d12860cfc03c414d831201cc169814d07a20bbc14f80fc829b0acc14040eb803e007400980190c9e0624039863f0cae0abc32c80bb0c9214340ac863d0696191c0a6820105d603ac320414d92860a24194815d0c8618ec0ed83050c82062c32240eb873a004c26e830301fa019c107407b80f6144205bc19b06e101ee03d80b7061a0f0432c40b780f6053415980b705020a140758189093e190c1cd8656829b01ec15980b700f601cc1bf863f0cb2142432b852f12fa0e5c23281890505050623a838f05c61b8a075c0730c7d02de039863f0cb201ec0398199056619541188641061a28240a0407b816e196403d807303320ea400e863f0caa195c3228ac90462185c32085bd029a11bc1b6831305fa18ec072864701d6100413c414d816e05340e5c65502df121c4ae414d816e01cc31f86550462190419c86450cb20b840ed8646816f01cc05d82b908b2062431f86590cae19140c5814d0c7202dc16982ef04020b840b7833b0c8d02de15c84590312195c039863f0c8a062c0a686390176250c039863f0cb2195c17b8615137214441b3836d016d0536039863f0cb20bdc30a86310372072c310851f0c820abc05d8455029a250c28c80c306c219220a6c6530c8a09a432c82d305de0b84323829f01fa076c31e814d0c85117e00388ce88b301cc31f86590cae191450186150c6206e41cb443583560472177c6590c8a0bbc31d436386c610d21e8c63f0c8a063c32842b9828219620ccc63f0caa08d4324407380e6196415c819907a1103620684750e22160c369440d8daa160c38f43d18cb201cc1e041998332050215cc3d1033a0ae21e8c3d10cb2114c08b43d1857201cc32c81db0783195423c8640871f007c0098019003a0f4423a868286e30dfc27a41fd86fe0df413881fc86c713ec24b4117822e1922199c4c50a150ae632c86430cae12840d98653099618542a68acd04cb118432841b386fe06ca121c3a9074604fc215407b895a128436b407985fe18ea039c07300f2141432d407980e61964121833b08be116405d84d300f20dbc32986510c862b3440d8a5a80f301cc15c805100320e8c03d807904ca0ea4174c3a30a0a1092121c07308be141432d82430e4a1c4c1e086ea8487117c03985050cb6134c32b86510c8e0ccc0608a5c80e702ec1ce8013048601cc03486410756007c1058007130501ce121801907461924039807b03b6196422981168587135419382db0585045e32b86470556133419382db054d01ce324824308be116405d86590ca6195c32884530556133430a854d0b1a01cc566864280e706c403982230686196c08b864684a31c943ea8712822f0b6c08b42438486065c32486590c8a06241c786568487117c32c865108f61902120c13b0d82139c35e413b881a11e423b8712817702ec112837f0cb204ec32a81d30cae128426586210a3e050423c844d0c8212e412882410c8a192432182a505d20ca20a0c1410ca904ee1d5801f027506e6145852f13d6196a05dc6590912195405d8455028311d432840bb8cb2122428885090cae1284112863f0a5e050412186430746006403d84a90c720d8c1b882f70c2a0abc25e805f003e06e4300841f017618f2121c189091218fc1bf824312fa1904232818b09321132297c37f035206ac321897d0ca512a632c84890a220dd41b8863f0cae0bdc30a89b9016f0fac1f4864b0c9a2a7405b863c88a70dfc24f84a90942113438840bb8a1213141bf837d01760fb427e8453093a12dc23244fb85d20b6c366434b864e0b6c1ac424b831213ea0dac02f0705067e0da819e8207000c3f7407384960d2a035c02300e5006e035801a81b7040c06d4529800e023228ec3ab003e146e12b81e08a3319143208313013e18ea0c8c1a70d461a6c0c886968a2f0df425d83da858b0b14368809f0cc91456102834684c703a41ce80131442098a1a5c34b06dd13fe18e801f061513ee1bf818b031a1b6438984f589721132276c66b0dfa029436a4429803e004c258842889cf11d435c44e38756289a10ec39d0026138a105c21d0415042e085863a881b1c3c23d872084c7098c20642fb85f60792271c06d02e201a20d3c1a70316063436944d7927e21840e1892686030c0418a81e4894f00641d1807b02d601fa24dc4c509b227b2202c4050cf905fe353818f0da9058e1d4801d02c605fa0d9c1b308a510a625a81a286170c2c0f2434d846608bc23086a685bf1b7433c842905be0d3436744998972191224bc6cf05c21b7216ec48f0d6a0b74367448f85ae0b54358446f873a004c034831300cd119e53185a6888311f44f6443d84621ad2100c6490cb20ba432240a9805208041c08383076e29442e285c90b6a149c054443b941e06a420f856f039110d637b86d905aa1baa214c6790dba0b8c37b4411807600a440085a90b6614e42da82d10bfe283c210804d00960cd405781ab018a085a1aec88101ee22aa18cc31902021d8a1a4c4110c550cfe25084d30881059e19f816706ed0aee19e824d05750d1611a81c905160d7a15dc17305750cc64278a7111890c664898763021e222a123c4db09ed0676123819c854f2b1430a40f187de)))) (q (q (q (ReplayFast.packedGroup 6 0x1b32044c009098a0dfc1be8089044a000c275408980ce0e74009800703be023408f806c80ff002426284d900d2203c00c850107560dfc00f815308c900661bf80fa8013140426284d900d2138403383ab003e00641d185030466002407481bf00c6077c1128253048a000c4f680f909de10a4232844f03ce037c03f8089000a05b406c85a90b5e16d44cf819507a6104c36886650dfe1bb434880c90d410656453842110ed036601883831002102a004c2330a0607a426284d900d2002424f84b3096213bc03380d9039e14a4041822504a6091418c81950ce219cc1cd8684839f019c116808c824b049433a82d90d99049617382d50ced036600e8067075208d41f4816901c20d1c12380d9039e1b5a06cc4030c2a18844dc851f04ca036433a86cf0d1a0b6409240d981b20802132c68f153a1b82123c6d10dfe1b7c06c86ec846b108c0bb400989b213841d4839d093613dc14c829b0006106411283cf000e00c41c085b1085a088c004847f090e2082119c4c506fe0df42758003044a001c112827500cd08b60ff808882ff05fc387416785fa059a100c0a70cf1073e0538684839708d421e41b988f21aaa0d9c22b046a1b0a096c12d0e49066e33b867b0d0e0f4c3b54199805e0ffa00ac4b306fe0df400a418f8912058a0b3c2ff00d9058e294806682b305ac215406986fe0df4034412d825a1c7a0a9c97d03c1053612481e0825b11e435f40fd875203f2081c2bb014a197a07ec4b7081d03e6258849a81b3280c310851f05aa16744ae82c90b050306228848b14b501ce039806680f3093428d4073849a1474033406984e212d424e406780f21924033807301b21054325837f06fa13bc27480690c8a0a9406082d50c8e09cc06f849d0c7a132432685d10cad0306039806709d213bc27980c081b3019c03983a9073a18ec20c84b309e613a4034864505ce03060b387fd00a2072c001407b85ca1aca034c07300ce13a427784f306fe0df4138849d052e054a033c07300260e7403d806707520e8c06c850101fa01ec06c8073073a004c03380690a02196c03c8649063a195c25a831b029a13dc31c864b09a2030456340d9803e007400980190c9e01e403980d90c8a09c4077c4b50936143a06cc0790c92195406c807300260e740348067063a058c16a816e80f701ec00f801d002600643278079044a01cc06c864504e212d424d83f881b301e43248657055601cc50186210a3e05642ce863d0c8e037c31d815d05ce0a2203dc0790c92036403d807302060c7407781cb128503be03d810301b204b40a780f902c601cc18e864709b6037c077863d0ca20cac166865682c7191c32a81db045a190a095c1db0dcd03e616a80f901b201cc03d8103063a13dc26c865500e601ec081831d041e062416a812d029e196c3228ab70636057c31986370c7218fc2b8851f05520d12081c07901b2073c039837f06fa066c08184eb025612d4123818e82570364096814f00f6066c1be8079039e01cc1bf810309d6250c247850f093612c409581990d72058c19582cc83330b9436a818b88ee1b4a0b1c6b301be1a2a095c6d705ca1afa07ec19901be10aa06cc07b01b201cc07e801f07560c2a07ec07b025a01cc28082430255036622e807300f60c7410780d90a0203f421484f709a2053432b82ab02c61f54060865a82c71c5435186fb079a030619680c081fb01cc0af807b063a083c0c480d90a0204b40b184db01fa0e920b1c14f03160aac0b186d30dc61c5416a8a570b0a09f20c5c6d70e4e1ba415282d50885058e155814f0faa185431086310a3e06cc366818b02c61b7c052866283670c9c1ad82d5156e1b6a0cdc641046619520c7c9430c820b5c323412d80f601cc09683ab09fd042e18e830a81f301cc25a864481b301e4324407b80f60ea431d80d900a2040c4138655090e00ac1ae40d9803e007400980190c9e042c03c86490c760b4c039849b0cb6195c19680d901f2192a085c4f100e501ee03983a9003a042c41382cf0c7601ec32281670966029c325416787520dfc1be83a3033501ee03983a906fe0df41d184b5033501e60398311003e0074009801900e601ec32584b300f203e432784010c8a053c1f0816681f30df41ed407980e601ec32584b3031e18ec0d9839d0026019c1d5801f06020dfc1be80f903721274147807883730a5c150837683670e74009818f00ce01ec03983a906fe0df41d1822506ea0dac02f864b0c7612cc07c819b9402127207cc3a9003a136c27480e501f1066632d86450c8e0e9c0b3418f80e601ec325818b896605320b3ca030cad05361be841507b5045e36b818f0e2101ee03d807306fe0df428385030caa196c32b82af094a0e241d686430c8e09cc26d81db0c8202ec24e84b108ee194205dc3a90746280203dc63f0cae129426586150a9a18c413281b30ca601cc281865b13a20a2c25f407985320dda039c0730c7e01e403d8659029a190c05d8649045e19040ed86570942045a05dc6570cb21284039863f055e133430a863100f602ec00f801300320074282865b0c9e0fcc31e8ab70c8e076c320818b05e20b4c176863b02ce0acc322418b89a6128415784cd0c2e16f42fc8981067e1914325830f0c75053611486490a0a196c32b8337055e12841e384cc81d7076c161869c80f31964039863f00f6) (ReplayFast.packedGroup 6 0x4b60018489128d0286227807f03120474033848500da0974064834f0006259c09485c70b9a182c4fa85d9047a084400183ab003e0284452412980061d1a08ec241023a0bf4288411d88ca0eac00f8511033a079a03fc2d3089e019c1d5801f00fe0904094846504a6047415a830303b206c40f3412980fe0904169844f08ca065c08ec40d0e4a160c36c407f88c60ea400f8013003a01fc0d081a304d6083418180e5090a000c4b188a512ce00ac54d40f580a2000c1d583a91012137c4f6407f800624c2036c00300ce0eac1ce801f002607a407a807f0276118c0d081e103ca093c105806d02160c140c889308217000c085892103e2249a085c1f5047101fe07a844f00fe11940f483ab003e042c094811d04e6079208ec06703d20eac00f814d023904a608581e900060eac00f8013034a074c3f8806988fa01a2085c1e9003e004c0f881ed01fa06940ea84b502520a1207ec00306fe0df43f289270fce13aa03fc0f503d2007c009805108c614042838489034203f408e807f045e042c377411d80060dfc1be87f1124213ac0fa89428217000c251818d01ff2b2c21b8a93089103f607a80030d461aa4356869f094610dc155832d099a187431085bf0a3e11240fa81ed06b103d607f81bb03d21174085880f01fa047409480f503d20eac00f82fb066504a60f483ab003e0c1a07ec0fd03d203fc0dd804708ba000c1bf837d025a204c275895881fb07a422e82d3023a03f4096411d83d203fc0dd810b101e06240d582af05f207a422e80030392089c112834d04620e4436486f3043a0cf4301410b88ba03fc0d5837f003211341b8849f027e2b2430e8573021607c40fa811c821704fc094810a827f07a409641298bf211e436c410b8e3e17e436a404786fe004c24a8047089903fe22e846101fa06e435340fd83d2000c1d5801f002600642588461008e204c22040fb84521bd207ac15503f903a60018966802b048400a40d9800623e2064c003129500561d4839d083a005409440098366002437940a181ea079a04fc00312c501ce0d1817f125500ce0018807090e017a001c003013d002611486c88007002400180330a1a13f424480670756007c0b180c900c6044c08f881e806700cc24481630012000c033850d00e605a4211407387520e8c21383e902ed00ce00480030912019c003846300a2121405083ab07520e7400f801307460f3c0b183e50a1a032426289fb084e13f409f816513da01b425d82050a2a01cc0f3894312ba084405180330661034e01482bc8143117404fc0090006144203dc6a7086a1c5a039c00300120d8a001c073000614141d480d8800701cc00480670756007c2848341000605c4187809f00f62a5c0b1409f80e6019c001830f02e2027c12b8063011e019a04fc4b706fe007c00981430899000e039800901fa01cc1f583e50012000c2848067075200740ac838f013e053c0b5836d01c20d1c05084750e061b9c34a80b109aa0b8c06940a1871e1c1438787110dc6050407f409f80ce0024120825702c501ee03381710026095c1898063065e1572001c0090e4a01cc1f283a905d201cc004806707520e741bf8509098a0d041f5866f0562133c30e809f0ae610740b8830f0db201ec0508313000613f40c2409f801201cc30e809f0a2e1b6204fc573001201cc1f5866f0562019c04f868702e201ec0b380a180121aac03386c10496089c0b1824d0d9501ee033800900e60fac337809f0d0e05c412d816280e7002403980e9021601ec38086ff0df2199433d84a10996056c1f0407b81f60514004807301d2042c03d837f06fa0f5405086870d0a1a0c201861708ea16f433f84b91382270c169819a81430284336866b080619bc30b85bd06fe0df425584750cd20fbc25c89c10cc501ee074807b00e7019c039817302c5059e189821882b319ac23a866882a7007c54b41458a0a03ea085c10b0e021a1c203870a82170e64202867a81f7002403380fb02e6063c28440fb8012142423180fb06da0dcc22e80c9021627ec140410b80ce03ec0b8807a81f7019c004850904ba14a207ac39d0026059a044c6f105b21b92004c00901ea143c04483ab003e042c04480670756007c064818f00c6044c0a240f5811203a6033817100e614a206fc6d503161ac2044c00900ce0eac00f80df0a1e01e4044816281bf02240c74003851e000c11283768113007404480e907d2004c1f2839d00da00241d480df01c205dc18a8311072a0b141eb40df81ea0024044806701be03a41f483e5099202040a7837f06fa04bc0b5850f0486121402884eb12fe0f5c07d803111ea0f4c16082bc81f7275c1df85c70b5600c453b8553095e028433683e70ccd03d6004806701be03a41f284c907520dfc1be83a3048610ac0b5850f00a213ac4bf895d07ae0e7c07a88fe81d30ea400483a30849037e09483a9001203661d18a2e81130224064c0670912077a044c00900ce0ea41d181590a1d01fe37a822f0d5101f62fb826080f70b1416340098a02002426284d900d2019c1ce801f002601fc23081a501120324112800703be0234148806d022605b410e807d037e13b403d816e819302240098009098a1364034801f00fe11840d28067073a0324003894303be0234148806d0226087403e807a8193019c1d5801f029901ee16e86dd00f6)) (q (ReplayFast.packedGroup 6 0x246c48b800701522302019c03b076a0dec2f08aad0aa6171c0dd843f148d007e013813080330064556401d8706245a00cc1bb002b2b442a9401384da09bc2894009835608c40e44003802a115c001801500ce121400480190d7609640098945128e01d442c401380121c6400e871b0942005400c84630d4a0abc25e8003090a0ea41ce8033069e1414383871d00261a0420e840912c2259440583b5077e17342e289f50b6a08f41c584cd03520cdc02082368027141438e871b0942019c00c86bb04b2118c35282af003e004c0318313041e133430a863107e61a4c18f845d053900ce0048719003a1c6c250801500321aec23186a50de208a436381db0dca0b6c19382a71591007603380150012006435d82590e32118c35282af0006117428085070e1a1c74378870709462b2c050832d0c2a187431086310b7e147c00e868100c6083c0c48449091613e200ec6f1065a057452b835f011208a40ed86c68033118c352800300a2019c1d5837f003e004c1be81e908ba0684386818d08f607843f3871b049e13ac08540158012005400c846108b61c5c35d84770e19006600a80090006019c00c84550e2e138c00e824d0725007600a80190012115435d871708f2011c38d4019802a090400a84c7003e0eac0348015098e004c00f81a100060eac0c887e508820054009801f0342064407e82d301be11941bf84b3003201f400a80670756054a00cc00300ce248408586bd0d2e1adc11581cb02061aba00ac0e9002a07a40048003013e21a44e9813d1409005607480150012000c0338019114200cc243801d128900ce001801f00261c5c22d845500e5006607480150012000c033801f002600642e285b513a61084416883501062164243871708b611540d1817f10a1006607483b500060efc24380191296019c00ec0870106073a00cc0031149005607480670066005405b806706fe022c047801d06da129c107821f032e26d200ac0b70012000c00a8019128a121c38b845b0d4e21940e18203125500660198066802b00240338015003200ce12b801d84e203bc2884019800621641c98074802b0ed4004800300ce0894243871f0e1e1c5c03a83bf097a297422d87a90b8a185435385b5055e10841c58835008601040408521108e0c941a983210de5002600a845d002a01b403383a9073a0dfc00e86bd016e1b540048019089a12dc37e80a5014e19ac341838502da059c2884009889e005400e871f00da1af405b84610d4e06ac36a8a030c3a15cc30a86310a9a10fc0c4844b0b0601ec01984e1090618241e480790de6002416a812a80f30d3c281823d01821c8a019c6d506fe0df439082e10dce2704284401d802a11840018393002a00740338033049a0914023c04701f2143a019c015003a00641d5858a803b007403383ab003e01e42884015889e00cc00a848508ca1214120806704a600760018392802b000c00a871f0e1e128c21b801d089216e40fd401d802a113c232801500ce00cc120801d031201fc112820f00c61a0c390806d00060ea41ce81bb0a221c2420e834f0812255c4338193047d01fe01980150e42090400e844f0006019c1d4839d017611944a1897709ca10744a440158066007423180bb01ca0054051807f0191028e27280a280ff000c35581c310d10056072807f000602ec23180510066007403680ad0252171c30585d9002a03640c48003041e20b40e18696802b000c3f88949002a225a072c07f0176118c019801d01d6028c27280ad01ca0322056c00300ce01441d4839d06fe20244b280ad082e05c41ec81850a1a137407a40e58066118c07580030252171c30580e510d2184c45240e58006007405184e508c600cc06cc0d912d1028e001895880ff019c05d846300660074036808f00fe036407289fb014503ae00187250e261aac25180fe8147028c00180eb124e24b40bc890681d7019c047800301d6257443084d7004e2ab44aa40eb8006019c27286c10d56018c0e186870212211a072c067011e000c4b288670252172429389fb125e0c8c4b040d980da000c03383a9073a007c0098417083a0f6403186bf0d721a5c0d084a3159210dc143861d034e086a03fc003128a04b442c88df121900ce03f8033017701b42278067091202ec35e4033803a000c4ac807f09c2007403680e90066118c2808507019203ec0518a33077e0d541a885c70b9a27844fa847f090608ec23585a70a9a168430a86350faa13e4393403380da000c033871f0e1e1af421b84a30996185430e854d0b7e169c4e884490d4e06bc0c4815f0d9225dc0ce81db006502ee129846480ff113c242806d0006019c232839304a6092435f86b90d5e29745148acc8067049416f401d86fe0df403f80a1003a02ec01984ea803b000c279806d0752007435e831d06121a0c072826281430ea41bf837d0746014450084ea80ff113c03f8189023a118c0508489019203ec06c814108c6062403682ab027618542a6858d01e21aac34b80eb0d3103c62d387130d8a1ae416181db0dc50366227807f0312047424480c90142118c169806d0752007438886a90dea1c9435f84450b4e070408b85f50bfa0c5c18185bd0a3e1a1407286e901b20c9c07840fb827e03ec354413f827e050637784670d3d04fe0d7822905561a8c3ea8a2913a104ee12884530999) (ReplayFast.packedGroup 6 0xefc2e2853900e216d43cd80b50842172429385c70a82084c10a837b003e130402a80251326004c00580c508720a32008c01500b200c40088037010e044c3ff40118086004400c8014808725a4008c011002a016401b80870ffe044c032401180b200dc00a80110226003c50d88d7008a0e842af834306de088c45a89fb0526025a00ac015008600cc02c8037001e238a00ac067002a010c02c8037010e00cc089800f00e6266c2d982d102fa02f456c883a80e700cc0078087022601cc0fa810f0c19019e021803300b200dc00788c8802b00540198059006e003c021804d08be232a026c2c9009900560198059006e003c02183b5118e0054461404380b200dc021803300af044c0438a428087053c01980d10086254c4a58801006a16a2021c03314a2171429c85b5029e034404540358a7216d4045403380ae00d4018803307ee010a02bc0570067019c01988f280af00c41d88059007a048407340218076015c1bd8093149600942928523001616d401089d280df053c03d406780ce053c0188059008600f2033c0310762000409080e700ce00c400080331432233a033c0331296019c01280930062000409080330762020450d892480cf217c019c03100ce00cc021406780f600ce0188121076201bc0338a1b044a00cc00380a9011901be033801f00dd019e01881210762286c0338a1900ed019e033886880df009401d809300ae0dec0374031802200c44b4406f94a2121c2e380750016008621c81ad011d004602c8037006223e401080310022019604385d5074201bc1048035030e207c248815103a622d4142845d03ad0046434803b004a07fc09988d906f60fc404980f7010e01fc032811f002226741d081e303ca084415f85ff130a189203fc959126207d4272827b0e6a074439c4021811200c44a588f9076a0dec01085c700fd00862a88020811f15942fe8450811300c4044894a811b22c400f8830811300c4031c931076a018c03fc487077d018e2e48527064621a2026c01f106900ce41f801f11d500c602c803701120134046806300fe015c10480350062024c047803310e5023e0438209011d018e026808d010e08241da803100c6023e24280d6811b01340448019811a0062033c3b50062019a026c08912060224439893d007600c40498057029e0dec4cd85a90b66269c2da82d10b9202cc4e9804d0a2606ac0c1845107fa17ea040c03f00ae0dec4cd85a90a7216d42898a0f0bfe10840c18181026e0202046c3b50062019c4a94089829e0ed41bd808d007600a440083d30b5216cc15e85390b6a0b442438089150e02f4479808b06ea05ec45c408d876a0dec01883d3057a0224422408b941e17fc210879b066a06bc05a8139091a155a044c3d300ae0fc41e180f708e611c41a4408380ae0ed41bd899b0b5214e42da8567141e17fc2108469026e06bc040c9790af2114203fc133116d01f61ba812280f7016401e4077906a0b244194051808a2152024c029076a018a022cae51435010e0218003876201dc01a820907c6074c2ca81870afe22d42258825050a0a541498049000602e404d83cb07d9010e01a83b1154a0234547402181ba008200cc3b5000e20e44668029090e006201bc0370002010c022803f019e0a8c4344045808625a402e88728087238c06788d8806f0004021803d006e10c40c488a50fee001c2e385c50b92089441785ab0b6a149c0284043807a22bc01bc0370266001c4344037808a000402183a1000200dc09982d3000e0e4c4a4835703e209dc519403780f6020c01b895e80f7001c03d4045800201144348077008a01ee1c988de808b001c15b85d4807b00f400088a5112a266c2d98045105d019e24380638bc2154c03182bc808b0b4417a403d808a00f40008067126221a401f83b5004e0fd412f8959149626a406181010a4a23e41d98545025e01ea033c8691262007c033894a807b000403e803d10aa017601f8a4b0186149402e852280fb01f448c8207107501f610388c880f7046c1fa8a4d04aa038203cc3b5016602ac0664047890e2262022c00100f2011c218882f008a225203cc047115d01ce46b88d0807b0b241da899b0b5214e42da8a0f0bfe00f4210879b026a06bc4bc848d0aed01b61da894c80c704142e240478002018c023804310d101a626084c3070d019e09988d880c725a4023c001019e011a028c03b005203344e9804d018e0e0a023c001008e018c028893c80c704cc4714047819e24f40238051807e018c059887305ea0144292852302ae01762d585390b6a2a2402e8aa880c7171c2d5899a80a3111c5164047800e0b244664045804e030c066404380760a8a010c0570ad1000e00180208083121c4f3401d8b5606d200ac48712690006425800100860102000c0011236011400a840111821f7c3ed802700760ed448b899b088e2a240a585a9003a06f40e28539077a17fc5078433083e1792022c0411236005448f88c10fbe1f6c1128411122d010e4468005122d00762e385ab0039005609980408003245c0008041000a2232000c91712360104485801503a600a424280350412089401d80010fc21f6c3ef80431182011421f8a890706052c15685a90a7210ec541404583a606840cf84648087082404183bb029201140f78266802b242c0e98917076a00a400a4041921e))) (q (q (ReplayFast.packedGroup 5 0x7c0c483b506f617142e485390b6a004c293806914c900760018005002e00541da800f003a171c51c83bf0002121400889ff0069007600183b50c1616ac54281b508ee058200bc86900060ed401780050016217a007c025002e003c4b480a90006001400f81890fea1fcc083806b04fe0072007c003004a005c08680030c460d94019800f13b9005e001801710ce0014001802f076a002c42e4017804a21a400180050006016c0138539141e04bc015801700020444017801f076a038c0058942804f000c2d485c5154e101c0594025804e25a4001802d004a089408680338006008c01d801f03120ed431180318a5a14c42da852714c22a844fe804b03560ab405881c90ade15344dc83de805b21a4013c025000a000a012c003004a00b40868026805b252400a8866804f0094001886907260d92012c003076a00bc003800b11ca2332010c02b02320002001c003114a0084012805d105d0086010800310f10086001882f0076009400f818900060ed452580210a4622142da8929028d00960168401003e009c0e9800300020ed4452882f0052009443c8049090a0dd403c81b7005208442ff853b0a7a10cc2d585270b12179c1c18a751542153c2d3402580060092016c003004e00044528003115e20bc0128879044a1f143e08410804f000c44c88a5000e21e4054882e804b1f0c065401f800600b444a8025005a00f4018801f029e08940138032803f00b400f40338006089402f80cb10f1009e013899b0b5214e42da8a0f0116020c06a8080806300b4001882e805b00b40028024805b24c40168001147221a2016c0250062089443481f7007e00b4029837b133208844b9852d038a06f429c85b5002617fc5078421066a02bc2608216806323642f88025804a00c40198003111e000c023806c806700cc0188924806b2a1429889a7036a10fc29685b512220774550403389020092018c03300620094001800710ea02a4415403385920092018c3b5004a00bc005402580c6252a00fc0031149006651c8000802b0ed4011800a802313cc079400f8456227a005c1f30081000e008800b00060164007801100b2048401e400f807a002c21780108017004400a8019001600cc0378001001e233a00cc0110066046c1d88a1b0066016400c800f0079006600580110066046c1fd83b10b76121c1da804d00ee034c46340158762293c019400b80220ec4019811b1436002c02c803d029e0044019811b07f60ec420c83cf006603444a580350b5229da005c03f002200cc08d83fb076a121c2a083bf0422171c2e285ab0a7201c409780e10122002c434899b00a1002e1da803f090e) (ReplayFast.packedGroup 4 0x400689a9126e006c47e4011803a04cc008400d876e111c4cd841b0b52269c29c85c900190046008801d002e007c01080db11810086043807d06ea22e40898a40803f005c00e8011003e008c012802103a600a4027402581b6242a011c99b0043269c2e48acf0001007e043802903fe0184400401d802e0014007401b8236045200cc00310d9005e0018962802b000c4a74011800625ba007c003115100260148009024e2aba004c0290aa5000e0018017003a006c50281f912b2003c00b8003002a006c50281f9003200941da83bf090a008c31183bd012a0004008801f06d2002429185390bfe08440e983c48013003c00b8003002a006c50281f9003200941da83bf090a008c31183bd012a000400881e90076100400f818913fa012c0dd82ad04c208442ff853d0b122a8400484330bd215d2008c0111285006e0018017002a008c01d801f03120ed401840198006005c00e800f076a188c50281f90032148c29385b50b9229841df83dd0726006c000849311b1006e07688d912b2026447c40198006005c50281f90c46007400f80210032006c29588d08037006400f8003002e00743118a05007627f40dd802103d2003c1b481cd0f8e006c01540198006006400b402183f2005401d88cb12862624010402580062814011803b00a6)) (q (ReplayFast.packedGroup 3 0x7417982110c4a002410183ae8027004400980191472002a002c0050029004e0058015002202140098016803b283c2ff8993017e29d2009c029153e14c4293852d0b6a14e40f9803900aa0ee40cc8a0f0f36085410980b500520de400985b503e607ac488838d13b601a404e81c70ed1000600088228037000445640198002247200bc00112a10056000896680230004438400f800225c2006c0011201002e000896c8013000449d400391c2000600b80190002003424383b70052002c1648003126e0024007400d80020894003800c80030054000813300390006000800d80062372000c01700220074001846d0762) (q (ReplayFast.packedGroup 2 0x4cc000c0030002003400a80110762003c005899700ba00241658018801f004c00d80170002002c00a801100ba11b400c4001801e000400c80110016161c00a400d8026006a000c013003600540008017010e015c03e800c8003005400880290072053c0ba800100160ee440085a90b6614e44c382d11322) (ReplayFast.packedGroup 0 0xa8001000e000c002801a8007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17152 : (runProg 6 (evenMask 217) (s17152,get4 s17152 0) p17152).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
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
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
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
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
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
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 23] [58] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 54] [58] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  intro h8 h10 h38 h47 h54 h55 h74 h85 h100 h108 h111 h116 h119 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u36 := (R u100 Z1818 100)
  have u99 := (R u116 (R u108 (R u100 Z1852 100) 108) 116)
  have u98 := (R u116 (R u108 (R u100 Z1858 100) 108) 116)
  have u104 := (R u116 (R u108 (R u100 Z1861 100) 108) 116)
  have u68 := (R u116 (R u108 (R u100 Z1864 100) 108) 116)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u112 := (R u128 (R u111 (R u108 Z2467 108) 111) 128)
  have u52 := (R u116 Z2647 116)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s17152 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z6512,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1126 85),Z2329,Z3811⟩,⟨⟨Z381,(R Z6924 u104 104),Z381,Z381⟩,(R Z1354 u74 74),(R u54 (R Z2778 u38 38) 54),Z4172⟩,⟨⟨(R u10 Z683 10),(R (R (R Z7375 u55 55) u104 104) u119 119),(R u10 Z683 10),(R u10 Z683 10)⟩,Z1530,(R u128 Z3292 128),Z4616⟩,⟨(R u1 Z833 1),(R (R Z1734 u36 36) u38 38),Z3551,(R Z5356 u112 112)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R Z6622 u55 55) u104 104) u119 119),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1188 85),(R Z2381 u112 112),Z3864⟩,⟨⟨(R u10 Z472 10),(R (R Z6992 u98 98) u99 99),(R u10 Z472 10),(R u10 Z472 10)⟩,(R u91 Z1389 91),(R u57 Z2947 57),Z4280⟩,⟨⟨Z712,(R Z7502 u98 98),Z712,Z712⟩,Z1549,Z3341,Z4716⟩,⟨Z932,(R u101 Z1892 101),Z3615,(R Z5966 u68 68)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z6770 u68 68) u99 99),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1228,(R u54 Z2547 54),(R Z3992 u8 8)⟩,⟨⟨Z570,(R (R Z7080 u55 55) u119 119),Z570,Z570⟩,Z1457,(R u57 (R u27 Z3014 27) 57),Z4364⟩,⟨⟨Z755,(R Z7634 u99 99),Z755,Z755⟩,(R u91 Z1586 91),Z3390,(R (R Z4901 u8 8) u124 124)⟩,⟨Z1000,(R (R Z2035 u8 8) u38 38),Z3666,(R (R Z6093 u55 55) u119 119)⟩⟩,⟨⟨⟨(R Z272 u38 38),(R (R Z6829 u68 68) u98 98),(R Z272 u38 38),(R Z272 u38 38)⟩,Z1249,(R u116 (R u100 Z2689 100) 116),Z4072⟩,⟨⟨(R Z666 u69 69),(R (R (R Z7150 u55 55) u104 104) u119 119),(R Z666 u69 69),(R Z666 u69 69)⟩,Z1507,Z3158,Z4484⟩,⟨⟨(R Z798 u8 8),(R (R Z7735 u98 98) u99 99),(R Z798 u8 8),(R Z798 u8 8)⟩,(R Z1632 u64 64),Z3472,(R Z5141 u112 112)⟩,⟨(R u85 (R Z1091 u69 69) 85),(R u111 (R u108 Z2197 108) 111),Z3749,(R (R Z6344 u55 55) u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z6540 u98 98) u104 104),(R u1 Z11 1),(R u1 Z11 1)⟩,Z1133,Z2345,Z3817⟩,⟨⟨(R (R Z401 u68 68) u104 104),(R Z6937 u99 99),(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,(R u27 Z1363 27),(R u128 (R u116 Z2903 116) 128),Z4188⟩,⟨⟨Z687,(R Z7403 u104 104),Z687,Z687⟩,Z1535,(R u128 (R (R Z3311 u112 112) u124 124) 128),(R Z4660 u112 112)⟩,⟨Z883,(R Z1787 u36 36),Z3577,(R Z5370 u124 124)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z6666 u55 55) u119 119),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1206,(R (R u111 Z2431 111) u112 112),Z3874⟩,⟨⟨(R u10 Z480 10),(R (R (R Z7007 u55 55) u99 99) u119 119),(R u10 Z480 10),(R u10 Z480 10)⟩,(R u27 Z1400 27),(R u57 Z2951 57),(R Z4304 u124 124)⟩,⟨⟨(R Z720 u74 74),(R Z7513 u99 99),(R Z720 u74 74),(R Z720 u74 74)⟩,(R u27 Z1558 27),Z3355,(R Z4734 u8 8)⟩,⟨(R u27 Z941 27),(R u101 Z1898 101),Z3632,(R (R Z5989 u68 68) u98 98)⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u99 99),(R (R Z6785 u68 68) u104 104),(R (R Z139 u68 68) u99 99),(R (R Z139 u68 68) u99 99)⟩,Z1233,(R Z2565 u52 52),(R Z4008 u8 8)⟩,⟨⟨(R Z590 u44 44),(R (R Z7093 u55 55) u119 119),(R Z590 u44 44),(R Z590 u44 44)⟩,Z1476,(R u121 (R u91 Z3041 91) 121),Z4408⟩,⟨⟨(R u111 Z768 111),(R Z7646 u98 98),(R u111 Z768 111),(R u111 Z768 111)⟩,(R u91 Z1596 91),Z3417,Z4922⟩,⟨(R Z1011 u52 52),(R u121 Z2093 121),Z3691,(R (R Z6161 u55 55) u119 119)⟩⟩,⟨⟨⟨(R Z296 u69 69),(R (R (R (R Z6846 u55 55) u68 68) u98 98) u119 119),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u57 (R u27 Z1258 27) 57),(R u54 (R u37 Z2706 37) 54),Z4100⟩,⟨⟨Z671,(R (R Z7305 u55 55) u119 119),Z671,Z671⟩,Z1513,(R u128 Z3187 128),(R Z4504 u124 124)⟩,⟨⟨Z808,(R (R (R Z7757 u55 55) u98 98) u119 119),Z808,Z808⟩,Z1646,Z3486,Z5211⟩,⟨Z1095,(R u108 (R u100 Z2258 100) 108),Z3762,(R Z6369 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z6562 u55 55) u98 98) u119 119),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1148,(R Z2354 u38 38),Z3840⟩,⟨⟨Z406,(R Z6949 u98 98),Z406,Z406⟩,(R u91 Z1379 91),(R u121 Z2931 121),Z4220⟩,⟨⟨Z691,(R Z7435 u99 99),Z691,Z691⟩,Z1539,(R u128 (R (R Z3316 u112 112) u124 124) 128),(R Z4684 u124 124)⟩,⟨Z901,(R u37 Z1879 37),Z3595,(R Z5415 u124 124)⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),(R Z6732 u68 68),(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,Z1214,Z2450,Z3881⟩,⟨⟨(R u27 Z522 27),Z7054,(R u27 Z522 27),(R u27 Z522 27)⟩,(R u27 Z1404 27),(R u121 Z2977 121),Z4320⟩,⟨⟨Z726,(R (R (R Z7529 u55 55) u98 98) u119 119),Z726,Z726⟩,(R u27 Z1565 27),Z3375,(R Z4788 u8 8)⟩,⟨(R u91 Z967 91),(R u101 Z1940 101),Z3639,(R (R Z6000 u68 68) u104 104)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R (R Z6796 u68 68) u98 98),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,Z1238,(R (R Z2616 u52 52) u55 55),(R Z4028 u8 8)⟩,⟨⟨Z618,(R Z7118 u98 98),Z618,Z618⟩,Z1496,Z3105,Z4436⟩,⟨⟨Z778,(R (R (R Z7665 u55 55) u104 104) u119 119),Z778,Z778⟩,Z1608,Z3443,Z4955⟩,⟨Z1026,(R u10 Z2126 10),Z3716,(R Z6254 u98 98)⟩⟩,⟨⟨⟨(R Z322 u8 8),(R (R (R (R Z6861 u55 55) u68 68) u104 104) u119 119),(R Z322 u8 8),(R Z322 u8 8)⟩,(R u121 (R u91 Z1284 91) 121),(R u54 Z2754 54),Z4128⟩,⟨⟨Z675,(R Z7334 u99 99),Z675,Z675⟩,Z1520,(R u128 Z3197 128),Z4536⟩,⟨⟨Z817,(R (R (R Z7806 u55 55) u104 104) u119 119),Z817,Z817⟩,(R u128 Z1650 128),Z3510,Z5316⟩,⟨(R u54 Z1110 54),(R u37 Z2285 37),Z3780,(R Z6456 u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z6595 u55 55) u99 99) u119 119),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1177 85),(R Z2377 u112 112),Z3860⟩,⟨⟨(R u65 Z450 65),(R (R Z6980 u55 55) u119 119),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u91 Z1383 91),(R u121 Z2941 121),Z4260⟩,⟨⟨Z705,(R Z7455 u99 99),Z705,Z705⟩,Z1544,Z3322,(R Z4700 u124 124)⟩,⟨Z922,(R (R u37 Z1888 37) u38 38),Z3602,(R Z5457 u112 112)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z6742 u68 68),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1223,(R u57 Z2503 57),(R Z3976 u8 8)⟩,⟨⟨(R u91 Z554 91),(R (R Z7066 u55 55) u119 119),(R u91 Z554 91),(R u91 Z554 91)⟩,(R u91 Z1425 91),(R u121 Z2981 121),Z4348⟩,⟨⟨(R Z747 u47 47),(R Z7540 u104 104),(R Z747 u47 47),(R Z747 u47 47)⟩,(R u27 Z1572 27),Z3382,(R Z4811 u8 8)⟩,⟨Z985,(R u37 Z1971 37),Z3645,(R (R (R Z6023 u55 55) u68 68) u119 119)⟩⟩,⟨⟨⟨Z247,(R (R Z6819 u68 68) u98 98),Z247,Z247⟩,Z1243,(R u116 Z2680 116),(R Z4044 u8 8)⟩,⟨⟨Z640,(R (R (R Z7135 u55 55) u98 98) u119 119),Z640,Z640⟩,Z1503,(R u121 Z3132 121),Z4464⟩,⟨⟨Z787,(R (R (R Z7695 u55 55) u98 98) u119 119),Z787,Z787⟩,(R Z1628 u64 64),Z3465,Z5076⟩,⟨(R Z1036 u68 68),(R u108 Z2155 108),Z3722,(R Z6310 u98 98)⟩⟩,⟨⟨⟨(R Z348 u69 69),(R (R Z6899 u55 55) u119 119),(R Z348 u69 69),(R Z348 u69 69)⟩,Z1307,(R u54 Z2768 54),Z4148⟩,⟨⟨Z679,(R (R (R Z7360 u55 55) u98 98) u119 119),Z679,Z679⟩,Z1526,(R (R Z3233 u55 55) u64 64),(R Z4596 u112 112)⟩,⟨(R Z827 u112 112),(R u37 (R u1 Z1666 1) 37),Z3543,(R Z5349 u124 124)⟩,⟨(R u54 Z1115 54),(R u101 Z2310 101),Z3789,(R (R Z6486 u55 55) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z6526 u55 55) u119 119),(R u1 Z7 1),(R u1 Z7 1)⟩,(R u85 Z1127 85),Z2330,Z3813⟩,⟨⟨Z382,Z6926,Z382,Z382⟩,Z1355,(R u54 (R Z2779 u38 38) 54),Z4176⟩,⟨⟨(R u10 Z684 10),(R (R Z7386 u55 55) u119 119),(R u10 Z684 10),(R u10 Z684 10)⟩,Z1531,(R u128 Z3294 128),Z4636⟩,⟨(R u1 Z840 1),(R (R Z1735 u36 36) u38 38),Z3564,(R Z5360 u124 124)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z6623 u55 55) u104 104) u119 119),(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z1199 u119 119),(R u111 Z2427 111),Z3866⟩,⟨⟨(R u10 Z473 10),(R Z6995 u98 98),(R u10 Z473 10),(R u10 Z473 10)⟩,(R u91 Z1393 91),(R u57 Z2948 57),Z4292⟩,⟨⟨Z713,(R Z7503 u99 99),Z713,Z713⟩,Z1550,Z3351,Z4720⟩,⟨Z933,(R u101 Z1894 101),Z3616,(R Z5970 u68 68)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z6771 u68 68) u104 104),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1229,(R u54 Z2558 54),(R Z3996 u8 8)⟩,⟨⟨(R u10 Z576 10),Z7083,(R u10 Z576 10),(R u10 Z576 10)⟩,(R Z1469 u21 21),(R u57 (R u27 Z3015 27) 57),Z4380⟩,⟨⟨Z758,(R (R Z7641 u55 55) u119 119),Z758,Z758⟩,(R u91 Z1590 91),Z3412,Z4904⟩,⟨Z1001,(R (R (R Z2037 u8 8) u36 36) u38 38),Z3670,(R (R Z6094 u55 55) u119 119)⟩⟩,⟨⟨⟨Z287,(R (R (R Z6837 u55 55) u68 68) u119 119),Z287,Z287⟩,Z1250,(R u116 (R u100 Z2692 100) 116),Z4076⟩,⟨⟨(R Z668 u69 69),(R (R Z7161 u55 55) u119 119),(R Z668 u69 69),(R Z668 u69 69)⟩,Z1510,(R u54 Z3167 54),Z4492⟩,⟨⟨Z804,(R (R (R (R Z7739 u55 55) u98 98) u99 99) u119 119),Z804,Z804⟩,(R u128 Z1641 128),Z3475,Z5144⟩,⟨(R u85 (R Z1092 u69 69) 85),(R u111 (R u108 Z2203 108) 111),Z3756,Z6358⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z6545 u98 98),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1135,Z2348,Z3823⟩,⟨⟨(R (R Z402 u68 68) u104 104),Z6940,(R (R Z402 u68 68) u104 104),(R (R Z402 u68 68) u104 104)⟩,(R u27 Z1371 27),(R u57 Z2923 57),Z4196⟩,⟨⟨(R u10 Z688 10),(R (R Z7409 u55 55) u119 119),(R u10 Z688 10),(R u10 Z688 10)⟩,Z1536,(R u128 (R Z3312 u124 124) 128),(R Z4668 u112 112)⟩,⟨Z894,(R Z1788 u36 36),Z3579,Z5371⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),(R Z6717 u68 68),(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,Z1208,(R (R u111 Z2432 111) u112 112),Z3875⟩,⟨⟨(R u10 Z481 10),(R Z7010 u104 104),(R u10 Z481 10),(R u10 Z481 10)⟩,(R u27 Z1401 27),(R u57 Z2952 57),Z4308⟩,⟨⟨(R Z722 u74 74),(R (R Z7522 u98 98) u99 99),(R Z722 u74 74),(R Z722 u74 74)⟩,(R u27 Z1559 27),Z3359,(R Z4753 u8 8)⟩,⟨(R u27 Z945 27),(R u101 Z1899 101),Z3633,(R (R Z5990 u68 68) u98 98)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R (R (R Z6791 u55 55) u68 68) u119 119),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,Z1234,(R u116 Z2582 116),(R Z4016 u8 8)⟩,⟨⟨(R u108 Z598 108),(R Z7108 u98 98),(R u108 Z598 108),(R u108 Z598 108)⟩,(R u85 Z1481 85),(R (R (R Z3073 u44 44) u52 52) u64 64),Z4416⟩,⟨⟨(R u111 Z770 111),(R (R (R Z7650 u55 55) u98 98) u119 119),(R u111 Z770 111),(R u111 Z770 111)⟩,(R u91 Z1597 91),Z3420,Z4924⟩,⟨(R Z1014 u52 52),(R u121 Z2100 121),Z3692,(R (R Z6162 u55 55) u119 119)⟩⟩,⟨⟨⟨(R Z297 u69 69),(R (R (R Z6848 u68 68) u99 99) u104 104),(R Z297 u69 69),(R Z297 u69 69)⟩,(R u57 (R u27 Z1267 27) 57),(R u54 (R u37 Z2708 37) 54),Z4108⟩,⟨⟨(R u10 Z672 10),(R Z7310 u98 98),(R u10 Z672 10),(R u10 Z672 10)⟩,Z1515,(R u128 Z3188 128),Z4508⟩,⟨⟨Z811,(R (R Z7770 u99 99) u104 104),Z811,Z811⟩,(R u128 Z1647 128),Z3489,Z5264⟩,⟨Z1107,(R u108 (R u100 Z2264 100) 108),Z3763,(R Z6371 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z6564 u55 55) u98 98) u119 119),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1154,(R Z2355 u38 38),Z3854⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z6953,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,(R u91 Z1380 91),(R u121 Z2932 121),Z4236⟩,⟨⟨Z699,Z7438,Z699,Z699⟩,Z1540,Z3317,Z4688⟩,⟨Z904,(R u37 Z1880 37),Z3596,(R Z5416 u124 124)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z6734 u68 68),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1216,(R (R (R Z2458 u44 44) u47 47) u64 64),Z3883⟩,⟨⟨(R u27 Z524 27),Z7056,(R u27 Z524 27),(R u27 Z524 27)⟩,(R u91 Z1421 91),(R u121 Z2978 121),Z4324⟩,⟨⟨Z729,(R (R Z7531 u99 99) u104 104),Z729,Z729⟩,(R u27 Z1566 27),Z3376,(R Z4797 u8 8)⟩,⟨(R u91 Z971 91),Z1958,Z3641,(R Z6006 u68 68)⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R (R Z6798 u68 68) u104 104),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,Z1239,(R (R Z2646 u99 99) u119 119),(R Z4032 u8 8)⟩,⟨⟨Z621,(R Z7119 u99 99),Z621,Z621⟩,Z1500,(R u57 Z3106 57),Z4448⟩,⟨⟨Z780,(R (R Z7676 u55 55) u119 119),Z780,Z780⟩,Z1614,Z3445,Z5060⟩,⟨(R u116 Z1028 116),(R u10 Z2135 10),Z3718,Z6270⟩⟩,⟨⟨⟨(R Z323 u8 8),(R (R (R Z6872 u55 55) u68 68) u119 119),(R Z323 u8 8),(R Z323 u8 8)⟩,(R u121 (R u91 Z1293 91) 121),(R u54 Z2755 54),Z4136⟩,⟨⟨(R u10 Z676 10),(R (R Z7341 u55 55) u119 119),(R u10 Z676 10),(R u10 Z676 10)⟩,Z1521,(R u128 Z3200 128),Z4540⟩,⟨Z820,(R u128 Z1651 128),Z3512,Z5340⟩,⟨(R u54 Z1111 54),(R u37 Z2296 37),Z3784,Z6469⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z6596 u55 55) u99 99) u119 119),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1180,(R Z2378 u112 112),Z3861⟩,⟨⟨(R Z455 u74 74),(R Z6982 u98 98),(R Z455 u74 74),(R Z455 u74 74)⟩,(R u91 Z1384 91),(R u121 Z2943 121),Z4264⟩,⟨⟨Z706,(R (R (R Z7459 u55 55) u99 99) u119 119),Z706,Z706⟩,Z1545,Z3327,Z4704⟩,⟨Z927,(R u101 Z1889 101),Z3603,Z5460⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z6746 u55 55) u68 68) u119 119),(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1224 u8 8),(R u121 Z2525 121),(R Z3980 u8 8)⟩,⟨⟨(R u91 Z557 91),Z7071,(R u91 Z557 91),(R u91 Z557 91)⟩,(R u91 Z1426 91),(R u121 Z2982 121),Z4352⟩,⟨⟨(R Z749 u47 47),(R (R (R Z7544 u55 55) u104 104) u119 119),(R Z749 u47 47),(R Z749 u47 47)⟩,(R u91 Z1580 91),Z3384,(R Z4824 u8 8)⟩,⟨Z989,(R u111 (R u101 Z1999 101) 111),Z3651,Z6042⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),(R (R Z6820 u68 68) u99 99),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,Z1244,(R u116 (R u100 Z2683 100) 116),(R Z4048 u8 8)⟩,⟨⟨Z642,(R (R Z7137 u99 99) u104 104),Z642,Z642⟩,Z1504,(R u121 Z3138 121),Z4468⟩,⟨⟨Z790,(R (R (R Z7703 u55 55) u99 99) u119 119),Z790,Z790⟩,(R Z1629 u64 64),Z3467,Z5077⟩,⟨(R u85 Z1070 85),(R (R Z2168 u74 74) u98 98),Z3742,(R (R Z6341 u55 55) u119 119)⟩⟩,⟨⟨⟨(R Z349 u69 69),Z6917,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u10 Z1324 10),(R u54 Z2771 54),Z4156⟩,⟨⟨Z680,(R (R Z7362 u99 99) u104 104),Z680,Z680⟩,Z1527,(R (R (R Z3236 u47 47) u55 55) u64 64),Z4600⟩,⟨(R Z828 u112 112),(R u37 (R u1 Z1672 1) 37),Z3546,Z5350⟩,⟨(R u85 Z1122 85),(R u101 Z2311 101),Z3791,(R (R Z6488 u55 55) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z6534 u98 98) u99 99),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1129 85),Z2341,Z3814⟩,⟨⟨Z387,(R (R Z6930 u55 55) u119 119),Z387,Z387⟩,(R Z1356 u74 74),Z2859,(R Z4180 u124 124)⟩,⟨⟨Z685,Z7400,Z685,Z685⟩,Z1532,(R u128 Z3299 128),(R Z4652 u112 112)⟩,⟨(R Z852 u21 21),(R Z1737 u38 38),Z3572,Z5361⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),(R (R (R Z6624 u55 55) u104 104) u119 119),(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,Z1201,(R (R u111 Z2429 111) u112 112),Z3868⟩,⟨⟨(R u10 Z475 10),(R (R (R Z6999 u55 55) u98 98) u119 119),(R u10 Z475 10),(R u10 Z475 10)⟩,(R u27 Z1395 27),(R u57 Z2949 57),Z4296⟩,⟨⟨Z717,(R (R Z7510 u55 55) u119 119),Z717,Z717⟩,Z1553,Z3352,(R Z4724 u124 124)⟩,⟨Z934,(R u101 Z1895 101),Z3619,(R Z5974 u68 68)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z6777 u55 55) u68 68) u119 119),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1230,(R u54 Z2559 54),(R Z4000 u8 8)⟩,⟨⟨(R u10 Z579 10),Z7084,(R u10 Z579 10),(R u10 Z579 10)⟩,Z1470,(R u121 (R u91 Z3038 91) 121),Z4400⟩,⟨⟨(R u111 Z759 111),(R (R Z7643 u98 98) u99 99),(R u111 Z759 111),(R u111 Z759 111)⟩,(R u91 Z1591 91),Z3413,Z4905⟩,⟨Z1003,(R u57 Z2067 57),Z3689,(R (R Z6095 u55 55) u119 119)⟩⟩,⟨⟨⟨(R Z294 u69 69),(R (R (R Z6839 u68 68) u98 98) u99 99),(R Z294 u69 69),(R Z294 u69 69)⟩,Z1251,(R (R u116 Z2695 116) u124 124),Z4088⟩,⟨⟨(R Z669 u69 69),Z7296,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1511,(R u54 Z3178 54),Z4496⟩,⟨⟨Z805,(R (R Z7742 u98 98) u104 104),Z805,Z805⟩,(R u128 Z1642 128),Z3479,Z5195⟩,⟨(R u85 (R Z1093 u69 69) 85),(R u108 (R u100 Z2251 100) 108),Z3758,(R Z6362 u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z6546 u98 98),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1138,(R Z2351 u38 38),Z3830⟩,⟨⟨(R (R Z404 u68 68) u104 104),(R (R Z6944 u55 55) u119 119),(R (R Z404 u68 68) u104 104),(R (R Z404 u68 68) u104 104)⟩,(R u27 Z1377 27),(R u57 Z2926 57),Z4204⟩,⟨⟨(R u10 Z689 10),(R Z7424 u98 98),(R u10 Z689 10),(R u10 Z689 10)⟩,Z1537,(R u128 (R (R Z3313 u112 112) u124 124) 128),Z4676⟩,⟨Z896,(R Z1789 u36 36),Z3589,Z5372⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z6721 u68 68) u98 98),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1210,(R (R u111 Z2433 111) u112 112),Z3879⟩,⟨⟨(R u10 Z484 10),(R (R (R Z7014 u55 55) u104 104) u119 119),(R u10 Z484 10),(R u10 Z484 10)⟩,(R u27 Z1402 27),(R u57 Z2953 57),Z4312⟩,⟨⟨(R Z723 u74 74),(R (R Z7523 u98 98) u104 104),(R Z723 u74 74),(R Z723 u74 74)⟩,(R u27 Z1560 27),Z3372,(R Z4786 u8 8)⟩,⟨(R u27 Z951 27),(R u101 Z1901 101),Z3635,(R (R Z5994 u68 68) u99 99)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R Z6794 u68 68),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,Z1235,(R (R Z2592 u98 98) u118 118),(R Z4020 u8 8)⟩,⟨⟨(R u108 Z610 108),Z7112,(R u108 Z610 108),(R u108 Z610 108)⟩,(R u85 Z1482 85),(R (R Z3076 u44 44) u52 52),Z4424⟩,⟨⟨Z771,(R Z7654 u99 99),Z771,Z771⟩,Z1603,Z3437,Z4925⟩,⟨Z1016,(R u121 Z2106 121),Z3694,Z6245⟩⟩,⟨⟨⟨(R Z298 u69 69),(R (R (R (R Z6854 u55 55) u68 68) u99 99) u119 119),(R Z298 u69 69),(R Z298 u69 69)⟩,(R u57 (R u27 Z1269 27) 57),(R u101 (R u85 Z2745 85) 101),(R Z4112 u124 124)⟩,⟨⟨Z673,(R Z7312 u104 104),Z673,Z673⟩,Z1518,Z3194,Z4520⟩,⟨⟨Z814,(R (R (R (R Z7774 u55 55) u99 99) u104 104) u119 119),Z814,Z814⟩,(R u128 Z1648 128),Z3495,Z5314⟩,⟨(R u54 Z1108 54),(R (R (R u108 Z2272 108) u112 112) u124 124),Z3764,(R (R Z6394 u55 55) u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z6593 u55 55) u99 99) u119 119),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1156,Z2374,Z3858⟩,⟨⟨(R u1 Z417 1),(R (R Z6957 u55 55) u119 119),(R u1 Z417 1),(R u1 Z417 1)⟩,(R u91 Z1381 91),(R u121 Z2934 121),Z4240⟩,⟨⟨Z700,(R (R Z7442 u55 55) u119 119),Z700,Z700⟩,Z1541,Z3319,Z4692⟩,⟨Z906,(R u37 Z1881 37),Z3599,Z5417⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z6738 u68 68) u98 98),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1219,(R (R (R Z2460 u44 44) u47 47) u64 64),Z3884⟩,⟨⟨(R u27 Z531 27),(R Z7059 u99 99),(R u27 Z531 27),(R u27 Z531 27)⟩,(R u91 Z1422 91),(R u121 Z2979 121),Z4328⟩,⟨⟨Z732,(R Z7533 u99 99),Z732,Z732⟩,(R u27 Z1570 27),Z3378,(R Z4800 u8 8)⟩,⟨(R u91 Z977 91),(R u37 Z1959 37),Z3642,(R (R (R Z6021 u55 55) u68 68) u119 119)⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R (R (R Z6804 u55 55) u68 68) u119 119),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,Z1240,(R u116 (R u100 Z2676 100) 116),(R Z4036 u8 8)⟩,⟨⟨Z631,(R (R Z7126 u55 55) u119 119),Z631,Z631⟩,Z1501,(R u57 Z3112 57),Z4456⟩,⟨⟨Z781,(R (R Z7688 u98 98) u99 99),Z781,Z781⟩,Z1617,Z3446,Z5062⟩,⟨(R u116 Z1030 116),(R u10 Z2137 10),Z3719,(R (R Z6285 u55 55) u119 119)⟩⟩,⟨⟨⟨Z332,Z6887,Z332,Z332⟩,(R u121 (R u91 Z1295 91) 121),(R u54 Z2764 54),Z4140⟩,⟨⟨(R u10 Z677 10),(R Z7344 u99 99),(R u10 Z677 10),(R u10 Z677 10)⟩,Z1524,Z3203,(R Z4544 u124 124)⟩,⟨(R Z825 u112 112),(R u128 Z1652 128),Z3514,Z5341⟩,⟨(R u54 Z1113 54),(R u111 (R u101 Z2304 101) 111),Z3786,Z6471⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z6608 u104 104),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1182,(R Z2379 u112 112),Z3862⟩,⟨⟨(R u10 Z463 10),Z6986,(R u10 Z463 10),(R u10 Z463 10)⟩,(R u91 Z1385 91),(R u121 Z2945 121),Z4268⟩,⟨⟨Z707,(R (R (R Z7466 u55 55) u104 104) u119 119),Z707,Z707⟩,Z1546,Z3337,Z4708⟩,⟨Z930,(R u101 Z1890 101),Z3613,(R Z5734 u112 112)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z6767 u68 68),(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z1225 u8 8),(R u121 Z2529 121),(R Z3984 u8 8)⟩,⟨⟨Z565,(R Z7073 u99 99),Z565,Z565⟩,(R u91 Z1428 91),(R u57 (R u27 Z3003 27) 57),Z4356⟩,⟨⟨Z752,(R (R Z7555 u55 55) u119 119),Z752,Z752⟩,(R u91 Z1584 91),Z3385,(R Z4827 u8 8)⟩,⟨Z992,(R (R (R Z2033 u8 8) u36 36) u38 38),Z3661,(R Z6062 u98 98)⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),(R Z6823 u68 68),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,Z1247,(R u116 (R u100 Z2685 100) 116),Z4052⟩,⟨⟨Z643,(R (R (R Z7143 u55 55) u99 99) u119 119),Z643,Z643⟩,Z1505,(R u121 Z3144 121),Z4472⟩,⟨⟨Z793,(R (R (R Z7710 u55 55) u104 104) u119 119),Z793,Z793⟩,(R Z1630 u64 64),Z3469,(R Z5085 u124 124)⟩,⟨(R u85 Z1072 85),Z2170,Z3743,(R (R Z6342 u55 55) u119 119)⟩⟩,⟨⟨⟨(R Z350 u69 69),Z6921,(R Z350 u69 69),(R Z350 u69 69)⟩,Z1329,(R u54 (R Z2776 u38 38) 54),(R Z4164 u112 112)⟩,⟨⟨Z681,(R (R (R Z7368 u55 55) u99 99) u119 119),Z681,Z681⟩,Z1528,(R u128 (R u111 Z3240 111) 128),Z4608⟩,⟨(R Z829 u112 112),(R u101 (R u65 Z1703 65) 101),Z3547,Z5351⟩,⟨(R u85 Z1123 85),(R u111 (R u101 Z2317 101) 111),Z3792,(R Z6494 u98 98)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z6538 u98 98) u104 104),(R u1 Z10 1),(R u1 Z10 1)⟩,Z1132,Z2342,Z3816⟩,⟨⟨Z393,Z6935,Z393,Z393⟩,(R Z1358 u74 74),(R u54 Z2875 54),Z4184⟩,⟨⟨Z686,(R Z7401 u98 98),Z686,Z686⟩,Z1533,(R u128 Z3305 128),(R Z4656 u112 112)⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z1786 u36 36),Z3575,Z5362⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z6665 u55 55) u119 119),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1202,(R (R u111 Z2430 111) u112 112),Z3873⟩,⟨⟨(R u10 Z478 10),(R Z7003 u99 99),(R u10 Z478 10),(R u10 Z478 10)⟩,(R u27 Z1398 27),(R u57 Z2950 57),Z4300⟩,⟨⟨(R Z718 u74 74),(R Z7512 u98 98),(R Z718 u74 74),(R Z718 u74 74)⟩,(R u27 Z1554 27),Z3353,(R Z4728 u124 124)⟩,⟨Z935,(R u101 Z1896 101),Z3620,(R Z5986 u68 68)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z6783 u68 68) u98 98),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1232,(R u54 Z2560 54),(R Z4004 u8 8)⟩,⟨⟨Z582,(R Z7085 u98 98),Z582,Z582⟩,(R Z1472 u21 21),(R u121 (R u91 Z3040 91) 121),Z4404⟩,⟨⟨(R u111 Z765 111),(R (R Z7644 u98 98) u104 104),(R u111 Z765 111),(R u111 Z765 111)⟩,(R u91 Z1592 91),Z3415,Z4910⟩,⟨Z1006,(R u57 Z2070 57),Z3690,(R Z6132 u98 98)⟩⟩,⟨⟨⟨(R Z295 u69 69),(R (R Z6842 u68 68) u98 98),(R Z295 u69 69),(R Z295 u69 69)⟩,Z1253,Z2700,(R Z4096 u112 112)⟩,⟨⟨(R Z670 u69 69),Z7301,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1512,(R Z3181 u64 64),Z4500⟩,⟨⟨Z806,(R (R (R (R Z7746 u55 55) u98 98) u104 104) u119 119),Z806,Z806⟩,(R u128 Z1645 128),Z3483,Z5209⟩,⟨(R u85 (R Z1094 u69 69) 85),(R u108 Z2253 108),Z3760,(R Z6364 u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z6561 u55 55) u98 98) u119 119),(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1147 u118 118),(R Z2353 u38 38),Z3835⟩,⟨⟨(R (R Z405 u68 68) u104 104),Z6947,(R (R Z405 u68 68) u104 104),(R (R Z405 u68 68) u104 104)⟩,(R u91 Z1378 91),(R u57 Z2929 57),Z4208⟩,⟨⟨(R u10 Z690 10),(R (R Z7432 u55 55) u119 119),(R u10 Z690 10),(R u10 Z690 10)⟩,Z1538,(R u128 (R (R Z3315 u112 112) u124 124) 128),Z4680⟩,⟨Z898,(R u37 Z1878 37),Z3593,(R (R Z5400 u112 112) u124 124)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z6729 u55 55) u68 68) u119 119),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1212,(R u111 Z2434 111),Z3880⟩,⟨⟨(R u27 Z518 27),(R (R Z7025 u55 55) u119 119),(R u27 Z518 27),(R u27 Z518 27)⟩,(R u27 Z1403 27),(R u57 Z2954 57),Z4316⟩,⟨⟨Z724,(R Z7525 u98 98),Z724,Z724⟩,(R u27 Z1564 27),Z3373,(R Z4787 u8 8)⟩,⟨(R u27 Z954 27),(R u101 (R Z1904 u69 69) 101),Z3637,(R (R Z5998 u68 68) u104 104)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),(R Z6795 u68 68),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,Z1237,Z2594,(R (R Z4024 u8 8) u112 112)⟩,⟨⟨(R (R Z612 u68 68) u74 74),(R (R Z7116 u55 55) u119 119),(R (R Z612 u68 68) u74 74),(R (R Z612 u68 68) u74 74)⟩,(R u85 Z1493 85),(R (R (R Z3077 u44 44) u52 52) u64 64),Z4428⟩,⟨⟨Z777,(R (R (R Z7658 u55 55) u99 99) u119 119),Z777,Z777⟩,Z1606,Z3441,Z4937⟩,⟨(R u116 Z1019 116),Z2117,Z3696,Z6247⟩⟩,⟨⟨⟨Z300,(R (R Z6857 u68 68) u104 104),Z300,Z300⟩,(R u57 (R u27 Z1270 27) 57),(R u101 (R u85 Z2746 85) 101),Z4116⟩,⟨⟨Z674,(R Z7333 u98 98),Z674,Z674⟩,Z1519,(R u128 Z3196 128),Z4532⟩,⟨⟨Z815,(R (R (R Z7785 u55 55) u99 99) u119 119),Z815,Z815⟩,Z1649,Z3508,Z5315⟩,⟨Z1109,Z2276,Z3776,(R Z6454 u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z6594 u55 55) u99 99) u119 119),(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z1170 u21 21) u55 55),(R Z2376 u112 112),Z3859⟩,⟨⟨(R u65 Z443 65),(R Z6972 u98 98),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u91 Z1382 91),(R u121 Z2939 121),Z4256⟩,⟨⟨Z701,(R (R (R Z7451 u55 55) u98 98) u119 119),Z701,Z701⟩,Z1543,Z3321,Z4696⟩,⟨Z920,(R u37 Z1885 37),Z3601,Z5437⟩⟩,⟨⟨⟨Z88,(R (R Z6740 u68 68) u104 104),Z88,Z88⟩,(R Z1222 u8 8),(R u57 Z2490 57),Z3886⟩,⟨⟨(R u91 Z544 91),Z7062,(R u91 Z544 91),(R u91 Z544 91)⟩,(R u91 Z1423 91),(R u121 Z2980 121),Z4336⟩,⟨⟨Z738,(R (R (R Z7537 u55 55) u99 99) u119 119),Z738,Z738⟩,(R u27 Z1571 27),Z3380,(R Z4802 u8 8)⟩,⟨(R u91 Z980 91),(R u37 Z1962 37),Z3644,(R (R (R Z6022 u55 55) u68 68) u119 119)⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R Z6818 u68 68),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,Z1241,(R u116 (R u100 Z2679 100) 116),(R (R Z4040 u8 8) u124 124)⟩,⟨⟨Z639,(R (R Z7128 u98 98) u99 99),Z639,Z639⟩,Z1502,(R u57 Z3118 57),(R Z4460 u124 124)⟩,⟨⟨Z784,(R Z7691 u98 98),Z784,Z784⟩,Z1620,Z3463,Z5075⟩,⟨(R u116 Z1033 116),(R u108 Z2144 108),Z3721,(R (R Z6286 u55 55) u119 119)⟩⟩,⟨⟨⟨Z334,Z6895,Z334,Z334⟩,(R u121 (R u91 Z1296 91) 121),(R u54 Z2766 54),Z4144⟩,⟨⟨(R u10 Z678 10),Z7347,(R u10 Z678 10),(R u10 Z678 10)⟩,Z1525,(R Z3209 u118 118),Z4548⟩,⟨(R Z826 u112 112),Z1653,Z3539,(R Z5345 u112 112)⟩,⟨(R u54 Z1114 54),(R u101 Z2307 101),Z3787,(R (R Z6485 u55 55) u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R (R Z6621 u55 55) u104 104) u119 119),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u85 Z1186 85),Z2380,Z3863⟩,⟨⟨(R u10 Z471 10),(R (R Z6990 u55 55) u119 119),(R u10 Z471 10),(R u10 Z471 10)⟩,(R u91 Z1387 91),Z2946,Z4272⟩,⟨⟨Z711,(R (R Z7477 u55 55) u119 119),Z711,Z711⟩,Z1547,Z3339,(R Z4712 u124 124)⟩,⟨Z931,(R u101 Z1891 101),Z3614,(R Z5954 u68 68)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z6769 u68 68) u98 98),(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z1227 u8 8),Z2541,(R Z3988 u8 8)⟩,⟨⟨(R u10 Z567 10),(R Z7074 u104 104),(R u10 Z567 10),(R u10 Z567 10)⟩,Z1447,(R u57 (R u27 Z3012 27) 57),(R Z4360 u124 124)⟩,⟨⟨(R u111 Z754 111),(R Z7633 u98 98),(R u111 Z754 111),(R u111 Z754 111)⟩,(R u91 Z1585 91),Z3386,(R Z4853 u8 8)⟩,⟨Z995,(R (R (R Z2034 u8 8) u36 36) u38 38),Z3663,(R Z6066 u99 99)⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),(R (R (R Z6827 u55 55) u68 68) u119 119),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,Z1248,(R u116 Z2686 116),Z4064⟩,⟨⟨Z647,(R Z7146 u104 104),Z647,Z647⟩,Z1506,Z3155,Z4480⟩,⟨⟨Z796,(R (R Z7721 u55 55) u119 119),Z796,Z796⟩,(R Z1631 u64 64),Z3470,Z5086⟩,⟨(R u85 (R Z1089 u69 69) 85),(R (R Z2193 u44 44) u47 47),Z3746,(R (R Z6343 u55 55) u119 119)⟩⟩,⟨⟨⟨(R Z352 u69 69),(R Z6922 u98 98),(R Z352 u69 69),(R Z352 u69 69)⟩,Z1348,(R u54 (R Z2777 u38 38) 54),Z4168⟩,⟨⟨(R u10 Z682 10),(R Z7371 u104 104),(R u10 Z682 10),(R u10 Z682 10)⟩,Z1529,(R u128 (R u111 Z3247 111) 128),(R Z4612 u124 124)⟩,⟨Z830,(R u101 (R u65 Z1704 65) 101),Z3550,Z5352⟩,⟨(R u85 Z1124 85),(R u101 Z2322 101),Z3810,Z6510⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17152 ok17152)
