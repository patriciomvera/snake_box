import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
private def s15246 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 11812208654) (lf 57349) (lf 57349)) (lf 12752117926) (lf 16712114357) (lf 6862999535715749363752)) (node (node (lf 1206988891270258692) (lf 846773497975242788) (lf 1206988891270258692) (lf 1206988891270258692)) (lf 35738222026805) (lf 3326221) (lf 12013060110)) (node (lf 102265185853586) (lf 5839167571) (lf 3375433) (lf 630578723212591112)) (node (lf 88255274414894044227608580) (lf 15369543845) (lf 1144000076923781148) (lf 8707529812508821061644))) (node (node (node (lf 1089541) (lf 129749620604942) (lf 1089541) (lf 1089541)) (lf 1482931) (lf 1693419988264583224) (lf 9298023803242437673012)) (node (node (lf 11879456905) (lf 1062939679261245476) (lf 11879456905) (lf 11879456905)) (lf 139100905906333) (lf 3490073) (lf 1062930883168067604)) (node (lf 1946329101) (lf 52232641470535) (lf 3211615) (lf 8707529810309797806088)) (node (lf 1384489) (lf 7449976939) (lf 125353990062152) (lf 846753703142064140))) (node (node (node (lf 11074117765) (lf 96766956404756) (lf 11074117765) (lf 11074117765)) (lf 1564857) (lf 139105067180221) (lf 98415418064904)) (node (node (lf 6641530511650192507012) (lf 11812061254) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1581121) (lf 3408169) (lf 12013928558)) (node (lf 4228112399) (lf 1567305452923551772) (lf 3285391) (lf 846751501434454024)) (node (lf 1342130966160048162) (lf 16913375460) (lf 783709902878392344) (lf 738671705165299726))) (node (node (node (lf 40134925950983) (lf 1062930884510711828) (lf 40134925950983) (lf 40134925950983)) (lf 8120705081) (lf 3227907) (lf 1062947927746248716)) (node (node (lf 1677910037) (lf 1062952873535307836) (lf 1677910037) (lf 1677910037)) (lf 11953940559313576148996) (lf 3522871) (lf 12013535302)) (node (lf 303139) (lf 7181475939) (lf 3539321) (lf 74775381393416)) (node (lf 103915728511117) (lf 2007267) (lf 864776895194464284) (lf 84669777526798)))) (node (node (node (node (lf 286727) (lf 1062952873400696846) (lf 286727) (lf 286727)) (lf 106114751766697) (lf 16443547829) (lf 783720897994670124)) (node (node (lf 85771571798148) (lf 96768030146596) (lf 85771571798148) (lf 85771571798148)) (lf 68723839311925) (lf 3260687) (lf 129754385448974)) (node (lf 4093878299) (lf 1744981) (lf 3293515) (lf 96766150164488)) (node (lf 8412526040113757855906) (lf 9003074083391570215076) (lf 1134993977180651550) (lf 693631314737446924))) (node (node (node (lf 4630585349) (lf 129750962896910) (lf 4630585349) (lf 4630585349)) (lf 1482805) (lf 8389615723) (lf 1135012667535720512)) (node (node (lf 82814444134824463330082835) (lf 1062939680603734052) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 4228341807) (lf 3293467) (lf 81371847311380)) (node (lf 103914386186389) (lf 135254360342678) (lf 3514795) (lf 7231817306008113594376)) (node (lf 1333096278779019272) (lf 876643) (lf 1135023663994601556) (lf 8707745985290935238668))) (node (node (node (lf 13221798021) (lf 846758102396534804) (lf 13221798021) (lf 13221798021)) (lf 1466535) (lf 139105000063164) (lf 98415418392584)) (node (node (lf 1237015) (lf 11812208734) (lf 1237015) (lf 1237015)) (lf 106115691421873) (lf 3195179) (lf 1062952873400696883)) (node (lf 10671571094) (lf 69825498701911) (lf 3482023) (lf 846751505326768136)) (node (lf 4094009381) (lf 62129856929895) (lf 9298023787849274884120) (lf 81368558239758))) (node (node (node (lf 9740205152082650513412) (lf 846773497304154138) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 12416622761) (lf 3514795) (lf 98415686975500)) (node (node (lf 10268893321) (lf 1062957271447486532) (lf 10268893321) (lf 10268893321)) (lf 15302434948) (lf 3309885) (lf 12013387870)) (node (lf 1017911383462019235) (lf 59930162520133) (lf 3383707) (lf 693631310173945868)) (node (lf 130304812884133) (lf 2056419) (lf 85769423749148) (lf 882795691481792526)))) (node (node (node (node (lf 9518817198302440767492) (lf 107758448312334) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 797232803100295312) (lf 1040503) (lf 864786790799114286)) (node (node (lf 1215997190170861574) (lf 8707709969688055742500) (lf 1215997190170861574) (lf 1215997190170861574)) (lf 103916399665325) (lf 3178773) (lf 12013535246)) (node (lf 4093878299) (lf 7852433429) (lf 3490135) (lf 1062924286097997832)) (node (lf 8412526040113757855876) (lf 135255434215590) (lf 94567664255020) (lf 882802293383659532))) (node (node (node (lf 2483200005) (lf 738671709057744916) (lf 2483200005) (lf 2483200005)) (lf 134702322458773) (lf 17114816699) (lf 1144052852273938544)) (node (node (lf 46730922074131) (lf 1062952877964492860) (lf 46730922074131) (lf 46730922074131)) (lf 12953575599) (lf 3277089) (lf 98417297309732)) (node (lf 103364630364308) (lf 16711950489) (lf 3424615) (lf 738665111987978248)) (node (lf 101716705222821) (lf 68726792478765) (lf 138548129792112) (lf 1062926485121712140))) (node (node (node (lf 1543626759) (lf 882786899415564308) (lf 1543626759) (lf 1543626759)) (lf 1368215) (lf 115457138711704186634747966) (lf 806225706555179020)) (node (node (lf 5838725143) (lf 882808887366418492) (lf 5838725143) (lf 5838725143)) (lf 106115490054320) (lf 3326251) (lf 103361475477555)) (node (lf 2080612377) (lf 12913153249393756520478) (lf 3424627) (lf 882780301137838088)) (node (lf 7315365933) (lf 69826438324327) (lf 9371657643955939688476) (lf 81372450553870))) (node (node (node (lf 756683911430455428) (lf 846761398649716762) (lf 756683911430455428) (lf 756683911430455428)) (lf 1531963) (lf 3211529) (lf 90163376324622)) (node (node (lf 828746454143238280) (lf 129749620604998) (lf 828746454143238280) (lf 828746454143238280)) (lf 12027736542807803314182) (lf 3178821) (lf 8590835763)) (node (lf 29140078370853) (lf 64328208785445) (lf 864774701003046936) (lf 882782497342078988)) (node (lf 1062952877763625100) (lf 1728691) (lf 9371909845535072895004) (lf 90167335747598)))) (node (node (node (node (lf 1204359) (lf 6308806670) (lf 1204359) (lf 1204359)) (lf 434227) (lf 2089207) (lf 1035923578652524590)) (node (node (lf 1215997190170861574) (lf 882795693226885156) (lf 1215997190170861574) (lf 1215997190170861574)) (lf 139101174472861) (lf 3293461) (lf 846775146168942612)) (node (lf 4093878285) (lf 14295802005) (lf 3277149) (lf 6051198663690790535176)) (node (lf 11745435815) (lf 16644882660) (lf 98965710766132) (lf 96766419386380))) (node (node (node (lf 10000343173) (lf 846773496901500948) (lf 10000343173) (lf 10000343173)) (lf 9002839869819446395028) (lf 8658067565) (lf 806229004821676040)) (node (node (lf 83418980840616371454885892) (lf 107763951452228) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 12819325087) (lf 3227941) (lf 103365904662579)) (node (lf 2080595983) (lf 1007707) (lf 3244397) (lf 96766150623240)) (node (lf 11342749833) (lf 13429788193594314407980) (lf 7822122132363240767512) (lf 76973196689420))) (node (node (node (lf 10134560903) (lf 1062930883168419860) (lf 10134560903) (lf 10134560903)) (lf 3825639465) (lf 70927023808625) (lf 846775145632071692)) (node (node (lf 14429642899) (lf 103362683519036) (lf 14429642899) (lf 14429642899)) (lf 811075) (lf 3359031) (lf 12013256774)) (node (lf 10625756967207314882584) (lf 794719) (lf 3375481) (lf 74774173237256)) (node (lf 59926403915789) (lf 202318730371182) (lf 783712101901647900) (lf 882790193923571726))) (node (node (node (lf 1155085) (lf 84669778083866) (lf 1155085) (lf 1155085)) (lf 138001394393243) (lf 3195149) (lf 12013928462)) (node (node (lf 10404369013426501156891) (lf 129750962913388) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 876635) (lf 3293509) (lf 7231754255613330292744)) (node (lf 88253503491431971867082756) (lf 16443613413) (lf 85771571232796) (lf 76973196034060)) (node (lf 11142328850567594819598) (lf 8389566565) (lf 783713204097630238) (lf 11811733518))))) (node (node (node (node (node (lf 155653) (lf 882808885621522446) (lf 155653) (lf 155653)) (lf 97318524526761) (lf 16980549861) (lf 9297969753449839362088)) (node (node (lf 95118293082253) (lf 96768029671460) (lf 95118293082253) (lf 95118293082253)) (lf 68723839311931) (lf 3162383) (lf 12013256718)) (node (lf 1286173) (lf 5704933395) (lf 3162443) (lf 666607512983814152)) (node (lf 99517413499043) (lf 134706081079493) (lf 86871082860574) (lf 666609718046916620))) (node (node (node (lf 872488965) (lf 7382745102) (lf 872488965) (lf 872488965)) (lf 1532083) (lf 2040053) (lf 1008905279020531764)) (node (node (lf 1204243) (lf 1062939679261442084) (lf 1204243) (lf 1204243)) (lf 4362592315) (lf 3162395) (lf 1062947928283119636)) (node (lf 4093878293) (lf 52232641372183) (lf 3277151) (lf 666607519023661064)) (node (lf 22542605918217) (lf 8255283307) (lf 9664593992) (lf 846753704350023692))) (node (node (node (lf 13221601413) (lf 846758098504220692) (lf 13221601413) (lf 13221601413)) (lf 1515687) (lf 139105000128748) (lf 98415418261512)) (node (node (lf 7822122132367603810436) (lf 11812208710) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 4362575929) (lf 3457321) (lf 11812135022)) (node (lf 6375596047) (lf 1567320846489042972) (lf 3408241) (lf 846751503045066760)) (node (lf 1342130966965370924) (lf 138554371768492) (lf 9297969744653746339864) (lf 96766955520014))) (node (node (node (lf 40134926082057) (lf 81372451291156) (lf 40134926082057) (lf 40134926082057)) (lf 3825541145) (lf 3252619) (lf 76973196337164)) (node (node (lf 1677910025) (lf 1062952874743267388) (lf 1677910025) (lf 1677910025)) (lf 11953940565910645915652) (lf 3359035) (lf 8590909510)) (node (lf 319523) (lf 15504023779) (lf 3187075) (lf 1062924286232985608)) (node (lf 130304812916909) (lf 2007251) (lf 7822284264148849655836) (lf 84670985486350)))) (node (node (node (node (lf 548871) (lf 103361475477518) (lf 548871) (lf 548871)) (lf 97318390276241) (lf 16443416757) (lf 1008900880974020652)) (node (node (lf 94567664820356) (lf 7231970443788607258660) (lf 94567664820356) (lf 94567664820356)) (lf 95509714830349899919622172) (lf 3326223) (lf 129750358917134)) (node (lf 237595) (lf 5704933445) (lf 3342667) (lf 846751500762988552)) (node (lf 8412490009117514285188) (lf 1892455) (lf 92368640999464) (lf 693631315811188748))) (node (node (node (lf 1409392645) (lf 8590835726) (lf 1409392645) (lf 1409392645)) (lf 33538661720085) (lf 8389615675) (lf 1135012667536048192)) (node (node (lf 10403094675) (lf 882808892869345340) (lf 10403094675) (lf 10403094675)) (lf 4228243487) (lf 3326235) (lf 846775146571595802)) (node (lf 103914386186381) (lf 16711950551) (lf 3391845) (lf 693629115714191368)) (node (lf 1333096278779002888) (lf 1007723) (lf 1135024763506229334) (lf 882782500161093644))) (node (node (node (lf 1105927) (lf 882786897133862932) (lf 1105927) (lf 1105927)) (lf 1466519) (lf 1139548161054703804) (lf 98415418540040)) (node (node (lf 1677910035) (lf 129754184138860) (lf 1677910035) (lf 1677910035)) (lf 106115557171377) (lf 3244331) (lf 1062952878165819452)) (node (lf 104464276209814) (lf 53332690001951) (lf 3539313) (lf 882780298453483528)) (node (lf 3020201997) (lf 69826572574823) (lf 954846691403137048) (lf 81370168852494))) (node (node (node (lf 9740205152083657170950) (lf 96767358779418) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 12416622745) (lf 3547567) (lf 98416222961678)) (node (node (lf 101715094446217) (lf 107759522267204) (lf 101715094446217) (lf 101715094446217)) (lf 125358554259588) (lf 3350935) (lf 16576790622)) (node (lf 1351717) (lf 55531981545509) (lf 3441023) (lf 738667307118739468)) (node (lf 130303739076749) (lf 2056403) (lf 1134992876326420508) (lf 90164651393038)))) (node (node (node (node (lf 1106053) (lf 1062957271447273486) (lf 1106053) (lf 1106053)) (lf 864788446912544912) (lf 974951) (lf 7822284274044454305838)) (node (node (lf 148436083138566) (lf 846766897281597476) (lf 148436083138566) (lf 148436083138566)) (lf 106115557138589) (lf 3195157) (lf 8590909454)) (node (lf 1946329101) (lf 12544308434414017740820) (lf 3178845) (lf 74774172778504)) (node (lf 3154452519) (lf 16711999717) (lf 1135001673762045996) (lf 96766419058700))) (node (node (node (lf 4630683653) (lf 8707601874500905631764) (lf 4630683653) (lf 4630683653)) (lf 6936804533563976614036) (lf 2072701) (lf 806221308240166920)) (node (node (lf 83417800140907063963435012) (lf 103365905072188) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 12953575583) (lf 3326241) (lf 1062939679261089828)) (node (lf 103364630364300) (lf 123159665344664) (lf 3457383) (lf 8707601867903835865096)) (node (lf 97318121808009) (lf 68727060930661) (lf 1135043455203901560) (lf 76973196492812))) (node (node (node (lf 2617368583) (lf 81370169262100) (lf 2617368583) (lf 2617368583)) (lf 2023575) (lf 17114808566) (lf 806229005090111500)) (node (node (lf 84023517438318590189256710) (lf 882808889648119868) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 565315) (lf 3522863) (lf 103362683437107)) (node (lf 4362330137) (lf 12913288357932669026334) (lf 3473779) (lf 882780302345797640)) (node (lf 7315234829) (lf 69826438324271) (lf 756690504137375772) (lf 738675003700232206))) (node (node (node (lf 756688309476966532) (lf 882790195668746266) (lf 756688309476966532) (lf 756688309476966532)) (lf 4094124059) (lf 3227913) (lf 98417296834574)) (node (node (lf 1269787) (lf 7382745158) (lf 1269787) (lf 1269787)) (lf 40136939708425) (lf 3195205) (lf 630578715562180616)) (node (lf 55528357437477) (lf 13134604257418382426148) (lf 83572547977240) (lf 76970511679500)) (node (lf 1433647) (lf 9224480056518695862450) (lf 9371954881531346681884) (lf 90168543707150)))) (node (node (node (node (lf 1335431) (lf 129749620408334) (lf 1335431) (lf 1335431)) (lf 483379) (lf 2023655) (lf 95665028399150)) (node (node (lf 97316510998665) (lf 8707745998485074772004) (lf 97316510998665) (lf 97316510998665)) (lf 103915996946589) (lf 3326229) (lf 98416223371284)) (node (lf 237581) (lf 16443416725) (lf 3293533) (lf 6936642379230459625480)) (node (lf 15503515811) (lf 15436906664) (lf 1135006071808557108) (lf 96766419533836))) (node (node (node (lf 11074084997) (lf 882802293920530452) (lf 11074084997) (lf 11074084997)) (lf 9002857884217955877012) (lf 70926889492541) (lf 806234502379896840)) (node (node (lf 83418980840616371656237060) (lf 107763951583300) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (lf 17114325179) (lf 3309861) (lf 11811930163)) (node (lf 6375596059) (lf 745499) (lf 3260781) (lf 96766150819848)) (node (lf 12416589993) (lf 13429788191944845590572) (lf 6862963498122637312024) (lf 76974404648972))) (node (node (node (lf 11208302727) (lf 81371243200532) (lf 11208302727) (lf 11208302727)) (lf 8120639541) (lf 70926889525313) (lf 98415686500364)) (node (node (lf 10671546503) (lf 1062952873400975420) (lf 10671546503) (lf 10671546503)) (lf 1613893) (lf 3408183) (lf 129754385449030)) (node (lf 1297089473536049180) (lf 8657838175) (lf 3424633) (lf 74775381196808)) (node (lf 103915728511141) (lf 958563) (lf 8264952078723155656732) (lf 84667093172238))) (node (node (node (lf 147336437276676) (lf 84670986043418) (lf 147336437276676) (lf 147336437276676)) (lf 855787295844221082) (lf 3244301) (lf 103358119960590)) (node (lf 10404369013426366930962) (lf 181426532859970) (lf 3342661) (lf 630578720930889736)) (node (lf 88255274378863047984037892) (lf 15906676933) (lf 954848892573876252) (lf 76974403993612)) (node (lf 11812593830) (lf 8389566549) (lf 9371729702649489375262) (lf 11811930126))))) (node (node (node (node (node (lf 286725) (lf 103358791122958) (lf 286725) (lf 286725)) (lf 106114751783085) (lf 16980549845) (lf 9297996775047603634216)) (node (node (lf 95118293049477) (lf 96768029868068) (lf 95118293049477) (lf 95118293049477)) (lf 68723570860085) (lf 3211535) (lf 16576659470)) (node (lf 1946378261) (lf 14430134419) (lf 3195211) (lf 693629111150690312)) (node (lf 99517413531813) (lf 134706081079461) (lf 1035914785378320414) (lf 666609719254876172))) (node (node (node (lf 1409359877) (lf 8590704654) (lf 1409359877) (lf 1409359877)) (lf 1466531) (lf 2039993) (lf 9298167918430513791028)) (node (node (lf 1543675923) (lf 90167336222756) (lf 1543675923) (lf 1543675923)) (lf 4362592303) (lf 3195163) (lf 1062930883906732052)) (node (lf 4093878285) (lf 12618104422856248672278) (lf 3318163) (lf 666607520231620616)) (node (lf 31338833158153) (lf 893035) (lf 138548129792072) (lf 882782497476739084))) (node (node (node (lf 11074183301) (lf 846758100114833428) (lf 11074183301) (lf 11074183301)) (lf 1515671) (lf 1139548161054703804) (lf 1062947927477813256)) (node (node (lf 7822230218758660702340) (lf 129754184122462) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 8657575997) (lf 3522857) (lf 11812208691)) (node (lf 6375858207) (lf 1567320846086340636) (lf 3441009) (lf 8707709954294892953608)) (node (lf 1342130966965354530) (lf 15906668716) (lf 8412580072309605793816) (lf 846758097832804366))) (node (node (node (lf 9740061028098481635332) (lf 738675007592628250) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 8120639529) (lf 3318163) (lf 98415686828044)) (node (node (lf 1677893641) (lf 103362683846716) (lf 1677893641) (lf 1677893641)) (lf 15302557893) (lf 3178813) (lf 129754385449054)) (node (lf 811043) (lf 15504007331) (lf 3219847) (lf 1062924287440945160)) (node (lf 130304007577741) (lf 2007219) (lf 8412580074508629049372) (lf 96768029392910)))) (node (node (node (node (lf 286739) (lf 103362683437070) (lf 286739) (lf 286739)) (lf 106114751766673) (lf 9298276040562678857908) (lf 94565516771372)) (node (node (lf 94568470151309) (lf 846766894597242916) (lf 94568470151309) (lf 94568470151309)) (lf 95509714816837451367415836) (lf 3391763) (lf 12013387790)) (node (lf 1946378261) (lf 7852433477) (lf 3391829) (lf 882780298318823432)) (node (lf 8412526037914533249156) (lf 61029808136231) (lf 1134999474738790440) (lf 738667311011233804))) (node (node (node (lf 2483134469) (lf 6936714443421567451156) (lf 2483134469) (lf 2483134469)) (lf 93091568007182266614972436) (lf 8523833451) (lf 123152819290184)) (node (node (lf 14161240211) (lf 103365904744508) (lf 14161240211) (lf 14161240211)) (lf 8523341871) (lf 3178785) (lf 98416626221082)) (node (lf 103914386137229) (lf 16711950549) (lf 3457381) (lf 6936714436824497684488)) (node (lf 92919941079177) (lf 1941613) (lf 1135032460087623780) (lf 882782501369053196))) (node (node (node (lf 1006706695) (lf 8707745989688981749780) (lf 1006706695) (lf 1006706695)) (lf 1564839) (lf 139104597409980) (lf 98415686041612)) (node (node (lf 2080579607) (lf 129754184286316) (lf 2080579607) (lf 2080579607)) (lf 106115624304824) (lf 3260715) (lf 1062952874139287612)) (node (lf 12751986842) (lf 69825498701855) (lf 3359091) (lf 882780300064096264)) (node (lf 7315234853) (lf 62129856897071) (lf 7895918118056491204636) (lf 1062930883167813646))) (node (node (node (lf 9740205152083657170948) (lf 96767358910490) (lf 9740205152083657170948) (lf 9740205152083657170948)) (lf 16711622837) (lf 3383707) (lf 135799618306062)) (node (node (lf 10268876937) (lf 107760730226756) (lf 10268876937) (lf 10268876937)) (lf 56630687899719) (lf 3522881) (lf 12013535326)) (node (lf 29139809902627) (lf 64328745918533) (lf 810733699330375708) (lf 96766418599948)) (node (lf 130304812884109) (lf 2056371) (lf 954848890426392604) (lf 90166262005774)))) (node (node (node (node (lf 1204357) (lf 107759522054158) (lf 1204357) (lf 1204357)) (lf 864788446912512144) (lf 974935) (lf 8412580084404233699374)) (node (node (lf 148437156880390) (lf 846766898489557028) (lf 148437156880390) (lf 148437156880390)) (lf 139101174472885) (lf 3227925) (lf 806234503185203220)) (node (lf 4093878293) (lf 14295916741) (lf 3195229) (lf 74775380738056)) (node (lf 6912548903) (lf 16711999657) (lf 95667175882798) (lf 96766419255308))) (node (node (node (lf 4630814725) (lf 738671710131486740) (lf 4630814725) (lf 4630814725)) (lf 9002857885867424759972) (lf 8658067579) (lf 98415417606152)) (node (node (lf 83418980732527781374738436) (lf 103365905219644) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 17114341567) (lf 3178789) (lf 1062939679999754276)) (node (lf 103364630315148) (lf 136353804877976) (lf 3539303) (lf 738665113061720072)) (node (lf 11879653541) (lf 68727060930605) (lf 1144052853481914492) (lf 76974404452364))) (node (node (node (lf 4764852231) (lf 1062930883168223252) (lf 4764852231) (lf 4764852231)) (lf 9076653869361316282518) (lf 140204511772862) (lf 1112473779751305228)) (node (node (lf 10671562903) (lf 103360401817660) (lf 10671562903) (lf 10671562903)) (lf 581699) (lf 3424565) (lf 103362683920444)) (node (lf 6509813785) (lf 1843297) (lf 3506547) (lf 74773099495432)) (node (lf 33538124849165) (lf 70926084202605) (lf 9297915703657241051164) (lf 96767358222350))) (node (node (node (lf 756688309946753158) (lf 1062934181703106586) (lf 756688309946753158) (lf 756688309946753158)) (lf 8254890043) (lf 3326217) (lf 90167939727374)) (node (node (lf 10404224882845128286226) (lf 129749754937438) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 180324806475844) (lf 3227973) (lf 5460866824533992112136)) (node (lf 55528894308389) (lf 15906676963) (lf 1134990678645768216) (lf 76972122292236)) (node (lf 7449468943) (lf 8121131093) (lf 9298185919634883772444) (lf 103365904662542)))) (node (node (node (node (lf 1335443) (lf 7382548494) (lf 1335443) (lf 1335443)) (lf 417827) (lf 2023639) (lf 1144009971320029230)) (node (node (lf 9731940489) (lf 882795695508586532) (lf 9731940489) (lf 9731940489)) (lf 139100905971885) (lf 3227927) (lf 81370169106452)) (node (lf 499741) (lf 1098995421161226388) (lf 3342685) (lf 7231790284410349322248)) (node (lf 15503581351) (lf 16644882600) (lf 1135009370343440442) (lf 846753702068322316))) (node (node (node (lf 13221568645) (lf 96766956126228) (lf 13221568645) (lf 13221568645)) (lf 93696104730989123072213014) (lf 8658067517) (lf 846775145363636232)) (node (node (lf 99516339658901) (lf 107763951730756) (lf 99516339658901) (lf 99516339658901)) (lf 12819226783) (lf 3326245) (lf 12013928542)) (node (lf 2080563215) (lf 6376087579) (lf 3309933) (lf 96766150950920)) (node (lf 11879653513) (lf 13429788193594314358828) (lf 7084324427007554584600) (lf 76974404780044))) (node (node (node (lf 91269532549255) (lf 81372451160084) (lf 91269532549255) (lf 91269532549255)) (lf 4362543145) (lf 70926621089857) (lf 76972122595340)) (node (node (lf 14429642887) (lf 103361475756092) (lf 14429642887) (lf 14429642887)) (lf 55531042054213) (lf 3424567) (lf 7382548531)) (node (lf 1297089473536032792) (lf 1056865) (lf 3449251) (lf 1062924286098653192)) (node (lf 97318390243469) (lf 111830139851395718072385586) (lf 8412526031313100505116) (lf 84668703784974))) (node (node (node (lf 147337511018500) (lf 1062934181837635610) (lf 147337511018500) (lf 147337511018500)) (lf 1126004373065261234) (lf 3260685) (lf 107764152565774)) (node (lf 86871888846994) (lf 1843345) (lf 3162439) (lf 8707493781512778776584)) (node (lf 88255274414891845003001860) (lf 15906676901) (lf 1026906486611935260) (lf 5682263784414951669772)) (node (lf 12752126127) (lf 7852564565) (lf 9298023791147809767454) (lf 129754184122382))))) (node (node (node (node (node (lf 155655) (lf 103360401735694) (lf 155655) (lf 155655)) (lf 97318524526737) (lf 16980549813) (lf 864783492264230952)) (node (node (lf 774704907479523460) (lf 96768029999140) (lf 774704907479523460) (lf 774704907479523460)) (lf 68723570860061) (lf 3244303) (lf 129749620252686)) (node (lf 1946378253) (lf 117661972979858) (lf 3260747) (lf 738665108095483912)) (node (lf 6641602578041397330052) (lf 130307497435301) (lf 86871083188254) (lf 7231817308207136849932))) (node (node (node (lf 2483101701) (lf 129749754937358) (lf 2483101701) (lf 2483101701)) (lf 1466515) (lf 8523849851) (lf 105560633049152)) (node (node (lf 1812111379) (lf 1062939679395774500) (lf 1812111379) (lf 1812111379)) (lf 8523358271) (lf 3277083) (lf 81371242848276)) (node (lf 86322065875085) (lf 12618104419007622332438) (lf 3342687) (lf 6051225685288554807304)) (node (lf 1333096278779019300) (lf 909419) (lf 116557897138260) (lf 882782499087351820))) (node (node (node (lf 13221666949) (lf 846758101188575252) (lf 13221666949) (lf 13221666949)) (lf 1564851) (lf 139105000128700) (lf 74774173081608)) (node (node (lf 7822230220957683957892) (lf 11812061278) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 11806492703664705601592) (lf 3162411) (lf 11812208759)) (node (lf 52228882915343) (lf 1567320846488993820) (lf 3457393) (lf 846751504118808584)) (node (lf 1417261) (lf 16913375404) (lf 864774698855563288) (lf 882786895388639246))) (node (node (node (lf 9740205143286557491204) (lf 8707601877799440515098) (lf 9740205143286557491204) (lf 9740205143286557491204)) (lf 12953526453) (lf 3326211) (lf 135799082172428)) (node (node (lf 10330428896601853558792) (lf 107759522070596) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 14228693124) (lf 3277117) (lf 129750358917214)) (node (lf 11208532131) (lf 1876069) (lf 3416479) (lf 666609712007069708)) (node (lf 103915460010125) (lf 2023603) (lf 9298023790048298139676) (lf 846766893925957646)))) (node (node (node (node (lf 548883) (lf 107756837699598) (lf 548883) (lf 548883)) (lf 864788446912544936) (lf 991351) (lf 1135001672419442732)) (node (node (lf 94568470126724) (lf 846766896207855652) (lf 94568470126724) (lf 94568470126724)) (lf 95509714830349899516968988) (lf 3473683) (lf 8590352398)) (node (lf 1946378253) (lf 5704818709) (lf 3408215) (lf 74773099036680)) (node (lf 8412526040113556504708) (lf 13208400242012121219110) (lf 810742500590780460) (lf 846773496364630028))) (node (node (node (lf 4630618117) (lf 7231862348601457147924) (lf 4630618117) (lf 4630618117)) (lf 103915996881045) (lf 16980598971) (lf 125351842578504)) (node (node (lf 1220629) (lf 103365904941116) (lf 1220629) (lf 1220629)) (lf 12953575611) (lf 3211553) (lf 98417297113124)) (node (lf 86321998758028) (lf 15101239449) (lf 3408231) (lf 7231862342004387381256)) (node (lf 11879653543) (lf 68726792478821) (lf 1135033559599251558) (lf 76972122750988))) (node (node (node (lf 4764803079) (lf 882786898207604756) (lf 4764803079) (lf 4764803079)) (lf 1564823) (lf 70927023726687) (lf 76973800013836)) (node (node (lf 5838675991) (lf 11812208750) (lf 5838675991) (lf 5838675991)) (lf 106115624304816) (lf 3309867) (lf 1112518862949941308)) (node (lf 12751986838) (lf 69825364418591) (lf 3391859) (lf 8707745983091911983112)) (node (lf 4094009357) (lf 69826572574767) (lf 8264852999531353325596) (lf 81371242594318))) (node (node (node (lf 684626317392527492) (lf 96767359057946) (lf 684626317392527492) (lf 684626317392527492)) (lf 12953526425) (lf 3178761) (lf 98416625664014)) (node (node (lf 12416393353) (lf 107760730357828) (lf 12416393353) (lf 12416393353)) (lf 12027664485213765386246) (lf 3547567) (lf 129749754937395)) (node (lf 55528088969251) (lf 59930162274341) (lf 1134992876326379548) (lf 846753699786244108)) (node (lf 846773498580074636) (lf 1859763) (lf 8265105201110486532124) (lf 1062939679260966926)))) (node (node (node (node (lf 1335429) (lf 107760730013710) (lf 1335429) (lf 1335429)) (lf 864788446778294416) (lf 2040055) (lf 9298023799943902789678)) (node (node (lf 148437157003279) (lf 882795691616272420) (lf 148437157003279) (lf 148437157003279)) (lf 106115557073053) (lf 3277077) (lf 738671710735466516)) (node (lf 237589) (lf 16443416773) (lf 3244381) (lf 5682263782215928414216)) (node (lf 6912598055) (lf 16711983273) (lf 1135002773273673774) (lf 1062946278478807052))) (node (node (node (lf 9463472261) (lf 738671711339446292) (lf 9463472261) (lf 9463472261)) (lf 9002857885867424759956) (lf 8389615725) (lf 806225706286743560)) (node (node (lf 83418980840616371656237074) (lf 107763951255620) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (lf 12819325103) (lf 3195173) (lf 90167335870500)) (node (lf 1302559) (lf 778331) (lf 3178861) (lf 846773496096194568)) (node (lf 101716168319113) (lf 13429788193594314408036) (lf 6641530511643681980440) (lf 1062926485121908748))) (node (node (node (lf 4764917767) (lf 81371243003924) (lf 4764917767) (lf 4764917767)) (lf 4362543157) (lf 17114775742) (lf 806234502648332300)) (node (node (lf 10671546515) (lf 1062952873400778812) (lf 10671546515) (lf 10671546515)) (lf 680003) (lf 3473717) (lf 107759522054195)) (node (lf 1297089471254331416) (lf 8657838175) (lf 3252619) (lf 1062924286098456584)) (node (lf 59927477723173) (lf 202317723713644) (lf 774704902646890524) (lf 846761396367736846))) (node (node (node (lf 756688309946753156) (lf 1062934181703303194) (lf 756688309946753156) (lf 756688309946753156)) (lf 94905178124558541550665754) (lf 3178765) (lf 11811577870)) (node (node (lf 10404368998033204142098) (lf 8590835806) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 876611) (lf 3260741) (lf 792710509358055432)) (node (lf 55528894341157) (lf 130307497681093) (lf 711654512695427100) (lf 1062926485121253388)) (node (lf 61026049777679) (lf 8121131061) (lf 8486285987109820284958) (lf 107763951239182)))) (node (node (node (node (lf 89070240841860) (lf 8590508046) (lf 89070240841860) (lf 89070240841860)) (lf 417811) (lf 13872528070710259515448) (lf 864790089333997620)) (node (node (lf 11879456909) (lf 90166262284324) (lf 11879456909) (lf 11879456909)) (lf 139100905971869) (lf 3408153) (lf 98416223567892)) (node (lf 33537050976269) (lf 1761367) (lf 3162463) (lf 666607517949919240)) (node (lf 15503515783) (lf 16644866216) (lf 1135012668878323776) (lf 8707709956493916209164))) (node (node (node (lf 10000375941) (lf 96766956257300) (lf 10000375941) (lf 10000375941)) (lf 1515699) (lf 8389500989) (lf 74771488727048)) (node (node (lf 117110136348821) (lf 11811930182) (lf 117110136348821) (lf 117110136348821)) (lf 17114325151) (lf 3375401) (lf 11812061235)) (node (lf 6375596055) (lf 1567320846489043028) (lf 3342701) (lf 96766151098376)) (node (lf 7181131823) (lf 139104127590573) (lf 9297933715856727310360) (lf 693635708220506126))) (node (node (node (lf 1122313) (lf 1062930883302752276) (lf 1122313) (lf 1122313)) (lf 4362543129) (lf 3162371) (lf 98415686696972)) (node (node (lf 1253401) (lf 103362683715644) (lf 1253401) (lf 1253401)) (lf 11953868501719538221060) (lf 3506487) (lf 12013387846)) (node (lf 1335331) (lf 6913040483) (lf 3473785) (lf 74774173433864)) (node (lf 130304007577765) (lf 2056437) (lf 8412553052910864777244) (lf 1062934181702746126))) (node (node (node (lf 147337511141389) (lf 84670986174490) (lf 147337511141389) (lf 147337511141389)) (lf 1548349) (lf 3293453) (lf 135802839924750)) (node (lf 102265051635858) (lf 1835152) (lf 3227975) (lf 630578722004631560)) (node (lf 88255274414894044026257412) (lf 16443547813) (lf 1134992877669023772) (lf 666609716973174796)) (node (lf 104465417232550) (lf 7852564533) (lf 86868935376926) (lf 11812061198))))))
set_option maxRecDepth 524288 in
private def p15246 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x275e09d833d01ed05b60b684529343044c4d089b888031004212824c93ab011c4e9c31905cd274619d813912ee03da075c0eb12d9273e0b0817e939b136425f81a8939727040ab89c9896212224e3c483138107f601c81fc938b04e404949c3814e02d24e0c143012526fe02a8139020e26f6049890f00f526ee0268066935b26b403d49b981ca019a4dbc357067d26d60f58041011d26ce48f85548a7b0b4c29e49b18182102c06149af80fa26b648f82e09357121423c807c8813102411d4385830e062c1c282369353072c2b349a78992159e1d381610acd26961d384da93470e1c30249a192be01ea29ec121061e14f24cfc1cb129e267623b84830a8d266e18780b49333243c489499788fe11dc23284830a5126561bd850c93270c3c16f455b88a6156a4c8c37b1269263e0f28932931b10cc1e0455b88ee02021bcc3790ab514261b9850909b9262e25c847b0101262625382fa930f0d9c1e24985866e0d024c1c48100f526061be83c492ff037c18480b492fb0dec1e2495792ae25ea4a9c36f02c20eec4a981c092f7029c08680f692f3120c0494977894e12240494909813224240e049758a3215524abc9570aa925ce0b081c092e30e9426d490385e60b7a47ec8fd03812406289834091fb134428548fb80860222297c5070a5d159e0fa81c08acb0cdc2854563867603e22aec121005602022abc2f90685155618782e2891b12342b54553815603f22a8c02300f5153e1d2848e8a9301340494547809a15060fa80948863013404a42bb88620aec13e452d828e250c295c007012514a604a800903811496011854688c700bc231451f85a625c2148c413052113be20988fa871f104c1c742df85a60b7a171c2d305c50b8616982e088a31054481441f881e107a193c415064d1046208845085e30b54178422d843208b2177c2d505dd13ae15188fc89a713bc26944c589de131226fc55d09bd12362ae848c802313ac00844d189d6134225ec4eb097912ae27584aa893713ac24d448b89d6122a26dc56509b512de2b284b68a2314a428845098a9214b2283c5670a9d11862b384608a0b159c29544e98a4a13a2069c55701a5117e2ab845e89ff155c27f448f8ac6123a229c56308a5140e2b1851e87bb15541ee44df8aa20f7226ec55307b90bee28382fa89b7141417d449d8a120bea247c50305f508f626f823c891b137411e446789b608f2069c49d01a502a624780a888c31234054401188ce004222fc4610021114e22f80108833106422944578832115a11bc221046d107620d89008723106c1c84169844a05a2194c41d0651148e2a0852282db05b40594971805e07641b7846292db01644b6496f86ce06841c5839a92db016c12a4547929a019c131854688eb13ac23a4077837a01d603a801300ed25ae21f83428323013c4a641898322005c0c4496992920eea4b3c4650951138611e84ef09c112962b284a492cb00740624963873e0e741b1839092c300ec0dc819092bf11c423cc56508f1181602482e88a3314642a084f6898f1814263495d86ba0d0a251c4a3016a158c248495b87020632298c55d0a61153e2a783dc81f703ec00681c48927006c0c5406d8aca124a035c06d000201aa4acc0b9092b155c24a4957894618162b184f084fb088c13e44b389d612ca286c03d05d1127e24f850c8c071814140860289cb131c2b184e492ab0d5c1a14953925e14da273c54109cd120627584808963150425845158aca14524a8c11d0685253e011807c929b008c03444a78a82129a4a5c93d00f9252613d851a928f089c112801e927b241c1dc453d805e24f222ac02b022601ea148c19511f509ee292853c846b106422a418384460a4411b823504f601140c180ab003d251611080bd04d608da285c50b05f511ce2ab847284ef086c13b4943867a051c07b4941923e01f249fc48509e71594279493d80f60b7c48fc48109d613ea2e4c05500fe243c049456981da01ba26ac55d09a9138e2b484e28ab70dd41f9444787d6111a2a6c2990599151e0d3823d123e12fa14ac221052a099c2038236829b0994207814c8987152426144218aba156a127c403088d08ee110823a829b06a421084c30a92157a0a4c149049e0532276c3e9088511ae23584ec8a671524299449f8ace127a236c46d0a9a0f7226cc46d09b208f2250c5490a8d08e6204823888d311a4250424d844208d211cc221047107f6076807283f707ec12681fc8b8f02d424bc4f7089b150424b4233844208ca224c44d07be11222e2c22304f50b462e385c507661722167c2d104820b3a49dc03f011124e60f58041011524de29c84f58aae13d249ac04305d124ce021808a92630774045492f8ac6131a231c07d08f6118c27a82e0925b11f4495c5410a3124a6169836f05c1133e169836f006a0b82232c465099d249e01a82d305c205fc492c4f90977149425d44c98aca1322491c0951213242426449218036005c287c1bd00e10c9619283dd0a1e159c2a744fd8ac613f248fc56909b124761588200923706cc0384919866e0d4a48bc0e502ad2456263856308ed244e02a8094922306e4038490f88ee120e2b18482921b158c251490b894a24262b28484920f14f4292847e920b11ec25cc5570971240e1808324920306741c848ff810604d247ec25705020b1a47dc35f071d) (q (ReplayFast.packedGroup 6 0xfc36b86a705a6087c10e84530922040c17bc21f0432039405941dd843e086c10e8219038e1afc2728647009a0bdc33181dd03ca1adc37780271432132c25c845f02fe0b4c1b389350dad0bde0e3821f04360874011807d08fe11dc232845305ee0712272c6bf09ce198c27286b702361bc2272c1c7043608740ed81df0da21bbc50c84e511bd1bc635f84e70cc6071c10d8219005a020423f84e911a61bbc0f186d1051a10f437848d388ca071c10d821d1431139e0e3821b043a08644f481e103ba026c37786d10d6e286447184cb099a12e4273817f006a1b5c47d810311a5238e1b3836f0a1a1b5a46fc21b04320494469c43f051922d608b89f6909307b404547a386b20cdc51747498142246a36ac8b5064f0c9c3a486d50f4602840de82ff00ea2034469802f066203b446f839f1092046c1b3830f12ea261246cc91f0ab9203605081bd00ea0bfc01e832f05cd1b561938a4d0e911b4e04e8a348a6712e426544ef8236177226ec04d13810d1619b834286671204506432791b20c9c23784fd08e213cc1a288d300520bcc170836714820e2c1a288d300520e6c0d0880d1496237a193c34511a60c9c014880d009a1374242848709e613fc46c82f300ce0b7c17780df06120c7c19944dd901a013453f432786aa0d1446986d30daa237c19b880d009a050c4e084890a460d4c19382f311b10c9e19b82d3009a270424284db085a121c27f847309e629540148a4b05be0b84033830d06160d8407183dd09ba14442998327148206541e884ee912b04144eb4605820a270a1a2c8d9068a22d404f88e5008624c444a8933038e013c540880d134e1212249c9c1092612121a2c7a311b20d1444a8381870218121a2c04f068a238c01181d900fa11dc2418a81901a29fe4e088de94fb0b545374a7b86ce0b9253cc09f131d0d161bd82e5126a0c2418c87a3078a0f0442481c7086604842ae847d1256237c19b834494ef0dec1744a7586f60b92492c92505c129ce0268a5485df0bcc1774a5582860d6419b8a5494e300fc0474a6f866e123a4e5c1611395293604e88e5006e203452681c7116a06f44f4837300e2238c44a804b074205840fa89090286237a536c197079a13ba15ec2bd0401245648a81c089c7101c126427789c609da535c1b3031529a603e8905920a05fa2a8c023009a154403442b385660b32533c477090610c2532c00b0129298e0e9808094c302745264569807215a252aca5506a1250e24585269217051c4a1890b01310a5e14b82ce94bf046c03f4a5d838e159a52dc1271275079e02081e7011d245e08b891694b309ac119405180a204f40494a5781da01d2249c4791419004e009849294ab149c245809294a7072c4d489150ab92946115859a949f0cec09c80f8949b00dc0454a4b828617d20a0c1410a9129260f6808c86e7027c1b94a478676042c07b4a45806e0b9a4b5c11d06b20cdc4b54a43805e0b7a520c04f05e128fe27c827b076d260e1be83c2860f0d0c4c1851c815b02b418341b1859606c410b4a3d823628b6516807e88a303442284a3b858a22c2175c04305d528e602782f300cd25960da8188831f01144b2818e8bcb17844d685d68b6f039411585b68bc717842f182dd0bc928de13782cc946b00dc04449ad841a0b3a4bcc045018a00740c6457d807a0baa2bdc1d50101115e2bc857b05ba15f215fc2bf08ad17d6026897900d1177e339804d0c7514b648684830a59177601789ac81b3036400f40d781ae007a04cc05501310a162fa85dd050a177a12dc3f704b52506017894105bd28ce026806888c70b4c2314a31851a0a2c12b822c8a5714ac07b4a2f82421154516c92d068128ae02a82f0945300bc5054a2792560d1a4f4c03713d128962278352927b24f404042ef80aa0bba511c43f068925ee19d897a944314641a24a1f8956147250ec2df0a320d0250dc023009a10c4049894d00ce0aac06681930a4928661d281c4942f043c50ac02f00f5284e24189de829b018c0a64411855a1042149c2930599109e2138410928b0a7c4a24a11813e02324aac33712a9154e03d852f921e27ca260c433078d0dce020893082cb05840b1c16502c60dca148c52f05210ae615c855286e7069c26083728a0b07cc48944c18a0a1302507c1270aa528360118a0b823601ea4bcc97908dd282617d892b067d281e0da81df042d156e0e581610ab514fe22f847a897b12f429f446188c2119a502c04f1343008c4d04387870e077c1e2417b82c205ea501c33b09b524a60a18096898f00d4263892880e70064039493f80520bcc2a4893f05c12496492817a93a700fc4e94a01806a0dbc17149ff93f226124fec05501250ec61d8834293b30b8c18489d893f7149c24589c093f3153c28941c1874a07024fbc30f132614644c249f588720d741a3425b84b6107a4f9c1f5122527c6281851293df13dc27d844d08ea27bc05a49eb8066013c4f549ef800e019a4f6c30905bd275e05389d69373013401989b885730ae407f49eb85e626e64dc847109e6264e019899293d3026c4f3c1e50115272e0fa890887e7050c1ac89ca86ef0ddc1c183f293cb24ac17d49e3930a27044f0c48b0a39277e09c854893bb0cec4eb8359121a240224dc49b0a3926161ac898493b702ac07f455188e211e42a849d981460034063822902fd) (ReplayFast.packedGroup 6 0x168a0d8c02f132d057e0d9803b01421244287821703620bfc03a818700b60164164822104aa0cc420d839c81eb0cc40fb40d38142191a048c5a3076a1692035c11302321c6a004c1d301a605ac0358079036a118c1b380090122046c07a81351376175c2f485d30af2083410385e10bb20b0c16281f503560f64262854a81eb0d9c0da81db0312175c306829f0766183a048c6770e050026069804503a606d4035802f00f21bc407a807d08fe11dc23e827b08ca120c495811b04ee070c00481f512d61d7a004c045038216542ec86090012057c1068091031a184405e81530b81070e1d281f303860704138800902be02440c58137040e0a1e3a4857884ef0c9c21c83b90e8d03d6017870b023610fc040847d0e2a24ac4aa870e81c304e407a40d380d600bc0e983a506c60dbc267816101c224dc27c84fb01a6249c23284810326096450c808103520aa4143842b020e09dc25f436380d60e940e9802f06d21c1c0fa836286d3147c39a436386c61c1a147c60f04eb1694106862884530ecc2d2406b8c4e06d401781d300fa11dc27e848308c60d9c1cd838b00d608a40268a2b138226844294229836a118c1b3839b071600bc03e847709fa0eb403c8229089226bc09a8805087e17aa114c36703b6062430683b30c1e0a7c08d85d680d7189c0da81d308c60d9c1cd838b005e01f423d847308ee13f4241847f09d22504184836906da147c16980af00d609d40268a2b1382254c114899d11aa046418c828f0dc6135213ac46306ce06d4017807d08f611cc4a0830900d602bc1cd838b08ee13f423f84e904f60da41b6851f075a19d42248805023210fc30785a5135a18a416286930d1e0c2c13a48059482201233aca41100a264c40f4671866e2572313c02f03a601f4231836708f611cc23b84fd0906147c313804d138225340d0839b071628ac44f4627805e01f423d84730a3e286c504802f0a3e19d4338894d00ce27dc07185a3040e083430d862703260a942924a1b93ee1832504c04f0fd527de28f87f307aa1fc24f7c35505fd01ae0ed806a81eb09cc50c800d01e90a3e21d82c5051d264e21d83b88abb264c2ae49dd88720ee24edc481129d275e21c83a105a60d5c19b8a6f141214dc16e89d0927b0fac22144d5861610fc13ac3a5127a0f642a284d5146209d426f49d187420f541db49c388e2121450d49bb8cee1c6a1dcc3d5077126be09286770f89257e4a7895f13751bc60ed86f0819b0d9c4d74093809a11dc23d848308e6024c04a80cd00cd265e0fa8363932e01f20fbc1f708060e7a0fbc39f073a0d8c1c440cd819a0aac0fb852493670dbc1dd495d8236103621c895c82bb0b040ae4231884608c418d840c8da300bc1708a4306ce1b421a2c3590689269e18783371445266e1798190816302c4033499388f613d42aa498b88aa11f449588de92f70d9c23149118076244236bc33b0dad25e627384f0821b043450f897a877b25241de410d86760c3c086834092eb0e9c0b088fc926f0b8449b83ba92e70e8453749598742123a288c3a109b511462888450864b0c34185832492af00a40728993061e045c4f744979326125c492495380ce01a406f81a112f124c64c9830f022e289c27b46ef82760cf41a94109821209cc07c46d1861225e21dcc3a1077102c60588452898f049c4ed40e1898e24c2069c36f0ddd02961d286d0810f04b40434057814a015c070832301a5251609480fe92630e940e68972924b042c01480e5014e266a490c3a514f9246e19d891a897b12f41dd491f801a02e248dc10b06812406289896a91cb29f4251c33706b2045c1878900820b039444a8105014e128a471c27b0775237e08b830f130923661ae88d3858a056a3a4c1350e9204ca33dc92d0101043e19d810f068519de46c8992831f046c4c2406b845e063c0c480df034201aa273c337074e123a07cc33d027603e2226c227044603fa146c2ff066201d210ec21d089a19dc0f1867b024a113433b821d03be19c40f1867b038e086c10c802f0102139c23f836709d2263414640c7815604a4022822f018d139e01784e6843b113401783c506ce0df410e86708e9302ac08046f1845e0622377c0351249156e016855a8dbb042c4e846d78066255a368c1cd12a51afe08589dc8d77042c527429384ce0a4a054c21f0151155601985548d6f010c17346a7880e25120e2c3a70389087610e8219039629a234ec2b1146d18fe0dc807486a30cdc1a8449181422482226c1dd05a618fc248844d01da00e4169811b0632012c03780a10d751246248869d03ba0b4c31fc33714520d640a184770906140c247809707a60d4a22fc33705a6142c2408a28889b077401782d3043e0874226804d08be121c2a3444d889a18fa331c3571449191e07680768a1f0284287444d85a60154226453f80761d22226c11b0633087c10e802f0a7e285217bc03b14d5077617b86d705a60774331802f043e087418c8a1508ee114c02a86dc8633077408d866285ef0bdc32381dd0632198a17bc1dd0cc62754353802302260bdc226847d08a9139e0ea898b0971139623b8a28892300bc10f821908aa0c3c24844cb805e26cc22a44b9843a0864016817e863300f4173821f04320c2418c86a708aa00ac248c12112b211ea0eec6bf03ba298404f8647011624cc046804d0042))) (q (ReplayFast.packedGroup 6 0xbc08c80808773045c1f943b580aa278a1d9c18f0236278c28e80010902282a1d7c0a70d7d0dc609189a686db04b449d436b806e21221b1c309031d0d861b083af0852142214fc5d501061632148c12b03cd01fe03f847f08fa09ec4958557077505a6209835f0521035e0b480d704a903ee25584d101f5089602481b5053d06260ef81b506fa0622022c225044201140c6433d805200cc31b42af8c9a04e4157432786f60f0218cc1e906fa2582181c05512110bde0b08171806205c2164c1e102610b0e4b88484855f04dc11182270202194a155c1cf01e50a7e112822112b50a6e48383ba852b10f4310428f814e1b7213cc0ab04f22512105c11d04150a1e227878484ef0b742dc4275925a0d1a043c03f010d03e6139833d131203e2137c1e11265098e0f281c90b1d08f611580bb093212ec4e74119823211ea094c13b112a0cf4094416f86f605ba11cc2f3140905ee0e4827302f508a619d810b0819087621c89d0841f07840958a10841710fc1a3420789ce144c1a241fd880e08ea0d8c2c30919069e016857a82ff12ac29341158062045411580b282f705840e24171845605fa0b2c11f04562414040408783c2021a0b1c1cd02f5050632a865304a904a6252852106a5046627a82e2819b0f8c22340b1809614fa054c29b0189024e01780b1012606f405082ff00ea02a40e38140815308441e28375066210741ce40938a7a033405880a902c6024c0798722812700bc03e847b09ea0b841b3847308ee13f42418941043a257c51981fd02ca0f140ef80f310860464131804d005e0b4c04986a90346156c18580e30251059601781a682c702c4054817102c60df40b24171819a0c9c0e380b10152072c1e1821d005e024c0da8189052a083c0f9811b14ce01ea049c697106a024c506416583961c62066c0b1015200bc066807d08ee19dc16987cb09ce1f3a066c16306fa14f40664163838e0f12066c1cb0f8102c605480b1037a028406682ff045201d20a0c07d08f613d4170836701d70cc41cf40cd837a02840e38211042e0ac403a826f038600242c5853d01421a8c4b6853f106605cc0b885a104721662058c0a90012033405480eb001200bc169804d0282257c4a7894108ee11ec24184fd08e613d403482e104c60ff405886a103fa21520a0c53d0012046c35286a1005e081a075c0090f9a255c38840b182ca02c2066c53d0e4102a606680a901d606c2066c0a902c603ac017823d019a00bc03e847f08ee11f423284fd12560f140ef81e30282082c17f827506aa0f0419b843302360d0a0a0c39b071628ac3a0875502821d6a13ac73113521d7a11ec0a902c60874075802f12be253c23b847b1282120c27e847303fa01344e0854711e507f60178a3304c601341778a4113fa244c20a80cf032a0aac11e89c108a106c6017807d128211ec18484f505c20d9c0d881bd007203b40fe839f0032006c062840103be0bda0d8c941061200bc03e847b09ea0b841b381bd03c60f0c01c80ed03fa0064062829f0185058e05480eb005e01f423d84f505c20d9c23e892b096211fc274847705a601e40d8811b078a077c13a8163131a0d120b1c8250fda0b1421e88d90516058c09b8271050d09d640384e7101506c6017847b09ea069e170836702df078c1e2416386ce08341058607073e05d4200861e828300bc092867b026710f44aa410f855e0852079c3a7036102a6069810f01d605040b781b5001200bc4af894f01be11ec27a86d1045e0114017895f01be250418482d3129e11dc026816b08f611cc51984f505c2098c1fe816308a6028c06180cb060602bc03c81a7015203cc09941a7805e253c23d84731466257c13184c3034e064c5334141821e06d40758009005e01f423d84f505c20d9c378880910520b14224843d051d043e075810f028205be004802f00fa11dc241875d138201543ab4141815e002401782d312be253c026847708f6250423984f514660b8413180e302360c641858483009a270451980950282064c13a816f08a61b9c09442758d6a1492094c9df02821182087c0eb001200bc3f7811b010211dc23d847d09ea24ac17082df06e20dac13b830b10520b24087880908920b1421e8274821f00241ae86870d160b4c09487df021e10d4283854310420524273813b07ae17fa164c5790bd208342f0882108b60d1213bc02f010211f449584b10bae1834414835d10420d1421e845b1012056c094813b0fbd064621e834681d7073c13b8191038e002436788090d960b243a280a1037a03aa164c6c90d9a00bc08d82078bba01ec2a8847902e6270a0c8c0d304ee06440da8009059206440d081b5040e046c2a84191832209de08d81c7130e17720c8c36300120b240048191005e046c2ee807b0aa211e40b982768323002401787110236177403d836708f61bc423987ef02e6064440d40eb8422085c15880ea86d304e452343638de20c9e1b384ee8593072c39942778d6a1acc4e18732840f00240e587ee82bf0cf40a38a2481eb06cc0af40eb807201c40758074801303d400481bd01420bfc03a8207038e08a6198897b073d081e108869d042d070628781c300ea016c198896282bf028452b40f581ea00240ed815e81eb002405081d3075a0b6c0de82ff00ea03d40e041f7859225b20e1c41b082e0e720e0c4630452) (q (ReplayFast.packedGroup 6 0x237c08b851d0966055a0a6c8ad0fea05a40a688aa82d304f404e81690f1d05b608b89e282d31fd409e803d05ce0c241d981f0827b22b439b81690f1e008c505847d096211ec24a847308ee046c09e88ab05aa013c4ea8839026a0394032838111021b540b6835d0146029c0ab8869026e03f20cbc43912a904f60b4813d0f1d05a639b8197115622b43fa804d00520b4c35c82f303e20cdc4e0835914aa292c0a18485090e1224190893f09e6136c27f852305be29041a9830d07a210b40b441978e6e1fd402689d31072045c07283f303e1065624584dc82a701544ca88ab029a07c43c7893914c222040e38143074e272a0a6c05503e228a448789c0829700bc4d589c0827b22b4514847709061fd44fe814303e1043e1e48a4081930dbc24840bd85a6139a045c35d01f1021e05e8087087e021c01f809f13ce296c044810301160dcc0e380c9001a058443388a70fde228422d88a28193032409e810f0272208209ec87702861f7a064c13d10ea21f43ef83a7019104f6139810f114623d4410856312ce159a087c273021212a448684650a26071409988f8810f027c043803f017a279c20182be81af0f7c1f4838881a307d42fd85f7079617e2064c1f5060502fe1cf8399035e0e4205ec09f007e021c4f38449007e027c04481030116021c09e85b30b6202fc05e845908ba16d42cf82b5040a08241498a370b2e0a7c2cd857503260fdc0a685a4817f0984132859f04120a7a05ec09f0b6204f42d9840f007e02240818a5b0116021c05f85590abe12841ec80bd0b3e08141048597053e043c0cb83cf032616742d785b504360aa415a84d90192052c2c480d1046a0dfc2d540bd813e16c401f8089027a16cc05f855f09420f642b0846b0986156420781030116021c05e85af079a0f2c2cb85b504060aec14f859d032a086c27582a309b206a42cd80e304a102f604f85b1007e022409e85b3017e157c25083d90ac211ac52d808b010e0dcc0d585970406107408783e10b3a13ac151859b058e02f412685750482054c06b41ab858216c40f983cf042a16d40d781bb05760e442ce83e109d60bc205fc41f04b60fd42cd80bf0b51065e0cb83cd07b215142988421071e0f6c20f40d781ae1622087c5c5056e043a09ec09f0b4a0dcc04384010b3600fc044810314b6022c05782ff0292162409e85ad072e0e4c14f85af0356165c102859f0662054c2ba41ab8b620f3452b8331065615d42d5806305da1d6209ec09f029216242d8821903560a7c1018209072a165c2cf85af054a095c2098197079a29b429a84d309c204f40fc41ab87fe09640ba822d09ae130c0d58063066215d2128c0bd0ae9035e04f8a5b007e09fc2e2859d013e0dcc0a5827f048a092c128825301b60b3406b859f07c20a04178c24d0b350a9e09683ea81f303e4464418181f6147207cc0f91185041e083852d08ee285a07cc18110820a9c3cd88cf05aa0cdc1ac80f9013a200439f80550286137424284870912275426d84ff0a4622f41a982f307a20bc207cc18110820a9c3cd88cf007e0b540448a5b06da040c43786d5074e03e2191c337082e2402153c1811082275445e811b145211dc23e84fd0a0629f4258892b068a063c1fd830b054e050c40042a788520d6419b81810d8e1b141a8835302ae056c19182a704be0ea41ee84df0a0e11a42b5846701ce109c179838d148106060c0879b0056282c23e892b093222f4268803d03021e6c1738363119108f601e82e68303126445e86b711920c240c083af10dd060624c88bd097e23241ac893506ce1adc18488fb020624cc0e3804302561b542768889006208ac11e80df01ca1cfc03780751002012c0d08181138e12d2276c939119a082c21f83a512d108f60e38031047913564c289210a2512fe25f84d18e7e0394400804d07722322262c1cd0acd12fe24c88bd007a0274173879b10020c241d988c88933232419b88df06b22004461851302862394241850306a602641e988ce8923076408c43eb83da29c21bfc3e907d60ca4128839084630614200413f86fe08c202bc13f00ad04160128104886b0b544d242b981560ae20b6c03102d90afe15f88b086af0d5c36a42bf83e210d43cf8809057e1d14246c04d09250afe21a879f0236034c47080a1101204d436a81430aee113c15f85808903028417f44359012235c45881f1066e10d43a28a61038e0b541b988e11122118e0fa8974886b10d4458445b83ea242a228c3090765111e09b8a0e886b027c46b804f03e2050c4e084890a460bfc36a88e106aa113c48c442b8906123c00589c0882f0b544ac440785c214641a1440388721b520f8c8dd115e07c404f879d01421d0c50684770906151c40341f183e2236c20188d111ba201c46a84070f3a046c0178552880f27a44f38743007e0bcc4dc8844880707c446d8a790f3a275442289a311ba223c529880683e307c4447840307022342201c1f1111e0dcc3ce811b075a002446a82f30e8606f452b86d5089204d421c857e83e31b5421c83ad089205ac0e681f1080621c4085833b080e1032201c43906ba100c52d8845022e0d1c203c51b04f6277446e41f183e2164a201c30914b6211418786b711a10ff60e9899687af10e421f86d484ab04940d3419d883a06741f7825480e3100c2768388802f006c00b80708233) (ReplayFast.packedGroup 6 0x1d400b826b030d01ee180807b093e0c4a0a9c1e114c105464a1835282830a940c9825d139904be1ae819081ff113c31840c3848a09040a740a98152030a078c12d03cd039e19b8439136d03861e383c508660d9c20340dd861e0d0428b84f5130e155206cc51509820d0a068c0d10e5a27a453082bf038e07c444683a5066e224c36a82d5093a09ec4ee40d1810e20b404f802501a20afc53c81e511160234187810301ba07c2068c1f1010e20b4068888b01b222d206ec33701b20d5c50e40d985e62232068c09f126623ec0e3810303e224d41b388930daa0f5421c83bd032d033e1848a7a817f0fe41b0409192660b2447d4085845e0c6203ec0dd01b101ee06780e680d70bcc049406385e6290202ec3a70a1501660f283c4808b016402281bb048e092c0a7805d0db61a2437282f30286024c2c1809f0cc101761238249047e08840c4820100ba018c326809f03ca0234109854d078d018e1f68247046a09241f783910496053c03182f300d61994374809f0286160a035c1f50c3a186c1e5861880c70fb4123823504920fbc1c886d9035e1b7a02ec09305e61abc340899f0dbd016602c82470496190c31a814f02860fbc1f68249048e08041c88649046a0342022c0450376021c04f805900ba0bfc1aa806305e61a6c36c868101ca054a031c6410c6e192432183a111c901760dd804506e6016402e863b06de011c1f783e5075a06ec1b9838900b218bc32583d50c9101760dd8045013e011c1f783e5075a0dcc1c48059010e0cf41f68249047e092c02e80f105fe02fc1c88947065a0e6c22181a10122021403185f508ae05442b940638d0622d433540458376018c00480590c660114110865b0c9a0abc097893f06ce2592031c05900d6018c320802f0446089c31a89bf00aa18e407f8103142a11dc24189c10c85018e1798681141a11dc24184dd0db101160dd804707de0f941d680450712076c1b38063038e0f5c017811b074a0a6c040406380c60164035c63305e6196a031c1bb008e0fbc1f283ad008a0e240ed8367038e016400486330cb200a41d2807b126d01160e38059037608fc1258141036a076c02280f1038a08340358167049608fc02c80f1067a0eb402381bb001201f423d849507da0f941f8844b063a04d4226811b0bc6018c34c89250d55018e111822102d20a14031827680d7016419e8223044e18cc31e806b0c6a01f423f847708ca24340708639026a03fa0e2c05903e6071431941f3849608fc02c80f102ce07161cf82ff065a04d408d845682cf0eb41f683e5048e08fc32c865101ca19a41668445058a0b420a0c1c700b206ec097802f001201f423f847704f6120c0a082f30c6a27f40a1864282831abc1b783a5077610e4370412f8c66195c32d864d06de0abc49f40898742142a03fc92b0ce101ee21d866880f3072c07940598376028412483e7037a0a344b140478376011c4ea803d011201e405082ff05ce0d5418481c5089a059c02c807b0cd60ecc34f407b848e1134125814f00f61a3434181f90cdd01ee03d86ad067628ba03dc1430aed016637683b30d21011e0dd8089008e275411281410d2a177c0448673024201ec23b848313821ac2023c1bb011200b403f8059008e29dc17386450612076403e847d023624ac4fa864a80b318d40448079048e092c31b81210c86053c02c83550c960cdc1d98307061210e453a864480b30fb412383f10496088c1138329046a0404097805880ff06ec044811b0496091c0a7807f049606ec1238089029e088c1138101141a0d6423b868314261ab203fca0d08ee11f4241892b03e60c24172836706f607fc37286ed03b210e403f41ff89ba1a240cb869083e7046c1118227031e0d0419d81010d590506011802d0c75022604481410142193431981f313aa19420f9c04d022e03941f9865e828302241248247047e092c17f866506aa197c0f9844d02822754334865103f3113c09441f381120716123824b0446089c4ea814f020204ba044c2470496088c1138043013e021c499808903c204c40a7810083770fbc1f68249048e092c35e814f0cf21b0411a81ff072206be0a180d0835b121423c8a0a8357008c4a541a9887629420c2c35906a105a611182210c06088c1108283051218020b3c11b02cd02460488590827b00ec09e4167822e042c3be40138366004a09ec1ad0279055e0a3810c8027004c48841538286055a0a6c11d057d04f60b3818a818b0e841fe405980b203142f7834f0be503161a6834b0be101662e785cd0692174200cc1f1029a1cdc1ac83370fea22b416a805500b20afc00c878f0236270424284790a2a136c1d88a5e80b304f40a988b28033053439b86d3003222ac35b830902061fd41da88ac803322b416a87f502860d6419b816909120bec04c80191072237c289850306a60f4c4594019915a1fd40a181690912026416a833705f6053439b86d30206298401b8359027a296c52b856901da21a400c8059018a0c241a08513121a06fc35d40c5818a09a40c28401049a0cd41f1832882d3053439b86d30206298401b87f502860d6409e892b0a46237c4c2835110720c2418f8a570ad203b419a8019046203120a6c7f502860d6409e84dd090a122423c84b1141a245c3c7883914b605242c189d511560bcc456413d827a053404e878e82af)))) (q (q (ReplayFast.packedGroup 6 0x13401189d5012b062442d40938ebe00ac39189d50ea200bc0c480550eb101e60c581e9031901de18788b880df06f403b8211042e03a40778331056206740b3404b93ae024a015c095047201e4089802b0162282c23b847b0906125410585410096001c0268755014208f401e897f00dd02c60158279012b08e403c8095005626fc02a80470226282c0c489bd08fe11dc23e86eb10f204dc232892b01621d7c11e830911ee27d409788f503e2095c11340b185aa00ac05780e507022294062816f11ea074c099409584ea01e603c8095016200ac02a818911d502c6112809580f208e40158a0b08ee120c23f846511ce07d44d48547012a225c058874a847301e413b8239116d09de13b8239844a08e213cc52f141509de14d823d06120ecc45f42398472230213ac8f304ee09d413c4239805601540c488c682bb02840de848106aa057203cc45508ee120c11c829f044a22fc2a381f500f21d5404a80b1113d0a7e11c8455041611da133c1f5125108e622a847d1256237c05788f3118e099c11c83670ebe03ae05081bd00ee03ac240422583ea08920a8c14302a21372099c16108a604cc50c429d8dfa090c3c0425f82561b4a0cac195052501ee1a2825f07f601ea111c74d06b2046c02a8143066e270411185c885371ce424688be827f278411440c78636031c224813e85130bcc0148549127e17d42438367034213fc144839a85270b4c2b2415186b20542146c2f30b450a261c58062850b0b4c19b82c309b9085616784490bcd057603a821501be0572141c117061e155412284f7066e24ac4fa87ba85030d644984107820e1ef213fc1e5142109e6246875884ef0ecc4794275861208f2139c10b02361e2a083c87f11ee041c47741f793da031a0edc1db03ed09c64a489f484db14ec4958228818b216c06288a4835f01340d740c5816607c2002c1f5018a074c002891514bd095e0f1825684c3102411d840b05d5016e05081b30076016a128c36f0439086e50184851389016e287805b0c7d05de08b83a107aa10e44fa851b0a2e09ec24a89dd076e05dc00141578e5e1c640ab872683ab098445f412383c22842019c123006502ae09380aa81730cec1284033806602e20b8c949043905a642c83d510b902ce0ea816908fe11ec25d84950436033c0b8802d016509ae2df85bd050616ea09ec0a1027907061b382e8835f07d449184c4806f027c17f8037037a070202dc2ff00b60cc40d7426986ce09143c142678996216a0fbc1f7042d096619b8244846f075c187812304b105561878154829f08ac0a740db838614cc06d409b813609ba0fbc2cb03ed07a60f482368303113c3d6417f86de08b20afc0bd0945051e1d2818081ef029c0a380f702fe057a132c027004a20d2130c0fb10d50606085833b03a206020e6c3a103ea07340b088fd00162422105c48303ea299427341e7865e176a0c0c18103cd066e48d849b0c0901460cd8050829f045c0a7820a811b07944f3808d007e04c212ec33708550606139818084b700d44ec4155814e00cc19d810b045a155436b81550b8d096621f836f1402096427c82f911c509665108a00806300ac018411f918201e444140b38456047c059425788820f1a111c2230909095651f85548363112413c8442812f0644202893c80a7122c04c405186b20cdc4b580510a260e84215405182860cdc4b5811d0a2614742418503085612cc4e08051012e0d4c1d1815b00a6104415681b0831f144c0c742478292091c2c3416d80aa05b2129c33702360d645164031823e00c2113c22706ee1432128c10b0376126c492419b828613744e4819a849b02f4272424b890a11e451441ad828607d40d68096824b0954496812482cb09b40b2407d802a01f210fc21f08c1092620a832480fb0c1403e8328848f091c408813910e5091e0a1813b0fb1091608b822c8487039402683b8847f006411587c2846b00fc093808e846312bc25684a5090614aa117c35d02720432116c5550a3206ea113c03d062a0b9a05dc23b08160e0c2be4031845605a401880bb08f505e60e5855c81730c3c11581790171066e1ad88d28223044402a8273028e066a112c99908a9007e00f8390838b0ce40e24223838e0362110c43304e9086e115811f0005043e16a848f09fa043a10cca0b08ee0b54273413384e2028c0804125824a04ca106c85f13d21c8a104c72b13d221da07dc11101f508163e781270fc1080e07c82c50031080619b81a683ff099c11941f9874a07440f94171801a05c20f9c43f00861adc174830906ce25a410541e7887e25420e2c3ab09b501ce00a8072825f0474097413d8366077c1be8a07042204f448e41c38392159a0c1c3a50392060a0ddc30f0681067e06c8484833725dc2b14183897a0bda0a7c517092a000a07dc3a7067609cc07d805c81b7072417b40d593b61472060c29d09c502ee24a891e816f00a417140ab815600fc26380fd0572053c06180d501b626c40c180c0800702ec00180b680130b74004401f8336067c00f4189823606220dbc2a111fd05961218269035d00c60188164836b00a451c405d85aa01720b2c1d502c906be0e18962833b106c0ce41a785aa14420c9c11d11b10646202831c8313050c4de414b80aa052a0c3c40b047505e6006817882d3047c0d34167837a0e7200bc1b70076) (q (ReplayFast.packedGroup 6 0x27c04380ad006e033a001c0010006007c04f80508007000412188c700060dcc45240038486231c0008057004a0134072806508e211bc24189c510f2083c0f884b700da045c057811504560034001817d06120c3c1b382eb00a501460ee800100f601d408e801f010e0214354805110b5007e04b883f016e007a042c0970002021c063885f14f2014a03dc09700020db441f80c703c224cc0294075908e021c00c40578002015c03a807b013e021c0298a790122083c042885f108e216c1d280c4810b01ec000809f00ea021c02b837300a629e4048820f08921adc18b823b010a090c45288f5035207c203dc07500ae22ec4ea883f0486231a03ac057000201d404d807b1175026e043820d109e1c8c42d809b06b207e44234075815e015c0008075013e0294067c75f0ea20d6453c80910ec6083c0fc8746814b00dc000407580ae068400088bb0e7a291404e8075065e0bfa02bc1a103ba000405280ad0d861cf404e86d300ea295c4608079118e040c06f883f06b2237c28985170a3a120c02b84b3013205040ac40ad814a000404380ad006e1c8a056c11700020dcc05280370e6a1d7c19b8359045a0d9c1b780590ec5029605680b7018e090c05240c78002021c1448856816f0004463824309ba065441f8489096202dc00c819301f102de15383a5119502b60a18097014b27ac47940978286000442d808700f1021647b824310c5014e427824311d5001606d82be8003014c0428001000a1eac3d487ad0f4e0d74227833702860d4c29081a70f4900160028085000220343cb8005047a0c244ea80010f2a025c3d9816d0f05025e002823d06122754000814300e21e140b687b480e302dc28180b080a701c402980010f2901c60298005010a000407580d306ce12041aa87b705061dfa029c005010a000419b835900a6025c1ac833705b603ac069836700b6091403880d70f021e1420c83d5087203fa04bc0eb01a609a2029c00100a61e62002c00101d2039c06787bb07aa10e41ae80ef000a0bf42d8400581d2000404280cf000a038c07380ad0f4e1eec21c80d9012e06c406381f5014a1e3204bc7bb06ba0f543d3877f012e0c3c141811701ca05dc2d385ed06ce172c3c681b70d4e2592077c0cf0002039c05687a70f760f5406c862d05e61eba074c0cf01ce0e8406c80ad00020cdc0ca818102a1039e06c80cf015a00043d582850f71038e06c804d019e02b400080e30f72041c3c5813f1381038e07180cf074203640008195000e1e22071c0cf015a0004003878681b3000437d8001015a1be416980cf0dfe0e8419b814309b614840588700800b000437b80ad00021e4402680cf000200141d087950526122c2a040cf815a021400086fd0f52000404287b10002021414481430f6d02b60428001015a275414e87b6815b02b400086ff000227543c182430f7102de2898537043a033c07340ad815a000437d8381035e1e32056c0010416144c05681170486065c38040ad866e275400086f5050e054204ac33b13ca08a2042c08500021e5404a808500a70cdc000814300a61e4a04ac005010b000404280b70dfe02b43d586670cca1ee419b835902861374539848509120c7c27984b10f7a064c3d081e304ae0f1406c809504e502de0428001015a1eac05087bd0f720d6c19b80eb0c8e09a2056c085000227543c187b90486203437f4085810a00043d7865d016e1bec4f98485090e132423984ff015a1e9c4d1897d14ba1e3205bc001014203ac09e8647090201bc1b3878d0efe078c06d81f0815b13cc16a802905e6015403182ef036a071416f835f01c6092204ac36706f202dc18480ac810b050c0fa8085066e000402987b4810b02c40428526812715bc0fe856c81130cdc16983a10129001e003800b0126001e19d83a10436022400384ab06d103164b5825d0a2502564f283708127003c36e4085891624a202fc3750789015617982e08057075c4d940058f3200060008004803f275445d40018002017c0158085109e215c01780550129000602f801f0056000408d8085109628a423b847d090612c40ae850510a50216069801e8003007c01581ad000200bc016808510a203d444e4085828627044a180b080bf203400f405383ea014c02e401f803e017c08f8a2908ee120c4fe89f300f3050c463401f810a00ec06281b906fa0e7c1cd8425084601e400e8365003d0216042805f003203a40e7809281d30064155805e810b0214062c0e903a6031402f802f035a2312074c0c501e6017a062c0c503a6232a062c05f0127231c0a588c080bf00ac02f809313aa20f2049c05f117101ee4ea883e80bf017c01581430126275445d811b07660d640d6820b000212b42898a5507e601ec0ad4093805620ec228823c800b00140118093133a282a058c3370cc5001600280b10ea90016002802f035a024a002c093000a024c01580c50e421c7c38e89a30e3200b40d640c5812627543a68753089e050c1ad8337035a0d4c00089fa816300ac05880c501d21d3c4ea872081d3031402a809301de2754074874c81df024c015871f00aa03a64e08201090903160498005005e02c402a81890eb902c6062824b0162088a062c9f3012502c602a802b13aa1c7c01589d513461c6401681888127024c02684930162024c47588f300d6231a058c0930056) (ReplayFast.packedGroup 6 0x1f0a099c0010f8904be000866c8253000440e411f8002202a088c0010fad043600087d8820f00043b4410180021f8207fc0010fa903f6000870481ef00043ed40f580021f4a079c0010fb903be000876e81d300043b940e780021f22071c0010fc9037e000870a81bb00043f440db80021f9a06cc0010e0d035e00087c0819f00043bc40cd80021bca063c0010ef50316000876c818700043ef40bf80021dc205dc0010f8d02de00087ce816b00043bb40ad80021dd2055c0011045029600087fe81470004415409b8002200a04cc001102d025e000881481230004386408d80021fda044c0011031021600087fa80f7000438740798002204203bc001104101d6000882480e300043fc406f8002203a036c001104d0196000870280bf00043b5405980021fc202bc0010fdd014e00087f280a300043f5404180021c5201dc0010fd900ce0008692803f0004342401b889e0d6c094401780020e8420b848f05a6203a006c0011051001e0f1806e800b028407a853f036600ec0ef801b03b6005c1c2400380b200cc1e34001800200340438373000a001c001883313d2079413f87191062040c26e833706b2067a001c007000a00040068373010e027c0018117003e29e404886b7041e228c18488a901a20d640a1843d016227c41a3401f800e0014000800d06e6000c0208243003d01061b980410e5e27a444d404186e601044f4815f1145010608b83730e621ccc19b835903ca0372003c00307420014000800d06e6021c00388310286014441782d3032a29bc020851312d60342028c071106d001e00183a1000a00040068373010e027c003835900a20244499820f038e07cc068405184860014000800d06e6000c02080d10646022444b404186b20014000800d06e6021c0a9820f02ad001e0028001001a0dcc0038367126a00dc3988373003f22644f5889e800f00040068373000a001c00f80d0800f0014000800d06e6000c107800710c9007e00181f5074210fc0e883bb0a6e120c4978528800b00040068087013e000c00280410086024435b82e911f6083c1848367020607c400f8025087e060c42e401f8002003404f8041000a021c048820f03e2010c1748367003e000c06d885880830104002801f0002003404380370eba23c442c89eb11d10106002801f0002003404f8003006e010447683d50872091c2d8820f08910106000800d013e001400f808700060dbc02081690e3e0a344294041822e05541878237004a07c4107887a800b000c19b800502a2113c121801f00020034043805310c100160a1835900020034043809f000601040488933041e071c00283a100e207cc36a400580a2007c0068001013e01040438091041e010c1748367000a000a028c00d0002021c00f805300a21c82029c143066e0734001404182860cdc00f8001001a021c001804100a6015c0e6884c80af000453081c700060b4c2314053866e1c8438e83a105a6136c29080b10e490106020811706b20cdc00f80510eca05fc3a94051814a0032020c11702860cdc00f8003000202c429085150992237c206874f14ba298200fc001001a027c4f3801504fe079400182ff00b2017c1e383550866007c19b81430066052404682990426107402081510b0e0f2c2c24041866e0034000827f020629e44f4808700060104026875301ee1c72026c2d3040d0106394815f0e2d00ce04f820f049e10bc08080c30566084c10b81990579007e006800100b20d9c53c89e9075a021c001801f0e9a1c7c3b0822f01b6082410781f0803f000c026801f090a150200fc04d001a000404f805906ce279c0108a79010e000c26484f3003e212c0e1828f03e2083c439401f80aa1554429400d801a000c00080331172010400f81fb03ea014436985d90e760bcc45f4051800600340298041000207d40fd801f006603e41ae805714c20f0c39d843308620144242886b0a2a049c1a380771079015e45c81c703da0a5c00c82030c2218541e081d505ba033409381910c250106006803311720b4c07c8003000223141d083d50872025443580410256080c16784490c550106006803301f2000c00086d30e76015c047803f008220f4442807701ca05da02bc00d006622e400086d30e7600a41698003074203e404a886b038e277429b8539090612542a48137015603f441e80a3022e01dc07280b480a7003401988b905a603e4001800106ce014c46283a107aa10e404a825510d620f401f81270156023a029c0f9001a000c00080530e76027453086d306d60efc14b8019040607ec21e81f50c2d014e1b3800d006622e4000805110d622fc4f5893f088e20f2028c001001a007c01988b901f20cec09c822f046220f40c982a703e100ce00680f9000600044ea89350d6e20f41b38309022e00944c888c4804b05c44fa401f823a045c0f882a71079003607c8143000602c4293848b04cd000e006800100061cf404e801f107e296c436836d00ea231c08888c0803f0034000805700061cf4463801f11761b4c08188c114c2071c1ac833700f21b0c0ee810d11be08b4472886d0a36144c28b825f097613a42418503092a006404c818500660c8410180bf037e0a2a00fc6d302062304530809d13aa2914286883f06121354465836b134602ec1df8019110e0b3c11580f904060a52006c0010006))) (q (q (ReplayFast.packedGroup 6 0x4ac08f8237002100d635b830913a60e041328059016e000403680e5005e066c080812b029e047a017c35d014500b6015804f014a0004036809f010e0dcc09188fb016e016408f8237012d00ae0528009005601b40168097070e275402c80b701ca02cc0b7811e805b0294004806b025100ae0558023066e0d6408d803f060d00260a5802b02ba01ec1ac8035009e046c0168091005e010421c8008805b00d4027811b00f60e0406c81d9005a020423e892b032e0102004c3a503a6298c23f847d04f624ac004402b808603644d180910056056c126807a8087056c021809100f6093401540438296056c01589d5064e25f421981e300ca037c115811302d600d409a8093040e01ea010c11b14ee29d40108309064e08845054009868e00241dd403f8872028a017c02f0046024201bc001029900d601a800f02b500d6000815c80570004066401b808a011c0a1401986ba01d200ac35d00bd000e000800f00ed00060008003002301641b980a480070004052800100360054095801102b6000c04f898f0032025a00ac0010022056c00180e502d60054057811f03fe29640fe8233047609041ef81c904fa09ac0f280a48037000413f80a4802b000400a809f01490056000801102b6000c00a811f03da2924499812b012e0c3c080810501550056000893900b2000c11582630149004600089e90149000e00080b7010e0292000c0110002021c13f8131013e279c00a81e500050046000827f0206027c4f38021131e27a404381e5041e004403280bb02720cec09e80e706b20bcc07040118002027c4f4898f041e006c048801101f9006e000809f131e083c00d80198032125c45a80f280330bcc17f8355017203da008c30f014e1afc03d40018022038c00089830866264404689b502060132008c01113220232008c011054e00d2008c0190002004407f8235026e2644015808c802305ec26684a702120212000c00103da00640e38071013a26440468011006b02140af813680030004038402b82be0212000c991011a052c17981ed0032000404181c7023a080c2f2400183d6038c0f68019029607ac0f681c71322023403882f30022052c09b80e50002080c167857114b2187a008ca5b01f603fa007c037001e052c00880e5008600d4046830f005500d601b800f0296004407280430d6e0c24015c17701f1009e4ea808c8023003c09b8085001e010c1d089d5011a004400c843f12d6252401540118086003c4ea808d06de0b4c01f80370296009c1d0812d011e071c0b080bd052612d42788163099e096c0308010801f0e8404f8087006a003c05d8095126604f40288132801f00d40078095041e006e03c810d00360262007c00f074200d404f809b03e20cdc033400f874200dc021803500d2039421f800f00ba01e2007c96b0a26145c0078495022901a604f8091012a24cc03d80df00a3071c1ac81f2806b021c021803706de00d4032823702aa037c10780fc806b010c028820f006a0394187823702ee1b5201ac051041e010c1b78035010e0e84099843f03ae24dc17980e680a30144021836f010e05540a0826d04a10146043804302720394187817702cd010e01b804300d2014404580dd01c603d404f808701ae27bc05c408b80a200dc034804306e6023407f80ad01e204dc04580b8815b0dcc021808d00a203fc0858019087e0132028c05106e6010c0468291003210fc1b9829100320474026c04d0109014601b8069008603740718087041e034406b843f00a20bcc140803a8087010c04a838101c5025604f826e80870e841c080db01c610fc04f803b066e010a034c14b06e60362033c403008724cc0e3804305d21adc1b3830913de061202ec0430382060a01bc05d013a00dc033806906da04da034c067006e1b4c0348127026d01a601b8085006e01a4191807080d301a416983a10222025436a4069806e0232033c037011a29840e386d30206057c03c830f030201d202ec6b706121b4c0818a61038e0e844ea818100ba1b540f9805f86b201d202ec25f02a603fc09b83af0109016e09686d2809f013c02e80cd00b6031202ec0e905aa033c02e80b5009e02b402f80bf05e600a445a806702d2041c4b9832309e207dc077406781d2033c02e80b505aa0e8404a80c680bf0e04027405d809e03140ef8980809f031402780bf13aa05a408b80e900ba02b405a82d5018e0cdc4fc840c80bb017402780bf015a03344ea816900be29d40b780ef026a061c11585b706b2079a02ec04f017e2034062404f819e031402780cd018e0d7402e816901d60d9c12c80ac80bb031402780d30199013e060835500be00d406380e9015a0bcc0c4830b116a05b419b844f009e0b540b0805d086a11d4008852100d2019c06580b10dde06940d18145043d0306074805f05e6013c01a818b016a02b41ac83370c5a043c23784f100d201540ba817306ce188c30583c102ca03020c5c0e900be0bcc1b784cf09f209ec10e80c683130b4c4bc82de801f003c4b9418592d20cfa0c0c27113b905fe0e582528003000411f417d800208120b8c0010cfd05b6000864e82d300043b3416780021f8a0aec0010e21056e000871282b3000440d41578002204a0a8c0010ff9052e00087088287000433e414180021f4209fc0010f9904f600087ca827300043df41378002) (ReplayFast.packedGroup 5 0x16001800901a603e2000c003010e03e40008005001100060068003010e0b3c000844900ee0afc01b8a3b087a0854093800b018500360018087001e0292005c149027617f2003c11b009d001602d80038006002c00d800d0026004404b8005009e00040078156800b026404b8337000a055c4ae80170a250016004809902e2028400282ff01ba0494003809a8023002419b835900220912009c00d0006002c00d80bb016e004c0278001001e04fa009c009028202dc09780a10026001406b82ff024a001c0994013809604fa006c0030016003400980bb016e04fc00783a108be013a009c08d00120cdc4c5804f0da6005408181bb0a2602f416983370a9e01b2006c003001604dc04680011316013a001c00b003604f404280ab0006013c090800900f20c3c0508075001a01dc0648025030200ec1b381c700250036004801f000a00ec006801186ce03aa006c0ab0006013c0bc80788017006c005801f027a0024055823d0a1a000c1848367009e045c0428075004a01dc4d182270076095c01881f08017002c094800d009e00040078158801b039c004823d06121e8a005c00b0612003402780090da6040c19b800105aa00444ff806c802300040078151101a0022006c309001a0e0416a817f00b2015c4b9818e801b29dc01e8008801708f4004c00b00ea0064006804f03a6004400c83d508720e84004800d0356013a005c009002200340278019141a013c010804f0016026403f847c801711f4495804f066e2754005895d0281002e02783a108ee29bc16b800b05b211f44958337082e11fc25d827b0242065c011830906220b9417383670092014c0ec84b9077610dc019846d1342140417a40238f46013a010c3a106660a4a00cc00d0052006419b8021009e00240118011049a08640374021802a013c004837b14ea0c241e083c50866071c06a833e803300a4006804f0012022400c8023141611dc23d84fd08e613d401080791336018c4b7805480530034008800900ee013c0ac802304310036008800d00520004007802d11f500a60088029001e00040154029800200440078157001200a409f830f005e240c0ac402f89ee24ac1878117130a000a006c0110002003c006813f0057021c0a8400d8022003c0008009005600340ab8003116a0bcc0ac402d813e0542006c011001e000400480e5015e0afc35b802d06e6015c1308003001a11241158359087a170c1978624805b000400781508057003c000812d025604fc061802b06120c3c35b81568057041400140118056013c000806d001200b400880b702fa04b408f802f028d004601a8097000201b401780b90202)) (q (ReplayFast.packedGroup 2 0xf1c1b38007000a002c21e8001009e000c4ea81c7001e01e40f8811906120032007c1c706fa000c00480d300020cdc0078309001a07ba007c00506ba000451e804e801b000c00480ed007202a400e8073072e01f419a400b8016001c16980030012034c05282070109001e00080068017000c00480d3004d) (ReplayFast.packedGroup 0 0xc002800901a6002c21c8151001610cc1e0800b0866)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15246 : (runProg 6 (evenMask 217) (s15246,get4 s15246 0) p15246).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3407 := (m.bitC 8 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [58] 0 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6165 := (m.poolC false [6, 63] [24] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [58] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [58] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6213 := (m.poolC false [9, 46] [24] 0 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6227 := (m.poolC false [9, 54] [58] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 54] [58] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 63] [58] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [58] 0 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6679 := (m.poolC false [46, 53] [58] 0 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6709 := (m.poolC false [54, 63] [24] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h21 h24 h38 h46 h52 h80 h85 h103 h104 h108 h116 h120 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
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
  have u102 := (R u103 (R u101 Z1889 101) 103)
  have u97 := (R u103 (R u101 Z1894 101) 103)
  have u109 := (R u103 (R u101 Z1895 101) 103)
  have u117 := (R u103 (R u101 Z1896 101) 103)
  have u69 := (R u103 (R u101 Z1897 101) 103)
  have u39 := (R u103 Z1958 103)
  have u99 := (R u104 (R u103 (R u101 Z1985 101) 103) 104)
  have u111 := (R u104 (R u103 (R u101 Z1986 101) 103) 104)
  have u119 := (R u104 (R u103 (R u101 Z1987 101) 103) 104)
  have u71 := (R u104 (R u103 (R u101 Z1988 101) 103) 104)
  have u40 := (R u104 Z2011 104)
  have u44 := (R u108 Z2223 108)
  have u110 := (R u46 Z2329 46)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s15246 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z7117 u24 24) u71 71) u128 128),(R u1 Z3 1),(R u1 Z3 1)⟩,(R (R (R Z1200 u71 71) u85 85) u119 119),(R u121 Z2976 121),Z5340⟩,⟨⟨(R (R Z272 u5 5) u38 38),(R Z7501 u24 24),(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,Z1501,Z3380,(R (R Z6134 u71 71) u99 99)⟩,⟨(R (R Z670 u69 69) u109 109),(R u57 Z2067 57),Z3652,(R Z6730 u128 128)⟩,⟨Z909,(R u116 Z2583 116),(R Z4767 u8 8),Z6914⟩⟩,⟨⟨⟨Z35,(R (R Z7164 u71 71) u111 111),Z35,Z35⟩,(R u121 (R u91 Z1284 91) 121),(R (R Z3076 u44 44) u52 52),Z5606⟩,⟨⟨(R u104 Z398 104),(R Z7536 u99 99),(R u104 Z398 104),(R u104 Z398 104)⟩,Z1546,Z3437,Z6221⟩,⟨(R u46 Z689 46),Z2181,Z3752,Z6761⟩,⟨Z989,(R u37 Z2703 37),(R (R Z4862 u8 8) u100 100),(R Z6990 u119 119)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z7237 u24 24) u128 128),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u91 Z1379 91),Z3193,(R Z5994 u99 99)⟩,⟨⟨Z506,(R (R (R Z7658 u24 24) u99 99) u119 119),Z506,Z506⟩,Z1606,Z3509,(R (R Z6486 u24 24) u119 119)⟩,⟨(R u16 Z732 16),(R u46 (R Z2351 u38 38) 46),Z3823,(R Z6830 u99 99)⟩,⟨(R u21 (R Z1065 u5 5) 21),(R (R (R Z2800 u102 102) u117 117) u120 120),(R Z4969 u100 100),(R Z7039 u71 71)⟩⟩,⟨⟨⟨Z151,(R Z7291 u128 128),Z151,Z151⟩,(R u27 Z1401 27),Z3321,Z6090⟩,⟨⟨(R u16 Z566 16),(R Z7730 u119 119),(R u16 Z566 16),(R u16 Z566 16)⟩,(R Z1735 u38 38),Z3579,(R (R Z6598 u99 99) u128 128)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u57 Z2493 57),Z3864,(R (R Z6877 u111 111) u128 128)⟩,⟨Z1135,(R u121 Z2932 121),(R Z5138 u100 100),(R (R Z7066 u71 71) u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z7125 u71 71),(R u1 Z10 1),(R u1 Z10 1)⟩,Z1238,(R u121 Z2981 121),(R Z5421 u100 100)⟩,⟨⟨(R (R Z295 u69 69) u102 102),(R (R Z7511 u24 24) u128 128),(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,Z1513,Z3386,(R Z6158 u71 71)⟩,⟨(R u16 Z674 16),Z2117,Z3668,(R (R Z6736 u24 24) u71 71)⟩,⟨Z931,Z2592,(R Z4782 u8 8),(R Z6927 u111 111)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z7171 u71 71) u128 128),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1307,(R u57 Z3110 57),(R Z5715 u100 100)⟩,⟨⟨Z429,(R Z7565 u128 128),Z429,Z429⟩,(R u27 Z1564 27),Z3447,(R Z6227 u119 119)⟩,⟨Z703,(R (R Z2222 u99 99) u111 111),Z3763,Z6769⟩,⟨(R (R Z1014 u24 24) u52 52),(R u37 (R u21 Z2719 21) 37),(R Z4874 u8 8),Z6998⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z7247 u128 128),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u91 Z1384 91),(R (R Z3208 u110 110) u128 128),(R Z6022 u119 119)⟩,⟨⟨Z512,(R (R (R Z7681 u24 24) u111 111) u128 128),Z512,Z512⟩,Z1634,Z3519,Z6521⟩,⟨(R (R (R Z772 u71 71) u80 80) u111 111),Z2388,Z3830,(R Z6838 u128 128)⟩,⟨(R u21 Z1100 21),Z2807,Z5010,(R (R Z7044 u71 71) u99 99)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z7332 u24 24),(R Z164 u8 8),(R Z164 u8 8)⟩,(R u91 Z1422 91),Z3337,(R Z6098 u128 128)⟩,⟨⟨(R u108 Z600 108),(R Z7760 u111 111),(R u108 Z600 108),(R u108 Z600 108)⟩,(R (R (R Z1761 u97 97) u100 100) u102 102),Z3603,(R (R Z6682 u111 111) u119 119)⟩,⟨(R Z878 u85 85),Z2547,Z3881,(R Z6885 u71 71)⟩,⟨Z1139,(R u121 Z2939 121),(R (R Z5153 u100 100) u120 120),(R Z7085 u71 71)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z7132 u71 71) u111 111),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1250 u120 120),(R u57 (R u27 Z3012 27) 57),(R Z5532 u100 100)⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z7519,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,Z1531,Z3412,(R (R Z6166 u71 71) u128 128)⟩,⟨(R u46 Z681 46),(R u46 Z2136 46),Z3722,(R Z6745 u71 71)⟩,⟨Z935,(R (R Z2646 u99 99) u119 119),(R (R Z4803 u8 8) u100 100),(R Z6972 u24 24)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z7210 u111 111),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1353,(R u121 Z3144 121),(R Z5871 u120 120)⟩,⟨⟨Z463,(R Z7640 u24 24),Z463,Z463⟩,(R u91 Z1584 91),Z3472,(R Z6382 u111 111)⟩,⟨(R (R Z720 u80 80) u110 110),(R u108 Z2268 108),Z3787,(R Z6801 u111 111)⟩,⟨Z1026,Z2762,(R (R Z4899 u8 8) u120 120),(R Z7006 u99 99)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z7256 u128 128),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u91 Z1390 91),Z3233,Z6034⟩,⟨⟨(R u27 Z531 27),(R Z7692 u111 111),(R u27 Z531 27),(R u27 Z531 27)⟩,(R (R Z1658 u80 80) u128 128),Z3525,(R Z6525 u119 119)⟩,⟨(R u16 Z778 16),(R Z2404 u39 39),Z3837,(R Z6846 u119 119)⟩,⟨(R u21 Z1104 21),Z2817,Z5072,(R (R Z7052 u71 71) u128 128)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z7348 u111 111),(R Z190 u100 100),(R Z190 u100 100)⟩,Z1447,Z3352,(R Z6113 u71 71)⟩,⟨⟨(R Z612 u80 80),(R (R Z7788 u99 99) u111 111),(R Z612 u80 80),(R Z612 u80 80)⟩,(R Z1788 u39 39),Z3632,(R (R Z6709 u119 119) u128 128)⟩,⟨Z894,Z2561,(R Z4740 u8 8),(R Z6891 u71 71)⟩,⟨(R Z1146 u85 85),(R u121 Z2944 121),Z5171,(R (R Z7093 u71 71) u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z7140 u71 71) u99 99) u111 111),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u57 (R u27 Z1258 27) 57),(R u121 (R u91 Z3038 91) 121),(R Z5546 u100 100)⟩,⟨⟨(R (R Z326 u5 5) u39 39),(R Z7526 u111 111),(R (R Z326 u5 5) u39 39),(R (R Z326 u5 5) u39 39)⟩,Z1542,Z3418,Z6190⟩,⟨(R u16 Z685 16),(R u108 Z2158 108),Z3746,Z6750⟩,⟨(R u91 Z967 91),(R (R u116 (R Z2694 u100 100) 116) u120 120),(R (R Z4828 u8 8) u100 100),(R (R Z6980 u24 24) u119 119)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z7227 u24 24),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1357,(R u46 Z3172 46),Z5966⟩,⟨⟨Z484,(R (R Z7647 u24 24) u111 111),Z484,Z484⟩,(R u91 Z1591 91),Z3491,(R Z6449 u24 24)⟩,⟨(R u16 Z726 16),(R u46 (R u37 Z2284 37) 46),Z3813,(R (R Z6820 u24 24) u99 99)⟩,⟨(R u116 Z1031 116),(R Z2777 u38 38),Z4912,(R (R Z7029 u111 111) u119 119)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z7284 u111 111),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u27 Z1396 27),Z3269,Z6058⟩,⟨⟨(R u91 Z554 91),(R (R Z7704 u99 99) u128 128),(R u91 Z554 91),(R u91 Z554 91)⟩,(R u37 (R u1 Z1678 1) 37),Z3572,(R (R Z6582 u99 99) u111 111)⟩,⟨(R u16 Z800 16),(R u46 (R u16 Z2439 16) 46),Z3858,(R (R Z6854 u99 99) u119 119)⟩,⟨Z1114,(R (R (R Z2884 u24 24) u40 40) u52 52),(R Z5105 u100 100),(R Z7058 u71 71)⟩⟩,⟨⟨⟨Z247,(R (R Z7390 u111 111) u119 119),Z247,Z247⟩,Z1483,Z3373,(R (R Z6122 u24 24) u71 71)⟩,⟨⟨(R Z642 u5 5),(R (R Z7852 u119 119) u128 128),(R Z642 u5 5),(R Z642 u5 5)⟩,(R u37 Z1885 37),Z3639,Z6721⟩,⟨Z904,(R u116 Z2578 116),(R (R Z4758 u8 8) u100 100),(R (R Z6899 u71 71) u119 119)⟩,⟨(R Z1173 u24 24),(R u57 Z2951 57),(R Z5231 u120 120),(R (R (R Z7109 u24 24) u71 71) u99 99)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z7118 u71 71),(R u1 Z5 1),(R u1 Z5 1)⟩,Z1228,(R u121 Z2977 121),Z5350⟩,⟨⟨Z287,(R (R Z7503 u24 24) u99 99),Z287,Z287⟩,Z1504,Z3382,(R (R Z6150 u71 71) u111 111)⟩,⟨Z671,(R u57 Z2074 57),Z3661,(R Z6731 u71 71)⟩,⟨Z914,Z2584,(R (R Z4774 u8 8) u100 100),(R Z6915 u119 119)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z7165 u71 71) u111 111) u119 119),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u121 (R u91 Z1293 91) 121),(R u116 (R u108 Z3092 108) 116),(R Z5610 u100 100)⟩,⟨⟨Z406,(R Z7558 u111 111),Z406,Z406⟩,(R u27 Z1554 27),Z3441,Z6222⟩,⟨(R u46 Z690 46),Z2188,Z3754,(R Z6762 u119 119)⟩,⟨Z992,(R u37 Z2708 37),(R (R (R Z4864 u8 8) u100 100) u120 120),(R Z6991 u128 128)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z7239 u99 99),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u91 Z1380 91),(R (R Z3205 u110 110) u128 128),(R Z6010 u111 111)⟩,⟨⟨Z507,(R (R (R Z7659 u24 24) u99 99) u128 128),Z507,Z507⟩,(R u16 Z1618 16),Z3512,(R (R Z6487 u24 24) u119 119)⟩,⟨(R u16 Z733 16),(R u46 (R Z2353 u38 38) 46),Z3827,(R Z6834 u111 111)⟩,⟨(R u21 (R Z1066 u5 5) 21),(R (R Z2801 u117 117) u120 120),Z4989,(R (R Z7041 u24 24) u71 71)⟩⟩,⟨⟨⟨Z161,(R (R Z7292 u119 119) u128 128),Z161,Z161⟩,(R u27 Z1402 27),Z3322,(R Z6093 u119 119)⟩,⟨⟨(R u16 Z570 16),(R Z7731 u128 128),(R u16 Z570 16),(R u16 Z570 16)⟩,(R Z1737 u38 38),Z3589,(R (R Z6599 u99 99) u128 128)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u121 Z2516 121),Z3866,(R Z6881 u119 119)⟩,⟨Z1136,(R u121 Z2933 121),Z5139,(R (R Z7067 u71 71) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z7126 u71 71) u119 119),(R u1 Z11 1),(R u1 Z11 1)⟩,Z1239,(R u121 Z2982 121),(R Z5466 u100 100)⟩,⟨⟨(R (R Z296 u69 69) u102 102),Z7512,(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,Z1524,Z3390,(R Z6159 u71 71)⟩,⟨(R u46 (R u16 Z675 16) 46),(R u46 Z2122 46),Z3670,(R Z6737 u71 71)⟩,⟨Z932,Z2594,(R (R Z4789 u8 8) u100 100),(R Z6930 u119 119)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z7172 u71 71) u119 119) u128 128),(R u1 Z40 1),(R u1 Z40 1)⟩,Z1324,(R u57 Z3112 57),(R Z5748 u120 120)⟩,⟨⟨(R u65 Z437 65),(R Z7633 u24 24),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u27 Z1570 27),Z3449,Z6250⟩,⟨Z705,(R u108 Z2255 108),Z3776,(R Z6774 u111 111)⟩,⟨(R (R Z1015 u24 24) u52 52),(R u37 (R u21 Z2720 21) 37),(R Z4881 u8 8),(R Z6999 u119 119)⟩⟩,⟨⟨⟨Z88,(R Z7252 u111 111),Z88,Z88⟩,(R u91 Z1385 91),(R Z3209 u110 110),(R Z6026 u128 128)⟩,⟨⟨(R u27 Z515 27),(R (R Z7685 u24 24) u119 119),(R u27 Z515 27),(R u27 Z515 27)⟩,Z1643,Z3521,Z6522⟩,⟨(R (R Z773 u80 80) u111 111),Z2389,Z3832,(R Z6839 u99 99)⟩,⟨(R u21 Z1101 21),Z2811,(R Z5025 u120 120),(R (R Z7048 u71 71) u111 111)⟩⟩,⟨⟨⟨(R Z166 u8 8),(R (R Z7338 u24 24) u111 111),(R Z166 u8 8),(R Z166 u8 8)⟩,(R u91 Z1423 91),Z3339,(R Z6102 u71 71)⟩,⟨⟨Z605,(R (R Z7761 u111 111) u119 119),Z605,Z605⟩,(R (R Z1763 u97 97) u102 102),Z3613,(R (R Z6684 u111 111) u119 119)⟩,⟨Z883,Z2551,Z3883,(R Z6887 u71 71)⟩,⟨Z1140,(R u121 Z2940 121),(R Z5155 u100 100),(R (R Z7086 u71 71) u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z7134 u71 71),(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1251 u120 120),(R u57 (R u27 Z3014 27) 57),Z5533⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),(R Z7520 u119 119),(R (R (R Z322 u5 5) u8 8) u39 39),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,Z1538,Z3413,(R (R Z6167 u71 71) u128 128)⟩,⟨(R u16 Z682 16),(R Z2141 u44 44),Z3742,(R (R Z6746 u71 71) u119 119)⟩,⟨(R u27 Z941 27),(R u116 Z2675 116),(R Z4811 u8 8),(R (R Z6973 u24 24) u99 99)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z7212,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1354,Z3158,Z5954⟩,⟨⟨Z480,(R (R Z7641 u24 24) u119 119),Z480,Z480⟩,(R u91 Z1585 91),Z3475,Z6389⟩,⟨(R (R Z721 u80 80) u110 110),(R u108 (R Z2271 u100 100) 108),Z3789,Z6803⟩,⟨Z1027,Z2764,(R Z4901 u8 8),(R (R Z7007 u99 99) u119 119)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z7260 u99 99) u111 111),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u91 Z1392 91),(R (R (R Z3258 u111 111) u119 119) u128 128),Z6038⟩,⟨⟨Z534,(R Z7696 u128 128),Z534,Z534⟩,(R u37 (R u1 Z1666 1) 37),Z3543,(R Z6529 u128 128)⟩,⟨(R u16 Z783 16),(R Z2406 u39 39),Z3839,(R Z6847 u128 128)⟩,⟨(R u21 Z1105 21),Z2821,(R Z5078 u100 100),(R Z7054 u71 71)⟩⟩,⟨⟨⟨(R Z191 u100 100),(R Z7357 u111 111),(R Z191 u100 100),(R Z191 u100 100)⟩,(R u21 Z1455 21),Z3353,(R Z6114 u71 71)⟩,⟨⟨Z618,(R (R (R Z7789 u99 99) u111 111) u119 119),Z618,Z618⟩,Z1822,Z3633,(R Z6713 u71 71)⟩,⟨Z896,(R Z2563 u52 52),(R (R Z4741 u8 8) u100 100),(R (R Z6892 u71 71) u99 99)⟩,⟨Z1148,(R u121 Z2945 121),Z5177,(R (R Z7094 u71 71) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z7142 u71 71) u99 99),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u57 (R u27 Z1267 27) 57),(R u121 (R u91 Z3040 91) 121),(R (R Z5547 u100 100) u120 120)⟩,⟨⟨Z391,Z7528,Z391,Z391⟩,Z1543,Z3420,(R Z6198 u99 99)⟩,⟨(R u46 (R u16 Z686 16) 46),(R u108 Z2159 108),Z3747,Z6753⟩,⟨(R u91 Z977 91),(R (R u116 (R Z2696 u100 100) 116) u120 120),(R Z4836 u8 8),(R (R Z6981 u24 24) u128 128)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z7228 u24 24),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1358,Z3173,Z5974⟩,⟨⟨Z485,(R (R Z7650 u24 24) u119 119),Z485,Z485⟩,(R u91 Z1592 91),Z3495,(R (R Z6473 u24 24) u111 111)⟩,⟨(R u16 Z728 16),(R u46 (R u37 Z2285 37) 46),Z3814,(R (R Z6824 u24 24) u111 111)⟩,⟨(R u116 Z1033 116),(R Z2778 u38 38),Z4954,(R (R Z7030 u111 111) u128 128)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z7285 u111 111) u119 119),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u27 Z1398 27),Z3279,(R Z6066 u99 99)⟩,⟨⟨(R u91 Z555 91),(R Z7724 u111 111),(R u91 Z555 91),(R u91 Z555 91)⟩,Z1712,Z3574,(R Z6590 u99 99)⟩,⟨(R u16 (R Z801 u8 8) 16),(R u16 Z2445 16),Z3860,(R (R Z6855 u99 99) u128 128)⟩,⟨Z1132,(R u57 Z2916 57),Z5120,(R (R Z7059 u71 71) u99 99)⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R (R Z7391 u111 111) u128 128),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,(R Z1494 u85 85),Z3375,(R Z6125 u71 71)⟩,⟨(R Z643 u5 5),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39),Z3641,(R Z6726 u111 111)⟩,⟨Z906,(R u116 Z2579 116),(R Z4759 u8 8),(R (R Z6900 u71 71) u128 128)⟩,⟨(R (R (R Z1197 u71 71) u85 85) u119 119),(R u57 Z2952 57),Z5234,(R (R (R Z7113 u24 24) u71 71) u111 111)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z7119 u71 71) u99 99),(R u1 Z6 1),(R u1 Z6 1)⟩,Z1229,(R u121 Z2978 121),Z5361⟩,⟨⟨Z290,(R (R Z7507 u24 24) u111 111),Z290,Z290⟩,Z1507,Z3384,(R (R Z6152 u71 71) u111 111)⟩,⟨(R u16 Z672 16),(R u121 Z2106 121),Z3663,(R Z6732 u71 71)⟩,⟨Z920,Z2585,(R Z4779 u8 8),(R Z6916 u128 128)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z7166 u71 71) u111 111) u128 128),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u121 (R u91 Z1295 91) 121),(R u116 (R u108 Z3098 108) 116),Z5636⟩,⟨⟨(R u1 Z408 1),(R (R Z7559 u111 111) u119 119),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u27 Z1558 27),Z3443,Z6223⟩,⟨(R u46 Z691 46),(R Z2193 u44 44),Z3756,(R Z6763 u128 128)⟩,⟨Z1003,(R u37 (R u21 Z2710 21) 37),(R (R Z4866 u8 8) u100 100),(R Z6992 u99 99)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z7243 u111 111),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u91 Z1381 91),(R Z3206 u128 128),Z6018⟩,⟨⟨Z509,(R (R Z7679 u24 24) u111 111),Z509,Z509⟩,(R u16 Z1622 16),Z3515,(R (R Z6489 u24 24) u128 128)⟩,⟨(R u16 Z734 16),(R u46 (R Z2354 u38 38) 46),Z3828,Z6836⟩,⟨(R u21 (R Z1067 u5 5) 21),(R (R (R Z2802 u102 102) u117 117) u120 120),Z5006,(R Z7042 u71 71)⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z7315 u111 111),(R Z162 u8 8),(R Z162 u8 8)⟩,(R u27 Z1403 27),Z3326,(R Z6094 u119 119)⟩,⟨⟨(R u16 Z576 16),(R (R Z7732 u119 119) u128 128),(R u16 Z576 16),(R u16 Z576 16)⟩,(R (R (R Z1759 u97 97) u100 100) u102 102),Z3598,(R Z6678 u111 111)⟩,⟨(R u21 (R u1 Z849 1) 21),(R u121 Z2529 121),Z3868,(R Z6882 u128 128)⟩,⟨Z1137,(R u121 Z2934 121),Z5142,(R (R Z7083 u24 24) u71 71)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z7127 u71 71) u128 128),(R u1 Z15 1),(R u1 Z15 1)⟩,Z1241,Z2998,(R (R Z5469 u100 100) u120 120)⟩,⟨⟨(R (R Z297 u69 69) u102 102),(R Z7513 u99 99),(R (R Z297 u69 69) u102 102),(R (R Z297 u69 69) u102 102)⟩,Z1525,Z3403,(R (R Z6162 u71 71) u119 119)⟩,⟨(R u46 Z678 46),(R u46 Z2134 46),Z3708,(R Z6738 u71 71)⟩,⟨Z933,Z2613,(R Z4797 u8 8),(R Z6954 u111 111)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z7204,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1331,(R u57 Z3116 57),(R (R Z5770 u100 100) u120 120)⟩,⟨⟨(R u65 Z450 65),(R (R Z7634 u24 24) u99 99),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u27 Z1571 27),Z3469,(R Z6274 u111 111)⟩,⟨Z714,(R u108 Z2261 108),Z3780,Z6795⟩,⟨Z1018,Z2753,(R Z4892 u8 8),(R Z7000 u128 128)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z7254,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u91 Z1387 91),(R (R Z3210 u110 110) u128 128),(R Z6030 u71 71)⟩,⟨⟨(R u27 Z518 27),(R (R Z7686 u24 24) u128 128),(R u27 Z518 27),(R u27 Z518 27)⟩,(R (R Z1655 u80 80) u128 128),Z3522,Z6523⟩,⟨(R (R (R Z774 u71 71) u80 80) u111 111),Z2392,Z3833,(R Z6843 u111 111)⟩,⟨(R u21 Z1102 21),Z2813,Z5065,(R Z7050 u71 71)⟩⟩,⟨⟨⟨(R Z167 u8 8),(R (R Z7341 u24 24) u119 119),(R Z167 u8 8),(R Z167 u8 8)⟩,(R u91 Z1424 91),Z3341,(R Z6104 u71 71)⟩,⟨⟨(R u108 Z606 108),(R (R Z7762 u111 111) u128 128),(R u108 Z606 108),(R u108 Z606 108)⟩,Z1773,Z3619,(R (R Z6686 u111 111) u128 128)⟩,⟨Z885,Z2558,Z4139,(R (R Z6889 u24 24) u71 71)⟩,⟨Z1141,(R u121 Z2941 121),(R Z5161 u120 120),(R (R Z7090 u71 71) u111 111)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z7135 u71 71) u119 119),(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1252 u120 120),(R u57 (R u27 Z3015 27) 57),Z5536⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),(R Z7521 u128 128),(R (R (R Z323 u5 5) u8 8) u39 39),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,Z1539,Z3415,Z6178⟩,⟨(R u16 Z683 16),(R u108 Z2145 108),Z3743,(R (R Z6747 u71 71) u128 128)⟩,⟨(R u27 Z945 27),(R u116 Z2682 116),(R (R Z4816 u8 8) u100 100),(R (R Z6977 u24 24) u111 111)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z7213 u119 119),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1355,(R u46 Z3161 46),(R Z5958 u71 71)⟩,⟨⟨Z481,(R (R Z7642 u24 24) u128 128),Z481,Z481⟩,(R u91 Z1586 91),Z3488,Z6391⟩,⟨(R (R Z723 u80 80) u110 110),(R u108 (R Z2273 u100 100) 108),Z3792,(R Z6804 u119 119)⟩,⟨(R u116 Z1028 116),Z2768,(R Z4903 u8 8),(R (R Z7008 u99 99) u128 128)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z7262 u99 99),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u91 Z1393 91),(R (R Z3260 u111 111) u128 128),Z6040⟩,⟨⟨(R u91 Z544 91),(R (R Z7700 u99 99) u111 111),(R u91 Z544 91),(R u91 Z544 91)⟩,(R u37 (R u1 Z1672 1) 37),Z3566,(R Z6531 u128 128)⟩,⟨(R u16 Z784 16),Z2435,Z3840,(R (R Z6851 u99 99) u111 111)⟩,⟨Z1112,Z2861,Z5086,(R (R Z7056 u24 24) u71 71)⟩⟩,⟨⟨⟨(R Z192 u100 100),(R Z7367 u99 99),(R Z192 u100 100),(R Z192 u100 100)⟩,(R u21 Z1456 21),Z3359,(R Z6115 u71 71)⟩,⟨⟨(R Z639 u5 5),(R (R Z7846 u111 111) u119 119),(R Z639 u5 5),(R Z639 u5 5)⟩,(R (R (R Z1839 u40 40) u44 44) u52 52),Z3635,Z6714⟩,⟨Z898,(R u116 Z2568 116),(R Z4749 u8 8),(R (R Z6896 u71 71) u111 111)⟩,⟨(R u21 Z1164 21),(R u57 Z2949 57),Z5181,(R (R Z7107 u24 24) u71 71)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z7143 u71 71) u99 99) u119 119),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u57 (R u27 Z1269 27) 57),(R u121 (R u91 Z3041 91) 121),(R Z5550 u100 100)⟩,⟨⟨(R u104 Z392 104),(R Z7530 u128 128),(R u104 Z392 104),(R u104 Z392 104)⟩,Z1544,Z3425,(R Z6213 u111 111)⟩,⟨(R u46 (R u16 Z687 16) 46),(R Z2168 u110 110),Z3749,Z6754⟩,⟨(R u91 Z980 91),(R (R u116 (R Z2698 u100 100) 116) u120 120),(R Z4847 u8 8),(R Z6987 u111 111)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z7233 u24 24) u111 111),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u27 Z1377 27),(R u46 Z3174 46),Z5986⟩,⟨⟨Z497,(R (R Z7651 u24 24) u128 128),Z497,Z497⟩,(R u91 Z1596 91),Z3496,(R (R Z6474 u24 24) u111 111)⟩,⟨(R u16 Z729 16),(R u37 Z2291 37),Z3816,(R (R Z6827 u24 24) u119 119)⟩,⟨(R u116 Z1034 116),(R Z2779 u38 38),Z4955,(R (R Z7036 u119 119) u128 128)⟩⟩,⟨⟨⟨(R (R Z139 u71 71) u99 99),(R (R Z7286 u111 111) u128 128),(R (R Z139 u71 71) u99 99),(R (R Z139 u71 71) u99 99)⟩,(R u27 Z1399 27),Z3282,(R Z6081 u111 111)⟩,⟨⟨(R u91 Z558 91),(R (R Z7725 u111 111) u119 119),(R u91 Z558 91),(R u91 Z558 91)⟩,Z1726,Z3575,(R (R Z6593 u99 99) u119 119)⟩,⟨(R u16 (R Z803 u8 8) 16),(R u46 (R u16 Z2451 16) 46),Z3861,(R Z6875 u111 111)⟩,⟨Z1133,(R u57 Z2929 57),Z5121,(R (R Z7063 u71 71) u111 111)⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),(R Z7395 u119 119),(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,(R Z1495 u85 85),Z3376,(R Z6130 u71 71)⟩,⟨(R (R Z666 u69 69) u109 109),(R u104 (R u103 Z2046 103) 104),Z3642,Z6728⟩,⟨Z907,(R u116 Z2580 116),(R Z4762 u8 8),Z6901⟩,⟨(R (R (R Z1198 u71 71) u85 85) u119 119),(R u57 Z2954 57),Z5266,(R (R Z7115 u24 24) u71 71)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z7123 u71 71) u111 111),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1230,(R u121 Z2979 121),(R Z5363 u100 100)⟩,⟨⟨(R Z294 u69 69),(R (R Z7510 u24 24) u119 119),(R Z294 u69 69),(R Z294 u69 69)⟩,Z1510,Z3385,(R Z6157 u71 71)⟩,⟨(R u16 Z673 16),(R (R Z2112 u97 97) u109 109),Z3666,(R Z6734 u71 71)⟩,⟨Z930,Z2586,(R (R Z4780 u8 8) u120 120),Z6922⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z7170 u71 71) u119 119),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u121 (R u91 Z1296 91) 121),(R u57 Z3106 57),(R (R Z5713 u100 100) u120 120)⟩,⟨⟨(R u1 Z411 1),(R Z7564 u119 119),(R u1 Z411 1),(R u1 Z411 1)⟩,(R u27 Z1560 27),Z3446,(R Z6225 u119 119)⟩,⟨Z702,(R Z2194 u44 44),Z3757,Z6765⟩,⟨(R (R Z1011 u24 24) u52 52),(R u37 (R u21 Z2716 21) 37),(R (R Z4872 u8 8) u120 120),(R Z6996 u111 111)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z7246 u119 119),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u91 Z1383 91),(R (R Z3207 u110 110) u128 128),(R Z6021 u119 119)⟩,⟨⟨Z510,(R (R (R Z7680 u24 24) u111 111) u119 119),Z510,Z510⟩,(R Z1628 u24 24),Z3517,(R (R Z6491 u24 24) u128 128)⟩,⟨Z739,(R u46 (R Z2355 u38 38) 46),Z3829,(R Z6837 u119 119)⟩,⟨Z1095,(R (R (R Z2803 u102 102) u117 117) u120 120),(R Z5008 u120 120),(R Z7043 u71 71)⟩⟩,⟨⟨⟨(R Z163 u8 8),Z7317,(R Z163 u8 8),(R Z163 u8 8)⟩,(R u91 Z1421 91),Z3327,(R Z6096 u119 119)⟩,⟨⟨(R Z589 u44 44),(R (R Z7739 u99 99) u119 119),(R Z589 u44 44),(R Z589 u44 44)⟩,(R (R (R Z1760 u97 97) u100 100) u102 102),Z3602,(R Z6679 u111 111)⟩,⟨(R u65 Z859 65),Z2541,Z3875,(R Z6884 u71 71)⟩,⟨Z1138,(R u121 Z2938 121),Z5146,(R Z7084 u71 71)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z7128 u71 71) u99 99),(R u1 Z16 1),(R u1 Z16 1)⟩,(R Z1249 u120 120),(R u57 (R u27 Z3003 27) 57),(R Z5471 u100 100)⟩,⟨⟨(R (R Z298 u69 69) u102 102),(R Z7517 u111 111),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,Z1526,Z3407,(R (R Z6165 u71 71) u128 128)⟩,⟨(R u46 Z680 46),(R u46 Z2135 46),Z3718,(R (R Z6743 u71 71) u111 111)⟩,⟨Z934,(R Z2616 u52 52),(R Z4800 u8 8),(R Z6971 u24 24)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z7205,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1350,(R u121 Z3138 121),(R (R Z5775 u100 100) u120 120)⟩,⟨⟨Z459,(R (R Z7638 u24 24) u111 111),Z459,Z459⟩,(R u91 Z1580 91),Z3470,(R Z6366 u99 99)⟩,⟨(R (R Z719 u80 80) u110 110),(R u108 Z2262 108),Z3786,Z6796⟩,⟨(R u116 Z1022 116),Z2758,(R Z4896 u8 8),(R (R Z7004 u99 99) u111 111)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z7255 u119 119),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u91 Z1388 91),Z3219,(R Z6031 u71 71)⟩,⟨⟨(R u27 Z522 27),(R (R (R Z7687 u24 24) u119 119) u128 128),(R u27 Z522 27),(R u27 Z522 27)⟩,(R (R Z1656 u80 80) u128 128),Z3524,Z6524⟩,⟨(R (R (R Z775 u71 71) u80 80) u111 111),Z2401,Z3835,Z6845⟩,⟨(R u21 Z1103 21),Z2815,Z5066,(R (R Z7051 u71 71) u119 119)⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R Z7342 u24 24) u128 128),(R Z189 u100 100),(R Z189 u100 100)⟩,(R u91 Z1426 91),Z3351,(R Z6106 u71 71)⟩,⟨⟨(R u108 Z611 108),(R (R Z7768 u119 119) u128 128),(R u108 Z611 108),(R u108 Z611 108)⟩,(R Z1787 u39 39),Z3620,(R Z6701 u119 119)⟩,⟨Z887,Z2560,Z4183,(R Z6890 u71 71)⟩,⟨(R Z1142 u85 85),(R u121 Z2943 121),Z5165,(R Z7092 u71 71)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z7136 u71 71) u128 128),(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1253 u120 120),(R u121 (R u91 Z3029 91) 121),Z5540⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),(R Z7522 u99 99),(R (R (R Z324 u5 5) u8 8) u39 39),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,Z1540,Z3417,Z6179⟩,⟨(R u46 (R u16 Z684 16) 46),(R u108 Z2157 108),Z3745,Z6748⟩,⟨(R u27 Z954 27),(R u116 Z2688 116),(R Z4824 u8 8),(R Z6979 u24 24)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z7214 u128 128),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1356,(R u46 Z3166 46),Z5962⟩,⟨⟨Z482,(R (R Z7643 u24 24) u99 99),Z482,Z482⟩,(R u91 Z1590 91),Z3489,(R Z6393 u119 119)⟩,⟨Z724,(R u46 (R u37 Z2278 37) 46),Z3810,(R Z6818 u24 24)⟩,⟨Z1029,(R Z2774 u38 38),Z4908,(R Z7028 u111 111)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z7263 u99 99) u119 119),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u27 Z1395 27),(R (R (R Z3262 u111 111) u119 119) u128 128),Z6046⟩,⟨⟨(R u91 Z550 91),(R Z7702 u99 99),(R u91 Z550 91),(R u91 Z550 91)⟩,(R u37 (R u1 Z1677 1) 37),Z3568,(R Z6561 u119 119)⟩,⟨(R u16 (R Z799 u8 8) 16),(R u46 Z2438 46),Z3854,(R Z6853 u99 99)⟩,⟨Z1113,(R (R (R Z2882 u24 24) u40 40) u52 52),(R Z5092 u100 100),(R Z7057 u71 71)⟩⟩,⟨⟨⟨(R Z193 u100 100),(R Z7389 u111 111),(R Z193 u100 100),(R Z193 u100 100)⟩,Z1470,Z3372,(R (R Z6121 u24 24) u71 71)⟩,⟨⟨(R Z640 u5 5),(R (R (R Z7848 u111 111) u119 119) u128 128),(R Z640 u5 5),(R Z640 u5 5)⟩,(R u37 Z1883 37),Z3637,(R Z6719 u24 24)⟩,⟨Z901,Z2573,(R Z4751 u8 8),(R Z6898 u71 71)⟩,⟨Z1167,(R u57 Z2950 57),Z5230,(R (R Z7108 u24 24) u71 71)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R Z7144 u71 71) u99 99) u128 128),(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,(R u57 (R u27 Z1270 27) 57),(R Z3074 u52 52),(R Z5598 u100 100)⟩,⟨⟨(R u104 Z395 104),(R (R Z7534 u99 99) u111 111),(R u104 Z395 104),(R u104 Z395 104)⟩,Z1545,Z3433,(R Z6214 u111 111)⟩,⟨Z688,Z2170,Z3750,(R Z6759 u111 111)⟩,⟨(R u91 Z982 91),(R (R u116 (R Z2699 u100 100) 116) u120 120),(R Z4857 u8 8),Z6989⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z7236 u24 24) u119 119),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u91 Z1378 91),(R u46 Z3178 46),(R Z5993 u99 99)⟩,⟨⟨Z504,(R (R (R Z7655 u24 24) u99 99) u111 111),Z504,Z504⟩,(R u91 Z1598 91),Z3508,(R (R Z6485 u24 24) u119 119)⟩,⟨(R u16 Z731 16),(R u46 (R Z2350 u38 38) 46),Z3817,(R (R Z6828 u24 24) u128 128)⟩,⟨(R u21 Z1057 21),Z2797,Z4964,(R Z7037 u71 71)⟩⟩,⟨⟨⟨Z141,(R Z7290 u119 119),Z141,Z141⟩,(R u27 Z1400 27),Z3317,(R Z6082 u111 111)⟩,⟨⟨Z565,(R (R Z7726 u111 111) u128 128),Z565,Z565⟩,(R Z1734 u38 38),Z3578,(R (R Z6594 u99 99) u119 119)⟩,⟨Z830,(R u57 Z2490 57),Z3862,(R (R Z6876 u111 111) u119 119)⟩,⟨Z1134,(R u121 Z2931 121),Z5132,(R Z7065 u71 71)⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),(R (R Z7397 u119 119) u128 128),(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,Z1500,Z3378,(R Z6132 u71 71)⟩,⟨(R (R Z669 u69 69) u109 109),(R (R u104 (R (R Z2063 u100 100) u102 102) 104) u120 120),Z3645,(R Z6729 u119 119)⟩,⟨Z908,(R u116 Z2582 116),(R Z4766 u8 8),(R Z6912 u111 111)⟩,⟨(R (R Z1199 u71 71) u119 119),(R u57 Z2955 57),(R (R Z5273 u100 100) u120 120),(R (R (R Z7116 u24 24) u71 71) u119 119)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15246 ok15246)
