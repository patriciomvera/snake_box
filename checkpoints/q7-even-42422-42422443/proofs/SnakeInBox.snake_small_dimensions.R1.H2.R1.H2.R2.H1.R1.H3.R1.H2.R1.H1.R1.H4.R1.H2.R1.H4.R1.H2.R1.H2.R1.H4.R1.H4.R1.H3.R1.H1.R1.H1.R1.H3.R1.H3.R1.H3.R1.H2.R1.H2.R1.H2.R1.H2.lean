import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s24483 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 6641584557038233780252) (lf 57349) (lf 57349)) (node (lf 132504104607889) (lf 8781370829800298774536) (lf 132504104607889) (lf 132504104607889)) (lf 140202833862871) (lf 140204578824415)) (node (node (lf 12147957907) (lf 1117024661869101120) (lf 12147957907) (lf 12147957907)) (node (lf 68723570860061) (lf 1044919782925107226) (lf 68723570860061) (lf 68723570860061)) (lf 131407277777095) (lf 3490073)) (node (node (lf 10805813403) (lf 135800021286938) (lf 10805813403) (lf 10805813403)) (node (lf 127007083520135) (lf 96762392444976) (lf 127007083520135) (lf 127007083520135)) (lf 9298240007368016167084) (lf 3162463)) (node (node (lf 11745435815) (lf 140749501890620) (lf 11745435815) (lf 11745435815)) (node (lf 122609976533143) (lf 1153030364848586822) (lf 122609976533143) (lf 122609976533143)) (lf 16712114357) (lf 109961632940060))) (node (node (node (lf 10134560903) (lf 131954818400286) (lf 10134560903) (lf 10134560903)) (node (lf 516153) (lf 1062924286098374664) (lf 516153) (lf 516153)) (lf 53332689952801) (lf 14167680482238421467232)) (node (node (lf 10671562903) (lf 1080981572540874836) (lf 10671562903) (lf 10671562903)) (node (lf 8523341883) (lf 8781641055673546145818) (lf 8523341883) (lf 8523341883)) (lf 13282196222757368004648) (lf 3457327)) (node (node (lf 122606352326807) (lf 1112510064977739808) (lf 122606352326807) (lf 122606352326807)) (node (lf 1695949) (lf 1044931877553176624) (lf 1695949) (lf 1695949)) (lf 132507191861423) (lf 3211631)) (node (node (lf 11879653513) (lf 135804450734160) (lf 11879653513) (lf 11879653513)) (node (lf 1549304248285167640) (lf 1044957166320730192) (lf 1549304248285167640) (lf 1549304248285167640)) (lf 113643749955258445950943288) (lf 109963243552820))) (node (node (node (lf 92919001391241) (lf 9371810772940340330536) (lf 92919001391241) (lf 92919001391241)) (node (lf 4362543157) (lf 8781641045777941495816) (lf 4362543157) (lf 4362543157)) (lf 140752589668572) (lf 141304224686273)) (node (node (lf 10805780617) (lf 1144050660901109880) (lf 10805780617) (lf 10805780617)) (node (lf 35738221944865) (lf 891800691847692320) (lf 35738221944865) (lf 35738221944865)) (lf 136904835670185) (lf 3522875)) (node (node (lf 10625756967207516209176) (lf 1112510066051481648) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 7449731143) (lf 990900775847247932) (lf 7449731143) (lf 7449731143)) (lf 132507057856689) (lf 3539325)) (node (node (lf 1450157) (lf 140746078945331) (lf 1450157) (lf 1450157)) (node (lf 1810525) (lf 8781695136252470034526) (lf 1810525) (lf 1810525)) (lf 17114816747) (lf 16107765904))) (node (node (node (lf 148439304618014) (lf 1080981569856520236) (lf 148439304618014) (lf 148439304618014)) (node (lf 16711622825) (lf 8191075029336124031002) (lf 16711622825) (lf 16711622825)) (lf 1876195) (lf 3178761)) (node (node (lf 837756402579759250) (lf 1112510063367127048) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1153027619828400288) (lf 1062937480238071840) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 16846282987) (lf 3244363)) (node (node (lf 8265006124671624773784) (lf 120952453562419) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 14430134419) (lf 1153042459476590652) (lf 14430134419) (lf 14430134419)) (lf 2056403) (lf 1134999473396146216)) (node (node (lf 16040583343) (lf 6493947543058389352456) (lf 16040583343) (lf 16040583343)) (lf 139103322218701) (lf 139104664527069) (lf 1080958478769815576)))) (node (node (node (node (lf 548871) (lf 9297915703657241051164) (lf 548871) (lf 548871)) (node (lf 8855301943827363070096) (lf 792708306576998408) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 9371954918371161129118) (lf 9445881521099733975230)) (node (node (lf 14295670931) (lf 131955758268502) (lf 14295670931) (lf 14295670931)) (node (lf 68723839311901) (lf 891797393983979546) (lf 68723839311901) (lf 68723839311901)) (lf 131407143297191) (lf 3326235)) (node (node (lf 120957017759898) (lf 135800021450778) (lf 120957017759898) (lf 120957017759898)) (node (lf 1035945575462789254) (lf 1062946276330930224) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 9298240007367613317292) (lf 3391845)) (node (node (lf 15503515783) (lf 108859637760070) (lf 15503515783) (lf 15503515783)) (node (lf 1108007568553853078) (lf 9445723866517553774662) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 16443547829) (lf 864777999537930270))) (node (node (node (lf 13356032135) (lf 9150395800859894513704) (lf 13356032135) (lf 13356032135)) (node (lf 1515699) (lf 8117459179931387346952) (lf 1515699) (lf 1515699)) (lf 6510321697) (lf 141304359002353)) (node (node (lf 10671546503) (lf 1080987070233313366) (lf 10671546503) (lf 10671546503)) (node (lf 12953575599) (lf 8781695098869074690074) (lf 12953575599) (lf 12953575599)) (lf 128108608659625) (lf 3211569)) (node (node (lf 999887088878043286) (lf 1071944679626792992) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 1925327) (lf 8191345257408394657840) (lf 1925327) (lf 1925327)) (lf 9372026984762366017710) (lf 3391859)) (node (node (lf 101716705222793) (lf 135804584968272) (lf 101716705222793) (lf 101716705222793)) (node (lf 8255152219) (lf 1062977062656868432) (lf 8255152219) (lf 8255152219)) (lf 1153058410315284664) (lf 1116991673299042356))) (node (node (node (lf 900803498022609030) (lf 1117002670025932840) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 4362543129) (lf 8781650052977196253192) (lf 4362543129) (lf 4362543129)) (lf 140752589652128) (lf 141303419248833)) (node (node (lf 828750302635278472) (lf 1112473779482869768) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 96718788228421268288241696) (lf 1044923081459990560) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 9150634525732254580904) (lf 3408193)) (node (node (lf 123705863954577) (lf 1112516663121346608) (lf 123705863954577) (lf 123705863954577)) (node (lf 14966972615) (lf 1071965570347876412) (lf 14966972615) (lf 14966972615)) (lf 1153054011731837104) (lf 3441023)) (node (node (lf 1433647) (lf 1062970470351863900) (lf 1433647) (lf 1433647)) (lf 12839492374438441861204) (lf 2072701) (lf 131956428898400))) (node (node (node (lf 11812348040) (lf 8265006135112823734324) (lf 11812348040) (lf 11812348040)) (node (lf 94905178124558541550665754) (lf 792718200839471130) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1908965) (lf 3178765)) (node (node (lf 1286173) (lf 1062947927477813256) (lf 1286173) (lf 1286173)) (node (lf 15369674953) (lf 8560280130087163756576) (lf 15369674953) (lf 15369674953)) (lf 1941613) (lf 3211601)) (node (node (lf 12148121769) (lf 122052099407923) (lf 12148121769) (lf 12148121769)) (node (lf 7852499029) (lf 1153043558988234812) (lf 7852499029) (lf 7852499029)) (lf 1728691) (lf 711652313672171544)) (node (node (lf 35737416622121) (lf 8191047997842755108872) (lf 35737416622121) (lf 35737416622121)) (lf 139103053652125) (lf 1139548161054703836) (lf 963880281621315608)))) (node (node (node (node (lf 1196166) (lf 8265096193911231774748) (lf 1196166) (lf 1196166)) (node (lf 417827) (lf 8707655911099364409352) (lf 417827) (lf 417827)) (lf 6510338141) (lf 70927023841401)) (node (node (lf 14295670941) (lf 1035953272043389028) (lf 14295670941) (lf 14295670941)) (node (lf 95509714830349899919622172) (lf 999883785980477466) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 9076870068535266164902) (lf 3522847)) (node (node (lf 4228128799) (lf 1112518860668239898) (lf 4228128799) (lf 4228128799)) (node (lf 128106595147913) (lf 8117459201921619902512) (lf 128106595147913) (lf 128106595147913)) (lf 13503584176538450182222) (lf 3178857)) (node (node (lf 57728186064937) (lf 1112510067527876678) (lf 57728186064937) (lf 57728186064937)) (node (lf 8120967255) (lf 8707908146763358076998) (lf 8120967255) (lf 8120967255)) (lf 974951) (lf 1116979578671136798))) (node (node (node (lf 1188963496369373188) (lf 8264979106917989695528) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1466535) (lf 990866690986868744) (lf 1466535) (lf 1466535)) (lf 8657838161) (lf 141304358969537)) (node (node (lf 1253401) (lf 1117024664016584800) (lf 1253401) (lf 1253401)) (node (lf 12819325087) (lf 7305703374689027883040) (lf 12819325087) (lf 12819325087)) (lf 136904835915945) (lf 3506485)) (node (node (lf 1318945) (lf 135801497681968) (lf 1318945) (lf 1318945)) (node (lf 1941709) (lf 8707863098672456384560) (lf 1941709) (lf 1941709)) (lf 9372022478413690945710) (lf 3408249)) (node (node (lf 15704899756) (lf 135805256138832) (lf 15704899756) (lf 15704899756)) (node (lf 14832853203) (lf 1153051255569743952) (lf 14832853203) (lf 14832853203)) (lf 8389615723) (lf 954868683783176256))) (node (node (node (lf 3020136453) (lf 1080990365681238056) (lf 3020136453) (lf 3020136453)) (node (lf 12953526453) (lf 8781713103371979554824) (lf 12953526453) (lf 12953526453)) (lf 15772475619) (lf 9482770504547611443392)) (node (node (lf 50031738724379) (lf 1112485874110955528) (lf 50031738724379) (lf 50031738724379)) (node (lf 141300197744801) (lf 891800692518862880) (lf 141300197744801) (lf 141300197744801)) (lf 7449976939) (lf 3162439)) (node (node (lf 106113677893777) (lf 1071955129416925232) (lf 106113677893777) (lf 106113677893777)) (node (lf 184724396580942) (lf 127550328799292) (lf 184724396580942) (lf 184724396580942)) (lf 2056437) (lf 711654507528044572)) (node (node (lf 7449468967) (lf 1062971569863491678) (lf 7449468967) (lf 7449468967)) (lf 12839492374438441811996) (lf 70926889492541) (lf 131956831551590))) (node (node (node (lf 1204243) (lf 8265006138411358617658) (lf 1204243) (lf 1204243)) (node (lf 1126004372998078618) (lf 8191147086930162090010) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 1892455) (lf 3293453)) (node (node (lf 4093878299) (lf 1112519958971924488) (lf 4093878299) (lf 4093878299)) (node (lf 15302557900) (lf 8560289137286418513952) (lf 15302557900) (lf 15302557900)) (lf 1639370194860933164) (lf 3342673)) (node (node (lf 12081004712) (lf 135805256138812) (lf 12081004712) (lf 12081004712)) (node (lf 16443482325) (lf 1071986461069115452) (lf 16443482325) (lf 16443482325)) (lf 8389566565) (lf 131951597060120)) (node (node (lf 1369129474381430828) (lf 9445426594857286320136) (lf 1369129474381430828) (lf 1369129474381430828)) (lf 9298167940976811278492) (lf 69827243663455) (lf 8265096191712208519192)))) (node (node (node (node (lf 4764803079) (lf 1117024659453181980) (lf 4764803079) (lf 4764803079)) (node (lf 1466515) (lf 74772159889416) (lf 1466515) (lf 1466515)) (lf 6510338129) (lf 70927023808577)) (node (node (lf 116560313417874) (lf 1117019164847833190) (lf 116560313417874) (lf 116560313417874)) (node (lf 4362592303) (lf 1153006175592775706) (lf 4362592303) (lf 4362592303)) (lf 57731273498665) (lf 3277089)) (node (node (lf 86441664369572614550798358) (lf 135800423940128) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 745551) (lf 8781541988576371720240) (lf 745551) (lf 745551)) (lf 140203907735783) (lf 3260781)) (node (node (lf 11342766217) (lf 1071965570347876403) (lf 11342766217) (lf 11342766217)) (node (lf 6510256153) (lf 1044956066809086032) (lf 6510256153) (lf 6510256153)) (lf 2023655) (lf 109962706681900))) (node (node (node (lf 92918464454791) (lf 7822284270745919422504) (lf 92918464454791) (lf 92918464454791)) (node (lf 2023615) (lf 1071931485487497224) (lf 2023615) (lf 2023615)) (lf 141302345490653) (lf 141304224751857)) (node (node (lf 10330428900450345598984) (lf 1080990369707769956) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 17114325151) (lf 8560081971703559094304) (lf 17114325151) (lf 17114325151)) (lf 136904835899561) (lf 3522871)) (node (node (lf 53330676293661) (lf 98418102501424) (lf 53330676293661) (lf 53330676293661)) (node (lf 6376005711) (lf 8781713125362212110384) (lf 6376005711) (lf 6376005711)) (lf 141303419363561) (lf 3219847)) (node (node (lf 4094042157) (lf 135805524607056) (lf 4094042157) (lf 4094042157)) (node (lf 16846151899) (lf 8707908158857985982556) (lf 16846151899) (lf 16846151899)) (lf 17114833147) (lf 116561655496788))) (node (node (node (lf 147337511141380) (lf 9372080988917983051816) (lf 147337511141380) (lf 147337511141380)) (node (lf 12953526441) (lf 720660606801412122) (lf 12953526441) (lf 12953526441)) (lf 1603345245998456930) (lf 3318163)) (node (node (lf 10404369013426366930962) (lf 98415418146824) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 869299194036617376) (lf 8781541979780278698016) (lf 869299194036617376) (lf 869299194036617376)) (lf 15906726115) (lf 3293511)) (node (node (lf 123705863905425) (lf 5369200691) (lf 123705863905425) (lf 123705863905425)) (node (lf 184724396580942) (lf 999920069864292412) (lf 184724396580942) (lf 184724396580942)) (lf 2056439) (lf 131951999082526)) (node (node (lf 12819243183) (lf 1071986461069115443) (lf 12819243183) (lf 12819243183)) (lf 139103053766813) (lf 114852675792889672658288700) (lf 139654084034686))) (node (node (node (lf 1269907) (lf 131954818678848) (lf 1269907) (lf 1269907)) (node (lf 33539064504365) (lf 891797393312808986) (lf 33539064504365) (lf 33539064504365)) (lf 108203214782563847118798886) (lf 3244303)) (node (node (lf 6241394717) (lf 806241100657721370) (lf 6241394717) (lf 6241394717)) (node (lf 12027736546106338197510) (lf 8707908125872637149216) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 139104127639781) (lf 3195229)) (node (node (lf 125356406571176) (lf 135805524607036) (lf 125356406571176) (lf 125356406571176)) (node (lf 1761367) (lf 999907975236288582) (lf 1761367) (lf 1761367)) (lf 7852433461) (lf 774704907478728732)) (node (node (lf 106114751766697) (lf 720650712538939400) (lf 106114751766697) (lf 106114751766697)) (lf 69825364451359) (lf 141304358985951) (lf 9150548914451132366872))))) (node (node (node (node (node (lf 155653) (lf 6862945485923151052828) (lf 155653) (lf 155653)) (node (lf 7084346957107568115856) (lf 9445453616455050592264) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 9371954918371161194702) (lf 140203773386943)) (node (node (lf 14295441555) (lf 1135039060378615872) (lf 14295441555) (lf 14295441555)) (node (lf 35738221977629) (lf 1062934181703024666) (lf 35738221977629) (lf 35738221977629)) (lf 131407277777063) (lf 3162395)) (node (node (lf 121506840682651) (lf 891811142845382682) (lf 121506840682651) (lf 121506840682651)) (node (lf 1035945575865450695) (lf 990888681219260464) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 8855504637150434525356) (lf 3277151)) (node (node (lf 11342766215) (lf 140754065293372) (lf 11342766215) (lf 11342766215)) (node (lf 1108007568553951430) (lf 8191345269503022563398) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 16980549845) (lf 954848892573876252))) (node (node (node (lf 11208302727) (lf 6862999535715749363752) (lf 11208302727) (lf 11208302727)) (node (lf 466967) (lf 1071931485487333384) (lf 466967) (lf 466967)) (lf 70925010329633) (lf 14167680482238421270592)) (node (node (lf 14429659287) (lf 9150548947436481200212) (lf 14429659287) (lf 14429659287)) (node (lf 4228243487) (lf 9445723842328297963546) (lf 4228243487) (lf 4228243487)) (lf 1621353597059760168) (lf 3506479)) (node (node (lf 122608365609119) (lf 1044923081459916832) (lf 122608365609119) (lf 122608365609119)) (node (lf 1794253) (lf 1062946276331094064) (lf 1794253) (lf 1794253)) (lf 131407411994799) (lf 3285391)) (node (node (lf 15637815465) (lf 122052099571763) (lf 15637815465) (lf 15637815465)) (node (lf 1549304248956272664) (lf 1062971565098647632) (lf 1549304248956272664) (lf 1549304248956272664)) (lf 141303956185273) (lf 963869285968166964))) (node (node (node (lf 110511187435657) (lf 1026930677478359080) (lf 110511187435657) (lf 110511187435657)) (node (lf 3825639449) (lf 9445723832432693313544) (lf 3825639449) (lf 3825639449)) (lf 123709958095008) (lf 141303956250849)) (node (node (lf 12416458905) (lf 1144052859924365436) (lf 12416458905) (lf 12416458905)) (node (lf 70922862567473) (lf 87966299422752) (lf 70922862567473) (lf 70922862567473)) (lf 9150666052579048063176) (lf 3309885)) (node (node (lf 88521357631641) (lf 999897535378866224) (lf 88521357631641) (lf 88521357631641)) (node (lf 647239) (lf 999907975236206652) (lf 647239) (lf 647239)) (lf 141303419347121) (lf 3359103)) (node (node (lf 15906250925) (lf 140749501890640) (lf 15906250925) (lf 15906250925)) (node (lf 53332555816989) (lf 8781713150650979549278) (lf 53332555816989) (lf 53332555816989)) (lf 17114816699) (lf 136352864796792))) (node (node (node (lf 1216014783430770694) (lf 1117024660526923820) (lf 1216014783430770694) (lf 1216014783430770694)) (node (lf 16711622809) (lf 8560009910810986151962) (lf 16711622809) (lf 16711622809)) (lf 15906709733) (lf 3211529)) (node (node (lf 981871590655615122) (lf 999897532694511624) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 581699) (lf 1071944679627030560) (lf 581699) (lf 581699)) (lf 1958123) (lf 3293515)) (node (node (lf 8265006124671624773776) (lf 120958292295740) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 981902380739747986) (lf 1044957166320730172) (lf 981902380739747986) (lf 981902380739747986)) (lf 2056371) (lf 131954280783936)) (node (node (lf 1071961176731410598) (lf 693629113432489992) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 123709890863261) (lf 1153060609606975724) (lf 7084360455804573614104)))) (node (node (node (node (lf 548883) (lf 7084387479601361141788) (lf 548883) (lf 548883)) (node (lf 1466419) (lf 8117360100739585015816) (lf 1466419) (lf 1466419)) (lf 9371954918370892693662) (lf 9445881518900173848766)) (node (node (lf 12147990681) (lf 1117010368754810966) (lf 12147990681) (lf 12147990681)) (node (lf 68723570810909) (lf 8117459189826991996954) (lf 68723570810909) (lf 68723570810909)) (lf 9076870068535266394310) (lf 3375389)) (node (node (lf 1302559) (lf 990890334647713818) (lf 1302559) (lf 1302559)) (node (lf 1035945575865442438) (lf 1071953475719888944) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 1957999) (lf 3408231)) (node (node (lf 1035923583082487942) (lf 135802974240838) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 6510272597) (lf 8707863110767084290118) (lf 6510272597) (lf 6510272597)) (lf 16443416757) (lf 954849992085504030))) (node (node (node (lf 891803995751907463) (lf 9297969753449839362088) (lf 891803995751907463) (lf 891803995751907463)) (node (lf 1564857) (lf 8191246156226359771144) (lf 1564857) (lf 1564857)) (lf 70925010313297) (lf 141304359002337)) (node (node (lf 14429708439) (lf 9150593984532266614870) (lf 14429708439) (lf 14429708439)) (node (lf 12953575583) (lf 8781713113267584204826) (lf 12953575583) (lf 12953575583)) (lf 132506789404873) (lf 3309873)) (node (node (lf 999903581619609754) (lf 1071955128343183392) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 1925339) (lf 8560280138883256778800) (lf 1925339) (lf 1925339)) (lf 8855513644349823500462) (lf 3539315)) (node (node (lf 128105521160329) (lf 127550328799283) (lf 128105521160329) (lf 128105521160329)) (node (lf 6241869851) (lf 1071984262045827152) (lf 6241869851) (lf 6241869851)) (lf 1121531563521933496) (lf 864793392700719162))) (node (node (node (lf 900812294115631238) (lf 9150593959243499175976) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 8120705081) (lf 9445732839631948070920) (lf 8120705081) (lf 8120705081)) (lf 6913040483) (lf 9482770506747171700960)) (node (node (lf 1269787) (lf 806232303356608520) (lf 1269787) (lf 1269787)) (node (lf 96718788228421268288176160) (lf 1062937480237908000) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 9150666052579047833768) (lf 3440961)) (node (node (lf 88521223381137) (lf 1062947930162167856) (lf 88521223381137) (lf 88521223381137)) (node (lf 16040714439) (lf 1153030364848504892) (lf 16040714439) (lf 16040714439)) (lf 1153054011731804336) (lf 3277185)) (node (node (lf 3288719399) (lf 1112518865097424988) (lf 3288719399) (lf 3288719399)) (lf 12839366271999406669852) (lf 68727732019293) (lf 1117015862554853472))) (node (node (node (lf 11812470929) (lf 131954818580532) (lf 11812470929) (lf 11812470929)) (node (lf 12819325083) (lf 7305703371390492999706) (lf 12819325083) (lf 12819325083)) (lf 16443613413) (lf 3195149)) (node (node (lf 2214830107) (lf 1112518859460280328) (lf 2214830107) (lf 2214830107)) (node (lf 14228750536) (lf 8707854082677108604960) (lf 14228750536) (lf 14228750536)) (lf 68726792478821) (lf 3244369)) (node (node (lf 15369347241) (lf 122057803939900) (lf 15369347241) (lf 15369347241)) (node (lf 14832804051) (lf 1062977062656868412) (lf 14832804051) (lf 14832804051)) (lf 9224480056518695862450) (lf 810731505474502680)) (node (node (lf 35737416605737) (lf 8559982879317617229832) (lf 35737416605737) (lf 35737416605737)) (lf 9298167940976811344076) (lf 1153060609204256988) (lf 1008916277895102488)))) (node (node (node (node (lf 73733) (lf 8486466129995403804700) (lf 73733) (lf 73733)) (node (lf 417811) (lf 8781442887394336833544) (lf 417811) (lf 417811)) (lf 53332690051153) (lf 70927023841377)) (node (node (lf 98966516727954) (lf 131956697792612) (lf 98966516727954) (lf 98966516727954)) (node (lf 95509714816837451367415836) (lf 1044919782925271066) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 9076870067985174806694) (lf 3178785)) (node (node (lf 6375612447) (lf 1071941381091909658) (lf 6375612447) (lf 6375612447)) (node (lf 15638012041) (lf 8191246178216592326704) (lf 15638012041) (lf 15638012041)) (lf 13503516619794991923246) (lf 3309929)) (node (node (lf 57727649128457) (lf 999907980940656710) (lf 57727649128457) (lf 57727649128457)) (node (lf 6510272537) (lf 8781713137456840015942) (lf 6510272537) (lf 6510272537)) (lf 974935) (lf 1134993977180651550))) (node (node (node (lf 1188972292462395396) (lf 9150422822457658785832) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1466519) (lf 999873890375827464) (lf 1466519) (lf 1466519)) (lf 6510223393) (lf 141304358904033)) (node (node (lf 1677910025) (lf 1135039062526099552) (lf 1677910025) (lf 1677910025)) (node (lf 17114325179) (lf 792721500716531744) (lf 17114325179) (lf 17114325179)) (lf 132506789388489) (lf 3359031)) (node (node (lf 18144022470681) (lf 891811144321777712) (lf 18144022470681) (lf 18144022470681)) (node (lf 15906611405) (lf 9445732861622180626480) (lf 15906611405) (lf 15906611405)) (lf 132507192107241) (lf 3424633)) (node (node (lf 15704998060) (lf 129749620490291) (lf 15704998060) (lf 15704998060)) (node (lf 16846135515) (lf 1153052355081388112) (lf 16846135515) (lf 16846135515)) (lf 8389615675) (lf 1008911879311720512))) (node (node (node (lf 17985404932) (lf 1117024660258488360) (lf 17985404932) (lf 17985404932)) (node (lf 12416622761) (lf 9445795890026731372552) (lf 12416622761) (lf 12416622761)) (lf 128658297356515) (lf 9482761497348356702400)) (node (node (lf 10404224882845128286226) (lf 98415417982984) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 106115288670369) (lf 8117459193125526880288) (lf 106115288670369) (lf 106115288670369)) (lf 7315742819) (lf 3211591)) (node (node (lf 123705863938193) (lf 1153019922709741616) (lf 123705863938193) (lf 123705863938193)) (node (lf 184724396580942) (lf 129749620490300) (lf 184724396580942) (lf 184724396580942)) (lf 2007267) (lf 864776894858919964)) (node (node (lf 7449600047) (lf 1071978764487606323) (lf 7449600047) (lf 7449600047)) (lf 123709890978005) (lf 70926889361469) (lf 1135033559599251558))) (node (node (node (lf 1812127763) (lf 131954818629690) (lf 1812127763) (lf 1812127763)) (node (lf 35738222026805) (lf 8707655920994969059354) (lf 35738222026805) (lf 35738222026805)) (lf 57731273482311) (lf 3326221)) (node (node (lf 6241361947) (lf 1153019920025387016) (lf 6241361947) (lf 6241361947)) (node (lf 1630279) (lf 8707863089876363362336) (lf 1630279) (lf 1630279)) (lf 1639378441399517228) (lf 3178841)) (node (node (lf 15302230184) (lf 129749620326451) (lf 15302230184) (lf 15302230184)) (node (lf 1810645) (lf 1153051255569743932) (lf 1810645) (lf 1810645)) (lf 8389566549) (lf 1116976280136253464)) (node (node (lf 1369129474381414440) (lf 6493974564656153624584) (lf 1369129474381414440) (lf 1369129474381414440)) (lf 9298154428528259072156) (lf 115457138711704186634747966) (lf 9150539907251877609496)))) (node (node (node (node (lf 188423) (lf 1135039057962696732) (lf 188423) (lf 188423)) (node (lf 1482805) (lf 990866690986704904) (lf 1482805) (lf 1482805)) (lf 8657838175) (lf 70927023611969)) (node (node (lf 116560313417880) (lf 136355549610104) (lf 116560313417880) (lf 116560313417880)) (node (lf 4362592287) (lf 8191345245313766752282) (lf 4362592287) (lf 4362592287)) (lf 66527500754985) (lf 3326241)) (node (node (lf 88521357615255) (lf 1112497970349654048) (lf 88521357615255) (lf 88521357615255)) (node (lf 876623) (lf 9445624775231123537968) (lf 876623) (lf 876623)) (lf 132507192058031) (lf 3309933)) (node (node (lf 97318121824393) (lf 120952453726259) (lf 97318121824393) (lf 97318121824393)) (node (lf 8120868889) (lf 1062970465587003472) (lf 8120868889) (lf 8120868889)) (lf 2023639) (lf 131952939237420))) (node (node (node (lf 110510650499207) (lf 8265006128515753967656) (lf 110510650499207) (lf 110510650499207)) (node (lf 1368215) (lf 1152996279988125704) (lf 1368215) (lf 1368215)) (lf 123710025212065) (lf 141304224751841)) (node (node (lf 10805780631) (lf 1117024664285020260) (lf 10805780631) (lf 10805780631)) (node (lf 9371810785588751483038) (lf 8707655924293503942688) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 136905372803273) (lf 3359035)) (node (node (lf 10625612834976808796184) (lf 96765009854512) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 7449747535) (lf 9445795912016963928112) (lf 7449747535) (lf 7449747535)) (lf 132507192074417) (lf 3375485)) (node (node (lf 59927477755949) (lf 130849266335795) (lf 59927477755949) (lf 59927477755949)) (node (lf 14967070875) (lf 8781713149551467921500) (lf 14967070875) (lf 14967070875)) (lf 16980599019) (lf 117661167124566))) (node (node (node (lf 148437157003270) (lf 9150449846254446313516) (lf 148437157003270) (lf 148437157003270)) (node (lf 12953526425) (lf 7305631313796454940698) (lf 12953526425) (lf 12953526425)) (lf 15638241507) (lf 3514795)) (node (node (lf 10404369013426501148690) (lf 74774777298952) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 1153027620231119024) (lf 990879885126402080) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 16846266603) (lf 3342663)) (node (node (lf 123708011454609) (lf 12013142076) (lf 123708011454609) (lf 123708011454609)) (node (lf 22549364817) (lf 1044956066809086012) (lf 22549364817) (lf 22549364817)) (lf 2023651) (lf 837761894164414504)) (node (node (lf 16040468655) (lf 1071986465699643500) (lf 16040468655) (lf 16040468655)) (lf 123709890928845) (lf 141304224768221) (lf 7084252369413516525592))) (node (node (node (lf 1728659) (lf 1080981571198697536) (lf 1728659) (lf 1728659)) (node (lf 33539064504349) (lf 84667764539418) (lf 33539064504349) (lf 33539064504349)) (lf 108203214755541699262988326) (lf 3260687)) (node (node (lf 51131384602653) (lf 1112485875318915098) (lf 51131384602653) (lf 51131384602653)) (node (lf 12027736550504384708614) (lf 8781695102167609573408) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 132507057823917) (lf 3277149)) (node (node (lf 3154452519) (lf 130849266171955) (lf 3154452519) (lf 3154452519)) (node (lf 5839151175) (lf 1044943972181082182) (lf 5839151175) (lf 5839151175)) (lf 16980582645) (lf 810733704497758236)) (node (node (lf 132504104607917) (lf 8117288043145546956808) (lf 132504104607917) (lf 132504104607917)) (lf 105785658228184424664186958) (lf 141304358887647) (lf 9150593950447406153752))))) (node (node (node (node (node (lf 548869) (lf 7084306414808068325404) (lf 548869) (lf 548869)) (node (lf 8855301943827497320616) (lf 792708305234821128) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 8265145767599913156766) (lf 9445881521099734106334)) (node (node (lf 12147990675) (lf 1144046259633373248) (lf 12147990675) (lf 12147990675)) (node (lf 68723839311925) (lf 1071941381091983386) (lf 68723839311925) (lf 68723839311925)) (lf 128108608413863) (lf 3195163)) (node (node (lf 14832345243) (lf 1112497969947000858) (lf 14832345243) (lf 14832345243)) (node (lf 963883583378350214) (lf 999895880608219184) (lf 963883583378350214) (lf 963883583378350214)) (lf 9298240007368015970476) (lf 3318163)) (node (node (lf 15503532199) (lf 108857020432435) (lf 15503532199) (lf 15503532199)) (node (lf 1108007568553951382) (lf 8707854103567829532742) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 16980549813) (lf 1008892088102420508))) (node (node (node (lf 13355786375) (lf 7084360464600666636328) (lf 13355786375) (lf 13355786375)) (node (lf 516119) (lf 1152996279987961864) (lf 516119) (lf 516119)) (lf 6510321745) (lf 14167680481138641207360)) (node (node (lf 10671546515) (lf 9150593983432754987092) (lf 10671546515) (lf 10671546515)) (node (lf 8523341855) (lf 8707863086577828479002) (lf 8523341855) (lf 8523341855)) (lf 1621361843598295080) (lf 3522863)) (node (node (lf 122608365592731) (lf 1112516662047604768) (lf 122608365592731) (lf 122608365592731)) (node (lf 1925325) (lf 1071953475720052784) (lf 1925325) (lf 1925325)) (lf 140203773452463) (lf 3309935)) (node (node (lf 12416524425) (lf 122057803939920) (lf 12416524425) (lf 12416524425)) (node (lf 1794139) (lf 1071978764487606352) (lf 1794139) (lf 1794139)) (lf 1153058410315284712) (lf 1008905282241953844))) (node (node (node (lf 110512261177481) (lf 1035937876733116456) (lf 110512261177481) (lf 110512261177481)) (node (lf 8120639541) (lf 8560289124092278980616) (lf 8120639541) (lf 8120639541)) (lf 1153045214564941984) (lf 141303956250817)) (node (node (lf 12416393353) (lf 135805658841139) (lf 12416393353) (lf 12416393353)) (node (lf 70922862567457) (lf 990879885126238240) (lf 70922862567457) (lf 70922862567457)) (lf 9150666052579048063144) (lf 3350935)) (node (node (lf 106113677910173) (lf 1112511165563125808) (lf 106113677910173) (lf 106113677910173)) (node (lf 778319) (lf 1044943972181000252) (lf 778319) (lf 778319)) (lf 1153054011731837160) (lf 3383707)) (node (node (lf 1941677) (lf 140746079264848) (lf 1941677) (lf 1941677)) (node (lf 68725718605853) (lf 9445795942803289505896) (lf 68725718605853) (lf 68725718605853)) (lf 16846250171) (lf 131955623592020))) (node (node (node (lf 97317584773257) (lf 1117024660661141550) (lf 97317584773257) (lf 97317584773257)) (node (lf 1531963) (lf 8707583863400931000346) (lf 1531963) (lf 1531963)) (lf 15906709733) (lf 3227913)) (node (node (lf 981886983818403986) (lf 1112511162878771208) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 680003) (lf 1153009474127659040) (lf 680003) (lf 680003)) (lf 1925347) (lf 3342667)) (node (node (lf 8265006124671624741008) (lf 120954265763900) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 1744981) (lf 1062971565098647612) (lf 1744981) (lf 1744981)) (lf 1859795) (lf 1144019866924638272)) (node (node (lf 1450033) (lf 693629114774667272) (lf 1450033) (lf 1450033)) (lf 139103322218653) (lf 1153060609606975708) (lf 7084387477402337886232)))) (node (node (node (node (lf 9518817198302440767492) (lf 9298023790048298139676) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 434227) (lf 8191147077034557440008) (lf 434227) (lf 434227)) (lf 9371950412022486253726) (lf 9408965512754617893054)) (node (node (lf 14295474329) (lf 131956429357152) (lf 14295474329) (lf 14295474329)) (node (lf 68723570745373) (lf 8707755000186771390490) (lf 68723570745373) (lf 68723570745373)) (lf 9076870068535266394278) (lf 3440927)) (node (node (lf 2214846491) (lf 999897533902471194) (lf 2214846491) (lf 2214846491)) (node (lf 15638012103) (lf 1153018270220517424) (lf 15638012103) (lf 15638012103)) (lf 61030076833839) (lf 3424615)) (node (node (lf 1384489) (lf 990900775847247923) (lf 1384489) (lf 1384489)) (node (lf 8120885333) (lf 8781650087062056714310) (lf 8120885333) (lf 8120885333)) (lf 991351) (lf 1008893187614048286))) (node (node (node (lf 1122313) (lf 9371756729744811786280) (lf 1122313) (lf 1122313)) (node (lf 1515671) (lf 8707754990291166740488) (lf 1515671) (lf 1515671)) (lf 53332555735073) (lf 141304359002305)) (node (node (lf 14429642887) (lf 1117024663345496150) (lf 14429642887) (lf 14429642887)) (node (lf 17114341567) (lf 9445795899922336022554) (lf 17114341567) (lf 17114341567)) (lf 132506789404841) (lf 3326257)) (node (node (lf 999903581619609750) (lf 1112519960582537248) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 128657491869900) (lf 8707854091473201627184) (lf 128657491869900) (lf 128657491869900)) (lf 9372026984762365821102) (lf 3252619)) (node (node (lf 8560118009301034123400) (lf 127555362160720) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 6376087579) (lf 1153049056546455632) (lf 6376087579) (lf 6376087579)) (lf 1153058410315186360) (lf 1008908580776837178))) (node (node (node (lf 900812294652502150) (lf 9298167911833444024360) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 3825541145) (lf 8707908112678497615880) (lf 3825541145) (lf 3825541145)) (lf 7181492323) (lf 9482770506747171569856)) (node (node (lf 32437673631771) (lf 1112477078017802248) (lf 32437673631771) (lf 32437673631771)) (node (lf 96718788228421268019740704) (lf 1071944679626866720) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 9150666052578913616040) (lf 3522881)) (node (node (lf 106113677893785) (lf 1112518862144634928) (lf 106113677893785) (lf 106113677893785)) (node (lf 16040845519) (lf 120952453726268) (lf 16040845519) (lf 16040845519)) (lf 1153054011597586608) (lf 3309953)) (node (node (lf 4228259887) (lf 1071977664975962163) (lf 4228259887) (lf 4228259887)) (lf 12839492374438441861148) (lf 70926889558109) (lf 1135030261064368224))) (node (node (node (lf 96767761850504) (lf 1080981570393391156) (lf 96767761850504) (lf 96767761850504)) (node (lf 16845889723) (lf 792718202181648410) (lf 16845889723) (lf 16845889723)) (lf 1941733) (lf 3244301)) (node (node (lf 33537319477275) (lf 1071931485487259656) (lf 33537319477275) (lf 33537319477275)) (node (lf 15302492360) (lf 8781641058972081029152) (lf 15302492360) (lf 15302492360)) (lf 68726792478765) (lf 3260753)) (node (node (lf 15369412777) (lf 122053777408060) (lf 15369412777) (lf 15369412777)) (node (lf 14832804051) (lf 1071984262045827132) (lf 14832804051) (lf 14832804051)) (lf 8389599349) (lf 109961364504600)) (node (node (lf 11215908654132681343016) (lf 8707556831907562078216) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 8265136760400524181660) (lf 2089087) (lf 1117002668952191000)))) (node (node (node (node (lf 1105927) (lf 1080981568782778396) (lf 1105927) (lf 1105927)) (node (lf 1482931) (lf 9445525674049088651272) (lf 1482931) (lf 1482931)) (lf 70925010329693) (lf 70927023841345)) (node (node (lf 116558702772370) (lf 1117018065336205412) (lf 116558702772370) (lf 116558702772370)) (node (lf 95509714830349899516968988) (lf 1062934181703188506) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 1908841) (lf 3211553)) (node (node (lf 6375596059) (lf 1071955127940530202) (lf 6375596059) (lf 6375596059)) (node (lf 127556839325832) (lf 8560181059691454447664) (lf 127556839325832) (lf 127556839325832)) (lf 13503584176538449985582) (lf 3178861)) (node (node (lf 57728185999369) (lf 1112511167039520838) (lf 57728185999369) (lf 57728185999369)) (node (lf 8120885273) (lf 9445795924111591833670) (lf 8120885273) (lf 8120885273)) (lf 2040055) (lf 1144001176435408926))) (node (node (node (lf 1188972293469052934) (lf 9297996775047603634216) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 1564839) (lf 1044909887320621064) (lf 1564839) (lf 1564839)) (lf 8657838113) (lf 141304358904001)) (node (node (lf 2214797321) (lf 1144046261780856928) (lf 2214797321) (lf 2214797321)) (node (lf 12819226783) (lf 8117360113933724549152) (lf 12819226783) (lf 12819226783)) (lf 132506789388457) (lf 3424567)) (node (node (lf 35736342749213) (lf 1112497971423395888) (lf 35736342749213) (lf 35736342749213)) (node (lf 1695823) (lf 8707908134668730171440) (lf 1695823) (lf 1695823)) (lf 141303419363565) (lf 3449251)) (node (node (lf 15704998062) (lf 129754385449040) (lf 15704998062) (lf 15704998062)) (node (lf 14832853147) (lf 8707863122861712195676) (lf 14832853147) (lf 14832853147)) (lf 8523833435) (lf 131954281414720))) (node (node (node (lf 17985536004) (lf 9298275998224501112872) (lf 17985536004) (lf 17985536004)) (node (lf 12416622745) (lf 9445804897225986129928) (lf 12416622745) (lf 12416622745)) (lf 1876069) (lf 3162371)) (node (node (lf 10404368998033204142098) (lf 135798813327368) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 141300197695649) (lf 8560181050895361425440) (lf 141300197695649) (lf 141300197695649)) (lf 8255283307) (lf 3227975)) (node (node (lf 123708011454621) (lf 108856349261875) (lf 123708011454621) (lf 123708011454621)) (node (lf 22549241934) (lf 130849266335804) (lf 22549241934) (lf 22549241934)) (lf 2007251) (lf 1008892084880957468)) (node (node (lf 11142328850567662002214) (lf 1112518865902731368) (lf 11142328850567662002214) (lf 11142328850567662002214)) (lf 139103322218715) (lf 68727329366109) (lf 136355549151352))) (node (node (node (lf 5570256915) (lf 9298167921729048674362) (lf 5570256915) (lf 5570256915)) (node (lf 35738222026781) (lf 8781442897289941483546) (lf 35738222026781) (lf 35738222026781)) (lf 61029942616135) (lf 3162383)) (node (node (lf 51131384569883) (lf 806232304564568090) (lf 51131384569883) (lf 51131384569883)) (node (lf 12027736550504854511682) (lf 8781650066171335786528) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 13429788191944845590572) (lf 3277145)) (node (node (lf 15302295720) (lf 129754385449020) (lf 15302295720) (lf 15302295720)) (node (lf 16443482325) (lf 1153052355081388092) (lf 16443482325) (lf 16443482325)) (lf 8389566517) (lf 1134990678645768216)) (node (node (lf 97318524526737) (lf 720650711196762120) (lf 97318524526737) (lf 97318524526737)) (lf 9298167940976408625308) (lf 115457138711704186634616894) (lf 8265105198911463276568)))) (node (node (node (node (lf 319495) (lf 9298275991627431346204) (lf 319495) (lf 319495)) (node (lf 11363716799950966136882) (lf 999873890375663624) (lf 11363716799950966136882) (lf 11363716799950966136882)) (lf 6510338081) (lf 70926889590849)) (node (node (lf 2080579607) (lf 138554572865660) (lf 2080579607) (lf 2080579607)) (node (lf 8523358271) (lf 8560280126788628873242) (lf 8523358271) (lf 8523358271)) (lf 66527500738601) (lf 3375401)) (node (node (lf 105014166282395) (lf 98417028759584) (lf 105014166282395) (lf 105014166282395)) (node (lf 876635) (lf 990888681219424304) (lf 876635) (lf 876635)) (lf 140203907735759) (lf 3342701)) (node (node (lf 128104447402121) (lf 120958292295760) (lf 128104447402121) (lf 128104447402121)) (node (lf 8120967193) (lf 1071977664975962192) (lf 8120967193) (lf 8120967193)) (lf 2039929) (lf 131953073455150))) (node (node (node (lf 110511187370119) (lf 9150449844055423057960) (lf 110511187370119) (lf 110511187370119)) (node (lf 2023575) (lf 8191345235418162102280) (lf 2023575) (lf 2023575)) (lf 141302345490593) (lf 141304224751809)) (node (node (lf 10268893321) (lf 1117024664419237990) (lf 10268893321) (lf 10268893321)) (node (lf 1581121) (lf 8781442900588476366880) (lf 1581121) (lf 1581121)) (lf 136905372803241) (lf 3391803)) (node (node (lf 10625756950164884652056) (lf 135801497845808) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 663631) (lf 9445804919216218685488) (lf 663631) (lf 663631)) (lf 141303419363505) (lf 3391869)) (node (node (lf 7315267629) (lf 130853897093200) (lf 7315267629) (lf 7315267629)) (node (lf 14698569883) (lf 9445795936206219739228) (lf 14698569883) (lf 14698569883)) (lf 16980599003) (lf 123158725263456))) (node (node (node (lf 148439304486918) (lf 131954818514988) (lf 148439304486918) (lf 148439304486918)) (node (lf 16711688377) (lf 720660608143589402) (lf 16711688377) (lf 16711688377)) (lf 15638241507) (lf 3547567)) (node (node (lf 102814874558611) (lf 135798813491208) (lf 102814874558611) (lf 102814874558611)) (node (lf 1153027620231053472) (lf 999887084515360800) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 1941739) (lf 3162443)) (node (node (lf 7084274890716363292816) (lf 7986610236) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 6107619411) (lf 1062970465587003452) (lf 6107619411) (lf 6107619411)) (lf 2023603) (lf 864783491928686632)) (node (node (lf 131404458762415) (lf 1112519965682810988) (lf 131404458762415) (lf 131404458762415)) (lf 139103322218709) (lf 141304224719069) (lf 6641584554839210524696))) (node (node (node (lf 10403111059) (lf 1080987068756918336) (lf 10403111059) (lf 10403111059)) (node (lf 68723570860085) (lf 990876586591354906) (lf 68723570860085) (lf 68723570860085)) (lf 108203214782563297027211302) (lf 3293455)) (node (node (lf 6241624093) (lf 84666422288410) (lf 6241624093) (lf 6241624093)) (node (lf 98531217821735768159698950) (lf 8781713116566119088160) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 139104396091565) (lf 3293533)) (node (node (lf 6912548903) (lf 130853897093180) (lf 6912548903) (lf 6912548903)) (node (lf 6376054855) (lf 1062958370958999622) (lf 6376054855) (lf 6376054855)) (lf 16712114405) (lf 837755302262030364)) (node (node (lf 132503030833297) (lf 8191075019440519381000) (lf 132503030833297) (lf 132503030833297)) (lf 105784551419033653416149022) (lf 141304358887615) (lf 1117024659184746520))))) (node (node (node (node (node (lf 155655) (lf 9150341751067296202780) (lf 155655) (lf 155655)) (node (lf 8855234388183685070992) (lf 7305703361494888349704) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 9371954918371161194654) (lf 9445881521099734106302)) (node (node (lf 14295474323) (lf 1008923977697722454) (lf 14295474323) (lf 14295474323)) (node (lf 35738221912093) (lf 1153006175592611866) (lf 35738221912093) (lf 35738221912093)) (lf 131407143526599) (lf 3277083)) (node (node (lf 14832378013) (lf 98416626106394) (lf 14832378013) (lf 14832378013)) (node (lf 1035941177416278150) (lf 1044931877553012784) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 9298226494919463764140) (lf 3514795)) (node (node (lf 15503581351) (lf 108863664291910) (lf 15503581351) (lf 15503581351)) (node (lf 1108003719927611542) (lf 8781641079862801956934) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 16443547861) (lf 131951865495580))) (node (node (node (lf 13355901063) (lf 8264952085320225423400) (lf 13355901063) (lf 13355901063)) (node (lf 93696104730989123072213014) (lf 891787498379329544) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 8657838173) (lf 141304359002361)) (node (node (lf 14429642899) (lf 1117024663211278420) (lf 14429642899) (lf 14429642899)) (node (lf 12953575611) (lf 8707908122574102265882) (lf 12953575611) (lf 12953575611)) (lf 132506789404901) (lf 3178801)) (node (node (lf 855771900802187414) (lf 1112518861070893088) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 1794255) (lf 1153018270220681264) (lf 1794255) (lf 1794255)) (lf 9372026984762366017742) (lf 3482023)) (node (node (lf 15637749897) (lf 122053777408080) (lf 15637749897) (lf 15637749897)) (node (lf 6376104027) (lf 1153043558988234832) (lf 6376104027) (lf 6376104027)) (lf 9445854497302812360888) (lf 131953476108340))) (node (node (node (lf 756688309946753158) (lf 131954818482216) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 4362543145) (lf 8707863076682223829000) (lf 4362543145) (lf 4362543145)) (lf 140752589668512) (lf 141303956119745)) (node (node (lf 101715631349897) (lf 806229004821676040) (lf 101715631349897) (lf 101715631349897)) (node (lf 96718788228421268288241712) (lf 999887084515196960) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 8855486620552901755048) (lf 3375425)) (node (node (lf 123705863954585) (lf 1044933531652653104) (lf 123705863954585) (lf 123705863954585)) (node (lf 909391) (lf 1062958370958917692) (lf 909391) (lf 909391)) (lf 1085498367919587504) (lf 3408255)) (node (node (lf 15906250925) (lf 999920075568562268) (lf 15906250925) (lf 15906250925)) (lf 68725987057693) (lf 16846119099) (lf 131955757809750))) (node (node (node (lf 10738606216) (lf 8264979113515059462196) (lf 10738606216) (lf 10738606216)) (node (lf 11585104751533025091634) (lf 8781370839695903424538) (lf 11585104751533025091634) (lf 11585104751533025091634)) (lf 16443580645) (lf 3326217)) (node (node (lf 981886983952621714) (lf 1112516660436992008) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 811075) (lf 8191345248612301635616) (lf 811075) (lf 811075)) (lf 2056427) (lf 3178833)) (node (node (lf 8265006124671490523280) (lf 135804450734140) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 6241820755) (lf 1071978764487606332) (lf 6241820755) (lf 6241820755)) (lf 1859763) (lf 16107765827)) (node (node (lf 26941189365801) (lf 8117261021547782684680) (lf 26941189365801) (lf 26941189365801)) (lf 139103053717661) (lf 1153060609606910172) (lf 9298023787849274884120)))) (node (node (node (node (lf 1204359) (lf 131954818383900) (lf 1204359) (lf 1204359)) (node (lf 483379) (lf 8560081958509419560968) (lf 483379) (lf 483379)) (lf 1843297) (lf 2105473)) (node (node (lf 14295670937) (lf 1117015866312949856) (lf 14295670937) (lf 14295670937)) (node (lf 95507501207548606221221916) (lf 990876586591518746) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 9076843046387410583718) (lf 3490079)) (node (node (lf 52229017165851) (lf 1062947928685772826) (lf 52229017165851) (lf 52229017165851)) (node (lf 13490512009) (lf 891809488611885104) (lf 13490512009) (lf 13490512009)) (lf 69826438324271) (lf 3457383)) (node (node (lf 57727112241161) (lf 990900777659367494) (lf 57727112241161) (lf 57727112241161)) (node (lf 5839167513) (lf 9445732873716808532038) (lf 5839167513) (lf 5839167513)) (lf 1040503) (lf 131951999713310))) (node (node (node (lf 9740061028098481635332) (lf 7084387486198430908456) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1564851) (lf 8781541966586139164680) (lf 1564851) (lf 1564851)) (lf 70925010313249) (lf 141304358969585)) (node (node (lf 7895918115861830975622) (lf 1135039061855010902) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12819325103) (lf 792721499374354464) (lf 12819325103) (lf 12819325103)) (lf 136904835915977) (lf 3391797)) (node (node (lf 999903581552459926) (lf 98418102337584) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1810637) (lf 9445723854422925869104) (lf 1810637) (lf 1810637)) (lf 9372026984762097385646) (lf 3375481)) (node (node (lf 12483674284) (lf 127551335628880) (lf 12483674284) (lf 12483674284)) (node (lf 14967087323) (lf 1071986461069115472) (lf 14967087323) (lf 14967087323)) (lf 8523849851) (lf 131953878761530))) (node (node (node (lf 900812294652559497) (lf 1080989266169593896) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 8120639529) (lf 8781695088973470040072) (lf 8120639529) (lf 8120639529)) (lf 15504023779) (lf 9482770506746634698944)) (node (node (lf 50029859676187) (lf 806241099449761800) (lf 50029859676187) (lf 50029859676187)) (node (lf 106115691323553) (lf 1153009474127495200) (lf 106115691323553) (lf 106115691323553)) (lf 1925227) (lf 3547567)) (node (node (lf 123705863938201) (lf 1071953475719815216) (lf 123705863938201) (lf 123705863938201)) (node (lf 130856783569094) (lf 122052099571772) (lf 130856783569094) (lf 130856783569094)) (lf 111830139851395718072385586) (lf 85771571191836)) (node (node (lf 7449485359) (lf 1112519964609069148) (lf 7449485359) (lf 7449485359)) (lf 12839492372788973043740) (lf 70926889492573) (lf 131956697333860))) (node (node (node (lf 96767761850504) (lf 9298167918430513791028) (lf 96767761850504) (lf 96767761850504)) (node (lf 16845856923) (lf 8117360110635189665818) (lf 16845856923) (lf 16845856923)) (lf 2007269) (lf 3260685)) (node (node (lf 51129505521691) (lf 1071955126732570632) (lf 51129505521691) (lf 51129505521691)) (node (lf 15302557896) (lf 9445723845626832846880) (lf 15302557896) (lf 15302557896)) (lf 1639378441399517284) (lf 3293521)) (node (node (lf 15369412781) (lf 135804584968252) (lf 15369412781) (lf 15369412781)) (node (lf 1745107) (lf 1153049056546455612) (lf 1745107) (lf 1745107)) (lf 8121131061) (lf 1008889889079164952)) (node (node (lf 1369121227842879528) (lf 8781343808202534502408) (lf 1369121227842879528) (lf 1369121227842879528)) (lf 9298167940976811344028) (lf 70927023726687) (lf 7896161310237346398232)))) (node (node (node (node (lf 73735) (lf 9298185919634883772444) (lf 73735) (lf 73735)) (node (lf 1532083) (lf 891787497708158984) (lf 1532083) (lf 1532083)) (lf 53332690051105) (lf 70927023808609)) (node (node (lf 116560313385106) (lf 131956832010342) (lf 116560313385106) (lf 116560313385106)) (node (lf 4362592315) (lf 1071941381092147226) (lf 4362592315) (lf 4362592315)) (lf 66527500755045) (lf 3244321)) (node (node (lf 6375858207) (lf 806241101060374560) (lf 6375858207) (lf 6375858207)) (node (lf 647235) (lf 8707755012281399296048) (lf 647235) (lf 647235)) (lf 140203907735787) (lf 3195245)) (node (node (lf 10920940896786848227366) (lf 1112518863621029958) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 8120967253) (lf 999920069864292432) (lf 8120967253) (lf 8120967253)) (lf 2089207) (lf 131952670801960))) (node (node (node (lf 1188972293469052932) (lf 9371783751342576058408) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 1564823) (lf 1062924286098538504) (lf 1564823) (lf 1564823)) (lf 70925010214945) (lf 141304358772929)) (node (node (lf 3825410057) (lf 9298276029010826690656) (lf 3825410057) (lf 3825410057)) (node (lf 17114325167) (lf 8191147090228696973344) (lf 17114325167) (lf 17114325167)) (lf 136904835899593) (lf 3473719)) (node (node (lf 53328528793625) (lf 96762392371248) (lf 53328528793625) (lf 53328528793625)) (node (lf 5436465223) (lf 9445777897618454413360) (lf 5436465223) (lf 5436465223)) (lf 132507192107185) (lf 3187075)) (node (node (lf 1417261) (lf 129750358917200) (lf 1417261) (lf 1417261)) (node (lf 14967070931) (lf 9445732885811436437596) (lf 14967070931) (lf 14967070931)) (lf 8523833403) (lf 1135012668878323776))) (node (node (node (lf 17985536028) (lf 9372062974519473537064) (lf 17985536028) (lf 17985536028)) (node (lf 16711622837) (lf 6493974574551758274586) (lf 16711622837) (lf 16711622837)) (lf 64328745951333) (lf 3227907)) (node (node (lf 10404369013426501156891) (lf 74772159815688) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 141300197630113) (lf 8707755003485306273824) (lf 141300197630113) (lf 141300197630113)) (lf 16040960235) (lf 3260743)) (node (node (lf 106113677861009) (lf 135802974158908) (lf 106113677861009) (lf 106113677861009)) (node (lf 184724396580942) (lf 140746078945340) (lf 184724396580942) (lf 184724396580942)) (lf 2007219) (lf 1144000075715338268)) (node (node (lf 11879702695) (lf 1071984262045827123) (lf 11879702695) (lf 11879702695)) (lf 139103053766869) (lf 68726792364093) (lf 138554572406908))) (node (node (node (lf 1237139) (lf 1117024661466447930) (lf 1237139) (lf 1237139)) (node (lf 68723839311931) (lf 9445525683944693301274) (lf 68723839311931) (lf 68723839311931)) (lf 57731273252903) (lf 3211535)) (node (node (lf 4093911069) (lf 1112477079225761818) (lf 4093911069) (lf 4093911069)) (node (lf 12027664488512300269574) (lf 9445732852826087604256) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 1639378441399468076) (lf 3178845)) (node (node (lf 15302295724) (lf 129750358917180) (lf 15302295724) (lf 15302295724)) (node (lf 2007253) (lf 990900775847329862) (lf 2007253) (lf 2007253)) (lf 7852564533) (lf 711654512695427100)) (node (node (lf 132503030849705) (lf 7305631303900850290696) (lf 132503030849705) (lf 132503030849705)) (lf 69825498701855) (lf 141304358985967) (lf 1080981568514342936)))) (node (node (node (node (lf 581639) (lf 9297915704756752678942) (lf 581639) (lf 581639)) (node (lf 1515701) (lf 1044909887320457224) (lf 1515701) (lf 1515701)) (lf 70925010329681) (lf 70926620958785)) (node (node (lf 5838725143) (lf 8265105231896812109908) (lf 5838725143) (lf 5838725143)) (node (lf 4228341791) (lf 8707854079378573721626) (lf 4228341791) (lf 4228341791)) (lf 1621361843598311524) (lf 3440943)) (node (node (lf 122606352326811) (lf 135800424103968) (lf 122606352326811) (lf 122606352326811)) (node (lf 1486246157188972610) (lf 999895880608383024) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 140203907735727) (lf 3162479)) (node (node (lf 12416589993) (lf 120954265763920) (lf 12416589993) (lf 12416589993)) (node (lf 1549304248956272724) (lf 1153042459476590672) (lf 1549304248956272724) (lf 1549304248956272724)) (lf 8658034793) (lf 864790094165835828))) (node (node (node (lf 110512261111943) (lf 9298023796645367906344) (lf 110512261111943) (lf 110512261111943)) (node (lf 9076653869361316282518) (lf 8707854069482969071624) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 141302345474209) (lf 141304224686305)) (node (node (lf 88520954929289) (lf 1135043461646352504) (lf 88520954929289) (lf 88520954929289)) (node (lf 35738356162593) (lf 9445525687243228184608) (lf 35738356162593) (lf 35738356162593)) (lf 132506789159081) (lf 3440955)) (node (node (lf 10625756967207516225564) (lf 990890336124108848) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 6375989319) (lf 108857020432444) (lf 6375989319) (lf 6375989319)) (lf 141303419347177) (lf 3416479)) (node (node (lf 7315365933) (lf 135805658841168) (lf 7315365933) (lf 7315365933)) (node (lf 16846119067) (lf 8707908159957497610334) (lf 16846119067) (lf 16846119067)) (lf 16980598971) (lf 126457260146790))) (node (node (node (lf 148439304617990) (lf 1080980470344876076) (lf 148439304617990) (lf 148439304617990)) (node (lf 12416524441) (lf 8117288053041151606810) (lf 12416524441) (lf 12416524441)) (lf 15906676963) (lf 3383707)) (node (node (lf 102815008776339) (lf 990890333439754248) (lf 102815008776339) (lf 102815008776339)) (node (lf 9445602264933327044768) (lf 1044923081460154400) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 16040943843) (lf 3195211)) (node (node (lf 8264866511433774596240) (lf 16576544828) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 14430150867) (lf 1071977664975962172) (lf 14430150867) (lf 14430150867)) (lf 2056419) (lf 1116985074618228776)) (node (node (lf 16040452263) (lf 5903651732698609958920) (lf 16040452263) (lf 16040452263)) (lf 123709890928797) (lf 141304224653533) (lf 6862945483724127797272))) (node (node (node (lf 10537345171) (lf 9298167925027583557696) (lf 10537345171) (lf 10537345171)) (node (lf 68723570860077) (lf 999883785980313626) (lf 68723570860077) (lf 68723570860077)) (lf 131407277777123) (lf 3326223)) (node (node (lf 10478164998020239958042) (lf 98416625942554) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 127008023060679) (lf 891809487940714544) (lf 127008023060679) (lf 127008023060679)) (lf 9298240007368016167116) (lf 3342685)) (node (node (lf 6912598055) (lf 135805658841148) (lf 6912598055) (lf 6912598055)) (node (lf 122609976631495) (lf 1071965570347958342) (lf 122609976631495) (lf 122609976631495)) (lf 16712114389) (lf 864776900026302492)) (node (node (lf 132504104607913) (lf 8707583853505326350344) (lf 132504104607913) (lf 132504104607913)) (lf 105785658228184424664121374) (lf 141304358756543) (lf 1135039057694261272))))))
set_option maxRecDepth 524288 in
private def p24483 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x199a67fc05319fb19cc36286f106a933ee20f835699f307240d84cf789c6076c0d84cf58bae0f32679c01918b1334600c8cd084b70b64128825b012533c61d8856a99df04243bc41ab835608fa35cc2270d9e1ae264dc64f19361942342c7390d0933b627281b494fb33b407580f914f933b656280f314b133ae3318ce98e7219aa4b1c96312ce08fa5f2c01317c92f3610b8bcc99cf0ebc1f64ce587320f3a54dc0f101fa2a6a671c5d709e53386009819300aa2fcc0f9423784b608dc0644cdf8cc600c2138c217056209c266ec01919b7004c6694cd981ee03f40788a5e8e330c6c18c85d70e31335e10b8270870f166c1c34cd5858207c2669c66b0e72198c668c0b50061333e273856a989b0d0c6264ccd969a319e0798c6714f5332e0e48c6c999303040af429185860a42386c7350e191ab636286ac998f058c0af825b05b5331610f81709987040c6394c8986be15aa38cc71909e52f960c98be48e531ca42a747078bf63222347c7070d1d33061b9846905e132fe2f183f2997b0c4c61e4435995215aa09fc435027d3136626833d167d32ee1ad8cb9879632de37c86e88e2f1c5c39c86e89927193c649852c996b0cbc63e4cab98ca015201bc32f195500d601b8001006932ce0588164846f08dc16c4ca3802e328a655ccab07d532c61b8836b191d32be1b982f0995b19bc34c814099570dc41b58ca68fc71f8c13e87e499531394196469389ce13942b546838d061cdc349469b8d8a1a6a653cc8f0659308e2cd8c22991f138426f856a989b3134647833d16fa175c5bb4ca5858204fa647cc8f067a0d145bc4c8f865e0cd41d7833d068e31f45bf4c4d867a2cfc19e8c8f1899328e0c98032992302c404a4c57887a315a626cc4d067a3242650c6030811327e2a9855f0bd132762fd852c993715ec2f44c9186362df46488c5101e20d145bb8a8916f20ed464cc43b18df0cbc6034c4f875e31f2626c33d189a03dc5684c4d83720c6c62682c119321ce435481f10392313c1a38c6918de2e4a64cc66b00ad325e41a82731055325606080489927072415e81f099230c6c6278b7c991f06ec5be4c638776039a626cc4d18c532363628672991714e42fb852c8d331c8c34c46f98e721be2644c539190f138c2964c6f8ce21c143618c6e990b03d421283cc990706340234c818dd231fe219835a8e331c6437d83cc98fb138c1964c79875e17ec63c4c7b875e31e621c840898ef138c0d84c7581f60f32639c0790bd531c60098c5e98df0a441328c6d89c606d2635c43106b531a607b805698cf01e41dd80e298cb19cc36286f106b5318e18d8ad7158206ec2794c618026015262fc31b18a531762cd85970819316e2cd85970805316600980328d0f1c8c3434c578bf6102262ac025061e0c1a629cc4700a931462eb81bf01fa313e2798c4d844a015a37ec40b0df9312e16882d5047d312610c8010988f08942794c45884a10cc5734bf78026064c5fb4c4389020c34183451f8ca6147c32646ab8e0a1aaa620c6f10dfe0d4c18c83ca987f30fc6208419084a2eda620cc3f173e10445d34c3f883610c42138b96987b0cbc1b982ea97df0ccc5f7471b885a0d6a205c7050e35101e2058327080d1476194832b0809145e28e8517065930ee05383848c13165c1598608987316fc2f14c3780f2004261ac0310cea1cdc33046e58dca0c7a619c05518630d4c60ec6730d8a1bc2332c72d0cc91d0e60e8742985f19dc616c7390e2d2f8e2ca8be284d3083c1344c2b845a08ac09347458d8e1ace3a28742858f087435982c698530eb408a80d485bb054416e4c2797c21c52612cbd10cd1308e1af838698431b54396867897bf1c0439b86e68d9b1b3436787408d771d1435d4185830a123a34ec2b70a55065e0cb822717be1a7210ec20d0439307e2cb85b90c0930763a2872e98371b2c399c7350e651c9e2dc85e289f713ec0ba412b8d5e1cc2094c129046e04aa2c2c5850bc9197632e86cc8e1f1c9c3874c198b2a160412b85a6982f113c24746b38d921abe39f86ae8c13170c304465f8cbe1acc11346818ac608fa32dc65b0d0130562d98267841e099a609c5b90c0d304626e81b08bd70ed407145e78bd615442f34805900a209413d882e981f092c1228824981b166c051835f0709302e2ca857d0fe509862ca8260859b160c2f4429985320b343fac22717be1b1a170c5950fe90b76170822b05b90986130857f0b55302644088bf0c2a2302603c107180b0dcc1f64c03823e1c4e03c80e28c6f18dc15686088cb3196438945ad84ba16b2600c59504c216b23fdc7fb046e182a350c7270d412ffe05180c88ff7165c1c285610c091fe60c284908fe709842d547f18fe21fcc3fc838b0ff52ff613185ac8feb098c2d547f18fde1fd41c687f08fdf0e441cb87ee97f7061c227848c97f315f42d24bf780aa2fd60f78bf38cd61ce43544bf18cde1bee39186fa97df13741964bed8182024a5f5c01f17d3073c02f4be787760cb25f2c01900652f8e2bd85a897c31cdc3684bdf8e8a1aca5eec1a100952f6e00f805e97b3069c0254bd78cd22f5639b867497a702fc11f4bd18e6e1a0a5e7c6850e7219da112c71b0e0a19c2111c223044a0b2203fc07f00212f3615985c304e1124e0c38492917b22f424c8852979706142464bc981460e125e3c44b08f1) (q (ReplayFast.packedGroup 6 0x11fc22944ab80ca3322138ca19002607e600b803082db005c02f40df8d9a176206dc74b020e256c4af84ab01b6318450c80c106e60cbc1d0809b012a0bc4007816d08c2011c678814918dd036e255810b03f219a45ea8bd100ba018400f80170392073c59f8a1916aa31b406f8a7b04e2036c37940df81be31b2138c34b12b6257c13885c70b7e00da255c1f903ca1d2c0838d27087e2d5c255867719d2318450c80c106e60cbc61e83a10626026c17885a516a215340b7859f10c512ae6928b4f0e96041c2558c6100aa2864000805d022a34aa255cd27087e34945a781f9020e2d4c3348d1917a22f845aa84ab1a3d34ae060837314f634a603c80949a3f2d3c4af805f17b6018400a8017167e045450c834b14f617ac60b830f060912ae5aa8b4f03ca041c4af81c909c631b406d860914f617ac0078c171a3e0d2c182830b0a5a12ac2a64d2792b6257c61dc373065e31bc1d082f107620ecc230856a81b7099461d83ad00ba001c06d4d258876348e1d78c6e9a430154000805e81bf037c3a64d1f967e347600f8d1b86fa0bda68cc66917aa19c439284d1039e310c02f806107f2002435a4ca1869a0d245aa8b3f1917073c5ed4c79822a30a462bc00700b9310e26881cf0a2930ee08580cb022a2f345a7843b075e0d3420441a989020c1a0cdc19b035208fa5e3c01f05ed1fee00b866917aa017a3f7c32f05d91d3601280108e972d4c0db81bd160207e467b834716a9065e00981968e7f0cdc67f473d866e0d5239cc1bd18e11cde2708c8a8e6b0d3462b472d869a3282395c5970ff51ca61ce87ee8b4316445e3447b8b2211ea23ec59108f911e62c884788b1b16342d045f58b1e17d22f9c58f0be50bf617182fc85eb0b8c17a42fb85c60bea17cc2e305f11c8e24b889a85ef0b8c17b46cf8696310a362c34d18f11b0636786c08d4b1b3c35246918d9e1a4232bc7350cad1a2636286888cff1b1433f46dd8e721b7238fc73f0e511c2639f873c8e0b1cfc38446bd8e7e1af2380c7050e991b0e38286c28deb1c8c3a546e38e461bd2006c72d00191b5639686d48d6b1cdc35a46558e6e1952370c7370e3d1b7e39b87008a9f1cac2a7431f8dc20c7a36ec6df063d1ade371831e8d6b1b7418f42278d6e089a32bc6b5044d003632b800c8cab19540064bdb86862f6a0c2c5990309305e1b08c3a9827165c6094c118b32305a31bc5970c6d303e1278c0e97fb16545fe4bf98b2a2fe23f9c5950fe52fee2cc8bfa8ff316643fc46058b2e1812306c5970c19181e2cb86068b5716542d545a78b2a169a2d2c5950b49182e2cb860a8b5316542d4448f8b32123a249c5990925122e2cc848a979716645e5448d8b321232248c59909212f262cd8bc88707166c1c143858b360e121c4c59b0711302e0e28c10897312e460547038e461c0a68bc1c10361345603c85eb023a046c00880291a2708fc0618d11843e024a686c1c102e5337e0d181728cd70154335873919bd0e86197837108de0bc20fccb0103f22cfc1d080e9187a0c345a8832f06e60bc44af895b08c211bc67883ed07e610fc21d8b5717f2178c2cf8d0d09c2343e1a5832c9a1b2d3c5ab8b550a8a307c2f788c099e30ecc6784d0b8b3e1f521d0c1070742342603280251a0b030433ac1a1008d0e861d08a7b1432005c00980530cd21cdc33a805d021631ca1d0ca19002e004c02986690e6e19d402e810b022a2d3c1d7843b0692080620283811432005c00980530cd21cdc33a805d0216017c0e4866b0e72198c4af895b074200c401980b1031a058416782d3040208fc407802905fe062a673c31316a133061be831f05ee1b7c39c86d28e4b1c143924c8388b6119c2b54c07865e1e0e18a82ec8e230cbc1798cc11a1107e60fc8b010e2210fc16b8065020e03040b34711865e10fc685837d169e0ebc60346f388762d3a368c0c10f0519ce16988108b5b11d45aa43a38b7e06ca1d0c6630cee00c402e81ff8162042c0af41f98ce62c046828d0b187a0194682832f01d22d5c00f82e306260bdc5a886d30da21b542cf87390e6e1cb433586f30e2219e40ff840f03f2014468641ff81d20e8c1cf80b106ca0bc422a8095094a003c64141f996ae2d442cf806512be256c1d080b102ce0b3c16985ad1022011c0fc81ff10c52046010881087430e8c1d0841b06ca339c5a74d0d80aa017c0db81c90342081c67b85449a17007c17182f312b2257450c801305ee1b4436a87370e5a198433c8c590062017402f817b01660a8c0cb84951a130c5461e4d05865e0df46828b4e9a0706840b94cbf80ca3422339c67318792046011823e8f07340c04a419798b200c412681968ce719cc580801f05c60d5437387370cea1b445ed82f903920d5437487390cd633fc02b8a05036e0c4c58381b108ea138c5854673997e007c171878300ca286400980530ce619ac36287390db6198c17b803106fa0e4c1c7810706e62d3c21d88108f071e0c50c8d09820e03041b980950342340a3c1c01f05c6004c02986730cd61b1439c86db0cc60bdc018838f020e0dcc3c14cbf86aa1b9c39b867517b6072465f469f844e1ad439a869f03a9341e1a683af08761012682c3af0876301a65fc3550dd21ce4335832f00ae06dc083837303620bc419584e708de32fa681c00f008d34061c7803099ff004c67f46678d8a) (ReplayFast.packedGroup 6 0x9c45808b53037a19bc37d866d0cca19a45e88bd50ce21aac20580dd01b62d34098895912ba01cc27b84f308aa0c741e683cf06ca01d4307829b039231b4132859d01821d5c53d87cf820234a23abc36501ae04545a7873506460bc22cecb0116a606f406d8a1900d2004c00b802f16a214e43eb87870b7e040466b8bcd054e326a03ac0db169a109c5ab407384e22c045a981bd0cda19943348bd117aa19c432c86ab191a037406d8b4d0262256c4ac895d12be17242e785cb0baa2d5c14d81550392072c0e684e318da1d3c26984eb00e6040403c826b00ea1286060816105aa0646408801080eb2864009875680e709944ac895d14f62f3406c80d700ea01cc08a854f0d722d3c6508735192614c41dc853908e2335c5a882a7032219342ce84a08e9f036c5a6895912ba1b9469882e314f62cfc08080790e9e1d34034476388c211bc2b5475987761cd214dc06100be07bc0f8801d00360a6c12387f505911d5e06d8b4d16a6173c5ab8b01037a2c0450c8069002e00bc3aacb510a7211a43e7402f99c2064c15e8cb3005d09c606e80db169a2d4c3798271099e076c68b47538b92173c5ab82d70a7a1d462fd864e8cbb10441e642cb817e066a138c1e50ce2102c646813112b2257427884f30ae2173c2e58b5705ae14f40aa86e505ce0b943ac87630a9e0a6c32e82ca82ab0e941d38735169d037606d8b4d16a62d5426880dd021605541388b01037a073c02a805700c2001433b85c5985a1b741e284f284e3042c268827101e629ec08f811d023601e45a783a701d2256c4af8d1300220054014805d167e19dc17186dc84e305542688d350b8a1c5413884f10e97115433ac1a11a191716085800b0b8a29ea0aac10b09a225644ae866902aa2f545808d1f0b8a29ec079800a8b8b01944ad895f023e047408d8b4f03360e9c35a82e3167e12ce012830f0095002e5e883ab00160352138c06509a2256c4af81b7034205cc22a84ef0b9e2d5c16b82711a4e080a06ecb5316aa134406d8b4d12b2257406e8b01037a073c0aa805500ae000400280e900be319c33b8b4f074e1b720aac1cf037a134433886691a32102c355872517aa13cc0f781f11886144c02f80610b9e172c0be829b048e17d400d86570e9103765a98b5509a2036c5a6895b12be03740aa84b30e9603cc6338a7b169e0e9c33a8c610b8a286233ac713065601e4070895b12be06dc33a8a1904d606c400b80110392075c02f80c30cee024c36e821f05c608fc0138b3e8e97256c4af8d350b8b01942e2467580ca256c4af85c5834203040ae82cf199112ce0f284d10262256c4ac895d12be19c4334840b096613c427984550ae2173c2e58b5705ae10f45a783a70d6a0b8c17382e5167e153c32e85c501e629ec03c871301c20c8c19585c7077a0bc417683770ad6114c18080108b8b1d443a98117059512ce3348bd50ce21c9426884b30392075c0ec85150b8a319c02f8b4f00120e9c35a45c58cde1bec20784d112b625644ae895f0186171453d80790e2602541d283650795171633786fb0cd20eac0b283cb079a16cc15085731a6112ce0db8669036206bc19582650e2629ec079816597a20eac06c800b80161ad20aacb5316aa134406d8b4d01d205540a7815302ca34d413880590002001408081a114f6011c02783ab004a0c4c36e8b3f16a21b4c255c47505f109c626881b70342011c1018209009e05cc00a8025039212cc59f8b5108ea0be428982018e4a1b620b2c0e916a62d5426880db169a19c4334840b17a2059427985cf16ae10f45a783a70d6a002c6148d2c82cb19a40a9814f02ca2cfc10080250ce908060db866d0cca19a45ea815302aa2864009801700be0724101818d006505965a98b5509a2036c5a682e31a5d03765aa80db169a2d4c3a58b3f01ba05944ad895f095634d40798a7b00f20384008826b004e00a411f80c305a605820b2cb5509a219c4334866d081619940b284f30b9e2d5c16b816302c20194058827082cb2f540db84ab1432005c02f81c903620cac0b280f31a6d05960db84ab1432005c5ea805f039206bc0d885c506560ca468f8b5509a208045a783a7022a1ad453d875504d60fdc306875681bb2d543a58b3f01d203746848d3481bb2d543a58b3f16a6134406d8b4d0ce219a420580dd09e213cc2b885cf0b962d5c16b8d3900ca03040b24d3997aa03a45a6895912ba286400b805f03a634b4698cbd107561ad4173800b05ca03642a786c104cd03763348bd501b6256c4af81b71a72286468f801700be07240d881af0b8a34c45a7811514f60374135860d0022009c014823f05a6067c0b98171040a11a423782570a8a17a43264d3186560ca4204810117991d2e5a984d101b62d346988d3b0e960b8c0db84ab1a6a03cc6338a7b169e01e41d386dd01c619dc1958cf917b534ee69882e309a219a435a83a5075634de3898a7a9a63256c4af80e91a6234d403280c1034234da69cc06512b6257c0db81a102e2022c69bc165008e19ce16786729a6b2864699c01300a534c617184d10cd234be35a83ab1a5b040453d4caf865e32ba06dc0db068a34945a74d2b861a30f2693c0a1018e0ad40eb823e9a3f286467bc01700b93326032815d0ce6011a431c1bd18c11d2e63084ab14311bce0db8cf6818702ec061823e8d9b0d2c182445d88ba))) (q (ReplayFast.packedGroup 6 0x7e228bc30f12b200bc561830f1432336c69a43e38686007c1f1875516a2145c1898d1f0026286268fc02f15860c4c6688a188a2f19845ea85168eab0f8c00f8343005e2b0c1978d870cd2145c33c86d505ee0be423a8b550186138c02b80eb14f61d546a94517805e2b0c6b7805d0216043469b43e39a3e28641f18cbd16a10f8e00f8343005e2b0c6c4866917aa2f846b78bdb00ba0bdc17c81c90216044c1bc847108ea2d3c5aa834d09c614ac202853107c6145a6c4c0e9003e0d0c0178ac300ae030c0828b5514f611d408682f9184201726c3c01f068600bc5618bd517c2017417c810d022611d453d8b4f16aa35c627187549a3f03a41a1802f158600b469a866917aa347c086810514f516a60d881b303020abc0f141a9869606a2017c02f1ae1016e2c085a8805f016c189802e98cf0d1408a8060805f00bc6338d4e9b0b10fc1f84d8380f21d326c0c4db1aff13642b54cc985f20724238852a98cf2d4402d830f167e36046bf802f06622d3400f8343199211b46978d6705e22f6c5aa83770cee19e467486d505ee0df45a78d8318ce015a6c1c4d7066206dc28185070a6a17941dc8d7a9a0711b40e38d029aff016c1878d7e98cf03cc633811f14f5360602d830f199200bc4ad895f09f235fe59f8b51005e007c1a18d2f1ace2f6c5aa8679069a1b5468d8b4e9afb118c6574d7b86620cb2648c365192135e61df826f01c935de1a2816c80b7016c6b84d758386140a6b9c33108c60bb26b8c02f1a9f0cc46a74d6f875e0ed45a78a7b1aaf0d146ab45a984ae16a26b6c07b06c535766ae80329ad70d1c6b4cd2f00bd359e1a184751a5e359617c8d6398422f6a693cc3714f5016e693830d00b535866308d5f99d631626aec18d02e5356e0e484dd038606c227cccaf0662117c23582e919e20fcc27c832c999b0d9438f405b9a4e016c5a84b01877a15aa02dca19002e00bc1988013199211b41788d5b16aa135c1a58d3b1602064c01986630cc233a45ea8d2f02da016c1a2810b18c234d45a78ccd036e141c1eb8bee9ab700bc2368017068e34bc0b686790cca31640c681931602071c0b94d599ab22f9269dc4d7038e34ea6accceb18c1355e08a805c994313740e18ca09a4f00bc59f8343143200646648d55169a34bc0b68d270cf203cc36a8a7b05ee0df45a7811f18cd35562368cae9aa70df45a74d5186620c3c6a7c46d05d935360608c929a9719dc6748056999300bc0e28cc89a93005c0194d478cd201626a2c46d05e1350e32986510b7218326a0c70f044d3326664802e9a7f0d7c1c24d3d89ae34ee29b850289430d1c2504cc98662332269cc3ab01b12f4e1d383ca818f031c5e9471f874e1c7a698cc8d00a534be0e48c0a9a5b0abc66b4d2794321fec69a4d1987fa1c0c36b4cc988da0bc40488176998f1b4c67480529967160c2f24ca186621504231850299270c3c012804897cf17ec20140a9847e029605280a9002125765ea805c8d0f1a1c33d805c92b3005c50c47f58b9e13da3abc48106051d561a68be68ea70e941d3832d069a2d3a3a7c05f0cfa1aac0f7471f88220f2a379c5cf09e51b9660683048b97204402344a1802e2fa224fc0f300ad11f603282d702b90c66007829b9022037610f817505d2025a06dc1010e25035e298840700e711c41bc82fc805f036c5a68b5300e60c641a3834516aa2d3c061802f0216047c53d80f300ae19a45ea8bd101ae035413280071996016a017c34716aa0d145a780c3005e015c0748c66805f0c6c1a38b5506862cfc1a28b4f01ba2c0406183350ce219b420586ab0cca13cc27885c90b9e11545ab843d0e6a17ec191832b192614e45a882ed061e28640348013002e00ba06ec0c301ba13cc38e8c8d18c2342450c40dd8b9e1d4c21e8b5680e7036c5a68b5312b6257c06e80c300e60a6c6308a1900ae03a40798a7b023a046c03c8d130046004214dc10b01b62d343348bd517a2018402e81c9002a31b41328c3714f603cc1d580d684e30dbc2b5407396a6037406180db169a256c4af807318c22864060805701d203cc53d80790e26038404a80930646171c1de8377043e15ac230801105da204401d82a702b9030e0de86f3160101ce06e80db169a2d4c33886690cda19bc20586ab17aa199437d8271160206f403980e901e6319c53d8b4f00f21c4c1d380e1064e0c8c195826b08fa13dc22a80c3081e0f241b282f081872c04098895b12b225744af849f0c1e0a6c0e484a11602256c4af8a1900d2004c00b802f02be2d440618539090614aa24fc3a716ae331c20a8069079203041b2809488fb2d4c06e8c8d0ce2102c1388b01037a036c5a6807301d2319c5a783a701e629ec3898323065601e407085c7077a11f4135866d0cca256c4af85cf16ae13ac24f80c10b3b024c008821f1021127e5808a1900d2004c00b803303261d5223ec95b12be13c4372845505c62cfc17883770ad601d6243845280e72d4c1388b01037a19bc37d86710816036c5a68073081e01d40aac4f3063a0f3203ac073081e09c45808b53037a19bc37d86690dbe2f5433886590d56323406e850b01b62d34098895912ba173c2e585d516ae0a6c0aa843d039607341e58b4f06ca0d9c3a784d309d61c7c3a3870b0be60ffc1fd811506fa0e3453d8b3f08fa127c080871316a20c8c18682ea80e7) (q (ReplayFast.packedGroup 6 0x3341c184810b5503360b082d507ae0ed41d988990b3231b429284af0a360ebc4108cf10b561204066890d120e240c1be8419110d12be25785aa904331b4292847f0b551a9e0f886a717b50336439880f019a2082451cc670c5b2f3c61445258a4a146c32543d782c20cac19383d70bba18f431686410a4e389c3f8c7f10e52227e44f8393071e229244fc8a3073222aa394c39b0e520e5444f4e2b90220132714c8471126127444d4e278b320ec41d78385046633c424383829c4b134419d86b492bb005c4ae86689ba7374c1ab4e23837a13ca710c10b0809387e5f883ca9c3b0e9c19c86dc87eb007c17c43ef87de0c8c1fa4e1b884a0d4a70cc0eb037a015a708cce917aa38440294c47988e016270bc4dd03653856009801702da017462c8031054602740f3817b032d384e338867d00aa3846000805c8a1332dc1ab44c189821fca280c501064a14222dec5bb0b7a0cb20d4c311004a06a2707c32f0659098625c826105dd3836328864f0af61fca705c4e31a2d09a62db826891330a9c66b48958b5e17ca448c5bf19ae0abc60548498c2a211614e82c8908722444248845092e210a448c895093a126c44848959132126444a4e0986720d445ef83fa9c0f0cf41aa8dd500bd381626b85049c070ebc1a6832c99bf11a466f4e01869a31f26ffc33b06a937361718dcc9bfb1cf46ea8bda9bf700646fcc3e31bef370c39e4df583820cac1da83b3036206cc0ec8cd69be703e46e08dce85730ae43064df188560d426f7c01f00b937b635a871509e534d669a87129bd70cac1f64de988722f9a138c37704e1379e6f18de5983a373a620cc8d1881378e0098de181f2014a6efcdc906a52f9e1a68be69bbb25743304c038202300a6edcd7f1bb316542624d7f8a12140c2dd8d7e801b003433644ff8bbe10fc1f8832b09fd375e6748dd70dd20d4a6ebc0190cd219b45f0866505ee0e4c0184dd1867a37441a94dd58cfe1bc26e9c6b50dcd37463738bd519ed373e21683529b9b0f8c268831e9b971b9c1a84dc98cce1bc26e3c5df07d537162368c069b871b543754dc1983a014a6dfc4f10e2e1cf26dec6ef06a936ee00984f1044a01526dcc0131b6f1cf460e80549b6b0eac36e4db383de0184353cbd50d4d36c6227801106120c1c1a48c169b5f0d241834dad97aa36526d5c00f009936a61dd812c9b4f05bc04d4da5987a32bc23483149b4706940cc801100ee08fa6d0c5c90a0d367e008808502ed36760c682069b37003c04b4d99864a06c2673c3b919cd365e1dc83b708bd1ade20586b69b2b007c1a1805c863f1b5418f4d938cfe354a6b9c3131ae5363e1a58ca69b17073c0304be9868e2fa26b3c2450b19181e08580d48b87103421c82b38b860acc3034d358562039222fc45f08d615aa693c3790bf6103268fcb4f1aa619fc37f4ce789ce0cb266ec38b05ed334e0868cf6992311a40ba4bd386fa22220d5c30f187906760ce81aa96ab0ebc5f74b51871e04f21b0c361070d2d3e20b8bd2969b041403c80e4967f198c6748d32958701ec53dc37f06c528662dd85e292bf11a4657495b897e140a3a9c6c10a9d043e08783ad01a91c7e1988d1e8a2f0c8c1df83bd09571d8c17843e3868212aa061cd81065900be0178ac312b6257c1f18b4d01f2030c50c851700020cc46a7846d1aa234bc18982f1167e2d441b2837706de2f6c2148d671b0219dc5aa86f90ea60f2a28bca19018600bc56183e3169a03e4029866f0df6145c53d8b3f004a00bc561842912b6257c19882ed05d611ac1b2871f07962d3c1d28349060a0dfc6c08d7a94f7145c6c58d7316a1145e0178ac3169a03e453d8517167d29ee6c58ce6818700bc56183e3169a03e40618b3f0a2e10a450c802514f6000c6c380b11a4e1a0e1d5810d01aa1a0c09e4a7b81862cfc50c802507c62d340178ac301f2014c61b8a7a96a709ac11f4a7b8cde1bec34c866917a20f8c5a6802f158610a407c8a7b02120eac08680d5079604f40388c9094330f8c5a6802f158603e450c8d350b5b004c14dc01719a5030e5a9802f15860f8c5a680f912b6257c1a1801f0536363c001868714f6030c19183bf077a1d8c17640c3805e2b0c1f18b4d01f233746c78343003e000c3438a7b1b2601e414d80e501ce16b40858b51018601726c9c07912b6257c135826f0022204406281a5043e05d404b8d9186de1d8a343c3ab021a1a1c06a4d8f805e2b0c1f18b4d01f2337414d801f068634ec0298d8b14f619a45ea805d1aa6042c5a783bb0e2616b45a84d8d818a20422d6c469034e0bbc048817485370f8c5a6802f158603e466e801f06860c4c5a8829b018719dc33c8ce90daa015c17c80c30b590a6e66e801f068600bc561895b12be01746a9810b021a2d3c53d83bb00f2039c1358011007e00f414d4d8b803e0d0c0178ac3169a03e469d805314f619a45ea8be100ba354c17b82f902162d3c1bc847507762d541a6840d080a17ec2244cdd805e2b0c50c8cdd1a691a8635081d49b1307041024d29820a34a26c3c049009a06840354d6f805208fa6a9c3450226017269dc01f068604340758bd780ba2f5c0294d3789a213c21f1c3e31879347e2368d3a87c70f8c6aa8b5299b7005400843e3805e0f8c59f851701d22b0c0758a7b076a1c4c03c8959861e0dcc04a8099014209540644755816a) (ReplayFast.packedGroup 6 0x42c0c681b1035e081419584e7054e036c66b4e959d2600ba747c33516e600bc7478e95169636e40db8e97037a2c3274bccd919be2dd46fd8b6e9d2b00bc19a8013061a2dbc7348b0d19b22dd42a2833b06aa1ba46748055036e20847218d9d83923672747c02f1d1e004c19a8b731d26015470f81b719be2c32749cce91d231ba44524e8f866a1f042a68cd90a893a3617183a7067e1ad219ac02f1aaa2d8419a8b4b066e006421283530dd21b9c6748be11a362da47468de3159d3a3669980f3150e300e1dd8c029d170cc41784e8997c23a2468d8b689d130ebc21d834d178d3a0600c8d1a866b35545b0802f1d120cd41a48b6908260d4c744801706922da419383350dce2f54740805d1aa62a1c08580db159d14261e583390a113a266aa8b61005e109419889831302004c6a2836f06ee36041968c6500aa34cc0db80f3150e0efc2f2845f0a0d35161988d449d0f0c3c1754e8588420d4a741c07901cd32661d780eb19322b3a740cb6912ba39fe1a2805c9b9b007c6e64be386be0e0a297c455195d14a629783290a5104ae5f1812b0a35392e03c80e09c1700a40084d1b867e346a66cc1db1c1529f62d985d88b1b336453e424f849e16321fbc2a107ed12f625e8c0097c715bc10e463d8c7a09745f146158af6169215bc2b70c1517d630a85af0be9257608a8b688afb0cf44ae8d3285c315f417047318bb21c243984e3d868e392a612c3ab1c7a309402b4b3f8b6e17d2019c013002e2cfc01943f78b6e0fdc2fa45818b0239fa00ec01b003a195a73fc2570b5533261a18cc89cfb167c3e54bf383e62fcc02b4e7b8afe0b822ffc5ff0246102273ccc2107c539de3e18bfd1802013a73acd6700ad39ce07c80569ce3103c2044e6f83de091c0f84e6d837203f402b4e6b97aa1b9c39e4e69867a005c0c98e409ccf12845ea86e71bfd39960098e6380aa398667486e91bfd397e5ea88a2847b0d1411e4e4b9c96017a72ec0250095396e13581ae9cb3007c1f14e57867610ac2e98df1196f32dc1e6404780ca0304023801500be01740e4810b0ce6080c0ae81b701d2015a72ac1050e2537766ee80309ca703040274e51802e004c1aa86e90dce1bac6748bd50cca34cc02e803101d2042c05881609c9f004c70a80549c9b30645fc81749c9719f439285149c930d047164e478db619fc02f4e45804a0c1a245c44f0915390e19e801706aa37240194e4186aa372462c4e3f839e2fd402b411b80fa046c0714e3d81e603525f8cbf100ad1a9e20986a69c77175c2688c469c7305f423dc44b08f538de19d8356978f0d0c5e34c35886630d271ac1c5036538ce3a485f49993007c5ea8be11992017a6c9cd1d003e364c36d4e31875603bc06a4e2f81ee0162710c31305d92f1e5f08bd5003e2f1c02e83791c4138b600c82f89c4f17242774e1f837a015262fc1bd18bd34c61e68d310dfd3816186846905d9371e1d784391b8d36f670f80569b5f0c3417647eb8fd604b26cdc013179d35be0138d6e9acf307439e435988620d62201c3af0692100a63cc0f11129319e61880529853138c687469798521a5a61ac35b0dd630a633287548eaf0d2c3ab4bcf802e0cf46ef8030825f005c0974bc985f2370c1aa49b188660d4a4a4cd9b008d19ae19782f08c9b0d0c5e343d7867a0d4a11ec11519ed08e61c38daf0709020e041801082c70e143f8412f802619aa05dcc6d179a14b2038c373017624141ec807107620ecc1da83af06460bc46fa8763047a08e4066864100d204bc0b14071818201c205dc0bb00e20ecc1da83ef0c9a05341eb490584320854260c10706e6026225bc33d00bd120e10a817484c7005c61a805e817701c41d883af064e098c4828107018202ec2d58bc90a7225241f78083011e0044241802b0eae130425b817489070cac193848303be14aa4a4c5390b2a0cac19386270a5a149c0ef890d09021492486c1df03c208fa482c5dd0afe23ee08383ee80e3041c03848a38dce0d5244acbd117aa0d1463c488f99fa0152326cbcd11321932445c32b064e221e2cc85970a61147e19581b087af147c636407180e20ed41d7888b00e20ed41d783d7110d222e1588887814a04ba3f6c5dd0b0e0fba3f5c2b5056231b23f4c5af112a1764384874687231fa444387eb07221fb2443c3950726223a3f4c8870fd20e7444543d7856a31b214cc1e902f60a621bac33d00c1018e00f834300c501c61eb83ef06ea01c2421c4190d4f0ce41ac4631808a05d2038c3d7064601c429a81c51c09146e2b78d66895f1aec39d40cd86560c9c2cc85970a4d01c60b083b50766226416b82bd02be0ec41d7832b064e033425786310a7218d429881c903be24340d981b700e200443a680930072008401d821502de312c421851a80e30b5c15e800f00e2086403b8c4b070a0c2c35388fb1262251407888a28d4f07c43548ce90d4e241445589568a3726c428d8948921b0b5c03448ab81e2015a452c33d06a921ce01383069043005c703463182c2033425783d7076a0ecc44c832b064e192c295859703be06cc318845319e2086410a80928c63058425782d505a2192c2cb816f0c6208fc03b80928c6308640494525846600ac624451b83e231343558dbc815b02b40538010895f0cac19386310c8a149a066c3d702c20ed41d9889905aa0ec41d78c6d0a4a)))) (q (q (ReplayFast.packedGroup 6 0x85c636472d88760ebc3964e498676372a71dc8431b86346a71cc71706a137be0dd8dee81eb175c07a83cc9c6b1bac4214e2f8e2e13da709c2a905b537be2eb84f680ef01dc0084ded97c23a026efc10b051d376626883410d69373626883410db90ab6156860a99a3377c6684db189120c2a5ffc97b0132025412a8bfe8bbb17741f54da78dd637fa6d0c1bb0bae364e26884f282ab06ec2eb80fb02a91cde39b856a994b17b4298413b858203b46528399027534460628d109b030eac7124d758dce210a03ec07d002135ae10c8215012d35760018e309a5b02f403b8094833306940cc823e99ab06ec66a40af817a01dc0574cc5834a3312690c7c700861fda652c0ed194934764bd80108e4313446f646a98d5213da050c0a100fa17aa28ac4d10dd21c8471b85150bda39c2354c1f3185a1aa267cc3bb1d050aae15582d8969b0ed45a6419f833e087c0bc4cdf802a3572669c3ab01e60f32282c32306561412550ccd301e203f45504cd3950a03cc5af4cc3959a03f45764c9987560e9c4f44c73882610ac5254c25940610ac4fd4c1d89ba35d260bc33b066e2b6257bc41308562bda5f5c59906152d3e07c8b4e97bf0ce41d686b497970cec19b8b86976f086410b80e496eb108421b8bb696e711d47244b01877e2c025b7c1b31a5a06c2448c8910a0d2da619d8dce96c313742834b5786460cac2834b558dd21a9a5a5c3210652141a055c59b015608fa59fc5991bb10ffe18d83fe833701940cd4b0d8682373214cc1bf1c75091e12382988ab7156c6d8468781de1a1a341c0ef0d0525664ac8c3c959f0cf46904a8781e63092512c3431b2513fe19984fe848b091409545ff887a17fa4ecc3431a39275e0098e2e915706fc455472981621ca2292c2310a4901c621f80708beb0a742fa43f586860fd24e9c2a1167d273624c8e389377070466f4269854209a23acc11f0eb1266626e8e3488a71394229445d89be11724bdc59b182d253e0128c94925306dc67c491386922d52462c0171ad5228e0d3804e8d3b0e9c1fe43ff874e104c28786a717be0ffa254c2a702c10c5e06087ce85271a74293400d801a26ea069c44f09522f2a006c33d114600344e6833d17aa0cbc1b98c3d01a6244c0828079076a1c4c04a83ed0216051c6f789591331034e00689cd06e60cbc5ea833d01a623b400b801319a60c5c4948115020e274c107c3af041710ec1f640d3801a27341058213042206ac069899900a20b8c00f865481a72f4400689cd0526253c109820f112a034c4e9810b021a24a40328107018210ec0af400d9d22082c149894f001a33a44bd88ed118a34ca4bdc1a112f606fc4ec898388da05ca105ce9119d230b402b80e904162734462c0fd12f5082e462820b065e32bc1b983a108aa11b423089d9130333c41f985c909ed171623482ee85270a4c4ec84dd067a0d5437486e719d22f544c081b912f50a4e74981bd067a387c02b8005114a1ba44c18c2d099e13c42e2829293030cf40068980930706f419e800d0dd21b9c6748bd5130333e4690429388aa32bc4e6428f820a31ca006c00d0382253a106c30f05d900360db828f11da005c006867118c1003600981b70d8607144bd89d9041a003470f89cd05c619b44cc8665065e31640c98e0513ad0a3e4bd89bb067a06dc14786711c26015c08580f701fa03c449489cd1986244a147c1b70d860a3c49480c1038a276410689cd195e0dcc0838da6841b083c10680fd0bae0a4a4aece9300a90a3e107820d01ee0a3a006c2130422003470f428f85820a3a18bc21304222f5432a831700b90b2e19b8e2c8337066c02482cb0095066e0118021018e066c027459d803e0d0c73c8bea808f011c5ab44eb9b9e30747394335803e3372023ce91008e2d842758b0d0b3a2d2c19a81bd16e61d9e60581c91bf90cd60238b6116d22b3c6748335144a015c07480c1187a0dcc04a8079150e3a6c64c895c8b3b0cd40d58a2489d72da45678335144a03040238b61066a28940d08335144a2da4567806519262d2c00f804f06262dbc45286e717c23a241f18b74808f011c251c33d1c35011e67486e717aa011c58684a316ea0cec19a8a2517d6073c5a58d211aa206f45b944a399d20cd45128b69159e03043738047161a2f543778659078216745a5802503520d2c1878d5116de1534026830716e6179c3b3818d08e206f444e833d0946015c27585c48b3b2c3419a8a250182260c4c08bdb0392302c6368b73037a015c07480f3150e01e4135859c808f2f5419a8a2516d22b3c4c18981067a06840234b69866a28945b48b6101f210b46d086e90dce33a46c08be11ce6014c5b981b7037a00040028b0d19b2337c5ba8b6f1c4a0f8c1d58b4b1b062a1a6d0cb690e362d826c0c0f91306260467486f91ce606dc1988d4508da0d941bb836f07a236046d04b69866a289419e843306a61b9c5ea8be103562d2c00f8d1d00ba2da4085810d075e39545434e9d867626c274dc33d066a28941aa86e717aa017400f830f16953a661a4832c9d2f1534224888c9a03340417b4e9587aa0cb2742c3391d093a3e00b8d52994f0cf4017457f8afe16921e9c36b07a6329a66bc4551a6d0cd619a802d00d23a3a19ac02f1d1e0cd4009802d1d2a01540db8cdf19b22dd42a2833b1bfe1b9c5ea8067002e017c02e8e430392) (q (ReplayFast.packedGroup 6 0x85c07088690216047c4e4805d13a22f542098dca84f3133c6a1402b846208cc10c8011005609e40db87e58f46039c10a8219098203046b580930202272468a8365121e0eac2128dbc8fc708c4114855d0fc6071c0d644638662118a3f1c21508da05d2231c4631b5d1ede0e48e5481cf1edc0e487a30192085c0e787db037a31b44958c8100aa386400080e712291f6e10b8c6d13b51ede06481e50efa06dc3d547b38dd21b9c6748bd5159d1eae703800112b91e8e10b89988f3f1aac0f842838506208a3bec231045e085c0d781b309c6078a162c1cf1c0d04de18e83ce81930324162877d026d1dae009888e826f0cf409b810d01d631fc2bec6e91c221b9a21ccc8100ad04de2be801f0f3e10e409b80e7118d10e63cf8c810f46015c074876a81cf0cf43b580e900ae19a46748bd50dd201746a9810b01ce373c21c479f8afa0bcc0db82790a4915f63cf857d118e1ea60098c348afb1e7c10b876b01d21eac3348ce917aa1ba42be87b3026e1c6c5a688de826f004c09b457d91d2005c2be8d5302161ea23d9c1b7067a06fc10b88d302da07240d747ab81d234cc02b88e9037e234a3cfc79f0cd21e8c3b580e900ae06dc13c47a384f206dc63488fe81cf085c10c80e68f3f2f5419e821704321e8c02e8d53021615d43cf47a9842e08644878c6313a11e8e00a8c488f3f240c63189928ef71dec373871a83b7085c0ed477d87be03223bdcbd517a213123b5c22f0466085c10c80e11b522eda344cdad0cd1157610a846d02ed10e610b82191216318c4e342c581920f6416243df842e070c70b43d9838209e216fc21519210b1646580131d423b240db895c84f3068476440ed866e3342064cc49122e03244a18279081e00546a98bd50dce0f5a064c91701da233c064893f067a379a076c0ed0aea24ca076c337019224fc48b8dcf0de2085c10c867f0d1213146ca88f90216318a064c279045e08a410a821908720b7c4a980c901da02c469e809281db0f6413c840f122e085c5a688f9125e0b14076855d0ed60f7c0a0869519d222ac6a2894a8ed7203413e880a8abb08c411782290aba08541f283dd1da1032611482790872254c11782df07b2245c11988cf019202d44978217042a0b143f187e50fce09ec1f287da8aeb009462443d980d615d41ec8c488aeb245c1148233042a233c06480b50ed50f662ab82290ad208cc10a8025070e1e8c3d0803d06261dac2d583950f5109e61ec827887d315d453e43d9845e08a416c4279925e245c0358217042a03dc3bd877d0f561e7c3d9827904fa10dc216842100ae1edc4a9893f128619c42ef83e907b2102c4a58d931c0225423bec91700d610cc10b82150f5a09cc3d2477b842e08543be877b04e61dfa434c3b5176d219e10b821510d2219c43a827310dd219e10b821504ee0a144334869842e0854434887104fa21fa12ac09504aa0262112c2251a6d3b960048e249dc706fc4474ee188aa0d941774e9d99d21ba474e445188a2123276fcb9f082e2e9a76ec4690fdd3b6e76b8a4c936303dc4d880569cc3398402b4ca18ff2122c0b946f58662328423687828ddb0c9c1f946258c4a1bd43764b559c3a2d5276ccd371d83102c7604ed7862a353a1e8c5c907a133460098cd09c4f11547134e319c623a0276ac4dd1af533462198cd0863f0b8c1d3831f1d013af62e78ebc9cf30f8c61384f09cb733a43748e849c6b1bb43534e318daa38d22b0c5610bc5028e05183888e2f1c5c69b4d3d87be025a5bac42d16e910be2178b968d031564340436d86da01ec04a48479136225c24d8846827f0b1409f4d159a2a03c407e8a9e9a2b2a0c0798b5c98af39e454180f714c918f60838d148a03076472d44c5821a315c7184493892603dc07e8aea89272b2c07c8b5c87470e8c5b742098a8214042818d3d0412081c26c863d09261312102c20502b6081a769c07902020392768cd2d0132086411f420b875e041c1054dd7866e375a767c32b07e53ac60328eb09d9b0d146ee4ecb80f20404049431186220c124d8cce90dd226c205ec0bd0b9536766a48d9d02d936360258d8d009d3b2610a81709d8f03f44fa4ec581ee03e450d41db83b631b267bc66703f133ae3328cde990f17ec643413780aa33a4374866917aa0cf46758cf7026e0f5a643c1db190d04ce19e86e90dce1bac6748bd50cca34cc67b813303f13b0e10182d70a89350e10b81b48fe703f40788a8e8c1b350c70687f30aa2183275ac1011d693b063778dfe861300941844bdd80ca2f72682c0651a093afe452802e9d7b13442774ddd802e3772294c5970a513aee19e88a51baa018275cc31d07913ade2e887d69d6b01e46894eb3838206ca758c1070da13abe6018a8e9d5b087c6b74ea99d521332755c5d1005d3aa602d817499d7318467581f89d3700945ee46518b2a165c3284e7b9d3631820cbc347002e19a43368bd50cca017402f819700610fbe1f78e7b0ca53a9e2f6864e9d4b2f844ec46798cf21b544ec4ea388e20fd2031c10b00c539761888e5c853303f414c42b985720582750c18d1c85065e04e82a303a2065a74fc58f0b221442680c0191a01333e0da8ced199d3a6e0df802e96a30e2c5a84e89837200ba741c0eb027932066748c809cf303c40758aca81cf0ed4073410f81d6043a5facbf51c3d39c627381b09cab) (ReplayFast.packedGroup 6 0xcf41ab86e70f662f545f081c900ba31b40858bcd0a5a14c423884c506460edc1dc88990ec60584710843d0a9913161a68735081a15341bc81a905fa29e2065c4931806345203bc4870026000c00080f3075601dc5108cd9098a281203bc02f01e6032c03b805709cf33a437484a280ef06dc2718cd903621df46628b6f03c2077c2ac8681102201da262c1bd00ae19a45ea8bd101b2099463681c9194e017a243c02f0002121a252c3651a89121e19e8e1b067a1b9c5ea8d6886f70d5c1b28cb882c700bc19e816316b20dec5b2842507ae1b9c5ea8487000235a2243c16316b200bc21283d70dd233a46f08053158e058c5ac84e7005e03cc2e6437b805e058c5ac833d09ce0d543748ce9090e39cc02b8ac701e60dec53f4487898a1b945b3416389ce058c65e8b6282c7139c0178495090e103c2198ac706e631bc08380c1076234b404d858102c5121e1b9832f09ce0bc422a892b01d200bc2438b4307ae1b9c5f0864d06f22f546ca810b17b61bbc32c8495051e29fc0758ac70182026c2c087f1087e011c2cf84a5031a1b4418c815b160a079c0f4816f10b524ae01783d70dd233a42628b6700ae0dcc6a28b650dcb06f469f448789ce0cbc2628b6712de25ac012834b061e0c1c1828e87090e0d7c1b88cf11b1d17362e68a7e898b139c3728b05098a00bc19d83550dce2f844958b631cb234245a1492b8dca26ec58244c5958e00bc19d83550dd233a43738be109ce1b9458281a1125606dc4ad8b591bc21314000802502e62d0c23483e316c5256e2738caf035611a45a18e5916c5131601786e90dce2f54342833b098a30dc53f492b805e139c3728b05067624ac5a1802506aa1ba46748057035634146c1858c925700bc3728b05003e0cec1aa86e717c20f8c4dd8b628dcb00bc19d84e70dca0b8c495895b1ae60c4c5b28edd16b20d543748ce9185a373402b83c51a79256e27381bd1ae62d92495c6e50b3a2d8a372c4e7168635445b281bd005e1b9422a8d370e2a1c745ea8c8d039e2b3a372c4e716860c3c012820d06423474182468d861e00940d38469009a083417783210dc9195e374892b0dcd139e4ad8067026200bc50e801309ce2d9400b833d12d225b475f86e90dce1bac6748bd50cca05b402e8c5900620a8c0bd809d049a195c3468119101a35545ac45058a86177c28289c892530d546e481f889cf00bc50e80131b3a06dc721818d02e628740178d9d037a2c146c882e919b22d9c6ff86e919d234cc07486eb0cca004c4b7896b002e07e449480b109ce025403d87629b2328740178d9d036e004c4b7896b002e390c494818d064a139c0b98d9105d5367650e802f1b17004c4ae495b943a256c0098017064a24a6017895d1252381a6c2c18d1305256e50e895b005e35ae19e80171cbe35a24adc02f12b62c1450e8d6b16ce0cec6ff86e70dd62f5433280131cca06dc4dd8e43104204cc6ce818d03923b0c5634d6b92b634fe66c8b0492b700bc50e895b1cd22d8a4adc02f0026256c02a8ce90dd21cf47028b4292b706dc0de8b6508d2353c26e895b130530be69b8c2f191534f62688e229a3f0bb422a82eb09ea0d9409b4d1997f215fc1784cdb868e362a658cddf1bb93246181869190e634fa2e6c4a306f71b9c5f08bd50dd21be418b836500f20cf4601896912da10943a68c9105c62f6c6ca83f50c9a072408582a308e2027c1bd80db02320c9c19583a50d220f2436e85b10a1a11342a78b670baa17342958b650a6a011a648cb4318062b02643c1bf03722cea634c59f1135080672c8201068311d426883410a25318e1d584111883045443a48c39812230c2b4c6190ad1230e30888828ad3187446140ab856a02aa1c2c2330ad20e1253ec3b5020a0fb2291c523030e114237fcb4f01f2347c37f8001191a37824edc07912b1274620c83531b8627624e4c5df1b09142620983a70a11271e37d8e3492a70d34298852b0bf615324a5cce90dd2386a22fc4db06520094743845f06be0c124a1c3bb1d3124ae3428bd50989245e1a48915804a0c1c069804a921f0dbc1b141978cd22f54250819692170d346434751887a1d42481ccb110e105562168dcf0dd21be4616815491f303cc69948e98676386a465c3331b8d21fe0868d9486330dcc758419b8336030468281a1063121d61a2837d1a32193222fc45f041921c61978e0290df16dc133486782e6094c0cc881100f92036079805290170cdc6f347e7802e39fa165cdf705951f961878e9a8f9b1f340e487e3842e1f6e0e081ae8f9b22943738bd5067a086466d805e8983085426087e28f5b0cf40b644c1838e068c23281788207040c434411f89ae0ccc70140998f660d52015c0e7042a086419e87a30056252c04c84c11392047c474801700be1e965ea86e71c35047e3d1802b129625d40dc87e481c306dc3be40998392073c3ed402b81ce085410c84c10f4627240738215043210940158093016203046cd88e880571e8c4e48425013200ac07385630aae03a44ba85e901c2053c6498d6b11d20d946208d3281c3085c10a87ad0f4a09f43e640998f46039c2b1855701c2272404c815102a625d42f4842510cd038648280e681331e8c073806511d203844878215043203cc1d58d330cde1bec04c8365084a0f2a070c0e10202039a070c7a30432004400a833d01ce))) (q (q (ReplayFast.packedGroup 6 0x33a45ea8be1005e0cf4035897915fe0b8c5ed812507ea058c6018a690756203435a80510a1a2c2a4bcc06912ee1ba4674802f0dce2f544da805300ae25e400081b706ca12dc74381c91b3126d6034896b160603cc6c18a6892f325ac58189770dd201ac0178425067a1be42be83cb02160e941d580db14d125de017896b09462c0a4bac393079525ce1d58ce519a525be21385cf19a525b61d9876291870454461496b805e30f4034830f15fe01ac6928931824a058a497c931125e024c10f8d6f002124ae0898ecc9203007c6fc48b986861934262837906562f9a428c10b051e29a2243c01f0686121a427cde301f232b2405c18103c51e9668b81c11ce20c9427286978ec612ac2b5858b02ed089611280568d070c946f544978b8e2dba18fc33f063d04f609e884f092e214209ec49d093622e2061cd97018503be0778683021a000c34b813c8ef70cf43bd47538b9238ba396c349189d048e090812303310f463d28b1b12022cbc1e88b270e5a04c4216880b00d6285418987528e5b2afc3968a15062624aa396cabf06861cb23d2c3d112022cbc59387a5061a24ae234892b05dd1e961e88b27061a24045978abf00d610b43a943d192022cbc1e887a5157d256e0098cc707e91e96593895b06622cec3d28b33180629dc45286e919d225a6455804692b72cdc59387a51666300c53b895b0a9a25a450a84e711f125a649582eb12b62cec3d28b33180629dc1d5830f1636229458686e7167a0d346648329065631f24adc92b1a89256626b834d1af524ae3d28b33180629dc1d580f306ca1ca62128cba87a32cdc4808b2f01f21ca459d8331125610a45938d4f061e2c6c19b8dcf0dd21b9c67486f917c2014c02b8001036e0f8c59e846d1a8a135c283836507a124ae480892b165d1ca65978729125728542d6c5ad1bc51ca63948b2f026210a42748e968e5313a459780f9061e2c6c59383371b9e1ba4674872900ad24066aa8b3b0f4a2ccc6928abf195e115402380f7190e015c338840b1a6e2cf442dc4e310e11e9642d8b2f0f4a03f402347a58f4a2c6c48086e90dce33a444a8a771a66360c50a491d86623a1a480c85b165e1a9c593485b964e1e9458d885b0356285242dc85b118710646e8485b8216045442d489f80f20a3c082895890df3894724485b851e29da3d2c125164d1d4e22487bc8e7f1c5c71b472d9c361ba43738ce917c23a045998c0311f229da394cc87008d02ae0c080aa8d030854129823e8bd7306c28d45698bd630242b48884809700941878c930096303406983088cb3354c6ea8e848bdb0c3c012804c8bd717b446145cd866627221f4c27d07d116c62168af68ae71ca444f451f868e310a1edc0791a690f4e150886e86cf0edc561436182461cb2057c021015d029e0538360853f039c48e40ed805626d206bc34d01ad03561ed83d28197167c73b4041805e03540768a21061e30f406a80ed14420c3c01280cb1b0e03b451080d5004a0c3c4ba89790196173414f804100ff01fc3c0429f81da288406a802512ea25e406585cd053e015c0db8081802202040b8429f96ba33a437480cb0e362b2a076c0cb0f522b2a065c29f144203b45ae80cb02c60ce41b38a83089b252c47c4367853e288400980ed16ba032c0b1833906ce386c3748ce900aa06dc0b687e70392042c1bdc51f01b50d9e0658163067203b43d28b5c853f035401280ed16ba032c0b1841306b630dc3738a831a2a2252065c0ed16ba03541a480cb144200941878307067a109460180c11506345402683ab053e0144632880c853f034c1bd82ee819703b45ae80cb09ce34ca076c0ed1a4a058a076cd7517aa03540768b091a12288411e8147150503b606a8d2b16d639a40d58a2081ab2d1c19b80ed01aa2b2c14f8cd114410a7e565833708660d4c37486e719d22f545f0805300ae000468d8163053e0d9c2be810b051e2d740288b711cb226ec5b54367836e1964584429f90fe2a0a06ac0ed168e0cdc171897712e617ac5ae842506a61ba437386e519d21be43428be11506014c1d58cd30002000c36e80d501b20f2c2b985b105f2113414f826706ce1d4a2f5c0ed168e17ac39f8a208bd7041c19780ed12f225d47488ce900ae06dc65780c106e6051c1d0846106da33c43b183f30b760e8a076c97912ea03b451086810b9b03a42e68c57092617ac5a68d1105620642340cb47066e216c68a832f06e6082c340485b968e1b9619b8c030d0327440b140ed968e0cdc0768acb0d02051c5ae8e1b18061b9c6f68162828f0ed41b9828f18de051c3e7468181da2b2c68a832f06e6082c71881628cb32f6c64581c918ee2dc22e6c07918ad131600f85fb069a121e2968527039211c46b24125867a2742064c34517aa1ad40048d52818b0b8c6ec400b81e60d1c086800b0cd2378400080030d0d0146028812500f2300c06e80c919b224c403580c50021049603b8cd914d1014603b848700a204945418425037a319402b41259806079403580e700f2131402b8ce90dd203740738011018a31fc48c40dd824a09ac67c40c5804220440cc80c501ba3632262c4e3036e06f40d88979002233140f0881080a301dc243800101d203e402884c507762edc2e6891900f234d468881908b9b0004243807700a2300c262c3c101d2138c0f2834d11fe24042c684250182) (ReplayFast.packedGroup 6 0x53649c810701cd034616d81db029a00ac274854701a20904110414589fa0fdc0a2883e848303a4118822f03c609e401580570ce2102c35584f306b207ca110c0e91c7e25f2068c4950056076c09580d109a225f2095c217042a09cc4028645028a04ac13e8281100104ae10b821510460a2c40140d1892a183c10b821501a204ac4178823100618d432286410c9220dc4198835106216bc2b7851b078e1cc2095c0d1092a00ac3078245049609a4120826704420a84095883d0c6a215a134c60f0b921904314863909e61d74420883d0e2a09a428d8bdf0e45099e06882450496099c60a883e84cf18d41e98c1510b1090630786450c5e190c420883b04ce090439d424b892a183c35f86c10e661d0428d8267107a190412542678c1e191432183f7107610941f4424b8c1e20f440388550c920fa41e3884a848b183c10a8825100218d432286410c9220b4414882b104e16dc150856d078e099c25785d881a3039c098860f042e085415e80d110460a5c122882b0b66099c35e87470d920b2460788290c5e190c4168827083217d2122c2970c1e18fc3148639104e20b4414824b05921b1c120c6b30832274a068c49501ce04c4015860f0482091414b82c90d961b1c36487330d761acc384851b01a21724314863909e61d7c42b871504d22f7c4e940d18056183c0ed8231045e08a4119897d06760a0c4b183e910d21d8440488ff01a21c82141cc150ec2202442a87210c860f0c4264245892a039c09881db046208bc1148233042e200c1418835048a25f44b1833b07cd091610b80e70262125414188350482183c21f8831048a18bc41b84190bea1d144224245842e183c122883287cf085c3ad83c7078a374a141c2410c1e18a431c8282829b1e8c0a683e70a6609cc0174283906e20cc2f5884484e7085c10a827304ea0a0a139c217042a200413988028a67158c2ab802f09fa041c2f443e7829a0a7c160802e829b00bc16d814d07ce0fde3228639107d0f9e16d87a303b6151c0a684950ac6155c10b8215028a201441f883d0c7e17a441d83e7072e20e20a2c60f045e08a410b82150c6a190432482d910b220d44158855109a09ec28d88090e5e051435983f7103d053611782290a66191432482d9042e085429d8823104e20a41408801073a05343ee453b84fa0a2c4188833100605341ce87de8a67085c10a882504fa20ba27ec217042a325c1acc217042a09dc142882285b7076c2a484e90056270c49c822f0452085c10a855d05b600bc27e82c3104a20bc13e883e83b7076c1ac82190a661edc29d874d130d14ee10a801f06862f6c3a786770cfa063427d8ce9185a1aac07681f102ea015c0178455051213da1acc1db06b214cc4d687b717ee2362299c7b70f55076e29981db0f0224e2299c1db042e24e42ba8933199637f227dc215031a13ec0b843598a7614cc3b7853901da0d6449c89c311b2004c63080170cd22f543d08eab18bd1e8610b8ccb00bd1e066c588ce86b3085c63681c90f0223cc19e87b306b11e06630866917aa1eb23b7c1a705bd197e1868757064a138417582ed06be320a235c2a3013a197a061c46b01850e561ca87d48edb0cf44944743821a15f2391c74313a50da61b488928ddb0c84376471b88323112378c9e701e2286a34dc0fd0091102619083230811145e54d8162897b011c0b1841f005d1276014834b1b61126e07880fd153911361928ece87c70c8418343cb87962a0407b8a62879703c40758ac8872b126c3e843698e46225a168c809093a207209ec13d117a22ea0c1c18312ce03dc490418381f203f448c415f8a2e1c4a099c59f116d01de2688c5080a3060c0084049805e04cc0b18049155e0144581814714d201dc4618a0480a301dc502802f002604cc0b1833908220d4c3748ce9101a29a403c805301d21b9c5ea8e3115fe0f040248aaf00a2005c5e7805d0162042c0af815d08820b444974133805e0cf403b8a0500922abc6018a691a4a11345814077805e04cc03b8b0300923494557407780ee01245578133072a22943738be10dd21be402884250182300c3b78a69075603cc1e5838f061e193457f407786d201245578133072a22943748ce9087610f45818c0314d2203403b83130a950e560248aaf02660da402888a507c61b9c21e8be101823254027876d004a12f457f87c3072a19321f1c0510f7a10945818049155e3494099436980a21f040178369160e0124557813300a20f8c21e80470b3e1f540608581180215fc4a443e382660da45838051114a1f24373842517c22c0c1d7830f15fe39645e3834d16150da61898049155e01440d38e52858f1cf46e1864c826700bc0b1812515fe0c3c0288049129e2aba025c91700950126017843302662bfc19b83530dce2f540248b0310fe21446ca4133805e01245818c7f03562814088c01302650126024802e8117044c20b83a710e90126024871b0dd233a46f18de1140a0004187831302222bfa024c33d0092379c502404980a2022c024804f1926005457f81a702230cf4583871b0ef619643738a6902c62f545f083bb00be0fd41f181c908e22c2c4ac808d89c6254a045c33d085a0f040988051016203e438d87bd0f021bc42be8449011a022c34d81110c1e1ee43d0814106d20904163496b80021962028c06912d62c0c4bb86e90dce)) (q (ReplayFast.packedGroup 6 0xa2406f44c1944a2df211dcb21161e11d459241ad845a08ec0d644bb855e266210bc53d042d09e60e2827880530d2c0144215842a219a0cbc013032d12be1a184c488bf0c9422f4103820618f2244c2e31b99116608a8036889f12ec2bf425f8d1e1a8a04bc25f012d112e610887e84c7004c13140c38662030a188c025062110d61a6870687ef0ebc1b8836b07850fbe2aa856087d3061c6088526831300940c4848e87cf3a0467b86da81a306f406881cf00022fd21f0c30d0ead0f7e61686f90856173c1eaceb90de50f4e2dc857b0c4e178a03ec02100f9090e67e8056843b090c10e42ab98560aaa0c3c527030e14b21e3c33108da140a1e1cce708690cce19882ea8573042c086828f1519082e16080f717e507d62158e390fe9059e4f28167006e03dc4f1416782ce279c07e89e282cf03a44af816713da32bc692845513d20ce40fa89f119f61ba4616820b09ee17444f1420b93da06fc4f141f5995e0cbc1b988c9118e10fc1f683b112d9059e1e189e11192231c199820b13e210fc16b85cd0a0a150c27f87ed0bbe0c9c19583af076633c422783ef057214ac0fa816684170dcc1e189e108620ccc46488c7041627a442186ef0e020f1c37684f918790f1e4f5859f0c1e0ccc2e485e10c4216942f789ef0a6e135c44d88b1062a0f5468743c39192231c6aa89ed037a32bc1b9832f1a4a0e8422a846113d233c4421875307e50d7e45888b30c3a21f215cc43f0c9e0fbc15c4359865e3a1c1b58371041a0094187832707660aa42ba855b0ad50d060de888e860f2fe42bf866a860730c470f42db824a29c2164cbd509a21ad40048be88553166c2cc8302854f0a9c1548c6c84a3094412c8174856b08d411581ac854306f469b87150e3a2f546468be90002387a14ec105076a0a3c1ed812c852f39ac6ca4269830209a40d6428b839e37f211cc239050706f4140c1b9008109f605680ae847311b411c42538756109c6984239836e06e411c84dd04a60cc4283425389ba06c44cc82af123215741d1827d064605cc0bb818d04a6060443380a913ea1c4c074803284fb05dc26e8503133216fc1d181b1055e24642ae85850a7e2b2401788671cd227d211cc33309ba15742838503123206c44cc83a304d60ed45f7823913ea219c0bb42398a422b34733802e806f00dc52b82390372296213cc4dd066226642368890847308e452e42698456078a014c02909120c1a11cc8f711ea09a4532823914b61cf43748ce9185a015c074858d065e0e841b98caf08aa11844c042399d2608e402b81ab0b1909a61348a5b1aa208e611c8a63006e295c73489de84d31cf43748ce91a8a015c1b9858c847308e452d8a5d04d236e44ef426986263b7452e858d04933a4c02b42398472069c72e803700d508e64ef801312ba29720eec425186500de12481dd14ca297445286e717c209a401b89df1cb2134452d81ab14be314452c41dd94ba077438f86d51b4e299a0eec03713be35cc38f8d510472298a0c1c60303ba14c201bc24914ba004c47b88f504f2296c13e805519d21ba46ff8a6706960a04532888f06b60ce4638840f14c217240c18a5f075e00da140ca5d002609f402a8ce90dd237fc38f8a6684fb297466c8a6704fa29946ff86e717aa231213ec1bf14b109e652e8dfb04d109ce2688e7881ab0dc406a426999b2299a124c9bb14c508e65338e5914b508ce1d580f3084a0b8c1a986e919d21be436e805709da334a0c1c33d030508c61b2822f86623a2c1b380c2830710941a986e919d234cc0c183c10b19060e21283530dd233a469980e90dd619940098c33036e0f040738079030635e4008801519be00c43b180b106de0252111c4d7088611241a68535193904e61f08e9481bf04e41e380df109102a615a80a880a3014402640b984921ac4357865b0d92088c05c421986be08e210bc2d70ea107e61ec80e0812703841ec8092824f0544441409381c2085c04980e7053e236409385ad169a2672093c09301ce0a7c033822f0466241c093810d00c21e3a0edc0eb021a1dda049c90509821f3407688d9133a39ec00980ed042a0864336866f0cca1bec0fc80b1012603a4080802f120e175c4b940e181c2233c00b81db128e085416f8469031a05dc0db8d6083b724e424a8229046203840d68ec9036e1e02070c2190e9a018462480e108aa09cc24140e19266038410a81db04d206dc0b840e1927200ac10b84d101c231b44a84269927236fc01541db83b609a2139c039007e1f02134c061112600fc62440e1927207243be81b70f661cf2030c26901c20182134c061036e085c139424b9d82364a030c26900c109163fd8c6080c3092c46c8061042e08540e087e307be3acc0fb80ed099e09140bc42739d9207dc0d7426987b20182133ce59184e34da125c7cd00c1091622a8dba8483105c34e42218e2a1b841a041db82d61df2068c1cf068e1d3a030c0611272076c4de80d1031a073c1a3874f002e007c46c8575130d018606881db005613a42a384b5097e08c411781e305da0c946a1401d8676134474f8bd5039e147c5f4806103e239bc2d7829d1dca0fe400e8e32829b112c385870508b1034606881db05be13ec2a3414597aa1282095c21504322fb2068c0d10092076c0688939005613a42a3849505b6158c2ab812b029a24fc2f485d70289) (ReplayFast.packedGroup 6 0x18a66a781c504f2260c01f8c3681b337e46ff80011b8102a617980a90ece0364314827f83420c6404680f70081077e098849281b302a43b381a1066e0bcc35e80d917760c640468c7f0afa042c086828f1555036605487670d7a0bcc0ef808d024a128c2128bc30dd2300c67486f90d0a2aac02b80530756334c020800304fe03620efc51b155610b400f89dd00560cdc32c835317861b9c1dd8bd517c22f6c32681c906f2077c3d246bd99b202a232dc74318fd02a63b380a90cb61aec5dd81250e7a2f0c3738bd51b2a042c692828f18ad196e05487670cb62ce2054c0a90ece0bcc35e804101e203dc04681471a4a049455246bd81521d9c314c0411a2a124c07e8c030c5102a63b386bd129a00ac73a81b709c6331405481b08d7b1d9c32dc3370cb601022d0c0f90b410e1e06083868d7703f402046b3837226c2358c1c9036e31da2c9c4650629115e2ea845709dd163e2c785931c11085610a81768c0310fc61d44878c02121a1c4c277079d03d61d580f4815b02b41c445919d86081a26dc1c518162664157880b02e512fe26d859088cb353c23281c509ba05cc25f83c68d5f10c473e46a7887e01c4637469d860e342a343c1b700ad196e0dc824284bf075412f81188c270b542d545b581fa090a2d0c0f716bd15c62188a5484db09b466743878ac21b14083836d02420e1a244cd25011911e623c85a109a613c217ec47905f9037e26881bd066e007c64581cf185e19dc33e8e3d0f6633a461684890d560d5c02b8d930b6a07c473786130ae2037a09bc5d7026e3142215c013068101ce1a6801f17aa2f8402f8d950392042c29580731a0d0f7e3d984a284df09bc13840d7803e2f545f0805f01ae36520fac42b06ae1ba40fa8ee107bd195619183b719063882322c3370c8306f4121463d858a2942316c5850d4d16ce00f85b28c5304945da462788322ed2301c659148d17360928b288237046c75a45c38756175c642459187720cb22bdccc5031625fc5a98a84832333140c8455587763b5229fc32f189d029605287ea898f138c701447f987a35f418a42f98bae31d20eec5910b260bd2066c34d019a316a08fc5e71d6d023608f8cd9011a07744fb811f05f22b5c33a84550a7e155217cc1dd011a27dc681811e84470c4c71082ef098e0c841b7837708fe1cda08fc08d1236039c5588239067a047c197824306aa03a43748c2d074232bc1b9845508da11844c08ad6823f023419e8ab104722b4c12180fd1581023608f808d19b2088c00f8901024a2bd417c83af052e381c163810b03920de468b87db0652170c28e42f9920224b4073820915d9088e66c812515e2007c57d82230af60ebc6ff8e070dce072468b87db17aa2f841948d950c9a2f1c08583790b85088e49280e70413128c3738bd517c22f6c32681c906f2345c3d2832b03bf01ec487411f93760236104806b05f2007c2e6811f1c0e13ec0e48471024a023455b411f95720cc40928ab703be0f44218859f1bfa34640e487cb023e088a2e6c2f903ba27cc2d7c06b0be90be6104833703ba08e42e686031b6e00041aa82430b5e1ba43738c2d17aa2f8417c84710f5607246ca810b09d232bc1478455006e13c46ab80f1099e254c0b145af847236dc00084e9066e1eac1aa824303921b9c5f082f908e2138c4a9893101fa16ba301c2391b6e00043018d551bfa13ec09281c908e20234579460384720cdc30186218926090a301c33706aa08e469787b28b9b01ac2fa85cc899316642ca84c88b9b08e419b84e3024a090c4fe88711d8e27ea06bc10b0392035a2d7ce3b15cd08260ee806b041227cc55e89010bea2ae2104c60304720cdc500835504861b9c5ea8d950216188457d85af0b9a03c41044621997a330a301c239066e02660e780988beb0c4c23481a711460bbc2f5c08f02e917a661b858c8bc33a446168cd70ce917662d88aee8b9b240466145b78b1a33ba2d9c62d1aad14f629e890a875b0eb462045af959a1674564455d83921572257c539095d161644a86e68abb11c44a941df89ae077a13ec5d3085632dc1eb41df8a6a12ba054c1df121a02a413e4497892e06ca1e6c3a70826271c1e645298a5e34da165c5990a510826147803683bb0774104855d0b0a0b2c66c80191bf236e42d2c1bf159916160ee8cd904120064016855d0b4a37e42c245a59dae2be22c2ced715f90b2e39e86eb0cca1b9c5ea82cb0b220cdc49180131c2a36da2bdcae91bf22bb22aec9bb03bb15740ee8abb0412004c6db856f837e01222b0c3af1bd107766aa82090ac207740098dd70d3634ca0eec2090ac2004c19b823903b915762ae82088ac32ad42aec2391b71156e07e8cf48aaf175c27987191c71155660b8ad90e2e0d52104c209156208e46308ce90dd239a456a895f09462b4a104c02d0026019c66c8ad904122b5c731853f837e2b02104c1c7066211b43c181a3041114ee03387788427040472542118422084c32a4537822a0d140798bd689b313646bd45338b0e3222298c4430f9114865bb841116f1146e00f83430d0e000c69d445f861e117c4a1427b8f5e1e1c13d87a68a0b384c0da44ff8c4e304a27ec84717f638a227dc337179113e617183a71981092e075824a8443088469b424b9a9621fa0c5c0230315007612586ef0dce1aac392801c898b03dc0df805681bf))))) (q (q (q (ReplayFast.packedGroup 6 0x38ac40880c700d62f62027c153029e013a2a0c0fd0a0514d6044803b0021149618a8212823311b465781188a2f01ac3e4450394f203cc5a041a5834a20446d1447d811a2b42217c257018238aa211c69b1621107e0a8815b07e11056211841f082a10bc56e4437869600942648029018e01320bccc19180205e2211c47d1dbe2b9220ac423082a2b6a20fc4370b62107c57344fb8faa1f6430887d684ef1ed43d782770fad13963eb87d50c3a1ed2168c2d1102d135e03c8e0b1d6913262cd8bea8937126c54080f316b512de3f9802e8953011c07e80f11545038e58080e2893322d4458861910f911fe37486e719d22f5425b800100a511f65ba85d888ef10b4612447387a2167c5954459802e196222bc43107a1114e3078440887322545d0417f8ba605fa1d4c66d0cca35221aec2bd03d90cde15e8ea6848319bc37d86990cd21b7c07c8113068a09045a74319822615f474242df800e2f5a05ec0bd047d0b6e25181130af909065a8824085a706e44ae42cf81e618b2163c2851139018e0e48063080d0b1651883a70cb90a5e1908cc8852316cc44a80031a8d09fe089845884f3300472641dd803e0772119c0f312e508561be80ad0f75084e03487c083f7300c53641dd8cf2355a0d1c93d01bd05fe2138cd282330cc426b846d1a8a26640e285030a0e16fc29a8cb281bf11b413c81c5133209ac10a408f8b0616f42f24019866e006404782f31b4a046406f87cd03ca023c19b82e3034607ec37486e7185a2f545f08bdb1b2a077432683f503920a8c1bc81c11376345c73884cf0656139436e835d02fe240447387a503ab09c46b6417f82fe290447681d5149e0ea4352847308ae153a0fdc119011e37fc0fd41a381be023c17981a3120226ec76d41a38346046404781fa8347046406f87cd011e0bcc3738be107ea11c40d18a51120226ec52641a39a9e11b46a28331038e0c541b78377034615046ed41fb8946290208cccd901bf07ec00f808f01be046409eca0b058a290208cc08f003e037c3b38119027a284c108c4d118a2012209ec01f011e0cdc32082c501fa288a08cc63d1421037e39e80df011e0cdc17986e90dce33a45ea8be117b636541fa81c9021611c409e8ec50322023406d82130a4a084206fc73d0056023c17986e90dce33a45ea8be117b636541fa81c9021611c408c80df0322036c10982118646171c44583bd095609c43b1845283f7023c38841e7994211d418a87be8323059c07986f082bb06fc0de8048827b19042b78056824b03cc0b340df81be015a08cc08d01be015c07b8ec508fe010206fc09f0502284204fc46d066211943c140199ace0d54630801300320cdc17186e70dd62f545f082110cca2f6c6ca81dd18b200c40f3817b013a0a8c70a824d044e37ec350408f81be26ec04740958a0201e40c8408f81be0684179808f01d2046404f80e9026203e407b83cb16b601e41b98c3d012a00f40084119811e03a406f81a105e61cf43738be1052e0fd408584710232023403280c10da2013c0ae847d05d215fc0b981fb0279046639e86e717c20fd42388dfd03920b1c1bc82971202023c06f80f7038209fa04fc08d00ca0304368804f05d219d2047c3370486037c1798119011a068418c809f011e0cdc0db81bf198a25c45ad80af04662a0208cc439013e037c0478337036e06fc4b88cc5015e196c54040af83ca07e42808811186d027e00f80df03420794047833705e60a5c48082c71bfa13ec121810b013e0a8c1bc81c908e211dc0db81bf015e0754351868f04fe023403283191a0a080c01182d3059e04944b18233023109fe08580af03ca07e40d0810d19b215ec3ed426d9bca1312104cc810989077e0df824281bf08240ef80df009203f4078826d1a4a051c16d426d94de300c2e6420981be023c02481bf1ce9077e179808d01be023c0248d670989037e04781bd03be069c10480c101be32f4189846905be013471082ef099205d4010832306de0ddc10f809110220f6c13f805715421174486826d04e109fe19b866919d22f543748bdb1b2a0d5c0e4810b081e12a466742098b5e077e04781df01d209fc06081bd0e7a37f437481c9185a0824657837308aa026c278816f099e06c2104c1df01d209fc047801f09f611c46fe81c9052e042c06f820909d20a2c55084e312a6049428b428b825601e461b8e4b01b609ac68888111116273a13fc1df0412023c179808d01ee007c06f865904fe058c1e58b5b16da0cbc6b8427f811e077c179808d003e196406f80eb01ee06f4274873d052e37f427d86e90dde042c09a81c908e230b435581f3093213c4267816312a616841478a848413023c0de84e9066e0bcc275808d03be03cc07e801f01be1b9454281251bfa13ec271855d02c5077e322808e81b30cac06b40a98ba20a42047c2f3015218a404781a101b209fc0ef808d00ca0304682804f002a0c4c6fc820881b3023c4dd80a901b2023c0d08629066e0bcc1048319011a31fc2be810b021a0a3c55342098c52023c4ea802b04122ee2047c08f197a1af2047c629015200ac1458313034e11a42648e2105de0c8c0b98175036e087c04780911c560f6c68a8e60851718a414586bf0d762ee235fc28b0c5202a46fc8015186e3452145c6290152036414546bd8c5202a435e828b85162cd235ec9010151) (q (ReplayFast.packedGroup 6 0x1a4c3278e0f0bee0d3a0b4c1b71a263b2c01780e900ae19c4334840b112a37bc5474145815a118423782eb06420c8c1928363005e15ac0a281e3036a16fc16340398182098420a82ef05da2f8c1908325071a0da40de8599030a1fe42b381a5011205a400880390f3106961a282fd031a3b2c0d282bb0bfa045429681c91b6510560b581bd10b90ff6714838c87d3211c1c6cbd316f50bf65e98b8085772f4c54441898312061402641458bee0fa2062c44305fa1f22052c051006a03140528373057502960de806f0f360aec197866b028a11543cb80a515be064c4fc40a5837a0e340c9811305421e3c0528a38871b28d419fc0b5025d0aee17e82ba818b03140d580c5061e00d4221888d05fb10742088ada85c30c3c17784b302d61e6a0a2c16b05e103160628373018a0144035866b0f8a02b43e3838f071a1dc417087d4818b00d4221806b018a10443e440c596ee289456d405180a200d40a280c4857701bc2984145861a11a417785131a560bf44318669028a0aea17eca3914621344628802e8577218c33786fb173a0e9c152c411054903162348caf006a014406288630cde1bec33482bb16ee14841d382a485772f847408034818b11a424a8a27018a32bc51840c5874e104406286f7054b156c01740c58dbe2f845ea837d067e0e9c2088e8d018a0fec1fe84d509a60a942f987490e1a007c5ed81cb05f9095e20a87c8844706ec017414f862611a40d384cd09062cfc0ba805b085e0784111411d989617f44868091823a09ac15d4051862611a417781a70bd60c4c23482ef1c420c8c0d384cd09062cfc76e81751b56014412b814f01220f6c25b880e87c7009418984b909620f8c7104297887e22a201ac035052e2cc4265894501260f4429485830c022ca22c1ca0d09461ba4674815d18c114a65068013186a2ada265c4cb003216bc58944cb80322c4c18784ca852f00d414b85290b46291c7348bbe8a5737bc77081368a5314ac2d180350a5201a40de879b02c616cc2e38193002633843cb8341057a05a42c187388b8f292c47288e30c0116ce0de8e69147a03f412445b198a203f418d82428a5700d42d182970a5629122d4cc8f00e902ee27180ba8b4700d400c85290b4616bc5c544518b520ca42288c548b4700642d185af861e00943a6897b0d9a0c24182832105da034c06085ec8b470cf44c98b8f132a19040b180fd0c022e0a2b9c33d0a671acc0204529806a14cc14b852915e239a44fe4529867a14a2299c035012e06ac19e808d0a531acc0b144cb80d61f0219acc0d05dd0a5e19a8035099601a400c82971625132e00c868d16250cd62658035003214a419a452b837a362a294c035099632f400c8d2b1456004c62683408a270c34240834b0d220f82265c0350996144c00c85171715144e28984cb0a2f0c341094513806a132c00c8b831456139c43144cb806a132c00c868d1715132e346803500322e0c5c781bd067a109400c899513260d5c3d98469034e07240e782231719130e221871b0f910f4e0ae84ea866b34ac5c542a79c4206a40258e86852f0c343e0409788861c6c28b401b837a13440e78347054203445f4851f1916336c737851302fa273400d82a51a8100d601a895f012d05466958da481eb03d466e83ce812f2e5c5d18097066a2e9204bcba3163e00d45d381511466218c00986690cda19bc5f086650df6025c5bc834302c603f46808136812f26a44d284810696197c1f0830d0d9e00a4149852710e6003c6b785f70b46117426184cb0a661a0404b4151963e00d45d181bd03520c4c5bc84e302c6175c07e80570ce219a4337840b0df60a5c68f4035806a2e8c5d382a7174a2c7c4d489a502a2058c0de80f700ae19c42058528854f00d45d08ba702c62e8c58f81bd065e0a9c51981931ab2082c5bc8add072b0d2c16cc07118f90a9e4d489a50c022c7c0b18ba3037a2b7403582c1041603dc3da818d00ae12cc3348b7917c20a9c1fa82d908e209741ca41518c022b7201ac15100690cd603b816282a32e8c2688b9718a2058a01ac151174a2c7c5d08ba7172e2e8c0b181bb0b9203f419a8a3310c6064c0098d5917ee19c4336866f188e2de40e4840b0cca1bec267834b0a5614b46f7813707a618ac22a836505de0bfc2b98034866b03f40dd8c5100ae133c33886690cde102c37d8def026e11541b282ef05e20c3c1908cc916f10be67398c510cde0c7437d842905f105465d28b970b6205445d181630bae03f440d81530fad054658f8ba302c6175c0a880690fad05462eb80fd103622cc0dd89a5174e1f5c628805702a20c6c18e86690cde16bc5f086fb16f20cd41e745b197462e5c0b185d715ba110c21488b28b5f193c2fe8653061e098421b455186620834025891c86bf15a40ad84fa855b183c45a82ad183e15441af45a797aa3a3a15bc2b70fb1168607e83cc893312642d0861f0c3623022d0c499110a185c44042c790f20b1c43544bb8976202a2a8c60b0c0a08ac2a885a68b071ed414287a68aff1f243ea86170fb111de1e08476815306ec054409f8c52027a2bdc3b90ca913f624a84fc8af31684661417997f205e2299c59b0a65125e1958496876f0edc53d421d8af2087228ac33b0a290fde19783f6841706e4105456f8232254a028c02300a1012e174804a8abb1f8c3d2414f834e) (ReplayFast.packedGroup 6 0x314182409180420f4401a81e30426024410e804902ba0ce43b5824301ee27ca10ec04901260874095c32f1d0e04ac106806b0095087600c82291561024610e81e30122084a10ec21303c606ac00c8049028e0872109c1e3009205741098ab3044628244eb85a70cd1088e559804901ee057402b866917aa044c6ca81ab161d084e21f893d012630ea0f1c223042601240f18ab50453396c262422384460ce4024815d03c61dac505804903c600642d78b10844705740248b1d074e104405c421d830a29aa109c049163a2acc1d3815d082e02e20f1c15d036b0e9c20980b8835b175c2d041a58032012458884230bae0f320c4c6ab0e4a2f5400d418598f219a4455412d83ba11f204bc71307b634b409640518bce1f5a010c035004201440768097030a062404683390a65062600c89970c022e520c2c0350042014404b833900322e14209816986ae1ba467481659cda01020a4c013021f1aec6334087804a021c0084097812e06ac087412b865e3a1c1b5830f05da161c1ac834b0552363a087c0971a56043c0108051006a0ce429989ff1cd22be2087c0971a5600840288097006a1064034810f087e1f2204dc41308422baa04bc021012e16bc28b802100a2026c01a8339008204ac1ab813d8dd233a4736412b947e39a45dc410f978a39a4529409b8042106401a4071800a2d52028c02100e200d419c8051011a10844b5830280a306f40388051004a0c3c0358d8709660b843cd816b181a026c1064071806a00840388050818b245419a409b86420c12038c5af067210641ab86e9037a33a402b80e900e20304657837306da026c1c1816f02d101c619c841906ae1ba40de8ce900ae03a400c812b00e22e244c880c5168222ac545831700f201f461b8d791a22008c408803b059a312c1358276818b006419c83570dd20c0c0de8ce900ae263c4c680e90dce2f5437787250d5600043e0888d02921ecc6ab801b03920a2c5454071837a0ce41ab86e919d2015c0748303000a04ac0608019074e39b4437854112ae2d2418b80791d9601f461b858b06de3444486881104d6333a037c6130c950146010805100de130c6d2802100a201bc2618035018a06f419c841906ae1ba4674805701d21a14181800300e2043c0b3811b93b60a3a038c3a1065e039c4668caf06e611542308bff0e7e33c46b68d8f1401014601a802100e206f419c842b10861ba41218ce900a2051c4b4816680a31104028407180e2008401a85170032031442186e919d236945148e6d142d031619c842a814b0f6c08d40718a4a008401a8071012310fc0284071804200d4038840f06720d5c3748ce9037a015c70f8c6101d2000410980a511c2237c3788079186e382c0138d13189604f42fe81e10121029619c83570dd233a40de80571c3e00140748c61074e39b40798e1d10de059c26788d311aa288c03c834b1c16004401383010526344a038c021006a014620c80690f9100fe2e483368043008401a803f15c201442608ae1035628dc05a80131255014601a803f00d60312027c3211d0d00fe0108bb101da26e401f8601173500fe0108035007e11a402883130d1a1aec0d382ef16fa2f8c1be84111152013c40a4051807e28dc0288b7d1d021b4c6748e8918c1014651b801308d203b44dc830d1c0a0bbc1908323002e14dc54a8c9101b6040476984850562046a01fc03f00a22df435d82810522015c54a866f062e1bec6664051807e009461b8a9501e62254334828100ad00fe5d48a37007e2df41408d58807f2ea451b8193002603b44dc8069002e14dc3cb8a95056a06b426b402180a20294010803f030a00d40b288630cda19940388b8117ca2eb2038c02f03760dcc21f88630cda1994338840b065e19ac22a84f71a6e06942e48be507d601c45d54185814a008401f81851476237446c8600830b01440528021007e00bc0dd832f0026218c334866d17aa1994034818519462eb20c2c43f072a06142508baa830b064c6708797057a0ad4306403f804200d401781bb007e28c42eb80fd00ae19bc37d82c4807f00d40288021007e05de0c980130752218a0b2ca27062a0df40568888811309940b2403f946a2e6443183a70cde1bec152403981fa14aa010c0a50b5e00d402880a5004202b40c28caf006a01440528021015a061401c818902e605dc01f8089002106260de886110be0e3c06087e0807300d40db803916ee14841d3802f017303f405c403980a200d40528021015a061401c837d0f8e14d43184039818206dc01c8b770a420e9c18b8a8901e600bc05ccbf10ab500e6016813106fa00e43fb88a10b020e6443688a90882191c31d80b910f60a14457418585d211bc0c282e9034a0df40c480b11a4106965c08987131618020c4c37d00721fdc4508bf907320a5a0c2c1850446218442f838f0fc2010c3cd4185818205bc22a818917f216ac16a818481731fdc450886d10f602e410e4185805e06141be87f7114221b443d8399050a22a431d88ae831300bc01c818596ee14841d38def0dfa156a0b4c85f0fc20e3c430414596f600e61be87f7115a0e6c4504021814a014401a803900420bbc5f181750b020ff2010c03500a2029401c80c108de118422a804d1b5606240118021015a0fa42ca858117f216ac12e8171045208ac0a2816906d633c421f856b0bb6))) (q (q (ReplayFast.packedGroup 6 0x1cc58e8b210b9e167c13c85e7117d032e09386151162054c40c4073800e183c0398223023e173c2e8825904ca0c3c30780cb16b5099600c8b4084b317442e7860f0446006412c8b4084572ff411542618c1e11041af834908020c1212cc30f0ba2173c5ad84310b3e0926446889b02b208ae0c385ec84470c4c0d3411f800e183c2f387d7000e183c2f38073023e0c3c44e411f8032183c2f384311166049c220815b11060b0c601850280e7047c0398006834f069c2348ea880e7183c2f3802f0ba20b0c441807302b601bc61f88b2823f047c00341ff8aae1c6418e8cb706a105161c181450b3e1ff4453838f115905160a28ba083d706dc0bc889b11621f54022815b10a607ac44041fb8862167c3128c6a83df056c441411f8c1e047c017419d93b22e8a0ccc0730fad02a663682650151049e40d8153116501ce093881a800f07fc0398006818f2e1c19e8425044502ee1698040807f12140ce80c70bd9006e4c7801a800f001c0ff80c101760f440708d250332250400c803f1621066605d80e107a207fc060800703de253400c8b17007f00941a4830f18aa17b401f830501a60e040cc41ef817607fc00383d118061a6c06080190092175c070815d00ae19c4337840b0df6364c0f780250692132401f85c314e907be2e18a6a83db03cc543800305bd053e19e8bd6817707fc60180070176011c69284a903de2ef40dd82488177001c0ff8d251806030400c81ed029e03b40208b85153e272c2f680f1037202ec0c68e3f1775053e00381ff03f6053a0ccc20d064617fc0cc41fb9a4a03042f6818d18060cf406881fb154219020fdc025069213240608575007d053e0ff8007003207b46928c031682053c54541ed800e07b402081ef89ce39b20f6c00703fe349421e8c0303c207b41878425111907b600c8503189a19020f0c1bb0b61053e62680f10c81006e00d8b86829305245ce41219916262c06f400783fe001c039c11901820cc404f834918aa17b4069820c800f07fc0038073005e03c40fd407383fe001c1e8807302420ebc1e8843d18dd048658e802f164601dc59240f58bae0b8c1d58db50d6a1b4c37b80f480e724f407080bb00e62c74362810b16462c3c0ae809080e724f407080730177030401f4073961e1d645368b23005e0574140406f980612da01fc1a90bf6009421e830f0bda1b340148e0d0702312a003c007007e07fc01780f118062a6201fc007138207fc5d881bd00ae19c4355866917aa2714392801b176619bc37d840b005e00fc18784e3007221c45cf403f805e27045d881bd00ae19c4355866917aa2714392801b17662e0400f834309c601cc05d8b9e800f07fc037803f005e001c0788c031529001e5d7812116fa001c0d58b9a800f2ebc0dc80570cd22f545f480070cde1bec5e886710d560d240e780c118062a541d58d39061e31542f680d3031a0bbc0f683650711048621e859d175200bc645867719d226e407681b90af6015c07e8c6f173500fe0ff806f037a00bc01f80f1024213440e7834704ee017c0008e1f18a619c4144879e8243300c54b403f8242053c0de843d00ae19c420586ab0e4a07840e78d3d0a3e00fc0f841e183562e720a7c14f005d061e1f18260829f0d240de80fd0bae015c338866f08161bec6d08c03152e0eac1e7836501820c3c62a82ef01a617b2090c0cd005e04840788d251d5d04860de843d00ae19a45ea81211916348c5ce41218cd22f5433887250d562dfc4c289890035033601780fd037a015c1158b7f003e0d0c05dc0fd00ae19bc37d866917c2314409b831d19ba02e2037c1ff087a0d3406685fb00de02ec0768b9b0d8a15841b08121070d02ee0ff806f029e06f43ac80bb0ce2015c0d584b6817701bc0ff814f037a1d642fd843d019a0d343558025189202ea090c121033210dc17f84e30a4d053e3ac80ab1a4a12da055c1bd069a036429f8b7680df07fc03783c10eb217ec21e80cd069a00bc25b81b9015603b402b86710d5602ee0d484e30176061c0e481e1018e17b40c6835d1c1902ae01781b9078207fc3ac84b700ae19c433786fb0d56175c03781a9004a17ec21e80cd069a138c05d8187039207840a783ab079e0d941878e8718921b3421b840901560964706414f920e031c0f7818d0bd901be1e085fb069a10f42718527030e053c03742818bf610f41a684e30a4e11c4140406f891e154c2af8c9f00de326a140c3ab0bae015c05c86710cd219bc2058be10df60f3c1b2838b05f60bd4003831b150e13d4085845508120bc206cc5fb087a0d0c0488057021619a406c873484ef073c0dc86770cfa30b43558d3d051207c2135c09116fd097602b822b8cd22f54338840b1b42322c5be40d78686035a114c019170d088e1ab86e919d200645c38e6d169107fe314803482932ddc2ce8b98825710e454940918d12015a01ac035004202440ff8abb029204ac5088459164504ae5918019162e024c0954097820a025a0ffc09100420f4401a814903c62c8c20c843f067206ac50883530dd21b9c6748bd51a6603a4508801316462f3c3f3806903fd084e34183a2829302440108b23006a2cb40f184130672084c0a48a10843b1ba467486bb1a65084e6c182cf14e5078e5918019162d01c607c8421067213ac63383cd09da01c2062cc93004a0c3c0d482a70642) (ReplayFast.packedGroup 6 0x3d4267803b0e2a19a437b84f700b20f3c669845500060d9466e82f10da610243428606807f00440f1804d0022006401f404d80922c745918b1f0822012e0ae8062807f069458940118022012c6a8801b861e001c03085470a92006c2f680bf009a1664253803f041a0bbc1908323062217fc606404d861e009462a83090432013a025c011000e01840d4834b0196315428c80298b5e009418780c1009a0d2c26486cd005210f409183810812312c743808702c100e61a48ce6803b03f40dc80570ce219bc20586fb0071006e25684b518aa0c841064011800e00440258d730a92016c65e860f1ae6313400c8283010a006c5a489551682007470d408580322e4c5c281cf07bd006e00c81e1024e2e1c00d800100ae09dc5f4405b809600446b98cbd00b62df40668b7680b7004465e804b1ae600bc141805b17362ebc07e825c80b70a0c01780cd133e266c5ce8c8b00e609dc02b404b8096001c00885391ae631340308019062635cc65e8283028a32f46b9801900b62e545c2813d1be1016e65e8d7300320a0c0f08b89132210c422e83570dd21ecc67481c9115631b402d8a8a809700bc00380110a7235cc65e804b17022df45bb8283084e018e628831d0171016e13783168097004465e802f000e14e41898d730506016c25b80570ce219a4337840b0d862f5437d8bdb0392018c01c804a80b7030460183171d962f8c220805b0721018e5cd80a9173d012e025817f1529004600380cb0022151c0428063000e00442a380190132255c06f409980320cf40dc8099018d018e00380110a8e032c03180858bbe10fc1b988fa80c7001c008854701960524060802f0372018407e80570cd22f545f08121137e2dfc1358343003e2f6c0858d1b05ee07245d28379087a300c203862f0bf22f343f88ced04e101162eb842503fd00ee5ea8be107ea1934238837900c615ba008c00702323134065806100221a9c00c82830076255c12180e9008a140a01dc019050600ec2da8b848077006414181e11322090c07480f1008a2a2a008c00701961a9c01781190506001c06580610022268401d80e90fe6011603e8c3700f2008c688811d047d00ee5bb81191736015c05586691d4a2e5a008c119005e0a0c00380cb01fa015c33886690cde102c5f086fb01b204dc01c8c510bae37bc1b2831d08aa02e41cc8397081e0bc419180070196030418b80450c721dcc3f8803b014e0042022c7750076011431880110b02029c0428be705a204aa06cc11916fa03640ce41459682011c0fa804081770cf41a080ba824f2e1470f801b8cd22f5433887250d56263400d8b84823f06f4039805481c312744bd8e0a8197153408c854a80e719c40c486688097046429c8bb0808724d406f40078c5201cc0258043000e183c111830f0c1e2cd40708c6880e7012c0f18043808606ac003804b00860c3c039860f034e03840658c6917710386187822a819710c419e816880e7010c187804b01da001c30789b900e60cbc1ac8d2b0fde0e847438ba9060e0dac2cf8d8f175e073c43284fd030205ac22840438096001c3078043019632f418380e10c1e00645c884310b3e31ac63481eb11621ecc022815b10a607a444040cb800e010c025860f0446032a070c7d50032167c5c840cb8862183c00c8b8517220cf42cf81eb0d76090a021c04b16fa001c3078073197a2ea4183859f0faa32f45d4860f060e167c44d8043008a1ff4429801f068616745d780cb116210ec0ad8ba3110227640f48e46819726e4076841b07322e8c48188a680e7012c5cd86bb00962e6c003860f0082179c2e982c30331012e03981ab000e038402580730c1e32f418383a102a601242e8860f00322c5421881fb0b3e032c13a88bf187221da070c073000e183c65e830700962c842cf87d500e6001c3078cbd060e012c590859f11360e84197803b0b3e2c3c49e80e10c1e00bc2e888bf18720fbc2f18ccf0b7a00440e480a7040222b4592837d069a2c7a025c073065e049c025811e824f05142e48073000e183c65e830707420cbc08f830f06b20834743841f08c20dac2b485970aea363c2b585c11c1e0d24305872b046a1234184411f823e001c0a285d10b9201cc3078cbd060e00643078c4d024e10c41aa81bd11621ecc21d835f0392073c3048c6d1691012e1ac820d1d0e30a4025414580e606ac08f800700e6313421883570dd230b40de852f09ed049e2cf8b44823f001c7558073000e183c08f87d70742178c2df85bb005e049c3e483e507ba19ac0d9816f04f5049e08f8073000e183c65e83070742103c09385e30b7215fa093c7d7023f001c755800700e6183c65e83070742047c197820d08aa0d64307802f03760b0c354818d0bda052c0ac815707e21c9c24c411f800e01cc65e860f060e047c1d0860f005e0b0c09383ef0bc615642b18c3b087605641ee8144824f07bc459411f800e01cc3078cbd060e00bc161840f07420cbc307811f0bc60ecc2dd85bf0b7212640ab82dd0a0a0fb4116825118460ba41c8411f917e220c1ce81570ffd01ce0938d4d000e183c111812704f201cc08f815380321f542cf8b14824f01cc003860f023e115c1118019024e173c2398b11061e0922093c11f003201cc003860f08ae001c30785e71166049c0ac8423004a0c3c2f6818704c1047e003860f0446)) (q (ReplayFast.packedGroup 6 0x1ec074810b00b5011e695808509d2151400b8013111e390470381b7037e06340e484bd008e08142f7804e810b10fc16b8e50809f1514156403f867a006e00b801306aa223c721876d1c0e1ba43738111037e05ec1268ce917aa058c4b089651a661f9c11e846b0d1603fa005c33d0016006c0378c5719fd00ee13f87e68037002c19e801300de010400d803b081e37d4637403b98ce03c44888cab1a560a1c1468aa703f630ec21f8aac8037004c5da8d15153e005c08a814e8017002c00d840f00de00fc197803a807f026c5da403b86e629f200dc013067a319c074806f0236124a005c00b00de051c313400b80de051c4e58bb51086366c37380b117aa1f3c3d6836f0109002600d8009007600fc08c8a11067a2784212804f06ae00143748ce90df2002a01fc119142202a44f9842d007d02a608c8c0314222834209803e8077002400d8a1300760844508403b8032281c0548a0d06920cc44688093007627841d580f304621ca201dc0190076281a060c0430dce2da2054c0a9009102fe255876306ee16a413840118a8e00d430780108037002400d40ab8392329200dc33d00360122047c03508a61f22038c463001b302c23681c504d205ca004c00d001201c2021cbd5008501c666c8019145e1bd45168077142d013667486851aba3782004c00d0011002e669849f09da36d2004c00900160134038808f015631440df831b09d606d403189fd0a7a11da055c9ff067a02fc6f98001013a180a047ca5114020cf4136404d801601340388c0301fa0cf40ef80fd14a227b41d5827d0a7a294a026c04d00e33364511404d99b229440d68a4880170464511804d140201c4524800b0ef627ba038c0fd067a0b6a026c119144603f402689ef0756023a026cc030232288c07e804d1491010e08980ab0085003e007830a809f0d5c3748ce9101a059c633400981260022005c3490aa900261e0800900ce013c084858d00e2134403b89e3001627d2038c0710676278c4fa865716d101c619d80c1013a01c405f89fe80e30cec06183a51cae1e1c2a18e1b13e2195c501404f80120cec1e080c700ee23544fa8ec500e2373c0b1804f08fd031e00480c700de0102063c33b01820eec06189ff013a02fe21688eb01fa0d5c63386e700022f5405f40c386923b52060c0fd067601bc4ff8319148d02a607e804d894a1422004c04d0782002403b819113c60eac212833b10de00146334009809a134419d8c03020201dc0b18b55108600243738bd500ba017c08581c90e260cac68b404d809a0f0405489ed1a2a10941d588eb0676128c316872918ce1b9c523836500022f541b380bf810a017a054c33101520ccc176836f01820d2415480c281530cc419d83c1032202fc6a2837706de0ba46ff82430dd206dc6748053000a02a416b843d0a8619446bf40a986920cc41e084bf19662d5c28380a9099e36d446440c18782064405fcc99011f1294394404d8202300c19d804d0082023c52340ab87fe0dd2047c41301fa23ac1eb85090afa0d94085815e809b118c6a7810100f235141988c0307820ba460e8543009a07f4055808f16c102ae1938b4b01ca16fc659404d8782150c2278c7308821e1407e80470d5e287a006c04d001902a619884bf045e1364138408583921572027c1c9014d0136049804d010a005c027801305320cec6f98919078210947318e4118ce06dc0c6858d02e214047568c36810b013c00b80130532134419d84250946366c7218e0718ce1ba437786e7016202dc05981d103a603cc616872517aa3a7c02e810b01d207240c684d10262345c686832b08aa13bc75e85d5078a011c71282d71b12058421e863302c6021406d88fc814f157404ec36f06cd026658080da80df070c26e846d18160f1c0fb8d0c809f013c19d806e810b0b9417382470d721d942f8854e80df128c3738bd51ab605b2026c33b002637cc026808d11d21ba43738ce917aa34cc63081b70032004c14c833b0782005c0b6805d0392042c1bd8502809b26ec76b8013067610940874045837e018a006c04519b2003403781311376013404284a30dd2300c67488f9155101360098017067a2294410804d0dce39043b68413074e2f540c781950166163c02e81170d3d02165e08425074e012c5b6406f802e013c0e384a30dd619946c28c5880b725fc0718a84809f0874251404d8026005c19e88a510421ba4373876d1c8633a45ea818f11f20174151809d04bd012e0df80b8808b0f04022804b09461ba467485791a65012e1e0811909461ba467484931a65011619e8cd90f52004c21285a51865010e1d380c8807713744a14029833e35ba013cc370a02009c26b401b81fa252c69940118196111412b40079b42073c38e86ad19a9000e00180071ae606a400d40078006001c0088d510a8d004600380cb00060d2c62a851900c200a2001c003197a010a001c0110092000c02180451ae600ec0f14045963a2c946b980771645010e0088003008a001c2a380190085011600381a30a8d000e0018cbd0006001c35380ca800704640088007000614e41e8804508ae00440f18019007e2c42022cb1d084e2c8c01fc04b0091000e008811903c6000c01dc15d0032012458884230089000e00380cb0232004401f85fb0eb210f40f18049163a2c3c0378a6d003e175c1a1815d0756) (ReplayFast.packedGroup 6 0x6e0e08009061e00940d080811b0d00460628010801f01ac004830f06920094649891501060bba004c33d0032036400d8009078203c2004c0d90012006400d800f037a28a42128063142d006e01d800903ca003c274834b007e0214027832f003610c402d80710069006e00d804f810a00fc01d80d9009e0154212843114861d640c84085807e00ec1a580bb0a7e026a01fc03b069600240f28069001e13a401f8085065e14fc02d82d909c631f40658307076600d43e4813909f618dc2724085807e0024007835703ca01a427480851806023c030800f00120c0c0de83570dd233a402b808501d21b9c5ea800100760d2c27187b300ba0724085888700f235e43898323077a02fa042c009001e06f43748ce900ae03640c8403f86ae1ba4674803b01b2039c01f8085119a01d2042c009001e06f402b80d91c32227c0b3401b803600ea01fc0d90012003c0de83570dd233a402b803f1d8a27ea01fc009001e06f406c84eb00c627d201dc33d007e006406c803b084a03c201dc00903ca00fc00784e9007602e4071803f081e021205cc009001e06f406c804f0692073c05c8057159e109413b8a1a817300240e7800f0cd233a45ea82c919b60e94063403b817200fc20780d9001e13a447888ef0ae210642128a49148200ec19783af06e2177205cc03f081e02ec04d8085810a03a402a4085875e0cbc602405580121904007403f8012003c0de80d906b61ba43738ce9185a2f5402a8057000200fc19e80d9001e00241ad81bd0dd233a402a800510de006451788f100ae039451180b9010a040c520403f81d20c741d284f3078a2fa401f8a4081e3369451440e580120364007830306ae0014374886f19d2288c2628a0081c710c401a8d2b0a8d02ee06c8419086627f204dc0d9084a10cc4fd407185b2032a02dc3e1070a016a015c14d08f5003e00780710056026a038c009017600ae6a78593001f038c004807101b223ac01581e500d234ac03a8a510a8e073c00780350f3a291c30785ef056d003e07183af0692002403880d91a560e840f28069065e23ac015850b039e151c3ce800f0a460cb2071c07101b228fc004816519d21ba403880d9094628fa038c1190012079403840db813a0c8c1dc80be81b300246b580bb802602ea005c34d001502ae2e882c309e607c431184cf015502861da810500f20f6c70582551a52028411f404f884a013a066ce710fb6226410140c782161452042c0f102cd00a6083821311f5002e2fd85390a4d0026005802911a2002450580930032281c042807587420d2c19784e318fa0ecc03a4085801600a400c8a0700d20024505832f07423814042800d14210216014800b0012282c50784e90a8e021401a860f0d390216014800b09d2006450388d10012282c049803b0109030e1df80be8053031c0144075876233c43b1807480b70cbc1f0830d0b360bac4818512805300a4061800b00d2016c0098019019a0cf40068547166a223c01a81b70c1e167c0bc87d48053002c19e80c3003200a406680d91b8a2c5a06cc3a10126244c4a687a900762aea066cd2b08ca2c5a061c0c70185032618685130b89031e19e876b0d622082061c00b0012016c59680a988ca003202dc33d005305743b5400b8012002c0148da500b5026e00c8a2c80b70064514402999b2024c005800900b600a203dc0eb0e85016e03d889f00b6026c6aa8a5113fe27b45238dff01d6161204dc89f067a244c52889ff13da315c3a18dfe80f7016c6928147067a355452889ed148e010408a8dff01e215f202dc07b00ce227c04284e9067a34ac1b98129114a1ba4674805b04fe10642be8ebb0f1e1e340e080e90392151431f844d036102161a483af067a32bc22a8e0f099e22943748c2d007e13c40748105037e15f44f1810d13e901ee45286e9185a0704083814706e60cbc24b83f3007e133c1d1405b93d222ac0b1402999b200a40378a3e809f106451e402994822384027806713f6070450d8ec5037e089429d85b708aa367c2808028809f0cec47081c1004e286c0df86f10485002e66c800a808f0cbc16c401b865e1cb2005c0090016006c0238013186a1222023cbcb0032011c0378b84808f00643b581bf1681006e004800b009e024c02383af065e0d2448987a907423494493801a808f013c023806f1775011e00b833d00de37fc3d486e715d62f543d6805d0392011a027c093009e34ac02d806700f6362c0db81bf0109003e1d7832f06920fdc1e1837f001e0eda042c32f0692339c1d78ca9013a25fc34b407b8692005c19e84e9002637fc7318e431c0e1b9c0db818d03922f54101820700ba1514085863518f5016e1d083af069210ec62d84e90075013e027833d0026223c0df8b5e809f013c0098dff1cc604440df8ac4809f005c19e8dff1c0e1b9c0e48bd500ba011e08583491a2e1f6c1958c5d0aba0dfc28e840d087a0aca01dc43b075e0cbc1a483f719ce0f0c10783eb06fe178c20284030bfe050c27f87f0803702741e1400b8012002c6d28019067a01bc00d8b8480170024049803b001500fe1978373195e389c1f9403b807e0cf401d816300263b8a01dc33d0126011c0278dff0dce2f543f38ddf0075011e19e8093008e0cf4027c0170026223c1aa8e07037e1ba437381c912fe33a45ea83a10aba34cc3f3823d0aca)))) (q (q (ReplayFast.packedGroup 6 0x59c02d8027000900fe0098156800b134405c83ab005e0a640ce80050d6d00a601f8029023900fe011803f09a207040148041022a004c01781bf030a31846dd80bf0cda11546758c3680530e841978373028e041c0e08df500520fcc21f8a19074500fe1a38d2502c20104027809d0aba00bc0e481bf0489008e03287e50086068428581c10b2207640cd401f937601bc00f82f303ca024c1a38023062a00fc0a4808509a2004c61e811b032a13e40c8403f868e396436b86db0e0619fc01f805d015a051409e8d7706fa0c7c1d384110a1e0fea02ec2f3062a017461e811c80bb396436d867f0db21c9423a801f068e13445868511033204541fc805c83330bcc00f8c0708aa09cc07ac1bf005d00fe01f80ad028a004c0ca80cf9806031a056ce590da630b40ce802e807f396436d867f08ea0bcc00f83471b4a300c08e8041017e2c344ad80cf00b9008e00f834701ea008c0a4808309a232fc27c811a80470bcc2858e5908ea1b4c6168cbf1a0a008c0568491005e00fc07e819d027a0df463188130202031a01fc065023a05840df8673007d03d600f8347033205242688cbf1806046c07180f5005d06660d080651cb21b4c6168cbf180600bc0cc819d02c602f20cec4d1037e338a0ccc1a102c202f207ac49b01e900e604e8349007212ac654827082b31f5430a87d682af0a64017411f82ae0564095811f023906561718347075603cc406895b0cd22f5435a850d02d906460718c030105063e2eb8233006101660df80588313044c06040cd8896396204bc3b5012d02f60e08cc5019a07640eb80bc819b07040664001800212da0c3c0010a410606000823a82f3000446b4173800223620b7c001136d05ae0008bae82d300044d74167800223720b2c0011211058e00089b882c300044d0402f800200ba0afc001134d056e00089a282b300044cf41578002266a0aac00115c5054e00089bc829f00044d9414d800226fa0a5c001123d05260008ba8828b000451b414380022df209ec001174504e60008bb0826f0004570413580022c8a098c001164904ae0008b1c824f000449d4123800224da090c001127904760008b9a823700045cc411780022e7a08ac001172d04460008adc821f0004519410380022e9207fc001147103c60008b9c81d300045d940e780022c7a072c0011565038e0008a9281bf000457240d980022b6a063c001152903160008a968183000454840bf80022a3a05dc001153102e600089e4815f0004544409b800229b2046c001164102160008a34810700045d0407f80022b7a03dc001175901de00089aa80e300045bf405f80022de202dc001144d01560008b7a809f00045bb404980022c3a021c001131501060008a30804b000451d401b800227e200cc0011411004600088da801f02c400a4009998a08fa000c00900320044001800f00d60094259818d0036000408c820b0081009600080090022000c0078119003206ac00d8239067a188200dc00900320094187800f0022000c0008119157601ac6c381ab165a03e403f401980120044001808d0002003c08c80190ae62c5a000c0090022000c03580490966063400d833d0866010c0de830306ae000437486ef0dce33a43558bd500ae07cc09a805c8087006c19e80110085012619e801b00aa10cc024804e80ab00441e9404f80322d0461884c48093006c2198019067a0044007832f00860c0c1ab80010dd2196467484c51c32058c6b88a78808705744d88048803700240088003011a00940ae833d03560d543748ce90bd2015a00ac10d1d05004666c800f801e3554004801b00060054008808d00322c645a48c4d0d65006e0048d030036005400c8009001e06ac0468b9304122d2200dc00f197e002200ac019002a355400740158676002400a80030022023400d8533162d006e00a801100360024001808d0866057439f401b8a5e003a00ac009002200540468cbf001d0056008833b001e0054219835b008203dc15c857c802b0044004833b001e32bc22a8dff1db206dc0df895700f6006a008c0090356003e0078011002a08a201fc1a10cea070422a82030392088200ac011001e002400a800300322d0401f8d03170900fe0048003037e178200ac00f00220024046801913222d0400a80df1709005674e84c48023004431480088023003c00c8011172600642128045169100460078011011a0024001803f003210944cb833b001201941ec81a106ae1ba43738ce917aa341400a867300be01040e480fd0d0e080a01fc42509a200640078011011a00240018e370dd230b401f81b7008619d422a84ef0bae255c00d40439c6e1b9c3748ce91b020014406403f80121d2c39f40118022003c00c803f16322e4c19e8155169100fe00c8011085a003c01f8b1706b61ba43738ce917aa2fa40008de0807f004419d83d28023004400780191726003c00c833d04da2d22008c00f0022006401f80c1171500fe19d842d1c6e1b9c021826d02c50046007833b085a0d5c3738bd5003200243bd80f909d615f46f981b70216000402f81c9034205c468b83290656317400d807700222a3200dc1a102e229e4008c21f015d003e00d803f0012003c0358550801f00fc00d8011007e003a00dc01b007f0024187802517ba000a008c06b0022002201dc1c103420094040400f801e) (q (ReplayFast.packedGroup 6 0xa40038009003e001406280f100ba03fa003c011000e002400f8331000a0314078804d001e146c038830f041a0d240698e448023002400f8007000a0dcc0d580c500e204340758d95002219ec465869901d204fc017405d816a10a4077401f803e0024014800501fe16b4078401f800e002402e8005029a054c00f809e80bb00a40038009009b001408180f101161bfc0388365123900a66aa8006803f0cc422f4011800a040c51281ab00e1002608c80078022001400380f102d600240174007800a00440b58007005e06ec01482bd03ca01ac07b80570cde1a6402680c505560434125801f03b604ec03880ff010e1e2a026c3b5020a01e41ed825a805300bc002801102d600a400480f080530014008816b000e00bc0dd82c103ca01ac07b80570efe19bc34c8105018a043409d83730f61007e01681e50f1208dc0264011800e00bc1608029003e00440338007005200bc0dc801f05f20046017804101ee0042014c01f00521634017800703ca01ac08481b900ba1ddc08680bf05f2031a014c00703ca01ac01782c1037201b421480fb013a39cc33782410d3204f40a083bb0162324c014814280db001c01781b903ca01ac00f811d0bea03dc02b866917c219c435582c103ca33540f981c9031a12cc271804f014a3a8c2b7406780ce051202ec1e5005e163415582c10efd007e1e0805d065e008c263801e80a7079406587d50f8a06f42cf839b025e021200fc00703ca01b400f841d021e014c09e40238046369202ec32f098e06ac1b983c1012e001c0f2806b003e107409e80c100be06f4125402180fa0a7200fc129003e001c002878d088e183c010860f003e04a43c686430c7e192431987910f261e243ca856d05820afc3f44053837a0cfa026c0b50ed101160a680888087173c2cf8158807b174c09c403b864a138426f827105e100e62708486802b137c647837903a90046009829b00a5003e002800f0189001e002800702d6336409a4007800e004403580390136005409581ab0092057412540158852146c00a80490162324a01cc005026201e43a68049144a039c1a683bb02ba00a465a812a805303e41e0834d1ce60244334810b17c22f1c3268d270891004666c8010802b04340268695002900460d080050022031400780f1035600bc03881bf0495003e08680050852146c02680710d2a003c2f64011800a00bc00480f1187a0dcc61b803d1a5100262148044800f024c00280070262006409085ad025601d46d24007800a001c009802902c616b43aa811d0cc60dcc6d28ce90142014c07580c6800f336407f4005800e004400280091aaa0362004c007002200e400480050036039406c806b00e500460038039001200142858011038a2664605877d0036052c03582af0976331440880810b9500460028043000f001c01c80110c5235540204011801200e4314805c800f00ec004800500d600e4008800700e6047406885f5031a046c259859d009d01ce2858cbd195e06ac2a3845509160a843e8814308ea0522003c00900720044002806b0a160f042fa8547000e03e40848786800f01e43a6802f000e050c2ce8148803f04340c44011828a05e400881bd00e6007c7398040807700ec01c8009000a142c00c806b0aa2027a01dc0090072001401d850b003204ac03581ab197a32bc2a3818109161f4201dc4290012027409a40398072002400280e5000a0d1c01d407788da136a01cc039002600241a380b504c637740e7810b021a0a3c04d4039801200141a3803901ca00ee0e78239048900e60048347016a16b413181cf02550026037803b001200e40a2403b807626ec04a80b5002600141a380770eaa098c4958ddd0cc207240868be116e602640b280c1014e02ba04cc095016a0d1c01d8013196101de009834700ee05a46ee81970216014c14783ca807701bc04a803b012a00a605a802880cf02d4214884e807716b408e4029805200ba01cc4d10012001403381c1137600ec01c803f008100e60e0816703ca024c1978023005e02e401c8185021d00ee042850b03ce016a004c9bb038207940fc81a1012a142c037803b194202a40a4814302c6033404c80c7039201f4280818b001100ee0d0803b0bd902a633a8455012a02b405480f7005d02b6338840b01ea34da054c0f500ad029602781150226024204ec045005d02666b18e58812b001404a806f026d025600280950026134404c815701b10266657845501ea36ea04ac0050036001404a80d900de010e0218136812b00140378137197a06ac657807f005e11f422a81bf04cd00e624b8038811306840e08095017900860f280208047051c44f400d82020292002c005000601a401184650006142c00640238006008c02e83470112073c14182448113004c0ab813480bb142c05481450087134401fcc51005d008e0118465007e004c0018151023d00fe001804108ca007a011c0030a16008c0068013068e142c2a3811f1a4a0dcc01a860f060e1f543e2859f073602340e78262805306fc09740238006142c020800d003f00640a2852f054100164dd806f003e07940498347004600a400281450026005c0b181c1005e03f45eb80530066042c334818d17aa05c4686816d0b1211840e48099036206bc06384cf011100160f28093068e00fc0024027874e104402540058382) (ReplayFast.packedGroup 5 0x300c003400d8012001c0068cd90006006418a885b0082007600e802e8023216c004400d8012001c66c80030032059c0b981bd10b6010460180b9024a015c33786fb12de0094006810b01b61cd2006c019037a07b418d803e801300240068007027a053c0b783450026004424a801f02860df474083e703ba1b4c36b86db016202dc06386f90dc61c0c333867f028e33cc6bb87e70f9e04740bd8365074e104423583c9073e0fec397856d0c22093a00fc0c90023002400681490026336409a81931a92198c674828318c1002600681450012001a006ccd9001a004424a801f0066001402f80e702be056c1a181bd10c604bc12286710cd202dc05981cd0396102c5f0822707ea1c3c23c401f803e336400680110042218c3348bd517c23a0411e8007015e00bc0a38187009e0e9c0254021892a0d140248123024e008200fccd9002200340038003005e007c0138040803f05cc00f401980060062008ccd90052039c01a802d002100d666c80290067001c001810e8053003466c8029000e000c03483150066218c0bb86691bda0152019c21500b500a60068cd9000e000c0248069062a0df40ee87bb01362f8c05187ce801b03240038cd9000600340738011810605dc087400d8022001c66c800300d2032c01a802901260034019402999b2004406580350836001c0018069068a0d2c0de808f0f920cbc014824503921edc68c82cb01aa014a014c32f010a167c0144033819604ac34e808c802333640088032801b001c00181210032005c009800d0a6e026a019c00700060d2c019803702ee011c08d4037808e0102019c60f006a018400381210c0204aa006c0e1001a0c8c1de80c2805334643ea40219d021b4c36d8ce90cce19fc727401f800e016c0b3810f195e051c233845b017233c41d6840f18dd006e2e7842707a9002666c8002800f0014003800902a900565f08cc90c9a0cac00a40098232007c010802919b2001c00d813701ca218c33786fb0cda199433886c30472004c00b800901b2052c14f8469005e03f42eb818f006600dc0c680dd186e05d410d821f052a35bc0f48c4d048900a600380210036005c08c813700fe336407288630326357a010ccd900d617d4003800901b2336408c813701ca138c11c801f005e008407e801d00c617ec02b830f081e19a406b847c804304dc06c802f0bae01fc06f844904f2179c2138132802310441d38010803f001c00480d902220e9c2088119026e0046025802e8013001c0028155065e131c0038009006e046409b8111001f0614017400980460cbc0038009098e0442004c007001200dc0d5812c80130cbc6b88020800f))) (q (q (ReplayFast.packedGroup 4 0x58c004834d000e004408e800d028a14f4684813902860b8c1a18c03018e0eac017817f0dee2f8435a83f5099e11c40c1819a801b001c00b80131806031c406866d0cde199437d803104661724017821700790006004800d005a216c00c80170026000400f801d002a06f443186710cd219b4337840b17c2199437d8021005202bc05d83431a02006a010c8630cde1bec33686650cd22f8400980170a72008401480ae8043001c21e88b8802b0d34049812101360124010880d0a7219a401c8014803b005c1a6812b009e06f443183430ce219a4097840b0d561c045f084e305ee38b4257839308e2045c055802e80030024006802d000e216c00c80130902300c0128001003a008604d802107a1000624082f3000601a424a812b022e06f4431867108161aac361802f0bce174416187d309ee07cc0be802b0aee000414a402589c6002a00cc0070006006402081bd003a016c60180b9024a015c334866f17aa1bec5ed896f039210d4012401d861a0072016c9bb0019005600a8cc908ce00ea006c009001a00b466c8069002200cc0658035023601ec2e78050806b032c0bb812b00860f42019c013002e001c3ac8035011a046c071803310c500d6009801702ee04ac04d880d006719b433786650df600a60c7802e804303cc2e78252803f) (ReplayFast.packedGroup 2 0x464004800700020054008811d001a000c0a280170026300c06383ab01e62034334866d0cde2f8433286fb0016050c1a182f71a0225d4018400b901a19bc37d80ed02c6120432f800b027205fc0174015800200240038149001a000c09a81450326005c0098c590cc633a4008811d101a033a006c00101da)) (q (ReplayFast.packedGroup 1 0x24078802f01fa0164336866f0cca1bec0c780c51806009c0814009800a000400380231a4a03140078102800700040028007000601940a980448003) (ReplayFast.packedGroup 0 0x2000c03b806f00070014000800301fe004c00b816b000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24483 : (runProg 6 (evenMask 217) (s24483,get4 s24483 0) p24483).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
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
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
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
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4267 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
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
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 45] [58] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 46] [58] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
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
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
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
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h6 h7 h8 h36 h38 h44 h56 h71 h74 h82 h85 h94 h98 h104 h108
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u70 := (R u6 Z247 6)
  have u10 := (R u74 Z459 74)
  have u81 := (R u85 (R u82 (R u65 Z862 65) 82) 85)
  have u18 := (R u82 Z883 82)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s24483 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5075,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1247,Z6791,Z1247,Z1247⟩,Z2414,Z3251⟩,⟨⟨(R u74 Z488 74),(R Z5747 u56 56),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1510,(R Z7349 u94 94),Z1510,Z1510⟩,Z2626,Z3437⟩,⟨⟨(R u74 Z698 74),(R Z6252 u94 94),(R u74 Z698 74),(R u74 Z698 74)⟩,⟨Z1801,(R (R Z7635 u94 94) u104 104),Z1801,Z1801⟩,Z2801,Z3750⟩,⟨⟨(R u91 Z967 91),(R Z6530 u94 94),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z2214,(R Z7775 u104 104),Z2214,Z2214⟩,(R u121 Z2976 121),(R (R Z4758 u8 8) u36 36)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5273 u36 36) u56 56),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u27 Z1363 27),(R Z6836 u94 94),(R u27 Z1363 27),(R u27 Z1363 27)⟩,Z2444,(R Z3285 u56 56)⟩,⟨⟨(R u91 Z544 91),(R Z5792 u56 56),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1566 27),Z7386,(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R Z2669 u56 56),Z3540⟩,⟨⟨Z757,Z6328,Z757,Z757⟩,⟨(R u101 Z1889 101),(R Z7663 u104 104),(R u101 Z1889 101),(R u101 Z1889 101)⟩,Z2842,Z3820⟩,⟨⟨(R u82 Z1027 82),(R Z6608 u104 104),(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨(R u44 (R Z2247 u36 36) 44),(R Z7808 u104 104),(R u44 (R Z2247 u36 36) 44),(R u44 (R Z2247 u36 36) 44)⟩,Z3074,(R (R Z4828 u8 8) u36 36)⟩⟩,⟨⟨⟨Z184,Z5372,Z184,Z184⟩,⟨(R u27 Z1395 27),Z6872,(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R (R Z2482 u104 104) u108 108),Z3305⟩,⟨⟨(R u74 Z602 74),(R Z5870 u56 56),(R u74 Z602 74),(R u74 Z602 74)⟩,⟨Z1620,(R Z7435 u94 94),Z1620,Z1620⟩,Z2693,Z3596⟩,⟨⟨(R Z803 u8 8),Z6472,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u37 Z1970 37),(R Z7699 u94 94),(R u37 Z1970 37),(R u37 Z1970 37)⟩,Z2898,Z3879⟩,⟨⟨(R u85 (R u82 Z1122 82) 85),(R Z6625 u104 104),(R u85 (R u82 Z1122 82) 85),(R u85 (R u82 Z1122 82) 85)⟩,⟨Z2329,Z7844,Z2329,Z2329⟩,(R u121 Z3142 121),(R (R (R Z4864 u8 8) u36 36) u56 56)⟩⟩,⟨⟨⟨(R (R u7 (R Z324 u5 5) 7) u8 8),(R Z5484 u56 56),(R (R u7 (R Z324 u5 5) 7) u8 8),(R (R u7 (R Z324 u5 5) 7) u8 8)⟩,⟨(R u91 Z1429 91),Z7302,(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R u98 (R u82 Z2577 82) 98),Z3351⟩,⟨⟨(R Z665 u69 69),Z6008,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R Z1658 u94 94),(R Z7465 u104 104),(R Z1658 u94 94),(R Z1658 u94 94)⟩,(R u101 Z2740 101),Z3665⟩,⟨⟨Z826,(R Z6509 u94 94),Z826,Z826⟩,⟨(R u121 Z2106 121),(R Z7722 u94 94),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z2940 121),Z4307⟩,⟨⟨(R u85 Z1189 85),Z6767,(R u85 Z1189 85),(R u85 Z1189 85)⟩,Z2369,Z3201,(R Z4962 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z5086,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1253,(R Z6821 u104 104),Z1253,Z1253⟩,Z2432,Z3260⟩,⟨⟨(R u74 Z495 74),(R (R Z5764 u36 36) u56 56),(R u74 Z495 74),(R u74 Z495 74)⟩,⟨Z1516,(R Z7362 u104 104),Z1516,Z1516⟩,Z2639,Z3449⟩,⟨⟨(R (R Z721 u70 70) u94 94),(R Z6264 u104 104),(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨(R Z1815 u97 97),(R Z7640 u94 94),(R Z1815 u97 97),(R Z1815 u97 97)⟩,Z2805,Z3776⟩,⟨⟨(R u91 Z982 91),(R Z6571 u104 104),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R Z2221 u108 108),Z7786,(R Z2221 u108 108),(R Z2221 u108 108)⟩,(R u121 Z2981 121),(R Z4773 u8 8)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5349,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u91 Z1378 91),Z6850,(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R u44 Z2448 44),Z3292⟩,⟨⟨(R u91 Z555 91),(R Z5819 u56 56),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1584 91),Z7393,(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2677,Z3546⟩,⟨⟨(R Z772 u71 71),Z6341,(R Z772 u71 71),(R Z772 u71 71)⟩,⟨(R u101 Z1896 101),Z7673,(R u101 Z1896 101),(R u101 Z1896 101)⟩,Z2854,Z3835⟩,⟨⟨Z1032,(R Z6612 u104 104),Z1032,Z1032⟩,⟨(R u37 Z2284 37),(R Z7812 u104 104),(R u37 Z2284 37),(R u37 Z2284 37)⟩,(R Z3101 u108 108),(R Z4835 u8 8)⟩⟩,⟨⟨⟨(R Z189 u66 66),(R Z5379 u36 36),(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R u27 Z1400 27),Z6876,(R u27 Z1400 27),(R u27 Z1400 27)⟩,(R (R Z2487 u104 104) u108 108),Z3310⟩,⟨⟨(R Z616 u108 108),Z5968,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1629,(R Z7440 u94 94),Z1629,Z1629⟩,Z2697,Z3615⟩,⟨⟨Z812,Z6480,Z812,Z812⟩,⟨(R u101 Z1995 101),(R Z7703 u94 94),(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R Z2909 u104 104),Z3883⟩,⟨⟨Z1148,Z6662,Z1148,Z1148⟩,(R Z2350 u38 38),Z3158,(R (R Z4885 u8 8) u56 56)⟩⟩,⟨⟨⟨(R (R (R Z402 u70 70) u71 71) u104 104),Z5601,(R (R (R Z402 u70 70) u71 71) u104 104),(R (R (R Z402 u70 70) u71 71) u104 104)⟩,⟨Z1470,(R Z7332 u94 94),Z1470,Z1470⟩,(R u98 (R u82 Z2583 82) 98),Z3372⟩,⟨⟨Z671,Z6018,Z671,Z671⟩,⟨(R u98 Z1752 98),Z7475,(R u98 Z1752 98),(R u98 Z1752 98)⟩,Z2753,Z3690⟩,⟨⟨(R u82 Z920 82),(R Z6513 u94 94),(R u82 Z920 82),(R u82 Z920 82)⟩,⟨(R u44 Z2129 44),(R Z7726 u94 94),(R u44 Z2129 44),(R u44 Z2129 44)⟩,(R u121 Z2944 121),(R Z4734 u8 8)⟩,⟨⟨Z1206,Z6774,Z1206,Z1206⟩,Z2375,(R Z3209 u94 94),(R Z5013 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81) u97 97),Z5158,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81) u97 97)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z6826,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,(R u44 Z2436 44),Z3265⟩,⟨⟨(R u74 Z504 74),(R Z5774 u36 36),(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1524,(R Z7372 u104 104),Z1524,Z1524⟩,Z2645,Z3467⟩,⟨⟨(R u7 Z732 7),Z6284,(R u7 Z732 7),(R u7 Z732 7)⟩,⟨Z1854,Z7654,Z1854,Z1854⟩,(R Z2827 u56 56),Z3793⟩,⟨⟨Z1007,Z6580,Z1007,Z1007⟩,⟨(R u44 Z2229 44),Z7791,(R u44 Z2229 44),(R u44 Z2229 44)⟩,(R u57 (R u27 Z3014 27) 57),(R Z4781 u8 8)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z5356,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u91 Z1384 91),(R Z6857 u104 104),(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R u44 Z2452 44),Z3297⟩,⟨⟨Z565,(R Z5847 u56 56),Z565,Z565⟩,⟨(R u91 Z1591 91),Z7425,(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2682,Z3569⟩,⟨⟨Z777,(R Z6452 u94 94),Z777,Z777⟩,⟨(R u101 (R u98 Z1937 98) 101),Z7679,(R u101 (R u98 Z1937 98) 101),(R u101 (R u98 Z1937 98) 101)⟩,Z2858,Z3859⟩,⟨⟨(R u85 (R (R Z1091 u69 69) u81 81) 85),(R Z6616 u104 104),(R u85 (R (R Z1091 u69 69) u81 81) 85),(R u85 (R (R Z1091 u69 69) u81 81) 85)⟩,⟨(R u101 Z2307 101),(R Z7816 u104 104),(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u57 Z3110 57),(R Z4850 u8 8)⟩⟩,⟨⟨⟨(R u6 Z264 6),(R Z5408 u56 56),(R u6 Z264 6),(R u6 Z264 6)⟩,⟨(R u91 Z1421 91),Z6881,(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R u121 Z2525 121),Z3315⟩,⟨⟨Z628,Z5984,Z628,Z628⟩,⟨Z1642,(R Z7453 u104 104),Z1642,Z1642⟩,(R u37 Z2703 37),Z3642⟩,⟨⟨Z817,Z6486,Z817,Z817⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R Z7708 u94 94) u104 104),(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,(R u121 Z2931 121),Z4123⟩,⟨⟨(R u7 Z1167 7),Z6678,(R u7 Z1167 7),(R u7 Z1167 7)⟩,(R Z2355 u38 38),Z3173,(R (R Z4894 u8 8) u56 56)⟩⟩,⟨⟨⟨Z406,Z5656,Z406,Z406⟩,⟨(R Z1496 u94 94),Z7338,(R Z1496 u94 94),(R Z1496 u94 94)⟩,Z2594,Z3378⟩,⟨⟨(R u6 Z679 6),Z6024,(R u6 Z679 6),(R u6 Z679 6)⟩,⟨(R u98 (R (R Z1763 u66 66) u97 97) 98),Z7479,(R u98 (R (R Z1763 u66 66) u97 97) 98),(R u98 (R (R Z1763 u66 66) u97 97) 98)⟩,(R (R Z2776 u38 38) u56 56),Z3696⟩,⟨⟨(R u82 (R (R Z930 u66 66) u81 81) 82),(R Z6520 u94 94),(R u82 (R (R Z930 u66 66) u81 81) 82),(R u82 (R (R Z930 u66 66) u81 81) 82)⟩,⟨(R u98 Z2160 98),(R Z7730 u94 94),(R u98 Z2160 98),(R u98 Z2160 98)⟩,(R u57 Z2951 57),(R (R Z4747 u8 8) u56 56)⟩,⟨⟨(R (R Z1225 u8 8) u56 56),Z6778,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,Z2379,Z3225,Z5022⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),(R Z5187 u56 56),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z6831 u94 94) u104 104),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,(R u44 Z2440 44),Z3271⟩,⟨⟨(R u74 (R Z510 u66 66) 74),(R Z5780 u36 36),(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨(R u27 Z1558 27),(R Z7376 u104 104),(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2651,Z3472⟩,⟨⟨Z747,(R Z6308 u94 94),Z747,Z747⟩,⟨(R u37 Z1879 37),Z7658,(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z2837,Z3814⟩,⟨⟨(R u82 Z1018 82),Z6593,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R u44 Z2236 44),(R Z7804 u104 104),(R u44 Z2236 44),(R u44 Z2236 44)⟩,(R u121 (R u91 Z3040 91) 121),(R (R Z4803 u8 8) u36 36)⟩⟩,⟨⟨⟨Z173,Z5364,Z173,Z173⟩,⟨(R u91 Z1389 91),(R Z6861 u104 104),(R u91 Z1389 91),(R u91 Z1389 91)⟩,Z2464,Z3301⟩,⟨⟨(R Z586 u10 10),(R Z5853 u56 56),(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R u91 Z1598 91),Z7430,(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2688,Z3579⟩,⟨⟨Z793,(R Z6462 u104 104),Z793,Z793⟩,⟨(R u37 Z1960 37),Z7685,(R u37 Z1960 37),(R u37 Z1960 37)⟩,Z2890,Z3868⟩,⟨⟨(R u6 Z1109 6),(R Z6620 u104 104),(R u6 Z1109 6),(R u6 Z1109 6)⟩,⟨(R u101 Z2316 101),Z7837,(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u121 Z3132 121),(R (R Z4859 u8 8) u36 36)⟩⟩,⟨⟨⟨(R (R u6 (R Z272 u5 5) 6) u38 38),Z5417,(R (R u6 (R Z272 u5 5) 6) u38 38),(R (R u6 (R Z272 u5 5) 6) u38 38)⟩,⟨(R u91 Z1425 91),(R Z7296 u94 94),(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R (R Z2565 u18 18) u34 34),Z3326⟩,⟨⟨(R Z643 u5 5),(R Z5998 u104 104),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R Z1653 u94 94),Z7459,(R Z1653 u94 94),(R Z1653 u94 94)⟩,(R u101 Z2732 101),Z3649⟩,⟨⟨Z821,(R (R Z6501 u94 94) u104 104),Z821,Z821⟩,⟨(R (R (R Z2036 u8 8) u36 36) u56 56),(R Z7718 u94 94),(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56)⟩,(R u121 Z2935 121),(R Z4239 u56 56)⟩,⟨⟨(R u85 Z1176 85),Z6701,(R u85 Z1176 85),(R u85 Z1176 85)⟩,Z2365,Z3181,(R (R Z4900 u8 8) u56 56)⟩⟩,⟨⟨⟨(R u74 (R u65 Z437 65) 74),(R (R Z5713 u36 36) u56 56),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1505,(R Z7344 u94 94),Z1505,Z1505⟩,Z2616,Z3385⟩,⟨⟨(R u6 Z686 6),Z6246,(R u6 Z686 6),(R u6 Z686 6)⟩,⟨(R Z1788 u36 36),Z7483,(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2784,Z3743⟩,⟨⟨(R u82 (R Z935 u66 66) 82),(R Z6524 u94 94),(R u82 (R Z935 u66 66) 82),(R u82 (R Z935 u66 66) 82)⟩,⟨Z2170,(R Z7771 u104 104),Z2170,Z2170⟩,(R u57 Z2956 57),(R Z4753 u8 8)⟩,⟨⟨Z1238,(R Z6785 u104 104),Z1238,Z1238⟩,Z2398,Z3240,Z5033⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5076,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1248,Z6792,Z1248,Z1248⟩,Z2429,Z3257⟩,⟨⟨(R u74 Z489 74),(R Z5748 u56 56),(R u74 Z489 74),(R u74 Z489 74)⟩,⟨Z1512,(R Z7350 u94 94),Z1512,Z1512⟩,Z2627,Z3441⟩,⟨⟨Z701,Z6258,Z701,Z701⟩,⟨(R Z1812 u97 97),(R Z7637 u94 94),(R Z1812 u97 97),(R Z1812 u97 97)⟩,Z2802,Z3754⟩,⟨⟨(R u91 Z970 91),(R Z6532 u94 94),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R Z2217 u108 108),Z7782,(R Z2217 u108 108),(R Z2217 u108 108)⟩,(R u121 Z2978 121),(R Z4759 u8 8)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5340,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u27 Z1365 27),(R Z6837 u94 94),(R u27 Z1365 27),(R u27 Z1365 27)⟩,Z2445,(R Z3288 u56 56)⟩,⟨⟨(R u91 Z548 91),Z5793,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1570 27),Z7387,(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R (R Z2670 u36 36) u56 56),Z3542⟩,⟨⟨Z760,Z6333,Z760,Z760⟩,⟨(R u101 Z1891 101),(R Z7664 u104 104),(R u101 Z1891 101),(R u101 Z1891 101)⟩,Z2845,Z3823⟩,⟨⟨(R u82 Z1028 82),(R Z6609 u104 104),(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨(R u44 (R Z2248 u36 36) 44),(R Z7809 u104 104),(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,Z3096,(R Z4830 u8 8)⟩⟩,⟨⟨⟨Z185,(R Z5376 u36 36),Z185,Z185⟩,⟨(R u27 Z1397 27),Z6873,(R u27 Z1397 27),(R u27 Z1397 27)⟩,(R (R Z2483 u104 104) u108 108),Z3307⟩,⟨⟨(R u74 Z603 74),(R Z5871 u56 56),(R u74 Z603 74),(R u74 Z603 74)⟩,⟨Z1621,(R (R Z7436 u94 94) u104 104),Z1621,Z1621⟩,Z2694,Z3603⟩,⟨⟨Z804,Z6474,Z804,Z804⟩,⟨(R u37 (R u7 Z1971 7) 37),(R Z7700 u94 94),(R u37 (R u7 Z1971 7) 37),(R u37 (R u7 Z1971 7) 37)⟩,Z2900,Z3880⟩,⟨⟨(R u85 Z1125 85),(R Z6626 u104 104),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨Z2333,Z7846,Z2333,Z2333⟩,(R u121 Z3144 121),(R (R Z4865 u8 8) u36 36)⟩⟩,⟨⟨⟨(R u7 (R Z326 u5 5) 7),(R Z5503 u56 56),(R u7 (R Z326 u5 5) 7),(R u7 (R Z326 u5 5) 7)⟩,⟨(R u91 Z1430 91),Z7303,(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R u98 Z2579 98),Z3352⟩,⟨⟨(R Z666 u69 69),Z6010,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z7466 u104 104),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R u101 (R u85 Z2742 85) 101),Z3668⟩,⟨⟨Z827,(R Z6510 u94 94),Z827,Z827⟩,⟨(R Z2112 u97 97),(R Z7723 u94 94),(R Z2112 u97 97),(R Z2112 u97 97)⟩,(R u121 Z2941 121),(R Z4539 u56 56)⟩,⟨⟨(R Z1199 u71 71),(R Z6768 u94 94),(R Z1199 u71 71),(R Z1199 u71 71)⟩,Z2370,(R Z3206 u94 94),Z4980⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5127,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1254,Z6823,Z1254,Z1254⟩,Z2433,Z3262⟩,⟨⟨(R u74 Z497 74),(R Z5765 u36 36),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1519,Z7364,Z1519,Z1519⟩,Z2641,Z3451⟩,⟨⟨Z724,Z6270,Z724,Z724⟩,⟨(R Z1817 u97 97),(R Z7641 u94 94),(R Z1817 u97 97),(R Z1817 u97 97)⟩,Z2806,Z3786⟩,⟨⟨(R Z985 u81 81),(R Z6572 u104 104),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u44 Z2224 44),Z7788,(R u44 Z2224 44),(R u44 Z2224 44)⟩,(R u121 Z2982 121),(R Z4775 u8 8)⟩⟩,⟨⟨⟨(R Z139 u71 71),Z5350,(R Z139 u71 71),(R Z139 u71 71)⟩,⟨(R u91 Z1379 91),Z6851,(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2449,Z3293⟩,⟨⟨(R u91 Z557 91),Z5820,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1585 91),Z7395,(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2679,Z3550⟩,⟨⟨(R Z774 u71 71),Z6342,(R Z774 u71 71),(R Z774 u71 71)⟩,⟨(R u101 Z1901 101),Z7674,(R u101 Z1901 101),(R u101 Z1901 101)⟩,Z2855,Z3841⟩,⟨⟨Z1035,(R Z6613 u104 104),Z1035,Z1035⟩,⟨(R u37 Z2285 37),(R Z7813 u104 104),(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R Z3102 u108 108),(R Z4838 u8 8)⟩⟩,⟨⟨⟨(R Z190 u66 66),Z5400,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R u27 Z1401 27),Z6877,(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R u57 Z2490 57),Z3311⟩,⟨⟨Z618,Z5970,Z618,Z618⟩,⟨Z1630,(R Z7441 u94 94),Z1630,Z1630⟩,Z2698,Z3616⟩,⟨⟨Z814,Z6482,Z814,Z814⟩,⟨(R u101 Z1996 101),(R Z7704 u94 94),(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R Z2910 u104 104),Z3890⟩,⟨⟨(R u7 Z1154 7),Z6664,(R u7 Z1154 7),(R u7 Z1154 7)⟩,(R Z2351 u38 38),Z3166,(R Z4886 u8 8)⟩⟩,⟨⟨⟨(R (R (R Z403 u70 70) u71 71) u104 104),(R (R Z5613 u36 36) u56 56),(R (R (R Z403 u70 70) u71 71) u104 104),(R (R (R Z403 u70 70) u71 71) u104 104)⟩,⟨(R u85 Z1487 85),Z7334,(R u85 Z1487 85),(R u85 Z1487 85)⟩,(R u98 Z2584 98),Z3373⟩,⟨⟨(R u6 Z673 6),Z6020,(R u6 Z673 6),(R u6 Z673 6)⟩,⟨(R u98 (R (R Z1760 u66 66) u97 97) 98),Z7476,(R u98 (R (R Z1760 u66 66) u97 97) 98),(R u98 (R (R Z1760 u66 66) u97 97) 98)⟩,Z2758,Z3691⟩,⟨⟨(R u82 Z922 82),(R Z6514 u94 94),(R u82 Z922 82),(R u82 Z922 82)⟩,⟨(R u98 Z2148 98),(R Z7727 u94 94),(R u98 Z2148 98),(R u98 Z2148 98)⟩,(R u121 Z2945 121),(R Z4738 u8 8)⟩,⟨⟨Z1212,Z6775,Z1212,Z1212⟩,Z2376,(R Z3210 u94 94),(R Z5014 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z5167,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6827,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,Z2437,Z3267⟩,⟨⟨(R u74 (R Z506 u66 66) 74),(R (R Z5775 u36 36) u56 56),(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨Z1525,(R Z7373 u104 104),Z1525,Z1525⟩,Z2646,Z3469⟩,⟨⟨(R u7 Z733 7),Z6285,(R u7 Z733 7),(R u7 Z733 7)⟩,⟨(R u98 Z1860 98),Z7655,(R u98 Z1860 98),(R u98 Z1860 98)⟩,(R Z2829 u56 56),Z3799⟩,⟨⟨Z1008,Z6582,Z1008,Z1008⟩,⟨(R u44 Z2230 44),Z7794,(R u44 Z2230 44),(R u44 Z2230 44)⟩,(R u57 (R u27 Z3015 27) 57),(R Z4782 u8 8)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z5360,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u91 Z1385 91),(R Z6858 u104 104),(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R u44 Z2453 44),Z3298⟩,⟨⟨(R u44 Z574 44),(R Z5848 u56 56),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u91 Z1592 91),(R Z7426 u104 104),(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2685,Z3572⟩,⟨⟨Z778,Z6458,Z778,Z778⟩,⟨(R u101 Z1939 101),Z7681,(R u101 Z1939 101),(R u101 Z1939 101)⟩,Z2886,Z3860⟩,⟨⟨(R u85 (R (R Z1093 u69 69) u81 81) 85),(R Z6617 u104 104),(R u85 (R (R Z1093 u69 69) u81 81) 85),(R u85 (R (R Z1093 u69 69) u81 81) 85)⟩,⟨(R u101 Z2310 101),(R Z7817 u104 104),(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u57 Z3112 57),(R Z4852 u8 8)⟩⟩,⟨⟨⟨(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38),(R Z5412 u56 56),(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38),(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38)⟩,⟨(R u91 Z1422 91),Z6882,(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R (R Z2537 u81 81) u97 97),Z3316⟩,⟨⟨(R Z639 u5 5),(R Z5986 u94 94),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1649,Z7455,Z1649,Z1649⟩,(R u37 Z2706 37),Z3644⟩,⟨⟨Z818,Z6490,Z818,Z818⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R Z7709 u94 94) u104 104),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,(R u121 Z2932 121),Z4147⟩,⟨⟨(R u7 Z1168 7),Z6681,(R u7 Z1168 7),(R u7 Z1168 7)⟩,Z2356,Z3174,(R Z4896 u8 8)⟩⟩,⟨⟨⟨(R u1 Z417 1),(R (R Z5668 u36 36) u56 56),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1501,Z7340,Z1501,Z1501⟩,Z2597,Z3380⟩,⟨⟨(R u6 Z680 6),Z6026,(R u6 Z680 6),(R u6 Z680 6)⟩,⟨Z1765,Z7480,Z1765,Z1765⟩,(R (R Z2777 u38 38) u56 56),Z3725⟩,⟨⟨(R u82 (R (R Z932 u66 66) u81 81) 82),(R Z6521 u94 94),(R u82 (R (R Z932 u66 66) u81 81) 82),(R u82 (R (R Z932 u66 66) u81 81) 82)⟩,⟨(R u98 (R u74 Z2161 74) 98),(R Z7731 u94 94),(R u98 (R u74 Z2161 74) 98),(R u98 (R u74 Z2161 74) 98)⟩,(R u57 Z2952 57),(R Z4748 u8 8)⟩,⟨⟨(R (R Z1227 u8 8) u56 56),Z6781,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,Z2380,Z3233,Z5026⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5188 u56 56),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1307,(R Z6833 u94 94),Z1307,Z1307⟩,(R u44 Z2441 44),Z3274⟩,⟨⟨(R u74 (R Z511 u66 66) 74),(R (R Z5783 u36 36) u56 56),(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u27 Z1559 27),Z7383,(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2656,Z3475⟩,⟨⟨Z751,Z6316,Z751,Z751⟩,⟨(R u37 Z1880 37),Z7659,(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z2839,Z3816⟩,⟨⟨Z1021,(R Z6605 u104 104),Z1021,Z1021⟩,⟨(R u44 Z2239 44),(R Z7805 u104 104),(R u44 Z2239 44),(R u44 Z2239 44)⟩,(R u121 (R u91 Z3041 91) 121),(R (R Z4809 u8 8) u56 56)⟩⟩,⟨⟨⟨Z174,Z5366,Z174,Z174⟩,⟨(R u91 Z1390 91),(R Z6862 u104 104),(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2465,Z3302⟩,⟨⟨(R u74 Z592 74),(R Z5857 u56 56),(R u74 Z592 74),(R u74 Z592 74)⟩,⟨Z1603,Z7431,Z1603,Z1603⟩,Z2690,Z3589⟩,⟨⟨(R Z798 u8 8),(R Z6463 u104 104),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u37 Z1961 37),Z7686,(R u37 Z1961 37),(R u37 Z1961 37)⟩,Z2892,Z3873⟩,⟨⟨Z1110,(R Z6621 u104 104),Z1110,Z1110⟩,⟨(R u101 Z2317 101),Z7840,(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u121 Z3136 121),(R (R Z4860 u8 8) u36 36)⟩⟩,⟨⟨⟨(R (R u7 (R Z321 u5 5) 7) u8 8),Z5461,(R (R u7 (R Z321 u5 5) 7) u8 8),(R (R u7 (R Z321 u5 5) 7) u8 8)⟩,⟨(R u91 Z1426 91),Z7298,(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R u98 Z2570 98),Z3337⟩,⟨⟨(R Z644 u5 5),(R Z5999 u104 104),(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R Z1654 u94 94),(R Z7462 u104 104),(R Z1654 u94 94),(R Z1654 u94 94)⟩,(R u101 Z2734 101),Z3651⟩,⟨⟨Z823,(R (R Z6502 u94 94) u104 104),Z823,Z823⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R Z7719 u94 94),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,(R u121 Z2936 121),Z4267⟩,⟨⟨(R u85 Z1178 85),Z6702,(R u85 Z1178 85),(R u85 Z1178 85)⟩,Z2366,Z3187,Z4910⟩⟩,⟨⟨⟨(R u74 (R u65 Z441 65) 74),(R Z5728 u56 56),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1506,(R (R Z7345 u94 94) u104 104),Z1506,Z1506⟩,Z2618,Z3386⟩,⟨⟨Z687,Z6248,Z687,Z687⟩,⟨(R Z1789 u36 36),Z7484,(R Z1789 u36 36),(R Z1789 u36 36)⟩,Z2792,Z3746⟩,⟨⟨(R u27 Z941 27),(R Z6525 u94 94),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u44 Z2172 44),(R Z7772 u104 104),(R u44 Z2172 44),(R u44 Z2172 44)⟩,(R u121 Z2973 121),(R Z4755 u8 8)⟩,⟨⟨Z1242,Z6787,Z1242,Z1242⟩,Z2403,Z3245,Z5039⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5077,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1249,(R Z6818 u94 94),Z1249,Z1249⟩,Z2430,Z3258⟩,⟨⟨(R u74 Z491 74),(R Z5749 u56 56),(R u74 Z491 74),(R u74 Z491 74)⟩,⟨Z1513,(R Z7351 u94 94),Z1513,Z1513⟩,Z2630,Z3443⟩,⟨⟨(R u74 Z704 74),Z6260,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R Z1813 u97 97),(R Z7638 u94 94),(R Z1813 u97 97),(R Z1813 u97 97)⟩,Z2803,Z3756⟩,⟨⟨(R u91 Z971 91),(R Z6569 u104 104),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z2219 u108 108),Z7784,(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R u121 Z2979 121),(R Z4761 u8 8)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5341,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u27 Z1372 27),(R Z6838 u94 94),(R u27 Z1372 27),(R u27 Z1372 27)⟩,(R u44 Z2446 44),(R Z3290 u56 56)⟩,⟨⟨(R u91 Z550 91),Z5799,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1572 27),Z7389,(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R (R Z2673 u36 36) u56 56),Z3543⟩,⟨⟨Z766,Z6336,Z766,Z766⟩,⟨(R u101 Z1892 101),(R Z7665 u104 104),(R u101 Z1892 101),(R u101 Z1892 101)⟩,Z2850,Z3824⟩,⟨⟨(R u82 Z1029 82),(R Z6610 u104 104),(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨Z2276,(R Z7810 u104 104),Z2276,Z2276⟩,(R Z3099 u108 108),(R Z4831 u8 8)⟩⟩,⟨⟨⟨Z186,(R Z5377 u36 36),Z186,Z186⟩,⟨(R u27 Z1398 27),Z6874,(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R Z2485 u104 104),Z3308⟩,⟨⟨(R u74 Z605 74),Z5946,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1622,(R Z7438 u94 94),Z1622,Z1622⟩,Z2695,Z3613⟩,⟨⟨Z806,Z6476,Z806,Z806⟩,⟨(R u37 (R u7 Z1973 7) 37),(R Z7701 u94 94),(R u37 (R u7 Z1973 7) 37),(R u37 (R u7 Z1973 7) 37)⟩,(R Z2906 u104 104),Z3881⟩,⟨⟨(R u85 (R u82 Z1128 82) 85),(R Z6627 u104 104),(R u85 (R u82 Z1128 82) 85),(R u85 (R u82 Z1128 82) 85)⟩,⟨Z2339,Z7850,Z2339,Z2339⟩,(R u121 Z3149 121),(R (R Z4872 u8 8) u56 56)⟩⟩,⟨⟨⟨Z396,(R Z5581 u56 56),Z396,Z396⟩,⟨Z1447,Z7304,Z1447,Z1447⟩,(R u82 Z2580 82),Z3353⟩,⟨⟨(R Z669 u69 69),Z6012,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z7467 u104 104),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,(R u101 (R u85 Z2745 85) 101),Z3670⟩,⟨⟨Z828,(R Z6511 u94 94),Z828,Z828⟩,⟨Z2117,(R Z7724 u94 94),Z2117,Z2117⟩,(R u121 Z2942 121),Z4551⟩,⟨⟨Z1201,(R Z6771 u104 104),Z1201,Z1201⟩,Z2371,(R Z3207 u94 94),Z4991⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z5146,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6824,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,Z2434,Z3263⟩,⟨⟨(R u74 Z498 74),(R (R Z5770 u36 36) u56 56),(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1520,Z7367,Z1520,Z1520⟩,Z2642,Z3463⟩,⟨⟨(R u7 Z726 7),Z6274,(R u7 Z726 7),(R u7 Z726 7)⟩,⟨(R u98 Z1847 98),(R Z7642 u94 94),(R u98 Z1847 98),(R u98 Z1847 98)⟩,Z2819,Z3787⟩,⟨⟨Z989,Z6577,Z989,Z989⟩,⟨(R u44 Z2226 44),Z7789,(R u44 Z2226 44),(R u44 Z2226 44)⟩,(R u57 (R u27 Z3003 27) 57),(R Z4777 u8 8)⟩⟩,⟨⟨⟨Z141,Z5351,Z141,Z141⟩,⟨(R u91 Z1381 91),Z6853,(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2450,Z3294⟩,⟨⟨(R u91 Z558 91),(R Z5832 u56 56),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1586 91),Z7396,(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2680,Z3551⟩,⟨⟨(R Z775 u71 71),Z6344,(R Z775 u71 71),(R Z775 u71 71)⟩,⟨(R u101 (R (R Z1904 u69 69) u97 97) 101),Z7675,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u101 (R (R Z1904 u69 69) u97 97) 101)⟩,Z2856,Z3854⟩,⟨⟨Z1040,(R Z6614 u104 104),Z1040,Z1040⟩,⟨(R u37 Z2291 37),(R Z7814 u104 104),(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R Z3103 u108 108),(R Z4842 u8 8)⟩⟩,⟨⟨⟨(R Z191 u66 66),Z5401,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R u27 Z1402 27),Z6878,(R u27 Z1402 27),(R u27 Z1402 27)⟩,(R u57 Z2499 57),Z3313⟩,⟨⟨Z621,Z5972,Z621,Z621⟩,⟨Z1631,(R Z7442 u94 94),Z1631,Z1631⟩,Z2699,Z3619⟩,⟨⟨Z815,Z6484,Z815,Z815⟩,⟨(R u101 Z1998 101),(R (R Z7706 u94 94) u104 104),(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R Z2911 u104 104),Z3891⟩,⟨⟨(R u7 Z1156 7),Z6665,(R u7 Z1156 7),(R u7 Z1156 7)⟩,(R Z2353 u38 38),Z3170,(R Z4887 u8 8)⟩⟩,⟨⟨⟨(R (R Z404 u71 71) u104 104),(R Z5628 u56 56),(R (R Z404 u71 71) u104 104),(R (R Z404 u71 71) u104 104)⟩,⟨(R u85 Z1488 85),(R Z7335 u104 104),(R u85 Z1488 85),(R u85 Z1488 85)⟩,(R u98 (R u82 Z2586 82) 98),Z3375⟩,⟨⟨Z674,Z6021,Z674,Z674⟩,⟨(R u98 (R (R Z1761 u66 66) u97 97) 98),Z7477,(R u98 (R (R Z1761 u66 66) u97 97) 98),(R u98 (R (R Z1761 u66 66) u97 97) 98)⟩,Z2762,Z3692⟩,⟨⟨(R u82 Z924 82),(R Z6515 u94 94),(R u82 Z924 82),(R u82 Z924 82)⟩,⟨(R u74 Z2150 74),(R Z7728 u94 94),(R u74 Z2150 74),(R u74 Z2150 74)⟩,(R u57 Z2947 57),(R (R Z4741 u8 8) u36 36)⟩,⟨⟨(R Z1222 u8 8),Z6776,(R Z1222 u8 8),(R Z1222 u8 8)⟩,Z2377,Z3211,(R Z5018 u36 36)⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z5168 u56 56),Z88,Z88⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6828,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,Z2438,Z3268⟩,⟨⟨(R u74 (R Z507 u66 66) 74),(R Z5776 u36 36),(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨Z1526,(R Z7374 u104 104),Z1526,Z1526⟩,Z2647,Z3470⟩,⟨⟨(R u7 Z739 7),Z6286,(R u7 Z739 7),(R u7 Z739 7)⟩,⟨(R (R Z1869 u104 104) u108 108),Z7656,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,(R Z2830 u56 56),Z3810⟩,⟨⟨Z1009,Z6584,Z1009,Z1009⟩,⟨(R u44 Z2233 44),Z7795,(R u44 Z2233 44),(R u44 Z2233 44)⟩,(R u121 (R u91 Z3029 91) 121),(R Z4783 u8 8)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z5361,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R u91 Z1387 91),(R Z6859 u104 104),(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u44 Z2454 44),Z3299⟩,⟨⟨(R u44 Z583 44),(R Z5849 u56 56),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u91 Z1596 91),Z7428,(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2686,Z3575⟩,⟨⟨Z780,Z6460,Z780,Z780⟩,⟨Z1958,Z7682,Z1958,Z1958⟩,Z2887,Z3861⟩,⟨⟨(R u85 (R (R Z1094 u69 69) u81 81) 85),(R Z6618 u104 104),(R u85 (R (R Z1094 u69 69) u81 81) 85),(R u85 (R (R Z1094 u69 69) u81 81) 85)⟩,⟨(R u101 Z2311 101),Z7834,(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u57 Z3117 57),(R (R Z4855 u8 8) u56 56)⟩⟩,⟨⟨⟨(R (R (R u6 (R Z270 u5 5) 6) u8 8) u38 38),Z5415,(R (R (R u6 (R Z270 u5 5) 6) u8 8) u38 38),(R (R (R u6 (R Z270 u5 5) 6) u8 8) u38 38)⟩,⟨(R u91 Z1423 91),Z6883,(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2541,Z3317⟩,⟨⟨(R Z640 u5 5),(R Z5988 u94 94),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1651,Z7457,Z1651,Z1651⟩,(R u37 Z2708 37),Z3645⟩,⟨⟨Z819,(R Z6497 u94 94),Z819,Z819⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R Z7710 u94 94) u104 104),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,(R u121 Z2933 121),Z4163⟩,⟨⟨(R Z1170 u21 21),Z6692,(R Z1170 u21 21),(R Z1170 u21 21)⟩,Z2358,Z3175,(R (R Z4898 u8 8) u56 56)⟩⟩,⟨⟨⟨(R u1 Z424 1),Z5691,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1503,Z7341,Z1503,Z1503⟩,Z2600,Z3382⟩,⟨⟨Z681,Z6234,Z681,Z681⟩,⟨(R Z1786 u36 36),Z7481,(R Z1786 u36 36),(R Z1786 u36 36)⟩,(R Z2778 u38 38),Z3729⟩,⟨⟨(R u82 (R (R Z933 u66 66) u81 81) 82),(R Z6522 u94 94),(R u82 (R (R Z933 u66 66) u81 81) 82),(R u82 (R (R Z933 u66 66) u81 81) 82)⟩,⟨(R u74 Z2162 74),(R Z7732 u94 94),(R u74 Z2162 74),(R u74 Z2162 74)⟩,(R u57 Z2953 57),(R Z4749 u8 8)⟩,⟨⟨Z1230,(R Z6782 u94 94),Z1230,Z1230⟩,Z2381,Z3234,Z5029⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5190,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1330 u10 10),(R Z6834 u94 94),(R Z1330 u10 10),(R Z1330 u10 10)⟩,(R u44 Z2442 44),Z3277⟩,⟨⟨(R u27 Z518 27),(R (R Z5784 u36 36) u56 56),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1560 27),Z7384,(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2662,Z3508⟩,⟨⟨Z753,(R Z6318 u104 104),Z753,Z753⟩,⟨(R u37 Z1885 37),(R Z7661 u104 104),(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z2840,Z3817⟩,⟨⟨Z1025,(R Z6606 u104 104),Z1025,Z1025⟩,⟨(R u44 Z2242 44),(R Z7806 u104 104),(R u44 Z2242 44),(R u44 Z2242 44)⟩,Z3052,(R (R Z4822 u8 8) u56 56)⟩⟩,⟨⟨⟨Z176,Z5370,Z176,Z176⟩,⟨(R u91 Z1392 91),Z6869,(R u91 Z1392 91),(R u91 Z1392 91)⟩,Z2471,Z3303⟩,⟨⟨(R u74 Z593 74),(R Z5863 u56 56),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1606,Z7432,Z1606,Z1606⟩,Z2691,Z3591⟩,⟨⟨(R Z799 u8 8),(R Z6464 u104 104),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u37 (R u7 Z1962 7) 37),Z7687,(R u37 (R u7 Z1962 7) 37),(R u37 (R u7 Z1962 7) 37)⟩,Z2894,Z3874⟩,⟨⟨(R u6 Z1111 6),(R Z6622 u104 104),(R u6 Z1111 6),(R u6 Z1111 6)⟩,⟨(R u101 Z2320 101),Z7841,(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u121 Z3137 121),(R (R Z4861 u8 8) u36 36)⟩⟩,⟨⟨⟨(R (R u7 (R Z322 u5 5) 7) u8 8),(R (R Z5469 u36 36) u56 56),(R (R u7 (R Z322 u5 5) 7) u8 8),(R (R u7 (R Z322 u5 5) 7) u8 8)⟩,⟨(R u91 Z1427 91),(R Z7299 u104 104),(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R u82 Z2571 82),Z3339⟩,⟨⟨Z650,(R Z6000 u104 104),Z650,Z650⟩,⟨(R Z1656 u94 94),(R Z7463 u104 104),(R Z1656 u94 94),(R Z1656 u94 94)⟩,(R u101 (R u85 Z2736 85) 101),Z3661⟩,⟨⟨Z824,(R (R Z6503 u94 94) u104 104),Z824,Z824⟩,⟨(R u57 Z2076 57),(R Z7720 u94 94),(R u57 Z2076 57),(R u57 Z2076 57)⟩,(R u121 Z2938 121),Z4271⟩,⟨⟨Z1183,Z6704,Z1183,Z1183⟩,Z2367,Z3196,Z4939⟩⟩,⟨⟨⟨(R u65 Z443 65),(R Z5734 u56 56),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1507,(R Z7347 u94 94),Z1507,Z1507⟩,Z2620,Z3388⟩,⟨⟨(R u6 Z691 6),(R Z6249 u94 94),(R u6 Z691 6),(R u6 Z691 6)⟩,⟨Z1791,Z7486,Z1791,Z1791⟩,Z2794,Z3747⟩,⟨⟨(R u27 Z945 27),(R Z6526 u94 94),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u44 Z2175 44),(R Z7773 u104 104),(R u44 Z2175 44),(R u44 Z2175 44)⟩,(R u121 Z2974 121),(R Z4756 u8 8)⟩,⟨⟨Z1243,Z6788,Z1243,Z1243⟩,Z2404,Z3246,(R Z5051 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z5085,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1250,Z6820,Z1250,Z1250⟩,Z2431,Z3259⟩,⟨⟨(R u74 Z492 74),(R Z5761 u36 36),(R u74 Z492 74),(R u74 Z492 74)⟩,⟨Z1514,(R Z7352 u94 94),Z1514,Z1514⟩,Z2632,Z3446⟩,⟨⟨(R u74 Z710 74),(R Z6262 u104 104),(R u74 Z710 74),(R u74 Z710 74)⟩,⟨(R Z1814 u97 97),(R Z7639 u94 94),(R Z1814 u97 97),(R Z1814 u97 97)⟩,Z2804,Z3763⟩,⟨⟨(R u91 Z980 91),(R Z6570 u104 104),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z2220 u108 108),Z7785,(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R u121 Z2980 121),(R (R Z4764 u8 8) u56 56)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5345,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u27 Z1377 27),(R Z6848 u104 104),(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u44 Z2447 44),Z3291⟩,⟨⟨(R u91 Z554 91),(R Z5811 u56 56),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1580 91),Z7392,(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2674,Z3545⟩,⟨⟨(R Z771 u71 71),Z6340,(R Z771 u71 71),(R Z771 u71 71)⟩,⟨(R u101 Z1895 101),(R Z7666 u104 104),(R u101 Z1895 101),(R u101 Z1895 101)⟩,Z2853,Z3830⟩,⟨⟨(R u82 Z1031 82),(R Z6611 u104 104),(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨(R u37 Z2278 37),(R Z7811 u104 104),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3100,(R (R Z4834 u8 8) u56 56)⟩⟩,⟨⟨⟨(R Z188 u66 66),(R (R Z5378 u36 36) u56 56),(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R u27 Z1399 27),Z6875,(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R (R Z2486 u104 104) u108 108),Z3309⟩,⟨⟨Z608,Z5966,Z608,Z608⟩,⟨Z1628,(R Z7439 u94 94),Z1628,Z1628⟩,Z2696,Z3614⟩,⟨⟨Z810,Z6478,Z810,Z810⟩,⟨(R u37 (R u7 Z1974 7) 37),(R Z7702 u94 94),(R u37 (R u7 Z1974 7) 37),(R u37 (R u7 Z1974 7) 37)⟩,(R Z2908 u104 104),Z3882⟩,⟨⟨(R u82 Z1134 82),Z6654,(R u82 Z1134 82),(R u82 Z1134 82)⟩,Z2345,(R u121 Z3150 121),(R (R Z4879 u8 8) u56 56)⟩⟩,⟨⟨⟨(R (R (R Z401 u70 70) u71 71) u104 104),Z5591,(R (R (R Z401 u70 70) u71 71) u104 104),(R (R (R Z401 u70 70) u71 71) u104 104)⟩,⟨(R Z1469 u21 21),Z7305,(R Z1469 u21 21),(R Z1469 u21 21)⟩,(R u98 Z2581 98),Z3359⟩,⟨⟨(R Z670 u69 69),Z6016,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z7474,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,(R u101 (R u85 Z2746 85) 101),Z3689⟩,⟨⟨Z829,(R Z6512 u94 94),Z829,Z829⟩,⟨(R u44 Z2118 44),(R Z7725 u94 94),(R u44 Z2118 44),(R u44 Z2118 44)⟩,(R u121 Z2943 121),(R (R Z4575 u36 36) u56 56)⟩,⟨⟨Z1202,Z6773,Z1202,Z1202⟩,Z2374,(R Z3208 u94 94),Z5010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5153 u36 36) u56 56),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6825,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,Z2435,Z3264⟩,⟨⟨(R u74 Z501 74),(R Z5771 u36 36),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1521,(R Z7371 u104 104),Z1521,Z1521⟩,Z2644,Z3465⟩,⟨⟨Z728,Z6282,Z728,Z728⟩,⟨(R u98 Z1848 98),(R Z7652 u104 104),(R u98 Z1848 98),(R u98 Z1848 98)⟩,Z2821,Z3789⟩,⟨⟨Z999,Z6579,Z999,Z999⟩,⟨(R u44 Z2227 44),Z7790,(R u44 Z2227 44),(R u44 Z2227 44)⟩,(R u57 (R u27 Z3012 27) 57),(R (R Z4780 u8 8) u56 56)⟩⟩,⟨⟨⟨(R Z162 u8 8),Z5352,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u91 Z1383 91),Z6854,(R u91 Z1383 91),(R u91 Z1383 91)⟩,Z2451,Z3295⟩,⟨⟨Z560,(R Z5833 u56 56),Z560,Z560⟩,⟨(R u91 Z1590 91),(R Z7423 u94 94),(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2681,Z3564⟩,⟨⟨(R Z776 u71 71),(R Z6450 u94 94),(R Z776 u71 71),(R Z776 u71 71)⟩,⟨(R u101 (R u98 Z1936 98) 101),Z7677,(R u101 (R u98 Z1936 98) 101),(R u101 (R u98 Z1936 98) 101)⟩,Z2857,Z3858⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),(R Z6615 u104 104),(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R u101 Z2304 101),(R Z7815 u104 104),(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u57 Z3106 57),(R (R Z4845 u8 8) u56 56)⟩⟩,⟨⟨⟨(R Z193 u66 66),(R Z5404 u56 56),(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u27 Z1403 27),Z6879,(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R u121 Z2516 121),Z3314⟩,⟨⟨Z622,Z5982,Z622,Z622⟩,⟨Z1640,(R Z7443 u94 94),Z1640,Z1640⟩,Z2700,Z3620⟩,⟨⟨Z816,Z6485,Z816,Z816⟩,⟨(R (R Z2009 u71 71) u104 104),(R (R Z7707 u94 94) u104 104),(R (R Z2009 u71 71) u104 104),(R (R Z2009 u71 71) u104 104)⟩,(R u57 Z2929 57),(R Z3979 u8 8)⟩,⟨⟨(R u7 Z1158 7),Z6668,(R u7 Z1158 7),(R u7 Z1158 7)⟩,(R Z2354 u38 38),Z3172,(R (R Z4890 u8 8) u56 56)⟩⟩,⟨⟨⟨(R (R Z405 u70 70) u104 104),Z5636,(R (R Z405 u70 70) u104 104),(R (R Z405 u70 70) u104 104)⟩,⟨(R u85 Z1493 85),Z7337,(R u85 Z1493 85),(R u85 Z1493 85)⟩,(R u98 (R u82 Z2587 82) 98),Z3376⟩,⟨⟨Z675,Z6022,Z675,Z675⟩,⟨(R u98 (R (R Z1762 u66 66) u97 97) 98),Z7478,(R u98 (R (R Z1762 u66 66) u97 97) 98),(R u98 (R (R Z1762 u66 66) u97 97) 98)⟩,(R (R Z2774 u38 38) u56 56),Z3694⟩,⟨⟨(R u82 Z927 82),(R Z6516 u94 94),(R u82 Z927 82),(R u82 Z927 82)⟩,⟨(R u98 (R u74 Z2152 74) 98),(R Z7729 u94 94),(R u98 (R u74 Z2152 74) 98),(R u98 (R u74 Z2152 74) 98)⟩,(R u57 Z2950 57),(R Z4744 u8 8)⟩,⟨⟨(R (R Z1224 u8 8) u56 56),Z6777,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,Z2378,Z3219,Z5021⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5181,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z6830 u94 94),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,Z2439,Z3270⟩,⟨⟨(R u74 (R Z509 u66 66) 74),(R (R Z5779 u36 36) u56 56),(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨(R u27 Z1554 27),(R Z7375 u104 104),(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2649,Z3471⟩,⟨⟨(R u7 Z744 7),Z6302,(R u7 Z744 7),(R u7 Z744 7)⟩,⟨(R u37 Z1878 37),Z7657,(R u37 Z1878 37),(R u37 Z1878 37)⟩,Z2834,Z3811⟩,⟨⟨(R Z1011 u18 18),Z6592,(R Z1011 u18 18),(R Z1011 u18 18)⟩,⟨(R u44 Z2235 44),(R Z7803 u104 104),(R u44 Z2235 44),(R u44 Z2235 44)⟩,(R u121 (R u91 Z3038 91) 121),(R (R Z4795 u8 8) u56 56)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z5362,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u91 Z1388 91),(R Z6860 u104 104),(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2455,Z3300⟩,⟨⟨(R u44 Z585 44),Z5850,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u91 Z1597 91),Z7429,(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2687,Z3577⟩,⟨⟨Z784,(R Z6461 u104 104),Z784,Z784⟩,⟨(R u37 Z1959 37),Z7684,(R u37 Z1959 37),(R u37 Z1959 37)⟩,Z2889,Z3866⟩,⟨⟨Z1095,(R Z6619 u104 104),Z1095,Z1095⟩,⟨(R u101 Z2313 101),Z7836,(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u57 Z3118 57),(R Z4857 u8 8)⟩⟩,⟨⟨⟨(R (R (R u6 (R Z271 u5 5) 6) u8 8) u38 38),Z5416,(R (R (R u6 (R Z271 u5 5) 6) u8 8) u38 38),(R (R (R u6 (R Z271 u5 5) 6) u8 8) u38 38)⟩,⟨(R u91 Z1424 91),Z7295,(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2552,Z3321⟩,⟨⟨(R Z642 u5 5),(R Z5997 u104 104),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1652,Z7458,Z1652,Z1652⟩,(R u101 Z2729 101),Z3647⟩,⟨⟨Z820,(R Z6500 u94 94),Z820,Z820⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R Z7711 u94 94) u104 104),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,(R u121 Z2934 121),Z4187⟩,⟨⟨(R u85 Z1175 85),Z6693,(R u85 Z1175 85),(R u85 Z1175 85)⟩,Z2361,Z3178,(R (R Z4899 u8 8) u56 56)⟩⟩,⟨⟨⟨(R u74 (R u65 Z434 65) 74),(R Z5702 u56 56),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1504,Z7342,Z1504,Z1504⟩,Z2604,Z3384⟩,⟨⟨(R u6 Z685 6),Z6236,(R u6 Z685 6),(R u6 Z685 6)⟩,⟨(R Z1787 u36 36),Z7482,(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R (R Z2779 u38 38) u56 56),Z3742⟩,⟨⟨(R u82 (R (R Z934 u66 66) u81 81) 82),(R Z6523 u94 94),(R u82 (R (R Z934 u66 66) u81 81) 82),(R u82 (R (R Z934 u66 66) u81 81) 82)⟩,⟨(R u98 (R u74 Z2163 74) 98),(R Z7770 u104 104),(R u98 (R u74 Z2163 74) 98),(R u98 (R u74 Z2163 74) 98)⟩,(R u57 Z2955 57),(R Z4751 u8 8)⟩,⟨⟨Z1234,Z6784,Z1234,Z1234⟩,Z2392,Z3239,(R Z5032 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5206,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u82 (R u74 Z1347 74) 82),(R Z6835 u94 94),(R u82 (R u74 Z1347 74) 82),(R u82 (R u74 Z1347 74) 82)⟩,Z2443,Z3283⟩,⟨⟨(R u27 Z531 27),Z5789,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1565 27),Z7385,(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R (R Z2668 u36 36) u56 56),Z3539⟩,⟨⟨Z754,(R Z6320 u104 104),Z754,Z754⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R Z7662 u104 104),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,Z2841,Z3818⟩,⟨⟨(R u82 Z1026 82),(R Z6607 u104 104),(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨(R u44 (R Z2244 u36 36) 44),(R Z7807 u104 104),(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,(R u44 Z3069 44),(R Z4827 u8 8)⟩⟩,⟨⟨⟨Z177,Z5371,Z177,Z177⟩,⟨(R u91 Z1393 91),Z6871,(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2477,Z3304⟩,⟨⟨Z596,(R Z5869 u56 56),Z596,Z596⟩,⟨Z1614,Z7433,Z1614,Z1614⟩,Z2692,Z3593⟩,⟨⟨(R Z801 u8 8),Z6470,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u37 Z1969 37),(R (R Z7697 u94 94) u104 104),(R u37 Z1969 37),(R u37 Z1969 37)⟩,Z2896,Z3875⟩,⟨⟨(R u6 Z1115 6),(R Z6624 u104 104),(R u6 Z1115 6),(R u6 Z1115 6)⟩,⟨(R u101 Z2322 101),Z7843,(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u121 Z3138 121),(R (R Z4863 u8 8) u36 36)⟩⟩,⟨⟨⟨(R (R u7 (R Z323 u5 5) 7) u8 8),(R Z5477 u56 56),(R (R u7 (R Z323 u5 5) 7) u8 8),(R (R u7 (R Z323 u5 5) 7) u8 8)⟩,⟨(R u91 Z1428 91),Z7301,(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R u98 Z2573 98),Z3341⟩,⟨⟨Z656,Z6006,Z656,Z656⟩,⟨Z1657,(R Z7464 u104 104),Z1657,Z1657⟩,(R u101 Z2738 101),Z3663⟩,⟨⟨Z825,(R (R Z6504 u94 94) u104 104),Z825,Z825⟩,⟨(R u121 Z2093 121),(R Z7721 u94 94),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z2939 121),Z4303⟩,⟨⟨(R u85 Z1187 85),Z6764,(R u85 Z1187 85),(R u85 Z1187 85)⟩,Z2368,Z3198,Z4940⟩⟩,⟨⟨⟨(R u74 Z486 74),Z5736,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨Z1509,(R Z7348 u94 94),Z1509,Z1509⟩,Z2621,Z3390⟩,⟨⟨(R Z694 u10 10),(R Z6250 u94 94),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1799,(R Z7634 u94 94),Z1799,Z1799⟩,Z2800,Z3749⟩,⟨⟨(R u27 Z954 27),(R Z6528 u94 94),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z2207,(R Z7774 u104 104),Z2207,Z2207⟩,(R u121 Z2975 121),(R Z4757 u8 8)⟩,⟨⟨Z1245,Z6790,Z1245,Z1245⟩,Z2406,Z3247,(R Z5052 u56 56)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24483 ok24483)
