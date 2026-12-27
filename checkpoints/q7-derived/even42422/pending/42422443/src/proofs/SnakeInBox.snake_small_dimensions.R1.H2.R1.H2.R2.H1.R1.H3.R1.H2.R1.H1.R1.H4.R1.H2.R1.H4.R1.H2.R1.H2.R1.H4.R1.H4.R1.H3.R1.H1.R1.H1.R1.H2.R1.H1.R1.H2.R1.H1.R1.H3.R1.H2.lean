import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s30867 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162439) (lf 57349) (lf 57349)) (node (lf 1026915284316078212) (lf 15435874400) (lf 1026915284316078212) (lf 1026915284316078212)) (node (lf 581699) (lf 120955675049996) (lf 581699) (lf 581699)) (node (lf 1941613) (lf 9445732879214366670928) (lf 1941613) (lf 1941613))) (node (node (lf 9740205152083657170948) (lf 3375485) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 61026184060943) (lf 9150449837458353291292) (lf 61026184060943) (lf 61026184060943)) (node (lf 14832738501) (lf 96766955749396) (lf 14832738501) (lf 14832738501)) (lf 8389599349)) (node (node (lf 1237015) (lf 1116999920441557020) (lf 1237015) (lf 1237015)) (node (lf 8120639541) (lf 9298023806540972556346) (lf 8120639541) (lf 8120639541)) (node (lf 14967038103) (lf 130855172161606) (lf 14967038103) (lf 14967038103)) (lf 141304224653533)) (node (node (lf 990895282651824268) (lf 105563719991326) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 139100905971885) (lf 8707800026287440527368) (lf 139100905971885) (lf 139100905971885)) (node (lf 140202699579551) (lf 8707863098672456384560) (lf 140202699579551) (lf 140202699579551)) (lf 3514795))) (node (node (node (lf 1204363) (lf 3490133) (lf 1204363) (lf 1204363)) (node (lf 15503581351) (lf 1116976278525444120) (lf 15503581351) (lf 15503581351)) (node (lf 8412670170696942895236) (lf 103363622961166) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1135037413930598604) (lf 130857722298476) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 147337511141389) (lf 11275427880) (lf 147337511141389) (lf 147337511141389)) (node (lf 8781505959783715618958) (lf 9150611967044938924060) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1712209) (lf 120956211920916) (lf 1712209) (lf 1712209)) (lf 16980549813)) (node (node (lf 13745439023113) (lf 954868683447631936) (lf 13745439023113) (lf 13745439023113)) (node (lf 16711622809) (lf 8707493781512778776584) (lf 16711622809) (lf 16711622809)) (node (lf 136353804878024) (lf 140752387571806) (lf 136353804878024) (lf 136353804878024)) (lf 141304358985967)) (node (node (lf 999903581619609750) (lf 95669054717996) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 8523341871) (lf 78074720927756) (lf 8523341871) (lf 8523341871)) (node (lf 12987084341976450695200) (lf 140750105870396) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3260687))) (node (node (node (lf 1122437) (lf 3440993) (lf 1122437) (lf 1122437)) (node (lf 101716705222793) (lf 9297915703657241051164) (lf 101716705222793) (lf 101716705222793)) (node (lf 44535120453701) (lf 8781532962685419290638) (lf 44535120453701) (lf 44535120453701)) (lf 139654017663206)) (node (node (lf 783713206178758790) (lf 14362894422) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 864788446912544936) (lf 1144006672785342504) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 14698569875) (lf 114359947362336) (lf 14698569875) (lf 14698569875)) (lf 8523833403)) (node (node (lf 10268876937) (lf 1144031962425442390) (lf 10268876937) (lf 10268876937)) (node (lf 68723839311931) (lf 129751499767816) (lf 68723839311931) (lf 68723839311931)) (node (lf 16846151899) (lf 8117504229121800667168) (lf 16846151899) (lf 16846151899)) (lf 70927023841345)) (node (node (lf 106113677910173) (lf 105565196386356) (lf 106113677910173) (lf 106113677910173)) (node (lf 70922862567473) (lf 122055186694156) (lf 70922862567473) (lf 70922862567473)) (node (lf 15906676963) (lf 8781641078763290329156) (lf 15906676963) (lf 15906676963)) (lf 3424553))) (node (node (node (lf 9597689991) (lf 3457393) (lf 9597689991) (lf 9597689991)) (node (lf 59926672416781) (lf 783712103512260636) (lf 59926672416781) (lf 59926672416781)) (node (lf 876635) (lf 103364025614356) (lf 876635) (lf 876635)) (lf 1657395038999150640)) (node (node (lf 99516071190675) (lf 107212585041944) (lf 99516071190675) (lf 99516071190675)) (node (lf 16443154581) (lf 9298113870836938735660) (lf 16443154581) (lf 16443154581)) (node (lf 16443482325) (lf 120958896275516) (lf 16443482325) (lf 16443482325)) (lf 68727329366109)) (node (node (lf 51131384569877) (lf 94568469331996) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723570745373) (lf 96766150443016) (lf 68723570745373) (lf 68723570745373)) (node (lf 139103053717661) (lf 7305793455477668479024) (lf 139103053717661) (lf 139103053717661)) (lf 8657838145)) (node (node (lf 15369314467) (lf 139650862661696) (lf 15369314467) (lf 15369314467)) (node (lf 106115557171361) (lf 8117414146134136815628) (lf 106115557171361) (lf 106115557171361)) (node (lf 130857387475110) (lf 8707854103567829532742) (lf 130857387475110) (lf 130857387475110)) (lf 3506487)))) (node (node (node (node (lf 548871) (lf 3457353) (lf 548871) (lf 548871)) (node (lf 1368103) (lf 136354743648356) (lf 1368103) (lf 1368103)) (node (lf 1859779) (lf 8707863078881247084556) (lf 1859779) (lf 1859779)) (node (lf 68726792478821) (lf 9445804936808404729936) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 110512261243017) (lf 3539325) (lf 110512261243017) (lf 110512261243017)) (node (lf 61026049777679) (lf 8412670146501176623132) (lf 61026049777679) (lf 61026049777679)) (node (lf 14832738445) (lf 8707709960891962720276) (lf 14832738445) (lf 14832738445)) (lf 8389566565)) (node (node (lf 5838725143) (lf 1144021518340046878) (lf 5838725143) (lf 5838725143)) (node (lf 3825541145) (lf 1135012667535917120) (lf 3825541145) (lf 3825541145)) (node (lf 122609976533143) (lf 1704016) (lf 122609976533143) (lf 122609976533143)) (lf 139104664527037)) (node (node (lf 34636831121423) (lf 125354929586206) (lf 34636831121423) (lf 34636831121423)) (node (lf 9298023808194401697964) (lf 8781641045777941495816) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 139652943757470) (lf 8117450201319434911804) (lf 139652943757470) (lf 139652943757470)) (lf 3211529))) (node (node (node (lf 1597587) (lf 3473751) (lf 1597587) (lf 1597587)) (node (lf 26940786663433) (lf 7895918118056491204636) (lf 26940786663433) (lf 26940786663433)) (node (lf 98530627489893313900199942) (lf 140747018862606) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 9298226494919463764140)) (node (node (lf 918828891447050372) (lf 11678081070) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 35737416622125) (lf 9372062967922403770396) (lf 35737416622125) (lf 35737416622125)) (node (lf 14027423944) (lf 122055723565076) (lf 14027423944) (lf 14027423944)) (lf 2039929)) (node (node (lf 31338296188937) (lf 1135012668542779456) (lf 31338296188937) (lf 31338296188937)) (node (lf 8254890043) (lf 6493920521460625080328) (lf 8254890043) (lf 8254890043)) (node (lf 136353804779672) (lf 130857722298476) (lf 136353804779672) (lf 136353804779672)) (lf 140204578824415)) (node (node (lf 18144022470681) (lf 109962706092076) (lf 18144022470681) (lf 18144022470681)) (node (lf 17114341567) (lf 6936642381429482881036) (lf 17114341567) (lf 17114341567)) (node (lf 7181475939) (lf 108864805060676) (lf 7181475939) (lf 7181475939)) (lf 3326229))) (node (node (node (lf 13221601413) (lf 3391845) (lf 13221601413) (lf 13221601413)) (node (lf 1342130966160048162) (lf 6862963500321660567580) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 1477224663142154248) (lf 114358739402766) (lf 1477224663142154248) (lf 1477224663142154248)) (lf 1144045712696983726)) (node (node (lf 14161207443) (lf 15302418532) (lf 14161207443) (lf 14161207443)) (node (lf 105564995944616) (lf 9150368781461153497132) (lf 105564995944616) (lf 105564995944616)) (node (lf 46734814781461) (lf 129753110380576) (lf 46734814781461) (lf 46734814781461)) (lf 16980598971)) (node (node (lf 12416458905) (lf 136352529055840) (lf 12416458905) (lf 12416458905)) (node (lf 33539064438813) (lf 6936696422425988169736) (lf 33539064438813) (lf 33539064438813)) (node (lf 53332555816989) (lf 120957017227296) (lf 53332555816989) (lf 53332555816989)) (lf 8658083937)) (node (node (lf 88521290514584) (lf 105565599039546) (lf 88521290514584) (lf 88521290514584)) (node (lf 96718788228421268288241712) (lf 140746884644876) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 15906676933) (lf 8781650085962545086532) (lf 15906676933) (lf 15906676933)) (lf 3162411))) (node (node (node (lf 10134610055) (lf 3473779) (lf 10134610055) (lf 10134610055)) (node (lf 15906250925) (lf 9371729701549977747484) (lf 15906250925) (lf 15906250925)) (node (lf 1925325) (lf 120956211920916) (lf 1925325) (lf 1925325)) (lf 1007715)) (node (node (lf 86321931657349) (lf 878294296783290396) (lf 86321931657349) (lf 86321931657349)) (node (lf 1396149973103722518) (lf 9372062976718496792620) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 16443416725) (lf 108864805060676) (lf 16443416725) (lf 16443416725)) (lf 114852675792889672658288700)) (node (node (lf 121506840682645) (lf 105563585773596) (lf 121506840682645) (lf 121506840682645)) (node (lf 106115557187765) (lf 7674728314962298044424) (lf 106115557187765) (lf 106115557187765)) (node (lf 1135028616763637916) (lf 107763951239216) (lf 1135028616763637916) (lf 1135028616763637916)) (lf 141304224751809)) (node (node (lf 12148121769) (lf 126457259802696) (lf 12148121769) (lf 12148121769)) (node (lf 141300197728417) (lf 8707745985290935238668) (lf 141300197728417) (lf 141300197728417)) (node (lf 7315742819) (lf 8707863110767084290118) (lf 7315742819) (lf 7315742819)) (lf 3440955)))) (node (node (node (node (lf 1138821) (lf 3178833) (lf 1138821) (lf 1138821)) (node (lf 6912598055) (lf 139654889193596) (lf 6912598055) (lf 6912598055)) (node (lf 11953868501719538221060) (lf 140746884644876) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 68726792429613) (lf 129757136912476) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 7379454317793297612932) (lf 3506559) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 131404458762415) (lf 963856088607408156) (lf 131404458762415) (lf 131404458762415)) (node (lf 7449747535) (lf 8781532965983954173972) (lf 7449747535) (lf 7449747535)) (lf 7852564533)) (node (node (lf 14429659287) (lf 107214464090164) (lf 14429659287) (lf 14429659287)) (node (lf 12416622761) (lf 1135017065582428232) (lf 12416622761) (lf 12416622761)) (node (lf 14430150809) (lf 122060555403356) (lf 14430150809) (lf 14430150809)) (lf 9445872513899808129212)) (node (node (lf 122606352326807) (lf 94569274638376) (lf 122606352326807) (lf 122606352326807)) (node (lf 9298023808193998979228) (lf 8781650052977196253192) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 53332690051105) (lf 9445615774628938547260) (lf 53332690051105) (lf 53332690051105)) (lf 3195149))) (node (node (node (lf 872488965) (lf 3195229) (lf 872488965) (lf 872488965)) (node (lf 10920724719606218145800) (lf 9297870667660967264284) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 127007083520135) (lf 7231916388498450808846) (lf 127007083520135) (lf 127007083520135)) (lf 8523735147)) (node (node (lf 1215997190170861574) (lf 12483387450) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 35737416605737) (lf 7084324435803647606824) (lf 35737416605737) (lf 35737416605737)) (node (lf 5839167571) (lf 130851816718356) (lf 5839167571) (lf 5839167571)) (lf 206716776947768)) (node (node (lf 10268893333) (lf 1035937874786959432) (lf 10268893333) (lf 10268893333)) (node (lf 137451705696443) (lf 7674512142180183867400) (lf 137451705696443) (lf 137451705696443)) (node (lf 6241869907) (lf 8117414157129253093408) (lf 6241869907) (lf 6241869907)) (lf 1153061709118554302)) (node (node (lf 53330676293663) (lf 125355869110316) (lf 53330676293663) (lf 53330676293663)) (node (lf 12819226783) (lf 8781316788803793485836) (lf 12819226783) (lf 12819226783)) (node (lf 8634112179769926238370) (lf 8191291225207982391364) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3408159))) (node (node (node (lf 1105927) (lf 3408231) (lf 1105927) (lf 1105927)) (node (lf 4094042157) (lf 8412490002516081475612) (lf 4094042157) (lf 4094042157)) (node (lf 114912455614601) (lf 8781650056275731136526) (lf 114912455614601) (lf 114912455614601)) (lf 8657952849)) (node (node (lf 46731190509587) (lf 16912572540) (lf 46731190509587) (lf 46731190509587)) (node (lf 11363716799950966136852) (lf 9297969755648862617644) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 12544308438262509879316) (lf 107763951239216) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 16846250171)) (node (node (lf 18143888187405) (lf 1135043458626453624) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738221977629) (lf 8117288043145546956808) (lf 35738221977629) (lf 35738221977629)) (node (lf 68725987057693) (lf 8707863089876363362336) (lf 68725987057693) (lf 68725987057693)) (lf 70926889590881)) (node (node (lf 105563922071704) (lf 125356808634426) (lf 105563922071704) (lf 105563922071704)) (node (lf 96718788228420168508112928) (lf 8117288045344570212364) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 61029808365639) (lf 140750642741316) (lf 61029808365639) (lf 61029808365639)) (lf 3375413))) (node (node (node (lf 13356032135) (lf 3408249) (lf 13356032135) (lf 13356032135)) (node (lf 12684992653) (lf 7084387479601361141788) (lf 12684992653) (lf 12684992653)) (node (lf 1925339) (lf 140747421515796) (lf 1925339) (lf 1925339)) (lf 2056437)) (node (node (lf 117110136316053) (lf 878297595318222876) (lf 117110136316053) (lf 117110136316053)) (node (lf 1564839) (lf 1116988373153349678) (lf 1564839) (lf 1564839)) (node (lf 9003002017000365523092) (lf 1605700) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 141304224768237)) (node (node (lf 103914386137229) (lf 10469769244) (lf 103914386137229) (lf 103914386137229)) (node (lf 139100906021037) (lf 8781532959386884407304) (lf 139100906021037) (lf 139100906021037)) (node (lf 53332690034775) (lf 8117504237917893689392) (lf 53332690034775) (lf 53332690034775)) (lf 141304291885248)) (node (node (lf 15369412777) (lf 14227865684) (lf 15369412777) (lf 15369412777)) (node (lf 141300197630113) (lf 8781541968785162420236) (lf 141300197630113) (lf 141300197630113)) (node (lf 8255299691) (lf 140750776959046) (lf 8255299691) (lf 8255299691)) (lf 3440961)))) (node (node (node (node (lf 1138823) (lf 3342673) (lf 1138823) (lf 1138823)) (node (lf 15503532199) (lf 7084324427007554584600) (lf 15503532199) (lf 15503532199)) (node (lf 125908377215173) (lf 6936642382528994508814) (lf 125908377215173) (lf 125908377215173)) (node (lf 139104127590605) (lf 130856782774366) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1171595) (lf 10470121500) (lf 1171595) (lf 1171595)) (node (lf 855780697969049742) (lf 1026906483659112476) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 5302181903) (lf 8781541973183208931348) (lf 5302181903) (lf 5302181903)) (lf 16712114389)) (node (node (lf 14429708439) (lf 900822189384204346) (lf 14429708439) (lf 14429708439)) (node (lf 12953526425) (lf 7674476113383164837896) (lf 12953526425) (lf 12953526425)) (node (lf 16711852233) (lf 140752253354076) (lf 16711852233) (lf 16711852233)) (lf 70927023726687)) (node (node (lf 122606218043535) (lf 109962437656616) (lf 122606218043535) (lf 122606218043535)) (node (lf 8523358271) (lf 140746616209416) (lf 8523358271) (lf 8523358271)) (node (lf 70925010313297) (lf 8707854098070271393852) (lf 70925010313297) (lf 70925010313297)) (lf 3326221))) (node (node (node (lf 4630618117) (lf 3162463) (lf 4630618117) (lf 4630618117)) (node (lf 97318121824393) (lf 6862945485923151052828) (lf 97318121824393) (lf 97318121824393)) (node (lf 1035937878814244998) (lf 103363622961166) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 8523735087)) (node (node (lf 96217938911367) (lf 13422911560) (lf 96217938911367) (lf 96217938911367)) (node (lf 106114751783085) (lf 7822257249148155150376) (lf 106114751783085) (lf 106114751783085)) (node (lf 14698586323) (lf 9445804903823055896596) (lf 14698586323) (lf 14698586323)) (lf 2056315)) (node (node (lf 88520954912905) (lf 116561319559252) (lf 88520954912905) (lf 88520954912905)) (node (lf 1548349) (lf 96766150443016) (lf 1548349) (lf 1548349)) (node (lf 14967087323) (lf 8117450185926272122912) (lf 14967087323) (lf 14967087323)) (lf 2105473)) (node (node (lf 10625612834976808796184) (lf 102266258800686) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 1581121) (lf 103363488743436) (lf 1581121) (lf 1581121)) (node (lf 1603345246266892386) (lf 9445669822222513602628) (lf 1603345246266892386) (lf 1603345246266892386)) (lf 3277089))) (node (node (node (lf 4764803079) (lf 3244397) (lf 4764803079) (lf 4764803079)) (node (lf 7315365933) (lf 6641611578635998052380) (lf 7315365933) (lf 7315365933)) (node (lf 14027399305) (lf 140747018862606) (lf 14027399305) (lf 14027399305)) (lf 8657936433)) (node (node (lf 83417800140907063963435012) (lf 810731505138958360) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12416622741) (lf 864785692898099244) (lf 12416622741) (lf 12416622741)) (node (lf 121510330785989) (lf 1441840) (lf 121510330785989) (lf 121510330785989)) (lf 70926889607261)) (node (node (lf 51129505521677) (lf 105563317338136) (lf 51129505521677) (lf 51129505521677)) (node (lf 68723839311901) (lf 8781370829800298774536) (lf 68723839311901) (lf 68723839311901)) (node (lf 12839492374438441861148) (lf 140748226822176) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 70926889394241)) (node (node (lf 1368227) (lf 109964048269376) (lf 1368227) (lf 1368227)) (node (lf 106115691323553) (lf 8191147079233580695564) (lf 106115691323553) (lf 106115691323553)) (node (lf 131407143297191) (lf 114362497499206) (lf 131407143297191) (lf 131407143297191)) (lf 3522869))) (node (node (node (lf 9740061028098481635332) (lf 3506553) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1062952877965025420) (lf 9150422815860589019164) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 14027432133) (lf 87970862596116) (lf 14027432133) (lf 14027432133)) (lf 2056403)) (node (node (lf 7822230220957885309074) (lf 954870333855924252) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1515577) (lf 9297996781644673400884) (lf 1515577) (lf 1515577)) (node (lf 1540282755446259734) (lf 120959567364166) (lf 1540282755446259734) (lf 1540282755446259734)) (lf 139105067180221)) (node (node (lf 846764701413179532) (lf 138548935098396) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 139101174472885) (lf 108860778528776) (lf 139101174472885) (lf 139101174472885)) (node (lf 52232909938719) (lf 120958090969136) (lf 52232909938719) (lf 52232909938719)) (lf 3195139)) (node (node (lf 15369347205) (lf 136353804124246) (lf 15369347205) (lf 15369347205)) (node (lf 9445602264933595480224) (lf 114358605185036) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 15906726115) (lf 8707854109065387671632) (lf 15906726115) (lf 15906726115)) (lf 3195205))))) (node (node (node (node (node (lf 286725) (lf 3211591) (lf 286725) (lf 286725)) (node (lf 1026919682362589316) (lf 16643981408) (lf 1026919682362589316) (lf 1026919682362589316)) (node (lf 1614019) (lf 8707854071681992327180) (lf 1614019) (lf 1614019)) (node (lf 7315742821) (lf 129756331606096) (lf 7315742821) (lf 7315742821))) (node (node (lf 92919001325703) (lf 3391869) (lf 92919001325703) (lf 92919001325703)) (node (lf 3154436111) (lf 9298023790048298139676) (lf 3154436111) (lf 3154436111)) (node (lf 15906480325) (lf 8781442893991406600212) (lf 15906480325) (lf 15906480325)) (lf 8121131109)) (node (node (lf 1677910035) (lf 1144021518205829148) (lf 1677910035) (lf 1677910035)) (node (lf 4362543145) (lf 9150539925943575281722) (lf 4362543145) (lf 4362543145)) (node (lf 14430036119) (lf 140750776959046) (lf 14430036119) (lf 14430036119)) (lf 141304224653501)) (node (node (lf 8117414157133615890572) (lf 109961766567966) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 139100905971869) (lf 8191345235418162102280) (lf 139100905971869) (lf 139100905971869)) (node (lf 139652943790294) (lf 129754184122416) (lf 139652943790294) (lf 139652943790294)) (lf 3547567))) (node (node (node (lf 1335435) (lf 3359063) (lf 1335435) (lf 1335435)) (node (lf 15503515783) (lf 6346391615862070296604) (lf 15503515783) (lf 15503515783)) (node (lf 8412670172895966150788) (lf 107761669537806) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1135037413930598572) (lf 140753327095916) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1206988891270258692) (lf 13087604776) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 1071961176664227982) (lf 9298185919634883772444) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6510223433) (lf 8707854076080038838292) (lf 6510223433) (lf 6510223433)) (lf 16443547861)) (node (node (lf 18143619768329) (lf 963875882702389312) (lf 18143619768329) (lf 18143619768329)) (node (lf 9150449853405299277976) (lf 9445363544462503018504) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 117661972889752) (lf 1933420) (lf 117661972889752) (lf 117661972889752)) (lf 141304358887647)) (node (node (lf 999903581619609742) (lf 98967589650476) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 12953575611) (lf 9445372553860781031436) (lf 12953575611) (lf 12953575611)) (node (lf 12987084341976450596896) (lf 7674737355146901635140) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3326223))) (node (node (node (lf 13221568645) (lf 3490145) (lf 13221568645) (lf 13221568645)) (node (lf 828759099802173576) (lf 9371702679952213475356) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 40136939708425) (lf 7674737325460087685134) (lf 40136939708425) (lf 40136939708425)) (lf 131407344877742)) (node (node (lf 1204243) (lf 1138784) (lf 1204243) (lf 1204243)) (node (lf 97318457409704) (lf 6641611587432091074604) (lf 97318457409704) (lf 97318457409704)) (node (lf 8043744303020015894674) (lf 120957017227296) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 17114833147)) (node (node (lf 12416393365) (lf 1144031966183538774) (lf 12416393365) (lf 12416393365)) (node (lf 33539064504365) (lf 130851011411976) (lf 33539064504365) (lf 33539064504365)) (node (lf 1126021967399051474) (lf 8191291205416773091360) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 8658083961)) (node (node (lf 106113677910169) (lf 109963242962996) (lf 106113677910169) (lf 106113677910169)) (node (lf 70922862567457) (lf 1146892) (lf 70922862567457) (lf 70922862567457)) (node (lf 15369789637) (lf 9445723865418042146884) (lf 15369789637) (lf 15369789637)) (lf 3457321))) (node (node (node (lf 10134560903) (lf 3482023) (lf 10134560903) (lf 10134560903)) (node (lf 59927477723149) (lf 8412499009715336232988) (lf 59927477723149) (lf 59927477723149)) (node (lf 1486246157188972610) (lf 107762072190996) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 1007733)) (node (node (lf 99516339626131) (lf 1035911486507892760) (lf 99516339626131) (lf 99516339626131)) (node (lf 1098981675520925844) (lf 1116987273641721900) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 14832803989) (lf 1540156) (lf 14832803989) (lf 14832803989)) (lf 68726792364093)) (node (node (lf 51131384569869) (lf 95667980976156) (lf 51131384569869) (lf 51131384569869)) (node (lf 95509714830349899919622172) (lf 103363220307976) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 1135028616763703500) (lf 7674728336952530599984) (lf 1135028616763703500) (lf 1135028616763703500)) (lf 141304359002361)) (node (node (lf 12148121763) (lf 117661166649416) (lf 12148121763) (lf 12148121763)) (node (lf 141300197728441) (lf 103363488743436) (lf 141300197728441) (lf 141300197728441)) (node (lf 1071983720075411622) (lf 8781641079862801956934) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3522871)))) (node (node (node (node (lf 548899) (lf 3162443) (lf 548899) (lf 548899)) (node (lf 2751782947) (lf 138553766936676) (lf 2751782947) (lf 2751782947)) (node (lf 1613893) (lf 9445732841830971326476) (lf 1613893) (lf 1613893)) (node (lf 8389501029) (lf 122060555403356) (lf 8389501029) (lf 8389501029))) (node (node (lf 756688309476966532) (lf 3359103) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 97318524477583) (lf 9150539909450900865052) (lf 97318524477583) (lf 97318524477583)) (node (lf 15906480269) (lf 8781496937186935144468) (lf 15906480269) (lf 15906480269)) (lf 8389566549)) (node (node (lf 10268893331) (lf 963865987097739310) (lf 10268893331) (lf 10268893331)) (node (lf 8120639529) (lf 1144019866924875840) (lf 8120639529) (lf 8120639529)) (node (lf 999917328870719638) (lf 129756331606096) (lf 999917328870719638) (lf 999917328870719638)) (lf 139104127525053)) (node (node (lf 52229017165839) (lf 136350046027806) (lf 52229017165839) (lf 52229017165839)) (node (lf 9298023808194401697948) (lf 9445723832432693313544) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1144036915530088606) (lf 107764756545596) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 3227913))) (node (node (node (lf 1597603) (lf 3490135) (lf 1597603) (lf 1597603)) (node (lf 10920724719606218145800) (lf 711654509474201628) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 98531217785703672605851654) (lf 6936696425724523053070) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1135037413527748780)) (node (node (lf 918828892453707914) (lf 13087653934) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 3288719405) (lf 9372080982320913285148) (lf 3288719405) (lf 3288719405)) (node (lf 14027423944) (lf 8707863083279293595668) (lf 14027423944) (lf 14027423944)) (lf 206716776947828)) (node (node (lf 10330428900450345598996) (lf 1144019867797536832) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1414197357364871227) (lf 6936642379230459625480) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 136353670561944) (lf 140753461313646) (lf 136353670561944) (lf 136353670561944)) (lf 140204578824383)) (node (node (lf 53328528793629) (lf 116559775957036) (lf 53328528793629) (lf 53328528793629)) (node (lf 12819325103) (lf 8117234002149041668108) (lf 12819325103) (lf 12819325103)) (node (lf 15504023779) (lf 8781541999571487998020) (lf 15504023779) (lf 15504023779)) (lf 3375385))) (node (node (node (lf 1220741) (lf 3424613) (lf 1220741) (lf 1220741)) (node (lf 1342130966965370924) (lf 7084324429206577840156) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 13490512069) (lf 9445669792535699652622) (lf 13490512069) (lf 13490512069)) (lf 8657952877)) (node (node (lf 115458788458643) (lf 15436636262) (lf 115458788458643) (lf 115458788458643)) (node (lf 1482805) (lf 6862999537914772619308) (lf 1482805) (lf 1482805)) (node (lf 64327672045637) (lf 130852622024736) (lf 64327672045637) (lf 64327672045637)) (lf 17114816747)) (node (node (lf 12416393353) (lf 138547794247776) (lf 12416393353) (lf 12416393353)) (node (lf 68723570860077) (lf 7231844327605877866504) (lf 68723570860077) (lf 68723570860077)) (node (lf 51133398294557) (lf 8707854082677108604960) (lf 51133398294557) (lf 51133398294557)) (lf 8658083905)) (node (node (lf 864779649745649816) (lf 109963645616186) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 96718788228421268288241696) (lf 6936696424625011425292) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16443547845) (lf 9445732872617296904260) (lf 16443547845) (lf 16443547845)) (lf 3195179))) (node (node (node (lf 11208351879) (lf 3506547) (lf 11208351879) (lf 11208351879)) (node (lf 103915728511117) (lf 6862999529118679597084) (lf 103915728511117) (lf 103915728511117)) (node (lf 1679499) (lf 122055723565076) (lf 1679499) (lf 1679499)) (lf 1007699)) (node (node (lf 99516339658901) (lf 774704907143184412) (lf 99516339658901) (lf 99516339658901)) (node (lf 1564857) (lf 810743596881182766) (lf 1564857) (lf 1564857)) (node (lf 134705007206597) (lf 114362363281476) (lf 134705007206597) (lf 134705007206597)) (lf 114852675792889672121417788)) (node (node (lf 103914654638221) (lf 109961632350236) (lf 103914654638221) (lf 103914654638221)) (node (lf 106115557187741) (lf 8117450172732132589576) (lf 106115557187741) (lf 106115557187741)) (node (lf 9298154428528259072156) (lf 8781532981377116962864) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 141304291885304)) (node (node (lf 11611218053) (lf 136352864600136) (lf 11611218053) (lf 11611218053)) (node (lf 106115288670369) (lf 9445615748240659480588) (lf 106115288670369) (lf 106115288670369)) (node (lf 8255283307) (lf 8781650087062056714310) (lf 8255283307) (lf 8255283307)) (lf 3309885)))) (node (node (node (node (lf 1204357) (lf 3211601) (lf 1204357) (lf 1204357)) (node (lf 11342766243) (lf 6198808653873847435288) (lf 11342766243) (lf 11342766243)) (node (lf 11953940559313576148996) (lf 8781713105571002810380) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 13429788191944845590572) (lf 130856648556636) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 900812294652502150) (lf 3539327) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 131403519221903) (lf 9150548916650155622428) (lf 131403519221903) (lf 131403519221903)) (node (lf 5436465167) (lf 9445615752638705991700) (lf 5436465167) (lf 5436465167)) (lf 7852433461)) (node (node (lf 10671546515) (lf 1135006071473012788) (lf 10671546515) (lf 10671546515)) (node (lf 12416622745) (lf 1144050653250650208) (lf 12416622745) (lf 12416622745)) (node (lf 16711868617) (lf 1802332) (lf 16711868617) (lf 16711868617)) (lf 9335178535360133824700)) (node (node (lf 105014166282383) (lf 95668786282536) (lf 105014166282383) (lf 105014166282383)) (node (lf 1564735) (lf 9445732839631948070920) (lf 1564735) (lf 1564735)) (node (lf 70925010329681) (lf 108864268189756) (lf 70925010329681) (lf 70925010329681)) (lf 3244301))) (node (node (node (lf 1409359877) (lf 3277149) (lf 1409359877) (lf 1409359877)) (node (lf 1333096279248805896) (lf 9371657643955939688476) (lf 1333096279248805896) (lf 1333096279248805896)) (node (lf 127008023044231) (lf 96766553096206) (lf 127008023044231) (lf 127008023044231)) (lf 7449960495)) (node (node (lf 1216014782356905990) (lf 13087752250) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 3288703017) (lf 7379472340983537303592) (lf 3288703017) (lf 3288703017)) (node (lf 6107603027) (lf 140747421515796) (lf 6107603027) (lf 6107603027)) (lf 17249018101)) (node (node (lf 88520954929289) (lf 1135017070347386952) (lf 88520954929289) (lf 88520954929289)) (node (lf 137451705696443) (lf 8117233999950018412552) (lf 137451705696443) (lf 137451705696443)) (node (lf 8255152219) (lf 103364830920736) (lf 8255152219) (lf 8255152219)) (lf 1153061709118423230)) (node (node (lf 53328528777241) (lf 136350985551916) (lf 53328528777241) (lf 53328528777241)) (node (lf 17114325167) (lf 9445399575458545303564) (lf 17114325167) (lf 17114325167)) (node (lf 1876069) (lf 114362363281476) (lf 1876069) (lf 1876069)) (lf 3440927))) (node (node (node (lf 1006706695) (lf 3424615) (lf 1006706695) (lf 1006706695)) (node (lf 3288702989) (lf 9150359765465805717532) (lf 3288702989) (lf 3288702989)) (node (lf 13490512009) (lf 9445732842930482954254) (lf 13490512009) (lf 13490512009)) (lf 8657952817)) (node (node (lf 46731190542357) (lf 16913031292) (lf 46731190542357) (lf 46731190542357)) (node (lf 1387172460663054356) (lf 7084387488397454164012) (lf 1387172460663054356) (lf 1387172460663054356)) (node (lf 14832804051) (lf 114361021104176) (lf 14832804051) (lf 14832804051)) (lf 16846119099)) (node (node (lf 33537319477269) (lf 85772107743256) (lf 33537319477269) (lf 33537319477269)) (node (lf 68723839311925) (lf 8191075019440519381000) (lf 68723839311925) (lf 68723839311925)) (node (lf 68725718556701) (lf 9445732852826087604256) (lf 68725718556701) (lf 68725718556701)) (lf 70926889590849)) (node (node (lf 1335331) (lf 126456320278586) (lf 1335331) (lf 1335331)) (node (lf 106115691421873) (lf 8191075021639542636556) (lf 106115691421873) (lf 106115691421873)) (node (lf 1612349146651181094) (lf 8781713136357328388164) (lf 1612349146651181094) (lf 1612349146651181094)) (lf 3391797))) (node (node (node (lf 7305658333200028598407) (lf 3424633) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15906349229) (lf 7822257242551085383708) (lf 15906349229) (lf 15906349229)) (node (lf 1794187) (lf 6936696429023057936404) (lf 1794187) (lf 1794187)) (lf 2007267)) (node (node (lf 117110136348821) (lf 878300893853155356) (lf 117110136348821) (lf 117110136348821)) (node (lf 1564823) (lf 1144009971320225838) (lf 1564823) (lf 1564823)) (node (lf 1761367) (lf 129755526299716) (lf 1761367) (lf 1761367)) (lf 141304224768221)) (node (node (lf 121506572181645) (lf 125354795368476) (lf 121506572181645) (lf 121506572181645)) (node (lf 139100906021021) (lf 7674737322161552801800) (lf 139100906021021) (lf 139100906021021)) (node (lf 69825498701911) (lf 8191291214212866113584) (lf 69825498701911) (lf 69825498701911)) (lf 141304291852480)) (node (node (lf 15369314437) (lf 125358553464916) (lf 15369314437) (lf 15369314437)) (node (lf 7121298999747529801888) (lf 9445624755439914237964) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 909419) (lf 8781713137456840015942) (lf 909419) (lf 909419)) (lf 3522881)))) (node (node (node (node (lf 1204359) (lf 3375445) (lf 1204359) (lf 1204359)) (node (lf 11745419427) (lf 6641611576436974796824) (lf 11745419427) (lf 11745419427)) (node (lf 125908377247941) (lf 8117234003248553295886) (lf 125908377247941) (lf 125908377247941)) (node (lf 139104127590573) (lf 140752387571806) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1155085) (lf 13087506460) (lf 1155085) (lf 1155085)) (node (lf 1071961176731410598) (lf 1116978477548699676) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 7449862223) (lf 9445624759837960749076) (lf 7449862223) (lf 7449862223)) (lf 16712114357)) (node (node (lf 14429642887) (lf 963872584167505978) (lf 14429642887) (lf 14429642887)) (node (lf 16711688377) (lf 8117197971152999383048) (lf 16711688377) (lf 16711688377)) (node (lf 14295834777) (lf 1818718) (lf 14295834777) (lf 14295834777)) (lf 14093889002893577404478)) (node (node (lf 122608365592719) (lf 117659019165736) (lf 122608365592719) (lf 122608365592719)) (node (lf 4228341791) (lf 8781713103371979554824) (lf 4228341791) (lf 4228341791)) (node (lf 53332555735073) (lf 122058407919676) (lf 53332555735073) (lf 53332555735073)) (lf 3162383))) (node (node (node (lf 4630683653) (lf 3211615) (lf 4630683653) (lf 4630683653)) (node (lf 12416589993) (lf 7084306414808068325404) (lf 12416589993) (lf 12416589993)) (node (lf 8486466154191170060422) (lf 7305793436785970806798) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 69826438291503)) (node (node (lf 86871016292486) (lf 13423370312) (lf 86871016292486) (lf 86871016292486)) (node (lf 106114751783081) (lf 864783493874843688) (lf 106114751783081) (lf 106114751783081)) (node (lf 14295916691) (lf 96767761055776) (lf 14295916691) (lf 14295916691)) (lf 8523849851)) (node (node (lf 101715631349909) (lf 117657073090646) (lf 101715631349909) (lf 101715631349909)) (node (lf 35738222026805) (lf 107761266884616) (lf 35738222026805) (lf 35738222026805)) (node (lf 14832853203) (lf 107762877497376) (lf 14832853203) (lf 14832853203)) (lf 70927023841401)) (node (node (lf 10625756950164884652056) (lf 105564793733166) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 35738356162593) (lf 107761535320076) (lf 35738356162593) (lf 35738356162593)) (node (lf 1603340847750594628) (lf 8191345268403510935620) (lf 1603340847750594628) (lf 1603340847750594628)) (lf 3326241))) (node (node (node (lf 1543626759) (lf 3309933) (lf 1543626759) (lf 1543626759)) (node (lf 7315234829) (lf 6862972507520915324956) (lf 7315234829) (lf 7315234829)) (node (lf 936859236700815496) (lf 8781713106670514438158) (lf 936859236700815496) (lf 936859236700815496)) (lf 7315529777)) (node (node (lf 83418980732527781374738436) (lf 837753102903230488) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12685058197) (lf 9298023798844391161900) (lf 12685058197) (lf 12685058197)) (node (lf 121510330785941) (lf 129754184122416) (lf 121510330785941) (lf 121510330785941)) (lf 70926889492573)) (node (node (lf 51131384602653) (lf 136349643374616) (lf 51131384602653) (lf 51131384602653)) (node (lf 33538661785629) (lf 7305703361494888349704) (lf 33538661785629) (lf 33538661785629)) (node (lf 12839492372788973043740) (lf 8781713116566119088160) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 8658034785)) (node (node (lf 1859747) (lf 12885688384) (lf 1859747) (lf 1859747)) (node (lf 141300197744817) (lf 96766418878476) (lf 141300197744817) (lf 141300197744817)) (node (lf 130857387704518) (lf 8781587036667273412678) (lf 130857387704518) (lf 130857387704518)) (lf 3359031))) (node (node (node (lf 9740205143286557491204) (lf 3539321) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1433647) (lf 9297996768450533867548) (lf 1433647) (lf 1433647)) (node (lf 14832771277) (lf 8707583860102396117012) (lf 14832771277) (lf 14832771277)) (lf 1859795)) (node (node (lf 7822230218758660702340) (lf 107212853477404) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4362543157) (lf 864790090944610356) (lf 4362543157) (lf 4362543157)) (node (lf 14967038163) (lf 122059079008326) (lf 14967038163) (lf 14967038163)) (lf 141304224719085)) (node (node (lf 990879889489035404) (lf 139648446742556) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 106115557073053) (lf 8707754990291166740488) (lf 106115557073053) (lf 106115557073053)) (node (lf 69825364418591) (lf 8707854091473201627184) (lf 69825364418591) (lf 69825364418591)) (lf 3252619)) (node (node (lf 15369412741) (lf 138552827412566) (lf 15369412741) (lf 15369412741)) (node (lf 9445602264933327044768) (lf 8707800028486463782924) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 16846266603) (lf 9445723872015111913552) (lf 16846266603) (lf 16846266603)) (lf 3227973))))) (node (node (node (node (node (lf 155655) (lf 3227975) (lf 155655) (lf 155655)) (node (lf 1026919682631024772) (lf 16912449632) (lf 1026919682631024772) (lf 1026919682631024772)) (node (lf 1630403) (lf 9445723834631716569100) (lf 1630403) (lf 1630403)) (node (lf 8389501035) (lf 130855843250256) (lf 8389501035) (lf 8389501035))) (node (node (lf 110511187370119) (lf 3416479) (lf 110511187370119) (lf 110511187370119)) (node (lf 4228243471) (lf 9371810766343270563868) (lf 4228243471) (lf 4228243471)) (node (lf 13758931085) (lf 8117414150532183326740) (lf 13758931085) (lf 13758931085)) (lf 8121131093)) (node (node (lf 2080579607) (lf 783713205909569566) (lf 2080579607) (lf 2080579607)) (node (lf 4362543129) (lf 900825485033406528) (lf 4362543129) (lf 4362543129)) (node (lf 122609976631495) (lf 120960238452816) (lf 122609976631495) (lf 122609976631495)) (lf 141304224522429)) (node (node (lf 1302559) (lf 117658348077086) (lf 1302559) (lf 1302559)) (node (lf 139100905906333) (lf 120955406614536) (lf 139100905906333) (lf 139100905906333)) (node (lf 122610177982622) (lf 130853695766576) (lf 122610177982622) (lf 122610177982622)) (lf 3383707))) (node (node (node (lf 1597579) (lf 3408215) (lf 1597579) (lf 1597579)) (node (lf 8486285992611741450374) (lf 6862900449926877265948) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1630279) (lf 1163278) (lf 1630279) (lf 1630279)) (node (lf 1067481769849749676) (lf 140753461313646) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 774704907278172292) (lf 11543863340) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1450033) (lf 9371972895929856196636) (lf 1450033) (lf 1450033)) (node (lf 1513262256791076936) (lf 8781641052375011262484) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 16443547829)) (node (node (lf 18143619751945) (lf 105562445185088) (lf 18143619751945) (lf 18143619751945)) (node (lf 1531963) (lf 78074452492296) (lf 1531963) (lf 1531963)) (node (lf 136353804877976) (lf 1949806) (lf 136353804877976) (lf 136353804877976)) (lf 141304358887615)) (node (node (lf 999903581552427150) (lf 102266124582956) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 12953575599) (lf 81373255860236) (lf 12953575599) (lf 12953575599)) (node (lf 12987084341976316379168) (lf 8117459212916736180292) (lf 12987084341976316379168) (lf 12987084341976316379168)) (lf 3227925))) (node (node (node (lf 10000375941) (lf 3514795) (lf 10000375941) (lf 10000375941)) (node (lf 3154485283) (lf 6420241642551826022428) (lf 3154485283) (lf 3154485283)) (node (lf 44535120453641) (lf 8191246159524894654478) (lf 44535120453641) (lf 44535120453641)) (lf 139654017663150)) (node (node (lf 10134659219) (lf 786499) (lf 10134659219) (lf 10134659219)) (node (lf 105564995961004) (lf 7084333445201925619756) (lf 105564995961004) (lf 105564995961004)) (node (lf 1744981) (lf 122056528871456) (lf 1744981) (lf 1744981)) (lf 16980599019)) (node (node (lf 101715631349897) (lf 125357412614240) (lf 101715631349897) (lf 101715631349897)) (node (lf 33539064504349) (lf 140746616209416) (lf 33539064504349) (lf 33539064504349)) (node (lf 1810525) (lf 114359947362336) (lf 1810525) (lf 1810525)) (lf 70927023808609)) (node (node (lf 106113677893785) (lf 12080382004) (lf 106113677893785) (lf 106113677893785)) (node (lf 35737953509409) (lf 129751768203276) (lf 35737953509409) (lf 35737953509409)) (node (lf 134706081079493) (lf 122058944790596) (lf 134706081079493) (lf 134706081079493)) (lf 3506473))) (node (node (node (lf 11208302727) (lf 3391859) (lf 11208302727) (lf 11208302727)) (node (lf 12685025453) (lf 9150368772665060474908) (lf 12685025453) (lf 12685025453)) (node (lf 1679555) (lf 108861583835156) (lf 1679555) (lf 1679555)) (lf 958563)) (node (node (lf 117108525670547) (lf 1134990678310223896) (lf 117108525670547) (lf 117108525670547)) (node (lf 516153) (lf 1135001672419639340) (lf 516153) (lf 516153)) (node (lf 16443416773) (lf 129754989428796) (lf 16443416773) (lf 16443416773)) (lf 114852675792889672658419804)) (node (node (lf 88521223348365) (lf 98966515908636) (lf 88521223348365) (lf 88521223348365)) (node (lf 95509714816837451367415836) (lf 8781496930589865377800) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 995415378645057692) (lf 8117450194722365145136) (lf 995415378645057692) (lf 995415378645057692)) (lf 141304359002305)) (node (node (lf 15369347235) (lf 13422559304) (lf 15369347235) (lf 15369347235)) (node (lf 106115557105825) (lf 7674728317161321299980) (lf 106115557105825) (lf 106115557105825)) (node (lf 1925227) (lf 9445723866517553774662) (lf 1925227) (lf 1925227)) (lf 3359035)))) (node (node (node (node (lf 9518817198302440767492) (lf 3195211) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 3154452519) (lf 138555109113976) (lf 3154452519) (lf 3154452519)) (node (lf 55531042054213) (lf 129751768203276) (lf 55531042054213) (lf 55531042054213)) (node (lf 7315693613) (lf 8781650099156684619868) (lf 7315693613) (lf 7315693613))) (node (node (lf 900803497552822404) (lf 3383707) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 131403519221927) (lf 9298113862040845713436) (lf 131403519221927) (lf 131403519221927)) (node (lf 5436465223) (lf 8117450179329202356244) (lf 5436465223) (lf 5436465223)) (lf 8389566517)) (node (node (lf 10671562903) (lf 864790093830291508) (lf 10671562903) (lf 10671562903)) (node (lf 8120639513) (lf 9372062987713613070400) (lf 8120639513) (lf 8120639513)) (node (lf 14430150857) (lf 130855843250256) (lf 14430150857) (lf 14430150857)) (lf 9445872513900345131228)) (node (node (lf 10551960982613844549654) (lf 138549069316126) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 9298023808194401632412) (lf 122054918258696) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 53332690051153) (lf 8707746011679214305340) (lf 53332690051153) (lf 53332690051153)) (lf 3326217))) (node (node (node (lf 7158066364012550996100) (lf 3359067) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1333096279248805926) (lf 8412426952121298173980) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 98531217821735768159698950) (lf 8117288046444081840142) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1957999)) (node (node (lf 7527046286980775231620) (lf 12080734260) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3288719401) (lf 7822176178857304195102) (lf 3288719401) (lf 3288719401)) (node (lf 1712332) (lf 9445732846229017837588) (lf 1712332) (lf 1712332)) (lf 1693423836756607032)) (node (node (lf 88520954929301) (lf 109960491696200) (lf 88520954929301) (lf 88520954929301)) (node (lf 138001528627387) (lf 7231790284410349322248) (lf 138001528627387) (lf 138001528627387)) (node (lf 1794139) (lf 96767761055776) (lf 1794139) (lf 1794139)) (lf 140203773386943)) (node (node (lf 35736342749209) (lf 117659287601196) (lf 35736342749209) (lf 35736342749209)) (node (lf 12819325087) (lf 81373255860236) (lf 12819325087) (lf 12819325087)) (node (lf 15772475619) (lf 9445624786226239815748) (lf 15772475619) (lf 15772475619)) (lf 3490073))) (node (node (node (lf 13221666949) (lf 3457381) (lf 13221666949) (lf 13221666949)) (node (lf 1342130966965354530) (lf 7822194192156302082076) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 110514274869385) (lf 120955809267726) (lf 110514274869385) (lf 110514274869385)) (lf 7449976913)) (node (node (lf 1220629) (lf 16644137080) (lf 1220629) (lf 1220629)) (node (lf 1387141674337476628) (lf 7084360466799689891884) (lf 1387141674337476628) (lf 1387141674337476628)) (node (lf 51132995510293) (lf 140748226822176) (lf 51132995510293) (lf 51132995510293)) (lf 17114816731)) (node (node (lf 6789122479188201341064) (lf 138551552344160) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 68723570860061) (lf 7305631303900850290696) (lf 68723570860061) (lf 68723570860061)) (node (lf 68725987057749) (lf 9445723845626832846880) (lf 68725987057749) (lf 68725987057749)) (lf 70927023611969)) (node (node (lf 105563922088092) (lf 116560715481146) (lf 105563922088092) (lf 105563922088092)) (node (lf 96718788228421268288176160) (lf 7231844329804901122060) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1099008066820260036) (lf 129755526299716) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3244331))) (node (node (node (lf 13355835527) (lf 3252619) (lf 13355835527) (lf 13355835527)) (node (lf 130304812916909) (lf 7084360458003596869660) (lf 130304812916909) (lf 130304812916909)) (node (lf 1794243) (lf 1212436) (lf 1794243) (lf 1794243)) (lf 811091)) (node (node (lf 117108525703317) (lf 878296495806578716) (lf 117108525703317) (lf 117108525703317)) (node (lf 1515687) (lf 864786792409727022) (lf 1515687) (lf 1515687)) (node (lf 121510330671253) (lf 120959433146436) (lf 121510330671253) (lf 121510330671253)) (lf 114852565098911132447113276)) (node (node (lf 121506840682637) (lf 116558702215196) (lf 121506840682637) (lf 121506840682637)) (node (lf 139101174472891) (lf 107761266884616) (lf 139101174472891) (lf 139101174472891)) (node (lf 1135028616360984732) (lf 108863462883376) (lf 1135028616360984732) (lf 1135028616360984732)) (lf 1157564759124410560)) (node (node (lf 15369347241) (lf 138551887888456) (lf 15369347241) (lf 15369347241)) (node (lf 141300197695665) (lf 7674737324360576057356) (lf 141300197695665) (lf 141300197695665)) (node (lf 893035) (lf 129755660517446) (lf 893035) (lf 893035)) (lf 3350935)))) (node (node (node (node (lf 1335429) (lf 3244369) (lf 1335429) (lf 1335429)) (node (lf 11745435815) (lf 6346436649659320827928) (lf 11745435815) (lf 11745435815)) (node (lf 11953940565910645915652) (lf 9445795892225754628108) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 139104127639781) (lf 140752253354076) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 900812294652502148) (lf 10201686040) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 131403384938639) (lf 9298122869240100470812) (lf 131403384938639) (lf 131403384938639)) (node (lf 6375989319) (lf 8191246162823429537812) (lf 6375989319) (lf 6375989319)) (lf 16980582645)) (node (node (lf 14429642899) (lf 1144013270727770164) (lf 14429642899) (lf 14429642899)) (node (lf 16711622837) (lf 5903588682303826657288) (lf 16711622837) (lf 16711622837)) (node (lf 14430052505) (lf 129757136912476) (lf 14430052505) (lf 14430052505)) (lf 9445872510601273245884)) (node (node (lf 122606352326799) (lf 102265856147496) (lf 122606352326799) (lf 122606352326799)) (node (lf 4362592315) (lf 129751499767816) (lf 4362592315) (lf 4362592315)) (node (lf 53332689952801) (lf 114361826410556) (lf 53332689952801) (lf 53332689952801)) (lf 3260685))) (node (node (node (lf 4630585349) (lf 3293533) (lf 4630585349) (lf 4630585349)) (node (lf 11879653543) (lf 6346436651858344083484) (lf 11879653543) (lf 11879653543)) (node (lf 1035945575462789314) (lf 7231970431693979353102) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 8523735143)) (node (node (lf 1216014783430647814) (lf 12886040640) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 4362477613) (lf 774711501327269928) (lf 4362477613) (lf 4362477613)) (node (lf 6107619411) (lf 8781713109969049321492) (lf 6107619411) (lf 6107619411)) (lf 17249018041)) (node (node (lf 10805780631) (lf 1144024265844047944) (lf 10805780631) (lf 10805780631)) (node (lf 16778756283) (lf 8191020976244990836744) (lf 16778756283) (lf 16778756283)) (node (lf 8255168603) (lf 7305793446681575456800) (lf 8255168603) (lf 8255168603)) (lf 1153061708313116862)) (node (node (lf 53330676293661) (lf 138550008840236) (lf 53330676293661) (lf 53330676293661)) (node (lf 17114325151) (lf 87970325725196) (lf 17114325151) (lf 17114325151)) (node (lf 59930162520133) (lf 8707800059272789360708) (lf 59930162520133) (lf 59930162520133)) (lf 3178785))) (node (node (node (lf 1543577607) (lf 3457383) (lf 1543577607) (lf 1543577607)) (node (lf 7315267629) (lf 9297933718055750565916) (lf 7315267629) (lf 7315267629)) (node (lf 14027399365) (lf 129751902421006) (lf 14027399365) (lf 14027399365)) (lf 7449747505)) (node (node (lf 46732801155093) (lf 17047249022) (lf 46732801155093) (lf 46732801155093)) (node (lf 12685090997) (lf 9297996777246626889772) (lf 12685090997) (lf 12685090997)) (node (lf 14295916741) (lf 120958090969136) (lf 14295916741) (lf 14295916741)) (lf 9372081034554964132026)) (node (node (lf 51129505521685) (lf 92369177608216) (lf 51129505521685) (lf 51129505521685)) (node (lf 35738221912093) (lf 87970057289736) (lf 35738221912093) (lf 35738221912093)) (node (lf 12839492374438441861204) (lf 129753110380576) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 8658067553)) (node (node (lf 319523) (lf 136351925076026) (lf 319523) (lf 319523)) (node (lf 106115691421857) (lf 87970325725196) (lf 106115691421857) (lf 106115691421857)) (node (lf 131407143526599) (lf 8117504250012521594950) (lf 131407143526599) (lf 131407143526599)) (lf 3424565))) (node (node (node (lf 1122313) (lf 3449251) (lf 1122313) (lf 1122313)) (node (lf 15906218125) (lf 837755299040804892) (lf 15906218125) (lf 15906218125)) (node (lf 1925259) (lf 7231844334202947633172) (lf 1925259) (lf 1925259)) (lf 2007251)) (node (node (lf 6641530511650192507012) (lf 900827138327379996) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1368215) (lf 8486529190285791756334) (lf 1368215) (lf 1368215)) (node (lf 1540282755446358038) (lf 130855037943876) (lf 1540282755446358038) (lf 1540282755446358038)) (lf 141304224768189)) (node (node (lf 121508719730837) (lf 126454307012636) (lf 121508719730837) (lf 121508719730837)) (node (lf 106115557138605) (lf 8117459179931387346952) (lf 106115557138605) (lf 106115557138605)) (node (lf 53332690001951) (lf 114361021104176) (lf 53332690001951) (lf 53332690001951)) (lf 141304157634752)) (node (node (lf 12148121733) (lf 138552693194836) (lf 12148121733) (lf 12148121733)) (node (lf 9445602264933595545776) (lf 8117504218126684389388) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1007723) (lf 9445804931310846591046) (lf 1007723) (lf 1007723)) (lf 3547567)))) (node (node (node (node (lf 1335431) (lf 3391829) (lf 1335431) (lf 1335431)) (node (lf 15503515811) (lf 9371729699350954491928) (lf 15503515811) (lf 15503515811)) (node (lf 7822338331541218279556) (lf 81373390077966) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 130307497500845) (lf 8781713150650979549278) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 147336437276676) (lf 10604339230) (lf 147336437276676) (lf 147336437276676)) (node (lf 1071953480082833550) (lf 1134992876326617116) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 6375989263) (lf 114359142055956) (lf 6375989263) (lf 6375989263)) (lf 16980549861)) (node (node (lf 7895918115861830975622) (lf 1144021520219095098) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12416524441) (lf 8190984947447971807240) (lf 12416524441) (lf 12416524441)) (node (lf 16711852185) (lf 129757271130206) (lf 16711852185) (lf 16711852185)) (lf 14093889002893577273406)) (node (node (lf 855771900802154638) (lf 11275075624) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 8523341883) (lf 6936615359831718608908) (lf 8523341883) (lf 8523341883)) (node (lf 70925010313249) (lf 129754989428796) (lf 70925010313249) (lf 70925010313249)) (lf 3211535))) (node (node (node (lf 9463472261) (lf 3318163) (lf 9463472261) (lf 9463472261)) (node (lf 11879653513) (lf 7822176177757792567324) (lf 11879653513) (lf 11879653513)) (node (lf 1035945575395639430) (lf 7674728318260832927758) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 140203773485287)) (node (node (lf 95667109314694) (lf 14228217940) (lf 95667109314694) (lf 95667109314694)) (node (lf 106114751766697) (lf 9150485872852442087464) (lf 106114751766697) (lf 106114751766697)) (node (lf 14698602707) (lf 103364830920736) (lf 14698602707) (lf 14698602707)) (lf 8389615723)) (node (node (lf 10805780629) (lf 1035945571368353878) (lf 10805780629) (lf 10805780629)) (node (lf 35738222026797) (lf 120955406614536) (lf 35738222026797) (lf 35738222026797)) (node (lf 16846135515) (lf 8707745996286051516448) (lf 16846135515) (lf 16846135515)) (lf 8658083965)) (node (node (lf 10625756967207516225564) (lf 109962840309806) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 35738222010401) (lf 114358605185036) (lf 35738222010401) (lf 35738222010401)) (node (lf 1603345246266892356) (lf 120959433146436) (lf 1603345246266892356) (lf 1603345246266892356)) (lf 3375401))) (node (node (node (lf 2617368583) (lf 3285391) (lf 2617368583) (lf 2617368583)) (node (lf 33538393350157) (lf 7084333436405832597532) (lf 33538393350157) (lf 33538393350157)) (node (lf 745551) (lf 87970862596116) (lf 745551) (lf 745551)) (lf 8657707057)) (node (node (lf 83418980840616371656237060) (lf 864774700667502616) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 16443220149) (lf 9150485875051465343020) (lf 16443220149) (lf 16443220149)) (node (lf 117112149942421) (lf 130853695766576) (lf 117112149942421) (lf 117112149942421)) (lf 70926889492541)) (node (node (lf 33537050976269) (lf 86871887822876) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723570810925) (lf 7674638242969750470664) (lf 68723570810925) (lf 68723570810925)) (node (lf 12839492374438441811996) (lf 103365904662576) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 8658034753)) (node (node (lf 11611218083) (lf 136352327729216) (lf 11611218083) (lf 11611218083)) (node (lf 141300197744801) (lf 8781442889593360089100) (lf 141300197744801) (lf 141300197744801)) (node (lf 130857387704486) (lf 8191345269503022563398) (lf 130857387704486) (lf 130857387704486)) (lf 3408183))) (node (node (node (lf 9740205152082650513412) (lf 3187075) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 3288719375) (lf 9371783744745506291740) (lf 3288719375) (lf 3288719375)) (node (lf 15906513101) (lf 8117360107336654782484) (lf 15906513101) (lf 15906513101)) (lf 137455329886418)) (node (node (lf 7822230220957683957892) (lf 1035935127148740636) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3825639465) (lf 9298023803242437673012) (lf 3825639465) (lf 3825639465)) (node (lf 14430134471) (lf 1622086) (lf 14430134471) (lf 14430134471)) (lf 141304224719069)) (node (node (lf 990895282853224596) (lf 92369580261406) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 139101174472877) (lf 8191291192222633558024) (lf 139101174472877) (lf 139101174472877)) (node (lf 105784551419033653416149022) (lf 8781641067768174051376) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3318163)) (node (node (lf 810742502202294404) (lf 139652339056726) (lf 810742502202294404) (lf 810742502202294404)) (node (lf 9445602263833815416992) (lf 9445669791436188024844) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 16040943843) (lf 122059750096976) (lf 16040943843) (lf 16040943843)) (lf 3260741))))) (node (node (node (node (node (lf 286727) (lf 3342663) (lf 286727) (lf 286727)) (node (lf 1026919682631073924) (lf 17046683744) (lf 1026919682631073924) (lf 1026919682631073924)) (node (lf 1728707) (lf 122055186694156) (lf 1728707) (lf 1728707)) (node (lf 7315742765) (lf 140751448047696) (lf 7315742765) (lf 7315742765))) (node (node (lf 110511187370117) (lf 3441021) (lf 110511187370117) (lf 110511187370117)) (node (lf 7449468943) (lf 954848889352650780) (lf 7449468943) (lf 7449468943)) (node (lf 15906611405) (lf 103364025614356) (lf 15906611405) (lf 15906611405)) (lf 8121131061)) (node (node (lf 5838675991) (lf 810734803673841694) (lf 5838675991) (lf 5838675991)) (node (lf 8120705081) (lf 1116998268757999680) (lf 8120705081) (lf 8120705081)) (node (lf 118211661586583) (lf 122059750096976) (lf 118211661586583) (lf 118211661586583)) (lf 139104664527069)) (node (node (lf 18144022421519) (lf 10603986974) (lf 18144022421519) (lf 18144022421519)) (node (lf 7084401006900703232156) (lf 8707854069482969071624) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 139652943790238) (lf 140749300564016) (lf 139652943790238) (lf 139652943790238)) (lf 3178761))) (node (node (node (lf 1335443) (lf 3424599) (lf 1335443) (lf 1335443)) (node (lf 1384489) (lf 7822131141761518780444) (lf 1384489) (lf 1384489)) (node (lf 98531217821735768226848834) (lf 129751902421006) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 1135037413930401964)) (node (node (lf 918820095354028164) (lf 13087637548) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 26941189365801) (lf 9298275991627431346204) (lf 26941189365801) (lf 26941189365801)) (node (lf 14027423944) (lf 9445723839029763080212) (lf 14027423944) (lf 14027423944)) (lf 16443416757)) (node (node (lf 31337759285257) (lf 1116998270033264704) (lf 31337759285257) (lf 31337759285257)) (node (lf 4228358203) (lf 5903624711100845686792) (lf 4228358203) (lf 4228358203)) (node (lf 1117010369560772760) (lf 2097280) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 141304358756543)) (node (node (lf 1318945) (lf 105564659515436) (lf 1318945) (lf 1318945)) (node (lf 12953575583) (lf 5903624713299868942348) (lf 12953575583) (lf 12953575583)) (node (lf 6913040483) (lf 8191246189211708604484) (lf 6913040483) (lf 6913040483)) (lf 3277077))) (node (node (node (lf 1155205) (lf 3375461) (lf 1155205) (lf 1155205)) (node (lf 3959808045) (lf 6641602571436743295004) (lf 3959808045) (lf 3959808045)) (node (lf 44535120437257) (lf 108861181181966) (lf 44535120437257) (lf 44535120437257)) (lf 139654017630382)) (node (node (lf 14161191059) (lf 1597536) (lf 14161191059) (lf 14161191059)) (node (lf 105564995961000) (lf 783720899605282860) (lf 105564995961000) (lf 105564995961000)) (node (lf 51132995625029) (lf 1310752) (lf 51132995625029) (lf 51132995625029)) (lf 16980599003)) (node (node (lf 10805780617) (lf 136348770959456) (lf 10805780617) (lf 10805780617)) (node (lf 68723570860085) (lf 6493974564656153624584) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332555817045) (lf 9445669802431304302624) (lf 53332555817045) (lf 53332555817045)) (lf 70927023808577)) (node (node (lf 864779649745649816) (lf 138550545711156) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 70922862469153) (lf 130851279847436) (lf 70922862469153) (lf 70922862469153)) (node (lf 16443613413) (lf 8707863109667572662340) (lf 16443613413) (lf 16443613413)) (lf 3522857))) (node (node (node (lf 13355786375) (lf 3424627) (lf 13355786375) (lf 13355786375)) (node (lf 11879686285) (lf 9297942725255005323292) (lf 11879686285) (lf 11879686285)) (node (lf 1794253) (lf 114359142055956) (lf 1794253) (lf 1794253)) (lf 958547)) (node (node (lf 117110136283283) (lf 756690508633669660) (lf 117110136283283) (lf 117110136283283)) (node (lf 516135) (lf 1144008871808598060) (lf 516135) (lf 516135)) (node (lf 14295802005) (lf 130854501072956) (lf 14295802005) (lf 14295802005)) (lf 114852675792889672658419772)) (node (node (lf 103914654638229) (lf 102265050841116) (lf 103914654638229) (lf 103914654638229)) (node (lf 95509714830349899516968988) (lf 7305793433487435923464) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 1135028616763703452) (lf 8191237171017337569328) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 141304358969537)) (node (node (lf 15369412771) (lf 125357748158536) (lf 15369412771) (lf 15369412771)) (node (lf 141300197728433) (lf 107761535320076) (lf 141300197728433) (lf 141300197728433)) (node (lf 7449976939) (lf 122059079008326) (lf 7449976939) (lf 7449976939)) (lf 3391803)))) (node (node (node (node (lf 1106053) (lf 3342667) (lf 1106053) (lf 1106053)) (node (lf 6912548903) (lf 139654620758136) (lf 6912548903) (lf 6912548903)) (node (lf 11953940565910847266882) (lf 130851279847436) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 8389500973) (lf 9445732885811436437596) (lf 8389500973) (lf 8389500973))) (node (node (lf 900812293645844612) (lf 3441023) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 105015240155279) (lf 9371900838335818137628) (lf 105015240155279) (lf 105015240155279)) (node (lf 6376005711) (lf 107762072190996) (lf 6376005711) (lf 6376005711)) (lf 7852564565)) (node (node (lf 10268893319) (lf 98965375418420) (lf 10268893319) (lf 10268893319)) (node (lf 12953526453) (lf 9372081002112122585152) (lf 12953526453) (lf 12953526453)) (node (lf 16711868629) (lf 140751448047696) (lf 16711868629) (lf 16711868629)) (lf 9445872513900345000124)) (node (node (lf 88521357582479) (lf 139648580960286) (lf 88521357582479) (lf 88521357582479)) (node (lf 9298010295745849426076) (lf 8707863076682223829000) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 70925010329693) (lf 8781532987974186729532) (lf 70925010329693) (lf 70925010329693)) (lf 3178765))) (node (node (node (lf 1089541) (lf 3178845) (lf 1089541) (lf 1089541)) (node (lf 1333091880732508168) (lf 9150296715071022415900) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 127008023060679) (lf 87970459942926) (lf 127008023060679) (lf 127008023060679)) (lf 7449960551)) (node (node (lf 1171471) (lf 13087703092) (lf 1171471) (lf 1171471)) (node (lf 4362477615) (lf 6420241649148895789096) (lf 4362477615) (lf 4362477615)) (node (lf 1712328) (lf 129752305074196) (lf 1712328) (lf 1712328)) (lf 206716307144760)) (node (node (lf 84122774184073) (lf 109964249792584) (lf 84122774184073) (lf 84122774184073)) (node (lf 12752224443) (lf 7305577260705321746440) (lf 12752224443) (lf 12752224443)) (node (lf 6376104027) (lf 8781442900588476366880) (lf 6376104027) (lf 6376104027)) (lf 1153061709118554334)) (node (node (lf 53328528793625) (lf 11543511084) (lf 53328528793625) (lf 53328528793625)) (node (lf 17114325179) (lf 8707529812508821061644) (lf 17114325179) (lf 17114325179)) (node (lf 15504007331) (lf 8117504248913009967172) (lf 15504007331) (lf 15504007331)) (lf 3522841))) (node (node (node (lf 1613957) (lf 3359079) (lf 1613957) (lf 1613957)) (node (lf 1417261) (lf 774704904257503260) (lf 1417261) (lf 1417261)) (node (lf 14027399367) (lf 122055320911886) (lf 14027399367) (lf 14027399367)) (lf 7449976881)) (node (node (lf 46730922074131) (lf 16644595832) (lf 46730922074131) (lf 46730922074131)) (node (lf 1387172460931514421) (lf 810742497369554988) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 64327135043605) (lf 103365904662576) (lf 64327135043605) (lf 64327135043605)) (lf 17114816699)) (node (node (lf 1286173) (lf 139651063988320) (lf 1286173) (lf 1286173)) (node (lf 35738221977645) (lf 7674566185375712411656) (lf 35738221977645) (lf 35738221977645)) (node (lf 53332555767837) (lf 122056528871456) (lf 53332555767837) (lf 53332555767837)) (lf 8658067577)) (node (node (lf 105563922088088) (lf 12483035194) (lf 105563922088088) (lf 105563922088088)) (node (lf 96718788228421268019740704) (lf 7674566187574735667212) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1892455) (lf 130855037943876) (lf 1892455) (lf 1892455)) (lf 3309867))) (node (node (node (lf 13355901063) (lf 3375481) (lf 13355901063) (lf 13355901063)) (node (lf 130304007577741) (lf 9297969746852769595420) (lf 130304007577741) (lf 130304007577741)) (node (lf 1925315) (lf 129752305074196) (lf 1925315) (lf 1925315)) (lf 1666398940121808978)) (node (node (lf 99516071190661) (lf 783712106397941788) (lf 99516071190661) (lf 99516071190661)) (node (lf 1515671) (lf 1035923578652721198) (lf 1515671) (lf 1515671)) (node (lf 134704470204565) (lf 122058944790596) (lf 134704470204565) (lf 134704470204565)) (lf 114852675792886373586534460)) (node (node (lf 121508719763613) (lf 117658213859356) (lf 121508719763613) (lf 121508719763613)) (node (lf 139100906021045) (lf 8707745983091911983112) (lf 139100906021045) (lf 139100906021045)) (node (lf 1826911) (lf 8781541988576371720240) (lf 1826911) (lf 1826911)) (lf 1157564759124410560)) (node (node (lf 12148088965) (lf 139651399532616) (lf 12148088965) (lf 12148088965)) (node (lf 141300197695649) (lf 108861046964236) (lf 141300197695649) (lf 141300197695649)) (node (lf 7449960547) (lf 130855172161606) (lf 7449960547) (lf 7449960547)) (lf 3375425)))) (node (node (node (node (lf 1597573) (lf 3260753) (lf 1597573) (lf 1597573)) (node (lf 11342766215) (lf 6420241640352802766872) (lf 11342766215) (lf 11342766215)) (node (lf 112713432342661) (lf 81373390077966) (lf 112713432342661) (lf 112713432342661)) (node (lf 130307900350637) (lf 129757271130206) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 1155211) (lf 13087473688) (lf 1155211) (lf 1155211)) (node (lf 131404458745999) (lf 9371909845535072895004) (lf 131404458745999) (lf 131404458745999)) (node (lf 7449731143) (lf 108861583835156) (lf 7449731143) (lf 7449731143)) (lf 16712114405)) (node (node (lf 10671546503) (lf 1144021519816441908) (lf 10671546503) (lf 10671546503)) (node (lf 12953526441) (lf 6493884492663606050824) (lf 12953526441) (lf 12953526441)) (node (lf 16711868569) (lf 130856648556636) (lf 16711868569) (lf 16711868569)) (lf 2089087)) (node (node (lf 122608365609119) (lf 105564391079976) (lf 122608365609119) (lf 122608365609119)) (node (lf 4362592287) (lf 130851011411976) (lf 4362592287) (lf 4362592287)) (node (lf 70925010329633) (lf 120958896275516) (lf 70925010329633) (lf 70925010329633)) (lf 3293453))) (node (node (node (lf 1409392645) (lf 3342685) (lf 1409392645) (lf 1409392645)) (node (lf 11342766217) (lf 6420223628153316507676) (lf 11342766217) (lf 11342766217)) (node (lf 963880284776317062) (lf 8117414147233648443406) (lf 963880284776317062) (lf 963880284776317062)) (lf 7449927727)) (node (node (lf 1216014783430770703) (lf 13087801408) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 4362477609) (lf 783718700582027304) (lf 4362477609) (lf 4362477609)) (node (lf 14430150867) (lf 9445795896623801139220) (lf 14430150867) (lf 14430150867)) (lf 140754200461496)) (node (node (lf 10268893321) (lf 116557561462868) (lf 10268893321) (lf 10268893321)) (node (lf 16778772667) (lf 81372987424776) (lf 16778772667) (lf 16778772667)) (node (lf 12765696389844770185298) (lf 7674728328156437577760) (lf 12765696389844770185298) (lf 12765696389844770185298)) (lf 1148555359906676926)) (node (node (lf 53330676293657) (lf 139649520484396) (lf 53330676293657) (lf 53330676293657)) (node (lf 9371810785588751483038) (lf 96766418878476) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 64328745918533) (lf 8781587035567761784900) (lf 64328745918533) (lf 64328745918533)) (lf 3211553))) (node (node (node (lf 2617319431) (lf 3195245) (lf 2617319431) (lf 2617319431)) (node (lf 4094009357) (lf 9371720694350722990108) (lf 4094009357) (lf 4094009357)) (node (lf 13490495625) (lf 130851414065166) (lf 13490495625) (lf 13490495625)) (lf 8657936465)) (node (node (lf 46732801187861) (lf 878287699444989976) (lf 46732801187861) (lf 46732801187861)) (node (lf 103916265447573) (lf 7379562415175108132908) (lf 103916265447573) (lf 103916265447573)) (node (lf 14295916693) (lf 122057602613296) (lf 14295916693) (lf 14295916693)) (lf 2072701)) (node (node (lf 33537319477261) (lf 98966247473176) (lf 33537319477261) (lf 33537319477261)) (node (lf 68723839311917) (lf 8707583853505326350344) (lf 68723839311917) (lf 68723839311917)) (node (lf 12839366271999406669852) (lf 130852622024736) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 8658067521)) (node (node (lf 811043) (lf 138550948364346) (lf 811043) (lf 811043)) (node (lf 141300197744829) (lf 8117360102938608271372) (lf 141300197744829) (lf 141300197744829)) (node (lf 131407143526567) (lf 8191291226307494019142) (lf 131407143526567) (lf 131407143526567)) (lf 3473717))) (node (node (node (lf 40134926082057) (lf 3473785) (lf 40134926082057) (lf 40134926082057)) (node (lf 130304812884109) (lf 8412553052910864777244) (lf 130304812884109) (lf 130304812884109)) (node (lf 1053962173263921290) (lf 8117288049742616723476) (lf 1053962173263921290) (lf 1053962173263921290)) (lf 2056419)) (node (node (lf 7822122132367603810436) (lf 954848892238331932) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 104465954029718) (lf 7084387492795500675124) (lf 104465954029718) (lf 104465954029718)) (node (lf 1540278906820018198) (lf 140750642741316) (lf 1540278906820018198) (lf 1540278906820018198)) (lf 139105067180253)) (node (node (lf 121508719730829) (lf 136349911810076) (lf 121508719730829) (lf 121508719730829)) (node (lf 106115557138589) (lf 8191246156226359771144) (lf 106115557138589) (lf 106115557138589)) (node (lf 69825498701855) (lf 8191345257408394657840) (lf 69825498701855) (lf 69825498701855)) (lf 3162371)) (node (node (lf 15369412781) (lf 14362083414) (lf 15369412781) (lf 15369412781)) (node (lf 9445602264933595545760) (lf 8191291194421656813580) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16040960235) (lf 120960238452816) (lf 16040960235) (lf 16040960235)) (lf 3178821)))) (node (node (node (node (lf 1597575) (lf 3473749) (lf 1597575) (lf 1597575)) (node (lf 11745419399) (lf 810731502253277208) (lf 11745419399) (lf 11745419399)) (node (lf 8412634141899923931268) (lf 96766553096206) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 139104127393965) (lf 9445804944504986124382) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 147337511018500) (lf 13087522846) (lf 147337511018500) (lf 147337511018500)) (node (lf 1071961176731410574) (lf 1144000075715575836) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 7449731087) (lf 9445669795834234535956) (lf 7449731087) (lf 7449731087)) (lf 16980549845)) (node (node (lf 1253401) (lf 900825487919087680) (lf 1253401) (lf 1253401)) (node (lf 16711622825) (lf 76974940848136) (lf 16711622825) (lf 16711622825)) (node (lf 16711753881) (lf 130856782774366) (lf 16711753881) (lf 16711753881)) (lf 14093889002892771967038)) (node (node (lf 999887088878010510) (lf 136350717116456) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 4228243487) (lf 8190993956846249820172) (lf 4228243487) (lf 4228243487)) (node (lf 70925010214945) (lf 130854501072956) (lf 70925010214945) (lf 70925010214945)) (lf 3244303))) (node (node (node (lf 10000343173) (lf 3342687) (lf 10000343173) (lf 10000343173)) (node (lf 12416524425) (lf 756690505747988508) (lf 12416524425) (lf 12416524425)) (node (lf 1646665) (lf 107761669537806) (lf 1646665) (lf 1646665)) (lf 140203773452463)) (node (node (lf 95668115988618) (lf 14228676692) (lf 95668115988618) (lf 95668115988618)) (node (lf 864788446912544936) (lf 1134999473396383784) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 14430134419) (lf 107762877497376) (lf 14430134419) (lf 14430134419)) (lf 8389615675)) (node (node (lf 101715094446217) (lf 1135024763170685014) (lf 101715094446217) (lf 101715094446217)) (node (lf 35738222026781) (lf 1114120) (lf 35738222026781) (lf 35738222026781)) (node (lf 14967070931) (lf 108862389141536) (lf 14967070931) (lf 14967070931)) (lf 70927023841377)) (node (node (lf 10625756967207516209176) (lf 102266661453876) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 35738221944865) (lf 120955675049996) (lf 35738221944865) (lf 35738221944865)) (node (lf 130307497681093) (lf 8707854102468317904964) (lf 130307497681093) (lf 130307497681093)) (lf 3408169))) (node (node (node (lf 4764852231) (lf 3441009) (lf 4764852231) (lf 4764852231)) (node (lf 59927477755949) (lf 7822203199355556839452) (lf 59927477755949) (lf 59927477755949)) (node (lf 876623) (lf 96766955749396) (lf 876623) (lf 876623)) (lf 1657395038999380016)) (node (node (lf 86321931657363) (lf 83572212629528) (lf 86321931657363) (lf 86321931657363)) (node (lf 134702859460757) (lf 954857685445673004) (lf 134702859460757) (lf 134702859460757)) (node (lf 14832804037) (lf 107764756545596) (lf 14832804037) (lf 14832804037)) (lf 70926889361469)) (node (node (lf 51129237020685) (lf 92369446043676) (lf 51129237020685) (lf 51129237020685)) (node (lf 68723570810909) (lf 8117360100739585015816) (lf 68723570810909) (lf 68723570810909)) (node (lf 139103053766813) (lf 8707709976285125509168) (lf 139103053766813) (lf 139103053766813)) (lf 70926620958785)) (node (node (lf 12148088995) (lf 138551351017536) (lf 12148088995) (lf 12148088995)) (node (lf 106115557171377) (lf 7231970430594467725324) (lf 106115557171377) (lf 106115557171377)) (node (lf 127008761233574) (lf 120959567364166) (lf 127008761233574) (lf 127008761233574)) (lf 3424567))) (node (node (node (lf 9740205152083657170950) (lf 3219847) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 7449485359) (lf 864776896805077020) (lf 7449485359) (lf 7449485359)) (node (lf 14027432077) (lf 8191147083631627206676) (lf 14027432077) (lf 14027432077)) (lf 2007157)) (node (node (lf 7822230220957885309060) (lf 1116978478823964700) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 3825639449) (lf 1135006070466150452) (lf 3825639449) (lf 3825639449)) (node (lf 14967038151) (lf 129755660517446) (lf 14967038151) (lf 14967038151)) (lf 141304224719037)) (node (node (lf 990895282853224588) (lf 94568603549726) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 139101174472861) (lf 114358336749576) (lf 139101174472861) (lf 139101174472861)) (node (lf 105785658228184424664121374) (lf 122057602613296) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3416479)) (node (node (lf 1026919682631073954) (lf 15301640288) (lf 1026919682631073954) (lf 1026919682631073954)) (node (lf 565315) (lf 8191345237617185357836) (lf 565315) (lf 565315)) (node (lf 16846282987) (lf 8781650092559614853200) (lf 16846282987) (lf 16846282987)) (lf 3342661))))))
set_option maxRecDepth 524288 in
private def p30867 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fb43ff4ecb87620a6417a819c8f3f2014436879e8fe71fcc3fa88889cd3069c01280230022006404c8ec9033e16041da819d1cd2230c0db88949d9322740d888c29d8f004400c8ec5828202323eac8750fa91f9644687e49d871a741024ec187620a6275fc1f1070d0dbe1b78e889d7b0aa44544ebb8432177a75ac3a51d693ae63e9889885a3246c1684eb7998e2f0c0ac8d129d430be47508ea7124d3ad610a82bb05313a8617c83171d3a3a84466491f8d0e247a759c45909513ac627f85849d5f134c33e4ead842a0a6248fc301123d3aae01080111d5304f407a4ea7863e3a72749c3b30c85249e74989269d4b0bc417582429d470c7c35b4e939d26230a17cc2f91d431d6c46148238d0a03a4357893b1045393611682e91c9a1ef2749c75f1169333e08480e89227058c643490f82c22efa3ecc46b004a004428885150839176e2d585da8fa7244c487477f90e21dfc3e982d28f071e0c3ec4c5d87521cd24a5c6c30e5d2076442881c9227025c489809702a205545df494186f20c3c49fc6a105c524f60bd8898927722344374231861608c23e1c8630f8524de34386ae8fe31fc4439c87510e524d634e870e92631e0443c492186021a1c490492d867a333a118c23112571abc494c7c310c621da492c30f05c5248e011801103f9248616887d30efe21c4357491f8d5e0b3c48dc8db10e1246648c894b0ea6249248cc7510ebe24a248ac3b50339068e1d3819c833f067c17981a29227330c0af8bb4921f025c62e8c68921b06ec3c887b790fe1eda485c6a10d861c3a472c7830fe5237e1d1832e85f3233417c8785121e237c35b831b0ec2243246fc6950eaa244a42ac0e9041e389c414c82910c6215246ec69711c60bb435b47858d360c5435b42f98046004416582f911ca1ada17cc8a105fa0b2c17c84f308e60264010801105d60bbc18d832111be146407d890b1242249446e80d5020e245449589190d861ccc2b7858501d2067441181a70f0a1eac095491992422494239846b0ac624a42a68ca0922b13cc23987170ae6160c654490b8042004416580fb12321d8449b80d518d9237e190831b1142006400880911236237c483c077167d238e2d585de91bf247c3b0892c91b722143e948d98d9e1cca3edc7850fb60ba217cc90b0d6e0c6c17c851311b50be648586b705f20c8418d88a10032004404888e311b11f0643a87c091b31adc18a83210042004407d88d9121e24dc46f89231259236635b83210a460c5418d82ef05d60264498890d11b21d3408289151d26241a498c01100421adc18a832101f60c6c3b0892111ba247c491c0d51d41213e446884e9217008c34d801111cb1a5c10142f986360be4471c50f11b7248c3b0893a85f3236c18d82f912421d8449b48db862a0c6c4868761121d0be618d82ed05d6228404c88db11c6248c47282f9041a242c151863f0e962502471c8a1126203540108011062a0c8407d831b0032144c0488ea30022006419085130122228449880d500420c5407d87611d4224b246dc8db0042004418a832101f6238a498c3210636246e46e89198ec2237a46dc02100220c5419080fb06360bac1078ea505f2236c472c2eb12360cdc36786c912821d0449f48e380320044471893d01aa144c0488ea11261236e48c88db11ca1b2419b491981aa0c8417580190022144c0488ea1125a24643a683370d9e24d2752c32106360064008892311ba144c06a80911d47247c750c077166d0be634982f9072a0cec17487db0f0a1f441674e9f82560ba472687aa9d3b1a5435b486190c6218274dc6c30cf93a662398099004a008c00c80110b0a39a40e1819c9d2f0ecc39a828d05ed3a560a38090928f1b0c386826d0e1d249e4938761128d317662e87ad82b22e923c0c7810f593a4e2c081a49d231b3c33e48e591be23943ac88dc9d1f05040484e398d9e38e2746c84f111a1ef2745c88d10450a7e3618730853b0a74178829e8f4f0764112471590ba1e9a388c7150ce21c42744c6c906690ff610e85af0bb90fe61fe82eb07f13a1e35185cc9d0b0ea43994e83863a090a71ec0471c793a060b28e7f812e01140534e7d8e4a1dca1f6c3ed07b60bda73dc4ff086d39e604b82750916011c054485990b21fee43687fa9cef0c5c1218e7585e20fd2739c489008a05cc0534e33809238ca21cc405087139c604b8049090a02a2737c317063a073a736c267015139ae10c85e09cd30434085858508e600b2733c099017939961108e638b561772730c099017602f4047808d02320ec418e8e3a9c7b025c71e477b813e1e4c3bd87fb0825397e18783f69cbb1e543e7c85d10651df63be87ce9cb717dc23b4e598a7e19f272bc5f70c491f2e43f87ca9cab0a0405a4e3f9c7e1f2a729c5f304fe0922728c4f51c9f19bc412888510c9200643e88009c9b22343ed4e4b847a023a3e4c7c910fa1e3a724c05f0169391e23e84aa88bf117c1244e458f1e390e43e879a9c8304cc17b4e3f90fe1e7271ec47f0151210e422884281d312c427a40df81be03a40164e3b84320bda71cc3af066d38de1d786cf066538d60f081f3005913de258868f081a13dc2de8823111a211a719c485083d38c61cb81b1079d38be10c85dc9c5b142c088852a9c57169c2dc4e2980de10f21e4c2fb06760f22713c5a70ba507760ee81eb0059) (ReplayFast.packedGroup 6 0xc47c3484b80c239823bdc0390ef5211604b8e6c88230ffc208441587fe1052207c3ff081d104e1ff8412885b100421644278802109a215c401085510a6200842887930e541e447f59bb6123479e47c78fea1f1a3d7c7f50f5d202e43a880a8fbb21d43ee47ed90ea212a3d4c7ed0f511e8e3f687a288c721fc231400d90fe0032415c8451055208642288209093218c426480990c6202241ec88510c920e64428882905b221442447e7910a1f9a29bc88d0a6d1fae41e87ea900b21b440247df90fa1f7a3bbc87d0eed203643e88388cdf21ac337480b90ce19ba3f0c8690cdd14de416853688c7203423147df9016118a174c7e105d11f763ef82e88ef31f74174400d8ef200323bbc77700193ea604c819e9c9312647244fa78086107a777c4031ddd3bd604b8ef49de7100c779443d880a10f221ac4050869030604c80c09c53101471444c3880e130a055c097015502b604b80ac814b025c052441d8806107221dc405087510de20284368b6310242d844238806108a210c4030841107e201841e8177026405d40a9812e02a2053c097014d3e6e2018f9a9dfb100c77e42f98e720be2739c0971ce538ce2018e329f4b13142b242258bb208927d1c067027200fc7d0c45301193e7e17b813b05b203d27cec7f90f113e6e027848109d6172c2114dff8a7a37fa78dc4811e353e6614587a69f2f0a2c17b4f958902100c26f84229f27010c240840309be115c20e4f8382723e0a7c8c3eb1f113e3e02f84010f121e74401807b00fa02cc05a8429020e0e7c1068f869f1b1e243ce807b0166047c0c281c89f13018c7c44f8b87b20a441634f8980ca0bda7c1cf8301ed3e1e785807b1c9b0c247264f858a7216127c1c01b01153a36746822c8f1b1fb43c64f8189e6047c2914f7f90263df63c8809c812b366c2c98d948127024c00780949ef7100c24084df009e10727bcc6e30ab1081e02c8f0a83ff081c00a81fe817b0264035829501793dde34e87129bff14ec33e4ddb9bb6125424b8dfe906b20d43094f4b82fe2582660cf4b19811f8e17487f50fc53cce3b88f330ee53dd601380fa9063223c43986aa8f6f06fc3db88309ee709e41034f71880611e420e4bb997723dbe65e815919c13db63c4879190fe1e427b5c40708ed3646201804f083d36261e38da090bb362436d8d90906720cc42e87fc9ed314e42b24bc19782058c6884f678d9a1cca7b2c46709593d8e07d81809ec31c9414b86449ebf0c647aecf4902990cce1d683329e4311fc661c0971e412ed65da815702b62efa5daccc302c62ed27adc6e313bd3d6623f84ac9eaf27844ed874513b933362ce8b0887830f046664f55827a0722429c87510a53d4e5de81631a093d460e681c906320fd27a7c4b70cf92196432866e9e9b00741004f4b82ae2ef2040cf19102501fe040800100fd3d2617983f29e8f1e543dc81be8f4b21b43d2484190e62102413c875104d3d1619082f68f771fb43dd4f438cfa0cbc36a4f418bfe17f433e40bf813202fa79fc20305b20bda6edcf3d1bb6126c6eb4f3d8922123c6f54f3b88f612a279cc11f01ed3cde39685869e6b1c8c3224f338d2a1c4a798c6c906613cbe23b8f2d881219f2795c31907e53ca62c785589e4f0b6407d4f259e06073a791c13d03013c8602380a69e3f11ec2564f1d80c2399a3ccc7ed0f313c6e26f85648f7321743dc4f1990fe20c278bc5391e0d3c4e04b8f129e2b0264789c06101753c46018809e9e1f05bc0e84f0d889639ea785c03100f93c2627f85829e0f1c8c2c346f58dea1bfc33e4f0584ca0afa41ac85b10693c0e1ee83ef05ed3c060ca85849dff206441b84a508ba155a767c0391d9d3bf6026848109da107277dc03702a2027277cc18f03260bda77bc20f1c4d216e41e885a9deb12140564ef3809e1082778c4710b0923661d788d89ddf010c22b84209ddb0c7c1214eeb81d63ba618982e29dcf01ec3cdc79b10fa1e1a772c13d03a13b8e04c8ee185de0bac0d24edb92322332407c80f08c53b4e3fc88129d9700e4764c09f1d8f129474cc7990fda206260fc3ad065d24ee04f879300fa1e2e436878a912b0a6411086408fb31f64468893b112a069c1bf8e9907f124ee49d8895034e3b8c60f8e99912a069c3b28e991db5307e769889c927724ec44c81ab118524ee60f88950fb2069c74c88d106fe1d941fc48959d92069c44a8ecb08ea1914763488b9276222a763c1a71d923b2c76388a890af21fc42b4ec781323b1a750c7391d413b2e04c8eca9d93225423985871db53b1e6198e69850e361244ace6911691f6644a87d89d3311cc04c85870b0614040d1489588d612b23ecc1a70132230c7648ee50fb222540d7889d1dc20e9c1f9819d06f60dac17a88a511620a6412388a88fb33b6c7728ec9012e069c46186d708e611ac74c85110a2a1f642b188bd117205ec2a68ec71ae235942238b5e9d3311cc74c83a90b053b6e0d38099033e3b6a772c6d71dc711cc23588990ad23b8a764c099034e230c36b8473116a1d647348ec9036e361c3b7819f112a145c2c14ee3812e2edc0ac8cd49dc3026476fc2ef05d60672769c0991da53b76446888a9db7227460fccd70132062c60f4ed985e60fea76bcecd013d3b563ce87f990fe1fe2769c3a707f60bbc0ce4ecf9d9e0272768c4e30ac93b3e2088ecd8f32)) (q (ReplayFast.packedGroup 6 0x1f421583092125446e7de8ef6a197016429790ca905b08b441685b8a2330164815803507fe1e24401881300f610a425281230b2a06cc04e8ecf0f2620743fd868f0825445e0ca81cea22b11c4312482d905a1efa889c4710ac944463068412a0e301140b980ac806700cc8384fb789a6138482a44ef89de3eda887d10d1d3243ea886c0312217056404e50f9a1f21292884c16d20d504d60a4813505ed441e7ed8786a0a718ac31286c520a544160ca80baa20706540e644eb8bf617e427584d90cf944067229000a1ff0fc416450fd8f46206287dc59b094943e63c68818a1ef1c8c2c450f580b240ae018902aa1e71c042b150f18b9209a42118ff90c4920164028814810302042ae50ef832a21f2876c1950b0d43ae01b809ea1d312740c580b6a1cf390c86650e58bee1912871c0350932110c4468ed59daa104a870c0c505ed437e01680e30409437611382c2a1b71e3403e50d99f2e435e0cc80baa1ab006c07d50d38ff2104a868c5410a7e16fa867c5ed0fbd433602f849901653ce601a84111e7201ea865c5330a6200d4221842900f6041c8654f39898a3ce2865c411082610a421584cb0b4e3942864c53902e63b42863c5ed08c53c4e78983b11e3943162be84f3086d430e2f682489097019c21c884b086d4306033840508a639ea72ac49f1ca942fe2669011217b20cc7fa50bb8db616742ae50b986021ab285bc2871c911c563fe87ff0e2a1e3406dc0db000a01ea31ec53909fe10f431e8582a16b1b3c1d78730a02300ec80847a184de02a22e2c18b0b221e822dfc5bf0b8a19f2859cf191fe942c67fa90810f4620da857c4df08961072856c7fb082142ae0a5813705ed42a63c88efa9e5f1bdc82a8f2e8937126c3ef4f9781763e5c73350a7852a0a5c17b50a580c23e1a851c19903360bda7cbc3b11f2d428602080611c953fd62c88ff4a13f14e42b1509d8f121e44736509b83ce00b2815c151205641c2793c1431e4d426628182f6a0f301a403582f69043120c83c466f904219ba84bc4b10b4e134484ac5b91092207a849c20f1d1a3bda40ec4b109ea134440e88248b8713b42e18f9b1bfe120420184e3013211dc2b186c50b96031c83e5091809a423e24184e70839423600e8202a117050c09882f68f9317b412d824d0f920282844c4051cb5421e0c581ba8f4342040dd87b90f413a3e01f8e8ea10b0104046508380e20bda840c49d031602ca83fc03f09c6050407b507d89f6130a83dc0b31c8a027283cc5c9205141de2e484eca0eb014c03d5073a0b20272838c12500f541be215879f016541b62458275015541ae245826f015541a67668faea0cf1c543ca5065a0ae3922831c1df0059418607a86a701ed0cce3648332a0bf065478a505d828e3e1a82dc09f20b33b3420950578f3a1e4404f50558bf6414e2fc867ca0a3189c23b904f8dae14b42ad504d83fa08042e382e2a09710ac13d85cf0c8541263cc880ea08f1e64822c2531e21410e6ff867d0bf611da820c403090611da81fc4fd098540f6113807c9b23120c6c8503b89fa031c2615039804e08026c8c5c91b2103fe215879f1c9103e607f801301f140de7888f6d1e1540d603688671cce0a2c77c83eb206705240e8502f890e171c2e0902ea0631bdc33e4419890616fc2e284191bfe15ac30a847690a3169c10785d30d1e214441685b89ed71c1c37b8dff1ed619f2817cdff0ad2159437b8eaea05b0eac798502b9eda0272814c5f704d21892813c15f099a3b3a802c78f1c8640127cac04f0b923e52812c41f083a11dc2df85c50972408e2a0867ca04339147244fe380863f8a80fc4570119407637d867ca037121c80cc7010c41218e3cb878f0efa390c4315017800e02d280ac483089a17247d350138086051c7f15011899a1042442c2691109403e802879d0f220282806c04f0b92108a805c7750ee61b0c39b5009875e1b3c39b50078b7221243f0500584fa392222fc45f10e9400e3b1870ea003127c14388749fff02ec03482f69ffb139c2114fc3893e3f0a7fdc14701153fe62fd85f91fef1354272867c910b010411e82c31f160b241468e4111093fd629785569c8305147204ff38a1204727f8c7ff1fdf1e6404e4fed8a0604727f5c453011d3f4e02184e71fa53fa634f870e9fcf011c13380a49fcb12ec0654fe3889a019c0464fe18e46160a7efc2f71fbb044c08b802c9fb7390c0594fd98d4613c27ebc6090ab53f5600d808c9fa7115c20e4fd18a2210da21ac4ff08693f3e13e800b0f3a02d2005c7cb0bda09f4231800b04913f367ce84129f97110c2084fc9828e024a7e3cf8901153f162428049014d3f0e0298e549f830fc40e34fbf803600747c482d90406106407d4fbd907a2142216c4f308593eee297880e9f7307640164fb789ba19f27dac3f1058d3ece0af803701453ec6026842288c311842ac45cb8b86172c33e4faf899a10527d6c7230ee13eae09982389f3f012c7cf4f918fba223a7c3c041047a022a79ec3d91f2139b6018809c89db120402684ed084539861498e669bb7064417b488d80a602ca442cf910115220e1308f1090ff04b409d82f690fb0a4c05f487580a602d2436c06d018121ae29d853d0b8619f2434c2811c91090601380f4847308e412082f690cf01b405d486580a61e3c72180b490c702d40038248909b) (ReplayFast.packedGroup 6 0xe32374c6bf0dd12ed65da8bb8a50715d466752818d4e03c4774512d81d644b293fc30b0d5949f618691a8a4f70c2c358527986da3a22929c39d24a549de43986aca4eb3a2c440489588ea026444a829ca4e704640d25271820e04aa3f9c3ab05310f2e183868106821afc1e587f30dcd49be34382cea4db03ac0bc526b8fca0caa934c23d0401499e1d98734a4cb1aec38e526387560cda930c3810e21497e1d5864486cb0d94736525d9dba1c6a92dc83910e149661d99128a4af15ac2d984c508291b06360871ca13b00c4029909d00f949562d99072a4a71b042bb871c88bf1e3c72187970efa117a928c31505c5412e24c904aa49f11d423582690c4d493613d82c6a497440473652498d4e03cc49252478f8208b2922c3ab065d44b604b8179225a0602921c70b0c4d490612d80a2a01f094c807512d81d611cc235831302de0b8c89686a70ac548fe46388c300593d7618c81c51eb948f622784ae9d8b00fc762521fa43e15f241fc7a3107d48ee1bd83f8a4730564050417780820b5411f81fc815b05dc0565237830a461a91ac5030bb20bda056c047015948ce33e8f410812449a918c47f1d0148be0238271015102b613880aca45b167c53f51d789fe475a8e9c875041a014c059803100f604141cf91d2830f0a4c899405b80b6061c059522b8282024a883d10700f548a60c2811f039536365f482571b19489e1908e9c9e9b003c7a65225803a0ff421c5223892e47c2910c0670871487e41f87a301653c3e1f28f0ea43b05ac13580a4a43705ac052521985b607f290bc16707d20e4290ac23703b207f2909ce5d0141484613e80b4a41f08f4164520d8b8e170433e520b844e16cc0ff5119891a446288ac4672229482602184208fc70e6c3f1520786fa1c420c4c1891119481624c91f49f031e4c3c5878f1002016424b807b1f0210a2901c253013d48062f385f1200d412e02f8e431002412c05a51ff840207fc0ed82dd0cf909de2458277015547f623f8844a3f7056c2c8852f1ef147e60ab80a2a2c300d422384109e273c747899160a3ef00e42084fbd8b4e17ac7de8e26a18b14bc4068e430b2242040c58051218947d64008e4300be456c05984f322e9447688e8e26a3e7113c25451f180b210aa8f7c261013d3e960a78fa4906710444198554a3db11fc22884a89fdf15647f78836a3d706544334f0d880a3c328f4c06d1cf7101473d51e78e06188a8f2c3df23c708ec16451e18a7243ce24390f2a10701bc84151df890a10728eec2f50485476e18e814ca3b3380c2208deca3af14e42c151d5888e014c249878f0f26390c3c580b5016601f48cc8105073e08348e9c3091d3d47460248422a1f343e403d4e2d9c5a14828e7c059088601ea8e6c027002a03ea7bac04b1eea08128e5c92b0459472621f9072a38f12c42684817902e1292763cec7013947162028476a38701b421b51c186320fda8dfc44709494236007908ca37b012c07d80270405435601f90d5011546ee19e89c0a37312648ad51b792a6259406a896ca36b124c25251b382ba02728d8c96b12da10344b951af93ca27c420689fea35b12240b680aaa35705d407c51a98d0a1ab28d3c3b50e69172e2e58a4b809e108a524c35506b60d2457b4a4794924694523833b14954696524833f068a2b328d1c26922552b4e12d8acb84ae3672524ca4915960d445694ad5a3462b6c568833b15a9468e8d18ad3068e2b328d1c34106a62b2a8d0ce370c89467e08681a4a33b00d47e69198821f043c085802ca337104c76984a4a333111c01a807aa32f00e404f5195892602d28c9c4931dcf014c77380b4a32305bc8c7c7050acd463676680a2a0e700e4839518b8ff6104a8c4c1150059461e02980b0a30b124c05b518388e2119c31050b98d0e42e23c1c783111146063f28880a2ff00e476b8410a2fb014c03e517b809603d28bcc0c501e91dee1ff877aa2ef390c72450e18096438407b4fdb9f120242217c50b085e14aa1b2c0531fb61e3a1b1c36506c60bec1695175830a1612301c6030fbd45ce0af914d1cba155a8b8c8130ff240428b7c067086d45b6297848f08c545ae2878436a2d31e4c3fd8411098a159a2b6c05f0855159e2b384670ad9459e12d809ea2cb0ec414d51638072442a8b0c08d011e0854855515f807a1e828aec3e50589456e02f84289097010c226884aa2b320cc2ad5157882245564198556a2a7122c73f51518062014c43a80b31e1601ec1cf8105054e0834426514f888243ea8a6c03702be02728a5c0590851452601c809c9faf0ffc01c84cd02be02743c787930f2a1f7c3fd87cf1fae10523d0c48b0f41451e22980910a2e10da8a2c78503f918ae34186aa8c47188c234862aa28708842ee46c7805a086c17b46c58d8a1b1c23b508f809a112c847514187421c6a89fc00f003a081289ec297032602fa89dc441094944e61ff84470ef544de34585530dd144d60d2913380da399a898cd551ab21b6c6a449318d0a04ac49886aca25f0e0c775512d8d423baa895c5f70c4d44a636187329e5314bc79450938f261e443fd90930825449e29c8476a24b000404e512384ce02b27bfc1591efe43ea422c0471089448632f885f10a7214c413911f8ba619b427a4ef19de2160c1da8730a23b0754108824883af075c0ea882ca12701643c4880300f6))) (q (q (ReplayFast.packedGroup 6 0x38729cbc791240509c60238270a2cb01b421c9133044245929cac00721854e4e29c8f36a723146c0e8538f8a5a431a9c4c48f0a5e4e229c6c2d901f14e268639388a4370ffc863427184e2486a9c5c0bd227a0c3c7ff538990264a829c3d0c7107548060369200a70b04f49c1c16705b603e242ac05910a9480627f81950b1210f431f80c090ab00d442a807c81d3041c0744855a29610ac8cc810710a917be2f79200a7031d9414f537fa5020b8c3508566a6fb0e941fa485988262164309537b8bce4a123dbc59123f6056c3db50cb87fe200486587dea6f3009c8bd53778bce125c3ef4ccf9056333a728c4cb098e394238ac035024a404426681550e294dd603d807d26d7047c11391bca66f135c9b54ef789c64cda746cef7041e04a4746537384f6191a9b8c5391fc213ec391937124671bcc37e9232a23b03a4414911c8da31b4419a53718ac6143c3b5536f8bb210f2428c059091a00d44098811102a1fe4400878b22c2104c8f8885100f94db66a4901118f14dae063907ca6d314bc863536783b616c29acc40526b14d9626291bca6c713ec7f05345808e4d129b0c06d09fe10f29afc4b10cde471a9aec7290da94d6e101802701f94d6631e9126a6af03f49aac0270409033e0678776a4d749ac4405353900a4a429a8c68f108f38ac713884f108d4d3e1d3837b07e54d363e590c2a69724a435653498a36158a9a3c5ed1ff94d1613882d6a357166c70542d782e2029209fc13f05ae46aa9a1c23f046e0bda888c0070002444412442a985620aa455b5341821a0bda99fc1750ac94cf63268d84a67719547105331808208fc9985339804e07f299bc2db23554cd614b886ca6673ff441791faa6630b640fe516590ce4594899532f874e0fca996cdd908862dfa789c061007a3c4a995c447167d4ca62b4856709c237fa993c28f017e0e9c162509b83f6426a992c1ff12820b2281cc01320714c8e11d82d903fd40f6028903d1e9931860ab815118c135060ab81631a814c8672e80a2a1af01a486b531d85b64c7298fc25716c94c760b39318a637101422d88baa6330f941c8531788ce11c4313531585ea01ac7cb5313851e02fa988c06d10ce063c7cb4f6f99ce058c68b4c7782ae3dba639cc7702c6057c6394c779a62057463b5155899a45548084ecd81463b342084193851e064c060530f8ca238525c9c58d0b322e4a986c4411bbd3ece136870b0c4514067d9901083331604292413180d2066428080c502620472979c4870e164bcc9844d538b1a16646a9530b9a92057c63c530984da490a821c48720854c1e0ac8ff4a60b121c31084710ac54c0e24b914aa603095c5b152c7a58e4a4297fc2db1eea07fc08f822700fd126e21f8b7f088647a46ec40d98a5e17cc24d4005824a00cc00280d8a1b308ec970414ba14a052c03090d8a5fb15642ae845d081a129297dc113021a45ea97cc447009607fc1028227004e45ec07e811f098a01fc7ce9160a5ef16542cf8e0ea5eb08fc04552f180724bc420952f388e215a2978c7ff0f32480a977c205004e04f48bd52ed8072480a975c46708e218a2974c43f1cf54b9e27e867ca5cb065405f52e3802e00ac0fe52e185aa07fa96fc3a31e614b7619b83889fff3be47ff4117852617dc90a8e610c8a0b0c16280bf022e0ed418b8e3aa5b7046417b52d98e0644a296bc4131da73b4c95052d588b2391a969c5b30dae188a968c2db03fd4696409914e801709540054bb992962ee21e5c7530795292652491a4a29f12348a7519d888e46728a3c067228d24c61868930a2b712648ad491b8602246a8d9c03b236547e601891f8a42b0a4c3214ff380de3fca813c3ff204d3ebe01d8faea05b0e9c81646c1808248522b6c4990ad90e761ce86c0926f0c0449b507d8a7e41f2864c489219141c62449070815b1224056524986ee49228efc04923bd474624291d0a25f1a8489752cf8d2e3a8a508ca0f13c21d4c5085243890e490a966c3e505914b2e79e81d0a593019c2288e4aa58f3b4c20952c5874a0a822bec52f0af94b0e31c857e9d273a4c3205269808249a2960c5ab1c5d4afe0a38f0ea57b114c747521980964862834c03920d2453295dc87f22f53e968fb8fa522914ae61ff8ecea56f12144224ef580923bd27d3c44d1f4d466602c9198a56b45c487d52b3891a11148f850bf82aa42fa7d5d2b3011a3eac04752b380ca018c720823901254ac62c8852f22e54abe23d91f2a55b04e47c34e4b8082392a216c5cf085a16127d9cecd1f654aae8558090a553019c7d052a788fa12b27c6c0531f194a96082884ca547038401652a1891e1634252529f898a45fa948c48f25214a760299080a53714bc2ac4f2d880e3cb294cc2750c511ea622e84a481b7166c2238035099a04940aa8eff0f1a1ea406d5297a0961e1a86ec27b21b93ff6200852f092a1f7a40bc04d1ff9156e297855a8aaf155c24787cf102d4a5624e90c4a01b120c806441d8086113420e50af890242ba949c7f70ffe390c3c680b5055a01f2948c5950949456e221915aa51f012426f91dea43f062c24e85910a5e487a946c44f251713fc2915289892643ea943c49d0165436e86d87fea50b14bc24d526f80c23982816c1c323810dc61b8902c923749bc48d90b89f7310140388fb88837106c2e6848709e12ee639a88d90752) (ReplayFast.packedGroup 6 0x6a62498813102220543c88e430f1639b444681a920e90c961f382c484731b741e18366831f00e42498ed510ca027a09dc7171eae1d1c3a68a028187030c09d843f064a126c03081930182063c11c449b81860c94899923702750c9609d843f01864284061828f05260a2c09d843f064a12bc21f86012656126c996886700da470c21c818f09fa177417b81350ce619dc1f5823b0e6e381c35a9035085e1dbc19183830ac21c4a09dc0c302760a4c43e80bd1e464634163413b9a4a030c09d8e67017e01ac88b918d84763be288bc0c3017e399c03582c71e470fac77c413b84b60c94061809b05160a3c88b8f1f02760fc48c68f2320161ad47ff518d84ca47947ff413b807238547ff8501047632cc9e9813b05b236848c693bea22f19346844f23832a445c79181cc847308e47e4523799fa472e2218b3e9017116485043258186202c39c8325052602f489e913325ca12b423486430c8a177c33b8732a1ab099486c50ad8616472a82ed10525ca01ac14781351ffe0fac88b485987ca3c12061c0c3087e12bc42c464b893a1f7a21dc78504050d8e3528ee8838f019c21d40c3838e096c06182a5007221641b1862d1e3e4f3c32585011b2e0574051923d095e377c22c90931709192e78f862d054a00e448980a3247a12bc64b845921262cda1b1c85904b6030c9e382a500720d8c3258e2527ea2e6411e84591f91192e82e85010c963c7c709505d8c9632c242cd3c71a4e202e32b8d088f8f4ffc62446618c9638121b1cc590c96315a0e3c26504b6030c01c8c25038e053c0b780a30f261fec20985b310161f3411e8f4d20b9082e11393d2838f09941f2920f0072096c1f28265184a082c0e380c3166e140478f8b8484173094132825b01864f1c15280390f8e21642808363215a082c0b793e31bed0d8e13283e5047a0afc14682910cc20d8a856cb7f0cae2e62105c03907fe014c78893f70ef645fc3c787930b6616dc3c5807d044e0c240ff878510b2034c0678a530416472a42ccc9d0cae32ca405c0a30f1e390c13283e527ee427408f8227246e0afa3e6cb370a022e120e3cf110f1e1e4c721878b038d1f1e13283e5054a483c9f08b7f27ea3812330ce41003a3e1a1b1c041047a4f52194d0830a1210f2061d3c704b630940618d26849b131c371866110be1f541b183291015030e12686570f8e030c3bd47c78dba1b6c6ca8f1f1b2d030e2d980390f9a030c0a780a30f261fec20884c50f8e2cfc09c823d255a435416c8f8b1f111f1e01c814f01461e4c3fd8411098a1e2c126860102d21c4402993750f0a28343ad8a048187195c3e6824d0096030c59f823d255a006c03280631f163e7a061c5b7054a180401c83ff00a63c449fb917f0f1e1e4c08f84c50f1603e407b807d0f0a030c1848777041608b43e3887b1a123c7c38886af14191f361528039064a38949fa8b99027208f404993e508b2381a192c64b1a49093601c83e504ca059c16d9319070e1b5c192804b0bda21642d98205004e074c07e824d098a42b43e654058c022b4aa01c47b0ad1461e0ae8d969227244c65041c780a641d4785811f044e071c8c382bea20f014c88354018a5e15529ffc65718b14de616d9378a7fb009c00a80fca2a31e243ce9150a7f705740b18ca6a6f34de490c50938072424a9fcc53924093e0e0b48f82a5770b6484143ab87564aea849c49921254fde7888f6d20e94fd69e68f10a7e3099496853d387ca4f4a82dc5b320b54f1e9f893c727e7116425753d582ee4f529f8d3c707e208f490782c7049e3094684827b00724f629e7cc1d0a023132430c8610fc14f3624f80530f1e1e4c721878b016602d49e6807aa78f30949e393cea7df1dd43b886b50e4a420c91ac437246a10e29f6d3ed03a14f3e12d93ef07e24f3a9f7c43f095e34229e7cb3f00723c44029878f0f26390c3c5807b00fa047c11393cea7db04340e653eb84ca4c729f4c811102a390c3c59150a78f4f1c61253e786a6268a9f2c28727b14f8604f87930f161e3c72184930c9a4f845cb53c784b64f1a952c05301664a9403d53e38072027c3c888130f261e2c3c78e4309260ffc252917f0ef6180c2a38b8527c3014c43a80b300f60a0c14292a4a78f4cac01c809f0f22124c1f893c7167d1f260ae80d5067601ec00387c8a7bf1c143b853dd893e4f6e143886390c6027a9ecc493202f027c3cb878f0efa390c80b90c2a7af0bb4151518d82c646329eace411f8d4f4e13282c88c07124c3014ed58072124c43a860d1da94f4614887250c8d4f3e0e782c7230f061413d9186a79b04141cf8289851221329d0c03927414f2e24a9092a7931e443fc8fa4a78f014c3c4879d1e1621d4926c227249948de13d9237039d02c613d818501614f1623284aca787158c757c4e11d5d4f0601c85630ad213140a78ecca77f00e420991f726cb16cc9b2529b8b224a6a9dec1750acd4eee11382cb03fd463e0ba918ea773138c2b353b786da3cc29dac443040d4ece2798524819f033c03d4f2780963c9a78ac0611e2a063c89e814700824d0c04553b18812076c01653afa75634222f8c5f10a6a1f7a9d6c50b0a414eae66c93a98cb6348a38dc88b0e354e9e220844716f14e960a08ef6a7470504271852aa74312348494f8589fe3e129cfc16f0acd4e7631f8582a7370c3c17b5399891e)) (q (ReplayFast.packedGroup 6 0x33f20eac2391e7e08bc01c864d013e1e4440992910cae1dec3c788010f2a1f3c125815703aa04dc3c987fb0f2e1df43e38c57189e313462385ed0e4614e424684270b0504de020823d00ce114c86090851c32386c09b91470872176485583ed1cf9180e03392bc849700e404f87911026195c948878f1002390c326917f0ef62acc1ff8c391b3e366c6d093d9236a180c944827b105214b46cb824b1b2508be0618d451e7e08e403a80c300720ffc1528041047a027c3bd917f0c9a30bc3c787990b6e16d46ab85ed0cae124c9ec8e43100235644078ecb04f60a0c29684b30a8e20a46a48d3f0496353c29a883d08a6451c3df8871045e1aac55e424b8e46160c322850508ea11a41254f3f95665012791c2c305920e941f691c0884f13cc21484272222173c9b948298ada46e48668e490422389c41492829d3317b41264add87521912147c28b051e42aa3b7c28d0edd2ace12d877b0472099455990a50b66436403081371f2d2ace12d8239054a010411e82651e463a643bd85b31e9a08040e98f3f166600e404f878f1002390c3cb877d0ef616dc8bf80750bda430c12682831bb2114c559914704622b7279fc239047a099412d8f231d321dec01c809f0f22204c3c783ff2522195c24986030a5a3cfc1f382c104f64f6279fce1b218247d46f84e9984ca08e411e825b0ef616cc7a68e991666312274cc25b047208f43bd85b327e24f3c01c809f0f22204c79192910c9a195c6278c5718b21c8c74c4f2384ca08e411e825b01861dec2d98f4d1e462ccc6a24f238186096c11c8041047a1dec2d98039013e1e5c3be82650402074c861827b0cae1cdc6ac4e9987ce4f7a714c03927b92cce22c8e4a96570614866486d88b248aa3e4c60f13d91e969f885b320e6053c81a476f85220bda337d2890be33a648b1449b82a2055c59541b9882610442d984c503710c9e0618b548513392431b856c849b126402f856d237242dc02d9081223908e60028b3e8373012c13282db02ea4d5a0c4c15902a22cca003c04b003a01a479f4005800a0a9401c825b0ef645fc04f85b30b6e16d43cb878f0f261df43c587fb031208e4003849b1e1601ec113824d2056048c64b85ed037232c47918293017a398465480bf058e003c00e8069033617c2126c0c31e3e4db2003c039013e1e4c3fd87970efa1e3c061806d2266398413d866f0bda430c003902b19620ffc815844f255e39ec6509285195108e600281890072096c04f87930f161e5c3f5877d22fe13143bd85b50b6e16cc15280cd026218f4144849b1e164dd4193822705960b643b78f230f4a055c11c824d052602f473080bf058e01a41d382f6849b12841528f1f049a384a3d2cd9f1b360a4c3e480be8edf0b2c6c98def02ae08e414980bd1cc237c4163806907b64e6a24dc00700a2399c13d90c2864f00e404f917f0ef616dc2da878f0f261e2c3fd80cd051218f42f3807b024606e467e42898072027c3c9878b22fe13143bd85b30f2e1df4899827b272a44cc147828b080a012c04c806d1cc2219c03d9375023e0b648708f9725b6038c71483fd0059062601c825b013e1e4c3c5878f1c860014152832709360a243b7805327ee40ac0918c970312424a3b7cc1d21ea311a144c039013e1e3c721917f098a1dbc02993f7210240ac08f928d19510626029849f03120a2405a476fa55e4f3a24dc7930ff6030c24d866fa55e4db2193c03904b6027c15280cd0cde0c9c612909319f90c9e01c809f0f261fec3c5878f1c861dec2da85b722fe40042f3880100720c9c623449b81860a9401c8c2f093634fa337d23d000918f60618cc68be34e6c101432780b206e4981810700f506e640083ff092e4ddc9818f57219612cc8e385f10cdd063e01c93f105b648642d98027082645ec3ff811f0f1a41d2002c0051a1104c613292fe800b2cfc152803904b6193489c917f013e1e4c3ca879127421e2c3d287b90f9e204c098818f1f32195c94890a1000a09943b78185064e18f40dc8c6c8c7b36846c98d9b190e1c8c03680db0c8a18f46cb4327a2720a943268039013e4e843ca87cf0f22204c7cc86572522001413283270edf21b46f88de71b263c5c0ab81d51bbd0c9e01c809f0f22204c94887930ff60a9432693a11a360c9c11d876e800b00e404f879110263e6494887930f160a9432693a1227216cc81e8005018231b49918d1b064f33f419390a2a14319346924f998072027c152864d2742030c8998d3e864f01b411a85d91f31063e12d8039031e2234612424ba4664f020eac59b0dc64bf20c7c039013e1e4c3c5878f1c86030c1528c2f0926063c1418285254904c612d8039013e1e4440987930ff61e5c3be91390b661934061827b031e07541458293051e355c2f682492522001c70c902b127632c4113813083ab027c3c9878b0f2e1df41528c2f0bda092c124800703aa40ac49d807b183a089c09193f1109a0c9c61c488d813e1e44409878f1c86124c9fb888d035e46d281ac04b05b64fc490c802703b63a1c07e4005807205440928efb20e61e4c2d9878b0f4a01fc9dd80049def3bdc08f919c82631dbc09882f69eaf20042f384972606432c40e4f2380724f2a76ac8010f1d1f260258e67003a01ac10182d9214506e60a88125000a1f240dc476f85b2050c9df473787ce0b0224dd3f52125) (q (ReplayFast.packedGroup 6 0x1fec20985b30f1e20047218e57223a3c7c1448e04a273121c88b8e2904d2447601c809f0f261fec20985b31352395c229884d1bdd445e869911704ae4fcc6ca5117849e434c243911720e616cc3118e570e02095c6cf86511b41445e8699117090e00e48698c8704ae027c3c987fb082616cc4268cb10bee3c7c3108c9d0e02124c7658e291966164c888cc97218232a2582c10318922c146124d9982ba4bcc6994b05960a3c7c6844b05890e04dc01c82a52222027c6cc87930ff6104c2d99029160944460c79111026e0a9488b81d72601445e0ae8ce2a2232cdc446818f220f095c64350dda7d22cda86cc5b30c45434e0b7905b87ca09b438583911f6607c49664f998e022142728c48d2275033e01c83ff013e45fc3c980cf2315366601c809f0f261fec209917f07fe2234067c68f013e1e4c3c580cf0f1d333e24d815d1691075e01c83ff03ad063e7d9818f25e506ae01c81aa90c321842084851890e188c98b818f0ad117be24691bf091a00e44098811102a1fe43c5885108261044865868f098e17ba067d3f700a6033c8be4c8982ba3662122cc8902c6328a0ebd0731d9e02743c9878b0f1e1a3c029909d20ea033e0eb80ce801b1e24122800c90db1fe48a841d7824e075a430c0530fee1ffc721878d10d904c60698410820700e40988103184a333c82d81d50072218404f917f0f2e1e3c3c9877d1c8620043fd84131f32424c6fb8d4521a6376424c805f0ada46e4126805b2102169c72850d3a182114c94a8dfca12700e404f8791102638a479f9289254234fc81ed0c11a9d3cfe6a48ddf25223cfa7ccc8611a1245fc262803f092638a476593050e0e1c040a08f971a7e167c6f84f9780ce114c0488ea30a5521867d18f97026e0a94684917f0072027c3c987fb08261a3c3c783ff092638a47658ddf0a8e1664263884d0fbe197c2d485f510c13e5e94f823d08bd3e0e4268e04999f04c401c905b184a040c09880cd0072333c23e82e9013e2c143c785f723e6412c5bc42e980724fdc788878f0f2645fc72188010f160ba4134847d1cae47cc8008dee999f309409880cd167e22346844b05909a2e5a174c03922fa0c24029849922b647c48668e49020e083c1cf8b0505d242046674f7d85820bac1514e518bea3942582c30900a621d4059820d16092e4e5c98b830b262e2a7abc53902d21592615c15902c630aa74fc03902c64c8474f4f2982ce2af274fc6df1e51215624692b310aa18bc8654e9984da479a3bbc4710ad5040e0988137020600fc3bb81411d324fcc7014e99826e38a49548dec9c5300e404f87930ff6104c3c888130f1e2004721917f1cfa46d2623ce43100239f2426c5f31c511dde09b8c5488bf00fc7c14103826204dc01c83ff054a31545ca93f71e22014c3c7879322fe1e2c3fd917d08260c2434781d70eee117c0818283050a2132446cf11007222348ea4b05820a0e7c74f47a58eae2c12098c2570262338a0d4c49d220d04c63d281a925aa04c23d2c131049e102c11e87a4831f053c92a4131831e00e41ff8c49184a311c7679073013a13142d987930f1604c459f4c47849e00e40a781591d321ffc3c68c47167d3a6620985b31f66344a624c1371a45063e0c781a9026e4a9c6ce418f831e08f401f824f05860b241e983df1f8e04bc17b821b2431063e0c7814f02ce2d54617909d20e6089c2d993f0831f06a46248e9908fa093c01c818f044e2acc5aa917d0f121e1c3fc8e43082616cc72b90011aad063e12792cd031e2d5274cc24f185e0f9416282db263a0e1c37c9262989304dc6aa8ab387ca3b920d4c1a9184a2acc6718c491a1219bc74c81751a253cfe8608e0a9d334bcc3378d12989304dc701823d026e19bc7088175049e102c81a4ab3984a06a401c83ff156636546998c49029e3b3c839809d0f1e1e44721880110263e8c8da8d931cfb0a244144c49847a04e401f92cb01152af61f281d095670eac663463d85b64864013814101e90eae127823d259906a601c83ab035236545b18c3909262aca0d4c3ab184a34241278abd0c7a06a459f463d892600e4839809d0b661e3c3c987911c861e2c40992891f6618f45c24abd892604dc01c8b95156706a40d5cf7d22a106a62498039035246fc0d581b3220d0eae1d58ce28f8f15243ef43ab849e00e416d83ab185e35145aa849322a21e443fc809d0826053c2d992f887570b6c127813702ce4c741f2838715661c0c38587c70d922c9462492f9241a0b2416280c7046a0eaa3e3cd0902ce0b6c01c8abd0b66104c3ff87fb0f1a20548da87c7188f00e40c7822722f92af602592ee9567093c01c8b951c06315497c84930b66434c8a8486da0ea124c405d22901651f1e5c285991731152e20885f30a96118a3dfc70b090e18a231ed17d21ba21d2213c05322fa124c86e80b4845f1e1c1034137847204dc4058f3f047204dc55980390c7a4b24117842702ae028c3cb878f0f261df43fd841308221efc3e388011c863a623e3cf3f047204dc64b85010496377a3dfcf3f047204dc117824b279d109e64385011b2e092e23d8eb2845f08e409b81d5847a21b20a5c18b219904de6848239026e49bc79f80390c7a027c326879110264a440a58e18826f34241178f3f047200e404f877b22fe19343c787911c86200440992910cae04dc0ea91b51052) (ReplayFast.packedGroup 6 0x121c89350af851e4eba852c9cf138a0d1c502509593d218d44f747d58faa223a805c03920e6027c0a791688077166c01d92b5099a11748ab488d888e22327e9c445006527064e089c9068e277a7ccc44100193df62428e711f8a3f4c7cc4f2f850e17cc12b88629def095c4264ecfa1ce1e3a763c447001939ae24390889a8300dc7634a8395060d1c5384bbd8d1a1ba2559c96712ca0cec4b4493b888e04da40fc78f22c5205e03682350476205a3dac7b50375206e0ad8f7c902f428c05d48098b5a17723f0c04f215d174640487e08a6f0fb480544b5800a331a24bc031088a016424b84011276027c3c787930f2220043c5881325664c0c03d84a50c5e041c18487df025612d42b887ab1d1613d2002c005214910662d9919a847339ac2ed83fd0401001611c8005008a1e842e88d08800b08e424b8d09088a00145e1910f1a26174404c853702ae10646714537888a125c2008e6d0ca21e3c3c8880110264acc948862f0fbe14b429b8ccf1c3517463268d228a6f02647974005800a33c220cc40302ea3bf420c84ec89a317242418816896700c416d804b00b2081c03d8227023e09061209218800b08e400284b305af011416b44b3800a17cc11c8d0909a209942598537180112ce221805922321fe425944d1892e134229bc26500b205d455985b31ded12ce16d8035082610440c785b3098a053c9ba8f6d2291001611c80051a1201143d08e730be6125c268864d1c21001625980050a6e17c488382571b2d14de2f984971802134622190dd21f5001625985f3088608e4066849708020a3c6ca8bf9000a3504767914920e61e3c3c9868f10021e2c3fd91f1260617448659094896708e45de85450be600d422180cd092e10041478bc3000a44643fc846322c2104c34784b309a2206c40f88490b7219a42d3853726a64aca5ded0eb1b2a15142218239019a125c2008cc1177a3b3c8a490730f1e1a3c40091f12606174484ad095238d3cbe29c848709c64cdc84f87071e5d441e01a8443013e1e4488c50eb888604dc5fc426b84d639c286ec813102220543fc878b219508e66638c6d047221142448e791a120a3c89d849700b21114019878b102a193487d8e109f3309ac0be4f9186264dfa11cc2391a1113ee27d8ef09f0300c403d8f6d21d508e614790dd04722c7c220849700b22f545d68125256a467460085b30ca219346089117181908e686e840b084a0a3c22d82391f0244ec59b8f910882054483986510b66445c5cc4f918be22e127c0cf91047300e4220828f04723e642f88fa5223232846578f8104d2441c3858e569f3311046aa8c7904d2409c3288d491f32356286ec28f21ba447458f8be7175a111402c849700661e2c40a90fb0c9a19446008c0d18221c0413485c90c4544765ea90dd851e447486e8b6d21e244ee3268b94a2731b5c2ae50dd892e111488790f50062323c65090dd09be403412d8caea23b44743268d54a23b34ec878c04f090643c288bc701090e3ede9828fb70c4144462d993049f0311048bf809f098a3e0286ec445092e1004887809f21ea19343c7865110024acc31787df0a5a32846598caf09be43ca86cc7010c4542961478b3ea127111487a507f888a36ca7d2c44321e93e461478b549f070c2c1164f7d8dc615721dec3bd1f213da63288dd085af09ac16b4f3f888237ba5e9c59b0b1a2f4a644c1591a290916122815f19113c760ba907e9cfb05446374e5780721fe486c84129b3305d49794ce5890e3da2147d0a5051e3c722f8c5f1229d0c961368324999f138c8794c2d874e0682615c59b25ed2e3e0b382db070d126e24d8ccf164d2d2612b8b48966730ac6168157186d136e26d80c701ed063e16d818e960b25a43a5897a95670b6c97c418f8096063a436c1670e164ee2430d295171d1f366728157199119be02980328757014459942e9835640e20ebc47b27f21e3c3fb8fa4835708ec11a82f6831f104c20885b3098a4d5a081d0391e710346271918e819f059c559400d820631240c78b05001a04dc01c809b054a027c3c987fb01a24db40d58501019e05445c290931bee11644d4896b04da060a068c137054a06ac28080cf170a03440a38e291bbe019c7c341ab8072027c3c987fb082616cc0d58c9d27e60ba43e641ab994200e404f87911026223471492a122221f32006cb05031e3124081800c81a34fcc6fb400d801a034481392a71bed034688e800d826e0ffc15284930356409c0068b8504ae365c0688d4902a23bec8398ecf0f1e1e44721880110263cfc73e84a481a306ac81382a5026e124c00683ab1709003601c83ff00a6075c436841101a2034c83a800d1dcd06ae8838ca10cde31e41d58ca10cde31e42498039166e43740d591bf029e244c2a783e510c12c160c78103183a409c626418f960a309462481030072063c6cc809f0f261fec20985b304d2121c72b92a71f05366688b8f7d0b6641cc0a7911d02a2366288ed2a719393df67d98257254e36520c7c1031892309458291170072124c0c7809f22fe3b2c7148793098a1fec20985b3260a1c047be859f0b2a37c48608e1a9efb34fc6ac90c10b26353a0c7cc49184a040c582818f222e441c7be85b320e605440ae8d329efb093c2438e570c4608f40ff92690e0e249417181d91ef9445e88b913904d2121c01c809f0f26))))) (q (q (q (ReplayFast.packedGroup 6 0x7dc4b053db963e111c5fc53d99fce4f3c4b553d586260504171466187b63bac94082690cc14f3e5e18ce302ae331a330c487205e44542b243db86260b8c0a083db0cc14f369e7834b14f2296c9e68a38a79f28d45228a53279b0834494485da79a21746ce53cd8dbe1b746df53cba6ee1d5439e8a9ea6ef2a9c3ad8a9c8cc347041d283a91dd64ddc88e91fd20da11a43228660a78f338c9e58cc68cc3349c3308d22a6ef0ee408f9377167e331c6898bc30b3a3d1a9bbcd591c2a2e646088f470b3612bc70351e5a36233c21edc3db03560c4c171814106260b8c0708eeb278e03bc1f68fb925024f340fb8ef3095e25ac83fd1e526ee41fc6d453cd83b20b0c100821f1136426a9e3ceeb278d4f2e0ad8d12a78f3f9c5da53bf9f7217729ddc5891452366a9dcc3a9273508ae185934b04554e9e1d2822127352f7e0e280eb0299292e09e82e280e70c4c0a680e108b64f1403984ac87a308f4189814d01c208d40ef81ef0806292c210844b00e711ac0168073264e0f425d2c25917bd243e9d3890f17494e9e0ae8912a7430b8c33a80caa72b29d453c874514f92a8e5518a7706962942111c21d04454e4e2a9855112714dd69ba937f801a30fa111c22325454dde8f28b6ca6eb00c49fb53738aa615444f849299f061a044944a979bee30046ef8f991b792a463268e12925324a43554a3386164bf2515c6270b9928a65148a2b152215ec54f4a2b8aee15d454b4a29945628a42b98a32a6db01ac05d535780d60a2c0605353a3ea25c42a6896ca3eb25e44fa854f1409208e084830b10452fa63718161099a2a325d7cc03175e2fa40b091f4a69f293c52a854d14994a8e07792a2a60b085c98251d3806a127484e9027013a1e4c3c5878f1c86474a9a6c14708ae024a7d0c067028e3e8299ec52f0b1a45ca803d007106d42ce85992c3831614bc249859b0f3a20ec96180b68c0b181494d50c5893a43128bace430fbe02cc29691748353062c0d4532d9c8a420282bc03920ae4202995c499237203fc27984711fc1075e29c81d6a64318bc8f8531d801a2f8a82cc03520b23c427a3d10d02b23d1a98cc4930fee1fec7218801102a43348dc857509494c2e6ca8d8b1b26396c5f15305842600b2980c6b112ed4bfe34186aca5fb18e43a183a10d5a222c38f52f98d961cba97bc4870a721c048f08569098a053c95c50259e1a112c8128071101210d2979c3ff01b145ce2669172a22708541504e5b888204da48ac0991cb502062cd808121f5215e03789148cf711a488946778cf619dc2a144619e32215c23052ef8316346a965c47f1d65311e95c90730f22311c4098e509eaf138c7ab50418bee4102960c6450c8208842ef441d89061072958c05f21f943e60af8d409fc7016487c4fd78a5e12747eb4c47988e1e3a56dc4cd25612b46270909e959b024c047806521550d661ac8acd06c20d6c57e4acd86b22b6c1af8acc86b30d541ac835115a13a1e35184f10cf63a1a377c6bf24d61b9a375c6eb0cc61bba1e8c31105ed0f361e882e507992bde1ae834b15ed0b4616890b895f30cf41ab834f15f1071e033844d00863f8c04785112582071a87ed29121fa420295ec043089a019c0484c8582b205446424d5f84ae357a5dec347177900160d380048cc3195c33052b58cb64cf28f2d3a7265945ae0e0934e9aa7166c6a943cb84ca47921cac395079529c62e0916a8d271a4c5385125832e4e4a7c7c4991f1d3ef62db8fbca23317c488c50df8096437a7e7c2551f9d2c4636584768f4b1e945884f7b88aa3dea862d0c5243e1e3c89248299c86200441452a9a182366a762c4531d894a962ba8d9a81ff017c39186450c8209ec2e780fea53f127472187df00124202946c0bd227a3ffa819c3ef20654a1e2009376a3d3113c8f443b78e5a0f641db4d5f84b6094c6af4e29888238a2942cfd1241149be73c90aea2d7076c2ea916a82cb05947f3526992764eba87cc48d088a43e2931ce9305313dc63208e931ecd01360268f70895311e42545255887e409a922c25b27b5407e021901ea46f1b6c3718da09fab004c7ea522b9b9a35a432c8dd0a4531e7c8dc4015803a005404751f5899a25b28eac3a50762073a7f8c0391fe210527b8c4551ee117160aa85c4895311542544f7189ce3dc2854d0a90f3942c69838159216220dc00090078f32442a2d4c5a9200d471e0a8890d1df546d62858524a3431e448c7519b878606fa8c7c03122cd3ed61498fb4a02f098413e9016a04b100c00780192049446e3ce8803051139fe3c78e431f864f320b8c1711cfd3efe92291a08d7b1c0c89546098b52182435e90069f5700c405145af843a16bc2ef4b1381421e5c3ca885b0f9e11862308612961b00fc7d58139255a08f47df4a7185fe03541694a498b4e446a523ca47149229c4535833d14d929c61a7834314e12c1e8c78b0d160e1d2c5894b0d8e921d84586518f8eba1d6c3a18b0aa317012c16d8204a2d717e42d851698a3245aa8abd34d0f39454632b8da0a277399c1d880ba8f5b1eb49858bd48f5b1eb4600815119411eb60aa87aca24f121c380912aa2471114246910e822b12fc08a80caa23b011c891510780a64a1a4cbc997055e264a729c0031ca543ae2498874a1cf0a3c0064e8189163a0213bd0fd216d05ae0b58276a1bb094c42650cb8bee) (ReplayFast.packedGroup 6 0x24a4519895e8f9b19ec9cd83a7277201cc3e683f9038a4a044b683f9038a0c4c09e82e3008e1a6c053857b12e225e42a6882311fb1d4439f8aa8904724a470747cd930a0504189807304864e6c781898501de24ac33d83a727720ee44c787cd125615ec05347cda50224ac47e811f22a6208c28f87cc93fb2a7451885771555208e08f87cd0a2a4eec5148e0b1c2e1b8c5538a3114822a544118a8c8f9b46c43e6498f83ee0292474ca7511d22a724c2c3131e0624ac478867b029a330c2328985008e025c042802d03c602924c2c31305c61a9494088fd23c924ae075817c925325c44ae857712f522f654d8a75153e222e35587d391160e723e6cd8b1a7637146de87b71b9919ee0a78245277201cc94088bd07f21f4c5da85670cf61c0432287cd125224ac3278bb702ae32ea495cbc702ae332a494cd5d11ff193c673456588d611cc2b248fda3a207dc77a47d38fa639cc45e93c68fa722f49cd83a727720c4c0a68041029e3e443e9857b014e243a3e9c313029a01040a78f910fa60b8c34d867525024f6405380a508ca078c47888f7010a019c71648bd80e64a0409e894111de053c7c8890f20da3c8445e48ef829e4dcc8fa48bd99aa1bb6682865b1a2915ee233858687a315ec1e8898f0ae6261220bcbc11b35025604a8da087a315d42bb89fc848b0e949cd421781760a62039c3d1074a4e6c9f283d11fce0e940398467048a145447888ef0346161410b851f08ca11ac45e843f0626086c36392a311ee105c4a083f11d2e4f2c37643d187a201cc478821708ca11ac0ec8235005a07d416143d187a201cc478846508d6085c161939b07b2078c47bc313254600b4020814c91df085c73383a505164e6a10fc1c31859085e10f824527ca085c28f88bd054a4a04922421f874a087c9cd4217842e0f460398467048a14549dc858327ca0af47f388bd087e4a040f8939b074e0f649938a2907a223ba478c31301c24e820d1c1c3034523be678800d180d23a61a58a4e91cf1d14555489180e24dba415cdd121ce3042376ca290b12302c0068dca84471d3c9bb40738dda09140a084ad00e61014201845a80e720ac81686ed027a03840d18245095a026403981410a2a4a04111909b27b520ae376807325020a9445e93e51056091421f8fe711d2224447386ed01c203bc9f288bd06260e9444c86c691cf4a0415288bd27ca20ac122843f1fce1bb403988e91122145435488e72546078c0ec88ef27724eec514858904ae301a474c2bb03e203047d893f080e71bb40a0813d01de4f947f38245087e4a0400e88e9057a07c411a8fb119e201cc036937491d320ac35493e5117a0a9494088e927ba3d32474c6ed027a07dc474821f1e4523a694088bd27ca20ac35482a52489224647488f911221a149d390ad041e23f2477ca35149a24ac522489191e223a449588f890571bb49f288bd048a237c940851f151623bc415868f154207dc529939b14f20e941238a6490574f9445e82450a3e2a6c28a8a9311de4ee4554857311be29e49408a8b027a033447b83a7145e16240849283198a2074415859d11220e7247bd39b11df22f446f93e5048a147c53c890111fe4a04545851515262a6c09e80cd05e207648e092a30e7201ac0d18a2f02124a0c2ba882b11220e745548765154e1a2c2a6881c8ddb4f947f388bd048a0a9446f928106260b8c4a086750cfe19c434d86a50b964fd40a683d903860fc428a8135035608249ef88ef11ee2a9c5178a9314a62a8454d8a790c221afc941834b0a9a49d437648f7a15a28e45208a35147e0d2c3a88da091df2a1c5458a3d151a1d4449448e791ee23fc473892b11dd4fd6122828f087e4fc69ba8cf0a7cb0714075817d02f24f8e244884497bf0c4c5ef422380da088c21e53e1851e2e848738c3ea7bf0a949eec2b924894f6e7d8845aa7b3053c7c8890e997f055c65f512d83b208023e6c7cd178922f60a788bd1fce44b409e8f90a25b22f4461c13d121d22f60a78fe7279d088e11183ec848b0914940846b225a11cc45c8899117a12ac2b288c30a9e128c68253d5935e0d244e75357841a42b2922c95f12da258c4bb892b841a3e0c1858685125545460b18d129dfb127c2f392449983362c5b184472639243e4878c8717c6057c6cb477788d21dda539ca4d14e60d2c5464be997d2275c1a489b497d30d841a689a487b733046ca424587b60b8433a80cb048923d60af8c8e848b0c4c94083db0d421a6c35282e127b24f740e183d927364d5c0d583f1095e4f547f38ef30ce2047c8a88e4b1dfa23d415c8623048a4f2c5f48cf0848b33c49ba93db018609129bac00d178523d672581d9095e3f9c16181f51f7200b49ba8a9711ea4e4c4994efd895e1cc414682c303ea3bf28a8c31307b61a9417093d525024f649ee81c307b24e6c0d584af023e003c032821f1e9a09a48a853dda7aa3f9c77987ad23c92fa66598da11c462fa470a53d986263e449eac1c5029a08f47258f4d04ce05e21edc31305c604f41ed4efd9fce4ee40d5935726ea0b0c12781f71de63bf45e15151a2a24e6c9bac2351f720b0c83f81f7084145467f38bc315a606ac9cd82c326ae07dc7798efd801a4dd45b6457b940e27dc2bd89868cc336748a88d9487b74a0477583db06264f5479d866105c63bf49ec8fe7279e33c49ed8ad32362)) (q (ReplayFast.packedGroup 6 0x26bc4bf86bf0ea244dc93a9282810f0c4c0778087029926e60f7807306ee0de443c8d78932b096c6bd492ba69e26544958ae4932b154c2a88ade931f1d4439f8ae89257153c57048ef936a26944d986810dd11bb6239846d0059175e4fa8a0b081a27b22d8cbc304b6348a2d2cd3b02a2323a0f7c42300e60ddc1bc83130ace03c4477814d09be134c28e851b0a22070c1ea80cb0bae077c0f78e3b2736169437685b12651175e1ea939b06ea3d341f483d507ca0ddc1bc85670d4e0824896802f0bae500c05d843712564e9c14e862d20fe27ac4f689e713d226a4340860d108d24ae83f899913d627b44de89a90d02208a2ebc1d9015a11c429c8f671bfe02ec79d84370b62175c1e88e17180e38646278b8d20fe39fc8b348ef80e60dd402088ef11e308dc89648ef80e60ddc1bc8567008203c41ba84d311de11cc236853d019623b48ff48ef80e60ddc1bc856701e2134c9dc83690ad211a436a804100e60dd406591ff08ca11ac476c0410106418a377c6ef130e0e6c4e746ef940a280c4e78a070d021cec37748eb822a032c25d8520910f01047a6808e90f323bc9a947e593ae1d444e745a3930e1d444c640dd82be453483380dc884701cc1bc83750c450e4e1e88e0a85cb01cc1bb837926a601cc1bc88ee84bf0c4c042c2db029901ce189928100e6021417883f3038a0b941c9813d03d207bc05293d926a601cc189808505e20fcc0e282e5072604f40f881e903de02949ec92810ace23c42d185a50dda108c314825e8ddb11ac23293048b4b11d423793048b4723ac476930484bf357c5118bd704be2eba1c9c085062601cc178839307e50b961898073010a0bc41f982e5072704f44a0434b91560ab445142e5862601cc04282f107e60d2c1898073010a0bc41f981c52502159c46f85a305ca275c46f89d50726237c4ca88df139e01cc189808505e20fd41f981a70aa61a2c39c871b10de21c443c884f1072210c2d28cd5062601cc04282f107ea1ce410488df0cb60ab432a86e5137219a49d385d313a50b962d1831300e60214178839307ea1ce437685530d160d3435f867b110e220443987e510820b940398313010a0bc41f981c3131521061cd832a85cb46a4172832a8ddb28141c985a300e60c4c04282f107e604f40398313010a0bc41f981c52502159c2a78cd527b23c8473c86ec8b474a044fa831300e6021417883f3038a4a042b389f10726237c94085510b462c0c1a68ce08b470e4c2a8831300e6021417883f50e720fcc0e188df25021a0442085a2925349dc44348418e721544340927f10e220e44e6867b869a1ba22d1caad15720e6c1a686bf24d61ba21c9c31300e6021417883f3038a4a044b6831300e6021417883f3038a168c36b839307ea1ce40e181a7125625c433d89770a9a1aac43c88430b4a2574251857512d614544b7467b8dae24ac39c81a70a9a25dc3558639908216822d1c39300e6021446f831305e20fcc0e183f5038a4a044bc876512e223dc4fe4393862601cc04282f107e60d2e34d8a4a848b21042d1408580e609144a083930696021431c867b250223de4b6868512ed0e4e3b4839291d315ec25348bd80c203021a5c34b010a18e433d939b074e4ee446f8971125223dc4b3434b8cf6021431c8976848b021431c867b27360e9c9dc88df250209140fb834b117a29dc5168aa515122a8454c85771256222a45ec34b010a18e433d939b074e4ee446f9281144a22f49ca898f11d122f6940867b010a18e41a588bd144b1a0c3478a8a917b4a0446f93b927360e9c33d80850c720d2c45e89fd92ce24a44bb88f7911625ea45eca870d1e24a445e48e9955627f454e888b154d1f362418fb0869709140fb80850c7219ec9cd83a727724a0428f85171de6162451491b11b89091604286390cf6091403988df06961f34512928114e623dc2b388e9144e153466a4a2794f6091c52a4a258cf6021431c807306961f341288a2491171d144454a258cf6021431c89609447357412a8d9c931f25ec39d8976930b0a9c4af47cd9aba16cc4b082550c4636721c9c13d07f10d2e04286390cf6091403988df069635743e681f1072629141568a348f9b29dc531824714a10e4e1298be28697021431c867b11be0c4c55186a505c604f40f8867b010a18e49cd83a727720d2c28b85891452346a1a5c07307f24a0446f867b010a18e4539939b074e0e4c12293b912561ce447b87cd06962a9c520882314a90d2e39c93cd0696288c52b8577149d0d2e1a582a7147123de52d8a67069629123e6c7cd11ee296c1a58a6692571a143458aa691ef1f3447b8a7906962a9a47bc6ab104621bc51c8a4310633b741ce47cd94aa295c529883124c918e60e2926c810b23c494080970c7212243e681c5225e3bac5ef86750d36010484f856308da021447b81e30151208e1539356810b019c04293ac8f9b18e42448cc28e370c2c8d446398cf64e6c1d38393048a4ee446f92810f9a1a84897906d0e221c4c39c87690d72261431c892b1046289c52f8a8f151628f4929820d06160ab4923888e8c732a7c5308a87153628fc34286390e3649fa4c2c047225e07a405248238f9a44bc83687110ed24e6c33d83a7048a4ee4411492b944a29f453c85770e3a223c439862b24f629dc0f88a38904744bc02380a503d225dc342896312f6) (ReplayFast.packedGroup 6 0x16b42ef487380b24a5c03e486584a6394c90148419cce01a41619327035520c64af82b712d120ae18d86b6904f0ea47b3482385b6012c9ad480f87623f7a3f4c3b126811f9e3468353059d1f962a085828fbb1d941bc83f48fb71a6c928411b823646223e4c3790ed20fd21b9c3731e611cee97c894b0c4d1c6e07b80fb05b605fa374c3f11f591abe2d981a28cd7110c0064611888647c22ebc43f0019168e2f3849f101d15d6825878e8aa714bc2c68fee8aa3391488344238e463cca20ac5190ee903be02980ee87af2194788439b8b2215f2195c031013e3db49da4271a50e1e3a115ce3f232907be11e934c81df390c8ca40a5938e0cec4eb408780a64672042c5990b3a34da039ca03140a1cec503403d80e600f41898085010701cc1388073010e07bc041851106f20dd41bb83e507d202940778879177e21e40a6c25319a903be4da80ef1365029643c8d188107020c0f8807307d2070c0d3808703de0dd41bb836906f20ce405240f196be2c5c0af8b28814b02944bc897712ce257c4b7895d12c21a04185810907361abc411886f12c61f6c9d3820f12e9029605289cf13aa275c3f285511a310296052898712fa262c4c685a3061615442ba40a5873603c419580a5140903c64fd80a58d7e0f5a043c03d03de020c352807306ea0ddc1b4837906720c4c2b380f103ce07ec0a6851b0a22070c1ea83e911d6021c37687b10149021e0d3856709be021ca01908320fe08aa1ebc8410fd221cc1eb8a03140a267418586810d5d0f5e1cd832b133627e44fd830b0ea21ac2115c9cb13c627942a98982810f14e479d8f670ace137c817908320fe021c1e88e16807b051c01e40a58ad211ac84d403d80e60ddc1bc82db010608ac052833906d207bc01e81f10a36159c39c88790f5a25b44af897911ee25dc4b386e924b61c6a115c083045607ec0f8808e84570c4c03980a507ae3e2201ec07306ea0ddc01e41a380723b5c20a40a5834601cc16d81ef01060dd41bb836906f20ce4052822b074e0ea41e987ad0a8a159c81785110846184441844238f5a15142c483d11062302412a8bd8845701cc1bb8375014a068c16d808303f6108c1bc87ad0ace146c56641a3862601cc04181fb08460dd41bb822b0a22146c335808f034601949dc85891452175c1fd83a519ae258c4c289608f63101c20184650ad213c2111c6ef04462a6a377c75b0eaa2a9a115c07306ea0ddc01e831300e6020c0fd842303de0ddc11583a507f62b3421f845710561a0e4bb875b12e108ae039842300ea07bc1ba837706f208aa335c28f117a0fea115c96312be25e447b897712e22584153820d0ea208aa315c6d51e59184612d8e7d1991175e1e98acc8aeb1a0449486e8884707c4041425f888637720f7c07305b6020c28f8073062607bc12f814c88430acc6bc42e587521d9c1fd425f83f607c456683d70f0907be4bf8072810f1f244d44083810e147404380f100e60dd4189808307ca0f4c0a682e52735020e04380f1098a108c039837506ee0da41bc83390626047c052825f0106053428881a703860fa40f7432b821215d421041ef859607bc1958a0513ae26344fd85538aea0e6c0848421831a1ecc3d888270fce13d43358840865715444ff8987135e27dc4e78a030d0618441cd81090d7e1bbc19593b90fd208243f687dd0b720c2c2d3899d043228020f7c97312c225e44bb89710c221d4465b80dd1829020e12f807306ee0dd404380f103de0de40a3851b110e3ae47f2808303be0104476923f1136154446942e5808223c212fc1ef0846097c17282531329097e039837706ea02940f78bd704be0b960398375136626c41bc89b506d20ce4315425f83de108c12a8c02814b011c05240ef8ea226ba043c881010e0b94077842100e6097c211837506ee0de40528553177624ac2eb86111789154e039837711020de44b989f30aa6282a440c2e501de01cc12f81ef06ea0ddc0528bbe85cb097c0f7807306ea0ddc1898881029a00f41728c00910301cc1bb837910f201cc1f2898f04be07bc440827104aa2f5a440c07304be021c0f7837506ee2efc7e28880931f097c0f7842300e6263c1bb837904e221e4601498f84be108c039837506ee0c4c0a68bc5007b00f40524989931232340a88d38931305640af8c7491df322466440dd806e037245ec3a7074a22f21c9c443026d097e12f807306ea0ddc1b4837906720e4c49589b3136226d4315c9af0ea218ac477439380e60ddc1bc8879072518ae92d862a8cf708f44434393810e07bc211839304b63bcc6df439384be021c0f7842300e60ddc1bc91af2362175c1c981c304b607bc21180731a96054416d8ca287270da419c83930c2234521c9ca0913a226243a886810d7e21048c0867a84bf01cc189825f072605344bfc3e90f0922064d489b113561034676439385b601ca12fc08700e60dd4443878507ae4d0a043c51f00e60ddc1bc887900e60e4c1f2808706ea0ddc05281ef04be3bbc22c8453051e2a5a12fc07307ca097a1c9c07306f214541bb887912fe4ee40f7939b074e16241c94831935a26d44d289af131e23bc4db88810ae620c24bfc97f010e01cc1ba831305b644b4044814c92ff01cc1bc837710f226e428a81ef08460dd41b48339038609c44bf8e1104c230024bfc9ad136a26944d989611356))) (q (q (ReplayFast.packedGroup 6 0x22a54dd2cf03f92a666e78287187d25462018cf0929311bc2328e9d0d6e1a5c3104085810a36bc2cf8d38926724cc4a4874f129924ce3aa875b12a124be497875512652a5e2628a95827a03ea549c18b20f52a3e129803904fa4192546c49904912a2e0158017003e00a491f42899c8620041444a8980be415a543c0311dcd178e10c85e2950b232c31a88d4950737ec85f8e0095030cec6d04a7b888200e4208917f0fee0aac8bb4a778882311c8a44233861608ca53ac403080a290e83f931a9373078c0fa802c90670bbc76c480b850e46123feca8306760d4c53d46158e421b52120c04b05b609cc0b382408aab4b3c8a244db827a138c0b484da8aa700d422392d682bb019c2299084805f185438185551372012c2e485b30ffa00bc6508d9702ba290a017c7fd0c2a1c0c2aa89b9009617242d9802f191e244c8e4402f8ffa15540258041008e00bc2e486190dae16cc53a925516da154c2568db28ffb185438189b90096011c2e486d70b6630045d68be717c613340b08a770a5e1ff230ac555087e26e40258047005e172436b861518022eb45f38c11099a20cc3feca75180d18564058555087e26e40258041002e00bc00885c90c2a186430d85b3170a2db459b841302be13343fe87cf20a1202e2aa85c90b66202c8e48cf0948710fc8398dbc9017155421f89b9009607cc023802f0b9216cc3d68a4310163282521c15f191e244c20993d30ffe411c64048338a5e163c41947a79016318a0a9ca430f4e055c0ad8153175529f651388e30c8115564dc804b008e17242d9855514fa12bc5fc4a7d895e29f253fcbf914fb37dc64e90691b6515564dc804b0082011c01785c90b6629d436b8a790aa636f46008ca11c16111c247841320e61fec0ae88151b2e129438185931c29154e2a98bad17ce301c2668faf088e16342aa455394fa37142a98c8e94fb111c83484131da632a253ccb85163e2db48348b368aa7057c2a94a77a2b23eba53ac0170022185430c84770d8a29ce29f920c94cf05746474a639d5e41f2530cd6b04fa310252fcda104ba361a52dd37f186526e634e86190c2a004400b85c11bfe11da4d0c513098526464c882ad134117864dc8483083d16b62ef85e10b5a1cb43224a5785e21c942ee4a55893a14bc7e74a53a65a3bea4f9c31d13e529464058bb6949f15847f44a4d856e08b417383ce94970ee415b8996948731cc3d38ba702c22f42520c6c90e251e9e5208c850f4e2f82520cc73179508ce9a58232947f0e9c1d280be947b0ddc4924a398ed220aa375c6eb0f060b3a1d6c61b1eed0dce1d683728fe30c5c15e83f48f57071479546ad862e0af41f94687861e0dd41f94567860e0f3c3f892fe89bf137c2b34667861a1d1408392710f561ebc745887b09ea199c35642d18d0e1d141684a35a10610f2519c699105528c6010801101e928be63485cb177d030683c80c08f031e04095498d931a19c441547e3820a1f8a498c30f06ea0fd22dec74f0c1649f4498887710e2212441c85b90b7a19a426686e4945b04b401e4a299dbe4cba513c6410442191241fc4830b9218923d3c15502b62ea22d7c5af0bbe102401646318a5e124c2cd92c322da18cc31880b7107e15fa10ec2f703561e9c10e81fc843f043410f4a2588f63b42505c701090e09a4332d1170c4e4c5c2e3905509a643ca124c26104fa405c2f680030002092471f92108b7716ec33285bc941301047d04a01a4622f0a4ffc6511a0527f62438f2d1bfe24524fdc00d13f310fc25749f7a41a031c75449f58e060b6c139921693e708543f449e7807247ba2b5c53d0d8a15aa4d6c53d0ad51abe16d93fd1359172e2e58b3f13ce1abc68449f188a6175491046af8d5e0544663880b02ba4afc67146af93ce4ebc0ae8151198e202c3578f9319e11abe66c848719c61c2c32a865d1a4a349c2fb912b2322406c12784c50d5d172e2e58d0913cf3c7c40549e3815e00322e5c5cb1017057c68945cb82ba338c0a7880b09be3c6c29e853b0902172a405c9d702a2331c0a7880b19e21c2c243939f0ad213148bf824f205e4baa405c80b2755034e06982ab2325202e0a88cc7006e053c1f2905b13c6093c04f87930f16275c405937f1e1e047c0a4807b2622014402c8e6119fe1934680480b813e1e3c721849300a6202c9fb49e3a0b6275c1f289e3189233cc3268cf493c7278c0068cf093c70a4c16249d7888e33c24e9c7510a9a2ef24e8c31d063e14a24e6c6150c3211da26dcdff090e136c818856a9373434482049b1861e0c5c10149ad84e6462a4d5c6f10df63cb24cdc48d088a43ea31dc2110c76389a4cad31d1b151ea6538903b0cf915563fe87fb0f9e20543d48554884f1ffc3c687f71c86109a325c52f0c951a967f08da08cf7167c2cc8d308aaf16342978556802b08f433d8015012607f43528eea8457179c249825b050e218c00180010456430a4c7c053092600d4223929290ab111c950880110a926363b3873093170dec1fb4987897e10f24c2c4551b211d1e3a38a81150a1d1453f47478e8e2aa43a68a9a8e8f1d1c3af8a9e93070ad44b446098d1218224bfd13b034124ae01a8fcd22f924a617582a091ef01c42ec843891e3115c78948ed8caa211c95948eb8b66406a06ec11f01b922f603384531c95221e2fb9308910306841da86470c8a) (ReplayFast.packedGroup 6 0xf411888bf02561a7c12382d1247e151445781a70e721d9446a80d70c720c2a1b6c301007a08c445f869f0696349c1fa831b153e233c3a288d48603091c01e833906f20fa41be88af1536247c46742d18806005c20380291d5213c2123c03d046222fc34f812b11360d2c2328017014e10141b6837d1166229c168830107f60e9412388aa86030df41bc831725c50b4601e8231117e1a7c095889b08ca005c053834b080a2a7c46a8379115e0ce4201802b080e007c01487690e0a48fc46784f10602033416844058812101c1a683f88697119400b812b014e08c401e8409080e0d2c1f883e7117e226c34f834d8cfa1bcc5da434b8696349c3a488c6869700f41a5869f05bb2a7c46a412b918e0b74095803d06fe0d2c2b0817e85bb04ac01e837f08ca005c05482dd1ce60d2c924869f080a4b7c1a688d4880b1d944a383f8869b1d2445780d711661f4c185434b846222fa16ec231007a22fc34f82dc825707040e281a7007a0dfc11888bf1516225c44f92490d3e0b7408288af019a0bfc09587af10f60c2c39c8749149e1b0c46a430b807a349c85c8769119d0b7620184070ac213c2118c03d081200ac00b8407003e00a41188d2705ba1b0c91f875b0cfa0b9e34a88ce85bb235411888c71a4e00f43a28751119d08c6118803d0056005c00f80290eca1da446a923f119e0c2c34280d725fa222c45588b3074a4eda06bc0d70aed08c601e8409080600ac00b801f0052228c118869b0bc6235454282dd0e721da491f88cf0d0a1aac437884f1dba0b9c464869d13561732173c5e3119600f434d88d5003e18ec71388ab05ce0aec1d291130e3e035c05d42dd807a349c3a18ea7119d08c645185af157208c418b803d08de102400f84050eca44a41fd91051d6a2522118c46f0812101415d8948841b095c6ae40d78ade15cc49888c0807b4f1453a803d15be1a041188774807b119423782dd007a0dd431380d7041a234c3078cda807b00f49e2834a807b0b74187820d07e60bcc01e84aa86971a0416e8a75002e007c04581330079035e34088a311a6035c39c82dd0d021a5c187820d08de11b42328017003e0d2c15983a5114e0dd40fb86210c1623241978d9d0d1222cc1a686bf11362a2c924916b0f5622fc44f808b112e158c2a68309170e1b9411487e311110b7634082dd0056005c10142dd8d52253c3408697002e007c4a1808b0632253410682dd07e60e941a542dd86f60b724a7c681002e007c4a1808b011e25342368465014e4d240a087ad113525362018017003e10149e28a428d53083466c42dd88de119431382dc89571a042328017003e022c35484ab14e915de2bb889e8b5f11bc00b8025003e00a42028a270b5e190234bc8a3056e22da307c60f114d1a0646980d70e72253434b81ed03e2233c4538681115d253623784650c424f1410693ae8c17182c46445e3881210142f149499d76190a4a2d22f02f924e617791dc8eff0c043bf90b89263101c20281190a1521de10a8e668f8700ac00b801f005222dc91f81b7112d1a5e23784650812100c34b81ed14551aa6201840512611a061ae891a841b250c11e820c857308f453a420d841a0ae44674231802e007c118420d91a6083406b86a90ee9083615c820d119d0ae600b801f278a29d4118ca9d011d083606b873911460a94340927f10ee1f0c49c82b911560834118807512874f1453a4939914600ac00b84051f060804104820f11c6232a499ce370ed924c69e2845a89f714ec27d492f88e23bc248ec1a718ed245e2219118922300d48e747dd87521f723e4c3150f912426245929891f711f48f9443b894210ea470c35715ed055629c815491bb00e420942e586360b923a8c69514711a6e1d4938081af1b5c06b45ef888217ba34cc0311f1d18ae0188e7e81ff126407f451d8bce3ef227dc67909f5001e035800686530bbc194443b8c0249a20aac47b267d00ee0aa803a88371a8c20d40d79a4e1d4456f8a331a4e10ec49780d715be0c6c4a68ba705ca0ea41fb846d08ca00ac2b1851d04ca4b3c90c8a9b0d2e28f455587ad126514764a88d270eaa2b8449c443b8a3e1464693843b0f0a1d54488443b8596035c56f831b1a4e25345d383a908da119400b80290ac603ec3aa893911c20354650939311f6262c54d40d795be2ba44a6846d080e101406b82f307520e9c1d1862b07aa253c48e89090b0e1a6c285891712860d1c95242bd82de15a206bcae916060af4574831b07ea11b4232837b126215a428e86990636349c41589490d2e1d5447d80d7128a4e4c3058ca2857b349c4a68ba707b22ba44c68ae9080a11bc5d282b90c86237401582bd08752e9e3aa894e974b2ba4581c78515352b7e56f88b695d3349c3a8c8cf0ea22a2a315c46f08da0e8c315494d9a4e1cf43a4894c95bf2b7c693443b802e10ea570c40d1289035e48880d712712b7e3ab876112992b76204840315b92a6e01580171536081256ec6970b991ec634a86c30e191a6623686990f6124ce3aa88fa8a3b349c00b802901ea03f428e8932959b0de472f4ab988de2ab61d28adc9557119400b80a69553373432b8db2954b363412d8ba485bb1024201802b002e173416e81fc95471e9c5dd4a439ff6290a14fc3b5053d2986530828704fe30c2550c2ed1ce92a7e3618f2c8fcf0bec3f34a9d8a3e)) (q (ReplayFast.packedGroup 6 0x17dc80c47c38882017c14480328f8312d49d746ffa15e1bfc9d743c38dca361c1e18d5c8f5f167c2ca8e1e8f072c947c98c3e8eff1c1c56844fb89f64152173c059088a123401a8e5105ce3f8c4098811024a1fe44009161082610a43479096809317b412c80488ed30a3c66c4713852242aa382c0ff08e23f843828f0680931b8c024848523be107c26285b3106a206a382c4f3030a452c3cf90cc835304940d446ff896a2e6a37ec5f508c506be2208059006a3f8c959807d1d1a104a043d0e3035e021a37ac27721f51bce72190b68dcf18ec363428985121e1a372c3bf1b111b261568ac48d8f396423b45a98826104434784c70b511b165b08655168504a622080591fc64acc03e81290b4e083c423865510591ae632a8e128d630b6c90c84e702824732351c45700861a8a355c25701411aa613287368807100c79a46a784da1be489546a389ce050477780931faa07c407d4017802e26e234dc017139915ae00b856a8d2f005c7ee4685802e203a08dc0170235043e00b810e8d03005c951467f802e245233ac0172195199e00b909a8c7b005c821463b802e1b1231cc0170d8d18c600b90de8c1f005c71a4477802e11da06fc01701bd077600b81dc805b005c016460b88ae36422f1c041243200740a0808a8b9b1c2c2b945af9aa635322bbc03f0c7915ce428824f22fe402c26291108acf032490645618ff2237226fc44121cd12ae5da8f4a88df1c046c3428584ea172414243358da60cd2236c4c1241911965e98bd088571c1426f44098b1a43e2203c72314f9030685180c0880b099c1498840880711c478343cf8a723f821e6c22911d90a168e884c509163bd4314814f22710a0e0b18f78820b19d42a140b380a6124c40888151c861e2c05a80b322fa41d41428283020a39321e4c20103fe076c353867c875b1c042438851049e4f04805847111d50e7625e84bf21124efa1ccc6a31e9d0d7e262920886b70d7c1ad89b4868b0d1c1a2897886e7005c7b38b110e650dc60d080c086db113c8e1435186a604aa1a6c09905390d2e9598ed51e210c3607e851b01e90c2e0188872860f055c13180a0860b05645494301831618c2173c48d1ca2201421542dd9bda355462a8e172562380a168d2a105734bcc4084247842a190a122cd791c26193c708423185de3d22095c68d0fce035e3c186e681ab0a04053c03920c900f602f826120ad00ae6ca84411b2500a675a8644804b0d0c48f401f869e357200bc025116e00ac00b801f005248fc053803d048e1d7c17340a79a4e00f405386f30dfa3cb2054c6c30d2a400a053c0d501ae00ac0148017003e48fc23280a9014e00f49e2812b115e44bc0f4808b14e904ae01288b70ec2349c01e801708ca02a40538385048a08c434a812a848b00f400b84650152029c1c2830506760b42095c025116e00f420484071aba19f419d86c91165035e232884501ab03549e282b9080e00f412286950602349c20482a5278a1bd44d5876311aa009445b867d0d720e6436488b3025622bc18a802b0052005c00f923f01ae1c7444988e5111e1f0445182c7060638c41e7822d113e1f0c10487e8848b00ac0148017003e48fc01288b7054a00f4467875f1a4e08c445786a105b908c601288b7119e0c1c3af803d217221ec4728e310792227c4598373113606d41a883cc82570cec1e48d951b3a1fbc326925c81ab009445b82311a4e4f1406a803d048a0e140958d5d05a3365432d89ab1b3904ae01e80d5048a08c4693812b034e0b444d58305007a0e1445986c906e629041d6889f0d2a23241cb8567119d0c1601e88b306e20abc45542d18462349c01e833b05a226ac01e80d5048a0e1438986c3046200f406a8245067604ac0d3802b002e007c014923f11aa035c457839d225e07a44478893112e228c3e088e5060a2932122c2311a4e00f42048407061a1bd44d582450d42290418542458462349c01e89ab0056005c1228add040909160128d27007a00ac00b87731d862a7a118c025048a22dc11888c6848b00f434a8300825704ac1228301848e231a122c03d0812101c69386f5025600f42048407048a1b2433e424586020914185830d856a229a185cd5d114e0cf445943019a4e00f44d5827885bb2a7c3b9412b807a1a5409588cf118e349c012875f116d04ae06a812b05a300f435088ae825700f437f81830d2a233c06687390cfe1dfa06ac025007a005c014812b03a20b4439c82dd0cfe1a7c37f86950d4241840a988d711f2240447980d50efd0b7616880250256074401e889b0812101c37a834c85a3231c69380250256074401e8017005209143af82d101ee0b9c3a6803d153e1eb448142d19a4e00f434f8246848b009445b412b825600ac0148017003e48fc12282471a4e00f420484070de9091e01288b7007a1d3416e4245804a22dc01e86ff0d2a349c118c75f119d04ae09588c3113504ae5da889a804b0d2c118803d0056005c00f8029117e091c0d38301004a4a044a0830f0fba225c06688d502561f241fa88cf0e720c3491f80d70cce230428688bb09460914358412b804a0c0411888bf2502091c09583a7039100961808247007a08c445f869f0256226c1a58465002e029c23784090056009400f8029115e0b4491f830b06da0e8c7b588b304f20d1451188a6861700ac0148017003e) (q (ReplayFast.packedGroup 6 0x97432e82ab1c921e7472187f91022237472885b30a9e188c6cb87031c2921f698c88dc829b1f0c0a6835f1b7a35a40ac900e829b0d7c2f8814d1c511f0e43e8cc71112373c1af848d088236143e182531d95222678a8c2490fb33c41af85f11a2521ee531867c90e71c2c0ba827305b60e3c1c883a3066d1efe13987be90df17dc32046fd8a6a1bf2432c27323cd214e05e887d231a3ed23f2cff70e521f923e4c4870f9121462c69400908f139c9c148358df20e420d7c5fb035d20b62fc936690373c5c1e7818509e648a48664661828e407a144c44505111016220848d0f1e1e4c400878b0ff647c49da919923ee237410783090b4e1a3c4164211845a08443de409f8cc2100c6cf4005813e1e44409878f100212342508405189a11148f880051d924a442e78e130b3e382c14986470e463852407c4031ba12016136915c8f3f1284147905d20fe4a846e242dd82b21b8c40d82dd162510b621686428c5f1114246840122361e4404e854908c618cc3178e490f3e47c23e5c6511c311a2e200868a8b9b11042e643cda32e1e4c3c5878f100211048bf877b0d1e196c1e693b48f87315c709905f0b1a38623d9ca5118f91bd62b887de8d171f7c40093208c931e443e588648997065487b435f802a2f0a16ec5b306bd09de3788ff6845f0ab48104049a246331c018844500be12340248f8d0f223c442ff82b3045d096640988150f221e2c78882b31e150126950858d10223b2472182ab0169005616e86c505ba10fc94782590c9209dc7f38267008e026c212843f002a48740244277899609dc12c8441100909de2658259088209da324c2590d16132e04d84250c92132c02446c5888233c2345c4a1084a41fa324c2dd088a2cfa0c6c79d100606322ffce431002063216ec2590912211416e456d82da41b2211c0870845096612c92b705b9096612c8cf0899739c422b934d03da38ca25ac59b198d096604d8425009209646894405989a0a3c5c2425984b218040d384b520221fdc3fd8e431002205432692a12756063461284051a490e7e950818c8423213c745911e831b4334724856d23720e7c1088109031a214c3d94285a19e1fda12cc28505ba099c73c8fe7029e132c01a82592022133421385571a3a417461344cb908a119c7f3814f1cf2128412c9011099a1fdc2ab8b411a3a49bc9028c2684b339e412c8cae896b09646364485a2e24a8212cce7304b111862fb904a84b3026c212825900910afe9c690e084b305949d5842501363a04024424d888211145b541af8a8211da094c2a715d9036613992d081030ed4872404981022f0c66380470252166c25a82dd04ce01247f3814f256e211423480d9229e33c206cc23d1022206472187bb1c9209ec15f83b9037e047c7c3801d00c601947a681fd11c64ee4324404985ba099c1528129198e036425a862d035e3bd40a7804913362cfa024c5ed198e017c2cd88131022205478c87cb1c8620043c584850dc60964024881b08c210fc1264485890a2cfc6718fd302e231b20d7c48d094241fc87d8813102220543fc88010f1633c42cd81af167d12d60948cc705ba12d41478c24896b4adc2cd84a120fe116c4f242dd8fce036213bc65b1ad104a666380d9025209dc02f8dbd088243f47058275108a11a432b80ff1c2909de242884504eb196c6bc412981b218042508c4d080a4eba06cce791a45021e2a085ff08ed020685080d9091a331c0408087181a30046078ba11b2210fc37a408781b202046638c01181e2f9c5d08277229d02066638087050a02047108655256e360a040c48d20da17246c8900d029e10fc26280810dae3fe448440878942021c73c8dcd08820b72043c0871a4634940948b3e847319546b44129a2be195466c4087998e021c2cd84cb19e1021e0948cc7189a38446de87c3091609d42658ca1010e4c3c2d993370c461bec8294129998e384c2cd84cb1b9d036611c80d90942303c25a865517b5036606c864d198e1b1406c8129256e196c6c2412982521934246840109421a2c29787e7051e2dc486391a48fcf18049d5468ba4de2e42094c60109421f044cd88150f16204440088130ff218042cd848d080204a49b48dc8825312843f393ae81b3036495b81291cf219546c141299cf2388206cc6c5198e128409480d9100a49bc8a782b917190366663859b0802266c40880d90d151bfe01a92c68d17132c6e24129894204a473c86fe8253166c4cd8813102220543fc88010f16203c09482a5035e39e46e941299336204440088150f16204c78c859b09424ebc836814f1fea4a6c3458dcf006a04a42a9480f89963722362c6c5050b39e470842399786128411c8601050a4ebc25084b5051e2d0a362c60109421b12142c285090a08e43008cc709421b142cd899b1026204440a87f910021e2c67893af0f821f9a362c7c11c250a1611c8845256908e63628cc7050a08e44028e7911e22e52402ce791b990a1624584851b9908e604c8cf10472266c4098f191a46166c8068ff9050908e60238e1104ea40342e4823909cb13547fc84e526ce408c23b46c5998e20142cd86c4900b128470984b50fdf19546bc46c5894249bc2658b97096a1b12265ce51102a1e2c408880110261fe4220803505ce458420984cb02511f9e15281ae8fc7026433a90ae8fa7167c2ca8c0a8f93) (ReplayFast.packedGroup 6 0x2e140b1814b04a63572115c7e706be4524031824d04562e12126c35f0882100424691490f1e4ae43c888131ca2151c3ef80390f261fec2fa85a8845708ac22b40f180c62e1204fc7e700c60d7c04f814f01e2063c2f78dbf1aca2dac1268273006212cc9cb87888bdf053c031835f02b2331c59d8cf30b4b11141af848d04e627d4259878b102a12942cc8cf6831f36f447a835e81e3027c0a7806306be1284220803901e211849d78273031e1ffc3c684b3170911861af80390882053c031848d0296093c0c787ff0f1a12cc59f40f1813e128423093af04e603c416e86230e0610866bc865d1c290b7602c844106be16cc46e87ff0f321e3478884211e1503c6139844100c60d7c00a80f104a61dec16e85b323cd11861af80630882409c246814b029a13ac2a7846123ed13ae2f7835e88c30164220835f0ffe1e3478582b31901052e8bf854f1d95027e04f814b1b7a0b6c031835f09421094275813d02ce03e42628b3b088a016473687930f321e2c77f84611e1513ae1af8cc722460c1a0a5c09f1b7a018c1af848d094210940a58cc7060e111402c8e6d0f261e443c588131e161294230c59908b637446e68d6907d209cc15982b715ad0c1e0318b6c8297018c1af848d094210942cd9123165a41fc6a0409f80c60d7c22092b9229241cc26287910b66204c728809f198e4e141af80632292110483985b309420c1c0a593af04e6188c38182dd08af0f34202430786be018c22090730b661284127814b275e188c381822b05bb2d7c32e8b8a84570d7c8a487930f16110402c8f0b056610120e9c44106be45243c7879110261e4c3fd878b20e6215495c414d84a62ca20a5c35f0882409c636409f894217c448b859f275e21945c5406388c21a8c23084df047a0534031846109d60d7a031c4df047a0d7c0e982dd00c6331c9568307101d018e23082dd04560d7c031848d060e02843c787950f22390c3e788131c9243340a5827b030a193432b809e860f08ac031860115a60d7a16ec1d308c2137c1af80631cb60a3c246822b18720b74663889b0c9a315a16ec28f00ea1aac146c3070f22204c3ca87cf04c6166c87d843f05b908ae0e984610d62137a0e9c46103a607bc26f409f813e3e4c7098f931c16100c70a409f8c0212842cd90fb087e0b7404f8d9a83a7331c0e9806306be08ac12d80a10f1e390c72490cd0296195c13d81851a4a346c2018d2683a711841af806309be396c1478075183a3bec3cb87950efa1f3c32b8c590b4a315c12d84570d56074c2cd82dd1871074e11e804104ca0f9c782827b051a0a4486181d3215605dc7ed45a58c9a018a230c4df06be018c72d823d0c02005425084250b4a11840a786f32616055c0b18cc708be33b2379c265206916961af806309be396c00a84a1084a11842d2878314ce4c2a2d2c46106be018c26f8e5b0b49118623084df06be018c11e8041002a128421286f3198e3fec3c1930b04c6203e050878f1c86392413d8f3d058d1e0e26f823d27a51bce230835f00c6137c72d828f04b602843c78e431c9243340a5865704f62a640c2880f1b89118623084de8d8b0b6c0b3917a8d571e0c62645e3865a1b52275c15902a23e4c65044df8fce018e445806284731bcc3c7406386be018c447846e80c708e426f90770d8a08e423784df274a08f483b845f198e0d7c031815721ce362a031c23908de137c9d2907706be439c03144df89be10fc6c886c489bf182c237826904720d7c44f84df00c601962af8dbc80c711bc031835f002a01946c5911b0f221aaa26fc23d0bc511be2378cd88473018c26f823911263e541af85cb09d5224e11c84df11263e54647489fa1ce0d7a275c62d114508e626f8063047211bc80685c90ca213ac80d8d8688df1954031423989be018c11c835f088215cc32a865108dd137e305889f114e0d7c26f815f112636f226fc89f06be137c64748a780c618b444f860b11470a3c1af801500ca228c53b8037013a1e3c7218a991c91228e6478a7700c9227e305806304720d7c22086551902409c6bc489b847a3e2c58646b1847a0994358414da69a331a031c14d00c6348a447c28f1f323732031c60b111e018c4498dce912f37040af8c909127137c1af457782b20544652406384d208f400a85f700c6490c2bb845f279d15de2fb826924860d7c4428c61198d018e1af8885198e05640a8857711260d7c26f806291270d7c44284df131115de0a78269051e08f459985771835117e271845e911f0d7c4478461802a019614793e1088230fa031c885198e09a403184611b79018e11e8041084a10fc747801d00ca018c7a6933103fa238c3b782c12772191a230d28908c22042447ca7719e105360a6888b8c16348a3f1c91302be461a2afc16319bd0536678814d06be157c3f18889951e360a3f1c35f088217342b987011c52083652f865d0419157e0a684a1275e11041af84870b9a15cc38087e3186636146ae8d871e2a19fc66383f90abe0f0c0ab922c8fc711041af85730e0222243f18cc70cba3c5462c48898cba38923f1c1a708820d7c2b987010b9a005425093cf229219743c88c5910261f8c3e1d2911c3505364448dcd1112053466387c306be36f46b4865d1ba2222c64789f51b16058c807488b86be057c80748898f86348c66c835f1c52093c53b844114f6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3c47888063229a058c25292a10c5e027c2cc85490372181c0c641b98372134469441b9996a320c6458cb90b923a620d9c401091a0d7c1158445006206cc0dc41d38c9a32c20dcc20b06be06e40b1822b088a12348878cc7002a13440e9420b84160d7c0dc816302be053c1158445091a443c6638015195e36448068ce30a362af2105c35f0372057c64081b906be057c0a58655196106e60a5822b088a12341af8059002a39b4126878f04b2195440092a123e2173c62b8e211c3202642e4900d090613920c6c4630319052e200848d06be08ac2228031029606ce32d824d04b617b48b38ec90f8e1e3a0a5c22b088a12341af910f198e00540a5806501e23c440b1809f037206cc41081d2836706cc6ae41b986be08ac222848d0296019403184a50b324a848a680150372208463741b986be08ac222848d00ca3c4404f8c7f0e0a361a0a5c14b04561114246835f221e331c00a84d10372058c0e9c1b31b3906e60a5801509a208ac222848d06be443c66380591cda09343c782590cba20049508e23229613cc105414b84561114246835f221e331c00a81b903a6057c8a6840921f21e3c3ca859910021f3c8a591f109e6173c0a5820b201a120c2fb882d041b09dc310420b9c2e132c62a414b9c4631648068483098a052a0e9c35f002a08ac0dc8545195e403424185f7098a20fc12782731e221e543f18c1d0f9e052a0dcc425088a12348878cc70b9232bc20490f91c2e31542cc81951c463c1c391847114f906ce09e8846831f134400a414d84b648e20a5c5f70cfe413c31041039f3613b44358f1a81a7096c1af409f85660aac103879b1c9101961af8059088a1e3c3c987911c861e2c7248f0b055a1a62031c35f1e22111424693e8809317ec757401599e20d7c00a8e5b0fcd0056115844506be123403182a5087600543c48803122e4ed48cc914b23e20c241078107045a172c032401586be01243c89197159608ac222835f0ff223742d98791232e093c00a8487222a4f22031c04909424ebc115844506be018c3c89197002a15cc380820c80c711141af848d0f12200c48b93b52332452c8f881070612083c0318d5d080a08b48d980658f021f12031c35f0f124ed415983cc80930d7c115804900c61ffc3fc878d122e4ed41058cc680c7018c11582a50876053c1af803104ca00542e68f99088a23740dc85b321aa01941f293d31e1e073416282350fd101962508cc70f82424c65a406386be3e641498265108101261af80150b9a4eaa00ac06500c601246de80150caa027a00ac35f015e00547cc84451af638a434c860d0ac1027e222805f06be263c53d82591c52237472882b310521e1c9da4015888a02bc1af800d06be29dc0a7844500be0b7400a809f019a012c0698d7d111a446c144824f0ff24ed479c82272071034e547835e813f005404f87ef1af9027e1af8a770062111432a8a7b1c52034c652401586be0b7453b814f088a017c00a85f7013e0334025888d049e0c2c82582270f0e1fdc081409f8bee29dc222830b1c520acc3d9404980c61114032835f091a443c078814f02960124132814d09661e1c3c582891c86200440a839e8093019403180f1029e027c1af804919a10536032806301e2027c0c7414b86be019403180f1013e157a024c655009103c6222835f1cda0934117909c813f1114246835f221e29dc0a5809f1c863924078864d0c1a21f42ff40f189d60aac0e9406380ca02bc031835f01e22dac7cc835f00c62a3c5af40f180ca018c5b680af06be3e64246835f088229dc0a58163204e018c0a68461151e357204fc44106be1fdc40891f70a9e3942032c0f11b7a03c4611835f013e0a940d9824d02be053c0328445091a443c663803100b203c400a8307102a0b9c3c584971e1601ec1278227023e2a949bc87a6860f053c950855f07ca440c67742e7813e06cc222848d06be443c66382a5049a058c032805901e2005440988150f221e2c7888f0b049e089c173829310b22a92126c35f00620164222848d1cda1e3c3c9879110021e2c409914b23e23c2c03d92a1041e0c24083822d0f7a213c74584f50cda14c434585d280cb06cc04f8065088a0a9452d835e80cb0d7c04f80f103661114246910f198e09340af814f00ca169464742e7829e06cc22280f106be225c2598d8e849b1094222848d06be443c6638e6d0f22204c3cf41b3860e03c604f835f088204dc1268e11013e11041af80f1049a003413482a508820d7c09b843b029e128403184250366331c08b845b1352384c12b930f1b2e0fc487f8325039a27cc0e841b3854a11041af81370876053c84989170ff247dc46e84c50b6606cc728859f123a1abc74c8ca6836720543c582e70366466221dc35f080a4522078c0f1049b110404f835f026e0a9411584eb03a70d7c24681d3088215242a785990b1a47dc3fb87ff10021a2c3c6914b23e24ed48cc8107041e4482115c063167d027e115835f013e01941158dbd06be0934222848d1cda1e4440984a50f1e20048a584f30456443c9508599198e10ec222848d1002452c27986550d1630c46b3852d1e0110ee61f8dc51ba2132c6e7424d860e08ae1af824d08760934115809f08ae33541af82530799115e220835f091a058c0a584eb1aba0acc2a793b51f3a47da126c22b013e0d7c0318441091a) (ReplayFast.packedGroup 6 0x18c417b887f1fda21fc841814f04d220840e0927301020b24162843d087e077c31f91cd098a14643b983290abe0b742c9859917fe4ae46dd42dd8992348215fc2692646012c3118e890dae40a42358187059e0bfc112908305d217847dc802d082e467c04081df057e10fc26284d707921bc416e93d50b2613262c68d1885bb0b746cb4329960e368217fc29121ca1c9448542e9904209a416793230096188c814846b020222140c38225210617840168fb9233e077c15f84d707921bc44b88b930b5e164c67884c9180d0b3e02593550b99040616781010b8e0ba40bf8bb514e217dc2b9834b0ae206e423384ff12e219ec35242cf82020ba40c3819f0b6605fc5da88210ae625742b88cbd1b36062c2c4410185d2061c2a4817f176a09a488a85e902020b3c11d81ab0a120ca42c5863f0e460fdc16242cf84d24c9431141018ade09a4311854900ca3b7c0ce893f02021424086857112de254c4b9896509f20bfc348882511b60b3a2f4c2690c4605fc5da819f264a08ec49f895d0ae2366c1178c2085d3061c2a4817f176a09a417482250be217bc1348549044a012c76f819d2106142497d81e703e2199c37685e9249d17c60cf85ee844b012c00d8027018a06ac0fe82d905ee1dbc11245ef913217842d282d905920c648bd42e98096061c2a4817f04d240a49918623222a11ac84182e91f7200b42f082f7033e4b6c97d81df0bd30b247f08acc85d3031417445e180963ee42e9454984d215222e9c2f72106140c845811c8b9b012c8bd913f01fa170e288830d086d05869fd8bb302c230122dfc5a5059115862b08ad511c22bf41a18b008b53422c07a40ef9cda296c077878e881316a48398dcb1b86324c24784088b5f30445cc8ec71ba116a66058beb180a2c8c01a92d68b4b08ec841860e8b4316842d28aff069e2c222cfc59f0b2616346e190731809167e2cf8bff20e636ea2d2c35d06ae2bea2d0cacf15ca0d4c56c459f8b3232b460590691b95162661b8c35183241a45ce457384d2171c0f88925059115c613489610a9225941ae834312f23cc44b34559852215622b0c3b915f22b522afc9c5135e0d741a18a051e62273a2aec9a913860d741a189ed1e62272a2acd0e507520b022a7d2bb0ccd152614890e507520b12040c547052202022a3d2db210610da296cc2b0b5d146e2238d8a89eb014c24e917d0f3602d216ec2dd254113c60328d92866338dc92f833089df065c39685888997132c55d44ed9b1636f40b08c8e89cb0ed489444cf9346269419d89a689972afc3a08ac083b7120c0ed86208993061c763443b892610ea259c74f140512962df87cc892f3c34225800f00321782246c05306091206366876a88c725fc05d446188a610da22bc453244111160338ec4888343041af443ba2163dfc3c7843f252910ae0c591c6884b0f0c4b4424d899a093483444059bee381c74f8dfc879b06447f9439f91220bda1afc06519f90d2e0c0890f11310c96247849318890c2e02582db02ce04b48bc430785220f64162411784d2045a173c58f0a5e4552110c5f71e6a1c8c437822123aa0a6216ec8131e322142144c69705ed09de77081ce84eb09cc9704259a0e633aa126d2d30ab908be0c58cc6845b209c322422b890e19fc29e87c90b82171c4fe42118b3a1b642ac420f9272476a106d0052405076e0ed8fb0841709cc36280272315076e31d84ee83a71324267883c8373021c36341b38b1e2ff20c7d10b198d06367528eac829719e433884f0824f3a8417c81ed2255041e0638542820b19dc23b410391420adc45a40f1a4c6190a069c63b020a1c3a04fc47f128901ee73c8bc2800f076c0258099000e4ec4101868101c6039c15f4065800a3422031c03521b6104a00acbfb23ce2ff2002c35f0456001403280d31e210016081801506be08ac04f8031088a123400280f1198e018c069864d1d92315c2ca85c31c31018e00a835f0456027c32d8103000a03c4663803100b21114246862d01a63c4481b834b1d921e3c3c9820f0b2a20043c5914b00f60c240838210800b001404f8063152100160c6809f00c60d7c115803100b211140699037000a089c32b8cc71c2a3ed462640d381a6027a081c35f0456027c018814b013e040c850822b00b2027c1af84452056196c0318031091a1004316865704b63c4481b834b1d923e043c7820f024e2004116914b0f7a1f1442788430ba616842f486f48207027c0e9818d013e040c32b8c1d10a632ca081c103002a0d7c04f8cc7031e053c6308657085632ca0c7c015020612041af822b013e00c4222848d080239b460e878f0cae096c2f6809910021f7c6598ec9229615c49b88ca8831b1f9c04f410386be08ac04f80310206052e03291668207040c04f806304ea027c0318c4d0cae193470a88531c25040e031822b06be331c8498ca0813f027c69140f182d2040a04fc18f013e348c03180151f2a43c46bc409f813e4cec03180151f2a1ae204fc09f00c6005469188211f2a35e204fc35f0456018c2228015091a027c078814b04ba3c443c7865d100247c42e78d230b9240342418f950bee20b41068e14829736747ca8d9681e308ac1af9093198e018c00a865d01e23844711816f085503c62fb8273107d027e6508f95195d018e1af822b0062111400a848d0802443c0a581b300ca)) (q (ReplayFast.packedGroup 6 0x164c2cc8bff04a635da128cd8704a236822aec0391d99155e47e88e7154d13a62a0935c878336842c585a8868713a407c41ad878634b41e08d32827726744ed82b1135d03de2968e0681e704ec50840e1888a0382076c0ed068646ea076c9bf069e2722070c0e10bee020407982eb076203b4075817f060e073a076c08101e617dc1d88ea505d603840258203004e06b41838a9501da073a079c08101c217dc07980f705b2038c075908302fe005c080c1010653289c0ccc2170c8904063ee81ce802f1884311846b002d03de2fb80810096076407081ad01ee04f4079819901ca219c14c90e5020208843948a4f0c42077e2338eb0820313140a781df0201076617681d90412080a0efc06f1fd904060e782f71e0639bc0ff824f02020ca40734199835a02042fb813d01e646f4737820882030ccc6ca40f3810203842fb810105c20b6407980eb02fe04bc0cc88910a4a0a643c290e50e4202a48c187a883334b6c9398581144d04be05e8ffe820306b409e8081033204042878891025d04060cc81ad01c2070419780810bee04040ca822103be13de51384dd853219120efc729149e02940eec5711b290406070819901ca020407b81ad03820cbc0a785f714e2077c49c8209034a44d4771806d03ba188c123877309ba334c6ca855f0202097426744dd8ee6131426e843f01cd137626e855f0946157226ec2e91b363684202c59313c9091e31f840f096e10f20efc04b14e2080c19181d91df20a6426b90e5081e091a0ccc08101c206b402585f701f646f406280c704120bb418f81df053206940cc90e483bf07048f581df085e14920efc32f0bee0204538864103be44a4123c247014a3652199cbf9080a36ca123c589014b2704052834106a626fa0efc7750e4240720d6c17f01c104be776908d22d1038622280e0823b2f0c8a88ce28213039c5fc92b91b65039e07392b91b8a155c6de40e7980e155c60040e18bee039c1d88f550102039c75285f707623a4c08e82e114e2019408480c701c22ed433e895312ba1cac32283a512d220c40d68d2c821318045da889912e6257c4ae812f002e10c4219896b12de042427b896d2502241c4a9412f89560acc66c40e7823a17dc04080f701ce04bc30141db9ea63652097c2d92106012c0ef934303d204bc312846b018a1a5c7f640f78bee29c4241900d03b6188426e840f112a1912073c0e7023a0b6417085f7010229c409e80f7018a031c17b867d144e1c841fa81d081ef020408e82d901ce17dc09e8209009603dc2628247082e0cca123c2d9048e04f40ec81e30532188c87287dd03a10cce0258201049e33c48bf8bc2848f17dc12380c505ee429c2ec8642848f02640258fb91df21782073c5f70102047416c80e7041324e4123824281cf047416c80810c0218b419980c501ce0bdc5da896d041217644b9935112e90cce16c83f32106012c2e6802303c6178431184ab06662ed44b38969106224b22e6c02d176a22622e1c40d1b6516a64b2834512cd0c1e1ee937d0752439208ec11d05d60bc40408445060d04ae4b2896712f225a43fe86bf02550ec61da83b10c890c1e0258243211a080c01380f5a7fa170c07a411d80960474102802703b20c1a08ec11d0bee012c09e917b004e031410181d10fe20fbc78182479c76091a2c5cbc902c634622c4c7750ae3357428dc65d1b41103e34f8e9a823b103c356851b00ce4d0c0628503025e4bec08e451b819a02043008bb512ca25cc4b4869105f60b4c3eb88db109221c471589750bb23bb44bb875d2601103e0258203004e07642d44307809616a2040c0811a110bfe5fe8dfb193e41a46dc42dd83820b2210ec21d057f41cc2078bf517ee42f45e7421d97ca36bc61e8d37216236c20d9c5b31fe22f0a080cbf503662fda040c5f704d202042e382bf0302012c08080e301e6079c0f88eeb05b2156484186670dda493c3d486f10d861e1451382f70a061492080c10104d20c1c15f818100960404134822505ba0fac0e081c521063fb43b7821c85bb09a415f8181044a012c0408101059208d42d2887f249e03ec27c86f11d420bfc6d082dd0abd13e626b920c857f0afc41080810b6604044428187178629e47638cf0857f012c0408101057e079c13481f10ab2089416c9083005a22140c3882109f20fc417c85ae89f3020408082bf04d213260f882c8882f420c21f9234879b426421b43c98c3200bc49a863b076f008c0fe42bf84d2012c077829121ca1cac4fb40ef8096089407a830d11ee21fa040c10104d240a4311846b1d120204077818100964c8c1db82251f720afc17b43b78522065c1db42ff846a06ac15fc87f079903be04082690c4640a4235810101de1a8417f82bf124a478c49f42e78e461dca15fc04b264608947dc85e103223e7a077c08104d2188c74491150202061c410913f03fe4ba407783d9035614240c8858481df291c4ca408184d2188c7448101110a061c4108081030203bc15f83d9148e3302077c90f03020a9435089251dd224fc11d8ee1058209ec7e085af06520b9c00680ef16d90b9e5d68c0718020b9c5f3432993ae2cfa174c51b16c50afe040890f030209a43118e89020217dc0ff81ab057e44a432282bb148e2c146d042bf87e24fb2040c26902020c1c15f82692646012c814846b0202061c11290831f72) (ReplayFast.packedGroup 6 0xd2c06b892501522ab407a811d0c3200bc3a8869b0dce0f2431d81fd1f721d94906801d0c8a12e425e8217043e149208ec08b003e005c2e380d7124a17dc04080a9023a04ac1ad89c706c2268a095c96512c20d744bc411d9aba243c07840f580264ce2078c9610566257a06bc081003e0d2c04585f7002e171c53880d705c607c417580f10c321a6c37380d31e6240cc08e40f1803e005c06b81f10102022c078890f0385035e040801f0696022c00b812b01ae0cd434d40d781ae03d2095c081003e022c52380f59aba243c4c18960803f022c2fb80170102007c07a8fbf02030b642fb8aad07e628b4946908302561f741078100825717dc556912b262e11ac16c85f721060fd4333810b818e185490640f5802e007c0f8808b010203d41b780f1021604ac1aa8349139104ae4d2833f134d042e4b3810b12c104765da84ab01e2259c085c33d12d103d600b801f03e2022c04085f71f7e03c45f4896712d20d044bc40f19aba0474418401f8116020402585f7003e02a40fe8027003a03d2054cea5062e082200fc0170116020402585f70b92007c05486191f7e291c17480e1241a3aac31d40e1818e03f418684b911721a6a054c08b010202a40ee80d786b20c244b4834f12c902a62fb86010151007e5da84ab12d2259415a801e811717dc00b85c9010207b40f281f703f2187430d8fbf0116243c1a590890216035c7dc802d00da03c44b2896708620d14174896a81af17dc26081150196483444882ef05e608c4366928d09b9022e045811d1131022e04580170b8e035c41581f70c3629c42fb861d1f7e42240dc8827078204749e540d78102005c0f681f70c3617dc7df808b1dca0fe45da810a811703342fb80170c3a18047df861b03ee07b439c808b01ae0f741f7813d01f228c4844908309f245a424040d78c02005c0fb861b0bee02a67df8739023a04aa045cbb512ca25e44af896705fa1a3416983470d7e035a044c0f31b4209442c489a7136a0e544d2402580ce114c046851722dd005e044806701c2005c045893f004a188a045c041047e0c4c045402580ce01040f48fea802f005c07080a9030207fc3118ea70bee243c7df896112ca25dc012896681530224020801701c202040e6823f02c202a47d0818282c30fe418387f0815317dc4878fbf12d205843ae8757160a25dc054897882c336840b08ab2839b04bc044c0e1030202240408ea5039a3cc404485f70102038475282090622005c1108e77121e25a44bb896512ce1d7454041cd81c206040e6433184a20c264d393e71369073604080170112088473b80e10c0207340798e37121e10942c041cd9b4205840e6896912f207a41a9896484433bb4448851311ed07366d08161038725a44bc835712c104860b08da08113005c0708081011204840e68f5d03860c641838f50839b03840c0808101c2005c04481cd024202040708017011217dc08681490441048607081810242038400b830912821d440ff861f121e254c4b28977113224dc31d88711fd2236c349896c8613048404080e1002e02242fb86210c46120c12781c907620fd418d85cd121e088a110c3b105ee07ac28a8890824303840c08120841f289c760864482430204070801703a202261fc8153030620c44b483c31a59005e00b812101c24054107808900ce10dc0a38153030614444b5897312e225b425185c2841f005c097c06700823faa085c8310b16357200bc121010217dc00b831d1d4a082200bc62d0c02020407087390242083c2fb822103860f741f788672106005c3b284f6802f18b43008739041e070c7ae85f723063c1c09780170216020a097c5f70c42120c0d3890f1f7e25e44b28967068e0ba4097422181c2060404080e1121e20c466c420f82a6060c4b98f5f041e20c45b08d2d1af235d4640865f01b6217c3f685ba8243057409085f701c2020411083090a8e060419840ed81da133a2a3c76507de0cee513824286630744110430981c20604110812101c202042fb81d1039225043a8876503fe289c322861f0c0e3b02110c1210de21ce407080810bee054c0c1895304423a94104831f06220c5c4bb896512d2246c19d833112cd088644c86fb14e217dc4af81d910620ab415989410eca08c44b18961211a289c1d2861f053206e423141d996c234b40928c80824305740708181024104be6cd8b631b16365c5f191d31871048604080e103b2069c2fb8621090607440e483dd07de04bc11081eb087e0484289876711221372090c90f12e225e44b9895312ee0424344854d0b7a2e140908ca083d723dc2a341d98c4617dc31084830c02054c0c1895303b2257c184897103d625ac31887db0a3246dc43c8ca08c6325c44bc87390eea1dac4bb93010e4a38dc39188710d0e259c084883913a625920f5c07709462dfa0ecc73903d207ac75286ad03b204ac77689328c5f1dc43ba87251e890ba61748d948c1b039c6ca4607813218ec2fb91c514e2181c90080d28c0f1bec33e84bd097214922ffc115005917d62c98e0a8be30ec499a45ef8bde0abc1568a3a8bdf28dc15b8a5c8b9b37445cc8e07088e17322f4c7610e922c3a2f0c73d0eaa2c2a2e6ccb31ba230442808e148b5337442238b988b171ff45358a6f068229b22c4c9d5141a0d044ee458192ce25dc4bc839512d115c61da83728abf))) (q (q (ReplayFast.packedGroup 6 0x34c07180e4841f349c0fcc15d01c906ce00b827301ea188c2e3846714e20e240d981f9082a1dc43ba89a11d2107e624181b3002e009424582730712236421f83910c4616cc0a781a101a506ce00b8273071206cc71c87708367005c2458025090606ca0f5cb07021506ce139838911b20e4431185b30366053c069819f0f4906ce07681a1811e067e3b085e10bd1023e4ed874b140d00a600b82730c4617dc012848b08d6023c11d819f0a9216940d590830192044c0bd920d01760e3c1c886cf0051067e04782350476005c139862303c207cc2fb846b07ca0664322876f0d0a043c0e7419987ca0e241d786cf022105763ad8749141d04461f292dc811f005c13986230b8e16cc01284830916023c21f811105920f9c415817b0f5a088c0694111a7a6005a071c59f14fd023e47b801704e615641e58085a1060f32012c01708ce09cc53880250e121be430c918b004e19f427e808189ae130a012c5f7002e00940b3814f05b6012c241848b08ce11ac13983390c4616cc040843f0222023c1b58aad0152038c90c8fb9003a422c8e684c522d213e436a87210109023e00b802502ce04441398081087e188c2e3814f08ce0b6c2fb838902ba24e4752820903420bb40a1808f0bee0b6c02580fb0f52006c367819882bb005c16d82730712122c01281670096120c040843f0c46171c2d9814f08ce11ac19c80e324323ee400e815d098a45a420a8085810a03ba0aec2db239a1ea4196908a8223020421f801704e6188c012814f08d60b6c0258549044a3ee42d2908b24324734047c4c5011d0216088808520e60afc3e98464822314b415f8db8811f16cc241848b1786039c12c4081802e09cc31185f705b623dc040808f155a02a490c801d086e05748e6831902220bda0aec01704e617dc23380250c46020404780a92432007421c836b09f21b5431f811799b204064c882b30556264a077ca03123e2712072c4b31409023e00b802504e6188c04088f705b617dc1c4808f12723a941048eed1d0603bc00d80c701ca10dc217843881df11ac2fb860f0eea2364320843313a1023e00b82db04e60e2401281670c46020447b85f701c6486400e8437011e145c08884630eea23643f98644811f0b6c025848b0e36143c27c8323065a4262040c8f708d609cc2a482250b4a486400e843705920f7c0f582f702223fb2012c01704e60b6c040838f08d6012c53885f70c4600942e38a271f72031c7484081802e0b6c1398619059d00962fb801705b609cc1c8802501520402012c01704e60b6c1c8838f074603bc11283df022e067c2e940179cf2005a00fc52d1a8e327c5418db8802f007c04085f7002e2ab40338a090301005e00f8041004a28240d9801f002e054c0c1815d06c6019c0208453011e07b44b4896112ca25dc1a7891e83cb019c020802d08da42220e6c06708a614ac21b84b71fb1070e85580670082024421b81e102364d0a0d9c445003d060602083f31e564bd206bc5c714e217dc0dc847301ae4832096c8a519b2228415388a8820303d404540fda59e2332045c04b01fa0c348bd88f71d0607f400e8fd0803f007c045818081af14142c240d388120bfa045c081003e034c2fb8aad0f56022c00b804b0152035c93c810103fa008c08e40d7803e022c2fb808101a602a40718aad002e44ac235854f003e022c2fb808101a6012c05480e3225611ac7dc80d7155a1eac0a780170b9207f407d801d098a13e40bf8fbf038213a47f68f25214a04b4128855f036633aa096c9b513460d1c4d240d7803e022c2fb808101a6012c05480e3155a1eac0a780170b8e1724538812d0c3249e40bf81010382035a071c0e301e904b6045912b08d64c5c025801f01a617dc55680171f7204b40e088670a9e005c2e482e9010217dc069804b003e2ab43d5814f01f60a6426290e509f21ca4306412d802e172417480810bee034c025801f155a1eac0a78231273603ec26284f90c1a1ca478440d3803e034c0c0410b85fe16a420440ed8b520bfa069c08b003e17dc00b8081009603b416c80eb01c6042c0968fbf01a622c445a833d1149034e2fb801f14e2005c2e3861902fe199c7dc869b0dce01bc84180d307623c92096c0e301d60b642fb8017225611ac33390830762073c0bf410b83e217dc2e48d5d05d2040c33390831d2610c44d482b3133103b604585f71f7e03b400b810b0c32022c040801f0b8e172453885f71aba0ba40b0869b0dce18ec083812c82c322d415a88a4825b29c400b85c70bee18640bf804b029e17243738a970c19042e04585f702163efc2b0410b811644ac23593170102007c00b85c90bee0ba40ee8fbf029e17dc00b85c902fe3eb430684c50216012c7dc80fb025a18ba08ec04b0bee171c53886190d361b9c31d810709f203ea045c01f029e17dc00b85c70b92020453881e503ee07e430e861b02fe06047df808b038a0704556886701ae04ac84481b9023a2ab40168fb900de0a64781822c825722c4456834711a1035e17480d708e606e430684c501f6047600d81070d9a0ca206bc2e9238a008407d84c51d621832045c5f7002e3efc30d81f7014a17dc53880170b8e172430e801f030205fc30d81f903ee07b40a780811b2a35741748103211206e430684c5152a041c36687710a35007e2fb80170b8e0204538808b003e) (ReplayFast.packedGroup 6 0x9d416a83e11d0644fc0e88525086e053c262843f0116304495c8dd0811703bc3b0875b13b9021e00b80250916007c23382730bee021c0458aad0152035c7f0858307f61ca418c920d266e03863d6817b01e1035e27f801e8117186400b801f08ce11ac13985f709fe22442c2858307621ca496e82d503ce07ec1444087802e009400f8467010e1cb4394920d0a0a22442c2819105ee0f8400b801f004a021c3968729241a141444884670b0a064417b82d50c3209cc96e408788ce17dc513857b0c8a43b47604025803e009404b848b2112021c5399028804b005c00f808b0bee29c401286a72052468c90685c701ae141429f81b90762160c0108019098602041238ea1022a24f41f2819103563c12045c3e70e063eb2012c017003e00942a4846704e60ce4538808b0c46435438486f91d3a19f428288910b0a28d42c182f7022618fc04082c50f5a05ec1bc897712e225943ad891a8117007c00b802501160f7c0c385491042171c415861908ce11ac13980e1044a169427f82c3273a28d2070c5b30f5a05ec11180c98b5e0bfa045c54908ce11ac13982c9019207cc0f081ab0226046c2c2402588ce09cc53880250c46435438486f90cfa1414448858509de376a012c5f704e629c42e3861908ce0094513857b0b060ec41e592da804b0f94396872903320cdc33e81f1071a141416e8584803f022c012801704e6007c35e85f701c618a437c83791d0a03840ff40e3802e022c0128273003e1af453885f70b8e20ac08386f9005e0de47428aad015207f451386410cfa13dc011839d0cfe12e42928319026a0fea070c3170675022e012801704e6007c35e8a7110421a9c81491a307a60f941ef85b30b8e00bc1bf83790ea2105c33e906d01c21eb434180d280530be448c80fc804b007c00b82730bee1894012801704e6007c35e80290bee16cc2e480e3020e1be401785431ee2130425c85d91cf2022a073c4211ab2374401d8cb28117361c07382db011603ec0b38e8301ee04ea071c01704e6007c35e85c9021216cc0128d870bee471433f8023012e03b445a88a52432063475e4029802e09cc00f85f70c4a009400b8273003e1af42fb85b30b9200a408386f9005e049c906908909823dc47dc810f00da17c433392d9066e0e1c071908b0239038e73c814f01c6023a087c2730bee043c74e82eb041f4b6427b410f960e44a431f8ea5021d041e00f801704e644aa014c01704e6007c35e81070df248340939089097a12e421f8029244e148a083c5c7002e09cc00f86bd041e422410b82db07121b4c46c920d020e03cc25c8f270d6d085e00f801704e61af41079089042e39e40bd87ad043b25e44b8875912d1085e21f85c704e6085c90684bd0972148c01481490d6d085e36686d301e61e141c4420f8022008c2aa8eda81cf042407640259cf217dc00f90292346005c35382730d7a0094107814f042e1914148833701ce0e1c16d811481cf039c814421784e644a446c8ebf0ab1083e00f90290b66005c353920d04e61af4410820f0212034c06382730a920b2406481ab08e6141c040420f804a007c814801701cf1a9c906892721121304064c2730a9216fa014c43f0a41009600f9029002e09cc35e92cf0591007e00b82730bee00a437c86190e06007c1bc8e8503fe289c32283170576090a00fc01704e600a4381801f22520ecc2a48ea5022d007e064801704e600a438486190e060764012848301ce2c1c6c38109003e276c15a89ae83b31e1475181fe81cf005c01487090bee1be453880c90cfa1864233827301ce0cec0ff90391e9a0e0c27e84372722130a073c01700521c242fb86f914e2122c064867d144e1c0c30c848304e6180413a8ea71d0607440a784fd13a2149421f84c5160e039c00a92b91b7104262d48e06819317dc0148645144e005c38186190df21c2401284830916119c53890d505223a7420b82f70cfa141c06484c3098a042458381159792172c63840e589e64312065c253002900b6107858f0b3235ca014c0250906122c233846b002e09cc53885f70c4616cc2e3802905aa079c0fd80cb06d20ddc5569083005a076408a8e85105619e420d88791c2a03942fa8a7e841f35dc2c98d7083b317dc51386d50ace0bda065c01704e6188c01481fb03ce0b542d980250906122c235820f019604563908725241a420c01680c9097e0e7a065c01704e6122c24180250c4616cc01482d503e2079c0fd81d9041e29c43c280cb0766043e66c899705662642065c46b21061ccc0168679022a106c065810f0a49083e3b8878503d72c1c0d982ff154628bc5a285531a41076600b82730c46132401440ed81a62a8c5178bc920d231c2014c01704e6188c2d985f7004a120c245802901da02a4752820907220e2418f814f03661dd446c41b38eda07aa076c48b004a005c13986230b6617dc241846701ea083c0d98aad01da085c1f18721082e483427e8a35098618fc26291330f5a039c10e40f192a603c40ec421791b205ec1c740ed8bee06cc556848b0052083c00b8273004a188c2e385b30906119c51380ed07c60bdc841827301ea188c3b59169010a140c28f84c3241a1b541b587ad10f246dc0788c7c81db20ac0fc80ed0f5a034a107c01704e6122c01286230b8e16cc24181b307aa0f841f486b7041e23641c7814f082e)) (q (ReplayFast.packedGroup 6 0x42c1ea829d07c2420c62e862708d6171c2e09317022e078471781f30c1e10f421c84bf0a2a19f436a836b01ce072208bc273022d042e038808f84e6188c2e385c10b92004404782f105d6177435b829d0216115c752410b8b6600b48048bb907122e3c0a781fb010a007c085408f84e6188c2e385c10b9216cc0088735053a00b47178ea303e20e440a7816708ae06ca016c1011b0e00b4047407184e6188c2e385c927d60f949078071024f0f9431185b305d61adc09382c103e206640f5412785d60bcc1f28e9703d501c6139862708d6188c2e385c10b9216cc008811b00e23c1208dc1e1047638bc0d581f3023628d2038c7350546450c176807108721adc21f80ed960e03b208ec15d140e1d0c50141158a660842011c4470dfd004e00980228227111c495410f890e1dfa086c4e32779041e24b902482071ce442e40fd85e216b207bc3251bae127462140f1855a26ea077c7610e922782073c6970349031e06384d70cce03ea032c52f007216340b18fee805300a422d89a8802f019400b40e38f5a4f2a008c01106bd038607180e10995038e5738ad90e822b92070c2a90251035e6f28bf31b5a41a464d4023897e008a045cdf117de377c6f38da91d3e364a040c519201900be4f689c313de276435d874106a100a621f8d9120fd00964f689eb0e9e37c2011c11b0a15005e5f7800d1b5100563c2882b0ac1004600b80810022019c00a85f7004600948938aad04e60602012c0e70029005e0408015002e009401487010046038a014c0110052114c9f74029804a11cc00b8011141202040778014804b17dc53880150022005c2438f6b238a008c243853d0a764834484844502f24ca2011ca090021005e00a85f701c100460128015002e19d404580230022008453885f7005200bc46f84e910f6171c3e489b107f244941fa402f890e17dc01787be804b005400b84870efe009400a80170cea00a40108a710bee21ec2748c1f1f09009600a80170cea022c01484870a8a17dc300833904e61efc35e80248053005400b8675004229c438380288117005400b86750042121c53890292346171c014c6f710f5005e00a80170052022c2438a710bee03c439c822b0f92449c3808aad01ae171c0fb8dff065e0fcc735831b119a04ac48d88ac81e3005400b80290116039e2fb83f901c309cc921408b890e17dc134888720522ab489385c707ee08ec07340298102005453885f700521f2489387010b8e09cc0f681f701c100a60408017002a121c53885f70052022c0718f6a811700540148017010217dc04584870c4103be73580e3835a22d2045ca710b8e37fc73588d1116a0f0c65e835306ae22b40fb88a48053020400a854514e217dc300833904e61efc38585c71bfe39ac012c02511a222d401481f1115a1a3417d86ea81030054243808b2051006655684f6802f00542fb848714e2005c38386f71ed637fc040867c802f005400b84870bee188200bc0150a8a29c42fb86010b8e005c00c826903da07dc30d8fbf1bfe39ac66c812b114222b44688d9505fa1a3432e86ea803300548938019002e171c53880e31cee039c9be8dff025a39aa073ca71061e37fc4918e6a81c7022c00a4019802e171c00a8a710bee006413481ed03ee186c070cfbf1bfe39ac09581031ab9006600b8019002a29c42e38dff1cd6008c00882eb0116136c752904c8033005c00a91270b8e29c46ff8e6b004200640088023065e48fc45288b1116a0cf404a408b8b8e121c53885f723461bdc7b58dff241a02067578021207d005e00a85c714e205bc38584871bfe15a200ac01508a6005c040801500ce09cc53884370c461c2437c92e6810f0104042c06708a63a52040c0152182021c00a8081002e09cc35e85f7010a022c11e823f155a0fea06cccef045e308a065c06708a623dc9554085802e09cc04086bd010e00540338041011607c40f092cf010a032c0f280211f5248fc44e88b5119a06c43af852d1a8d032e37c832d0711021611b823f0109022e0978014810f005c00a808701160f540658237010b114c04240cb87aa010422980ca81af09cc2fb820f0c4d032e03388f71c820242045c01704e6020435e808b002902a615a8d868117171c04386b700ce010480a827314e2114c0a38f97039a10dc16d8167106a0e62043c041047e451c11f82d507c2051419140838266020c3608e408103005400b808100ce186423385f708a623dc042843709fa483439585e28103005417582ed08d6114c0e14025914a22d445080290562361a00fc01f0eae1d74506401f93ba1d3c4ef4015802e09cc2fb80150c4a005c00a8025003e0204017c5c704e629c42fb80a90c4e06e41bc802f076d020600f8015002e09cc35e802514e2171c2fb81b9024e05846c34015804a007c00b8467010e219406b801501020fec1d38f3681030c5c13a40158916009406b801704e6021c00f846714e217dc31187090df219f428288910b0a0ec400a820905ee036408680e0802b007c2338017004a122c04382730c461c2453886f90cfa141444880d710ca038c24183390c0209d416a8e83227e149421b84c5097610fc040808b1b0e039c00a8db9019645fa071c785044207fa06bc017010e2194012848b003e120c2338273067229c431187090df2076433e850511221614277819105ee) (q (ReplayFast.packedGroup 6 0x390c406929f0f76420402d80b70afe17ac0de805d22820e841de41119af214bc2c691731901042e0028d6c821314bc2c680c88203028465f8cde81eb047c078c595085503b60008e54814f0ab405340e7893a035a070c0051bd9035e018848c81a700145f740c982c6484c14140c7877e1eda054c52f04e1009e24e82488027009c00940a5a356353a04ac5b7098e17ac524409189063e9c0e3841c804b121c385826d004a4c22047c15922c63974126408b80ca3422044d2f3103d021e97c872f0d9a11da040c0111aad01c62438039232e4524127814f0c464c5c92b40658ca200be0088d24802b005468380110f9600566848651005e19740178015002201c40328cf501023612041c4471d9502062478593002244246078015051e00445cb84870e72111c8df8ecb1026093c3fc8e570e76237438385b303b20472032c0111b9e02046be8d5d00ca39e45ee40658dbe0192040c081181e122c4224081851e123c2c9808117122d9498f8e9e810346fc40987911ede39b2038c01100e2434c6c24071802a00440388d850b260044147860107964c445cb8e1309d637ba038c0111b9d01262a88f10805f004470240158e720052014c6531c09005600a8d270022252c0148b0700e23a72016c22709e900a63a8811c802f265c52580f0802b005c2b68017090e00542e4900d09b23e6c82a8620802b005c2438011002a31740168029010200bc2b18a3303f100be24384710a7a14ec9068620805300a400a802d154200449628c5d002e121c0178a0903f204247db8487002231742d985c10b8e398c0438dff0ac615a4262850d029e020a00ac02d002a0124040c0811b0d01260248029002a00b400b8a0900220424044824f1822389462c8b990c563c42044c487034e180439d86270da20222040cdf1000a2ff46258a8f1b7101263c28029002a368400b8487019202943688620802b007c0168017090e00a4008829d002a3edc24385c10b8e07b430b8dff05f211da00ac01101a6121c31186270b8e1b4400a402d802e121c1348627004b17ec31185c1262e4f0a00bce79005200b400b8025002231740fc808e804b20ac04085c70c46093c01240179cf200b40148011002e012404585c90906188497c8b07011f023c6f8408b849e022c00f808f800a381a024c24f0102009604584f1000a0cca00bc02d0052188c2e48049002e009400f80110c0237c4128846f1c12312c5fe884d1b71005e31185c9241e41fc00b40498c46171c00892cf0d6e0bb417581490092004431185c70d6e0bac39a82ed259e1e1407a85c90b66180401282a1008207f400e80910a3203ec054819f01c216846ae404985460b02016ce790059005696780151b42357404a80e0805b28240088029005a00bc024826918ba07e406b408383820f440414087937a27a431b8e248093188c2e0802d005200440248e77249e0f6408d4049802200a4016802f18ba012455092c5020207e46c34049805a0fac1ec9083249e188c2e385c1262e004462e8029009207ec4928a2d018e41547a14049805a0fac1ec9083249e188c2e085c90b660044014802f18ba03d41619143146a10e4281843f0c72012c08e808e805f1e1441586730b8e188c134802f154239dc2ee908d009100b6504802c805f021c75184530ce638bc910402d805a09a40088029005e007c06bcd871c0e1954712402f80221804040802f01a71cd439782eb0ce21ada017c1a1005d02060408d90805f1e146d080a5021200bc28f8c1f039d03262e380710d6d023e09080d280e30c8413b402d80e2188c2e3802903ba00b475181f1003e0cc2016c623005201c40ee85c70022023c00f8015216a00b2047c0710022361c14e8100805b1adc01682ed125101c631185c70b8217240148011249e483c038822704763a8c0f8811b05e6023c5838e970589023e31185b31b4204241ac8d0f19ee41cc59181131745020e6e58ff1181501c690786230b8e172400882c124ce020c17586b7160e01c2041c0110c460b04933920f0b8e023c58385c900e316bc6874049887a144c21c402984e6188c2e08029248605bc0248776805301c40b582730c4617242d980c9004a00a41ea808301ae4d0c07680e71be2137c17f40ed818a1b12073c02904e6188c2e3882b002231740fc40d780520f841398071019200941ea808300823f1a014c27302d601c406480250c46171c2e485b3002200a475181f107120e4485a8167160e1804054402984e605ac03880c9004a188c2e385c90b66180401482eb0d6e035c00f80a881af059c09c9378805309cc0b580710192009431185c90b660044300873500522c1c0a382410153035c23782fe805309cc06480250082188c2e386b702ee00747fd40258c4600442ed85c70b9241fc22d802913da02a44ec882b18ba009484a80051c0902a63ab80a8819309cc311801102d6171c2e485b327d60f94907907f024e1cd40648ea301d9032639a83e5241e4fac0738b070191039e1f28f05011f4f5c35b407182d609cc98b8071090e0af2038c2730c46171c2e0801100e211d482a80e7053a023c1f083d52106042c08b408f81ce023a085ce2f130e183a073c0710bf609cc31185c720aa11d42e085c900224fac1f2920f024e046c0888f0503f60b548a182a3210610f425f8fb880e30044139862300e2) (ReplayFast.packedGroup 6 0x4402a805700f2121c04c8087011619446ac408ba6220fac0a481d1029e45243c88813011606048df80ef1a55022e3288d2680f3111c1d6405780aa015c032406d8ca22f2202bc4a117aa01b40089311032606ba02ac4870942004404c84470a7211dc02a92f7021e13ea02ac0d3094200440c340479a46013c49d8bc2806700ec0278447035a12240238079006609bc8388055015a44740a78c17024a015c01192910b2a16cc40c8c2121b21eec8cd8c2880af12840088c51141619446294055a21230ba019c1ad04ce013c01d81ad008e01e40458489006a111c1ff9071223a053c60b8125189e123c01192910b2a204c40a8819184e1fe437e878b0f7616d4208803300fe06fc0dd81d300ae015418183970ef1022e13391ad185d01e6023804f00f2014c22390fd1a3501e60d68267007606b48d68cc6808f128401d81ad008e001403c80110116128400880470332282c055c00513fd01e601d81ad00f2011c24480970156046c29c8eb126b2215c8eb40ab800a011c045c1991a0101e6326862d000a011c0cc8cfe808f05b47f34045853e427a01dc0b3020e01e40838005011602cc02784470942011c055812101b6331c3fa803b21f6204408287a1008a06e49798c94820b00140d28df281b7011c08280ab008e111c0be8165028a036a0b2c047012e01140de414582ca00ec87d82b919550486027808b0166041c0558047028a070c00281211be637ac740906b029e06ca0e1c0050242111c0d28e8120d6053c67d81b3800a111c2c6915518c9069600282d11bd1051604580b32622219c7f3826704760b72055c0051bbe02ac0238e11020b122c08240ab800a33e468b931100da064c02381af261d011e0028447028a417402381a5015633fa0d2ccc70076001416b8c6481b732d406d8d5a828b00140d28dde808f011c1338144834b06947099133051638449b08e631d324c3a0d2c005034a02ac70841a5a3d644146f0800f0f41041e0598107011602cc0d281b3012e011c32680051a0206f6036886702b6118c21e83fd0d2d06ce04581b3016506e60028cc7007632620d9c04704ce193400281451bdd069602780b320ba344c22383ff2712193468f40b3816630920b2cc7b090a3542059c04f1a26022c059804f006a022c2238267084e404463640b3806a111c0b28cc701664a22045c04f01162f0c22381070019022e0d681a5009e2f0c6898d231a4a022c2238491221e331a045c0350922111c1ff808b20ba06cc40987910ff2152c8a441b3800a4a846f3408b894201b48f59311032606bc0458d26835f0bb417786b50a6d06b6027844726e90696027893b0c9a303a0d1d1570169067e25080111c210666244809709fe14e47c291d708ee3b7c1da8a35033a0bd4404404f99e2013c0c8cd13031b1f8408d4187890e026429c81af08ee17e427f8eaf23c224ba0c0c48f1a3d05f6248939880cb12840328c1082f30a1c7094177845e441a027c04f19b1016e32b805a82df390c0b7404f809e2cfa0a3c605028d05be0c581470c664612082c86700da0264082404f99e205bc027410588c60bd408c843d0bba2024082416f8c9a046c2258d911a45013e02781071a4905ae247858d0af9041e0c3811a80f300140c384a102dd013e6788c251a4a05ac03c8177006200142498107009e379c2c6852f0bda459c4629048809f124c225817907e24fbc36b844b009e17b412d916710c61e5c13d885b0c2616cc779841f09aa11a432286430baa103a0bcc6571a4d041e01880050926041c0bc85ed04b6218c1f886e90e460b9c13d86450d2a04a20bcc6571be105ae95b8bc282bb09949bc4107889623dc27f843509de175409a87e5251501e695b817902ba05ac0bb8493000a05f403c80d7221e10fc0838df321223262083ce210906041a0bec053000a2fc46098483211e2ec409285c5020d05de250817682f3349495b8c251786331c0188053092644340ac878f20f6195c721887504f60614693840325dd05de0088d2282df00446f6416b9aae058625080111aa9041e71081071c3105762508c57002231520adc06d0a0613fc23140ab84de122c3d080ab008a05f20a3c52f253d05160c39133102e4d841fe8e65040101e62cd81251e8e0ee48a687930f161e3c721803700a643ac92680788277433c3c7924082731e8c59541338dba1b7c6bd4029805230ea097c27f18ad04460088dee805303b46d54015802a4ebc80a8028802b00a49d7811121820052085cef71ab900a6014810b19a600a6088865d275e04440088028825b124c2478b9e82231104088412b886e48942ff412988e24d8c7a0412785be0d0a088d3af1cf20442090c52f19f503b6140849f0be6094c32488630f3a03b2088d3af0c1604441af8c1108a64ebc6c3801122ca00446e88e2521ba3162088cbc3275e0d7c0a381210222121c38091170b66049c26284d309c24154313824f03463342088cd691a123e8c0888d7e82434ebc1af81470242121c38091170b66049c26284d309c24154313824f034633c2093c701090e114c2b1852b08e614ec35992210b5618f2090cd0906be4ebc00881210caa373a090c0111f46195470c8e13267a32c208dc00519f9045e76780a0822713cc02ec06708c1016e24e85910a5e47ec02d882f0bce4a7a02dc18b0a5e47ec0ad882f106e))))) (q (q (q (ReplayFast.packedGroup 6 0x624f82871dfa096c00180010345069676a910a833f3bdc0b5419988e23dc2010c2ed2629004e010801282fb05f433f4193a54e00420c8c00d0191043e117810e831b05140618106830f032406180ac8303098c051417d88fa00420b7c18b0115001600281da82db00141ed416b800a36520b2c00517f505860028b18828f00145e74145800a2e02099c005089104be0028d62825b00146b84121800a2fd208dc0051bf104460028bf6821f00146a14109800a2df2083c00516d104160028db481fb00146d140f5800a36ba078c0051b6103be0028db881cb001469b40e1800a2cc206dc0051b6d034e0028d088193001467540b3800a319a056c0051a1502ae0028d0c814b00146824091800a35d2047c00516fd022e0028dfc810300146a2407b800a381a03cc0051bad01960028b7280b700146ec4033800a2fb2017c0051ba900ae0028b4e804700145ae400997f2001600284a1005e0192002c65500461da4612802300b6111401184a100b6019c03d8453210a047c8608005005601940088e1901e232c2002c4a100460014152801500560202002c07b0056128403280110046001402d80672182114c842811f02820024019808b0aee45243ca87b9210e3862019c02b094201940088d8500ca121c002805b0046019c250807b08a642140a0811f218200ac008826900661ebc70c842b1961002603d802b094201940088009004635ac11e8078800b00ac011800500ce114c72584a100ca00440478022800b01ec002802b0046010424984a100ca00440048dab1ade3cfc6638039047a09a404890ff1ff6378c6fa8f4d0b321062047c0151a5d016e032800509420444015c65519b2016c0328269004608f405784a1015a003421f808f0c063a3c00e92191dee00aa047c0ad015e016c00680b300ca09a4011915f0156069c3d691490f1e1e5472187cf011e4304405818b014a382c1268ca8811f00140d38065261a12d40478c96816701941348023047a001424380330166180c4ff40b3815a02bc02d800d087e019424382690066008c055800513fe019c8609085023e194465980f11c3502b602d8023047a02ac0028009015a36a46de90c10c0637146478037087502b603282690012121c0198f6880db0564676405b80b60ffc011806522be02ac03680d3180243041808c0680db0194134802322be121c019806c8157331c03284a100460054134823d21fe00140208fa113fd01ee03d806481230194011823d04d201047fd8f4d003a07f422f92bf0ae5016e011805b00c9022e25080650022166c2ca8e0c80b7457c02d4081810201960328d2281070fb452b877280f3008c03380092182114c3018dc9210a03d464840779aba04cc6c340658fce008c45e811a80b700245f34057876615ea021c29101fa4f42004c0570942002400893aa8013128402b801100460a3c0218c5500460194033844d00ae10dc279800900b6010c250801100ee0564862807880ef015c03b804302c101e68608e1680ef008c809806580ae1284008804301c1016e0118f930086067c02b404380b6002401184a1054a015c0088075008608f4132811b089a019c47b843720264af403b85b30a2e096c032807902b2166c32b8b1315c62ad4370823280f3151404d8d592262166475b8b1280cb008c38987368087016c0118057047a010c22688f7257a3e4c32b8e150e261aa202dc00900460a3c25080570022046c0c88ad3202601e461c8c2f00ca166c02d4079894200240118057023600442268067086e404c569819109e6124c0328d3302b24314954406580460424146903c80b711740644043800a008c7c98dde8013128402b8011008609ac6068023008609ac147805b00ce430402e8661025a13cc0328bd51742301c0c5921f0a5e05ac004938680cb010c135818d1801016e021826b01a5010e021818d00463df42508057002230340118043031a0a3c5f18c010046034c8608bd51742016c60340438046010c7d0811a80af008c7c9811b00ae02440114057a75602ac02b808300ca384202bc0570106019403c808b1aae008c147901502b2019c2268c5b1c3a039421b408b80464054045808300ca3552045c023202a022a055d0150045022e03c8023051e015c041806518aa05642cd802300ce1134842811f1c2e05bc0c587b480f3008c03c8c0f004601e40418bd500ae008c03c8083051e01946068ba10046113420e84c52122301c3d690b28107404c01140659522019402b864d1aae020c12d815924721e3c3ca87cf1c32051c62b40838046303c03cc44d1c66071c8ef407780ce113494240659096008a02bd0c10045015603b8952809f09f409740478f224112011c04727522cfc01184a1005d008e32a8022808b0f3c78b87230a1214140ce92330089011e0118b3e808b0e9c3b8403b8a72121c8eb8f85199e138c022402399b200ec9f1802280671c043324023806600ec027804700ae01542508011004601e403287af030212840088447010646fc12788131cae1e44385914902ae339a032c651006a111c03288130f8501963c887f92292104c0ab85b31f663682011c06500aa015c88b85b30046301a02bc05509420044223840b00ae2f0c00283ad08b6022c6fa84051bd5022e22383ad0155015e02a84870942004404c805700f2021c0458d570942) (ReplayFast.packedGroup 6 0x61c00440278012004c9f981868033030c006843f095e4762009c009002600640418027005600bc3c7806f1b5100be0178d3d16de44346df402f813600bc0a68b4b03763c42017d18f16d500ae00980190106009c6d480090136000c2718155154a01bc3c78100804f0024057907f01de039407e8107103600c499581a501e900660098009000602bc0068019010641fc013805d1bbe34fc0ac843f0072459c3ca87cf0f1e390c12d8b7900a601140c48df1081a1b6c2ce8b12804f02bc006802708861e3c5aa916317090066006843f09c600ac83f803f02824e8c02187851faa03ea009c0090026006401780a10932019406b407781362a92032c009014234ec6e2800904b6062c036811680bb01945bd402f815e003401c83ff005e025c2f6825b22ce01dc3c7864b1bcd00be02f8443172a2d540b78b8c8033000c009800903aa032400c80af07fe00e400691d900ba331c03c802f02b214bc09d405d8072017c0458081060a0292009c009015e004c02e80b100560364674809b219a1e743c88aa5020102c6057907f003205ac00680e501e2041c0ab822f06c9017604d824b02d601740b680b1020a03f41318116816301740578039001a47640c0878f1c8602c2009c009000602bc0ba80d1002603bc0158a251e7603640cc843f0b9e36a424c805f20dd03be83f800d155203ba009c0d102ea138c057814104963c7409f812700261adc293843f0321035e69e8dc71b7e035c5b740a19a6a369c6d280e716cd025e47791490f1e390c5a08177088637a203bd1970f1e390c03b817704bd01de5c18b5115122dd200cc0af093203da004c00901a62804001400b82ce0f94185815d0396065c0d5400999e2064c00580e10012025c069847f015e000c86481710032348c1fc871100ee344c66386e51eb6338a03bc07719aa028469640198e46006421140a18e220fe46c383c3199900665148f0708e20062004c0e1001607340048c0d247a2fbc22180a101fd018e2d9822700c503fe0d18bb681c32f0c8fe80d28017064c6638bc30016346c691929d0f3a03fc001810f253a1e7424e80e11a25043e24e83ff02e64e3c51240ff80064d1404580031ce64a743ce8f19015a05ac8fd80a481c314bc90d403387fe3eea005c19301c200cc07f92cb16aa4b2c5a092cb021e2cf40058b8c821f47f459c40ff8066038407f93f316422c7458a8b1700162c6a07fc033163e0754001403381c200cc07f80ad198e022c052800b012103fe0478003088a331c056808b00060b5c0b5805b014a17b4999403381c2058409081110a5e12740a3816507fe431c0c5849d0f3a20ec866839b022600ca070cf1f000639cc004407b8c124a6a001c193000501be0e3807b08e206f2001ccf10006348a032c4431bd9000e6368109021e030c03280d30006014c0af914d20d2409c070878f0b6610fc721804501fe13fc73d88f709de003c00e806f05ee04d44e88529062a080a0afc109021e0194069800302be113c27f92af1cf623dc2779083026a274494585291d0e0c54846415f8186057c0c68ddf151a35e20c6c1d719f9057e2218cfc821f034c001810900ca014c08784cd229a409c0af878f0f2a10fc2218e430f9e011491e81899a7e42ec6f8410fa47a014c087902b1a92075c69f410f887e110c79d8dde8213034c7ac8bc281c3110c80887f71002456c279849900a60ffc2f6917480cb0194654806501a6008c001803500a612740708ca1060a04240618c788213295464040e1895a11fc5d640659a36008c0018053093a01945298fd701c209246bc40e181863522032c0d31eb2034c0118c010a5e12741ff84af087e0a14808402b83a60032011cf1f01a5000e0418b6d01062e54041800303b2008c5478b788047020c0018b79037e008c0ec8083166e00ac1938b6080573bec3c78b61004f02bc0e1800c80470764041802703b2020c00180af004600ac5978b5b16ee030c0068b4d087e3cec0878b7480572d8402f8499007202bc061800d087e00ac59a8b271e76062c0c4907a8057030c02f849900720ffc79d802b16a62d44297815f027500ae5298b8c8047019407081090046017c529818d005507660df8f590399074e21f8f3a839b020c58f41c7a40a070e21f807a837f020c04741bd887e412a0b7c25b20ad043e26690b081ff37c432c8d6c80f7129c233846900f5032e07f8d7e810b02bc4fd4083a7e6034a03dc05f0932390c40090cd1c92061413d842c80bb05bc0874003800601ec02e808316da2e542278b6113ce1e3c72180851cf601440228659173102160138b6081074fcc02e407b80ba2cfc8f68bc280bb4ebc001d23d037a023c8608067047a0104229914713e2017404280cb11ee48848428503023e020c04580b3015a020403d81510316096c2cb8002837b06f496491fd163d06f645e808e80fb126420087df0bca412a023c03500a601f40238788804f009c5c640a18e4602820ddc25b179906e66aa8d3f151a34b20d9c27326f106be0ac8002835b062c68f40b782fe2ed44b4400b84fa062c24e852f016e002c3ce41a38cb22f220cec2cd0faa1c7a09cc97d056e260208ccde701ff2a3460340b1a19a016a022c4a708d21c8c79a80b111d1010e1e78f17023206741d8804308ea11a402240a181fe4cac23888070272161a001c90d0141)) (q (ReplayFast.packedGroup 6 0x9b40028b3f006200a47238805259a10fc13d802c80532cfc663817701ce1e743c887f9006e00bc01440379b32344a00cc02b167e00c4006800319de33446318037019e366400c8cc6806f127c7978cde805703b4006402980063282002c0030166022c59f800d013600a401584e709a200dc073924b198e4e1400240378002046a015c0a5004a0322014c00d09c6000405684d10052067c0644029890e05d4439870b1359009624f85f30056400200ac70b0219003601e80151c2600f4055803d1c32011401e800d093a11ec271802506ca01240a785650ad6096c12b8d2910e6339a012c185045e05a47aa4015807a003401e80ab002a011401e803100a601c424e8305004a33d46638d290186092466e402591f600f46f7804500a601c424e8031060a151400a803d19ea110c66391d3027a053c7b7820b00c606ca00ac03d001a0134055400d9962000e023800d255e009400a800300fa2cea012c025002a011c006844f007a00a40018efb0f1e00dc020800117124a545c8404190c22e1a01bc03d00523bec3c783ff004a0054023800d089e000c27f8e7b00a22d0c24f91750bce2d0200ac03d002a3494023803d005200342278151093e0d940c281df094d005601e8037007a386401e805314a600a2001c03d008200a4001800d008e4b2400a87d9069a43047d481ad04fa2412020c00d008e11440208067019a04aa001c04725aa003402392c92182016c316807d005211440008dcd1df64374001804f0f1d000e205800300523bec3c78e43001a011c964809721ba35da027d2951b0100de03b8029804a00540148d56804b011c23e91f3001b00f400a800d1aae00940068015015e34fc01b8d3b0cd601e201bc047002a003401b8f7b1a9100de0328025802a0034027803d16b200940008b56804b00340278015169a017c00a8037019a024c5a88025093602843ce87911692028a050c015007a42dc5ac4093802a00f45ac82392299017e00a803d16b2011c5a3805f10d22d2c3ce8f7b0f2245345a840799a5a34fc69d805f84a60352027c03d001a00546ab8047001a4b5400a802980023552006c00d008e1154023800d08f2129a006c00d00be011c014800d25aa024a014c00d167600a4006804f002a08e4004404f8052003401b8079087e19bc0d4804f0f0d024e0008dcc80f33cec0234029800600340238dab0052369423d8eb316ce01de1438076805300340148047006e442c3c78e43000636ac24f8287200202d41d58b6680530034057803d00fa00a403e807900b600340a88093201e3592049c0370472442a03cc03d001a011c03c84a91b5501e601b807922161e3c7218e49007a00340578a6100fb12a40234079807a016c0a88d7d201e378a02dcf1f008d00360238f1f00f23bec3c78e431c92102c0018179015e016c006843f00f23bec3c78e431f4a102c00184cd20d216cc04990b7172d016e77d878f1c8601e402d840b0006028203cc05b1ada102c0018def00fa02bc006843f014e133483485b301263bec3c987fb0f1e390c3cc803720020ffc5bd85a300f216d42db85310a661742049ce4b047a423404982cb01b9029e03e840b000637840008de280fb01f477d878f1c8642dc77d87930f16011c05389f9204d029e72393f3087e19bc5ba4097850e43a203ec40b0006011c04b807c814339a472440978816000c7d28dee80fb11f49f984a724aa2e2202dc27d00b501e6099841080b7437477d878f1c86392420580031bdd011e01e80ab008e0054040404780b63bec3c78e43008e0a1c874808f2182022a02dcefb0f1e390c85b805a80df01bc7e1812e80ef127c8548874808f005404090a9007a40040554015808e00f40558287002a011c01e80aa80df000c06d4015802a127c43a879d0f2200dc0374071807a3862023c047095d01be2e5809c80db12a46e74065a202453202fc03d1b9d00a60148d6080bb00f4692404fa7f23712023c04f002a10fc24f805d008e0a0401e80af001a39a202ec45519e1013e22a803d087e013c4f18dce809f113c22a803d1b9e00f421f80151b0a02bc6f78499009e011e01b8875150e1e743c887f90262452200ac015004f4fcc59f4015811e005401380c8808b00f45cb4027815e009c02280c3008e00344fc8144808f02bc022800d087e391c013808e808b009c5b090dd0089009e01380af047a175c7e44045808a102c00193f3015501162058003172d010e12e91f8807b000c019c4a901a500560f78014805f1c2c038402b8f4600ca00cc18b093a01b41b24013a47a034a001c0d3247a000a004cd3b1b7a44345b64003832600646d4800300120064009802b16de00c4106402b80122a34001c003003235a2009d3f3002500660018009003200ac01788891bd900be67e809b005e279c3c78e43100201bc86691cb00fa46e42bc8118805f2d8422191a10d3100ae004907f00b602b40478091008e0984053401980060064013d3f30029006600480030046004c67e8019004e01bc3c788ef2291009e00c805f093200e468e88ef045e41ea00cc25b0032465c037878e803300e400c81b900be126404d8305019500666bc8e0b007a3522009c0030012016c0568a8d0121000e00480af002600646d48013004e00ac2568469095e10fc001813d1e5202bc004801900ee2db42ba8f108057) (ReplayFast.packedGroup 6 0x14940a58e8500e5031639c850b0cf23a1408e40a78142010204fc0ad00dd026e01192a70e210176011873901260174022408f8126023c1e38044811f277c3aa89da8003008c1c08385013e002c36180010e1a0264396869f0d3a0bdc07c831d104501961da808f00c9023692c84e500c9021e4bd89690e8225e201fc0230f590096043803f0119005606280d3095a008c069847d002a269c3ae8757136602cc4da4015802a029c4d9875b135d002e23e81930015005601180d309521ce40088021004a032c4db88d9008200a404d80a108fa44a44da810307c20e244d38311062a1d4c00a40cb8e2e0312064c023002205ea062c9af136e1d143a6873f1366269c3a889b48187366c0238d92818310a42f5935e817f12a44bd8dd11b8a1c646e74097842a019a03ec0ab00f900f60558096804300843008f591786344c0498261017e16cc0608d25018604f432c8d27007a13149c2806f01420b647ba40c38126098406180c513f21402062c6591965030e041809311061e3c1308011095e00f422784cd192e4d1c65440c18106024c441878f00220ffc9bd8d1a817f3d645e1809304c227e43bd40b5844e047c9b2405380a6019a056cf5901a500de01b83a7016901c605f80ad04aa01c205fc5b1049e38f201cc0390886081c9058004817b2f549788d3a8177086418f806680eb286415b8a1480c3018402f406780ea019a046c08d167d02e622c8b3e810f050459f408381062cfa01fc03f167d01860308b3e80f7056403d405d834e017201bc2f1006d002e0058086814b23fc05240b38ec61ec2046c0610119025e18b807c8117110c98188030f22279c7ac8c008037006c06280b28017002c000407ba21a1e543e7878f00f63ff203bc68f00b212548f884290fbe169c29a935e8083469c9338064804b01dc2548070800f025c79a84070e46022c00392c080030094000400980123dca01ec03d000100ee01d80008017010400540b78082108a043c041010d02d699a80008167118c0004007800e0002058c009048902be0048832815728fc00040a980821a12053c00905c902960048d5c8147002491540a1a51a000204fd0d700010276004923a813744f40004099817a000204bcf61000101ae035800080d301a4000409380123362048c04101bd023e14b800081170a54000408981720002042c00907e5020600483f880fb00241fd407980120fd203bc0091ad101c6004809080df002413c40678012090a030c0610001019605f800080c702ec000405f9cce000202ec00907f21b9405b40559aae193c6aa4053800201ac43b4037874a0ea401b8aac805301040008571005202fa004c00901c200bc0618002809f12a4678402f81a600869538d228013034c25492a71a4603840048f3b087e04dc678400f92e2013c4a94009998e0384953800f00be12bc02e843f0012373470b8e1101123882004c0e101360024029400f8952034c00080e1254e47a486b802f004212bc17b843f001e36a409b8dec801f12bc21f8f1f254e33c407080551aaa0004070805511de003c2b7828f167e00c404e92b90f1e1e4c26288010f16244408f8e2100c64c0c35a93b280c700041478b3f01c2110c02a803111de027495c90730f1e1e4c3ca868f10021e2c3e79223260638444888e230b4e12c407481151c9d003e06980011cc201a4149805f00420174256802f018211a40d5800e80bf00040ad836c80bb000401082931cc202fc0348880806f17f401b405b86e2000202bc86700010066018801880ab00041478393167d014e60081371b7901464b5805512bd00260008545051e04dc0048dc51b5202a46e7404f836e25a2026cc071a9e37146f38fa51951007623f8cc30022027a007c00100420a4c730804d058e003c00e88e31361013690a80008093256415b8954808f47a400040458022331a021c32b26d62442020c099000100f605e84af227a10fc7ff855d029e40ca01dc19b0e4e161a008c00120ba034c97281950022015c2564011a5ca06549b6829b0076004401e403b9eca00ec882800f0036065402180411eb24a340a481c9039e4e2c1f08f62808706542c2850d095e01060be803da1de4eba01dd0ef013219d478f93ae806f177c323402f83364c4a012c73103360092016cf6d25d900ae221902680530ecc1b94025876602fa00cd007260d00060008c24802b267c15889b2801b047c8e6400b8a821b2c23b40058886104a000c0d31eb200045e14003806633c2000c003254e0002001c083011e003400084d10032002c00680030002020c002812f00de03d43ce84870f223d5c00a80e5008605aa00cc00b00620034000805d0106001400c84e319ca053c04e878f1c863f0c04840198016000c02e90dd0259002e0068003000201743168083000a002c01d80a4801702bc000800d01060014005848709c64cdc84f86f7003241fc0c8400b814a000e00180b30106002c047401989ce1292005c05d00160064040400b804a020c002813d00ba127c14383d704ae002c0b54025812203b402e4019a2024432000cd2300020172006c0030165001600680011a4600144c28019000a0214012802b02160032012c02b000a2cfc00680030052317c66b802d10da009466a402d998e039c78f8cd480532cfc018800d000600a46358d99019e3444880818e8053))) (q (q (ReplayFast.packedGroup 6 0x34c011808a806f008c48e400b80160d9a019c0231c1500c601187108053008c0198dbc804f008c650401f8046365a00ac033007d00360118dde8013008c60040018046034c0198027003e18b4049800117aa352469d8d331f56129c022878f0f2a10fc2278d4f0f9e02f401e8d3e80030004019802301a6009c00f8bc3001236846c58d97094e10fc22790271b26321c0128015002e089c6cd800785c204a4003400981a6129c06980331f561e543e787930ff61e3c21f844f005233c40058fab0f261fec3c587970fd647dc46e84c50b6600c4371902706ce0b2c004809f044e00e4102807f001a325a018c001004638546ef8e0b1f4a328402180b705b200dc04240298066008c40091fb1b7a377c8fb88dd1f4a016400d84950d1e16d4060401f8052024c00f864f181d007e05280230016034c0138fab0f2e1fac00f80930c9e02c4658806d0dc60d9c8f982cb002e37ba014c0550125007e011803301a6007c6cb8d8b17c600ac56d80c2803f024c32780930046384c0698125018e386402380d300da303c0158dee8017002c0694017a32e1e4c3fd878b0062110c488832b1f9602d482c4011800237c2007c031004a001448880b51f95002e0008d27001e024c15b82b50772004435a87750286002c1df8f59019a005c00f81b512b600a4509804d00e900a6188892112ad007e00b800f0286002c1df80cd00a228841888921143d005e00583bf001e03340db80510622280c49089c48023003c00880930772002c0d380290092005c3b980bb003e019c03582f50426016c2b7800b07760efc1e280cd056a0abc02b81b5036e017c029805d0122285a029c2af00160eec1df83c5019a07a40f68061059a014c0488a1a80c300043e887d71dba212438f871d0c9e18d433486630b722bd202fca690122287202bc00115e62b1c57781e90c6a06745754017801e00a402480170016024c1df8f59019a1d8c02b82b5055e017c5788ac7124207a4575405f801e033400581b7009a2b2450b892101d62b0a02bc05703d2017600582b5055e29140da8ac680af002c1df82af00a6248457881b514c9014e0058aeb036a2962024c097002100a600b800f01260ee400580530ee600a41d98051036a06dc02b805f01120174024405f801606c41dc813880bb024410d908a80af0ee441840298016024c7ac83b9005101361c28056805301340da85ef00ae0e1415a802880af008c0d3817e80a7024c00583b900a5005e00780110126005c04b83b90eea002c029c051036e12bc28f804880a30adc4ce404d856e0abc55b401780c2014c1dc80170125003e011800b004e02b4028800f180232847d2923d1bbd003e0058027015a01440078bad13f21c52007c0ad0016069c013809300a212a497687930f1648f402b804d001e3e9467e400f8046002c0d387ad0772325c488811f0192003a02bcadb002a325a028c09309524a9c0288be7191e3734092826100ba36a402b8047030a37142c881ae80bb12a45f38c8f13f243d2028c0231b79013e0008cb2808300040118e148017008c663800b01a500fe0008dd0807b200401284950c223ff40b186e3012a156a016c0231c2500a601482b70d9100a655782af1561009601693b4803f0bc4175806680370ffc400803108863e9403b8fca8033008c6a44015a21a1e4c3fd80190062131c03d80048003034c00092a700e1000601180d30002002e010804e8003034c9538023002a1ce4000809d240e01bc05680231d6e088a000c023004a034c00e800b002a1ce400d80010e220e1458385190a3e03e200dc00b003a009400f85190a3e023c00d4025802a1ce43c2803d0052009400f40298e720054014803d86ea0202014c0ad0e721e1400a80290702007a014c02301a611f439c817f176a01740148746804b008c930401b8036012c07d401d895e034a000c08d0002026a008c0b90049002e01180510016005400880d309521ce400e805f0082019439980270cf2052c00f80ad013a02bc03e803d063200fc22791b480bf008c00e800b002a02b4008873901e60274071401d8046002c05680110e7201bc050801d02f6021a00ec023014201e439c801100de01440058015003a02b4020809900ca0bdc0bd806900e6017c03181f503c602a2050c023015a00443d640798046004405687ad00460c5439c801100de0144005801d015a05ec039c73907162364043406f863601f2028c023001602b4008873901921eb410e897100fa0c6c377400b8046005400e80ad0022034c39c837d070a1eb44b489710e9a1d7c4bd8977001602ca01fc03f00a1007606987390136008c069873900de01cc23f801d005101ce0118739002202040a98183043901be01187390022020405681530306021a008c01501a61ce40398011013601bc0d04011804601cc0698021002200542548739015a2a8c03c808d070a034c0e887470a3e12ba03cc02301a612a4010807300221ce40d0802908fa028a039c02301a6008400884a90e72031403983e1015a2a8c03c80a1017d01e600880a680e7031400a873901a602ac03c809b063601bc0398023004212a4276855680df0044014847d08fe01ba062c02301a600842548dbd0046034c0088021095203142c78dc4818b008c06980110382071439c80ab002a0dec03c831b00ae0bbc04d84a9018a) (ReplayFast.packedGroup 3 0x4c67e4009821200040228159001a024c01788830f261fec3c587970fd6098400080190012003c16582db1b3e002e371800a8033004c0498019005d00360098093005e042400680198c9e37ba006c001005632c4004c0930c9e00ba000c00100260032000c0290036024c01786010042110c00c80ad00820024019888304c23e948bf87970f261dec013868f0fd61e2c025801712220b2c16d82d9024600dc00f8001103a002c23380390dae00ec01680851f5900660108018803702b40148443005e008424a809300b20064004888304c23e948bf878f0f261dec34788010ff616d4060801a8043008c01080d28073)) (q (ReplayFast.packedGroup 2 0xe0018007021200d40108093005e000444182610f2e1e3c3c987eb0f161fec006802b004a00147e58229098e00246548d4f001e056416582db0016366a004c443100200bc00084951ffa14748f840078002011400e843f0e2a31b408480130126002401788830f261fec0068025044e1e2c003800e801b) (q (ReplayFast.packedGroup 1 0x4400180010056013a003c00300290016049802f0212098400180010c02001491b8031013e26d2002c2db0026024c017810904c2000c00880170029) (ReplayFast.packedGroup 0 0x830026042400380050006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30867 : (runProg 6 (evenMask 217) (s30867,get4 s30867 0) p30867).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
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
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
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
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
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
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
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
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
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
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6279 := (m.poolC false [12, 51] [58] 0 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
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
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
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
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h13 h21 h38 h52 h56 h72 h77 h82 h85 h103 h108 h112 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := negOk (f:=f) (i:=13) (fun eq => h13 ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := (R u82 Z883 82)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6277 u13 13) u52 52) u77 77) u116 116)
  have u89 := (R (R (R (R Z6278 u13 13) u52 52) u77 77) u116 116)
  have u59 := (R (R (R (R Z6279 u13 13) u52 52) u77 77) u116 116)
  have u123 := (R (R (R (R Z6280 u13 13) u52 52) u77 77) u116 116)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s30867 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3642,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u82 Z932 82),(R (R (R Z4884 u8 8) u72 72) u112 112),(R u82 Z932 82),(R u82 Z932 82)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z7023 u52 52) u116 116),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2753,Z7811,Z2753,Z2753⟩⟩,⟨⟨(R Z167 u8 8),Z3873,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1158,Z5145,Z1158,Z1158⟩,⟨(R u101 Z1936 101),(R (R Z7234 u52 52) u116 116),(R u101 Z1936 101),(R u101 Z1936 101)⟩,(R u57 Z2947 57)⟩,⟨⟨Z512,Z4180,Z512,Z512⟩,⟨(R u27 Z1398 27),Z5661,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2203 108),(R (R Z7368 u13 13) u77 77),(R u108 Z2203 108),(R u108 Z2203 108)⟩,Z3198⟩,⟨⟨(R Z722 u77 77),(R (R Z4773 u8 8) u72 72),(R Z722 u77 77),(R Z722 u77 77)⟩,⟨Z1544,Z6860,Z1544,Z1544⟩,⟨Z2427,Z7679,Z2427,Z2427⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3713,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u91 Z980 91),(R Z5039 u112 112),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1762,(R (R Z7057 u13 13) u77 77),Z1762,Z1762⟩,⟨(R Z2800 u120 120),(R (R Z7849 u52 52) u116 116),(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),(R (R Z3986 u8 8) u72 72),(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z1199,Z5180,Z1199,Z1199⟩,⟨Z2011,(R (R Z7279 u52 52) u116 116),Z2011,Z2011⟩,(R u121 Z2979 121)⟩,⟨⟨Z567,Z4518,Z567,Z567⟩,⟨(R u91 Z1430 91),Z6728,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R (R u108 Z2270 108) u112 112),(R (R Z7391 u13 13) u77 77),(R (R u108 Z2270 108) u112 112),(R (R u108 Z2270 108) u112 112)⟩,Z3239⟩,⟨⟨(R Z773 u77 77),(R (R Z4799 u8 8) u72 72),(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R u27 Z1571 27),(R (R Z6897 u52 52) u116 116),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2458 u44 44),(R (R Z7729 u52 52) u116 116),(R Z2458 u44 44),(R Z2458 u44 44)⟩,Z3386⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3760,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1032,Z5086,Z1032,Z1032⟩,⟨Z1819,Z7135,Z1819,Z1819⟩,(R (R Z2853 u103 103) u120 120)⟩,⟨⟨(R Z352 u103 103),(R (R Z4020 u8 8) u72 72),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R Z1249 u120 120),(R Z5402 u112 112),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u121 Z2109 121),(R (R Z7299 u13 13) u77 77),(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u57 Z3118 57)⟩,⟨⟨(R u108 Z606 108),Z4646,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1504,(R (R Z6776 u13 13) u77 77),Z1504,Z1504⟩,⟨(R u101 Z2316 101),Z7462,(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3268⟩,⟨⟨Z806,(R (R Z4827 u8 8) u72 72),Z806,Z806⟩,⟨Z1621,(R (R Z6927 u13 13) u77 77),Z1621,Z1621⟩,⟨(R u82 Z2574 82),Z7757,(R u82 Z2574 82),(R u82 Z2574 82)⟩,Z3510⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3829,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1111,(R Z5108 u112 112),Z1111,Z1111⟩,⟨(R u37 Z1885 37),(R (R Z7177 u13 13) u77 77),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u56 (R Z2884 u52 52) 56)⟩,⟨⟨Z488,(R Z4096 u112 112),Z488,Z488⟩,⟨(R u82 Z1353 82),Z5479,(R u82 Z1353 82),(R u82 Z1353 82)⟩,⟨(R u108 Z2155 108),(R (R Z7347 u13 13) u77 77),(R u108 Z2155 108),(R u108 Z2155 108)⟩,Z3175⟩,⟨⟨Z690,(R (R Z4753 u8 8) u72 72),Z690,Z690⟩,⟨Z1520,(R (R Z6825 u52 52) u116 116),Z1520,Z1520⟩,⟨Z2374,Z7643,Z2374,Z2374⟩,(R u56 Z3284 56)⟩,⟨⟨(R u82 Z913 82),(R (R Z4858 u8 8) u72 72),(R u82 Z913 82),(R u82 Z913 82)⟩,⟨Z1644,Z6986,Z1644,Z1644⟩,⟨(R (R Z2645 u116 116) u123 123),Z7784,(R (R Z2645 u116 116) u123 123),(R (R Z2645 u116 116) u123 123)⟩,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3656,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z936,(R (R Z4891 u8 8) u72 72),Z936,Z936⟩,⟨(R u101 (R u65 Z1704 65) 101),Z7028,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2758,Z7817,Z2758,Z2758⟩⟩,⟨⟨Z187,Z3879,Z187,Z187⟩,⟨Z1167,Z5159,Z1167,Z1167⟩,⟨(R u101 Z1940 101),Z7245,(R u101 Z1940 101),(R u101 Z1940 101)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u27 Z531 27),Z4252,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1402 27),(R Z5736 u112 112),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2214,(R (R (R (R Z7373 u13 13) u52 52) u77 77) u116 116),Z2214,Z2214⟩,Z3202⟩,⟨⟨Z732,(R (R Z4778 u8 8) u72 72),Z732,Z732⟩,⟨Z1548,Z6872,Z1548,Z1548⟩,⟨(R (R Z2433 u103 103) u112 112),Z7691,(R (R Z2433 u103 103) u112 112),(R (R Z2433 u103 103) u112 112)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3721,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z995,Z5065,Z995,Z995⟩,⟨Z1787,(R (R Z7067 u13 13) u77 77),Z1787,Z1787⟩,Z2804⟩,⟨⟨(R Z296 u72 72),(R (R Z3994 u8 8) u72 72),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1203,Z5191,Z1203,Z1203⟩,⟨(R (R (R Z2059 u72 72) u103 103) u112 112),(R (R Z7283 u52 52) u116 116),(R (R (R Z2059 u72 72) u103 103) u112 112),(R (R (R Z2059 u72 72) u103 103) u112 112)⟩,Z3052⟩,⟨⟨Z582,Z4546,Z582,Z582⟩,⟨(R u21 Z1456 21),Z6752,(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨(R (R u108 Z2274 108) u112 112),(R (R Z7395 u13 13) u77 77),(R (R u108 Z2274 108) u112 112),(R (R u108 Z2274 108) u112 112)⟩,Z3251⟩,⟨⟨Z778,(R (R Z4803 u8 8) u72 72),Z778,Z778⟩,⟨(R u91 Z1586 91),Z6906,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u57 Z2493 57),(R (R Z7737 u52 52) u116 116),(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3420⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3776,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z5090,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R (R Z1843 u44 44) u52 52),(R (R Z7148 u52 52) u116 116),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,(R Z2858 u103 103)⟩,⟨⟨(R u65 Z447 65),(R (R Z4028 u8 8) u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1253 u72 72) u120 120),Z5428,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨Z2126,(R (R Z7304 u13 13) u77 77),Z2126,Z2126⟩,(R u121 Z3138 121)⟩,⟨⟨(R u108 Z610 108),(R Z4664 u112 112),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1508,Z6782,Z1508,Z1508⟩,⟨Z2333,(R (R Z7475 u52 52) u116 116),Z2333,Z2333⟩,(R u56 Z3272 56)⟩,⟨⟨(R (R Z825 u72 72) u112 112),(R (R Z4838 u8 8) u72 72),(R (R Z825 u72 72) u112 112),(R (R Z825 u72 72) u112 112)⟩,⟨Z1628,(R (R Z6931 u13 13) u77 77),Z1628,Z1628⟩,⟨(R u82 Z2586 82),Z7761,(R u82 Z2586 82),(R u82 Z2586 82)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3839,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u82 Z1134 82),Z5114,(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨(R u101 Z1892 101),(R (R Z7182 u13 13) u77 77),(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u57 Z2923 57)⟩,⟨⟨Z496,Z4128,Z496,Z496⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z5507,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨(R u108 Z2159 108),(R (R Z7353 u13 13) u77 77),(R u108 Z2159 108),(R u108 Z2159 108)⟩,Z3181⟩,⟨⟨Z710,(R (R Z4757 u8 8) u72 72),Z710,Z710⟩,⟨Z1527,Z6840,Z1527,Z1527⟩,⟨(R Z2379 u112 112),(R (R Z7648 u52 52) u116 116),(R Z2379 u112 112),(R Z2379 u112 112)⟩,Z3303⟩,⟨⟨(R u82 Z920 82),(R (R Z4863 u8 8) u72 72),(R u82 Z920 82),(R u82 Z920 82)⟩,⟨Z1648,Z6998,Z1648,Z1648⟩,⟨(R u37 Z2706 37),Z7788,(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3689,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u27 Z954 27),(R (R Z4903 u8 8) u72 72),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R Z1734 u38 38),(R (R Z7033 u52 52) u116 116),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2771,(R (R Z7837 u52 52) u116 116),Z2771,Z2771⟩⟩,⟨⟨Z191,Z3885,Z191,Z191⟩,⟨Z1183,(R Z5165 u112 112),Z1183,Z1183⟩,⟨(R u37 Z1961 37),Z7255,(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u57 Z2955 57)⟩,⟨⟨(R u91 Z548 91),(R Z4444 u112 112),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1422 91),(R Z5772 u112 112),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2253 108),(R (R Z7383 u13 13) u77 77),(R u108 Z2253 108),(R u108 Z2253 108)⟩,Z3208⟩,⟨⟨Z757,(R (R Z4784 u8 8) u72 72),Z757,Z757⟩,⟨Z1552,Z6876,Z1552,Z1552⟩,⟨Z2439,Z7696,Z2439,Z2439⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3743,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1014 u52 52),Z5071,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1801,Z7108,Z1801,Z1801⟩,(R u56 Z2808 56)⟩,⟨⟨(R (R Z321 u5 5) u8 8),(R (R Z4002 u8 8) u72 72),(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨Z1212,Z5316,Z1212,Z1212⟩,⟨(R u57 Z2067 57),(R (R Z7288 u52 52) u116 116),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R (R (R Z3077 u44 44) u52 52) u59 59)⟩,⟨⟨(R u108 Z595 108),Z4570,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R (R Z1495 u85 85) u89 89),Z6756,(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,⟨(R u37 Z2281 37),Z7438,(R u37 Z2281 37),(R u37 Z2281 37)⟩,(R Z3259 u123 123)⟩,⟨⟨Z787,(R (R Z4807 u8 8) u72 72),Z787,Z787⟩,⟨(R u91 Z1596 91),Z6915,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2537,Z7743,Z2537,Z2537⟩,Z3462⟩⟩,⟨⟨⟨Z88,Z3786,Z88,Z88⟩,⟨(R u21 Z1097 21),Z5096,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨Z1851,Z7165,Z1851,Z1851⟩,(R u56 Z2867 56)⟩,⟨⟨Z466,(R (R Z4042 u8 8) u72 72),Z466,Z466⟩,⟨(R Z1330 u25 25),Z5441,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R Z2140 u44 44),(R (R Z7333 u13 13) u77 77),(R Z2140 u44 44),(R Z2140 u44 44)⟩,(R u121 Z3149 121)⟩,⟨⟨Z682,Z4724,Z682,Z682⟩,⟨Z1512,Z6787,Z1512,Z1512⟩,⟨Z2345,Z7480,Z2345,Z2345⟩,Z3276⟩,⟨⟨(R (R Z829 u72 72) u112 112),(R (R Z4843 u8 8) u72 72),(R (R Z829 u72 72) u112 112),(R (R Z829 u72 72) u112 112)⟩,⟨Z1632,Z6940,Z1632,Z1632⟩,⟨Z2606,(R (R Z7765 u52 52) u116 116),Z2606,Z2606⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3859,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u82 Z1138 82),Z5127,(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨(R u101 Z1901 101),(R (R Z7187 u13 13) u77 77),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u121 Z2931 121)⟩,⟨⟨Z501,Z4136,Z501,Z501⟩,⟨(R u91 Z1387 91),(R Z5569 u112 112),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2168,(R (R (R (R Z7358 u13 13) u52 52) u77 77) u116 116),Z2168,Z2168⟩,Z3186⟩,⟨⟨Z714,(R (R (R Z4761 u8 8) u72 72) u112 112),Z714,Z714⟩,⟨Z1535,Z6846,Z1535,Z1535⟩,⟨Z2383,Z7661,Z2383,Z2383⟩,(R (R Z3314 u112 112) u120 120)⟩,⟨⟨(R u82 Z924 82),(R (R (R Z4869 u8 8) u72 72) u112 112),(R u82 Z924 82),(R u82 Z924 82)⟩,⟨Z1652,Z7007,Z1652,Z1652⟩,⟨(R u37 Z2714 37),(R (R Z7793 u52 52) u116 116),(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3696,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u91 Z971 91),Z4955,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1752,Z7042,Z1752,Z1752⟩,⟨Z2796,(R (R Z7844 u52 52) u116 116),Z2796,Z2796⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),(R (R Z3978 u8 8) u72 72),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R Z1195 u85 85),(R Z5172 u112 112),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u37 Z1971 37),Z7263,(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u121 Z2975 121)⟩,⟨⟨(R u91 Z557 91),Z4474,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1426 91),Z6723,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 Z2263 108),(R (R Z7387 u13 13) u77 77),(R u108 Z2263 108),(R u108 Z2263 108)⟩,Z3219⟩,⟨⟨Z768,(R (R Z4789 u8 8) u72 72),Z768,Z768⟩,⟨(R u27 Z1560 27),(R (R Z6880 u52 52) u116 116),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2449,Z7720,Z2449,Z2449⟩,Z3380⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3750,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1021,Z5076,Z1021,Z1021⟩,⟨(R Z1814 u103 103),(R (R Z7124 u52 52) u116 116),(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u56 Z2815 56)⟩,⟨⟨Z343,(R (R Z4010 u8 8) u72 72),Z343,Z343⟩,⟨Z1229,Z5354,Z1229,Z1229⟩,⟨(R u121 Z2096 121),Z7292,(R u121 Z2096 121),(R u121 Z2096 121)⟩,Z3105⟩,⟨⟨Z602,(R Z4596 u112 112),Z602,Z602⟩,⟨Z1500,(R (R Z6767 u13 13) u77 77),Z1500,Z1500⟩,⟨(R u101 Z2304 101),Z7447,(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3264⟩,⟨⟨(R Z798 u8 8),(R (R Z4814 u8 8) u72 72),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1606,(R (R Z6921 u13 13) u77 77),Z1606,Z1606⟩,⟨(R (R Z2563 u18 18) u52 52),Z7747,(R (R Z2563 u18 18) u52 52),(R (R Z2563 u18 18) u52 52)⟩,Z3472⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3813,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u21 Z1104 21),Z5102,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u108 Z1862 108),(R (R Z7169 u52 52) u116 116),(R u108 Z1862 108),(R u108 Z1862 108)⟩,(R u56 Z2874 56)⟩,⟨⟨Z480,Z4070,Z480,Z480⟩,⟨(R u82 Z1347 82),(R Z5457 u112 112),(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨Z2148,(R (R (R (R Z7339 u13 13) u52 52) u77 77) u116 116),Z2148,Z2148⟩,Z3161⟩,⟨⟨Z686,(R (R Z4740 u8 8) u72 72),Z686,Z686⟩,⟨Z1516,Z6791,Z1516,Z1516⟩,⟨(R Z2353 u38 38),(R (R Z7485 u52 52) u116 116),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3280⟩,⟨⟨(R u82 (R u65 Z859 65) 82),(R (R Z4849 u8 8) u72 72),(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1640,Z6977,Z1640,Z1640⟩,⟨Z2639,(R (R Z7772 u52 52) u116 116),Z2639,Z2639⟩,Z3570⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3863,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R Z1145 u85 85),Z5135,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u101 Z1932 101),(R (R Z7198 u52 52) u116 116),(R u101 Z1932 101),(R u101 Z1932 101)⟩,(R u121 Z2940 121)⟩,⟨⟨Z508,Z4156,Z508,Z508⟩,⟨Z1394,Z5596,Z1394,Z1394⟩,⟨(R (R Z2195 u44 44) u59 59),(R (R Z7364 u13 13) u77 77),(R (R Z2195 u44 44) u59 59),(R (R Z2195 u44 44) u59 59)⟩,Z3193⟩,⟨⟨(R Z718 u77 77),(R (R Z4766 u8 8) u72 72),(R Z718 u77 77),(R Z718 u77 77)⟩,⟨Z1539,(R (R Z6852 u52 52) u116 116),Z1539,Z1539⟩,⟨Z2395,(R (R Z7674 u52 52) u116 116),Z2395,Z2395⟩,Z3319⟩,⟨⟨(R u82 Z928 82),(R (R Z4880 u8 8) u72 72),(R u82 Z928 82),(R u82 Z928 82)⟩,⟨Z1656,(R (R Z7012 u52 52) u116 116),Z1656,Z1656⟩,⟨(R u101 Z2732 101),Z7805,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3644,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u82 Z933 82),(R (R (R Z4886 u8 8) u72 72) u112 112),(R u82 Z933 82),(R u82 Z933 82)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z7024,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u56 Z2754 56),(R (R Z7812 u52 52) u116 116),(R u56 Z2754 56),(R u56 Z2754 56)⟩⟩,⟨⟨Z175,Z3874,Z175,Z175⟩,⟨(R u21 Z1160 21),Z5146,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u101 Z1937 101),Z7236,(R u101 Z1937 101),(R u101 Z1937 101)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u27 Z515 27),Z4188,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u27 Z1399 27),Z5677,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2205 108),(R (R Z7369 u13 13) u77 77),(R u108 Z2205 108),(R u108 Z2205 108)⟩,Z3199⟩,⟨⟨Z723,(R (R Z4774 u8 8) u72 72),Z723,Z723⟩,⟨Z1545,Z6869,Z1545,Z1545⟩,⟨(R (R Z2429 u103 103) u112 112),(R (R Z7682 u52 52) u116 116),(R (R Z2429 u103 103) u112 112),(R (R Z2429 u103 103) u112 112)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3716,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u91 Z982 91),Z5058,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1763,(R (R Z7058 u13 13) u77 77),Z1763,Z1763⟩,⟨(R Z2801 u120 120),(R (R Z7850 u52 52) u116 116),(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),(R (R Z3988 u8 8) u72 72),(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R Z1200 u85 85),Z5181,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u56 Z2028 56),Z7280,(R u56 Z2028 56),(R u56 Z2028 56)⟩,(R u121 Z2980 121)⟩,⟨⟨Z570,Z4522,Z570,Z570⟩,⟨Z1446,Z6730,Z1446,Z1446⟩,⟨(R (R u108 Z2271 108) u112 112),(R (R (R (R Z7392 u13 13) u52 52) u77 77) u116 116),(R (R u108 Z2271 108) u112 112),(R (R u108 Z2271 108) u112 112)⟩,Z3245⟩,⟨⟨(R Z774 u77 77),(R (R Z4800 u8 8) u72 72),(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R u91 Z1580 91),Z6900,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2460 u44 44),Z7733,(R Z2460 u44 44),(R Z2460 u44 44)⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3762,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1040 u116 116),Z5087,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1822,Z7137,Z1822,Z1822⟩,(R (R Z2855 u103 103) u120 120)⟩,⟨⟨Z406,(R (R (R Z4022 u8 8) u72 72) u112 112),Z406,Z406⟩,⟨(R (R Z1250 u72 72) u120 120),Z5418,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨Z2112,(R (R Z7301 u13 13) u77 77),Z2112,Z2112⟩,(R u121 Z3132 121)⟩,⟨⟨(R u108 Z607 108),Z4648,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1505,(R (R Z6777 u13 13) u77 77),Z1505,Z1505⟩,⟨(R Z2325 u77 77),Z7463,(R Z2325 u77 77),(R Z2325 u77 77)⟩,(R u56 Z3269 56)⟩,⟨⟨Z809,(R (R Z4828 u8 8) u72 72),Z809,Z809⟩,⟨Z1622,(R (R (R (R Z6928 u13 13) u52 52) u77 77) u116 116),Z1622,Z1622⟩,⟨(R u82 Z2577 82),Z7758,(R u82 Z2577 82),(R u82 Z2577 82)⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3830,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1115,Z5109,Z1115,Z1115⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R Z7178 u13 13) u77 77),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,(R u57 Z2915 57)⟩,⟨⟨Z491,Z4102,Z491,Z491⟩,⟨(R Z1356 u89 89),(R Z5491 u112 112),(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨(R u108 Z2156 108),(R (R (R (R Z7349 u13 13) u52 52) u77 77) u116 116),(R u108 Z2156 108),(R u108 Z2156 108)⟩,Z3178⟩,⟨⟨Z691,(R (R Z4754 u8 8) u72 72),Z691,Z691⟩,⟨Z1524,(R (R Z6835 u52 52) u116 116),Z1524,Z1524⟩,⟨(R Z2376 u112 112),Z7644,(R Z2376 u112 112),(R Z2376 u112 112)⟩,Z3291⟩,⟨⟨(R u82 Z914 82),(R (R Z4860 u8 8) u72 72),(R u82 Z914 82),(R u82 Z914 82)⟩,⟨Z1645,(R (R Z6988 u52 52) u116 116),Z1645,Z1645⟩,⟨(R Z2646 u123 123),Z7785,(R Z2646 u123 123),(R Z2646 u123 123)⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3661,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u27 Z938 27),(R (R Z4892 u8 8) u72 72),(R u27 Z938 27),(R u27 Z938 27)⟩,⟨Z1712,Z7030,Z1712,Z1712⟩,⟨(R u56 Z2764 56),(R (R Z7833 u52 52) u116 116),(R u56 Z2764 56),(R u56 Z2764 56)⟩⟩,⟨⟨(R Z188 u72 72),Z3880,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1180,Z5162,Z1180,Z1180⟩,⟨(R u101 Z1941 101),Z7246,(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R u57 Z2952 57)⟩,⟨⟨(R u91 Z541 91),Z4390,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u27 Z1403 27),(R Z5737 u112 112),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2222 u123 123),(R (R Z7374 u13 13) u77 77),(R Z2222 u123 123),(R Z2222 u123 123)⟩,Z3204⟩,⟨⟨Z733,(R (R Z4781 u8 8) u72 72),Z733,Z733⟩,⟨Z1549,Z6873,Z1549,Z1549⟩,⟨(R Z2434 u103 103),(R (R Z7693 u52 52) u116 116),(R Z2434 u103 103),(R Z2434 u103 103)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3722,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1010 u18 18),(R Z5066 u112 112),(R Z1010 u18 18),(R Z1010 u18 18)⟩,⟨Z1788,Z7071,Z1788,Z1788⟩,(R Z2805 u120 120)⟩,⟨⟨(R Z297 u72 72),(R (R Z3996 u8 8) u72 72),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u56 Z1205 56),Z5192,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R (R (R Z2060 u72 72) u103 103) u120 120),Z7284,(R (R (R Z2060 u72 72) u103 103) u120 120),(R (R (R Z2060 u72 72) u103 103) u120 120)⟩,(R (R (R Z3073 u44 44) u52 52) u59 59)⟩,⟨⟨(R Z588 u44 44),Z4550,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R (R Z1470 u13 13) u25 25),Z6753,(R (R Z1470 u13 13) u25 25),(R (R Z1470 u13 13) u25 25)⟩,⟨(R (R u108 Z2275 108) u112 112),(R (R Z7397 u13 13) u77 77),(R (R u108 Z2275 108) u112 112),(R (R u108 Z2275 108) u112 112)⟩,Z3252⟩,⟨⟨Z781,(R (R Z4804 u8 8) u72 72),Z781,Z781⟩,⟨(R u91 Z1590 91),Z6911,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u121 Z2516 121),Z7739,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3432⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3778,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z5091,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u108 Z1846 108),Z7151,(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R u56 Z2861 56)⟩,⟨⟨(R (R Z455 u77 77) u89 89),(R (R Z4032 u8 8) u72 72),(R (R Z455 u77 77) u89 89),(R (R Z455 u77 77) u89 89)⟩,⟨Z1307,Z5431,Z1307,Z1307⟩,⟨Z2134,(R (R Z7305 u13 13) u77 77),Z2134,Z2134⟩,(R u121 Z3142 121)⟩,⟨⟨(R u108 Z611 108),(R Z4666 u112 112),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1509,Z6783,Z1509,Z1509⟩,⟨Z2336,Z7476,Z2336,Z2336⟩,(R u56 Z3273 56)⟩,⟨⟨(R Z826 u112 112),(R (R Z4839 u8 8) u72 72),(R Z826 u112 112),(R Z826 u112 112)⟩,⟨Z1629,Z6935,Z1629,Z1629⟩,⟨(R u82 Z2587 82),Z7762,(R u82 Z2587 82),(R u82 Z2587 82)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3840,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1135,Z5115,Z1135,Z1135⟩,⟨(R u101 Z1893 101),(R (R Z7183 u13 13) u77 77),(R u101 Z1893 101),(R u101 Z1893 101)⟩,(R u57 Z2924 57)⟩,⟨⟨Z497,Z4130,Z497,Z497⟩,⟨(R u91 Z1379 91),(R Z5514 u112 112),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2160,(R (R Z7354 u13 13) u77 77),Z2160,Z2160⟩,Z3182⟩,⟨⟨Z711,(R (R Z4758 u8 8) u72 72),Z711,Z711⟩,⟨Z1529,Z6842,Z1529,Z1529⟩,⟨Z2380,Z7650,Z2380,Z2380⟩,(R (R Z3311 u112 112) u120 120)⟩,⟨⟨(R u82 Z921 82),(R (R Z4865 u8 8) u72 72),(R u82 Z921 82),(R u82 Z921 82)⟩,⟨Z1649,Z7000,Z1649,Z1649⟩,⟨(R u37 Z2708 37),Z7789,(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3603⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3690,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z964 91),Z4905,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R Z1735 u38 38),Z7034,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2778 u38 38),(R (R Z7838 u52 52) u116 116),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R Z192 u72 72),Z3886,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1184,Z5169,Z1184,Z1184⟩,⟨(R u37 Z1962 37),Z7256,(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u57 Z2956 57)⟩,⟨⟨(R u91 Z550 91),Z4462,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1423 91),(R Z5851 u112 112),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2257 108),(R (R (R (R Z7384 u13 13) u52 52) u77 77) u116 116),(R u108 Z2257 108),(R u108 Z2257 108)⟩,Z3209⟩,⟨⟨Z758,(R (R Z4785 u8 8) u72 72),Z758,Z758⟩,⟨Z1553,Z6877,Z1553,Z1553⟩,⟨Z2443,(R (R Z7701 u52 52) u116 116),Z2443,Z2443⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3746,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1015 u18 18) u52 52),Z5072,(R (R Z1015 u18 18) u52 52),(R (R Z1015 u18 18) u52 52)⟩,⟨Z1811,(R (R Z7114 u52 52) u116 116),Z1811,Z1811⟩,(R u56 Z2810 56)⟩,⟨⟨(R (R Z322 u5 5) u8 8),(R (R Z4004 u8 8) u72 72),(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u56 Z1214 56),Z5317,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u57 Z2070 57),(R (R Z7289 u52 52) u116 116),(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R u108 Z3090 108)⟩,⟨⟨Z596,Z4584,Z596,Z596⟩,⟨(R (R Z1496 u77 77) u89 89),Z6758,(R (R Z1496 u77 77) u89 89),(R (R Z1496 u77 77) u89 89)⟩,⟨(R u37 Z2284 37),(R (R Z7440 u52 52) u116 116),(R u37 Z2284 37),(R u37 Z2284 37)⟩,(R Z3260 u123 123)⟩,⟨⟨Z790,(R (R Z4810 u8 8) u72 72),Z790,Z790⟩,⟨(R u91 Z1597 91),Z6916,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2541,(R (R Z7744 u52 52) u116 116),Z2541,Z2541⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3787,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u21 Z1098 21),Z5099,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u108 Z1853 108),Z7166,(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R u56 Z2868 56)⟩,⟨⟨Z472,(R (R Z4044 u8 8) u72 72),Z472,Z472⟩,⟨(R (R Z1331 u18 18) u25 25),Z5443,(R (R Z1331 u18 18) u25 25),(R (R Z1331 u18 18) u25 25)⟩,⟨(R u108 Z2144 108),(R (R Z7335 u13 13) u77 77),(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R u121 Z3150 121)⟩,⟨⟨Z683,(R (R Z4733 u8 8) u72 72),Z683,Z683⟩,⟨Z1513,Z6788,Z1513,Z1513⟩,⟨Z2348,Z7482,Z2348,Z2348⟩,Z3277⟩,⟨⟨Z830,(R (R Z4844 u8 8) u72 72),Z830,Z830⟩,⟨Z1634,Z6941,Z1634,Z1634⟩,⟨(R (R Z2616 u52 52) u59 59),Z7766,(R (R Z2616 u52 52) u59 59),(R (R Z2616 u52 52) u59 59)⟩,Z3564⟩⟩,⟨⟨⟨Z139,Z3860,Z139,Z139⟩,⟨(R u82 Z1139 82),Z5129,(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨(R u101 Z1902 101),Z7191,(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R u121 Z2932 121)⟩,⟨⟨Z504,Z4140,Z504,Z504⟩,⟨(R u91 Z1388 91),(R Z5571 u112 112),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2170,(R (R Z7359 u13 13) u77 77),Z2170,Z2170⟩,Z3187⟩,⟨⟨Z715,(R (R Z4762 u8 8) u72 72),Z715,Z715⟩,⟨Z1536,Z6848,Z1536,Z1536⟩,⟨Z2388,Z7662,Z2388,Z2388⟩,(R (R Z3315 u112 112) u120 120)⟩,⟨⟨(R u82 Z925 82),(R (R Z4870 u8 8) u72 72),(R u82 Z925 82),(R u82 Z925 82)⟩,⟨Z1653,Z7008,Z1653,Z1653⟩,⟨(R u37 (R u21 Z2716 21) 37),Z7794,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3707,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z973 91),Z4966,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1755,Z7047,Z1755,Z1755⟩,⟨Z2797,(R (R Z7845 u52 52) u116 116),Z2797,Z2797⟩⟩,⟨⟨Z247,(R (R Z3980 u8 8) u72 72),Z247,Z247⟩,⟨(R Z1196 u85 85),(R Z5175 u112 112),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u37 Z1972 37),Z7264,(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u121 Z2976 121)⟩,⟨⟨(R u91 Z558 91),Z4482,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1427 91),Z6725,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u108 Z2264 108),(R (R (R (R Z7388 u13 13) u52 52) u77 77) u116 116),(R u108 Z2264 108),(R u108 Z2264 108)⟩,(R Z3233 u59 59)⟩,⟨⟨Z770,(R (R Z4791 u8 8) u72 72),Z770,Z770⟩,⟨(R u27 Z1565 27),Z6881,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2450,(R (R Z7723 u52 52) u116 116),Z2450,Z2450⟩,Z3382⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3752,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u82 Z1026 82),Z5077,(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨Z1815,Z7128,Z1815,Z1815⟩,Z2824⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z4012 u8 8) u72 72),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1232,(R Z5366 u112 112),Z1232,Z1232⟩,⟨(R u121 Z2100 121),(R (R Z7295 u13 13) u77 77),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u57 Z3106 57)⟩,⟨⟨Z603,(R Z4622 u112 112),Z603,Z603⟩,⟨Z1501,(R (R Z6769 u13 13) u77 77),Z1501,Z1501⟩,⟨(R u101 Z2307 101),(R (R Z7449 u52 52) u116 116),(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3265⟩,⟨⟨(R Z799 u8 8),(R (R Z4815 u8 8) u72 72),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1614,(R (R Z6922 u13 13) u77 77),Z1614,Z1614⟩,⟨(R (R Z2564 u18 18) u52 52),Z7754,(R (R Z2564 u18 18) u52 52),(R (R Z2564 u18 18) u52 52)⟩,Z3475⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3816,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u21 Z1105 21),Z5103,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R Z1867 u116 116),Z7170,(R Z1867 u116 116),(R Z1867 u116 116)⟩,(R u56 Z2875 56)⟩,⟨⟨Z481,Z4074,Z481,Z481⟩,⟨(R u82 Z1350 82),Z5462,(R u82 Z1350 82),(R u82 Z1350 82)⟩,⟨Z2150,(R (R Z7340 u13 13) u77 77),Z2150,Z2150⟩,Z3172⟩,⟨⟨Z687,(R (R Z4748 u8 8) u72 72),Z687,Z687⟩,⟨Z1517,Z6820,Z1517,Z1517⟩,⟨(R Z2354 u38 38),Z7486,(R Z2354 u38 38),(R Z2354 u38 38)⟩,(R u56 Z3281 56)⟩,⟨⟨(R u82 (R u65 Z866 65) 82),(R (R (R Z4852 u8 8) u72 72) u112 112),(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1641,(R (R Z6978 u52 52) u116 116),Z1641,Z1641⟩,⟨(R (R Z2641 u116 116) u123 123),Z7774,(R (R Z2641 u116 116) u123 123),(R (R Z2641 u116 116) u123 123)⟩,Z3572⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3864,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1148,Z5136,Z1148,Z1148⟩,⟨(R u101 Z1933 101),Z7199,(R u101 Z1933 101),(R u101 Z1933 101)⟩,(R u121 Z2942 121)⟩,⟨⟨Z509,(R Z4164 u112 112),Z509,Z509⟩,⟨(R u27 Z1395 27),(R Z5601 u112 112),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2197 108),(R (R Z7365 u13 13) u77 77),(R u108 Z2197 108),(R u108 Z2197 108)⟩,Z3195⟩,⟨⟨(R Z719 u77 77),(R (R Z4767 u8 8) u72 72),(R Z719 u77 77),(R Z719 u77 77)⟩,⟨Z1540,Z6853,Z1540,Z1540⟩,⟨Z2401,Z7675,Z2401,Z2401⟩,Z3322⟩,⟨⟨(R u82 Z929 82),(R (R Z4881 u8 8) u72 72),(R u82 Z929 82),(R u82 Z929 82)⟩,⟨Z1657,Z7013,Z1657,Z1657⟩,⟨(R u101 Z2734 101),Z7807,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3645,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u82 Z934 82),(R (R (R Z4887 u8 8) u72 72) u112 112),(R u82 Z934 82),(R u82 Z934 82)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z7026,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u56 Z2755 56),(R (R Z7813 u52 52) u116 116),(R u56 Z2755 56),(R u56 Z2755 56)⟩⟩,⟨⟨Z176,Z3875,Z176,Z176⟩,⟨(R u21 Z1162 21),Z5147,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u101 Z1938 101),Z7242,(R u101 Z1938 101),(R u101 Z1938 101)⟩,(R u57 Z2949 57)⟩,⟨⟨(R u27 Z518 27),Z4198,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1400 27),(R Z5710 u112 112),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2207,(R (R Z7371 u13 13) u77 77),Z2207,Z2207⟩,Z3200⟩,⟨⟨Z724,(R (R Z4776 u8 8) u72 72),Z724,Z724⟩,⟨Z1546,(R (R Z6870 u52 52) u116 116),Z1546,Z1546⟩,⟨(R (R Z2430 u103 103) u112 112),(R (R Z7683 u52 52) u116 116),(R (R Z2430 u103 103) u112 112),(R (R Z2430 u103 103) u112 112)⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3718,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z985,Z5061,Z985,Z985⟩,⟨Z1765,(R (R (R (R Z7064 u13 13) u52 52) u77 77) u116 116),Z1765,Z1765⟩,⟨(R Z2802 u120 120),(R (R Z7851 u52 52) u116 116),(R Z2802 u120 120),(R Z2802 u120 120)⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z3990 u8 8) u72 72),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1201,Z5182,Z1201,Z1201⟩,⟨(R (R Z2033 u8 8) u38 38),Z7281,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,(R u121 Z2981 121)⟩,⟨⟨Z576,(R Z4526 u112 112),Z576,Z576⟩,⟨Z1447,(R (R Z6744 u52 52) u116 116),Z1447,Z1447⟩,⟨(R (R u108 Z2272 108) u112 112),(R (R (R (R Z7393 u13 13) u52 52) u77 77) u116 116),(R (R u108 Z2272 108) u112 112),(R (R u108 Z2272 108) u112 112)⟩,Z3246⟩,⟨⟨(R Z776 u77 77),(R (R Z4801 u8 8) u72 72),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u91 Z1584 91),(R (R Z6901 u13 13) u77 77),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2461 u44 44),Z7735,(R Z2461 u44 44),(R Z2461 u44 44)⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3763,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u21 Z1043 21),Z5088,(R u21 Z1043 21),(R u21 Z1043 21)⟩,⟨Z1825,Z7140,Z1825,Z1825⟩,(R (R Z2856 u103 103) u120 120)⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4023 u8 8) u72 72) u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1251 u72 72) u120 120),Z5420,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z2117,(R (R Z7302 u13 13) u77 77),Z2117,Z2117⟩,(R u121 Z3136 121)⟩,⟨⟨Z608,(R Z4652 u112 112),Z608,Z608⟩,⟨Z1506,(R (R Z6778 u13 13) u77 77),Z1506,Z1506⟩,⟨Z2329,(R (R Z7464 u52 52) u116 116),Z2329,Z2329⟩,Z3270⟩,⟨⟨Z815,(R (R (R Z4831 u8 8) u72 72) u112 112),Z815,Z815⟩,⟨Z1623,(R (R Z6929 u13 13) u77 77),Z1623,Z1623⟩,⟨Z2584,(R (R Z7759 u52 52) u116 116),Z2584,Z2584⟩,Z3514⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3835,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u82 Z1132 82),Z5112,(R u82 Z1132 82),(R u82 Z1132 82)⟩,⟨(R u101 Z1890 101),(R (R Z7179 u13 13) u77 77),(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u57 Z2916 57)⟩,⟨⟨Z492,Z4114,Z492,Z492⟩,⟨(R u27 Z1363 27),(R Z5492 u112 112),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2157 108),(R (R Z7350 u13 13) u77 77),(R u108 Z2157 108),(R u108 Z2157 108)⟩,Z3179⟩,⟨⟨Z708,(R (R Z4755 u8 8) u72 72),Z708,Z708⟩,⟨Z1525,Z6837,Z1525,Z1525⟩,⟨(R Z2377 u112 112),Z7646,(R Z2377 u112 112),(R Z2377 u112 112)⟩,Z3294⟩,⟨⟨(R u82 Z916 82),(R (R (R Z4861 u8 8) u72 72) u112 112),(R u82 Z916 82),(R u82 Z916 82)⟩,⟨Z1646,Z6993,Z1646,Z1646⟩,⟨Z2700,Z7786,Z2700,Z2700⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3663,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u27 Z941 27),(R (R Z4901 u8 8) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1726,(R (R Z7031 u52 52) u116 116),Z1726,Z1726⟩,⟨(R u56 Z2766 56),Z7835,(R u56 Z2766 56),(R u56 Z2766 56)⟩⟩,⟨⟨(R Z189 u72 72),Z3881,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1181,Z5163,Z1181,Z1181⟩,⟨(R u37 Z1959 37),Z7251,(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u91 Z544 91),Z4426,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1404 27),Z5751,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2251 108),(R (R Z7375 u13 13) u77 77),(R u108 Z2251 108),(R u108 Z2251 108)⟩,Z3205⟩,⟨⟨(R Z747 u13 13),(R (R Z4782 u8 8) u72 72),(R Z747 u13 13),(R Z747 u13 13)⟩,⟨Z1550,(R (R Z6874 u52 52) u116 116),Z1550,Z1550⟩,⟨Z2437,Z7694,Z2437,Z2437⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3733,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1011 u18 18) u52 52),Z5067,(R (R Z1011 u18 18) u52 52),(R (R Z1011 u18 18) u52 52)⟩,⟨Z1791,Z7076,Z1791,Z1791⟩,Z2806⟩,⟨⟨Z298,(R (R Z3998 u8 8) u72 72),Z298,Z298⟩,⟨(R u56 Z1208 56),Z5199,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R (R (R (R Z2061 u72 72) u103 103) u112 112) u120 120),Z7286,(R (R (R (R Z2061 u72 72) u103 103) u112 112) u120 120),(R (R (R (R Z2061 u72 72) u103 103) u112 112) u120 120)⟩,(R (R Z3074 u52 52) u59 59)⟩,⟨⟨Z592,(R Z4562 u112 112),Z592,Z592⟩,⟨Z1477,Z6754,Z1477,Z1477⟩,⟨Z2276,(R (R Z7430 u52 52) u116 116),Z2276,Z2276⟩,Z3257⟩,⟨⟨Z783,(R (R Z4805 u8 8) u72 72),Z783,Z783⟩,⟨(R u91 Z1591 91),(R (R Z6913 u52 52) u116 116),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u121 Z2525 121),Z7740,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3780,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z5093,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨Z1848,(R (R Z7159 u52 52) u116 116),Z1848,Z1848⟩,(R u56 Z2862 56)⟩,⟨⟨Z459,(R (R Z4038 u8 8) u72 72),Z459,Z459⟩,⟨(R (R Z1328 u18 18) u25 25),Z5432,(R (R Z1328 u18 18) u25 25),(R (R Z1328 u18 18) u25 25)⟩,⟨Z2135,(R (R Z7306 u13 13) u77 77),Z2135,Z2135⟩,(R u121 Z3143 121)⟩,⟨⟨Z612,(R Z4668 u112 112),Z612,Z612⟩,⟨Z1510,Z6784,Z1510,Z1510⟩,⟨Z2341,Z7478,Z2341,Z2341⟩,Z3274⟩,⟨⟨(R (R Z827 u72 72) u112 112),(R (R Z4840 u8 8) u72 72),(R (R Z827 u72 72) u112 112),(R (R Z827 u72 72) u112 112)⟩,⟨Z1630,Z6936,Z1630,Z1630⟩,⟨(R Z2588 u116 116),(R (R Z7763 u52 52) u116 116),(R Z2588 u116 116),(R Z2588 u116 116)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3854,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1136,Z5116,Z1136,Z1136⟩,⟨(R u101 Z1898 101),(R (R (R (R Z7184 u13 13) u52 52) u77 77) u116 116),(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u57 Z2926 57)⟩,⟨⟨Z498,Z4132,Z498,Z498⟩,⟨(R u91 Z1380 91),(R Z5535 u112 112),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2161,(R (R Z7356 u13 13) u77 77),Z2161,Z2161⟩,Z3183⟩,⟨⟨Z712,(R (R Z4759 u8 8) u72 72),Z712,Z712⟩,⟨Z1530,(R (R Z6844 u52 52) u116 116),Z1530,Z1530⟩,⟨(R Z2381 u112 112),(R (R Z7656 u52 52) u116 116),(R Z2381 u112 112),(R Z2381 u112 112)⟩,(R Z3312 u120 120)⟩,⟨⟨(R u82 Z922 82),(R (R Z4866 u8 8) u72 72),(R u82 Z922 82),(R u82 Z922 82)⟩,⟨Z1650,Z7001,Z1650,Z1650⟩,⟨(R u37 (R u21 Z2710 21) 37),(R (R Z7791 u52 52) u116 116),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3691,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z967 91),Z4937,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1737 u38 38),Z7035,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2784,(R (R Z7839 u52 52) u116 116),Z2784,Z2784⟩⟩,⟨⟨(R Z193 u72 72),(R (R Z3974 u8 8) u72 72),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1193,Z5170,Z1193,Z1193⟩,⟨(R u37 Z1969 37),Z7260,(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u121 Z2973 121)⟩,⟨⟨(R u91 Z554 91),Z4466,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1424 91),Z6716,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u108 Z2258 108),(R (R Z7385 u13 13) u77 77),(R u108 Z2258 108),(R u108 Z2258 108)⟩,Z3210⟩,⟨⟨Z759,(R (R Z4787 u8 8) u72 72),Z759,Z759⟩,⟨(R u27 Z1554 27),(R (R Z6878 u52 52) u116 116),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2444,(R (R Z7708 u52 52) u116 116),Z2444,Z2444⟩,Z3376⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3747,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u82 Z1016 82),Z5073,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨(R Z1812 u103 103),Z7118,(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R u56 Z2811 56)⟩,⟨⟨(R (R Z323 u5 5) u8 8),(R (R Z4006 u8 8) u72 72),(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u56 Z1216 56),(R Z5320 u112 112),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u57 Z2076 57),Z7290,(R u57 Z2076 57),(R u57 Z2076 57)⟩,(R u108 Z3097 108)⟩,⟨⟨(R u108 Z598 108),Z4586,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R (R (R Z1498 u77 77) u85 85) u89 89),Z6759,(R (R (R Z1498 u77 77) u85 85) u89 89),(R (R (R Z1498 u77 77) u85 85) u89 89)⟩,⟨(R u37 Z2290 37),Z7444,(R u37 Z2290 37),(R u37 Z2290 37)⟩,(R Z3262 u123 123)⟩,⟨⟨Z793,(R (R Z4811 u8 8) u72 72),Z793,Z793⟩,⟨(R u91 Z1598 91),(R (R Z6917 u13 13) u77 77),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2547,Z7745,Z2547,Z2547⟩,Z3469⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3789,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u21 Z1099 21),Z5100,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u108 Z1855 108),(R (R Z7167 u52 52) u116 116),(R u108 Z1855 108),(R u108 Z1855 108)⟩,(R u56 Z2869 56)⟩,⟨⟨Z475,(R (R Z4048 u8 8) u72 72),Z475,Z475⟩,⟨(R u82 Z1344 82),Z5452,(R u82 Z1344 82),(R u82 Z1344 82)⟩,⟨(R u108 Z2145 108),(R (R Z7337 u13 13) u77 77),(R u108 Z2145 108),(R u108 Z2145 108)⟩,Z3155⟩,⟨⟨Z684,(R (R Z4735 u8 8) u72 72),Z684,Z684⟩,⟨Z1514,(R (R Z6789 u52 52) u116 116),Z1514,Z1514⟩,⟨(R Z2350 u38 38),(R (R Z7483 u52 52) u116 116),(R Z2350 u38 38),(R Z2350 u38 38)⟩,(R u56 Z3278 56)⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R (R Z4846 u8 8) u72 72),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1635,(R (R Z6942 u52 52) u116 116),Z1635,Z1635⟩,⟨Z2632,Z7770,Z2632,Z2632⟩,Z3566⟩⟩,⟨⟨⟨Z141,Z3861,Z141,Z141⟩,⟨(R u82 Z1140 82),(R Z5131 u112 112),(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨(R u101 Z1903 101),Z7192,(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R u121 Z2933 121)⟩,⟨⟨Z506,Z4152,Z506,Z506⟩,⟨(R u91 Z1390 91),Z5572,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R (R Z2193 u44 44) u59 59),(R (R Z7360 u13 13) u77 77),(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,Z3188⟩,⟨⟨Z716,(R (R Z4763 u8 8) u72 72),Z716,Z716⟩,⟨Z1537,Z6850,Z1537,Z1537⟩,⟨Z2389,(R (R Z7663 u52 52) u116 116),Z2389,Z2389⟩,(R (R Z3316 u112 112) u120 120)⟩,⟨⟨(R u82 Z926 82),(R (R Z4874 u8 8) u72 72),(R u82 Z926 82),(R u82 Z926 82)⟩,⟨Z1654,Z7010,Z1654,Z1654⟩,⟨(R u37 (R u21 Z2720 21) 37),Z7796,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3708,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z977 91),Z4978,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1760,(R (R Z7049 u52 52) u116 116),Z1760,Z1760⟩,⟨Z2798,Z7846,Z2798,Z2798⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R (R Z3982 u8 8) u72 72),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R Z1197 u85 85),(R Z5176 u112 112),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u37 Z1973 37),(R (R Z7268 u52 52) u116 116),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u121 Z2977 121)⟩,⟨⟨Z560,Z4512,Z560,Z560⟩,⟨(R u91 Z1428 91),Z6726,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u108 Z2265 108),(R (R Z7389 u13 13) u77 77),(R u108 Z2265 108),(R u108 Z2265 108)⟩,(R Z3234 u59 59)⟩,⟨⟨(R Z771 u77 77),(R (R (R Z4792 u8 8) u72 72) u112 112),(R Z771 u77 77),(R Z771 u77 77)⟩,⟨(R u27 Z1566 27),Z6890,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2451,(R (R Z7727 u52 52) u116 116),Z2451,Z2451⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3756,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u82 Z1027 82),Z5079,(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨(R Z1817 u103 103),Z7129,(R Z1817 u103 103),(R Z1817 u103 103)⟩,Z2843⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4014 u8 8) u72 72),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1238,Z5379,Z1238,Z1238⟩,⟨(R u121 Z2102 121),(R (R Z7296 u13 13) u77 77),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u57 Z3110 57)⟩,⟨⟨(R u108 Z604 108),Z4630,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1502,(R (R Z6773 u13 13) u77 77),Z1502,Z1502⟩,⟨(R u101 Z2310 101),Z7450,(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u56 Z3266 56)⟩,⟨⟨(R Z801 u8 8),(R (R Z4816 u8 8) u72 72),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1618,(R (R Z6924 u13 13) u77 77),Z1618,Z1618⟩,⟨(R (R Z2567 u18 18) u52 52),(R (R Z7755 u52 52) u116 116),(R (R Z2567 u18 18) u52 52),(R (R Z2567 u18 18) u52 52)⟩,Z3508⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3823,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1109,Z5104,Z1109,Z1109⟩,⟨(R u37 Z1879 37),(R (R Z7173 u13 13) u77 77),(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u56 Z2879 56)⟩,⟨⟨Z485,Z4078,Z485,Z485⟩,⟨(R u82 Z1351 82),Z5470,(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨Z2152,(R (R Z7341 u13 13) u77 77),Z2152,Z2152⟩,Z3173⟩,⟨⟨Z688,(R (R Z4751 u8 8) u72 72),Z688,Z688⟩,⟨Z1518,Z6821,Z1518,Z1518⟩,⟨(R Z2355 u38 38),(R (R Z7639 u52 52) u116 116),(R Z2355 u38 38),(R Z2355 u38 38)⟩,(R u56 Z3282 56)⟩,⟨⟨(R u82 Z910 82),(R (R Z4856 u8 8) u72 72),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1642,Z6980,Z1642,Z1642⟩,⟨(R (R Z2642 u116 116) u123 123),Z7782,(R (R Z2642 u116 116) u123 123),(R (R Z2642 u116 116) u123 123)⟩,Z3574⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3866,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u21 Z1151 21),Z5137,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u101 Z1934 101),Z7232,(R u101 Z1934 101),(R u101 Z1934 101)⟩,(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩,⟨⟨Z510,Z4172,Z510,Z510⟩,⟨(R u27 Z1396 27),Z5606,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2198 108),(R (R (R (R Z7366 u13 13) u52 52) u77 77) u116 116),(R u108 Z2198 108),(R u108 Z2198 108)⟩,Z3196⟩,⟨⟨(R Z720 u77 77),(R (R Z4768 u8 8) u72 72),(R Z720 u77 77),(R Z720 u77 77)⟩,⟨Z1541,Z6858,Z1541,Z1541⟩,⟨Z2404,Z7676,Z2404,Z2404⟩,Z3326⟩,⟨⟨(R u82 Z930 82),(R (R Z4882 u8 8) u72 72),(R u82 Z930 82),(R u82 Z930 82)⟩,⟨Z1658,Z7015,Z1658,Z1658⟩,⟨(R u101 Z2738 101),(R (R Z7808 u52 52) u116 116),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3651,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u82 Z935 82),(R (R (R Z4888 u8 8) u72 72) u112 112),(R u82 Z935 82),(R u82 Z935 82)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z7027 u52 52) u116 116),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u56 Z2757 56),(R (R Z7814 u52 52) u116 116),(R u56 Z2757 56),(R u56 Z2757 56)⟩⟩,⟨⟨Z182,Z3876,Z182,Z182⟩,⟨(R u21 Z1164 21),(R Z5158 u112 112),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u101 Z1939 101),(R (R Z7244 u52 52) u116 116),(R u101 Z1939 101),(R u101 Z1939 101)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u27 Z522 27),Z4202,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1401 27),(R Z5735 u112 112),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2211,(R (R Z7372 u13 13) u77 77),Z2211,Z2211⟩,Z3201⟩,⟨⟨Z729,(R (R (R Z4777 u8 8) u72 72) u112 112),Z729,Z729⟩,⟨Z1547,Z6871,Z1547,Z1547⟩,⟨(R (R Z2432 u103 103) u112 112),(R (R Z7684 u52 52) u116 116),(R (R Z2432 u103 103) u112 112),(R (R Z2432 u103 103) u112 112)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3719,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z989,Z5064,Z989,Z989⟩,⟨Z1786,(R (R Z7065 u13 13) u77 77),Z1786,Z1786⟩,(R Z2803 u120 120)⟩,⟨⟨(R Z295 u72 72),(R (R Z3992 u8 8) u72 72),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1202,Z5190,Z1202,Z1202⟩,⟨(R (R (R Z2058 u103 103) u112 112) u120 120),Z7282,(R (R (R Z2058 u103 103) u112 112) u120 120),(R (R (R Z2058 u103 103) u112 112) u120 120)⟩,(R u121 Z2982 121)⟩,⟨⟨Z579,Z4542,Z579,Z579⟩,⟨(R u21 Z1449 21),Z6749,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R u108 Z2273 108),(R (R (R (R Z7394 u13 13) u52 52) u77 77) u116 116),(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3247⟩,⟨⟨Z777,(R (R Z4802 u8 8) u72 72),Z777,Z777⟩,⟨(R u91 Z1585 91),Z6902,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u57 Z2490 57),Z7736,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3417⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3775,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u21 Z1044 21),Z5089,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1831,(R (R Z7141 u52 52) u116 116),Z1831,Z1831⟩,(R (R Z2857 u103 103) u120 120)⟩,⟨⟨(R u65 Z441 65),(R (R (R Z4024 u8 8) u72 72) u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1252 u72 72) u120 120),(R Z5424 u112 112),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨Z2122,(R (R (R (R Z7303 u13 13) u52 52) u77 77) u116 116),Z2122,Z2122⟩,(R u121 Z3137 121)⟩,⟨⟨(R u108 Z609 108),(R Z4662 u112 112),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1507,Z6781,Z1507,Z1507⟩,⟨Z2330,Z7467,Z2330,Z2330⟩,Z3271⟩,⟨⟨(R Z824 u72 72),(R (R Z4836 u8 8) u72 72),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1626,(R (R Z6930 u13 13) u77 77),Z1626,Z1626⟩,⟨(R u82 Z2585 82),Z7760,(R u82 Z2585 82),(R u82 Z2585 82)⟩,Z3515⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3837,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u82 Z1133 82),Z5113,(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨(R u101 Z1891 101),(R (R Z7180 u13 13) u77 77),(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u57 Z2917 57)⟩,⟨⟨Z495,Z4126,Z495,Z495⟩,⟨(R u27 Z1371 27),(R Z5493 u112 112),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u108 Z2158 108),(R (R Z7351 u13 13) u77 77),(R u108 Z2158 108),(R u108 Z2158 108)⟩,Z3180⟩,⟨⟨Z709,(R (R Z4756 u8 8) u72 72),Z709,Z709⟩,⟨Z1526,Z6839,Z1526,Z1526⟩,⟨(R Z2378 u112 112),Z7647,(R Z2378 u112 112),(R Z2378 u112 112)⟩,Z3297⟩,⟨⟨(R u82 Z918 82),(R (R Z4862 u8 8) u72 72),(R u82 Z918 82),(R u82 Z918 82)⟩,⟨Z1647,(R (R Z6997 u52 52) u116 116),Z1647,Z1647⟩,⟨(R u37 Z2703 37),(R (R Z7787 u52 52) u116 116),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3670,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u27 Z945 27),(R (R Z4902 u8 8) u72 72),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z1733 u38 38),(R (R Z7032 u52 52) u116 116),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u56 Z2768 56),Z7836,(R u56 Z2768 56),(R u56 Z2768 56)⟩⟩,⟨⟨(R Z190 u72 72),Z3883,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1182,Z5164,Z1182,Z1182⟩,⟨(R u37 Z1960 37),(R (R Z7253 u52 52) u116 116),(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u57 Z2954 57)⟩,⟨⟨(R u91 Z546 91),(R Z4442 u112 112),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1421 91),Z5752,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2252 108),(R (R Z7376 u13 13) u77 77),(R u108 Z2252 108),(R u108 Z2252 108)⟩,Z3207⟩,⟨⟨Z755,(R (R Z4783 u8 8) u72 72),Z755,Z755⟩,⟨Z1551,Z6875,Z1551,Z1551⟩,⟨Z2438,Z7695,Z2438,Z2438⟩,Z3372⟩⟩,⟨⟨⟨Z35,Z3742,Z35,Z35⟩,⟨(R (R Z1012 u18 18) u52 52),Z5070,(R (R Z1012 u18 18) u52 52),(R (R Z1012 u18 18) u52 52)⟩,⟨Z1799,(R (R Z7078 u52 52) u116 116),Z1799,Z1799⟩,(R u56 Z2807 56)⟩,⟨⟨Z300,(R (R Z4000 u8 8) u72 72),Z300,Z300⟩,⟨(R u56 Z1210 56),Z5313,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R (R (R (R Z2062 u72 72) u103 103) u112 112) u120 120),(R (R Z7287 u52 52) u116 116),(R (R (R (R Z2062 u72 72) u103 103) u112 112) u120 120),(R (R (R (R Z2062 u72 72) u103 103) u112 112) u120 120)⟩,(R (R (R Z3076 u44 44) u52 52) u59 59)⟩,⟨⟨Z593,(R Z4564 u112 112),Z593,Z593⟩,⟨(R (R (R Z1494 u77 77) u85 85) u89 89),Z6755,(R (R (R Z1494 u77 77) u85 85) u89 89),(R (R (R Z1494 u77 77) u85 85) u89 89)⟩,⟨(R u37 Z2278 37),Z7432,(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R Z3258 u123 123)⟩,⟨⟨Z784,(R (R (R Z4806 u8 8) u72 72) u112 112),Z784,Z784⟩,⟨(R u91 Z1592 91),Z6914,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u121 Z2529 121),Z7742,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3439⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3784,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1095,(R Z5095 u112 112),Z1095,Z1095⟩,⟨(R u108 Z1849 108),(R (R Z7163 u52 52) u116 116),(R u108 Z1849 108),(R u108 Z1849 108)⟩,(R u56 Z2863 56)⟩,⟨⟨Z463,(R (R Z4040 u8 8) u72 72),Z463,Z463⟩,⟨(R (R Z1329 u18 18) u25 25),(R Z5436 u112 112),(R (R Z1329 u18 18) u25 25),(R (R Z1329 u18 18) u25 25)⟩,⟨Z2137,(R (R Z7332 u13 13) u77 77),Z2137,Z2137⟩,(R u121 Z3144 121)⟩,⟨⟨Z671,(R Z4672 u112 112),Z671,Z671⟩,⟨Z1511,Z6785,Z1511,Z1511⟩,⟨Z2342,(R (R Z7479 u52 52) u116 116),Z2342,Z2342⟩,(R u56 Z3275 56)⟩,⟨⟨(R (R Z828 u72 72) u112 112),(R (R (R Z4842 u8 8) u72 72) u112 112),(R (R Z828 u72 72) u112 112),(R (R Z828 u72 72) u112 112)⟩,⟨Z1631,Z6938,Z1631,Z1631⟩,⟨Z2594,(R (R Z7764 u52 52) u116 116),Z2594,Z2594⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3858,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1137,Z5125,Z1137,Z1137⟩,⟨(R u101 Z1899 101),(R (R Z7185 u13 13) u77 77),(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩,⟨⟨Z499,Z4134,Z499,Z499⟩,⟨(R u91 Z1381 91),(R Z5567 u112 112),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2163,(R (R Z7357 u13 13) u77 77),Z2163,Z2163⟩,Z3184⟩,⟨⟨Z713,(R (R Z4760 u8 8) u72 72),Z713,Z713⟩,⟨Z1533,Z6845,Z1533,Z1533⟩,⟨Z2382,Z7658,Z2382,Z2382⟩,(R Z3313 u112 112)⟩,⟨⟨(R u82 Z923 82),(R (R Z4867 u8 8) u72 72),(R u82 Z923 82),(R u82 Z923 82)⟩,⟨Z1651,(R (R Z7005 u52 52) u116 116),Z1651,Z1651⟩,⟨(R u37 Z2712 37),(R (R Z7792 u52 52) u116 116),(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3692,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 Z970 91),Z4952,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1751,(R (R Z7037 u13 13) u77 77),Z1751,Z1751⟩,⟨Z2786,(R (R Z7843 u52 52) u116 116),Z2786,Z2786⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),(R (R Z3976 u8 8) u72 72),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1194,Z5171,Z1194,Z1194⟩,⟨(R u37 Z1970 37),(R (R Z7261 u52 52) u116 116),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u121 Z2974 121)⟩,⟨⟨(R u91 Z555 91),Z4468,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1425 91),Z6719,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2259 108),(R (R Z7386 u13 13) u77 77),(R u108 Z2259 108),(R u108 Z2259 108)⟩,Z3211⟩,⟨⟨Z760,(R (R Z4788 u8 8) u72 72),Z760,Z760⟩,⟨(R u27 Z1559 27),(R (R Z6879 u52 52) u116 116),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2445,(R (R Z7719 u52 52) u116 116),Z2445,Z2445⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3749,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u82 Z1018 82),Z5074,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R Z1813 u103 103),Z7122,(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u56 Z2813 56)⟩,⟨⟨(R (R Z324 u5 5) u8 8),(R (R Z4008 u8 8) u72 72),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u56 Z1219 56),(R Z5333 u112 112),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u121 Z2093 121),Z7291,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R (R Z3100 u116 116) u123 123)⟩,⟨⟨(R u108 Z600 108),(R Z4594 u112 112),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R (R (R Z1499 u77 77) u85 85) u89 89),(R (R Z6760 u52 52) u116 116),(R (R (R Z1499 u77 77) u85 85) u89 89),(R (R (R Z1499 u77 77) u85 85) u89 89)⟩,⟨(R Z2299 u13 13),Z7445,(R Z2299 u13 13),(R Z2299 u13 13)⟩,(R Z3263 u123 123)⟩,⟨⟨Z796,(R (R Z4812 u8 8) u72 72),Z796,Z796⟩,⟨Z1603,(R (R Z6920 u13 13) u77 77),Z1603,Z1603⟩,⟨Z2558,Z7746,Z2558,Z2558⟩,Z3470⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3811,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u21 Z1103 21),Z5101,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u108 Z1859 108),(R (R Z7168 u52 52) u116 116),(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R u56 Z2873 56)⟩,⟨⟨Z478,Z4052,Z478,Z478⟩,⟨Z1345,Z5454,Z1345,Z1345⟩,⟨(R u108 Z2147 108),(R (R Z7338 u13 13) u77 77),(R u108 Z2147 108),(R u108 Z2147 108)⟩,Z3158⟩,⟨⟨Z685,(R (R Z4738 u8 8) u72 72),Z685,Z685⟩,⟨Z1515,Z6790,Z1515,Z1515⟩,⟨(R Z2351 u38 38),(R (R Z7484 u52 52) u116 116),(R Z2351 u38 38),(R Z2351 u38 38)⟩,(R u56 Z3279 56)⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R (R Z4847 u8 8) u72 72),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1636,Z6976,Z1636,Z1636⟩,⟨Z2633,Z7771,Z2633,Z2633⟩,Z3568⟩⟩,⟨⟨⟨Z161,Z3862,Z161,Z161⟩,⟨Z1141,Z5132,Z1141,Z1141⟩,⟨(R (R u101 Z1904 101) u103 103),Z7196,(R (R u101 Z1904 101) u103 103),(R (R u101 Z1904 101) u103 103)⟩,(R u121 Z2939 121)⟩,⟨⟨Z507,Z4154,Z507,Z507⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z5587,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨(R (R Z2194 u44 44) u59 59),(R (R Z7361 u13 13) u77 77),(R (R Z2194 u44 44) u59 59),(R (R Z2194 u44 44) u59 59)⟩,Z3192⟩,⟨⟨Z717,(R (R Z4765 u8 8) u72 72),Z717,Z717⟩,⟨Z1538,Z6851,Z1538,Z1538⟩,⟨Z2392,Z7673,Z2392,Z2392⟩,Z3317⟩,⟨⟨(R u82 Z927 82),(R (R (R Z4876 u8 8) u72 72) u112 112),(R u82 Z927 82),(R u82 Z927 82)⟩,⟨Z1655,Z7011,Z1655,Z1655⟩,⟨(R u101 Z2729 101),(R (R Z7804 u52 52) u116 116),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3712,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 Z979 91),(R Z4984 u112 112),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1761,(R (R Z7056 u13 13) u77 77),Z1761,Z1761⟩,⟨Z2799,Z7848,Z2799,Z2799⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),(R (R Z3984 u8 8) u72 72),(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R Z1198 u85 85),(R Z5177 u112 112),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u37 Z1974 37),Z7271,(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u121 Z2978 121)⟩,⟨⟨Z565,Z4514,Z565,Z565⟩,⟨(R u91 Z1429 91),(R (R Z6727 u52 52) u116 116),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u108 Z2269 108),(R (R Z7390 u13 13) u77 77),(R u108 Z2269 108),(R u108 Z2269 108)⟩,(R Z3236 u59 59)⟩,⟨⟨(R Z772 u77 77),(R (R Z4796 u8 8) u72 72),(R Z772 u77 77),(R Z772 u77 77)⟩,⟨(R u27 Z1570 27),Z6896,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2455,(R (R Z7728 u52 52) u116 116),Z2455,Z2455⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3757,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u82 Z1029 82),(R Z5081 u112 112),(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨Z1818,(R (R Z7133 u52 52) u116 116),Z1818,Z1818⟩,Z2850⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z4016 u8 8) u72 72),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R Z1248 u72 72),(R Z5401 u112 112),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u121 Z2106 121),(R (R Z7297 u13 13) u77 77),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u57 Z3112 57)⟩,⟨⟨Z605,Z4642,Z605,Z605⟩,⟨Z1503,(R (R (R (R Z6775 u13 13) u52 52) u77 77) u116 116),Z1503,Z1503⟩,⟨(R u101 Z2313 101),(R (R Z7457 u52 52) u116 116),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3267⟩,⟨⟨(R Z803 u8 8),(R (R Z4826 u8 8) u72 72),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1620,(R (R Z6926 u13 13) u77 77),Z1620,Z1620⟩,⟨Z2573,Z7756,Z2573,Z2573⟩,Z3509⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3828,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1110,Z5106,Z1110,Z1110⟩,⟨(R u37 Z1880 37),(R (R Z7176 u13 13) u77 77),(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u56 (R Z2881 u52 52) 56)⟩,⟨⟨Z486,(R Z4094 u112 112),Z486,Z486⟩,⟨Z1352,(R Z5474 u112 112),Z1352,Z1352⟩,⟨(R u108 Z2154 108),(R (R Z7343 u13 13) u77 77),(R u108 Z2154 108),(R u108 Z2154 108)⟩,Z3174⟩,⟨⟨Z689,(R (R Z4752 u8 8) u72 72),Z689,Z689⟩,⟨Z1519,Z6823,Z1519,Z1519⟩,⟨Z2365,Z7640,Z2365,Z2365⟩,Z3283⟩,⟨⟨(R u82 Z911 82),(R (R Z4857 u8 8) u72 72),(R u82 Z911 82),(R u82 Z911 82)⟩,⟨Z1643,Z6982,Z1643,Z1643⟩,⟨(R (R Z2644 u116 116) u123 123),(R (R Z7783 u52 52) u116 116),(R (R Z2644 u116 116) u123 123),(R (R Z2644 u116 116) u123 123)⟩,Z3575⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3868,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u21 Z1152 21),(R Z5141 u112 112),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u101 Z1935 101),Z7233,(R u101 Z1935 101),(R u101 Z1935 101)⟩,Z2946⟩,⟨⟨Z511,Z4178,Z511,Z511⟩,⟨(R u27 Z1397 27),(R Z5636 u112 112),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2201 108),(R (R Z7367 u13 13) u77 77),(R u108 Z2201 108),(R u108 Z2201 108)⟩,Z3197⟩,⟨⟨(R Z721 u77 77),(R (R Z4769 u8 8) u72 72),(R Z721 u77 77),(R Z721 u77 77)⟩,⟨Z1542,(R (R Z6859 u52 52) u116 116),Z1542,Z1542⟩,⟨Z2406,(R (R Z7678 u52 52) u116 116),Z2406,Z2406⟩,Z3331⟩,⟨⟨(R u82 Z931 82),(R (R (R Z4883 u8 8) u72 72) u112 112),(R u82 Z931 82),(R u82 Z931 82)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z7022,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u101 Z2740 101),Z7810,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3641⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30867 ok30867)
