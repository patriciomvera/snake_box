import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s25375 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3514795) (lf 57349) (lf 57349)) (node (lf 10625756950164884652056) (lf 17047060606) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 106115691421873) (lf 7305631303900850290696) (lf 106115691421873) (lf 106115691421873)) (node (lf 136354878750888) (lf 114362497499206) (lf 136354878750888) (lf 136354878750888))) (node (node (lf 22541666164743) (lf 16913031292) (lf 22541666164743) (lf 22541666164743)) (node (lf 11342766245) (lf 8412670146501176623132) (lf 11342766245) (lf 11342766245)) (node (lf 14027399305) (lf 7674737324360576057356) (lf 14027399305) (lf 14027399305)) (lf 16980549861)) (node (node (lf 83418980840616371656237060) (lf 1035923581135798318) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 417827) (lf 1062947927477813256) (lf 417827) (lf 417827)) (node (lf 1531287650685304852) (lf 7231970434992514236436) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 70926889590849)) (node (node (lf 8043618171440365453450) (lf 1135030264486920288) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 855787295844221082) (lf 16577232932) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 140202833862815) (lf 108862389141536) (lf 140202833862815) (lf 140202833862815)) (lf 3375401))) (node (node (node (lf 1335431) (lf 3252619) (lf 1335431) (lf 1335431)) (node (lf 1335331) (lf 123158187999296) (lf 1335331) (lf 1335331)) (node (lf 1614019) (lf 107761266884616) (lf 1614019) (lf 1614019)) (node (lf 9298226494919463764140) (lf 14899216478) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 900812294652502148) (lf 107213927710748) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 19998916642) (lf 8486285987109820284958) (lf 19998916642) (lf 19998916642)) (node (lf 1925339) (lf 7231790287708884205582) (lf 1925339) (lf 1925339)) (lf 13872528070710259515448)) (node (node (lf 5838675991) (lf 1144021519816441908) (lf 5838675991) (lf 5838675991)) (node (lf 103915996881045) (lf 806232303759261710) (lf 103915996881045) (lf 103915996881045)) (node (lf 14967038151) (lf 7231844337501482516506) (lf 14967038151) (lf 14967038151)) (lf 3416479)) (node (node (lf 86322065875085) (lf 11543969816) (lf 86322065875085) (lf 86322065875085)) (node (lf 11658900736126696718364) (lf 16577495108) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 15101206689) (lf 7674728330355460833316) (lf 15101206689) (lf 15101206689)) (lf 3408183))) (node (node (node (lf 4630618117) (lf 13087473688) (lf 4630618117) (lf 4630618117)) (node (lf 99517413531813) (lf 125359358771296) (lf 99517413531813) (lf 99517413531813)) (node (lf 56630687899719) (lf 7305550241306580729868) (lf 56630687899719) (lf 56630687899719)) (lf 974931)) (node (node (lf 1215997190170861574) (lf 878300893987373086) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 3288719375) (lf 1144037462198173792) (lf 3288719375) (lf 3288719375)) (node (lf 6375989319) (lf 96766553096206) (lf 6375989319) (lf 6375989319)) (lf 16846250171)) (node (node (lf 10330428900450345598996) (lf 1026926277485690944) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1564839) (lf 936830094340128788) (lf 1564839) (lf 1564839)) (node (lf 16711950537) (lf 107762474844186) (lf 16711950537) (lf 16711950537)) (lf 3211535)) (node (node (lf 18144022421519) (lf 138548935098396) (lf 18144022421519) (lf 18144022421519)) (node (lf 139100905971869) (lf 1062963869255565392) (lf 139100905971869) (lf 139100905971869)) (node (lf 13134604257418382426148) (lf 7231970450385677025328) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3293509))) (node (node (node (lf 1006706695) (lf 13087752250) (lf 1006706695) (lf 1006706695)) (node (lf 15503532199) (lf 9297870667660967264284) (lf 15503532199) (lf 15503532199)) (node (lf 13490512069) (lf 7231844329804901122060) (lf 13490512069) (lf 13490512069)) (lf 9224480056518695862450)) (node (node (lf 10134659219) (lf 1144021519011135528) (lf 10134659219) (lf 10134659219)) (node (lf 35737416622121) (lf 9372063005305799114848) (lf 35737416622121) (lf 35737416622121)) (node (lf 1008921229322191048) (lf 5903651739295679725588) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 140204511772894)) (node (node (lf 6789122479188201341064) (lf 1144024269602144328) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12953526453) (lf 806234503990509600) (lf 12953526453) (lf 12953526453)) (node (lf 14967070875) (lf 7231862355198526914592) (lf 14967070875) (lf 14967070875)) (lf 3244315)) (node (node (lf 122608365592719) (lf 109962437656616) (lf 122608365592719) (lf 122608365592719)) (node (lf 12953575583) (lf 7231754255613330292744) (lf 12953575583) (lf 12953575583)) (node (lf 1892455) (lf 114361826410556) (lf 1892455) (lf 1892455)) (lf 3342673)))) (node (node (node (node (lf 286727) (lf 3506533) (lf 286727) (lf 286727)) (node (lf 123705863954589) (lf 138550143057966) (lf 123705863954589) (lf 123705863954589)) (node (lf 106115557105825) (lf 720650715760164872) (lf 106115557105825) (lf 106115557105825)) (node (lf 136354744303784) (lf 122059079008326) (lf 136354744303784) (lf 136354744303784))) (node (node (lf 9740205143286557491204) (lf 878294296514854936) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 97318121808009) (lf 9371909845535072895004) (lf 97318121808009) (lf 97318121808009)) (node (lf 181425459019842) (lf 891789700623810572) (lf 181425459019842) (lf 181425459019842)) (lf 16443547829)) (node (node (lf 117108525703317) (lf 1144009972192886830) (lf 117108525703317) (lf 117108525703317)) (node (lf 1466531) (lf 936825693676134412) (lf 1466531) (lf 1466531)) (node (lf 16443416773) (lf 8191237155624174780436) (lf 16443416773) (lf 16443416773)) (lf 8658034785)) (node (node (lf 18143888236557) (lf 1135032463510175844) (lf 18143888236557) (lf 18143888236557)) (node (lf 1126004372998078618) (lf 1112496871911751728) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9371954918371161129118) (lf 8191291205416773091360) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3195179))) (node (node (node (lf 1597579) (lf 3449251) (lf 1597579) (lf 1597579)) (node (lf 11208532131) (lf 117661166649416) (lf 11208532131) (lf 11208532131)) (node (lf 1613893) (lf 8707754990291166740488) (lf 1613893) (lf 1613893)) (lf 1040431)) (node (node (lf 1155085) (lf 878304192388087836) (lf 1155085) (lf 1155085)) (node (lf 130304007577765) (lf 900815594529030190) (lf 130304007577765) (lf 130304007577765)) (node (lf 14027432133) (lf 8707556835206096961550) (lf 14027432133) (lf 14027432133)) (lf 2039993)) (node (node (lf 10671562903) (lf 1008913531397734458) (lf 10671562903) (lf 10671562903)) (node (lf 9002839869819446395028) (lf 936847138313863182) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16711868629) (lf 720660611364814874) (lf 16711868629) (lf 16711868629)) (lf 3178761)) (node (node (lf 103914654638229) (lf 86871887822876) (lf 103914654638229) (lf 103914654638229)) (node (lf 103916399665325) (lf 13289021510) (lf 103916399665325) (lf 103916399665325)) (node (lf 15504023779) (lf 108862657576996) (lf 15504023779) (lf 15504023779)) (lf 3391803))) (node (node (node (lf 9463472261) (lf 13087522846) (lf 9463472261) (lf 9463472261)) (node (lf 6641602578041397330052) (lf 138553766936676) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 127008023044231) (lf 7674512144379207122956) (lf 127008023044231) (lf 127008023044231)) (lf 2056437)) (node (node (lf 9961593105864873598982) (lf 1144001176099864606) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 516143) (lf 8486403089496225153070) (lf 516143) (lf 516143)) (node (lf 6375989263) (lf 8191237152325639897102) (lf 6375989263) (lf 6375989263)) (lf 70926889492541)) (node (node (lf 88520954929289) (lf 1116998270033264704) (lf 88520954929289) (lf 88520954929289)) (node (lf 2023591) (lf 1062947928283119636) (lf 2023591) (lf 2023591)) (node (lf 1008923978503880856) (lf 7674737332057157451802) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 3326223)) (node (node (lf 88521357615255) (lf 95668115193886) (lf 88521357615255) (lf 88521357615255)) (node (lf 9298023808194401632412) (lf 114357800198224) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 130307497681061) (lf 107763951239216) (lf 130307497681061) (lf 130307497681061)) (lf 3227975))) (node (node (node (lf 4764852231) (lf 13422362691) (lf 4764852231) (lf 4764852231)) (node (lf 15503581351) (lf 900814493943660572) (lf 15503581351) (lf 15503581351)) (node (lf 14027399367) (lf 7674584201973245181964) (lf 14027399367) (lf 14027399367)) (lf 8121131093)) (node (node (lf 14161240211) (lf 105564660129856) (lf 14161240211) (lf 14161240211)) (node (lf 1369129474381430824) (lf 806229004821676040) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 123159329751240) (lf 8191048004439824875540) (lf 123159329751240) (lf 123159329751240)) (lf 70927023841401)) (node (node (lf 50031738740763) (lf 1117009265149542484) (lf 50031738740763) (lf 50031738740763)) (node (lf 12953526441) (lf 891811143248035872) (lf 12953526441) (lf 12953526441)) (node (lf 1826911) (lf 738678308409212960) (lf 1826911) (lf 1826911)) (lf 3408159)) (node (node (lf 8191210140627843104910) (lf 139649252048936) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 17114325179) (lf 5460875831733246869512) (lf 17114325179) (lf 17114325179)) (node (lf 15503777959) (lf 7674737355146901635140) (lf 15503777959) (lf 15503777959)) (lf 3490133)))) (node (node (node (node (lf 9518817198302440767492) (lf 3285391) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 123705863938201) (lf 136351522422836) (lf 123705863938201) (lf 123705863938201)) (node (lf 869299194305118368) (lf 738665114269679624) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 8389501029) (lf 999907977518104646) (lf 8389501029) (lf 8389501029))) (node (node (lf 9740205152083657170948) (lf 1008889885857701912) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 11342749833) (lf 9371954881531346681884) (lf 11342749833) (lf 11342749833)) (node (lf 1925325) (lf 936825696897597452) (lf 1925325) (lf 1925325)) (lf 974951)) (node (node (lf 6641530511650192507012) (lf 900827139937992756) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 33538661720085) (lf 9395658764) (lf 33538661720085) (lf 33538661720085)) (node (lf 52232641372183) (lf 114359142055956) (lf 52232641372183) (lf 52232641372183)) (lf 3162371)) (node (node (lf 33537051025421) (lf 1144040758518464614) (lf 33537051025421) (lf 33537051025421)) (node (lf 33539064504349) (lf 16577429564) (lf 33539064504349) (lf 33539064504349)) (node (lf 70925010329681) (lf 129753110380576) (lf 70925010329681) (lf 70925010329681)) (lf 3326251))) (node (node (node (lf 7158066364012550996100) (lf 3219847) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 29139809902627) (lf 138551887888456) (lf 29139809902627) (lf 29139809902627)) (node (lf 11953940565910645915652) (lf 8707800026287440527368) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 892977)) (node (node (lf 147336437276676) (lf 954870333855924252) (lf 147336437276676) (lf 147336437276676)) (node (lf 103915460010125) (lf 1116998272247857216) (lf 103915460010125) (lf 103915460010125)) (node (lf 13758931085) (lf 87970459942926) (lf 13758931085) (lf 13758931085)) (lf 8255135803)) (node (node (lf 14429708439) (lf 1144016569262653498) (lf 14429708439) (lf 14429708439)) (node (lf 1515699) (lf 1062947927880466446) (lf 1515699) (lf 1515699)) (node (lf 15101255833) (lf 8707601877799440515098) (lf 15101255833) (lf 15101255833)) (lf 3326217)) (node (node (lf 720662262378037388) (lf 102265050841116) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 106115557138605) (lf 135802974634054) (lf 106115557138605) (lf 106115557138605)) (node (lf 59930162520133) (lf 8191291207615796346916) (lf 59930162520133) (lf 59930162520133)) (lf 3277117))) (node (node (node (lf 10000375941) (lf 1409091) (lf 10000375941) (lf 10000375941)) (node (lf 8412526040113556504708) (lf 139654889193596) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8486466154191170060422) (lf 7231817308207136849932) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 2056439)) (node (node (lf 927837190347636870) (lf 878300894658461736) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 97318524477583) (lf 8265042170506912530496) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027448463) (lf 8191246159524894654478) (lf 14027448463) (lf 14027448463)) (lf 139105000128748)) (node (node (lf 101715631349909) (lf 1144019867797536832) (lf 101715631349909) (lf 101715631349909)) (node (lf 3825639465) (lf 1112496870435356698) (lf 3825639465) (lf 3825639465)) (node (lf 6376087635) (lf 114359544709146) (lf 6376087635) (lf 6376087635)) (lf 3227925)) (node (node (lf 88521357582479) (lf 123155906297886) (lf 88521357582479) (lf 88521357582479)) (node (lf 4362592287) (lf 15839158380) (lf 4362592287) (lf 4362592287)) (node (lf 15906676901) (lf 114361021104176) (lf 15906676901) (lf 15906676901)) (lf 3244363))) (node (node (node (lf 13355786375) (lf 14362435670) (lf 13355786375) (lf 13355786375)) (node (lf 22542605918217) (lf 9371756723147742019612) (lf 22542605918217) (lf 22542605918217)) (node (lf 13490512009) (lf 7674638245168773726220) (lf 13490512009) (lf 13490512009)) (lf 8389566517)) (node (node (lf 46732801122323) (lf 136350985707640) (lf 46732801122323) (lf 46732801122323)) (node (lf 106114751766697) (lf 846775145363636232) (lf 106114751766697) (lf 106114751766697)) (node (lf 5704933395) (lf 8707583860102396117012) (lf 5704933395) (lf 5704933395)) (lf 8658083961)) (node (node (lf 10404369013426501156891) (lf 1144030866671910996) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 9150449853405299277976) (lf 1062937480237834272) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 69825498701855) (lf 7231970441589584003104) (lf 69825498701855) (lf 69825498701855)) (lf 3277089)) (node (node (lf 18144022470681) (lf 12886310976) (lf 18144022470681) (lf 18144022470681)) (node (lf 9371810785588751483038) (lf 5903624711100845686792) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 16711999689) (lf 114362363281476) (lf 16711999689) (lf 16711999689)) (lf 3490135)))) (node (node (node (node (lf 1335429) (lf 3391859) (lf 1335429) (lf 1335429)) (node (lf 8265006124671624773784) (lf 123157785346106) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 1597507) (lf 96766150443016) (lf 1597507) (lf 1597507)) (node (lf 1135037413930598604) (lf 8707863116264642429008) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 900803497552822404) (lf 1144021517937393688) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 6789194545579406164104) (lf 9372062967922403770396) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1925327) (lf 999876091680899084) (lf 1925327) (lf 1925327)) (lf 2023655)) (node (node (lf 7822230220957683957892) (lf 1116991672963498036) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 93091568007182266614972436) (lf 1062947927746248716) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 12618104422856248573974) (lf 122055723565076) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3260675)) (node (node (lf 33537050976269) (lf 1144050654123114616) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723839311901) (lf 1112503470323793988) (lf 68723839311901) (lf 68723839311901)) (node (lf 1585337444088922144) (lf 7231916400593078714404) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 3391797))) (node (node (node (lf 2483101701) (lf 3441021) (lf 2483101701) (lf 2483101701)) (node (lf 10773348921001831055364) (lf 123159664394326) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8412634141899923931268) (lf 9127854088) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 8657936465)) (node (node (lf 918828891447050372) (lf 1116978478823964700) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1062952877965025444) (lf 1144024268058640456) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 5436465223) (lf 8707601871202370748430) (lf 5436465223) (lf 5436465223)) (lf 16980598971)) (node (node (lf 18143619768329) (lf 954870336271843392) (lf 18143619768329) (lf 18143619768329)) (node (lf 2023609) (lf 806241100255068180) (lf 2023609) (lf 2023609)) (node (lf 16711950549) (lf 7231970438291049119770) (lf 16711950549) (lf 16711950549)) (lf 3260685)) (node (node (lf 846764701413179532) (lf 117658213859356) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 139101174472877) (lf 999913478498795600) (lf 139101174472877) (lf 139101174472877)) (node (lf 64328745918501) (lf 129753378816036) (lf 64328745918501) (lf 64328745918501)) (lf 3547567))) (node (node (node (lf 13221666949) (lf 12080144436) (lf 13221666949) (lf 13221666949)) (node (lf 6912548903) (lf 7895918118056491204636) (lf 6912548903) (lf 6912548903)) (node (lf 40136939708425) (lf 8191048000041778364428) (lf 40136939708425) (lf 40136939708425)) (lf 2056403)) (node (node (lf 1543675923) (lf 1008913530189774888) (lf 1543675923) (lf 1543675923)) (node (lf 96768768655502) (lf 9298276011418640646208) (lf 96768768655502) (lf 96768768655502)) (node (lf 999913480378695822) (lf 122055320911886) (lf 999913480378695822) (lf 999913480378695822)) (lf 139104597409980)) (node (node (lf 101715631349897) (lf 1117002668079775816) (lf 101715631349897) (lf 101715631349897)) (node (lf 8120705081) (lf 16577151002) (lf 8120705081) (lf 8120705081)) (node (lf 8255135771) (lf 129752707727386) (lf 8255135771) (lf 8255135771)) (lf 3408153)) (node (node (lf 87421577519247) (lf 11544100904) (lf 87421577519247) (lf 87421577519247)) (node (lf 4228243487) (lf 2023552) (lf 4228243487) (lf 4228243487)) (node (lf 134706081079461) (lf 11812208688) (lf 134706081079461) (lf 134706081079461)) (lf 3178833))) (node (node (node (lf 13355901063) (lf 15436636262) (lf 13355901063) (lf 13355901063)) (node (lf 10920724719606218145800) (lf 9371783744745506291740) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1646789) (lf 7674728317161321299980) (lf 1646789) (lf 1646789)) (lf 16980582645)) (node (node (lf 46732801187861) (lf 878304193596047406) (lf 46732801187861) (lf 46732801187861)) (node (lf 105564995961000) (lf 12013600776) (lf 105564995961000) (lf 105564995961000)) (node (lf 8043744303020015894674) (lf 90169885884436) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 8658083905)) (node (node (lf 102815008792731) (lf 1144031962425442390) (lf 102815008792731) (lf 102815008792731)) (node (lf 8254890043) (lf 882803944261713956) (lf 8254890043) (lf 8254890043)) (node (lf 69825364418591) (lf 7674728328156437577760) (lf 69825364418591) (lf 69825364418591)) (lf 3227941)) (node (node (lf 35736342732825) (lf 15033794656) (lf 35736342732825) (lf 35736342732825)) (node (lf 70922862567457) (lf 7674539163777948139528) (lf 70922862567457) (lf 70922862567457)) (node (lf 16711983273) (lf 129755526299716) (lf 16711983273) (lf 16711983273)) (lf 3318163))))) (node (node (node (node (node (lf 155653) (lf 3309923) (lf 155653) (lf 155653)) (node (lf 10625756967207516225564) (lf 105564793733166) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 106115691421857) (lf 7674566185375712411656) (lf 106115691421857) (lf 106115691421857)) (node (lf 126459139653800) (lf 8191291226307494019142) (lf 126459139653800) (lf 126459139653800))) (node (node (lf 40134925950983) (lf 17046790270) (lf 40134925950983) (lf 40134925950983)) (node (lf 97318121824393) (lf 9150539909450900865052) (lf 97318121824393) (lf 97318121824393)) (node (lf 14027399305) (lf 108861046964236) (lf 14027399305) (lf 14027399305)) (lf 16980549845)) (node (node (lf 99516071190675) (lf 1116999921649516590) (lf 99516071190675) (lf 99516071190675)) (node (lf 417811) (lf 806222408020246540) (lf 417811) (lf 417811)) (node (lf 12544308434414017740820) (lf 103364025614356) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 8658067553)) (node (node (lf 8043618172539877081226) (lf 1144037459983581280) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1126004373065261234) (lf 999897534573559844) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 9371954918371161194702) (lf 8707755003485306273824) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3408169))) (node (node (node (lf 1597575) (lf 3375481) (lf 1597575) (lf 1597575)) (node (lf 303139) (lf 136352327729216) (lf 303139) (lf 303139)) (node (lf 1630403) (lf 882780302345797640) (lf 1630403) (lf 1630403)) (node (lf 1135037413527748780) (lf 15838740588) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 1155211) (lf 878297595318222876) (lf 1155211) (lf 1155211)) (node (lf 163831125229602) (lf 9371729702649489375262) (lf 163831125229602) (lf 163831125229602)) (node (lf 1794187) (lf 81373390077966) (lf 1794187) (lf 1794187)) (lf 1693419988264583224)) (node (node (lf 5838659603) (lf 864793392365174842) (lf 5838659603) (lf 5838659603)) (node (lf 6936804533563976614036) (lf 806234502782550030) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14430036119) (lf 7674566195271317061658) (lf 14430036119) (lf 14430036119)) (lf 3514795)) (node (node (lf 103914386186389) (lf 123155503644696) (lf 103914386186389) (lf 103914386186389)) (node (lf 106115557187765) (lf 1112511166905303108) (lf 106115557187765) (lf 106115557187765)) (node (lf 123709957996704) (lf 107763145932836) (lf 123709957996704) (lf 123709957996704)) (lf 3506487))) (node (node (node (lf 2483200005) (lf 10470121500) (lf 2483200005) (lf 2483200005)) (node (lf 125906229469349) (lf 136354475212896) (lf 125906229469349) (lf 125906229469349)) (node (lf 98530627489893313900199942) (lf 7674485122781442850828) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1007699)) (node (node (lf 1216014782356905990) (lf 864777999202385950) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 401455) (lf 1135043457082949752) (lf 401455) (lf 401455)) (node (lf 647239) (lf 103363622961166) (lf 647239) (lf 647239)) (lf 16846119099)) (node (node (lf 10330428896601853558792) (lf 1026927930309902400) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1564823) (lf 1112503467102568468) (lf 1564823) (lf 1564823)) (node (lf 15101141145) (lf 8191237158922709663770) (lf 15101141145) (lf 15101141145)) (lf 3244303)) (node (node (lf 52229017165839) (lf 139648446742556) (lf 52229017165839) (lf 52229017165839)) (node (lf 139100905906333) (lf 1112518864292118608) (lf 139100905906333) (lf 139100905906333)) (node (lf 15906676963) (lf 103365904662576) (lf 15906676963) (lf 15906676963)) (lf 3342661))) (node (node (node (lf 2617319431) (lf 12886040640) (lf 2617319431) (lf 2617319431)) (node (lf 11745419427) (lf 9371657643955939688476) (lf 11745419427) (lf 11745419427)) (node (lf 13490512069) (lf 87970325725196) (lf 13490512069) (lf 13490512069)) (lf 2007157)) (node (node (lf 10403094675) (lf 107214062059566) (lf 10403094675) (lf 10403094675)) (node (lf 3288719401) (lf 9372081019704308629600) (lf 3288719401) (lf 3288719401)) (node (lf 1008921229322191048) (lf 7231817312605183361044) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 140204511772862)) (node (node (lf 1269787) (lf 963886881576763476) (lf 1269787) (lf 1269787)) (node (lf 12416622761) (lf 738678307805233184) (lf 12416622761) (lf 12416622761)) (node (lf 14698569883) (lf 7674584212968361459744) (lf 14698569883) (lf 14698569883)) (lf 3277083)) (node (node (lf 7010483411371519295630) (lf 117659019165736) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 17114341567) (lf 7305541231908302716936) (lf 17114341567) (lf 17114341567)) (node (lf 6913024071) (lf 122058407919676) (lf 6913024071) (lf 6913024071)) (lf 3375445)))) (node (node (node (node (lf 286739) (lf 3178861) (lf 286739) (lf 286739)) (node (lf 106113677910169) (lf 102266661453876) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115288670369) (lf 7231862342004387381256) (lf 106115288670369) (lf 106115288670369)) (node (lf 15906726115) (lf 129755660517446) (lf 15906726115) (lf 15906726115))) (node (node (lf 9740205152082650513412) (lf 810731505138958360) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 11879653541) (lf 8412724189696705167388) (lf 11879653541) (lf 11879653541)) (node (lf 1695949) (lf 114358605185036) (lf 1695949) (lf 1695949)) (lf 16443416757)) (node (node (lf 99516071190661) (lf 1144021519413788718) (lf 99516071190661) (lf 99516071190661)) (node (lf 1466515) (lf 936847138179645452) (lf 1466515) (lf 1466515)) (node (lf 14295802005) (lf 882786899415564308) (lf 14295802005) (lf 14295802005)) (lf 8658034753)) (node (node (lf 33537319477275) (lf 1144039659006836836) (lf 33537319477275) (lf 33537319477275)) (node (lf 1548349) (lf 12013928496) (lf 1548349) (lf 1548349)) (node (lf 9371954918370892693662) (lf 8707800039481580060704) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3244331))) (node (node (node (lf 1335443) (lf 3473785) (lf 1335443) (lf 1335443)) (node (lf 15235063971) (lf 123158724870216) (lf 15235063971) (lf 15235063971)) (node (lf 55531042054213) (lf 891787501600555016) (lf 55531042054213) (lf 55531042054213)) (lf 1648386739695894574)) (node (node (lf 147336437276676) (lf 864776899690758172) (lf 147336437276676) (lf 147336437276676)) (node (lf 103915728511117) (lf 1144013272942362676) (lf 103915728511117) (lf 103915728511117)) (node (lf 15906513101) (lf 6051252710184853962766) (lf 15906513101) (lf 15906513101)) (lf 8523849851)) (node (node (lf 10268893319) (lf 1035935129162006586) (lf 10268893319) (lf 10268893319)) (node (lf 9002857884217955877012) (lf 12013649934) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14430150809) (lf 7231862351899992031258) (lf 14430150809) (lf 14430150809)) (lf 3211529)) (node (node (lf 103914654638221) (lf 92369446043676) (lf 103914654638221) (lf 103914654638221)) (node (lf 139100906021045) (lf 16577511494) (lf 139100906021045) (lf 139100906021045)) (node (lf 15504007331) (lf 8707755005684329529380) (lf 15504007331) (lf 15504007331)) (lf 3440955))) (node (node (node (lf 10000343173) (lf 11275427880) (lf 10000343173) (lf 10000343173)) (node (lf 8412526040113757855906) (lf 138553901154406) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8486466157489772093634) (lf 81373255860236) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 2007267)) (node (node (lf 113811198828687) (lf 107213927809064) (lf 113811198828687) (lf 113811198828687)) (node (lf 385039) (lf 9371846805035894243374) (lf 385039) (lf 385039)) (node (lf 647183) (lf 882783600880680974) (lf 647183) (lf 647183)) (lf 14020102025499227619388)) (node (node (lf 10805780631) (lf 1116999922857476160) (lf 10805780631) (lf 10805780631)) (node (lf 2023575) (lf 1062930883906732052) (lf 2023575) (lf 2023575)) (node (lf 1117010369560772760) (lf 108861986488346) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 3391763)) (node (node (lf 88521357615247) (lf 102265185058846) (lf 88521357615247) (lf 88521357615247)) (node (lf 9298023808193998979228) (lf 135803645722704) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 125909316706469) (lf 8191237171017337569328) (lf 125909316706469) (lf 125909316706469)) (lf 3293511))) (node (node (node (lf 9597689991) (lf 13423370312) (lf 9597689991) (lf 9597689991)) (node (lf 15503515783) (lf 1116987276057837596) (lf 15503515783) (lf 15503515783)) (node (lf 114912455614601) (lf 90169349013516) (lf 114912455614601) (lf 114912455614601)) (lf 8121131061)) (node (node (lf 7748434236364146507923) (lf 107215270019136) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 97318524526761) (lf 720650710592782344) (lf 97318524526761) (lf 97318524526761)) (node (lf 123159329734856) (lf 7231844334202947633172) (lf 123159329734856) (lf 123159329734856)) (lf 8658083965)) (node (node (lf 50031738707987) (lf 1117009268907638868) (lf 50031738707987) (lf 50031738707987)) (node (lf 12953526425) (lf 1112503467907874848) (lf 12953526425) (lf 12953526425)) (node (lf 53332690034775) (lf 7231916398394055458848) (lf 53332690034775) (lf 53332690034775)) (lf 3440927)) (node (node (lf 8191210140627843072142) (lf 11678351406) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12819226783) (lf 78074452492296) (lf 12819226783) (lf 12819226783)) (node (lf 1108012517094375590) (lf 108864805060676) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3359063)))) (node (node (node (node (lf 1106053) (lf 3309935) (lf 1106053) (lf 1106053)) (node (lf 123708011454621) (lf 138550545711156) (lf 123708011454621) (lf 123708011454621)) (node (lf 869299194305052832) (lf 7231916385199915925512) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 200119438647396) (lf 122059750096976) (lf 200119438647396) (lf 200119438647396))) (node (node (lf 110511187370119) (lf 1116976279800709144) (lf 110511187370119) (lf 110511187370119)) (node (lf 101716705222793) (lf 9150611967044938924060) (lf 101716705222793) (lf 101716705222793)) (node (lf 1679499) (lf 122055186694156) (lf 1679499) (lf 1679499)) (lf 974935)) (node (node (lf 7822122132367603810436) (lf 954862086377865268) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 64324987297813) (lf 12013633548) (lf 64324987297813) (lf 64324987297813)) (node (lf 12618104422856248672326) (lf 8191291198819703324692) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3195139)) (node (node (lf 18143888187405) (lf 1144040762276560998) (lf 18143888187405) (lf 18143888187405)) (node (lf 68723570860085) (lf 891820490371940420) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332689952801) (lf 10738466848) (lf 53332689952801) (lf 53332689952801)) (lf 3178801))) (node (node (node (lf 1089541) (lf 3375485) (lf 1089541) (lf 1089541)) (node (lf 55528088969251) (lf 139651399532616) (lf 55528088969251) (lf 55528088969251)) (node (lf 125908377182341) (lf 936823497874341896) (lf 125908377182341) (lf 125908377182341)) (lf 1056849)) (node (node (lf 112711552966797) (lf 963856091493089308) (lf 112711552966797) (lf 112711552966797)) (node (lf 130304812884133) (lf 1135012670757371968) (lf 130304812884133) (lf 130304812884133)) (node (lf 15906480269) (lf 720654014295048206) (lf 15906480269) (lf 15906480269)) (lf 17114833147)) (node (node (lf 7895918115861830975622) (lf 1144021520219095098) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564857) (lf 98415821193230) (lf 1564857) (lf 1564857)) (node (lf 14430052505) (lf 738675009874329626) (lf 14430052505) (lf 14430052505)) (lf 3178765)) (node (node (lf 846764701413228692) (lf 105563585773596) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 106115557138589) (lf 13960110160) (lf 106115557138589) (lf 106115557138589)) (node (lf 59930162520101) (lf 8707800041680603316260) (lf 59930162520101) (lf 59930162520101)) (lf 3309885))) (node (node (node (lf 11074117765) (lf 1597612) (lf 11074117765) (lf 11074117765)) (node (lf 8412526040113757855876) (lf 774704908015468568) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 8486466157489704943750) (lf 7305604284502109274124) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 2023651)) (node (node (lf 927837191354310794) (lf 864783496760524840) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 105015240155279) (lf 9150593972437638709312) (lf 105015240155279) (lf 105015240155279)) (node (lf 14966972615) (lf 114358739402766) (lf 14966972615) (lf 14966972615)) (lf 1139548161054703804)) (node (node (lf 10805780629) (lf 1144021520621748288) (lf 10805780629) (lf 10805780629)) (node (lf 3825639449) (lf 891811142845382682) (lf 3825639449) (lf 3825639449)) (node (lf 8255168603) (lf 8191291202118238208026) (lf 8255168603) (lf 8255168603)) (lf 3277077)) (node (node (lf 105014166282383) (lf 136350046027806) (lf 105014166282383) (lf 105014166282383)) (node (lf 4228341807) (lf 15838666860) (lf 4228341807) (lf 4228341807)) (node (lf 16443547845) (lf 8191291214212866113584) (lf 16443547845) (lf 16443547845)) (lf 3260747))) (node (node (node (lf 10134610055) (lf 15033524320) (lf 10134610055) (lf 10134610055)) (node (lf 26940786647049) (lf 8264979100320919928860) (lf 26940786647049) (lf 26940786647049)) (node (lf 14027399365) (lf 96766418878476) (lf 14027399365) (lf 14027399365)) (lf 7852564565)) (node (node (lf 29139004497941) (lf 136352529481848) (lf 29139004497941) (lf 29139004497941)) (node (lf 864788446912544936) (lf 882803942382665736) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 6107619411) (lf 720657312829931540) (lf 6107619411) (lf 6107619411)) (lf 70927023808609)) (node (node (lf 10404369013426366930962) (lf 1117010364661170262) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 1531963) (lf 1062947929088426016) (lf 1531963) (lf 1531963)) (node (lf 69825364451415) (lf 103364830920736) (lf 69825364451415) (lf 69825364451415)) (lf 3326241)) (node (node (lf 35736342749213) (lf 13423181896) (lf 35736342749213) (lf 35736342749213)) (node (lf 1581121) (lf 6936642379230459625480) (lf 1581121) (lf 1581121)) (node (lf 16711999657) (lf 8707800059272789360708) (lf 16711999657) (lf 16711999657)) (lf 3490139)))) (node (node (node (node (lf 1597573) (lf 3473779) (lf 1597573) (lf 1597573)) (node (lf 1008911880453079196) (lf 136351925076026) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 565315) (lf 7231970428395444469768) (lf 565315) (lf 565315)) (node (lf 1135037413930598572) (lf 999913475076243536) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 900812293645844612) (lf 878288799225069596) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 163831125229602) (lf 9372080982320913285148) (lf 163831125229602) (lf 163831125229602)) (node (lf 1695883) (lf 1062926486464200716) (lf 1695883) (lf 1695883)) (lf 2023639)) (node (node (lf 7822230220957885309060) (lf 1116999922052169780) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 103916265447589) (lf 135799082319884) (lf 103916265447589) (lf 103916265447589)) (node (lf 14967038163) (lf 129752305074196) (lf 14967038163) (lf 14967038163)) (lf 3293443)) (node (node (lf 88521223397525) (lf 1144050657881211000) (lf 88521223397525) (lf 88521223397525)) (node (lf 68723570810909) (lf 13153894451) (lf 68723570810909) (lf 68723570810909)) (node (lf 15101321425) (lf 96768029491236) (lf 15101321425) (lf 15101321425)) (lf 3473717))) (node (node (node (lf 4630585349) (lf 3359103) (lf 4630585349) (lf 4630585349)) (node (lf 10773348927598900822020) (lf 136353804124246) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8412670170696942895236) (lf 8707863076682223829000) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 8657936433)) (node (node (lf 918828892453707914) (lf 1135014318951071772) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1062952877965025420) (lf 963886880033259604) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 6376005711) (lf 7231916388498450808846) (lf 6376005711) (lf 6376005711)) (lf 17114816747)) (node (node (lf 18143619751945) (lf 963875882702389312) (lf 18143619751945) (lf 18143619751945)) (node (lf 1564851) (lf 882803943187972116) (lf 1564851) (lf 1564851)) (node (lf 15101239449) (lf 103364428267546) (lf 15101239449) (lf 15101239449)) (lf 3293453)) (node (node (lf 1302559) (lf 123155772080156) (lf 1302559) (lf 1302559)) (node (lf 139101174472861) (lf 1112511167710609488) (lf 139101174472861) (lf 139101174472861)) (node (lf 59930162274341) (lf 11006902308) (lf 59930162274341) (lf 59930162274341)) (lf 3178821))) (node (node (node (lf 13221798021) (lf 13087703092) (lf 13221798021) (lf 13221798021)) (node (lf 11342766243) (lf 8264852999531353325596) (lf 11342766243) (lf 11342766243)) (node (lf 44535120453641) (lf 693631317019148300) (lf 44535120453641) (lf 44535120453641)) (lf 2056371)) (node (node (lf 1812111379) (lf 1116999921246863400) (lf 1812111379) (lf 1812111379)) (node (lf 104465417232526) (lf 9372062987713613070400) (lf 104465417232526) (lf 104465417232526)) (node (lf 1712209) (lf 129751902421006) (lf 1712209) (lf 1712209)) (lf 2089087)) (node (node (lf 10805780617) (lf 1135017066589290568) (lf 10805780617) (lf 10805780617)) (node (lf 3825541145) (lf 1112511164086730778) (lf 3825541145) (lf 3825541145)) (node (lf 12765696389844703002650) (lf 10335813658) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3473689)) (node (node (lf 105014032031887) (lf 95668786282536) (lf 105014032031887) (lf 105014032031887)) (node (lf 8523341855) (lf 1062971569863491678) (lf 8523341855) (lf 8523341855)) (node (lf 130307497435301) (lf 7305793462074738245692) (lf 130307497435301) (lf 130307497435301)) (lf 3211601))) (node (node (node (lf 13356032135) (lf 16644137080) (lf 13356032135) (lf 13356032135)) (node (lf 10920724719606218129416) (lf 7896107269240841109532) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 13490495625) (lf 107761535320076) (lf 13490495625) (lf 13490495625)) (lf 16712114405)) (node (node (lf 83417800140907063963435012) (lf 864786795295408174) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 105564995944616) (lf 16577003528) (lf 105564995944616) (lf 105564995944616)) (node (lf 1744981) (lf 738671711339446292) (lf 1744981) (lf 1744981)) (lf 70927023611969)) (node (node (lf 6862900449933387776138) (lf 1144031966183538774) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 94905178124558541550665754) (lf 1112496871106445348) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 105785658228184424664121374) (lf 107762877497376) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3260709)) (node (node (lf 53328528777241) (lf 15302230116) (lf 53328528777241) (lf 53328528777241)) (node (lf 70922862469153) (lf 84671522357256) (lf 70922862469153) (lf 70922862469153)) (node (lf 15369576617) (lf 13154385988) (lf 15369576617) (lf 15369576617)) (lf 3342687))))) (node (node (node (node (node (lf 286725) (lf 3375461) (lf 286725) (lf 286725)) (node (lf 10625756967207516209176) (lf 109962840309806) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 106115691323553) (lf 87970057289736) (lf 106115691323553) (lf 106115691323553)) (node (lf 1117019166727536808) (lf 8707800060372300988486) (lf 1117019166727536808) (lf 1117019166727536808))) (node (node (lf 40134926082057) (lf 17047249022) (lf 40134926082057) (lf 40134926082057)) (node (lf 11879653543) (lf 8265105201110486532124) (lf 11879653543) (lf 11879653543)) (node (lf 1646729) (lf 8191246158425383026700) (lf 1646729) (lf 1646729)) (lf 16980549813)) (node (node (lf 117108525670547) (lf 1135002772938129454) (lf 117108525670547) (lf 117108525670547)) (node (lf 1482931) (lf 806225706555179020) (lf 1482931) (lf 1482931)) (node (lf 1531287650685190164) (lf 7674728321559367811092) (lf 1531287650685190164) (lf 1531287650685190164)) (lf 8658067521)) (node (node (lf 1286173) (lf 1144037463741677664) (lf 1286173) (lf 1286173)) (node (lf 9224227824150620029082) (lf 135800692932644) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8265145767599913156766) (lf 891800695740088352) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3457321))) (node (node (node (lf 1204363) (lf 3408249) (lf 1204363) (lf 1204363)) (node (lf 319523) (lf 138551351017536) (lf 319523) (lf 319523)) (node (lf 1728707) (lf 108860778528776) (lf 1728707) (lf 1728707)) (lf 1040487)) (node (node (lf 1171595) (lf 810733704162213916) (lf 1171595) (lf 1171595)) (node (lf 103915728511141) (lf 954857690277511208) (lf 103915728511141) (lf 103915728511141)) (node (lf 1925259) (lf 7231817309306648477710) (lf 1925259) (lf 1925259)) (lf 1693423836756623416)) (node (node (lf 5838725143) (lf 900827140340645946) (lf 5838725143) (lf 5838725143)) (node (lf 9002857885867424759972) (lf 882803942785318926) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076798001593970114710) (lf 87971265249306) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3547567)) (node (node (lf 103914386186381) (lf 138548666662936) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115557187757) (lf 1062957276212330564) (lf 106115557187757) (lf 106115557187757)) (node (lf 6913040483) (lf 882795695508586532) (lf 6913040483) (lf 6913040483)) (lf 3522871))) (node (node (node (lf 4630683653) (lf 13087506460) (lf 4630683653) (lf 4630683653)) (node (lf 125906229502117) (lf 138553498501216) (lf 125906229502117) (lf 125906229502117)) (node (lf 98531217785703672605851654) (lf 78074720927756) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 111830139851395718072385586)) (node (node (lf 1216014783430647814) (lf 1116979578335592478) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 3288719375) (lf 1144050656337707128) (lf 3288719375) (lf 3288719375)) (node (lf 5302181903) (lf 7305793436785970806798) (lf 5302181903) (lf 5302181903)) (lf 9372081034554964132026)) (node (node (lf 10330428900450345598984) (lf 1035933476740448320) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 2023615) (lf 12013699092) (lf 2023615) (lf 2023615)) (node (lf 16711950489) (lf 8707745992987516633114) (lf 16711950489) (lf 16711950489)) (lf 3260687)) (node (node (lf 52228882915343) (lf 92369580261406) (lf 52228882915343) (lf 52228882915343)) (node (lf 7084401006900703232156) (lf 114357799878707) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 15369789637) (lf 7305793455477668479024) (lf 15369789637) (lf 15369789637)) (lf 3162439))) (node (node (node (lf 4764803079) (lf 13087801408) (lf 4764803079) (lf 4764803079)) (node (lf 15503515811) (lf 774711505353768988) (lf 15503515811) (lf 15503515811)) (node (lf 110514274869385) (lf 720652914783420428) (lf 110514274869385) (lf 110514274869385)) (lf 8389599349)) (node (node (lf 10403111059) (lf 107214464712756) (lf 10403111059) (lf 10403111059)) (node (lf 4362477615) (lf 806221308240166920) (lf 4362477615) (lf 4362477615)) (node (lf 114912791199944) (lf 7674539170375017906196) (lf 114912791199944) (lf 114912791199944)) (lf 1148555360443547838)) (node (node (lf 32437673631771) (lf 1008922877850550356) (lf 32437673631771) (lf 32437673631771)) (node (lf 12416622745) (lf 882803943993278496) (lf 12416622745) (lf 12416622745)) (node (lf 16846119067) (lf 90170691190816) (lf 16846119067) (lf 16846119067)) (lf 3293467)) (node (node (lf 8191075032088930599054) (lf 123156577386536) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12819325103) (lf 7674476113383164837896) (lf 12819325103) (lf 12819325103)) (node (lf 6912794663) (lf 129754989428796) (lf 6912794663) (lf 6912794663)) (lf 3391829)))) (node (node (node (node (lf 548883) (lf 3244397) (lf 548883) (lf 548883)) (node (lf 123708011454623) (lf 109963242962996) (lf 123708011454623) (lf 123708011454623)) (node (lf 7121298999747529801888) (lf 7674584199774221926408) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 16846266603) (lf 13288603718) (lf 16846266603) (lf 16846266603))) (node (node (lf 79791760605869319544422404) (lf 878300893584719896) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 101716168319113) (lf 9150593952646429409308) (lf 101716168319113) (lf 101716168319113)) (node (lf 1679555) (lf 8191291194421656813580) (lf 1679555) (lf 1679555)) (lf 991351)) (node (node (lf 117110136316053) (lf 864790093830291508) (lf 117110136316053) (lf 117110136316053)) (node (lf 1482805) (lf 936825696293617676) (lf 1482805) (lf 1482805)) (node (lf 1098995421161226388) (lf 7674737328758622568468) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 70926620958785)) (node (node (lf 15944730714125) (lf 1144039662764933220) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738222026805) (lf 1112496872717058108) (lf 35738222026805) (lf 35738222026805)) (node (lf 9371950412022486253726) (lf 936836692013875232) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3260715))) (node (node (node (lf 1597587) (lf 3539321) (lf 1597587) (lf 1597587)) (node (lf 1017911383462019235) (lf 126457259802696) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 11953868501719538221060) (lf 114358336749576) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 1056877)) (node (node (lf 17985282052) (lf 878307490923020316) (lf 17985282052) (lf 17985282052)) (node (lf 130304812916909) (lf 954865387127341114) (lf 130304812916909) (lf 130304812916909)) (node (lf 14027432077) (lf 7231844330904412749838) (lf 14027432077) (lf 14027432077)) (lf 8389615675)) (node (node (lf 10671546515) (lf 1116994971498381370) (lf 10671546515) (lf 10671546515)) (node (lf 974871) (lf 16577052686) (lf 974871) (lf 974871)) (node (lf 15101255881) (lf 7674584209669826576410) (lf 15101255881) (lf 15101255881)) (lf 3227913)) (node (node (lf 103914386137229) (lf 11544002588) (lf 103914386137229) (lf 103914386137229)) (node (lf 103916399599773) (lf 999907980940656710) (lf 103916399599773) (lf 103916399599773)) (node (lf 8634112179769926238370) (lf 891802894763343908) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3506491))) (node (node (node (lf 11074084997) (lf 13087604776) (lf 11074084997) (lf 11074084997)) (node (lf 8412490009117514285188) (lf 138555109113976) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7896134315035445444742) (lf 8191020978444014092300) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 2007251)) (node (node (lf 783713206178758790) (lf 878297596123529256) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 3154436111) (lf 9371954894725486215220) (lf 3154436111) (lf 3154436111)) (node (lf 14027448519) (lf 7674737325460087685134) (lf 14027448519) (lf 14027448519)) (lf 139105067180221)) (node (node (lf 10268893321) (lf 1135012668542779456) (lf 10268893321) (lf 10268893321)) (node (lf 9076653869361316282518) (lf 806232304564568090) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1117015867253129368) (lf 8707755000186771390490) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 3522835)) (node (node (lf 105014166282395) (lf 109961766567966) (lf 105014166282395) (lf 105014166282395)) (node (lf 1564735) (lf 14898937907) (lf 1564735) (lf 1564735)) (node (lf 16443613413) (lf 7674737344151785357360) (lf 16443613413) (lf 16443613413)) (lf 3162443))) (node (node (node (lf 10134560903) (lf 14228217940) (lf 10134560903) (lf 10134560903)) (node (lf 8486285992611741450374) (lf 1135001674567352348) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1646791) (lf 738667313292935180) (lf 1646791) (lf 1646791)) (lf 8389566565)) (node (node (lf 1220629) (lf 123156846174304) (lf 1220629) (lf 1220629)) (node (lf 106114751783085) (lf 806234502379896840) (lf 106114751783085) (lf 106114751783085)) (node (lf 5839167571) (lf 87970862596116) (lf 5839167571) (lf 5839167571)) (lf 70927023841377)) (node (node (lf 10404224882845128286226) (lf 1135023667417153620) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 16711688377) (lf 12013797408) (lf 16711688377) (lf 16711688377)) (node (lf 69825498701911) (lf 96767761055776) (lf 69825498701911) (lf 69825498701911)) (lf 3490079)) (node (node (lf 8191210140077751713934) (lf 12081004596) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17114325167) (lf 639585922467348488) (lf 17114325167) (lf 17114325167)) (node (lf 16711999717) (lf 8191246189211708604484) (lf 16711999717) (lf 16711999717)) (lf 3408215)))) (node (node (node (node (lf 1138821) (lf 3482023) (lf 1138821) (lf 1138821)) (node (lf 123708011454617) (lf 105565599039546) (lf 123708011454617) (lf 123708011454617)) (node (lf 869299194036617376) (lf 7305703361494888349704) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 139104127590573) (lf 129756331606096) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 110512261243017) (lf 1135014318682636312) (lf 110512261243017) (lf 110512261243017)) (node (lf 12416589993) (lf 9371972895929856196636) (lf 12416589993) (lf 12416589993)) (node (lf 1695939) (lf 129751768203276) (lf 1695939) (lf 1695939)) (lf 2040055)) (node (node (lf 7822230220957885309074) (lf 954870335466537012) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 93091568025198314593337380) (lf 9396215820) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12618104422856248672278) (lf 8707800032884510294036) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3227907)) (node (node (lf 33537319477269) (lf 1135043454868357240) (lf 33537319477269) (lf 33537319477269)) (node (lf 68723570860061) (lf 1112497972765573188) (lf 68723570860061) (lf 68723570860061)) (node (lf 70925010329633) (lf 999887086797176864) (lf 70925010329633) (lf 70925010329633)) (lf 3309873))) (node (node (node (lf 872488965) (lf 3391869) (lf 872488965) (lf 872488965)) (node (lf 55528894308389) (lf 123159530176596) (lf 55528894308389) (lf 55528894308389)) (node (lf 8412670172896167502018) (lf 122054918258696) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1056817)) (node (node (lf 774704907278172292) (lf 963877533110681628) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 130303739076749) (lf 1144019870012129344) (lf 130303739076749) (lf 130303739076749)) (node (lf 1062963875027648652) (lf 7674584203072756809742) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 16980599019)) (node (node (lf 1253401) (lf 900825487919087680) (lf 1253401) (lf 1253401)) (node (lf 1515687) (lf 806232304161914900) (lf 1515687) (lf 1515687)) (node (lf 16711868569) (lf 7231916395095520575514) (lf 16711868569) (lf 16711868569)) (lf 3195149)) (node (node (lf 846764701413228684) (lf 109961632350236) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 139101174472885) (lf 13959618640) (lf 139101174472885) (lf 139101174472885)) (node (lf 55531981545509) (lf 936838891037130788) (lf 55531981545509) (lf 55531981545509)) (lf 3350935))) (node (node (node (lf 13221601413) (lf 13087653934) (lf 13221601413) (lf 13221601413)) (node (lf 1368103) (lf 1026915283241828376) (lf 1368103) (lf 1368103)) (node (lf 1646665) (lf 7674539165976971395084) (lf 1646665) (lf 1646665)) (lf 2023603)) (node (node (lf 7600842271574514024582) (lf 878307491728326696) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 855780697969049742) (lf 9298167925027583557696) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 13893165199) (lf 8191291195521168441358) (lf 13893165199) (lf 13893165199)) (lf 139105000128700)) (node (node (lf 10268876937) (lf 954873085252239432) (lf 10268876937) (lf 10268876937)) (node (lf 8120639541) (lf 936833392875012122) (lf 8120639541) (lf 8120639541)) (node (lf 6376087579) (lf 8707800036183045177370) (lf 6376087579) (lf 6376087579)) (lf 3293461)) (node (node (lf 122606352326799) (lf 138549069316126) (lf 122606352326799) (lf 122606352326799)) (node (lf 4228341791) (lf 16577822828) (lf 4228341791) (lf 4228341791)) (node (lf 16443547813) (lf 122057602613296) (lf 16443547813) (lf 16443547813)) (lf 3293515))) (node (node (node (lf 11208351879) (lf 15033983072) (lf 11208351879) (lf 11208351879)) (node (lf 31338833158153) (lf 8412553052910864777244) (lf 31338833158153) (lf 31338833158153)) (node (lf 14027399365) (lf 7305757406889440149516) (lf 14027399365) (lf 14027399365)) (lf 7852564533)) (node (node (lf 46731190542357) (lf 139649520590974) (lf 46731190542357) (lf 46731190542357)) (node (lf 97318457409704) (lf 1112496869227397128) (lf 97318457409704) (lf 97318457409704)) (node (lf 5839151123) (lf 7231862348601457147924) (lf 5839151123) (lf 5839151123)) (lf 70927023808577)) (node (node (lf 10404369013426501148690) (lf 1135024763170685014) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 4228358203) (lf 1062937480976498720) (lf 4228358203) (lf 4228358203)) (node (lf 69825364451359) (lf 8707709967489032486944) (lf 69825364451359) (lf 69825364451359)) (lf 3178789)) (node (node (lf 35736342749209) (lf 14228488276) (lf 35736342749209) (lf 35736342749209)) (node (lf 35738221944865) (lf 81372987424776) (lf 35738221944865) (lf 35738221944865)) (node (lf 15503794345) (lf 936856483223175236) (lf 15503794345) (lf 15503794345)) (lf 3162463)))) (node (node (node (node (lf 1138823) (lf 3506547) (lf 1138823) (lf 1138823)) (node (lf 1008911880453079192) (lf 138550948364346) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 581699) (lf 103363220307976) (lf 581699) (lf 581699)) (node (lf 1067481769849749676) (lf 1062963869859545168) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 7379454317793297612932) (lf 756690508633669660) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 19998818338) (lf 837764099294576670) (lf 19998818338) (lf 19998818338)) (node (lf 1794243) (lf 5682263785514463297550) (lf 1794243) (lf 1794243)) (lf 2039929)) (node (node (lf 1237015) (lf 1135014320561684532) (lf 1237015) (lf 1237015)) (node (lf 103916265447573) (lf 806225706689396750) (lf 103916265447573) (lf 103916265447573)) (node (lf 14430134471) (lf 9933160468) (lf 14430134471) (lf 14430134471)) (lf 3318163)) (node (node (lf 88521223397517) (lf 1144052856904466556) (lf 88521223397517) (lf 88521223397517)) (node (lf 11658630518499585720348) (lf 13154803780) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 15101321377) (lf 7231970443788607258660) (lf 15101321377) (lf 15101321377)) (lf 3506485))) (node (node (node (lf 1409392645) (lf 3383707) (lf 1409392645) (lf 1409392645)) (node (lf 99517413499043) (lf 138552827412566) (lf 99517413499043) (lf 99517413499043)) (node (lf 8412670172895966150788) (lf 999873892657643528) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 7315529777)) (node (node (lf 7527046286980775231620) (lf 1144000076588236828) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1062952877763625100) (lf 1117009267364134996) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 663631) (lf 7305703364793423233038) (lf 663631) (lf 663631)) (lf 17114816731)) (node (node (lf 31337759285257) (lf 1008911878976176192) (lf 31337759285257) (lf 31337759285257)) (node (lf 1466535) (lf 891811142442729492) (lf 1466535) (lf 1466535)) (node (lf 16711852233) (lf 7305793443383040573466) (lf 16711852233) (lf 16711852233)) (lf 3326221)) (node (node (lf 18144022454287) (lf 125354795368476) (lf 18144022454287) (lf 18144022454287)) (node (lf 103915996946589) (lf 1062963868517138483) (lf 103915996946589) (lf 103915996946589)) (node (lf 64328208785445) (lf 8707863092075386617892) (lf 64328208785445) (lf 64328208785445)) (lf 3195205))) (node (node (node (lf 7231862348606289805445) (lf 12483387450) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11745435815) (lf 8412426952121298173980) (lf 11745435815) (lf 11745435815)) (node (lf 44535120437257) (lf 6051252709085342334988) (lf 44535120437257) (lf 44535120437257)) (lf 1859795)) (node (node (lf 5570207763) (lf 1135014319756378152) (lf 5570207763) (lf 5570207763)) (node (lf 104465350049934) (lf 9371954905720602493000) (lf 104465350049934) (lf 104465350049934)) (node (lf 6510223433) (lf 9530507278) (lf 6510223433) (lf 6510223433)) (lf 8658083935)) (node (node (lf 12416458905) (lf 1135017070347386952) (lf 12416458905) (lf 12416458905)) (node (lf 8120639529) (lf 1062947928685772826) (lf 8120639529) (lf 8120639529)) (node (lf 14967070931) (lf 8707863086577828479002) (lf 14967070931) (lf 14967070931)) (lf 3162395)) (node (node (lf 122606218076303) (lf 102265856147496) (lf 122606218076303) (lf 122606218076303)) (node (lf 12953575611) (lf 135805524770924) (lf 12953575611) (lf 12953575611)) (node (lf 134705543946405) (lf 107764756545596) (lf 134705543946405) (lf 134705543946405)) (lf 3244369))) (node (node (node (lf 7305658333200028598407) (lf 16644595832) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 97318121824421) (lf 9298059818845317169180) (lf 97318121824421) (lf 97318121824421)) (node (lf 13490495625) (lf 8191237151226128269324) (lf 13490495625) (lf 13490495625)) (lf 16712114389)) (node (node (lf 83418980732527781374738436) (lf 878307492130979886) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 434227) (lf 999897532694511624) (lf 434227) (lf 434227)) (node (lf 64327135043605) (lf 7231916391796985692180) (lf 64327135043605) (lf 64327135043605)) (lf 8658067577)) (node (node (lf 8043492070650799079562) (lf 1117015862219309152) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 105016045559963) (lf 936847139790258212) (lf 105016045559963) (lf 105016045559963)) (node (lf 140202833862871) (lf 8191237162221244547104) (lf 140202833862871) (lf 140202833862871)) (lf 3309861)) (node (node (lf 53330676293657) (lf 16644407416) (lf 53330676293657) (lf 53330676293657)) (node (lf 96718788228421268288241712) (lf 6493974564656153624584) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16711753897) (lf 999906878006476868) (lf 16711753897) (lf 16711753897)) (lf 3375457))))) (node (node (node (node (node (lf 155655) (lf 3391845) (lf 155655) (lf 155655)) (node (lf 106113677910173) (lf 123156980039726) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115557171377) (lf 8707583853505326350344) (lf 106115557171377) (lf 106115557171377)) (node (lf 136354878521512) (lf 936857582734803014) (lf 136354878521512) (lf 136354878521512))) (node (node (lf 9740061028098481635332) (lf 878287699444989976) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 101716705222821) (lf 9150548916650155622428) (lf 101716705222821) (lf 101716705222821)) (node (lf 745551) (lf 8707754992490189996044) (lf 745551) (lf 745551)) (lf 16443547861)) (node (node (lf 99516339658901) (lf 1135014320159031342) (lf 99516339658901) (lf 99516339658901)) (node (lf 1532083) (lf 1112496869495832588) (lf 1532083) (lf 1532083)) (node (lf 14295916741) (lf 107762072190996) (lf 14295916741) (lf 14295916741)) (lf 70926889394241)) (node (node (lf 18143888236565) (lf 1117018061242564708) (lf 18143888236565) (lf 18143888236565)) (node (lf 1126003273486450842) (lf 882803945067020336) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 9371954918371161194654) (lf 114359947362336) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3162411))) (node (node (node (lf 1335435) (lf 3424633) (lf 1335435) (lf 1335435)) (node (lf 811043) (lf 139650862661696) (lf 811043) (lf 811043)) (node (lf 1859779) (lf 8191246156226359771144) (lf 1859779) (lf 1859779)) (lf 843823)) (node (node (lf 1269899) (lf 878300893853155356) (lf 1269899) (lf 1269899)) (node (lf 97318390243469) (lf 9371954888128416448552) (lf 97318390243469) (lf 97318390243469)) (node (lf 8634058124478226382986) (lf 84671925010446) (lf 8634058124478226382986) (lf 8634058124478226382986)) (lf 2040053)) (node (node (lf 10268893331) (lf 963877535123947578) (lf 10268893331) (lf 10268893331)) (node (lf 9002857885867424759956) (lf 891811142040076302) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15101255893) (lf 8707583863400931000346) (lf 15101255893) (lf 15101255893)) (lf 3383707)) (node (node (lf 88521223348365) (lf 139648178307096) (lf 88521223348365) (lf 88521223348365)) (node (lf 139101174472891) (lf 936857582130823238) (lf 139101174472891) (lf 139101174472891)) (node (lf 13060754226330580041762) (lf 7674737337554715590692) (lf 13060754226330580041762) (lf 13060754226330580041762)) (lf 3359035))) (node (node (node (lf 4630814725) (lf 10604339230) (lf 4630814725) (lf 4630814725)) (node (lf 125906229436549) (lf 139653010145376) (lf 125906229436549) (lf 125906229436549)) (node (lf 127007083520135) (lf 7231790286609372577804) (lf 127007083520135) (lf 127007083520135)) (lf 2023669)) (node (node (lf 1216014783430770703) (lf 1134993976845107230) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 385063) (lf 1144052855360962684) (lf 385063) (lf 385063)) (node (lf 778319) (lf 107761669537806) (lf 778319) (lf 778319)) (lf 2072701)) (node (node (lf 88520954929301) (lf 1035935129564659776) (lf 88520954929301) (lf 88520954929301)) (node (lf 1368215) (lf 1062930883168067604) (lf 1368215) (lf 1368215)) (node (lf 16711753881) (lf 882790197950447642) (lf 16711753881) (lf 16711753881)) (lf 3293455)) (node (node (lf 86441664369572614550798358) (lf 11544018974) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 9298023808194401697948) (lf 114361222824016) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 15369789605) (lf 7674728336952530599984) (lf 15369789605) (lf 15369789605)) (lf 3211591))) (node (node (node (lf 1543626759) (lf 13422911560) (lf 1543626759) (lf 1543626759)) (node (lf 11745419399) (lf 810742501396086812) (lf 11745419399) (lf 11745419399)) (node (lf 14027399367) (lf 7231862344203410636812) (lf 14027399367) (lf 14027399367)) (lf 8121131109)) (node (node (lf 14161207443) (lf 107214867365946) (lf 14161207443) (lf 14161207443)) (node (lf 4362477609) (lf 806225706286743560) (lf 4362477609) (lf 4362477609)) (node (lf 123159329751244) (lf 84672327663636) (lf 123159329751244) (lf 123159329751244)) (lf 140204243140798)) (node (node (lf 32437539397651) (lf 1035944475614822484) (lf 32437539397651) (lf 32437539397651)) (node (lf 16711622837) (lf 1112496870838009888) (lf 16711622837) (lf 16711622837)) (node (lf 1126021967331868826) (lf 8707601881097975398432) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3326235)) (node (node (lf 8191210140627843104918) (lf 138549740404776) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12819325087) (lf 76974940848136) (lf 12819325087) (lf 12819325087)) (node (lf 15504007367) (lf 12617515068) (lf 15504007367) (lf 15504007367)) (lf 3473749)))) (node (node (node (node (lf 548899) (lf 3309933) (lf 548899) (lf 548899)) (node (lf 106113677893785) (lf 123157382692916) (lf 106113677893785) (lf 106113677893785)) (node (lf 869299194305118384) (lf 90169080578056) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1941613) (lf 8707863110767084290118) (lf 1941613) (lf 1941613))) (node (node (lf 9740205152083657170950) (lf 864774700667502616) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 12416524453) (lf 9298167905236374257692) (lf 12416524453) (lf 12416524453)) (node (lf 1794253) (lf 8707800028486463782924) (lf 1794253) (lf 1794253)) (lf 1040503)) (node (node (lf 117110136348821) (lf 878307492533633076) (lf 117110136348821) (lf 117110136348821)) (node (lf 33538930286613) (lf 1112503466565697548) (lf 33538930286613) (lf 33538930286613)) (node (lf 1761367) (lf 108861583835156) (lf 1761367) (lf 1761367)) (lf 8657838145)) (node (node (lf 33537051025429) (lf 1135033563021803622) (lf 33537051025429) (lf 33537051025429)) (node (lf 68723839311931) (lf 12617932860) (lf 68723839311931) (lf 68723839311931)) (node (lf 1843297) (lf 122056528871456) (lf 1843297) (lf 1843297)) (lf 3309867))) (node (node (node (lf 1597603) (lf 3187075) (lf 1597603) (lf 1597603)) (node (lf 1351717) (lf 136352864600136) (lf 1351717) (lf 1351717)) (node (lf 11953940559313576148996) (lf 8191291192222633558024) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 893009)) (node (node (lf 17985404941) (lf 954848892238331932) (lf 17985404941) (lf 17985404941)) (node (lf 130304007577741) (lf 900825490133680192) (lf 130304007577741) (lf 130304007577741)) (node (lf 15906480325) (lf 7674566188674247294990) (lf 15906480325) (lf 15906480325)) (lf 8523833403)) (node (node (lf 10671546503) (lf 1116999922454822970) (lf 10671546503) (lf 10671546503)) (node (lf 93696104730989123072213014) (lf 999897533097164814) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16711950551) (lf 90170288537626) (lf 16711950551) (lf 16711950551)) (lf 3260681)) (node (node (lf 6936696433977169445004) (lf 95667980976156) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 139100906021037) (lf 1062958375723958342) (lf 139100906021037) (lf 139100906021037)) (node (lf 1876069) (lf 114360215797796) (lf 1876069) (lf 1876069)) (lf 3178813))) (node (node (node (lf 13221568645) (lf 1409163) (lf 13221568645) (lf 13221568645)) (node (lf 8412526037914533249156) (lf 139654620758136) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8486430125394151096454) (lf 666609719254876172) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 2007219)) (node (node (lf 927828394254614662) (lf 810740301231980584) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 4228243471) (lf 9371954898024021098554) (lf 4228243471) (lf 4228243471)) (node (lf 14966989007) (lf 108861181181966) (lf 14966989007) (lf 14966989007)) (lf 139104664527037)) (node (node (lf 88520954912905) (lf 1135014321366990912) (lf 88520954912905) (lf 88520954912905)) (node (lf 4362543157) (lf 882790197346467866) (lf 4362543157) (lf 4362543157)) (node (lf 1794139) (lf 891797397205205018) (lf 1794139) (lf 1794139)) (lf 3178773)) (node (node (lf 122606352326811) (lf 117658348077086) (lf 122606352326811) (lf 122606352326811)) (node (lf 4362592315) (lf 14899634270) (lf 4362592315) (lf 4362592315)) (node (lf 15906676933) (lf 108863462883376) (lf 15906676933) (lf 15906676933)) (lf 3195211))) (node (node (node (lf 11208302727) (lf 14228676692) (lf 11208302727) (lf 11208302727)) (node (lf 1384489) (lf 7084360458003596869660) (lf 1384489) (lf 1384489)) (node (lf 13490512009) (lf 7305703363693911605260) (lf 13490512009) (lf 13490512009)) (lf 8389566549)) (node (node (lf 46730922074131) (lf 123158389948512) (lf 46730922074131) (lf 46730922074131)) (node (lf 106114751783081) (lf 806241099449761800) (lf 106114751783081) (lf 106114751783081)) (node (lf 6107603027) (lf 8191075026037589147668) (lf 6107603027) (lf 6107603027)) (lf 70927023841345)) (node (node (lf 10404368998033204142098) (lf 1144030862913814612) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 16711622809) (lf 16577200160) (lf 16711622809) (lf 16711622809)) (node (lf 53332690001951) (lf 8707655924293503942688) (lf 53332690001951) (lf 53332690001951)) (lf 3211553)) (node (node (lf 1318945) (lf 12483657786) (lf 1318945) (lf 1318945)) (node (lf 17114325151) (lf 5682263782215928414216) (lf 17114325151) (lf 17114325151)) (node (lf 15504023721) (lf 891820486949388356) (lf 15504023721) (lf 15504023721)) (lf 3424599)))) (node (node (node (node (lf 1204357) (lf 3359091) (lf 1204357) (lf 1204357)) (node (lf 864779649745649816) (lf 117660227125306) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 869298094524989600) (lf 7674638242969750470664) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 139104127393965) (lf 13959692368) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 756688309476966532) (lf 1143997877564981272) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 11879653513) (lf 9298275991627431346204) (lf 11879653513) (lf 11879653513)) (node (lf 1794255) (lf 9396289548) (lf 1794255) (lf 1794255)) (lf 2089207)) (node (node (lf 7822230218758660702340) (lf 1008913530995081268) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 93091568025198314593337364) (lf 16577036300) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12618104419007622332438) (lf 936830094944108564) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3252619)) (node (node (lf 33537319477261) (lf 1135043458626453624) (lf 33537319477261) (lf 33537319477261)) (node (lf 68723839311925) (lf 936856486645727300) (lf 68723839311925) (lf 68723839311925)) (node (lf 70925010214945) (lf 1062937481580478496) (lf 70925010214945) (lf 70925010214945)) (lf 3375413))) (node (node (node (lf 1409359877) (lf 3416479) (lf 1409359877) (lf 1409359877)) (node (lf 10773132748219717271556) (lf 138552693194836) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 7822338331541218279556) (lf 129751499767816) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 663601)) (node (node (lf 918820095354028164) (lf 1026927927893983260) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 130304812884109) (lf 1135017068803883080) (lf 130304812884109) (lf 130304812884109)) (node (lf 1695823) (lf 90169483231246) (lf 1695823) (lf 1695823)) (lf 16980599003)) (node (node (lf 13745439023113) (lf 954868683447631936) (lf 13745439023113) (lf 13745439023113)) (node (lf 1515671) (lf 806234503185203220) (lf 1515671) (lf 1515671)) (node (lf 15101239497) (lf 96767358402586) (lf 15101239497) (lf 15101239497)) (lf 3244301)) (node (node (lf 846763051944411276) (lf 116558702215196) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 106115557073053) (lf 16577593424) (lf 106115557073053) (lf 106115557073053)) (node (lf 64328745918533) (lf 122056797306916) (lf 64328745918533) (lf 64328745918533)) (lf 3522881))) (node (node (node (lf 11074183301) (lf 12080734260) (lf 11074183301) (lf 11074183301)) (node (lf 3154452519) (lf 9371954879332323426328) (lf 3154452519) (lf 3154452519)) (node (lf 44535120453701) (lf 84671790792716) (lf 44535120453701) (lf 44535120453701)) (lf 2056419)) (node (node (lf 1204243) (lf 954870334661230632) (lf 1204243) (lf 1204243)) (node (lf 104465417232550) (lf 9371954901322555981888) (lf 104465417232550) (lf 104465417232550)) (node (lf 14966972559) (lf 936826796409225230) (lf 14966972559) (lf 14966972559)) (lf 139105000063164)) (node (node (lf 12416393365) (lf 1008916280780783688) (lf 12416393365) (lf 12416393365)) (node (lf 4362543129) (lf 12013748250) (lf 4362543129) (lf 4362543129)) (node (lf 6107586587) (lf 122056126218266) (lf 6107586587) (lf 6107586587)) (lf 3375385)) (node (node (lf 122608365609119) (lf 139648580960286) (lf 122608365609119) (lf 122608365609119)) (node (lf 8523341883) (lf 1466496) (lf 8523341883) (lf 8523341883)) (node (lf 15369543845) (lf 129754184122416) (lf 15369543845) (lf 15369543845)) (lf 3342667))) (node (node (node (lf 13355835527) (lf 15302418532) (lf 13355835527) (lf 13355835527)) (node (lf 10920724719606218145828) (lf 9150422815860589019164) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 114912455598217) (lf 103363488743436) (lf 114912455598217) (lf 114912455598217)) (lf 7852433461)) (node (node (lf 46732801155093) (lf 139651064365182) (lf 46732801155093) (lf 46732801155093)) (node (lf 105564995961004) (lf 1112503466297262088) (lf 105564995961004) (lf 105564995961004)) (node (lf 14295916691) (lf 7674584206371291693076) (lf 14295916691) (lf 14295916691)) (lf 8658083937)) (node (node (lf 87421711769747) (lf 1135024766928781398) (lf 87421711769747) (lf 87421711769747)) (node (lf 4094124059) (lf 1112518861070893088) (lf 4094124059) (lf 4094124059)) (node (lf 69825364418639) (lf 7305793446681575456800) (lf 69825364418639) (lf 69825364418639)) (lf 3195173)) (node (node (lf 53328528793625) (lf 14362706006) (lf 53328528793625) (lf 53328528793625)) (node (lf 70922862567473) (lf 8191020976244990836744) (lf 70922862567473) (lf 70922862567473)) (node (lf 16711983305) (lf 122058944790596) (lf 16711983305) (lf 16711983305)) (lf 3211615)))) (node (node (node (node (lf 1204359) (lf 3539315) (lf 1204359) (lf 1204359)) (node (lf 1008911880453062808) (lf 109964048269376) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 811075) (lf 7674728314962298044424) (lf 811075) (lf 811075)) (node (lf 1135037413930401964) (lf 129757271130206) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 900812294652502150) (lf 878294296783290396) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 19998916654) (lf 954857689606422558) (lf 19998916654) (lf 19998916654)) (node (lf 1925315) (lf 5903624714399380570126) (lf 1925315) (lf 1925315)) (lf 1693423836756623476)) (node (node (lf 2080579607) (lf 1144013270727770164) (lf 2080579607) (lf 2080579607)) (node (lf 101716973625493) (lf 806229005224329230) (lf 101716973625493) (lf 101716973625493)) (node (lf 14430134423) (lf 8707863083279293595668) (lf 14430134423) (lf 14430134423)) (lf 3326211)) (node (node (lf 103914654638235) (lf 85772107743256) (lf 103914654638235) (lf 103914654638235)) (node (lf 11658900736126696767516) (lf 13154312260) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 123710025113761) (lf 103365099356196) (lf 123710025113761) (lf 123710025113761)) (lf 3359031))) (node (node (node (lf 2483134469) (lf 10201686040) (lf 2483134469) (lf 2483134469)) (node (lf 125906229436579) (lf 139652339056726) (lf 125906229436579) (lf 125906229436579)) (node (lf 1630279) (lf 1062924287440945160) (lf 1630279) (lf 1630279)) (lf 8657707057)) (node (node (lf 1171471) (lf 756691608145297438) (lf 1171471) (lf 1171471)) (node (lf 1433647) (lf 1144030865128407124) (lf 1433647) (lf 1433647)) (node (lf 5436465167) (lf 7674638246268285353998) (lf 5436465167) (lf 5436465167)) (lf 17114816699)) (node (node (lf 31338296188937) (lf 1008913531800387648) (lf 31338296188937) (lf 31338296188937)) (node (lf 1466519) (lf 936830091722645524) (lf 1466519) (lf 1466519)) (node (lf 16711852185) (lf 7674728324857902694426) (lf 16711852185) (lf 16711852185)) (lf 3162383)) (node (node (lf 52229017165851) (lf 136349911810076) (lf 52229017165851) (lf 52229017165851)) (node (lf 139100905971885) (lf 1062963873282097232) (lf 139100905971885) (lf 139100905971885)) (node (lf 13134604257418382426180) (lf 999889285820432420) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3227973))) (node (node (node (lf 1105927) (lf 12482797626) (lf 1105927) (lf 1105927)) (node (lf 11342766215) (lf 9150296715071022415900) (lf 11342766215) (lf 11342766215)) (node (lf 114912455614661) (lf 6936696424625011425292) (lf 114912455614661) (lf 114912455614661)) (lf 1859763)) (node (node (lf 82814444134824463330082835) (lf 1144006673658003496) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1450033) (lf 9371972933313251541088) (lf 1450033) (lf 1450033)) (node (lf 1513262256791076936) (lf 8707863079980758712334) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 115457138711704186634616894)) (node (node (lf 12416393353) (lf 1144024265844047944) (lf 12416393353) (lf 12416393353)) (node (lf 8120639513) (lf 738678303241830432) (lf 8120639513) (lf 8120639513)) (node (lf 16846151899) (lf 999883788262293530) (lf 16846151899) (lf 16846151899)) (lf 3195163)) (node (node (lf 122606218043535) (lf 105564391079976) (lf 122606218043535) (lf 122606218043535)) (node (lf 12953575599) (lf 5460866824533992112136) (lf 12953575599) (lf 12953575599)) (node (lf 9003074083391570215076) (lf 108864268189756) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3293521))) (node (node (node (lf 1122313) (lf 16912572540) (lf 1122313) (lf 1122313)) (node (lf 92919941079177) (lf 8265096193911231774748) (lf 92919941079177) (lf 92919941079177)) (node (lf 1712329) (lf 882782501369053196) (lf 1712329) (lf 1712329)) (lf 16712114357)) (node (node (lf 83418980840616371656237074) (lf 1008913530592428078) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 483379) (lf 1112511162878771208) (lf 483379) (lf 483379)) (node (lf 1531287650685304900) (lf 96766955749396) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 70926889590881)) (node (node (lf 8043618172539944263818) (lf 1117015865977405536) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 138001394393243) (lf 12013830180) (lf 138001394393243) (lf 138001394393243)) (node (lf 123710025162911) (lf 882793496485330976) (lf 123710025162911) (lf 123710025162911)) (lf 3326245)) (node (node (lf 10625612834976808796184) (lf 16912842876) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 96718788228421268019740704) (lf 7231844327605877866504) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 136354878750920) (lf 1062957272789778500) (lf 136354878750920) (lf 136354878750920)) (lf 3440993))))))
set_option maxRecDepth 524288 in
private def p25375 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x231e05380a503ca230c37a88c910ff1a5c75f479f9d061e7c74a485d8fca1402425c0a70146327c4258c4d031233a2425c0a7014a070c0df8c9c8f3f0f440128015115614ec08c830506d61a141da832508220f8c20986a70dae0aa437888f487a33a0c455853b10da1a9c4558e9510960d740aa85310a861a34334885d07a21c04764893a87a319a41ae868d12b625d44a684ed0dea1a8c7658823104a3b0c48287270e42231c3cf87eb0fca04940f983d10a06145c197845915d5217635388ab1d2a212c298885d10fe3b2e334835d0d1a25e4764c4ed1d8b1a8c28088251d7b20dc3f2485d915614ec0aa8015092600a42a184370a62126c00e844d07c63b0476180a7108e21740b28ebd17f53a0e4558e8310853afe35986e09d6704940e28e30995f32bc22b8cac9d073a9c29d8015092600a42a184370a62126c00e844d0146056c7598ebd031a31ec7418c829d7b029c6a08e831a953ace05380a317ce06345fd4ea781da3a9c05380a31d6521fe374887e97d3084c5f44eb38326061c62b4cef860a0ed41b08685064d2fa605380a317d122ae45586a719c31bc444149238de2257a47dc0a70146009400a8113022e0f040da48ab8d4e3aec75e88fb0b3a16043858eb919c2223c0f889231d6507c605380a3036207c44554923924624341df88e89247009400a830d02220f0c47448a592263b1445248fb8d661a5c73f86e5079a0fa41f783ed19c2248c47d870b111d248e38588d291f7047c1af88fb0d021b4430a870b11d123ee346870b124623ec4a082ff04ae199c75f4ce18e16230a64fc0a7014a327c67781c519c13b1e41e8822920b029412a8257120a0fb416e4eaf86ba1a34757481590fe1c044314785902a1e12762c0f51d293b0e05380a50b020792760c0a707130c1c35f838883e307c47534ebf865e1e7c39388230d453af635386fd10fd3aee43987090d4d3ae61f18be09d6f059467348279052209a75ac3ef0a3616125f0c69717c13ace01280150d661b543418685022d3ac634086d486570c141954ea3860e3a8a757c2790d463ab63c28815105507a62e3824c83cb07941a181e89d57029c05181b1117203e474a4ea989da1c8c3f485008edf1cd4418876e8f6f1a1436a47258e4a1eda74ac0a701463a52753c0a70146318c676818d1a493a961f184149d470f741c0414583ea0512750ce9d0281205e39388170c893a7e5f187569d3b1d6474cc8370f313a2635f86e497df1c9c3cf832e907f05041978e4b0ead1a9e42586a710f620fc5f74e818e1e1bdc4a84bef90c61be4441483f907e15145efc8830dee21ca41fce81014e028c41f88830dee1bac439887f0a721504433808517be084c5f4c3bb03692f7e436883f004a0054421811317be03d42ce820d17d2211a3adc34705b905161ad8279028a1e1440a875a8d4f2fbc35388730e063a24359887e9d130f8c742c6970dc5213e1dc884e9d0711644334e81803a00547404bef9d0a2fba5fbc68906512fbe00e80151d021a9c43d8bef07c6009400a86a90a7215042088bf7022620fc741886d17be210a5fbc0a70146009400a83b3022e06c25f7c59d041a084c43d8025002a14e42a08113107e219c43688471086021407a8be9814e02945f48bf7038a2fba742c54510f52656242815b01391a9e74e8e891d323a144ca86a705f6218c3828e9e9d2f1a5c74b4e9f9d3621fa4cac3ed0d2e25243828be113293a2674c82f91d3a3a1643d849b092600a400e80150a8a14e42978e850a82218c21b844d10ce0b9c7448c17182a115c6094e9d90c61c3c4394e9b8d661b4415686d492fb2524387897c9d33126c2498e929d2f0fb43734bdf81ea2f7a74acce718962fc60c48cec97bf029c0518bef17e206245ef4e9388fe1392748c3070d2e1afc3304e8f86761982746c30506490ca618283289d0b007400a8e849d171acc3684e89810a20fa743c15501393a16242809a9d0702144334e81890a02725f1c83d0fd52f8635986e285b72f945f0845717c50b6616c834105b51d4e114826c8db320443a94323860a0c8a36bc6d90c921b5a1c3c3070d720e1a20bc3070701104e20b8333082539fe1f186e49cfb069c73c4e7b821239e60518051016d39de290844c9ceb028c15a84b300a602e2406c80d0f7f20843df4e738682103a28cc6930a3138b602a8e2c889f108c2274e718146015425880b89cdf0a9c05c40d1814a034271bc0a31c6d39b641787868e2f02b439b87170f7e10ba735c361082139a620d85bb085d399e20d85bb008e10ba3c7c6810cc11c7638e878e9ccb011c20d842f04761f043bec7f90ef9398e26882dc8f1320c43c44e61858a031272fce3d0ee939760628e399c721e2272dc4d109c93966023827308b2395e032808a9cab0b0c14e4e5380420064728c2970135393e41b88188f8b20bc3e24e4d865e1e5c725c83d0f3d39261ef82dc9c8f0a2404d4e458f0e20bc3994e4380d20312720c291013538be1f786b31c5d38fe3998e3d905e1cfa0a4c14906991d76417875c9c771d7c71cc8310e8138de25680b89c6b1cdc3bcc8210ef113ae26880d089d313a424584ea9c6719bc3654e3189da1452717c6970b021b92130c69904c20d321c2c3e90d7e0e12716c4b1087138ae34b8e2984d217aa713c295050a0d32712c34f071a0ff234fc68d0d3d) (q (ReplayFast.packedGroup 6 0xc7c08b45139cda202a243c4870a251ec640887b08e7b1ed439e477190221dc244bc421096201542eb84389127029403580ce911f038c2b0817c911700d4056487b806a022a438c4930916033a3b1c8110ec52176246849310af0c2c184803090970ddc4f747958ff21e520fcc04103f1211e01e8193015520f60e881d30699203e3fc880e8b17016c21d45878b16125c2c346e5893212842c243a98d2e0fa474443818d2e1b92192c30707520c9c192838100ae08f407180309077013c23d843a900b0c140838365064d1e6618387988e7f1cfc41787288faf1f5c24447eb86ae1f6a3dec0410f4f02b43cfc4df0f3b1cf43da87e08f330f9c1c0472d86da0f8c207472788fe138a391c0ad0e6e022c390c8210e591b8e763883a8d4f3724352c45d183117d6298858c86f70bfc0b2837a8b870bfc1bd457d907a20ea29bc555038a05ba289c0db02dd0e460f980ac86af20c43de434f8e6602aa18bc16f0eba1cca0fcc0ab085a07ce39e87b50f8500a671f80c2804f20f43d340258d1a1a9200ac6a7004e005429c8eb903f100560f9802706d21a9c5f48025002a00a434b86b307c639fc2ce8411076a04642818842805307cc01485f903f3338443d41f18b1a168a014c1f3004e0da43538be9092600a40128015087a07c437888bd12de262c0fc8543042a248c215831702320c1434283b5064a0a2c2094317814e028c677879f042333ac623818919c507e64b78669117a1a340538025002a044c44b8cef06be03d448f86a305fa20943908799062e0e2c1c88387126107c65f484a309360294012801506ae06ec108834f03e2044c67785130a5e16342be853703f225ba2becbe903f222f229bc0a70afa212c2d085c30a6e18cc6724537838a14da2e1c6331a2515f607a80f9111514de0528ca28a2707e44cc42118052124c00a843d17d2029c05280250be617d44b489871172256421585130226224c10880f51a12338c0e28ca08a2726640dd84a30936029c0518531042a25cc2c685791a8631f40c48d7c86af029c05283570be6231410683e103ca078c094821086af02940f881f91212189c4c8434f8a8a150c2ff41f98c4a18a448041f185de0b62013c1f90d4e07cc01388c31c5e254437889490be618944a2402783f21a9c0f984a50946126c2498029004e009400e8015037607c44a485fd0be614e429785f9126a113421b8945126e24ec3938941088225442c6842b0af237b20f8c1f90d4e1bc44a886b306ae07c42ce887e83e314ec44786830da21b542528493004a00540f88513069e18741df81108a27185447443578d661a5c25284a3092600a4012893706ae24ec27c812510fe15a44238355121a1a1436a86d1077e187418284ff8b8619821abc57d10fd07e635381f30e1607e43714211814e028c2ce88fb04210d3e2528493014e028c0da86d1078618720fcc6b303f21a042fc86d10c2a23c2108c503069d07e635980a7014607e42a085370a8625a4449887f0b3a1fac47d81b10d0a3aac45241f9894a128c24d8029004e009400e87270be625640fc8e7710fd07e6289892d05fe261c35981f90c9a198c341868512d22464215838d04221a5c2be86e506861492108c96912e6152c27682110f3a1c8c3f484fe869f06c445c4211869e029c051831711e203e445c8211078606d20fcc9870d66129424988050a76149c44986d50da225cc1ab8121071618741df83c3123222e433a81f901e6213e75083d0900b1acc43f87eb894a124c01280150b3a1b54368861d077e0f0c08c850311711c9e35985ff0cf214e429784f910ad1b8e37c870b0d4e07cc4cc85fd0be6151429c852f0bf2257c4c8889712de25e44c586910b4a19cc2768441024210ac28b87eb0c5a1c9c40285be8d4f1a9c42e81f30d4e21c434a86790be600a425280270bf216b437146a7909e1a9a44ec15b0131220e290858490db054c08846e38d661b8c74786b30946126c43f8eb50dc5218e32c86d48d4f07cc25284a30052009c01288630d4e2f7c33c86b310ae13e428d887e8d4f21ec0f9887106d21a9c1f1840f05e221b2438c97d0e161c2449e486d91e21c2447648638d061b543598bde90bb3a0449e86f91305215e34b85f30bf216b4330833b0dc5211e34686691c621a8c76387ea902b0eec20847e584ee0cbc72587808f3f247c07c896e8d4f21cc379888283e707cc75d45039d4e3a520f9c8ab0d4e029c05181f30422140c0d8451387d23b02281c2110a7603b408385030cd219ac48945038a06215c17e868d014e028c35188250e421e6418b838b0369140e1ae8355119d0f4617e831683e71a9c455853b03e622bc3348531116613b4741889d06ba1a3476242db8e4221720f9c8ab0d4e07cc2ce8215102a218c37a887f110507ce74188ab0a62150c29d86a707a21e7c16d81f30926126c27241f383e621c400a8493005210dc4368867024a1a3405380a50cd213b428087e30e4e1fac28b8caf1d66348422b8d2283e707cc43142db91561a9c29d85430a623a540aa8015092600a421b88c70b36140c42385810a260b6c49d86f512f1144e4b786f5126d140e45f88d30b021bd446f42db8ad2126c00e8029089a211c2c082db12be1bd449a42db86ba13b4334868d014e028c3518823104a1c9c39087eb0fca144c281845908ae0b6c5fc81891805) (ReplayFast.packedGroup 6 0x3bf6344832a9df7036c0c685369df3092412685d9064d1f363e680ac9def1e2464fc223193d3bd63d187f69de709bc0454975895e25d239fccaf0e7e021a778c02b049925d62ed8904823725d419341158236005c08a4eef9116244c43d4eed83960352775c5630cc13ba60e58ca09dcf0f943dc4ee39dc602aa772c9130155396672c891311153b8e39b87210111207e44587331c7a23ea3e6c81f0e650a0e02787cc812f0a0c04b482f8e761ccc38e8e3d105d3b8601f82230162391472a4edf8b9e2baa76ec711069d3b6e2e78ed988f2261a76bc2af1ce13b56231843889ff173427f4ed387da3a12768c46d100d3b3e2aa87d691f7132c47d4ecd89163b2e24c861c9d9301642e78ec29d8f391414e4ec5819e01cc1a64ec38a1610f2760c479087132be2658cae9d7f1d8c2444ebb8aaa1f5c3b3816e9d073a0c75ac60d0c16056628385090cc105260ac81489d671f0c755c73d01553a9e22a889c9d43148c0994e958ba21872747c04f0a163892744c6830da93a0e25785cf0c393a0602982a7016939fe14880969cef16ec11186130a260a7227bc4f701d51f36232807101311dfe2dd80db0836088c24487d70f9a1d8c3bf87bf02de08ec07c84309cdf04b409780309c9f38f40614e4b8e82030a721c0c91c6338e414e4e2d84460a72714c65d0bbd389623d84369a8701c40184d238a42112a684c2c11a121d040624d098f120b043d1800f053933ae111871f0fad33a63eb87910e3e0a7402f82bf0199338e14e87910fad33862588055016d32be0308e609943066c5fc4c9f85960a7264ec2d3070531f611480308bbb016421e45cb8b9617743304c4d809a0a2404b4c4786e60a825fcc0e302f92fc601a80aa92df155418b415180c2030a0a3c14702a20d3247dc06105960312452c061018920de26a807701a90fa635f83e9070520d60e28537000e030a149c46d089d0a0e1418293069920c626a8077019d20be062882180120a7240fce3d103b0b045ef47e5806a1f9238bc0410e2d0c5e01e83169037106c4b74819831a2fc2403c4d31ced200e0518e6e885b106c2164431883610c2217c41b085d1456349851490031a4c71846a18d1a1a82351c68d0d45145e34985168dbf1a3c36f4445883a111218ac2fd06290c6617e83188887107422147f9879e38923dcc30711491ed626b88fa81bf1ee406f471f8f6a1c7a3c8c7b50f211dfe3da877e8ecf1ed43b347498f6a1d223d1c8310f451c4e41887128eef20c43bb455b9002156a3f8c8010fe11fa640087e88feb20dc40c4719906e1c623f9c83710691f5641b88068f5320dc3d445a78ff2169a3d9c7f90f651c5641087148f9320843e4474d905e1d32388c82f0e211f4e41787f48c8b207c32247d1903a19123e7c81b0c89169e40185a68ab71fcc2ad44898fa612223e6c7d109111e8e3e784888f431f54244474d8f9a1222197c7a3065d1d2e3d0832e81bf1d3406f47198e96037a008c71900211c4e38980108e3f1c7c008471b8e36004238ac71500211c46388801097d3067405b848f02f92f7e2628e4295d7013c21c483b884220ea2c5c4210b15266634b8e7e82ff029c0bf417b814e05ea0c0c0a70301060e053818288a7108c229444b8846112a066c0a50199035605280d48dc31a5c370417d814e05f227cc42509f102ee05180ba817b028c05e40b5814602d221bc421086d1b9e34b86e681d70c2c0754327860a0c9a4c8c6991c5117ae34c85ea88a3108c228444d884611322d6c4270b5910d62108434887b108421e443b884210ea21cc421087108b6184822c819f029406744eb814a13aa05cc0a3017102de05180b68a4b1a6c292498b89a2224a4c3c4211c590c5e0c680db062e02c24c1c7350e81220e269888292fb0b443a9497985a20d32409c7f91025174e2e285d30cc108c611880fa8e6b20c439a4959890a25624bac057049925ce034841d0e561d043e380890116030c062844302420f6412b87e492df01042dd87168e6b1cd4056495f80da257a4b4c26f0bc2180a4afc06f06991f9643d808906b61f92398c7b50e61256e28781350a9125660ad80a1852e027e04f801301412546032887a929b0cbc3228e4f0f41094e147834c8497094c00c824a929307641a648b3898622ca4a2c4850131250614f871d0ec91e9619787b90f4924f670a863b1c2d1d7e418875e927700ac08b493786d2103249ac8270d3d24c630486070b5217aa496c6790da5248e21084a9086d23ee052856103ba23ea48fcc77123335cc0c48d3a92271cac486c8310e6924265c78b9106992416210805b08712406651818f194d223e053888e870b0c1c1c248fb82fa007c06748f58d7a0e02463c48309d11e1e463878691e30f8447881ea91c7238c0cb818b18ad238e63181911a49232e46588eb05c2238a478c337081923b63648d9291d3175c12748199032191246fc17300160a82469c02104991db6400876c812306ec069408f8122000404748cf88fe13a23a8c8210ea1232606d81728fff209c3ff48c7905e1eea414c7ff0fdf20a43f748c584ba0b5a1c1c3070705230e03580d0917f01ac024809a8ee71ed43b940d3814a034a45ec421009e11ec21c48b9849e0c7c1a648b3897a131c70148af81b603ea455c02d094d229635c83829023109c33047af873e1e1c41787ae9017))) (q (ReplayFast.packedGroup 6 0x6ac15580b4a0ab0d8c1915053835602d2828c321049117662ec85c90cc13e9625c8fa49f43123c7d0504f809e10ea3d2c2ff07aa1e92455c0a70aca0dfc4554149898a0522826c4ab09c9256e39b87210e661f1403284c30112256c221504b86ee12243d087630e3a237a824c4b3056e02ea81ec4ad1005406e2cd901a9f83120402484cd1f8240f2712c04909623892823c1970161411601d845d08593fbe020842c82931f1471e80690292030c2878feea087119c271504180ca111281fc5d10c3540f6256846b09c540ee0ea8830900f108c2308806a07301dc81bc423100d40d6203828705f5241623189049f770d4c7dd4801824a2002282c66f0a093c9603c8f24a06712c421b437986f22532818c45d00c212fc39987371c7a1c8406280c301163ffc08f83d904ae40be1ad883e887b015421e4f939f260222816c06508b20222815c4c3088524ee02b893b04a140a613b8ead9d5a1a8a813c3e120413e9e13b8fa706311e7e3cf80aaa04b01dc26a844ca04704943f6502186d61042455c8ab0301407e22e84dea03b004c798501b899e138a80cc057022e405e015824ea02b164c7e45013898a0522808c4bf09bd403e0e28150a01b26d44db842b137929065158a3508562902805c6690d41402634186d0a00f16041f786e6a00b27e426e89f28b97172c801c05b087940060308e4f01150a4e03b8292825704a40f641278256049c0184fff88ba00ec0444ffd897e03127fdcb2300c22bb241ac75d1c7a132441a41f3808207ca7fcc12d00611ff62be87fc9fef01a426280c894db18445364f6d8cd63db21c8c041072210b27fac06101153fce02b81108e2f106c38b4ff1831e3782070c057022a044c18280e0805301840144fef837616127f6c04901313fae294844c9fd301a42224fe787d60b5a7f2c4ad016d121e0c384869fc712b42724fe18132026c12e8f4c9e8307747a08023019d3f7e0248f5e9fbb13442714fdb8dba15ea7ecc40905ed05260348442812f052404b4fd783ae08727eac06508853f4e02080aa9fa309bc43d47cf8f0a1f3a7afc4b31ebd188e237809d0a6a113230dc61b0922188a757c0851d5d3f3e2b0817e84c700c442b826306993f3635a86b7094d3cd602c84611e693f2e009802104a13f2622b84de9f8f19ac3514fc584260ecc2084fc380ee13540684fc180e2113429880989f7f0fb45f04fbd878220127ddc0f702813ee635983809f6f12ac2704f8b838a15547c580c29f6b00fc0564fb3854e02f27d8c3ef0701200e02988029f5f1264372858307de3a12414c4f30ad6166441485149f5b1c4c7d5c2231f53089c1128f9e862b0d4411a831504ee3e9e3c2879a87cf0f9c5fc4f9f84ee3e7c2e04fa580ca202c01d841b0e561f1c3ed80890886137c09c859303f602ac0fc87370fda1efc339842e9f47075410e4fa1894218727cfc7d50f053c5601b8f149f273e4c26f415d82ba052c1a64e4f9c9e1ca27cec6950c013c06311861d0d6a3c027cdc28b05520bea76ec2231db93e6638a87369f2f135c0ea80ce9e83135c7a04f958e921f82725c0db1c953e4e39887e08e331c643a54f9180ca202e01a880a8473088c11c4f8f8f921f723cec79d01593aee06d8eba9cd313240e180c68f0f011c3c38e689f1b15840f54f8b8e921f5a447c1dd111d3dde3448f7681c303841a64f639ec604627c4cebf02e525160aa89449f0f09bc17a4f8589861e8a7c1c97903bf077c0674f3380a212c47994f818abe129a7bfc0470b7610c27bec069098a030a7bdc52308993de6242809e9eef09147464edf88fa3b7a799c4791e653d5e2858f569eeb0b140634f1b83023c6c0be4f7380e2108c23788069ee3132c7304f6f9c7a3daa7b6c3550d413dae1658bde9ed31e1c2174f6784461c4a07ec0fd000e02227b2c0771da3108c7684f6389f610b27b0c0db1dc90f9e1f381809ebf0abc05c4f5d8596390a7a0c1dd0ac2033c06984a7003e0b4c7a081829eb7327c71c8bde890f00dc0308f150e561ca43af8e3d090d3d660de81509eaf118421b4f5581e208ea725c41d00d206f43898e4a9ea71d8c0084f5184ca16ac1164f4f84de08da7a6c15f029a0d324bcc0cf12f203427a5c365064d3d261f2838283c3077c0f0834c92f30fac4bc4f47809a01ac7234f4581c606027a1c4a703023d0636083828b8b10dc21c85c502b13cfe1a686a90c113cf611f80309e77175c2c54ee5837e15540b7423184621c42405c1931dca3c520abc1571015252602d848f0aca158c2e5843c8ab3076c4a445578aae15643f4c5010fd21f423f6c4ed0a2a140475e87ec9d1f12bc7474f398cfe1aa47464f3780b23cd62578f338a1610da798c021049d3cbe111823a9e5b0a8472280ae9e5738e40634f299e463c9e10087710e893a1e0258e869e4b01ec1a64f2389923c8a243c1bd090e030a791c1c30185146e28d84f89e4301a426281bd03123c7e0618e3f01553c7616580c69e370f9c3dc4f1980c202220f9c1f301553c5e02080ac9e2b04ec0444f138b9e261a788c049016d1c6e38e871a9e1f12cc15a805301793c3625982af01753c2e36c87388f9b01043e64edf895e3b7a73fc04d1cfd3c2626481c5018d3c1e088868b02253c161ef840e9127075426b88929e0702b40f9c1f3085d3c0630586609dff0444089868b1d19) (q (ReplayFast.packedGroup 6 0x414a8c9c5911871464634d86970b0d463e1118ce29fcf13547f3518d87be0b5a49ed171127922be0c5813b062222ba49ec93d1ba12036217880d0c2515d62ba874ca31700ac7f9518989861d328c3c3e30dcd1f4635486008ab7156c3e851858dba06fc2aa857aa26f062c1bb9136a307063c464518184460c4411b517f845616b280cc4fb203145f62368e0aa2f718f461b5179823200ac128517781de1c428bac1a11e8945ce3178c9485271354149494580d625123c3c7871c5945c6317916aa2df15547c44941928205b28b6c3050612093a8b5c6371bad22fe24288bea2d306b405a5167890a18228b2c2bf1c59458e2428e86a2c3068c0c0445389aa114a894c4d703ba44a40c1515f88b230b2129c28104a5457607281829d7f155475f8f608e971ea43a5515b8aaa35427f3c077089e17a47f3511f8ac2447a7f3c8311fce3f0a8acc1970405455e1fc8202a2ab0b4c06983e105ed206640c9155032634928aac81919cd3cf61238f3c9de7092c67782fa9de3005c778491980be3bcc46948e38152238c48c5153832e361a55cc1b9223e06d20efc07303bd2aa655c8629155145467168daea29f065c8a2514d88120f2a8a5c48f0942187a8a4c07512f1451e03b883103a225e2229c6990d3601dc229505f855217441458f9d04960c1482f488f830a065c0c989191bc6223c68151459ae6066467650ff808206441bb90ff0161074e16981d30199417e766905f05a20b4c762914388160a5417d505f81a2034c17a807320bd45063198d68981318cc604513f8d32114a885c48b221544f62618fd48fd71fac85c513b8aaa1d3249dc3211276092c09a826f011d44e609d8f15000e03ea890c287224144de2aa81bf02e13946035804b1ca144d61858307030144ce2c985971c4144c606781d912f144be304912d89d2151404f512b89ae077406747b181621ec41ce5129803e033a893c71b05353bae2b28eeaa24b135c0ea80d2a247006c0178248a2430c6c125511f81c6060a88ec3dd0f71446e3448e8c9d8b20f476251198d3604c41a64f9d8d323e7288bc1d91c4d44561b09082a227101c17d511189a2120c82650ef808243bc180510f8642092a76ec03f1db93e2e2648f8a9c97131472545c588f217121e4c87f07913cae1658f2aa12b120c72842fd806e0bf2823c6fd21293f1601a90469d2b0d847e245a785523a5220fc41f0b4d037e18180dea1cf120c72950cb8966439a857c4a921953fa61f090ae8d5f13147f443d787ae1aba886c4ad01753f1e1aa8fc68a37157428d4f5780b23d5a848c3b5212140ce02a9032887b12c421e4fbd8d0a3ef2885c4990c3d44265278a270e022942883c40905f5441638887290115046e08d824aa207132c452510180e211ac72347eb8fd610ba87fd0590e7543f623490f4a1630b2c85846238c06182431185ea86030bfc18082a0a1f70f7c81050f9a1de327a87bc4cf0b3e435a7a7c77d1e9d43d6266904ca1e70a4404f40a182aa02824a2c04b12893e66181830100823e647e9508d809a4232828c05720a13cee2858f3a80231b6400850f18962200a17ec30305fa04ec07d4aeb88ca2baa877c71d212d43b60328ffea1d712e422d9040a1d3067c1be81cd02f5073e0e78561033e05f2873c2b7017131360a78c4c9c8f013472350e58bd6180a871c4bf1c7a3c7244ec06b11394386027847d1ca1437e0208734a1bb05f424b80cea1b71de43c550d988fe413286bc4ab09cd43560818030a1a7389c17d50b9897642e2868c0611e451b2e40b88330d9520462128810a19f06ec0674f61830e3d82866c479112d432e266845f09c93e1e15f8f86993b15940698c9d21513b0e02c8ec2a1931f1430190c78bc24102862c055095e11d486050c38b423eda860c5cf087142fe2578461217b173c21a50bb809e119421b50b98b26137a85bc5210a9142d602880bca167133c273506b8b4213a2794c1c31e51262e267906a8ff701ac4c587fb20b942c60e18f2aa15f082c81050ad875e3b9a855c4b301793e261bb8f88a153038c0bd4c7d884601ec63e43c98dce0ea41f183c8a14f1ab436550a5831a3252851c0a70146247e471891e900315bc40050a18d1604347a5507b820e41ea1afc35f2015427e1ae8024a13b0fac16e4935926a20e284dc8270d4142665f18832a12f1cec05647978a7e0442013c0270f2d425633286a0a12719c41e8509186c2423e3428e8c835f041c0d7508d85120932845c6791d3500a625f802917e14226736829ea10f1a8436587f38fe62092795c4cb1e56327a71ace3504751abe35786dea10b0d8c34482430651420e1f08410a1030d9c19347b18f621ce283fc223046d41f61658e76a0f7029c05181b697d321d4439803090e3072c0ce8be9016e007c4384fe188ce13a23fdc3eb1fc11d263a487fa9fef071429b8e3b1fed41e61db8412a0ef088c72a47538bd21d4a83ac077006141ce0d08e78a01f1324807506f80a641ba838c4ad1cf941be15880bca0db1684271506b8b3e138a834c3650645348e2698d22a0cf01c404d4f6f9ede1f62832c4d512f140be452825700c2030c01a8089023e0f6481741c1893e00c2033c0670382030a831c155013d393e727808891a7004c469506189864102821c4cd2085417e0e98e26a0bb01ac275505b8eca416638e82a0a0af) (ReplayFast.packedGroup 6 0x2b439d87330e3a38f442e847f01820b2c50240c1857e0a7c14e8373001203040dd91c5157226d242ec197183920861d98a6c9027475c3a98c048feb01d417c83e108d115fe2688e9286df0a2c02b916d1f3a01042bf834d01c60c7c8d289910c020dbc80c8eab1fe515fe8eb80410152015c887885d11c606d41a680b1063e1cdc12787bf00563d8a234c05722da008403988b882af1344234841f106204c4274857f0a4e3f0c16981e700ee114c21180a500ae038c0ab82628fd3101c17c47cf9c4e3cfa3c1c469099a139217ec47f05f91d4e187871700c60a2c3c187cf054a1d4a3e7c5af1de618444ff478380c60c3c38b85af008202b439b8721072213ec0b687538c1e11fc36b868f8c2228c2315c08902421fb22d8c62d19b90c3e38b881b00c6475c30780a9061e16c423f89f3057a184451883c3136a16de0c98cf88b63475c18787171036183c054847f13e6471415e861114620f0c1d789b503123d14697430f9036359217ec59b09d108962cd90b683ef163c27441e1860a467a0b6c2a51275023e056890d0fb61ccc71e84bf179205440fb901080c718bc6168041178a363438b80ad0e6e1c848c5862f02da0a2c0f08225106e1d4439d871d0e6616c42db839110360b7c20d88b30e9a13bc18781930276202c17e9139011e0024032806306a20a845d382770d621f3a187c39108360104056873311661d3427787370ea21c8439d871d0e2e16c42db85af10360c043158553061e2d043f4430f8f8a0b7c8878de11c024184348830e8c570104701806523dd089602087170b6e16bc1c8881b0836089415f80ad0e761c74410880a844b0afc05687370e421cec38e88130e660b7c180829d053e0024112887b011204fc09c82770f063af43158d13098e1d342a885008c570afc16f910f1bc20dd441887e511661a3c348862a83c32f143178d8d231605b426b80d30c5e2f146c6918b03c2378415f8569008202b439b87210e761c7439987170b6e0e4440d82df06020a7414f8009044a0dd4405808902721f948c48f65174d078615f85690516010405687370ea21c8439d871d0e661c5c2db85af07220a94887824b053a0c3400491e5011204e47b291891a1905b61458041015a1c5c2d781e10ea637840dd8041015a1ce43b887370ea21c8439d871d0e660e4438b85b10b6e206c16f841b02da076c0ec83011e5a1f1427d881b05be010420d87f5176a0c3a3fac0a517722eec689805701c6055c1a6807512fa31f42f090611c051d4e14587370ea21c8402082a5221e092c18691e50c5a345a0b6c197015a1cdc3a887210e661d7439d871d060205b45aa830f1aa5078602087170b5e0e4405687330eba1cdc390875103ba15a40dd873b0e3a16c42db841b23e247b40ee856905160a9488781e11232092c7da8753061a44e459f8b4119ca1fd468651f180821c5c2d78391015a1ccc3ae87370e421d4414581dd0ad206ec39d871d0b6e0b440f091ed9bc2065c8f68065101647be0448139231147b60b68f651a9107862b482a5221e44841258fb5060a0c340f091391685462e317918aa3131f143f6913c8feb01948c4880b0aad0c3e0cb84c70e9a154c2a887f5102e1e0c3f185010276202c89c808f00c60c3c13b51eb8f8a1cca8f4c2010ede02aa6c6c62f23ae18b46c651e7a336443a796c193027644e479681fea3cb064c89c416d86ee0a84005816c986701048e04bc58c5e4744020881b05be18b45e24c2b9856381c22c8c329857115c22e8c2aa3c716ec71690db047147860e58182a3bf067c10b51dd8c5e36d28edc7c51fa947660c88d50a3af41ac8eac62d0c5e385a8c8c467089d338e2aa8ce2a2430a948904fa3a24a0b4c2ce81d523223e5c03a84d71f4540a61ae90289f470574762840b1f45474e2dd880ca3a318b466b51cf92b22faa8e6c62d1c2d18162ef8604a0cf0a2c026906688a301c422851cb839a0fc2727c0611c9d41461909050a3930eac0c051c78056006408c51c5892e123c272518b903636ba828d18b20a141ae23f906aa36f18bc66941ed87d607b278cccc30332328a5e4c88b12263c625e2cc33178a2f248db888aa21f0a9488751bb881246ea8e1c5af1e053aae3e181851d5546de26580610e661cdc71e8721018603148db80889e5b066407b838d0112002479651c1899646fe165882e9dd73bac0c151bd897e20be41780aca0cf11c483351bb854a0bea340c5a90d0218222eac5d50d0a092a2d4c6090c0e16a42ef51b9837608628dbc11f07b20b343f251b586ee0644844d089069d46ce24a848d09cd107e03b844c844f089c20f51b188a62eaa8d7c18d01554066020842f1fde16bc80c51ad831a465c1a74d8b9b1616ec6b151ab86ee42228d4c3dd074e1ee23acc4ed02420b6e0a082db0eb1469e3548370a2ef11644a8513ba2ee02220abc05702ad3aa6260913a9013169433985c18b823aa440445598ab220da8d2c427045600c27dac1930312344c0ee8ce48aa7154c3a647fd9f6a1cec38e90768dbf1b7c3fe8598a3471174612455b81ba036c2ad51a18b2e38328cfc3610699437e86f87daa33b08a411585eaa33716bc38b5199890a39060268e408a9b1aa42a650dd8b261ef2158c053056121c686e8870a32f131c89d51958a6a087286ec013002e072c0ce90dca0a70c7c08a42b18562)))) (q (q (ReplayFast.packedGroup 6 0x19cc0328951227602241118aae822b43bc01382df11722d2c02080ad0e6e1efc217839108362d1c08a4081846e001c04080fa969718cc61c4b478ce602b439b8721168e1cca5a0c28b0ba23bcc81f47ed866a1fb24bec24b1de23e848e4482196820a5c41080271c2a019c5a0897d16aa2d2c0138d91108e1ccc4868e3d0f8a1f6c85c88e31c3e3dcc7054b5592b22d060138c3700ce2d044be8061004e2d2c4058d909697009c68d4b41a0d6019c4be80270082106c16f80ad07221ccc39b87210f7e10bc3398b41186234545a3cbc900c23fd41ad8b46968307bc01382df186e010405683910e6e1efc21786730e421ccc20d8bc900c23fd41ad8b41168f3eac89d4b41968e2d2c8184aaf827a3ea2554c2ad0c39231e2d088c69277264430040679866019a3f6c33305b90456020808f0229190633c86d4865b038c0cd818082db464c61a41158722010405687370f7e10bc339872117923fd408a835b065a190416d406780ce1fb40b6483f852e0ab488347ed808202b41c8873709f61efc21785af0fda0a5c025848502aa458c304801f0042045c79c82a921191fb61c884fb008202b439b87bf085e16bc14b82ad0c36012c0aa9163003e045c1e081128fcf088c87f462b855a186c3678f0082db019c315906b17d6010405687370f7e10bc39c87710e421cec38e839109f616bc23f8759015232c466e816d19b2330c2ca819707f245640dd89b50fce0aa465b8223238a311c55c47e79f42186c557911d15711d6623f84cf0b363eda0b6c47f055a05b4766861b196e3edc716859b057e21fc554462b81da1f9c3158cd30722010405687370f7e10bc339890d0e421ccc3e28beb199e3e943ac462b99a60e4402080ad0e6e1efc2178673121a1f6c39080ed17d632c423690b90fda40dc290805f0c5628a23f3ccd30fce07bc1c88041015a1cdc3df842f0ce61c8439987c501da1d665f58ccf097225448768fd506b61d623f3ccd317d60e4427d815308da1f9c02080ad121a1f6c3f6ccd90976407c2c88cdc8fcf167485b406782ae019a280c041015a0b3c39944f1852e1a3a167ce3d0f8a238a112c3dd05f1019e033897d044a009c16f804117920e4420d888b0e66018411787370e423fd43df842f06b619cc7d4871109e21cec38e80ed0a020d6c7d487e70f0a09dc12b829c822b222c020808f2061019e4be8067022a08960138c36822b03b401380411792222c03081350e661cdc1c88e3d0f8a1c843df84fb1fea10bc13785af20d60454791847f0c0617843578e1f044a382a08acb7106b601846b38b75099609c406280c3023e0f6441f406792fa03b40138041022a0b3c6188c07015a12fc3de87330e6e0e442c98e3d0f8a1efc61d8067085e19cc3f69013185211b42908a28859f03b4013804108362f2444580610e661cdc1c88e3d0e421efc7fa842f06b619cc49d808f027236cc13882330e22440c2788bbd178214043f182cf17dd24ee5b88d8b16ea40c208ac027186e03b401380410836222c03081151f3238540f78bd320610456020888b17920e4427d890d0fb61ccc71e813500c2009c0c281151682102470a84bf202224ec0614b4180821cdc3df842f0b5e1c847fa826f0e661f1479c86010c121784357917c967f13247274ab78312356253ec5971c4529b62e8910e92fb009c66d495f8b2e30e249dc58f237124660308ff5097e3e1c06248b98c66337242ec4cb0aaa07147ed430f85120c3a013c063052e009c410c48309d2027c2a2919b0c11009e031802708d218bc61991d090371214301406fa12a1fd404f806f047315144984157852e01b62429062804f01040ab806d1cce16ec3e1873d0162064c0c48197004d01b68eb806300da08e424281570c1e02a415e81b90b6e29a211cc063128a08e2347c07122c5184624084e480db018c03684690c220e2c020868f085e1f0c39e80b10326062440d80270b6d206e031894500d91a3e2dd85af00c60a5c3478483225d1a3e3178dae8c23018c036846902af018c14b91d70c1e10a440d862f1ac6120c0ab406d986608e403182a500da46da013c42f0f821c743be80268473018c308860f0852120c14b815789d2027c0ab868e804f1e1c1118239101a3994150867106a20f4435683d3004e170a409c40112bd1fd634c86950c0d1a3e34787168c23206c3088c331969184640d863923b911a62428f4686df0c141848248861f1204831406d8512013424190e7212a0bec81a84e9013e0924037806d08020c141a685450d32181a0abc5450d010306240901a8143120c05040639042018c409875323ae183c02080a90182055c05887370f7e10bc0dc847f0c221b5c53e41578326065c5f940c190421d4c031830f0182204c020885d01621cdc3df842f0b5e055c1458f9d09a21fd20abc0630ea6208418780c10082204c8eb885d01621cdc3df828b085e16bc7ce873b0e3a055c02b84d1014a0afc16882d30afe0a74234848d0442033c7fc836e8feb034c3fa84ea90430c3c15288130ea6010414582fb123222e405887370f7e10bc2d78ef31042092a48cc30f0516479a471cbdf0c4e1aba060c30f0ea6018c8eb80a910261c5c2d780c11172238c0dc847f1369238e2d7828b054a092c23f8a690782184455b48b983262fd2060c30f10260a2c031875323ae0104054910f17d6) (q (ReplayFast.packedGroup 6 0x173c27d803901621cdc3908751010e040413782350c1214fc52a42c7a39a385206ec13b177600e40328de103720c4406e8fc5058e1cec39b84550efa1d445848101001613ec11d85af086a12bc15e4c7d86561a2463e4c8798ce154263ecf3906560c8c1b186010c960cd42f54c6784da2d2a61fc633187d302e4f083730305141e25785cf17e6141c3154bf3895e11e485e4b0784da2c1c6058da119ea358449d8c66960f2c1c5dc8bf30c6631fa5f9cd7b08b63e443198d0a97732e640464b0784da307c3198c229277116c7c8446988b23e42163cfc512263c52046c4691be20b1c04680511ebe3852046cd870aa2385425982af017602e40c28013127606946a8806508b2107468880470276036c11187110e521d3c3dd808d01f608d4217493b9bc206cc22c843f1a22088c1888e650b5e2ecc7668b070c3a44c430582950d5224ea5dac0db06ee1c543c589e0929b1c745a842c79be215446458d8721de048e5da806508b2011c261841d04460e44056873b0e661cdc38e87c50e9a1c4439087bf22a22784820913d09de048c044842f05920b1c35885e3027e16f44a64ba388b23e44688401180222c22583c2f705ea03341f091169343088c3be871d046e3e1c71645b993da41a44d04469960e16e46d784d108d116e62dc8b06972b038c8b0480f8446203c3be871d0c2608ec1c989e096a30ddc4f04b078c5a37ea234c46914a611640138c6a94a709b460745b9898616e413688c38c5a30e23cec00b054516e622c8e670f761f1482086270f0d15461368c2c88d312b474943798556069488640dd94a641a453340d98622088c02187550e9e1df438e8711047608dc71682a101ba03642d985b904e209d41648378883f0d7413b426d88d201ac870895904da001c5b3841f0aa22c1a20fc26d000e2dec035803f083e2e8c26b912b11862d4415f81891771107e1368007083e2e642298b9509862dec01f82970f3a164c34a869909be1154303426d84da02940358bf30842013c42b4c498396033c623c49703052fce0038b9c977f0644586c03f01612c260218195062203ea136c06b21c2107c003826d1be1278611182a084db18bc13649458aaa063c1bb822320b62322136c06b21c2001c1368df8917f0c4411d426d852e27840358485013e3d34168826c901b0ab488946cb83320c4471a80b0844f0aac8b44007928a2efc2a88227000e311c2348c688c0b036c7c441df89ae077a113c2270aa30a5c45f42278852107c1134313808e478a113c297000e322c113845708aa027c0af814d045e2fcc21486050c5e2fcc003806b16324194643422797e6001c11384d711860afc16882d3045e10a42428605013e3d343c38b18844f2fcc0038c4716122c346468c49191e399c3e0871d0f7616ec26380470836088c3c385530e9a0a843138e650c5a20342a88393044e0c4c3654c4797e6001c8b94c3b8c5e326a618c04d06dd1fde3af87f70af530a60238f691c5909b613680cc980f1b643bd4bf3a222001c7ef8bdf99162f4e3198c96978b0a5c7bc4bc1a0d2027a4f0c06b05a627840664bbf8852107a003c429000e107e241841e977b072c8ef48638c9a218a5bbcd030322339a5b9cb7316ee0d32484d11b211e186a065c4970196060a003c48512b20a5c04f89090082001c16882d30fea3d3432f91c30c12180c29a90251321001e14b809f00d60334003826d85ea0be41568fe8800f2424013806b01a2135c25b8e51000e345467890dd1a3d001e2148f47052e1814484802700d6034426b84b71f86027c09a8e53008236440c980b1121a1f6c5de826d000e36cc80a8dbc84db01ac06884d7032602c448687db04da03347a689e187c20be2136cbdb21722efa003c041032602c439b87bf085e1d4439987c504da1784222800701f608d44f04bbd9c0a42e4707490988521154484841fa0ba0b44268904d1e8e0a5c04f860509d215144988531083d2ee60588b7d9c8a38b2484c90908aa0a5c04f8f47085201ac0af814d1772114c26a841f12f214d42988b7d055a40145d94bb988aa0a5c04f814d02be24245de82ad17720bd25dec455052e027c7a38429177a0b4416986051e9a193c32f89910bbe180a302c6950d32191c3298604977b115414b809f029a2424035809b002e256406880cd092e135c5de840103ce2f041db82f4978306041d282f4977b0a5c17c4bbb832634425bec64f0b51242622a806b052e027c09a8e5112b23d1c3fa8bbb10623f0c0dd83eb02520b44768815f1e9a242415f804101621cec38e8bbd1c5a2df25dec04101621ce43b88b6d22660802484d14f12112eee22a895900d60a5c04f815f029a2ee4066902705f12ee622a87f505a20b4c1a68ba908ae2eca410c321104126ce4d986f91385208602b8820974f37940c88d5896eb3e340c043bd877a045a5b8c24b1de2472213ec28704fa0d32410c42f085a16bc27d917888d711ac87a41158082045414b8821090613a404f91c30a8a1822410cc3310412d563198d92968f3dcc6d64b4185522d02410c11500ce256465188211962334c48687db217233647b98cdd199e165c557c4b91f9120864238cb084c7098c133834c822b30cc41081150956019c013804108360b7c05683910e661cdc39087bf085e2fac6518aaf0f06333a08ac115185a207c08a8cd2955f) (ReplayFast.packedGroup 6 0x352a006c1890019154e0208c208aa31174013400d8eba465c0068ee486ff038c1bf916089eb0fbc41b4301837620c2008c4f5002201447af808d1b2218bc18044f584da0234602808d002203b41808c63028300d422d80650986107439180ad0e661cdc48687c50e421f6c89e808909be04841ad874d028213cc2b5875717c61452180cd87011b0c04008808d09ea01447af826d0a2318bc61b4301811a004418085510c5e0dbc2e7826d187d0c06046826d06021dec27ac26d011a30b2180c08d04da30840468551098613d4136830089eb0234587430192be1ef206ec457004d023606e80111e66037400880511ebe023418084ef8c5e37e2180c08d1be10376008830102460c0c06e437581c606d21b7c0590a1611e421d4301811a0374164c6331bf50a8e0c48d4083e7115479b40dd802202340f980dd14aa048e2578ec881bb0b7c117805705460b2406e81231bc10b26154843f08aa0a2c2e8824d233a180a151cc79044f176c2578ec283e7023400881f3044e322c01a806509861074056873b0e661c743a6854f1b5e088c4f0871106e6035c0b591611aa1089e6f8828b0bae443a0f9c08d002237841138a551916385416f80ed1f8a1cec38e83010546115401a80590c5a36d440785af03e50a8e7e287370e421ccc3e2873b0e3a00d403284c3083a037489e844512a202241118e2d13c21a4c2f2827502721c44164837709ea1c62113cde1011a004416f822f1916037422a91cd1e7637ca0f9c50b0875037603284c3006a3f1439d87330e6e1c743e287210602410404486910bca04e43f282c906ea0a7a046c01101ba023406fc051044d02361b780dd08520044046826d01be048e1458a6c81bf116464587531c29037600880df01ba01447af830281bb037c06e8b5481bf00440f9812300c631dc22c80ed098610746358b1516220a8c62b80df1926135c0ee8561223e0dcc1f489e10b121c742c787df203d0a8e01d82a281bf088c01d845900ca130c20e87eb217216f42da87db0fb20d5c3d187130f8a154c82284ef227a191428880de8247019420e8de11916454c7cc81231b5d07ce0f9836f80c62f4a0f9c22f08b2004407684c3083a09b46f08c8b0ea6454c0f942a386ee27843c5871d0f7e1e848228557085d07e6145836e83e707e47e981f30e6619cc3e29041227a178c2e040638076116439a401184da0a8c60282a319da018c15186d91612156c031874f05461b646b28065161200e4261841d0446004435a8d91219641240098b6d16de349440680db1b1e1c7c76746b5834a41246c8401180c60a8c36c874f1aca2c2401c8065083a00440d980bb096635d406c8d2680230a8c3a78d6500220c446b940118022018c3a782a30db2116c6b282231cca16bc5848039087e02946c884b31d9a02e47a08c7d1342186c30e80130f961ad406790eb1f6218945554b09855e36422adce711af50a8e3a7801100c61b64151855b04da2c22406c4d703be44ac40591551c4e20340d94b0998423b5c61b455b8ab6341c76b8d1a8ab7116c0328f150e561ca43e290eb0ab6189c4c3c7891c591ac60d290488ab7368c76b8db88547004463380110e9e0a8c3198d1c854700ec03284571e2a1cac394872106ae1f143ee904521d618cc85c84fd0d22178c3138dbb0f1210741118f8505461c4417f86b10ab5155e2de85b50aad1dee22b8c208e9f018c0088e7506051b663178010860718bc163c6331c4500460088d8681b3088c5da40119a2209b40088c2d08aa0b1c03180370276116452a8ce11ce240cc4c38185055613ec2d78de11b5e0c4408087550efa3cba008c2c700c609b45b58a5519c239c40c282af055630b46f08037027600446d9831104463b642d7823b0ef61b6458440119bc210746d78311027600dc032822300220c0c5848065098610743a780d90f8a1a448204b6b858e2d56214808d9b5e2edc0464b09820213ec23c903294ab2ee46d042c780c6037673a82c680c7018c64580630aa203740318ba31b0d037603191cd01ba018c6f88bb717662c2470a406380c62f4a405c4d71f05018e52a80dd18ce115c136806300ca2d544058b411a352d0e3ed87dd121a0d5c3908bf1208a03d48764b0f84da2f9a583c8270ed529565e980dd14aa2c1c6334b09855220a2583c45b1f222c1c22d8f910c5e346a583c28b055217441258f9d060a20a46834a5594aa2bde3178d9094ab2d0406ec26d01ba295457b8cf71ac630342348c6895ef2bdc3198c6c95ef09b48a08b4b08d233e252ac0dd085209b452a808d15ee2dac5a18469161d29565848a5501ba09b45f38b070c66313a583c06508ae3c5439587290f122c1a584ca550c663192583c7c50fee43aa52ac0dd14aa319c22b80470e6b1cd47d24a5581ba29541368c0894ab019422b8047083a0e4405687230c661ccc39b87210f7e10bc119913b19e5037658380dd1b5e09b452a8633182129565e9803514aa4502414ce8317e503765838c8701ba2c24631845b00720194261841d015a1ccc39b890d0e7a18cc3e287210fb644f404484df024220a43eb4bbb88f2180a584c03917a6295622d8065015a3e44391862f0e6609bc3e290eb0bc211e430185cf1a351fde3138e2c81bb361c06e8c8a886b06fc7b085550fed03766888b07190e2eec032813b01ba0b1c156847917e6))) (q (q (ReplayFast.packedGroup 6 0x115c2804b6b80e239025aec15b16ab12148794b5388fa225a5a4ce7510a12cf602a84329673069c74045518aa224f258ec87b0bc209bc5dd4b19802610ca58ac4b908b63e4a588c4990c312bc602c8af095fb12a457e4b0f89963dd2584cd351b96071465d4b05932209a432f834c82570fac09540198042006404d4ad98de21be43758ad89603010475984308fcb12cc3f24af188e62bc257ec47320d92bc6285892286ff15941bf4aef806e44ea574c071089e17bc04d47b5834a1ed2573c1dd0b112b962cd89da92b713ec4ad4adb834a41ba569c1bd1ef92aae1a980f706312a7654e8aab15a61be45704aab8dee1c3c56d4a9d8e161c243788ad684a3015c190825089ef1bd43748a24825b14f47f54105825a05dc08284f6845b08b47fc834c94db03441f580ce94af0134798809c94ab069c7884a2d89aa451a047c03508b6023a4edc4ad216525460298fb291bf277c17289da8ecf1d9c3c888de907f0f8c3e5c3dd0d891d3e02d828b0e9d03be077805c8db301dc26a844e82df1d7c0b74081896239f202ec08100ba2e72184c4bf114901760408bd10f960c2402e86d90082106c0148307060a0c2c5058115078a02b43998b7f097a1f9c3a68b570a9e47821e2c6331bcd001e0038114861300a422e895915f1017636c804100520f140c280ab0e6e1c840d482ad060a10240548a0b107e017457c845d022a0c2417d826f12a22ea21e2c307060a102415683c48db328b452a8b1300523c340d381ab0db129560148b13033a3c32516c30514170aa414585d104951f2e3e58b8a934312cc73e48e983564122184c0a506120c2c2119074917f39f405b819d0db32dfc5ab8b8f0db22d12448c95900512146136893c8a4f0c1c18282ab0a4d1f960ce8f10886712bc21947df88f225d2040c08117a212bc2e78ec08867173c76a408188660204595452788120f12040c0810596149a38cc2ad1fb1149e01991bc81030154589400980120202219c04f08662c04027805b15da01545728029002600cc02c8ae70a4e1ff4577419f860e0c2c0e5819f02f5149e7cb889115fa2ba438c91ad055a2142219c05908662d243ef87e508aa116c2938b3c8fbf015402c8b050066016c59b80ad0e761c741118e55167110ce21987de8db30c1c18286d891230c1c1858c488867224445f8bf308660cc4027833d00b60a6432f833d0bd62eea45fc331009e0cf402d88910532118481290bf0866203a448c7e508aa116c5d485279f8640942e78bf30a52149c30482eb20091f9601480131f2e1f947e1846113e6409417585cf17e6203e29486088fcb196c19d83810cbe0cf42f587e4901b173c5dd47df80aa004c014865f0cb60cf419d8b191f2e2f6c1c087df175e17ac22d87e588f228b43128a328fbf20c40dd81cb12de2d723e5c63f17ad1e7e25785cf0c3100a631b80288ef70124865475d80d2390a3abc81d05821c6a391c3fb1bcd1c6e71c8e2c83f31c6c1504029805207e2243c0a3090d1ad6051842100aa215a322c50b2065179622b81148bb70a9c39145c18446010c45f4575855606ca243c0490c8907e65e880ef8c722f5a033c2a700a607e2014cb6d0aea2e2c07780671626062459581bd0052121c2e08af8890f00cc020803f173a2dfc15484868b83062479080ab0e6620d45e78f731751019e0778b8b16da15d40338b5703760c1c18581830ac2054659581c3179d019e589815100cd13c65ab81f386760cfc183830b02f63e3489a4151908e1ccc71e8151097e3c720a8c6331665019e0338b4502a207cc5ce415188ba2be422b815109e22d4a0a8c457014e17945d4406780ce054457c8b9d1d1e2d12243c309060a176c1284151822a2c4a033c1510076019c0478b1282a32cac0308b13173a1ad45a24067963a019c58140ef8aea2db45c582af1fbe05443ab8af90eba03bc2438b2a81df3f7c57c860f027600ec59584bf00c203bc2e08e4e8ebb1d74855877b168a06845ab477b8eba42ac19d833f060e058c0f18b45035a2cac5c781bd06ee2a723aec05116891d5e0a88fdf08ba2be20a8c15108aa3c4c5ce4151973a12f47ef8af916563f7c02a80a30842215c02f84b30eae05447ac85c19e4606ec183830b16ae17045e74757867a0cfc02a80a30842215c03e805f0e861c8478a8f57168903be01d845d083601843a0874306ae1c84822842f1ffe3fd427e80ef027a3eb23a9c46d00f91d3e184830511d11cd622e81148e470a2461845758aea2db235ac059060a0c2c01a850b022e046409a81851dc515d62ba86b517151c66183830515d22bb457886d986220ddc50546b5860e1ad42f18bce8d6b0cec19f86d903ce3d9435a46d990621ad626d86b48aeb2e2c26d833b067e15a42ba81e710621ad60468ba88d2300f43cf4575971609b42ba869116261ad45a281a11cf2123c89a46b595f2164c2b484db06620cfc076813b02c2168c4d1469184da2be42c984bb006a1e9a2bac26d15f2164c25d8569014a136c32d833b06620cfc22a845b08ba2ea45ce8423204a01dc42b838100b201548ea8161168a2c4c5e8813b108e064c5f987330e72149c3b88a57112215d4100464586120c2c2118d428bcb108c184830b0096350a2f1c561225117062b081828b6b2864507838d144115ae15b90aa8ab70ab414585d1207e0f0412545578312) (ReplayFast.packedGroup 6 0x112c2f385ed0eb909e61828449086e13844a882790eba09142f68a69089628c661a8e0908b237da3aec6030bd6409461a8cd91c26324c6fb845d0eb92546253842709f1112624784f90b8e162c27484b483d30d9419381030216201474690a1060a254478782a7091a123c24886d7089214d427c822b03d1112674683050c12181c49886590b8e112427c4a2586ca0a2c7464a139d02247c0c087851423125c8a4499187c22642504c5870d42378a0f8c923086e122c24781f089f313e4362866093cf1a5c1f181e093b71bfc71049a587be1a6413481e093231e140f148ed87c21014854891e9057191c0a983269047208c625818f18ad208e0cc8b7681d70c9c32680ea8ff30664683479b94e629dc3798a788f0b2dd40bd426b84ca09ac12f475d806a2f222a6c3dd0a9a408232ecb171722065c5b7454d8416083c32e83dd0a9a2fe420b454d892e12742a646a18d421c94542857915211c962b8856f15111a8652d8a590ada298a348c07505a2033232ec36507ba0c9c32483828cb33cf488d425f8216435212dc25f04b5144e5d485128c4f014c7f246138e6e1c843998e3d205d17c60ad8f788aff16846f042b99dbe0ae22b3c15b00e211bc7f6435989620d622a6c48f1811144e22d869089ef070c59f44c58082260c791445f89a2435a1ffc15d0a990ff60e18b0e87e312fc3dd87bf1c7a1f143ee8f7d202615bc26f436384820d8a12dc25b00610f4e35d86e080db0a4403643cf8c66376218cc4ad0afd05161dd86d6821f41c40288f5f021e0c641e783d30d920fc40a283ff207a0ddc11182a10f161efc1fe84cf095a1394706845508be13121ffd03d1b7505161ff83f10632043c1e986c920e201447af83cf207a0512262ce671bf5051666e8dbb044606f4262814487ff0fc418c810f07a61b2483880511ebe0f3c81e84d1095a139c2cd83fd9c4236ec1bb91370446416a1f8c319021e0f4c36484ad20e6356a1e9c31900a23d7c2569073016e06140879071079e40f474984cd09a2133c1e9800b044634c465c8dab177636f21e9c4d1099e0fc41fe83d3037a337a1fecd5d038632a21f8c4cd09a212dc1f88d4d028a32a21f8c4cf1c3e0f4e1bb905b226d0f3e4768d9086bf0b2c0e28e428633037c8388d7301be12b48398d3b207a367c111831886b339ec81943198f06377c74982fd096e13446f18cc3037e051213dcd9d06ee34aa13cc65d0cae159a116c2230c26144c1504225808e474a0fec6490cae177a0f2c2cb15461894550414585961d7209cc3f11c4d043e02880df1ebe1b5c087411d8cf21a14508410f80a212b405b8e3701be0b7c8388145149a047408786f10e161c245288a25148a0f8c17682f11d2a408450489e71426269412b866b1d5e11fc518411d86b20d7451282f113cd043e2568783028a29343468051016e41cc71b80df20e2043c4118139144a0bb41788a0913ce0794313862904ae28745258a5105fe0f4c1f18bef023a0d7c4ea8ae5024a0e0432c8a3c82730b7c02884ad016e0514526810f105620b4392878510461a3471b80df03fa292c31386251412294417583e913ce287412c82ff0ff20f3c5f7827914260ffc09c822c83fb0b7c02884ad016e0514526810f105a1c943c190731c6e037c81e822514120bac4c881e50c9628743fc83cf14260ff41ff81071d1a269419981f503f908961f982df057e18a417c8a51050a0a541f485eb143a192c3fc8cf0821f1a847b686691426043c51b41fd83fa27520f2c41707ca08920a2c4f7146240f406f8f391426014425690731c6e0b7c83880ed09ca13a426784d103ca275413d8a490bf217b44f38a4b04b2189c50482ed144a15144d28085023e051213dc2df04f6279c17585f31412189c525427b8cea0d4411a83190f361e1413d80850a8a269227bd03d01be3ce450982df01da17dc27b8675149113de2fe85f70be2279c5248a4b06a208d412c8fa6845b041c4d241fd895a41cc028838b082e287444080b7207a41c405189db144a0e345098f39045a29340f381fd144a32d427b870d14a2401c522422d860a0cdc1a3834b025e3a34325822c93b738dc81e80a305da2824693835f83ce276c2c0862914a107f62b4838b071a0fe4509810f020e3ce451b89a5149a07f41af8a45104616042be83d714a1349e440838b066e0cfc1a3834b025e10441168a250c960e34678ce8d142506b60d68cf09813105c1c180e30aca302268fc34106660a62685c47f2035030625680c099eb3bec71d900e99e712a4239901a962b019458a45d3a0aa28322e2c48f08423e042e245638aca158c2e94cf189660adc85a4ced8b0a161c2af8ed28cb3195c32c8525068e17aa1b1c363211d32d61bb8d28960f04940e38b070d41326e1f0820d03d5323e1208f38990f1be4571445180e211940278283013614ac2f7845098fb42e47ca8f2298d31074032845b2209319e01c82731cad313e0c98d02811b07bc0464c49883a3aa261fc2a5206928b62298a2c8a4f06ac29343e781c60f9a555c19316d919de33b8aaa98630aa481f4c0d86ba411a4b9c4c512e508c602182309813029c7a1477f808a1dfa07ec03701f92fc68038e9701a52eee1658ff69773072c4184bb580c20b2c7fe4ba988b613042aa91af062e1ccc2b791da974706ec0e285891bc52e3e233903896ff)) (q (ReplayFast.packedGroup 6 0x25604a854d03d20f840bf817b06ca42a419386890cfe42840748565068a0c1483485cb19de3f3c075900d137e26ec4e086ff1bf909065468a731522058e34f86e307ad02562a681e907c20d9485483270d1219fc331906919de058c07589e7012614cc04a86210482104c1f083cd03de085435089bf137626e44d489c113561bfc1ae8b06812b15340f483e102f614cc1b290a9064e19fc00b8cef01d6279c0498095081a058204ac36521520c9c344817b002e025405b82bb107510361f08215016e26ec4e082bb106d03ae04980eb04bf085420940eb812603ac209423d9c2618f470f40eb830a07a41f0834504be279c049854d21420d94182815320d20c9c34480eb02f605fc4a48fcf002e007c24b848f1dda02dc206823d09c614cc1338de31926066468c423d8892344468c8ca3047a3472224c5791e32066422445799926325c63d8c8b04ce16442998a408893379c6f18de1047b16441608a0681d70614433906901d6208c787862700a602dc05a848b091a08f4069803100be09e422485790b5616244808cc28b573fc46a845898b1218f46ac458984f2123c245818f1bce378c5d1859113a115e66738d111a32328c2aa84bf1a1111266e18cff031e34da206cdc319fe066463942798916123c2c442678af2099c4eb856d139d09ae6f38de30b223782133c56f0ae228fa0f4c365012607a212fc09306ca0f7c0f4c40d10560782049c09306821a7451c90688127284c4a8854d11da03ac133891f03d214cc13589e714121a8413c848f091616142a3845506ca024c17887f9051628dc484811508f21122049c27911da03ac0f4848d09260d9404986590a8e3e740f0840504be111c300425f86ca097c0189069009a0582223c5ab08da17aa133c2790126122c2238279091a124c1b288ed01d6024c32c81e90a8e0bbc4d28600812707a42a3853312a209e4247848b142623b4135854d01261d4c740826700ea279c2c184b501a61a8450482bf132228dc57f8b5b006a46d225ac20b083f0f840f34267883e0f7c13382dc883f07a45098753045e12d42a3826b05be428420f4753a0d2054c51283651d1a191c4c881e9012609e42458fe901a61d4a4c8c3df04ce078225ac1e904f2284c1b282f10ff20a2c484847908fe12d2075c365020603aa48fc20b132120de2c386a113b629aa2eec6e9152109e648f90a106ca1a7488d85dd21223ce45098a3104d607a422a8fe90a8614cc0a9815520420f8c1ef82790d42161c5248c991b2a30f46fe883708fe38440318e1a94931a842c38c99022a37f251bcc5906ee1e6c64c469d8516247c0a990fb214209ac509822f146e1a7416f841e946f247c509826b03d242841b28547150628dc3398a931eee29aa51bca1304d607a42a38543151a14cc5438a3713ce2a642b690a1150603b451c83e12046297a51cc153204128de0a98a258682408248fca1304d60b7c8508365060a41a4193822f0c8e198c33f8a2502c210140ae827d04aa247c535902914c9289624281e8942723b41078107036523b62a688ed020e3fa485448ed83d20d944768a24923f08bc16f82ed083d23b61b283270cfe1924677826b03d2153410a84050416083c7e783810a661a8413c8e2090e7065c0c88d20907742a40bd8ef120d11fe674080b5021641a22d6c229049909ae3fc81850a9a0d942d6868922361744193826b068a3fa481090a91d022c5c8eb8ba684d70d943fc85ad0d120c9c88d810304d606142a68365060a0bd41ef81e102a6284a3fcc26b030a15341b28305051641a4746810b0c8e02d44768e268b5b07a42d685470c0116b613585ac888f3fa406a426b830a09ac2238e8102a641a2223c54d03d21154176826b042a082c22381531045111e0c290a102fe42a424b848f20d2139c0698a31048a0aa480184470cbb45cc6454447822a1fe46ee426b830a07a42a690a106ca1974247826b0302040c83481611d0209141548481107612d2135c65d091a0bc4439818503d20d9448f8e8120d2446c7468f390c9618041358f5104be111c2f5465d830a197448f8a319d0239e4834465d83d20d9432e8a25890a058232ec1850a9a0d9418281031cf223b432e875d03c125462a181e890e7029c051891f02a6219e05380a31047208c6818d3b031a31da0f4c1e9092641ec05380a30936219c42184e512a221cc26e8a119aa237840c88c8a92a307a483d8843042a428a20fc9ab136e26bc4df8257083e0d743348eac900b0044600475da15206041058a111321171e713860883d307a434490a10b8e41a4085843b020e19fc34286470a9a0c1430482f11c4e186c05a83e311da403422445c783d219fc2e341e986ca0c9c0a981e88b8f0a2c3048607048a16b64d282f48af3291c51c857913a107a61b2832702aa07a227cc5d10c1107a6512902107be0d9474681e90c12091417a44498dae37ec22484919bba1b246fc4449952e1bc454d427984f21c0c3758a9084f32a5c3848a8e83d31534402902106ca0c9c1a2834107c60f7c51281e911da3fa4854810302163a3485081350a6a1514350858704f20aa417a427987c60d041a283050dae09e42458497093210dc27c822b0b8e46942d685e700fa3f7461a8d8f1c12384c64980631bed09e61f18341068a09e4248843709c2112470f8c931bee28c401344498682) (ReplayFast.packedGroup 6 0x1ab40b282410f56209c0128a43148a30344f2402587aa17744f18a3b147a0d7437f802480d7056c035409b936e26ac4e080eb137e26c485387f30af101ae0f08365012605ec1908587020608f41d883b307460ed41f985cb00d6078c1a283e107c6100404d801f02c5026e2e58247026a0c1404d847b0a66120423785030c4217d409280e902fe15942ec81ff0cb9078e1b2806b01260ecc1d8817b0b96078419083a30bea1e1400f919883831094210850c824b091c11f8689060a3cf40e084a30249078604983b1076626b2035c26d00d610520bdc23d06ca05545fb41258d8a2042081c23d024a42140aa823d024a0d9412182150b120a141b28125060a024c11e8243042a16242008261210a042c29883a30a8605ec081853b0d12279c0f086530bbe10dc0f889230916078c225837e82f72e540bd91c50b45040e11e8125210a024c1d883a3076a452c5ca8093076a0ec410a8365047a04948a5910b210a040c0858543060a12d4255825b09c6168c4f381e1082a09842988d230b1a078c1bfc37f16dd12d604983b5076208541b281252296442c2a1861f09ca138c30684151d0a0bbc2d5437f811a2eaa0bdc5611729058e0bd85f4824b024c1d883b3135a024c1d883b513fe049415d8093076227f2092c09307620e8c4f7812501260ec44ec86ad0cde024c1c5816304821eac413835d0d45058e04983b10716058c2b88a0082c7024c1d8836506fe271a092c53b0576024c1d883a3154a2af4556835d0d5a049455f86e902c5049629d809307460ec455682ff05762af4346838b06ca279c298837f04aa2aec54f83d5048204943a541638a76024c1d183b1155a0aec55e8665035e058c41c437f87c608542c0857d070212d41bf81608b0f08f40aa908483d319940f490a68aaf36042ab8c8283ff01040ff86270326260c2c346278082328c68789831ed507fe7e987330e7238f43b881ff0b0f32c46b6881d1b0107fe10281ff03761c942c38cd91baa207470446218ada31ea2fac81918ae312c0c38c62857715142a3809307620ed427489ff13f240143818e16847b08f429f82ba8bbb04942b781c70ed61da43f787a90a2a190c120427f809a09fa2e5c053016916ce37f89f889c70f841f184e28b0b12fc22e8e4e8ae319bc356835d0dd2421a2b6cd07032635ea252cab71b2101ae1f083df00d50f5e22c8026847b08f415dc09307620e8c1da838b13fa27ec4ff86fd0bb908f611e809307620ecc1d183650d2a19fc1eb82bb02c20ca410584030b1607841408ef102f61292282cd1b214a3562252c9f313f627bc4d689f5138e10ac0b28d408577024c1da823d0a6a0aec1d883a301da042c190843b13e627dc4fd89ff13de27d434984ed0cda0bfc356842b0a0a368c6fc87e30b66205a1ebc23d0cfe024c1d8836502aa15c4194423d8a8e08f42998543090a024c204836502c2040c1d883b308020e8c1da838b060a0f5c1a4875d0b0a247c0f384d7092508f6049838b076a0e8c1d885430a6608f41ebc9e713ee27fc4f789f90b96129450088330ada0f5a11ec365068208f420a45dd93fe27f4252866d126908f623f823c8b0b27dc4ff89ef13fa27d44fc89c70d5a1bfc7199099100108f61b280930762150c1da83410416054c0f7823d065217d4324825f0ad20e0211ec09307660ec42a185330bba082c0a9836505760d0411e84790502234c2c28f970c6a37ec66e8c33192d17d6194866313fe27f44fc86ff012916162c283c904cd1616709863f1c4108f615880bb0652122c24784ad0c9216141c082670479177615d8dd908fe375c31c8dd08b971bfc3768ac484bf27fc4fe8a01138e27e4374825e894b27fc4f789fd0cca429a0e0c4a50381128e251849d006116662cc86088afb0f842be8c9a8b5727ac3148a008b3309842ff45899a3e105213fc27f0b5915f613684148ae30a442a6c8d31c81138e2fa85a289270d248a442a3854635ea224cc97031a34721edca1d0dfe28621e6c9d10dfe27521bdc9bb0dfe26fa03ac075019d0aee04983b50762186a12dc493091a096a12fc6ab0ae20f6c36f424187aa0dea0f4d09b107106be1ca90a6812b1a7c3ff85988127024c04a83651ce5058e413909e812b024c04a858919dd03ae4db8669137d01ae03580cc812b025422481af01d607a41f089e70a9a42841b285cb1eee097c2d5824114ea297454a8a8115262a2c2b8857d02c509062d5825f012a11240d780eb03d20f844f3854d21420aec120879b079a138c2ee8a8c848342840758095089206bc2d582410577199c3398a82848342842a689e703d20f840758095089206bc12f85ab048226c415d89bf02c6270a120ca7f0ce60aec12043cd95360f345478163152d16ae1b280930b55097e049825e82c71bcc0b145cb81d6025422481af135916ae33f83270b13054c209457d8cd219bc54b43d78afa0f5a0d7c20f035d15e61ae900a88930d942248fbd211e3c3c36b444981d607a41f089e70126104c107821506ca054c834832700a619fc05b82791376270422484e38dfe1bb454c444985763882206cde11836116c6ed43cd951e29842b88a9a812b07a41f080930a9a025425083cc812b07a41f080930a9a025424783cd879a05fa04ac093012a0f361078412812b024c12f81e907c203ac4f38095057726ec4d485711385))))) (q (q (q (ReplayFast.packedGroup 6 0x341a1b2c36508ea065c0ca8c4a89c7276417189ea89c30a5c30344cf822e0ecc79c44b585e2027a251c41b0fad126e359892c877b03dc1de44878d660eec744447787e60b9c46f4365a28a318a04bc333066a0cc419c8337012d0a36483870112050926146804d013e00641b2824888eb11d46278c7688eb451462f446f8ac2135c573445f86a603cc338839b109d10de77a857a86c70efc1b1432f8d260cbc3f88518879b339c0858c56838f05940e343bd86a6424a1bdc0f51d6d084644f88a7046a22da0c3c211021631840c38c50850b047c3d2421f86c20ec4207421b879a0ef20c6c321238e0dea085c21b031a3544224818d03263494085895917f5086e0858193031a34944638bfa82571a6c34c844a8217063409582851aa2064c692803d0436329c2688afd1a821684056847f02163f9c6a5421b80c206340958d37007a02b471f8f70825702a40768823032606346928409050a35440c291d71ab243dc15682f70b42087c10d845f02550a160c681931a4a02a40768823086e11bc1428d4b055a2d5c23a8d4108ba04548a18a2c850b10dc05480ed104611bc1568193031a34942048b5916ae061422d84751a822d0c557858f022a0bec8a1821b050a20f223ac2ad16b22d5c414446f831a112631b8d36886f063405480ed0a0a18e46ad4401895618721edc337066607aa1e8c0f907a10f361e68ab30dd22ac21e6c6f50dde2b0a1decac7156a1c0456243b3877a044a1bfc33f0c3d0dee1598250867f1b3436788108653347c49b430b8d0a0c9a083c10720d1071e1ea85c3038e1db43d643078f861cc43dd8e3d123101ae021806a85770b2c7ad40b5897e0b2c4178005000202d414e426185961c6c7fe425f9dd2072c0cd84971939096e2eb84790b1505be80781c50aaa036c0b787408487115c3dd87bf02921f742c78aae848329b40f3423d8f1241da11cce710aea3382112c5af1851082e208908307ba05fa0ffc6771d3a3eea04cc3c10f6d012e025809883e70ecc88a41f18cfe42020bcc1790f31049e33f83670651009609380248287048427680f70a2e3a7c0a141e987a621fc30f41e580b2078e0b08b9c83c3116408a41af89861f5a0b0c0ef20d605820b5c2af1d9905860b5847f02c213440f0416188fe06bc0b58b8b067a0cec198833f03c6133c26681eb02c22ebc5988b7317b611640f841618676133c266848b08fe0cf41988e6303ca058458182af01760bdc40a910a82c3196c19d8381067a197c2f5833f03d6058422c81e883e3070c4e641e985962b2c3128ac882c3196c19d8381067a197c2f58bad02c22da20f2c11508b2207c59341e388fe05ac0f0d04d17a106be0338af882d718b45eb415180c23e2a03ec2230b76399c1128e650f820e4c82c406782d605440338b8b04da06bc03e91d7005230cc59441af971605ac136815100ce01745948c33161505ae5c580590cbe193c19e85db1fbe121c2ef85eb052e206a03ec15100fa2c2a0b4c2cb007e20ba0a8c16917160cf432a8483052e0544274904d013e133411c416997160cf432a816a80cf2e2c19e865500ce05a40b5d1010512120c0b5416980b22e2c033833d0caa05a45d284ab09060a5c3c1816ba25a24c20b4c0670c1e054602c864f1716120c14b912d0b5101f64488b8a80cf2e2c02c8891172d01665c5805900ce2bc403e406780ce01f64ac81e080cf09b403380a90cbe0cf42548477215e13948e284e90bd612dc267858f118e05ac0f985f517ae2d1419d833d05ba07cc19f81eb00fa2cbc590817b163d01f632d833b07022f3c03e8b4d038a079203ec1c3135101665c5806701de12a402c807d0e9e11d40d78b371cb63fec03384a91cb62c8c0b48aab16c202ac3998e3d1e46406c5c1407d95e203ba02ccaf901de05a45b68b8b00ce03bc0b1807d19e601640a8407d830a0624278405981de2e2c23a84a90b1e138424d842102c60cf419f84cd00fa215c02c830b060e0cec0338cf303d6125c0c18bcf16562d1467a8b5682a300fc0a8813b15e22d120a8c15123d1058e254816281df03bc5d941e180522eca0d7c035007e2bb20b1c4731cb5019e0338163162505ee36e843482d70cec19f83070616168457881eb030606c20b1c33b067e0c1c185805509621ad40b18bb3021e39c405b82ab02d61684239901b036613948e284d103d6060a0b5c33d067e13a4273847709a201f20b4c5a108e613a20b1d0af1765019e0148b1300aa12c42938067117d01ae06d822319d601ac38a87410f16030c0b482a082c3070c0f2412580860362086c2d72249042e01a845912b60e42081c4670db103ae01a80ad122645da074ce6d20ed02d671c8ffc813706ac670409387b2047c5f7406b8f12088c3d1871302d60a82012c09307620ecc0358365004a0584086810305760e8c1da89f5135a27fc4f789fd01d619a449a81ae804b08f404983b107660d9401282b1016a042c5fb40258126082c08182bb047a054c012852b076a0ec41d183b3080642141c5809b01d203ae4ff85b313f903a60f784491ab63f3c0bf88f504bd026e04d837b1381009611e8153210a024c10581ef02060aec1d883b307460ed41c589ad004a286450d8a1713960f6c2b784491ab63f3c7104025804a27144e989d5079a0d740f4402582ca0f5407485dd004a2912074ca3d004b) (q (ReplayFast.packedGroup 6 0x12c0e68619012e25641d6842118410eb61d683af8842108c6f8845b1bd50eb61d685f71e7224944ae839312210eb601f83970842108c6f88deb09721e9a1cbc7030e12265a103c9570e06257204bc1ef007e05e424e84210846081c0c28191033237c45cf8deb1a0e2e6c6a084b9012e32847748c210376331c22d90010c2602b2103c373007e02c439d871d13c1073601f848d093e041c058873b0e3a169c0e6837313c1073601f8421020e02c439d87b30e3a0b7c0f281cd040e0e5c45442078d8e1084103838f07220e7c1cbc3771a810e46025838d11ce1be43858933211624ba1c7c6c7009623941d086f90e162484845891a840f012c04c90911e721acc0c441cd893a00b478d81830392081c0e68e2722ca0be21bfc9170df62482142c8f70de223ca0c4c18904f71be4385899a83e71be4382899c83631274210802d03062ae445488ad04f60bc4108418992a61bc44a541558df222120a7c14f129e1bf44a5414f8e161c144cb414190fa1bf44404109893a10840168185030221ca083c4211bba1274210802d030a064478d8d4081db012c24e88f7114223ac3788ab921060db4479404b8096214a047c02f0036008c0168be880970e5c04780ed091a125402583c30c220422025c08f009603b40a0849d003600b40c083af0212136c2408106821303b42938141029e006c084845508ae041a084c14f01da05044288f170e6e1efc020849f091a10bc2d78618820f2f5c5ec87fb1c2d03b661c808f0a4e0a140a78f170e6e1c84020801b005a018c22c8469205a0e4409a84fb076607cc68b404b9ab6149c142814f1e2e1cdc3df80230312041c27d8fef08aa11640768c39108a042402540ed850a06240764107850a06240aa80ed820e03b40d8884482ab053c0208f170e6e1c84293801b005a023c1d98135205a30e400d802d011e05541d94141884638340a7801b00460dfc08a845508b20e3c0a0909517d90506142814f1e2e1ccc71e8041011e123403484c51e423df40dd81412036357a1c7c14f011e0dfc156811508aa17941528f170e6e1efc39d877d0e66010420c8023084638746da8c2b19ae088c2dd8f7f052e3a1c0348711047603c468b437f9bb233743e6814e828312741d6408f82f2023a057c8790c4a2212047c5271c2e0dfc076810702820e3c6ec8de7093a1084011802d07d231fc6658197011e02bc61187331c7a2b4c7be8d47037605f414b8501a2c606e21f4c1070bca325a1cbc107192d050608380ed0842108c6328d851afe05042808cb086ff03b46c98e17072e03b46f3837f0842108c13683e9011a37ba1f4c52700c630e21cbc0ed020e108c6328c89011a041c0768c651bce0dfe1bf8dd8871f379c07682df06ff0fd42098864820f041c0bc8e1686bb123400d80b9016e3d7c83c428581da364a0f9c47f10d505e624684951d25041e31b8dd900363d7c31b8dd9091a200c31b8dd901da123400d80b9016e0aac6f3810702f20e3c430886503e60a12083c6371bb20dfc246801b01720aac6f3839710aa02dc42483e910c2141443282f1109a095c083828590b60e4c28141079e72041c848887d10822204346835d181a0a14416450583ea0e3428243e98c6e37641bf848d003602e41558de7072e0fa2282c841020e216a1f4c48d003602e415583e9110a18a442a4397891a006c05c82ab016e0bb4432838f109207d4420810710b60e341cb8861215a22021c7c48d003602dc0bc8861071e140e36b888086ff18dc6ec84db01da108c6c28d9706fe0044659437f859603b42108d7f028218dc6ec848d0f0e200c6b44367891a006c05c83b7016d050607684210846361422b8d7e8127095c049878104ed03b62108dfb0ac237640a085170a0a03b408a801b1ebe325a0e8c49f091a0ab41bf41418a2e14142b08dd9091a006c0a090571006379c711807d1b7505062b08dd90a2e14140768115187503b60768023092a034415f85611bb2033c0e885170a0a07940a083670a062f743c38b848a07008c24a80d105a2109c21185eb14da25e471387d086cf008c24a80d105a2109c21185eb005e006c1458f9d049e18041b38978828303b428b856103ca376424684270842108c0a085df1006140c58d8bb101ba2f72281c023092a033c14580d105a2074453689790816450c12282eb82ba469a0a0c023092a034416880cf03a229b432386890cf625e4713840b02ba0dc2076c5030ac2376401184231f2e22cc24a80cf0396074413685170a0a079424f848d00363d7c2d380ed0282011c17585af0a2610bc62d8c89193231243dd4513808e3c0a175c023092a03441688427084617ac24f848d0c3a0bac7ce86010d5225e20a0cdad19f634cc6368c111b7e00f4085851281db15846ec849f091a169c00d8f5f04da145c0f7842301da15946d68c6d028230422b2c5611bb2006c7af8023092a034415f850308463e5c45980cf0396145c28284190aca316c64c856f8446338a2b2cdd91ab6127c24687e71852379c2d78aa88ac3140c2a1c6371c2d149e2118e0c8a33088c1398c688a0b140c21084230a0a30ac6f7845b1845145e2818e168a0b006c0118ea68a07123424a85a10e4d053e2108dfa812f008c00d8097005a053c6268efe89e3066458643ad805a05f41d68182839307248ae44e79a3a164468c44758216) (ReplayFast.packedGroup 6 0xbc00d8023005a2fa406a82e1012e401c0118495019e0b6442a409d81aa025c0258421013a03b4182868502b605e440886b304f505e65c483f71719056e18283f304de10841df833f068a0d245c482d7119503b606a826f012e012c210815b01da05e40c481b1067e2e1c1fd8b6483632e241fd8b66831309bc08441798842073419f8b8915ea09cc5bd40ed81aa09bc0ad80970096108407681891b820fec6b881098036008c4ca40ed812e012c21083e8813b012c04b869501aa108404e8305067e0fa41738dc0813b19e434a80d504de025c307804b0842006c01680ed02b602742a08547090a11fc08b839f067e20440c486b307ee0dfc67e83111b31027606a826f02b603b402580970d2a06c4210801b004600b40848545022e02740bc8189067e07365c38af304e62de20bcc421092a05e41fb90c31b8e304c67e8d9908b60c4448841899b82306c1398d9c82b700bc00d85d1049d042633c869501aa09bc04b860f0096108400d8023092a3edc1cf833f10220e44359837f0e1e24a4084838d013a37040ad836881db19e434a80d504de183c02584210036008c24a84230a7214fc29e8fb7013a0e7c19f881107221acc1bf81090df624cc0768960821310842118957125203b61c6840c81ab025c307804b0842125406a8109039a03b434a86790532062429c85290a7a3edc1cf833f10220e44359837f05aa0a3446c42d5884217cc172836283130a6434a81b10312235c2fe85f312aa259c387844112ca14bc4b142998cf21a54182833f10221acc14c86f911c10a6664783ae83131a543548421031217f41d7829905aa0d8e31a8dc085ab108424a817907ee430c3198dc6853309743078421067e0acc19d839f0532444416a41b18842108c5c9833f03610b961c5838d036224944958441124d062634a8421003600b4468828d11b21514444811701ee06241fb8cfc851b1bec7df88e0831310846808b3b067d03b608480d51f7e03b40c4804a839b03b447580ed11aa012c0e6818912a617cc3128946839b03b408488d506c6243c30a89430cea035430784270842108c34b8e2b07da1acc4a38fb90b4a16fc3ea88251f8e252c33c88110eb20e7a084c0ed00960424234814e836310842118dc507ee376a084c0ed0096235438288dc81ab03b404b804b0842008c24a81b111aa233408488dd051a1c1c46c900701a90426025809701da06c446a81090d2a233421086790df20b944708b870399042646688d50842008c24a810911b61c3437a88d911c238bc06ac0d508310e4635c8640836303b402583b3072223f41f7846903610fbe02586f912161a5c19f833b17c10e461d980ed012e012c210839107de062434a833f05862e1a1f7c0970842008c24a869707de0cfc06a8b8705822c921f7c3ef17c10e46076809700961084011849508d2106406a84c50722265c38686f51302401c4ce439180960e4438086ef200e266a262c04b129e252c37486ff12a6401c49f4469893e12342fc8618883337241608cc6876703b404b804b08420ecc43283e987ee37221d9c4211b822194025842107f635c4025870f0c7e0b942bf88fe86d30fec6b8417987ee0fe46b540ed812e127c24e848d084a21341b480ed02f2103c1a2833b07c60f7420c417981da0ecc04b804b08420acc0bc86351b3105e6016884d01da0ecc1d2849d076e060404b8421084605e46e28d3504460fa4234838f197511a626180690596390c47c816511450fa61ef88c482f30fa442680ed07660e941b480970096127c24e848d084a05e420a833b07c6106636284ff0c3105e6201849f091a231416186190bf205e21f4c0970096108431a8b888767127c246861e81db21341b4809700960d0420783b9075e183c24f848d0842125430e85fb01da0cfc272839e875f127c24685f90c390d06213842306820f8c2f580ae874321f43788884873f01745cb43918e021c1c4bf438f80461254068430d866a39ca146c8dd0dde2382108c697039b1acc40841b1851a23f2084c10911b905e648186fd120d042646a870111b5025e0258421012e04245ce81d082130ab434a80ed8d2e0a1204bc04b084205e404b86331731025e21081790036025c0768f5f18f103b6319804a812f025c2108ddc812f127c24685a7012e03b2083c03508b6222c486897281db10846d14097807e425c0838297012e123416f81e5093e073405485a700461ecc0d88f390cf2204435c86b302120e3c1c880ed0c2a140410841b1820e0a5c02582df03ca07340d8861522cd041e210804b02f2025c24682df03ca127c0e683e9007e169c21184190362041c1fc83af17fd06c624f848d084a187414286b309fd041e05687390ee21cec3d986c70152185408383a1073e0ecc1868373037606c220cc421009605e404b848d05be079424f81cd07d200fc05485a71e7219e440886b90d660424058873b0e721ecc3b8838f072203b430a81b103760ece210820307662ffa1f4cdf10b2e35ea1d9c421084645641d7cd771af212e422d87a6839b025c0bc849f091a169c30f86190b9a07321d6c49f093a0db441f8410839b012c0e683ad0282012c00d802d0bee081c29c8545099d081e1038421075e30821d6c023052e458a1cbc39712fe1bf44c041cd815210842b681b90656229c1888d06812f05e424f848d0b4e))) (q (q (ReplayFast.packedGroup 6 0x47c011865b0b3a266208fc0ed1109008e20484030716084c0168539042a1274106817d06da1a54011852f02660d3412a838910c2047c10f8852823f00b400d8113093a05f408f88c1111a229c1bd8914823f00b400d8113091a02dc24e817d023e0f340b28848823f0bfc458889b110e22d41ea8353023e0ef43498e4c829f084c016801b042a044c24680b7093a08340be858f1046023a017c04b005e006c011802d0e062fa208cc4591c15025e04b886481f3025c432804b10fa1bfc076802f0036008c0168be900961bfc047818503de1274016820d042a05f442488851082046407c88608233047c3568395038e15a48c3408f811e084c42240f987c60e22076c0ed1102012c374887c81db1b6c02580ed01f214e408c80f3029e2474049852f0a8215144bb895d112a10ac1a989890bf217b446e8143131d03ce29c830501e5053e375804a82870214220814282331bac4b640f98dd61bdc4c040f38d2a127c24e801b005a151433f88110d8a0f741d18e95022607c2076c09700961bac4a74097812e220206ac961131a10ac4b840978e0a012a049c04b0842024c13d80ed01aa053c08c809702b603cc683853901f103ce0258097050a09ec08c814f0dde24740d880f3112906c6076804b01aa025c049854502b7056c4a9894f0dda24fa04bc0ed0cf2046413d8185012e127c24684210036125436b86d111560cfa08cc14f01da09ec0c2801b005a04620a7c0ed04f606140498097009612742468421003600b40a782e703021b5c1df80bd013a0a340d888eb0df623ba0d8c01b005a15140d8414f809603540f980ed0d2a0c1433f881101aa09ec0c28093012e012c24f848d084212544a9894f0dda24fc0a78df911561b246ee40d581da09ec0c28093009612742138425005a03540e7894f053219fc7488181029e1c0c49f429981da09ec0c2801b005a0a6408cc79702310a6604980d5039e243c4a780ed04f6061404b804b084e10842128491078e3a4433e82bd12710356076809701a9073e076827b030a006c016829905aa14fc08c81cf04f6061400d8299005a03b416a853f0232108448e82bd12d90b5616a827b030a0a6400d802d0222073e025827b07320a640c28093084237740e783cb0c4235ec15583fb1b910b5613d81850532006c0168111112a2474079c0f305c90a66076827b030a012c24e8427084a00b433f8e910302053c382870f1301061e093906f03e1053e076827b030a123400d802d0a8a14e4089812703e241bc0c340ed809603b4049814e82f31274016818102f205f2076c2d501da025c049804b0dae0efc14686f511d50a36182868504220efc47b40ed81da09ec0c2801b005a04643418093012e012c36881090d660a64146893e81db09ec0498097084210941a4890f06aa19ac36b838b1f8e209474c83d101da24e21a4c04b0842109437a80ed04f6061404b848d0842006c36b82e501f2073c05b8620839f09ec0c2849d005a0d240c081cf07510d260c2848d0842006c19fc0b7013903e64b880f912410b9e34286b907561b4a16ac04b04f6024c4a582d5030a025c21084250dae0b9c341850d067e0422173c0970dae09ec173833f877e23ca173c96b030a006c016891b023203e4172c4211a0d0b56387897e857b03e468342998532261437a897e85331c3437d899a851b1bcc4a9427b84f60a16049886484f7012c38288451102025c36b83c310a5093e21384210cf6177a103c4270842177c2fc912281ab19e47454093812603541278213040e025c02584210dae124445d4093840e0354127820d042600b424e817d04f60f8c246801b016e08542108093081e0d84088809c812703541278213005a1274106817d040e09ec1c2848d003602dc10a809708420b7c142885310c22154424884105e20af417f8165109a08bc5a7835b01250a16176885284f7081c04b86d701aa093c109802d093a08340be848d003602dc10a8207012e012c21084911176267441186f1022614e44cb424f84f6093c10380970096108436b849113021bdc4ce427b840e025c02586d7072d093e10380970936012c21084911101081e06a8097009610242108dc90c7637e20d8c5390225061e210809c81ab025c0d886d701aa06c404b804b093a108400d802d06ce0ee41d383bb076a060414288a10d66061c804811883ff0ee442941cd876a39aa0d8c04b0282035606a80970096108431686331be5068e0d081a30822420c1ee8ab88313047c0ff41798b020ea2084c01b005a044429d811881ab123424a91b30a82139204ec47518f5025e04e80970c1e127c2468421092a05e430c81b106da17dc06a833b073e430c20a40d5893e12340bc86190b9a06c404e836d0bee1a5430f80d504de025c025849d092a20440e683a50d8a3a948618109040e0ec42a28188839b0db424f849d0e5a1f2c207418986da127c24e83b7074a1b1475281ef041a220442d8841108a062442441b182f205040254189823e117a0bcc853013a035413780970096109c21084230c2a0ee4186817906da1cb4782838f0bd61064301890b0a821bdc47f4179812e02741dc830d01aa09bc30a8427084617ac30040ed8d06143204ec865013a025c2108dc8813b027402580ed03e5056e0ad899d0df626020adc7070dde2612076c04b013a03b4383888081db) (ReplayFast.packedGroup 6 0x2a421f80290c6e375c59c8cdb044f09846dc41cd815210fc4d08028826b18dc6ec40298c5e00a409a8227192a00a409a82270c6e073463942c184fe08ac2f5881a839b0a2c5058c3105523e6c17a83df0399089e86680991cea336c6fc8f6f064d04d60148135044d0a1601d87ea826b18bc26d8e750269089e26d8011044d09ee3079170847312cc2588df8826b02fc167893c813f09ec6ec83f91b85012e26b81ea808f019422d84b900762abc0258b150fb61f6409d83570f8a41142178809088500a61428bd305aa0264170862f005236e402384b108fa22f41608dd7013e338411c8d1b034a04d46f242c18b5e2f5403484b9083a088c73082c10e821ddc3c4829b06e6191468d80431c9617043898d591bca035c2b181a50301011e6fc8457008e0bfc6eb8297064e1f6c3ec83570f8a10bc35785af0bc2206a193c457097229f426f42ff8c7e388a170c2d505c20bfa192c63d1b910b8626d885105c10bfe66d826d22d50b5616a82bb85760b92173c13b09ed0b5617382d505fe45ec60c42ff8c5e375c04780b885cf136c65b8db9002218f46cd42e5859236e2170c63919b90b5626d862f059f004466d42c98c7236ea142c155050a0a667ef8bd2850b05541428c6b17ce019426d801104c23112142c2851db60b22142c099050a0a6215ec06904c10a6645c806905322abc2cb82611b750a663ec828d88ae0b3a142c4db002109ee1fa872284cb165c6fd423d847a1d02131c6371b91095631f8cdc849f18dc60c42278c6e31ca108c6371b35026604c8d80828b063c69241298c1211f42eb904f0cfa0a5c1b786a90a7e39fc52b88d3054a0c9a04cc211028a026426d8129016a32c200dc01b1cdd087e00d8262804b006c01241f580363f320f5c01b094d00c600d8030828b35b431e8211028a02640f581f508f625d431b8d6e83eb07d476f87fd1acd0856144826d055217447cd82f504fe39220e8d055178105166bd81450422074422b800684230844631409f852e11f41ac809e840f0b0410341c1862211ec71281c1141904d61888ce1030a12c414b847d117a027c81985af026a13ec2e08c07000508460e8814500923d7c57b420786ee15540e28f090e821d7c3c4879d02e907fe1bb80db128107d676f8d6e83e70b841ce41eb8c6e2ff20e8c0991809073e14a87e88383142419541b58072019422d861b059e1ca4045826f05ea0bec15f8eb91ffa1d0c3e490eb0c4a28020b7c18502dd068e01c87db0fb21f741ab8721085e10b4045823315dd04be0c7816e813336040a2809909b60044658806504c102660a28099025e2bdc1138b40825f068c0a282df1b022d7c5b18c5d025e041c655412f825e05120d1c099219a359204cc0990c6635fa04cc099028a360422d84db002218cc08a8c6481332bdc0a28d651e1e12cc15785a7051630c42e8860d0131055631b83ce8133026412540f989f203e430041458c6e35b2097c4db00223602094c26d1009044e0cd90a8822321c4645410989a24362080c03b0861038e00d80e300a245d40be83e703d60f6c094812f1e0e0c9408840ff839e373422e8c148007040400180fe8173116c63340af88ce4092049d1eb1115023e11e872a809712e45578f8f088900b6016845708ba309a016c1f31c05008e14585de8037012c049808f0046006c01680b910ca216c057870b1c5e21f442485390cf2151443782111082045c19d80f703ea3ee42ce8b348173008c1828685042202be025808f02aa2192049c04b10ea023c3878864811f024c089808f06c20d04207408f8172008c057886f0d06023c08441138172008c057886f0d06023c1da81098842006c212802d10da143205cc023012607fc2094093812602e402586f710e9024e16f809302c2008c10386830422221205cc0af10de023c011849f091a108421286830a1a04241da90910b4e1b5a047c023003600b41dd808f009602e40a2811306ba068c74a90210822045c1b68487074102e605c887483470eec24e83dd07c22ae205cc1d10172023c01183bb040e06d434181c1093a012c0d186f306da21f20e8c023077602bc44286b31d1221ba05cc08f00460eec246801b0172081c341821503a2221210ace9b0825081e057886e83e71164617408f80460eec0c280af10de023c02586f71d121acc442411380460eec109814506ba06e2057c0231d72024c02584fb110a074443a86f110fa150408985ed015d074637b804a839f116422b8c16838f0b0c1658cbe8363010c36541af89423eba0c3c1ef111d05e622c8fa482cb00ec816415b883a06ba06ac4db01a9053e0858b768287010421741418bae241208fc4cd232103e6132844680130004004403d807a46b2079c4c722dd03b63fa893081ab183c2a840978d322c12017c039115d008e440804b028200bc29c809706da1a5401180ed012603cc1d6841106760f8c408867b0a820352079c02f0a8200bc29c809701da024c07c80f3146603544b889210bf217b4297854511c2264c4bd889906a2050a07cc023012e00bc1b68ea50d2a024c16f816103a2047c29c814f05da044c017809707c6008c33d82071d2a05e407c8844829f1a5416f816103a20bd4152824f0225047e29c80930bf2044e43b886b085621ba07cc48d003600b429c85450226061c2fa4023812e03e40178539029e)) (q (ReplayFast.packedGroup 6 0x5561638155087e001c1548289009a1744160824c82db1744469413f802e405a090c60d034d03de305917e81b346d46534007800e00a2031c6f1146500a60148bd2807f0b7c0f28fa2800f055416f803f01ba001c03180939e2e01ae22b84b90e661cdc3e287210f7e41048bb90ed1fde050c12c835b0b4a19cc7cf4063800e055401f845714a60452003c03f00d6018c01f806b1e2e055401f8457000e24343ed895f155d01ae01f843f013201ac78b809308ae12e40328443083a1ccc39b87210f7e45dc8768fef028609d4119812109da16f457782da80d7055401f8457022a001c78b82df02c224343ed8aaf1f4605b201fc15505be00fc03580d9111600d4032845b09721ccc39b890d0f8a1c843ed90411faa022443d90b9024204fc12c82770f0203dc5f184f30a29036601f8da305920362045ca53196d01ae0358155007e10fc04c808b08b612e444581a305c901ae6d1803f80d600fc87c40f58c7237ea035c0f500d6116c25c83031116068e0328eef0e6609bc3e290c7101901ae07a815509b601ac0f7801101ea068c76f8bea80d7107421f8099036a473c23c85cf095e10e400981d305be01647d1801702462fcc4ac8afb186a2fd42838eb500d600f43cf80cd019e2fec3dc80ca836b256428840f582aa136c07a81ef0022331a0b9c2650f4d03d60aa843f013203d422d803f097202b439d87330e3a1f143fb904082930c440cc800281ef10743a640df862216e206cc0d9181d02e64af809880d706ec0e5896f17f501760ac8bf2805302e4317805d00d602a421f8029033a026c787916a817301ac054843f00522d7422a88970399026e0ce8e8080d7037c054843f0172115422d8457005201ac6d18d071842012444e89590be2331c6e4826f013637e40a480f6813701ac05c8457087e02a4014845b18422564192406b815210fc05c802908b618bc0358959017202a421f802908b618bc04d806a81ef1f9407b8e5f103902e605c805d015210fc0148871033a05cc78681a38c5e336a0b9c0b900ba02a421f802910e20954660411d833a338205cc0a9087e00a402e819d01723c3415d40f592b2308205cc637057a366a035cedb186d0176054843f005218bc035805d01722d4c06ccedf1b7102e605c805d00d633840d580df045e03640e08d3a81b302e4021805d00d633840d5841d01b603647ef826d1bca336c111837700d207e206cc22f00ba026c03540b980ba01ac06f8edf1a3501ae317805d00aa037c20e806b20ae3d7c8788de51ab230dc68d8db900ca00dc06c406b80ba01ac76d8d5880d7017403580db017230dc6eb80370a3243346dc40b99db60172035c05501be33fc5fa8d1b01ea340c1bb8e7519f2088c05c872b0f120a8202ec0a9087e00a402e8d4101be341c25c841d023a01240a4860f02e609b482b8cc71bba01a403583771b460a9c4f7838705aa27fa0b9c05d01be341c6a0811d064a052602480db1bf208e47ef80f51cea3c446e48ddd1b46061418883770086088c3ab8cc7112637dc2aa81730eca1df438e87b3046e07cc14d411d80ba3084317805d01be341c01b80651a8210746fc8e7511d2368c06c8ddc81ef010c02480f5230234e207ac1ab0ad5026e738809b057102560218f6680bb02a421f80290c5e0172045c959181d017606f841d00ba025402980f7054e39d482b8e811006356468d8de5030a122c24780db023a30dc0458cdb1f4603cc70f408b80ca011406d82df083a03d41838e1f208a10bc2ce84fd02921ca47ff808b027a3eb419f411d81be39d468d804501b6200c247848b1d02061402982a709b62d241448cdb1776387c121842f0b5e234c4ca40f7a2d639d404ac0df042202546738d591a5e0abc474811d1a75025610882ff00ca017406f841d012a346c6dc80db03462abc07b8cdb1f460b8470f40f7883a01946dc803b0691025610882ff03de10747af8f0d11d2004c0c281b501b6025407b8cb71b3e3e5c0798db681ef01940da803b055e23a47af801301be107407b828d1f2e03646f1428d998604768a18311064627b207bc0db083a1554111871f02b5025606d80651ebe005c15784b30076017407a8307208a10bc27d84fd0b5e0d445c0828d1b6e1ca43ec851b0c663ffc557861b1e02025407b811c836b3d7c00988e9055e037c67c8d03036a328c0e98417109506d601d8307085e16bc0da4211889245ac17f83530682084406d8065007610741aa86371baa330447491251b860afc1934355883a019401d855506aa23a46e18359831e036c11183770e2a1d84464435581b600ec28c43538682084406d83518076019420e83499ece0cfa07ac0db00762eec1f881c5208a03d42c2434181be33fc31f8d1c867f1d043e388e285ff0bfc4ac8bfb01be0cec06d805d181e30dc78688e9030a307419f8c351f460af45f5433f883a03ca19dcd1b1fbe2fd217fc6371832037c67f8dd71b3623a417f8dc2864f0ddc111912685ff0c4424285d30be10b862c88e2281c3414c07041cd88ae116c61041a78abe07aa06fc62f01be02a421f8029034e07347868959186d073631780a9087e00a40e68a55096645aa0e6c62f01be073461b42d5892237ea06fc62f039a02a421f8029034e12e402e8f3305aa21c48b88e8101be37947d18df91ab2387c2aa84a30f222d446dc42d580ca) (ReplayFast.packedGroup 6 0x7248e58253041203e2015c0b905c21f7c04e829b0fbe17447d0887f00ae46a419680f70422163c106802b05fe001c15e80f500c711b403140f78ba23e8402b91a9065a1f7c766887f0cf20db40158863081e0c3436a834307c2195c07b85fd0be6046c0a840ff8856106207bc2d909c6234c11b82b901ee14942f580ff01ea180c003854104ce374a07bc46d025a0a14520405780ae0b643ef85d11d9a3e8443f81a70cf200ac36a86570d720cb407b85fd0be604fc0a8c1c702a104fe0d3811b800e0964225852f200903de0d384e311a616b411b82330a820a14872409d81720a6c2e88ecd1f4202e4170887f013a069c1088cef2352084c106824b1f9605fc147828105aa031c201882305c9039e31a8dd0818f11b40e081fa813b174476680b905c21a5433c86a9013a33bc1258fcb050217f42f9844f01ee031c431840f0a1a0d0c2928259000e07cc4d68213041e1522063c6cd080619841a680e7041a031c31a8237023628aa063c00704a9027617086790ba23b3404e81f10daa092c7e586b90bfa17cc2278155051a377a04ec5d105c219e434a8ecd1f4202e416c887f0d9a02742fe85f3035603dc33080c7048e001c31a811b81fe371a063c51d0895027633c84e304963bc44698237018e0f040c0823313661504142809d01fe06aa07cc13f1b8502e63ef80b8818f1ae41d586d481730b84154828b0baa17447d08a0b01f20bcc06387ed01723b9c08d830b1bce08841968c971ab643fc6fd40b985c20aa42e880f9018e0a2c17988d31d9a3e8410a855b16e202e40c681ed08da13e205cc007017232420f6c46d089a086429181ec831b09ec12840f985161754204840b080a046c11482dd05e9031e17082a9051617542e88ecd1f42282c10a82f30fda0934773811b06160cb407c828b05e60afc0a887ed0baa046c11482dd07d61b5432b88d3018d05466f0818d049e31e462a8c8d18862f9420d8150849f036405580e181c21cca06cc0350082307a063c007060e21fc30185eb050a08640c280c701b2093c2c88c92849f2b4437c8adc81b331ec22e8be6818f12f406380350aa5031e05587331c7a031c06c8cc2818f22940638bfb038a30d2126c28b0552174476682150ab609a427c845508da093c64580b90499093e003824e84d30a2c17988d3062a322c05c826908aa11b412643158516001c134830788da093a134c60304d20b741f5824f04330a14226853504310bfe1088213041a05fc50882e5937e1bc44e142e385ca001c17142e59b8a31bc6198cbc85c7371c6388c33197d0b863ef903f18620ad414d82db8c6a18cc6e842d58c6a0b266e880071b9d0a6e6ec863705350b0629791948413237c23b8208857b18fc15dc6a505730b6420c8b0913910a6e66b8c91186637d2146c0071bc105ce0b98417014e07aa142c52f0a821132120c48b1621039e073815d048106d60bc81b484f730ac6f742118422291c3788a4280c7018c517427788a6156213ac45d0509099633a8314839b1c140e64207867a081a07bc5c901ed081e1a38492822f132c7ae40f581ea081c08b40f581ea380c2648ccc840f081c78b87bd0e66380c6668d49142220d2103cc75190a31041038c6e84130b8c50141ab8356287a09fc1f1027e098c0c08183041216d438786f7144d098e41181b71365096670682559c0218fc6e74251991204546f7424f9c0237ac61287351905093664081151bd1091e70091a31bd5090e32586570da9090628f8132840f081c629423f93fa27fc3748a0082f305e412082431c25006e18d823f048e006a0bcc1791c2d090e2ca8d868483165c2c88d8e82fb072c0be42379baa16446e8423394421be452342118e121bdc52741fb9e4a3dec1a641f993fe27b41c989ee834f069c38586f9149d07ce0d18de0820f029c08341cd8dd61c0c56b41c18d3644fa0dac5a313f106ae37c8a32834f288c3788a2680f301e475041a399160664688418da3b2322a0c3cad9221105e68998d9282e71b0c1c141598efa1d44004415593da27bc1c689f08287070c0cb8092825309040674117998a37146ed8d3d040e37b2083c1b71046210a07ac4bb097e3342070d1ab1aa1006e00d834c81bb15541ac40b9817237c206ac68302b21ae477540b9a2be0452049c59522ad00ae0a982b3036a00ac128406b83563c32023c057022e0dd4070402983ea1b52003c02900d600d40568007008e175c014806b00ca116c25c87330e6e1f143908b1d208101ae317800701ba011c3ef8c36808f001c04982df008e01ac0d38b9f173600a4117810680d7011c05f80dd005230842f2802901ba1f3460c4047808e13bc0358047198e03d4049406b808e00a4035803508b612e421f8173013101ae06a8047812600a422b8027058e024c22b802901720454003843f02520b7c22b8029004e01ac0c28007127605e41ab8fef028613ec2d78047155e42e42cb8187031a3472023c007045e1f74390804703f643b2035c029000e08bc0358fd28173024c01480dd17d6437c05c4129a0be026205cc00701ba115c0148027186e2abc82f843f017103d682f80068127024c13140d581ba3082049c02901ea035407a8029000e08bc31b809281eb093c06ec00703460a2406e847d0bae04a206ec1a30052055406e80f4836b0c840d48ff2834f2dfc01441a384f6)))) (q (q (ReplayFast.packedGroup 6 0x1e405a80f3000e18bc76d8e0a816b01e431780b5198e37e40308e7504c2368a05ac62f016a2cf466d40b580c202d47384137929a1d5207ec1bd1e4e3d6205ac2a71dae089a03cc079016a136c8ea8df901fa001c7b28dea816b01e405a412b9c8a2d4205accc7016a31ea07ec0d71bf503562c78185040901e603c80d501ee050c00380b701321f7c23c811117e63cdc6d48ddf09f6343c05cc88b027602e205bc00720be36a4111888b0e761c7414e82bf0e32377c5a880b71a9503de317813e816f072c05b40d580f20794317845309aa01dc2319025058e0354291897881ab0a540d1407b9b722df4445407981aa01e403d862f01ee134c66d84af006a118c0a08f350866044465b8ca30026330c111888b089a0c4439d8f4f034503de03c80b500f731140f280f70c1e01ec0e0825b0a16062464b86d718ee06e41b286c9138103de4038b19192901e603c80d58286001c40f8cce80f30794317807902220b1a03cc4bd039a12f42308f3512ea071c85f84fb11161ccc39b8e3d0e421d441e280f700f2163c26e84e7033203f409e81371172072485f85090daa19441218433002e00d479a8461087e01841848f1f1fea0f640dd826f04ae03540d181b714f61a845e6832e80f311844ba81c702563cd485f85090866005c0e485cf097a03dc36a82430ca21ae445c888b0e6638f423080610612030c15f81bb01aa053c0db89bb0a7214ec304807905e204e2095c5cf08c23b340958828839b325466d8035237d07262e784610f3e0904095805c80e301c470f41c7988a07060158c6a83571fb410f41a388c642fc2e7880e82e70e0c36081728313068c403407b88c6134c40385210b3a04ac03d818903ae0ffc0fd41a38bae0a2c15288d2831b10240e58bbd0d2205740e9801f21d102de71689e1057e0dcc06680d3003e311a018c4630db201dc05284b100aa43c481980b71ea200c4418418989a6167440385211106004c00e86e50b89060615290508237046c0bfc4d500ee148c290812882fb0abc2598f5f017601440d941599c7a2ed20a3c37d028d05462ad82a518621744145897c820b1d341a74031820a00c200ac0151dbe24f200ac159127a05447b9801482b30b2431a815082ab1b1c81f41518a8637620a4c1a9104104fe0038e0a80e3164c6c8404f80e21194141804f08a214ac09f8aea8287001c641413f89161132096cdaf06223442027d0bb0916013c2328ae90875039e2388b6a81c3038416d405d8c16183402e40e181ae0b7c02c80f70b9e3b7c31984af0dba03840bc8bb7185a3b5c3ef8bf308f20dbc0888c8b1b5e3ad4284843903e60cac6888de1103e1e7c36a80170622334c35b86b914e247840db40e181ae18cc36e80f70b9e039c56f80e1055a0aa46f0812d05e242445538acd046a36ba096ca9d15ae19e479c86d5159a1ae41c68ace81c3035c36e84af01c1044616f80590b9e141c23c81078d321a542ff40e79862186c15686dd15be2b8c07386fd05e22b846d78aa71e7208d456640ff8072032207bc3d310fe1e7a073c1cd190e2b5206bc0d70c66039c07f80150b46165407b84b3055e1b7407040f781ee03fc31981071bc20fe400a85951916065c08880111c023f4c39c877106024562088cc8b032e334c7e9876f0285041e31980e701fe16543198107035a1b742639049034a344421a8d50820f03dc00a85a301fe18cc36e81070022044208dc46d204904462ca8e0102221b9c74b84f482230ab45604107991630cc66940ff8c6600546c340e183d22b0206cc3d30dc21af40f54015802a035e3198e12802b18d43198dd10c6600546f880d701b2417c0888de10836456c26387a10e3a35445a88dae81b323a464540d7802a18cc0708df104da036407f8de10152106c13684c7185a3804032905f1b5e1f9c6a881cb020e153c77481a301623b7439d80d70e3a302a083c1cb0446056c8c78ce90e7a0afc06b8b0d01a6061424b817c81ff005431981e501c237c413682ad0e32417c8a182bf05a20b4c5db8e01185a36bc7628459044a3b32070c0ff03ca18cc00a80e11ba228b48a182af19150386319801501ee01040548de117723f0c50880b1057e038207fc0150c6607946e880f9945a0ab48a140f78c6637c207ac2bf231d03ce0038dea81930c442aa835906ee063c464876502b21d82031c45d0f79005631a86331ba20b7c0f2801500c612cc0358f0d1fbe39f40ce8f5f006618cc6f08daf1be2106c0648cd51a26354c61780610249032666980c91859037606d80f28193131c03080c919ca088c1af40c9883603746a840b99e160522031c95900c5027626581c510ba1d2406440638c66322c616881f19a5015e807874910b900ae0308260802b39d45ae80b905c200ac15980570fbe0a6c43f80150422069c109820d23520b948548a110c7e0b8c15d8062802b185c43f86790daa1ae435b832d02a202741b68015081e07d41f084d908da18fc16c82bb146618a4502409d90fe18fc11b86a7046615040d5405785c200ac15986170ba202e43ef829b10fe015c10881a704260b9431981f280af041c43182d910fe08bc0f7867903e21b5428686b90d6e07d426c805706da11b420783e1013a05fc109820f01ea18d411b40f593a2268c51a8189141d027616c81b7104626bc4de89b701fe26d202bc69504c6) (q (ReplayFast.packedGroup 6 0x50c0b781b50132015482b812e843f231c00a42199b5211646074211837a084c0a180250b760ddc116412f825e07c20cfc45900f9018e0a180630422067a031c4c90286018c01240f1836a3d840a14095844616ec022841b0eee0d5c04a823b01e23dfa0a2c195028908562d0904284271b240db421186ee155426480db031e14dc8258765001e41620d4c64d1c5106060d48180841f0abc88640df854a037a03cc48309c1011e18f8046800b0184096400189960b2c8e08005000201e2106cefd06561a2c21e406f9f82120c037419f856207c20ccc3390331038e0d080e2831b067c0c640e18ad20382103c335040d066619882ea80370c1400d40e3814e038a096c4cb025903ee0cc811509e23c2c07d420987ea0ba201cc03900c209cc39f412d8596397464f406f89d2012414b806e822f088c08b4007800e04b20f9c00703e508060038bc283f7001c5db41f1800e37820f6c007178d07a60038c9083cf001c5e541df800e36ca0ebc0071c0907360038e188393001c70e41c7800e34520e0c0071ba106f60038e14836f001c70b41b5800e384a0d8c0071c3506960038d888347001c6f84189800e37d20bcc0071a0905ce0038d1282df001c688416d800e361a0b4c0071a7d05660038ce4829f001c6aa4149800e34b20a3c0071aa5050e0038d508283001c6a4413f800e380a09ac0071a19044e0038da681e7001c70040e7800e381a04cc007185901ee0038c0280db001c6d8404f800e36d2014c0071ac500960038dae803b001c67b401999a6001e31b80290032001c45c401984da0f3a003c029000e013411780bf0606013c03d85d105220b64242806d23322d542a68019003a407401282b3013e3d2c0f889df1406198c51182c5059a40a203dc029000e0c0c14482a90ba23b34846822b06061744469802904fe01342428622809f00a426d804f002a02640738006809f001c1818029009a0a241549067013205b44ca40078c6e18cc6ec84bf022605a40148297009e04d408980f3000e36a46db868f038616dc03d8fd2826b044c25f8169026904f635480ec826b18cc0038b470051013e027811380520a64181404f8c6612fc0b4804f1b4903ce0898c3301e6044c25f804f02d23582089c029060604f47ef84db009e044c06b8134827b136c02783030226035c0798c6481f70c44020800301f610ac00581b0827316747eb412b8092415a090c62d1bb1037e06f82fa80c71554031411b87da09e2089c0f300523dcc04c40f786861d6a079c02909b6256400a404f81e6013c07b40f39dbe00a206fc4071025013e0278028808f13ec02340dd86ee1d9a063c085133d02ee16f893c805318dc01440b7828e044a049d0db0b76170203dd0e30e6500a60148b4a80c707143bf40318966028c26b812103ba1ed42f18f4901a500a601483ce8057065404940298c5e018c014803103ca00aa038ca6d018e20c2015c02b000e117403d80711c16026470484b3055e3d7c2c98275217202ec00980510b5e1f840c28d0f0ee604ec76690cf040101c603d802b08ba106c41881bb016e3a0473a81851c3e364403890b90fb21f848cb87731ab208040d0813b1a35031e0f38337018d02de7e182bf00f600ac22e80b7055e136c0da40b79c3e36446dc90b9130e1f6a03dc02b097a001c20d8871016e01ec7058e091a962684786806b0aaa343c0c286051bbd02de4388e811cea2ce415881851c3e35646f280dd1a3501ee516807b0556450a03dcfc3057e28b4205833700ee074c438802b097a001c8d8841b00f602dc15790d2816f387c6ac8db91bca251468d407b90e2268470f8d590ade36e2015c1df09ae001c8d8802b1eca382c25982af1ebe02ec009805114da202c89581b3080e434a015d03b1f2e382c0098f5e805300a4018802b0c5e336c21484db01ae3372015c03108ba00a4030806300f618bc05b84b3055e00ac06f903f1e1e282c2d386850ab6183436a40df9aca31f46db40b79b2231f470f407b8c5e01ec73a8b3901363a0470f8d1b02de356203dc061083601ec786819d005636dc7c58d2e80f700ac6dc40298062018c003862f00f600a466780f319b500a605180b709663c3c50585d11862156c342816b005102de14582a7000e00ec22e8e0b1da2234c2d7842f02b21eea03dc8b9005618cc6dd4063823618bc01881e501be01ec05b812b00c504de06b8e0c80c7001c04c84bd2342018a095c4bd016e3d9422e84db02f21ef207cc2231d8e3c5a05bc0b7177240ec25e842909b6417c07c80d700c63c5c39d871d1b76356c5a8826a80f7001c70584bd00f63d9422e80710f7901ee0038e0b0076117420d903b17723f0c4188e1f1ab20afc0dd8555236a01ec18b91971bca346c3dd82a50291037e08d862f006232540038c8300ee10a426d8ed101bd046e018845d022a2f4a079c2a9051605b476840df81ae325a064c39b047500c601883ce818b0bac1a640b582562efa018c031169501e671880c4806301e405a803101e6136c31780c8805f04dc01740c99dae39c41558de521e202fc7058db9083a0194167811d010235640928d1a806302d403c80310c5e37e47af80511a0e00cc11c82af0176200c6d180c91af604ec08d8d071b46037c6ee40c980ee13545368871207623a46a08df702e637741bb885f0191046e0d2811a816b) (ReplayFast.packedGroup 6 0x41dc1618e6d0f26089a000c00119b5037e0008ca68187000466040c18002311205fc001164902f60008ca28177000465240b38002330a050c001199d02760008bea8137000465640978002337204ac0011961022e0008cca80f30004664406f80023362034c001196d019e0008cc680c70004596406180022cca02bc07f004100660008018809b1b742638595086900de0d6817c804300dc02b8021009a04846eb404d800207048888cc08043000401b805700ce09b400c8b2d0902231c0308cdb1fbe41343ac91c5096e3364010808b00c60284000826d19ba32c4651804d012e329a031c00100ae09b400c806119b61204274846b055a01e2026c00104da31146588ca30326337466181b903a20fe41888a6f14ce12d41b5820a804312041878e4705120134154802101be092477c40618002015c13685b080af30e402b862d186d015e000809902122faa029c4d103aa167c4c5912500ea33b416b918d0a6604e201bc631006e18d401c8e232222012631a81b68073000431a8cdc806f18d461c400180720002015c1af03d50006000809c800b0bf46494001800200dc0158005186a01bc6ea402b80c200dc00080051baa40f4096400595ca00da000c039005601a40028037021e2bc483884ad000201842648569017e37246b6841b21a21d047c587a31a6e153c05e4037a3aa00aa000c0390002001404c8157038100060008005021e0122000c039000a00040cd8c7301422f9a002c037005600143168d92800b41ac0024037800a0274024805700a6018401b90d10e8207dc81e802b030a06548868ce10556377404a8d9e80a7001404e8049005601bc461404980723764316802a800b00140d1809d219a009403190b102d9001604e809b0092014c04c80050049026e264805700c605b420d8ebf0286070c04e80a3013602ec05981fb01de02fc4e38177059627ac07b83eb035502ee031816d0386030404e80bb1d02070204dc06302da070c04d80c19e56009204dc09d0072200c0e040638072026c04e8057099207040a181c500c60264095856703e203cc0c7841d1d75018e01c81c1013615a4000807f00c604bc0d1406380ae026c01580630139026e04d80bb0381026e04e80c10ad2026c061809b036e067401586c7042607c41558409229a0f24093821a8187009483e802a817700ac30780ba818304740d1409d805601a6000862d192d015e01580570c6233fa02bc16f0002312c81e8cf900ae00145fa40578002312c037816e807318c4015c02b043e040402b80391fbe231c10c8d6c8073015c01c810120d6301202bc03900ae02740348c190182082461a40c1842e00aa034c039013a132c0f7802b0202087c25680bf021e0abc19d8f5f0eb21e0c00b8c35184a070c03480c30e821d7c7b08bfb013f11fc82691c502d6038c885409d83de00ac10f80bf1fbe1dec16c809f08260b2c5014039813a00e40e18061022e015a01cc09d0056087c0808057018203f41628039195e04ec3a38795044e06841128d18834312b480d40fd805604043ac80c1099602740f7802b043e040405f8dd5021e0abc1078f5f1fc613a48e28d19030a005c0b5910b0b1e04ec07e80e31aad030623f8100813b030405f80610056087c08081a11ada0abc16587591ebe363c00b847f209a233c8e28ecd2216163c6c980e3013a34920d0d06b020103060d080568057015c0158dd70182068461b40c1843e040402b80c1118e387c8588d908057087c08084ad1a1604048358e1f0202087c0878d911a36070c1148c3721a21d043a2875f0ee2388c7b0802b1ab20de46f242298202087c02b8fc10452382a10fc001192a0404835821e845301a408b421f8002318c08087591926070c7958056842f1d64080c1010335082611e83fc8203015c0de81011dee1d02080c1011fbe23ec04c4101842e05b40e082090132040411e81c084130b1410b816d04e600e4657813b0e8e05bc3ca81ad041207c210bc2290382087c83b8217013108a67ef82af00d626847388f0d013207c40b781a3033a018420d81250285068611e8cae80af015c0d081bd1cea066e0008bde8203040440e81b51ee603ca02bc1a100ae39d40cd42198c6a364a0cdc057207a375c0a6c6351c45015e0008c9500ae00046398635192d015e15480010ba21d640a6819b0802282c6188c9317ce163c30687b7192e015c0a88c568343068401287591b710686012800118d606846dc90c5017e368c6cd8db7058a086460788c70ef635946cf82d903860fd44e488f1140508666cd82c5017e01fc23f90fd05b2086450241a19b7206848358d64834336dc0d0820f030a3d7c0198fdf181e07de03082e7027611540fb8f288343043c67c40e386f23ac435c818307b6420c17b82fb04ba427205ec0510342038c05e4225835a378a0d7c1af044a160a113c273041108962af86bb03d5088620d841d1aed066e23f819a842f1c743a38cae82f71ebc14f415fa2321aa42e3414d8ba20a44240804d11a616b42008ecd0c16188a04bc59502f501e614b8bc505ea0bec0a6815f0a8a0f7c04b8078825b04b46db4101859639a2001c231020210ac13280028203002c39b87bf0e761df47aa8100834b035c0db419b89563edc2e88eca816f072c348825f0336102405b8216827f0694046813e82b7056c0eb412f97be))) (q (q (ReplayFast.packedGroup 6 0x10141a68ec501ca125c0c18373000e1ec201fc00105be00540f2803b03f602da018c00100760a2c018825f02a60602018c001051600ec01882d3080a0be2018c001051600ec8dd905f03961a4416f801503ca00fc8a182f500620d340f3862d040100c600082bf002a00ec43881f30042039401880cb06e62f7c01a9088807f0004145803b03961a445dc803f00e6052c07280cd02660bb4160821d0a5a03b201fc001002a0a2c01d91bb20be1b5c16f81e503961a4401f82450082102c0fd834c80830404062403f800200ec01782df002a0794373905f051646ec36b887103961a445dc8f9d009a0d3423c840b0d52061c0c48015008500ee000803b1eca00fa01dc0150b46010401d80e1036d010600a80408087039c0e4803703d101068ea81bc8077000400a81b105be079409f803b052611b4812852301ae17a42e7804d00020b7c0f2833305a609da01fc015002100ee8ea81cc806f0f5c01040118022000200cc00110060a9c245915500950056000803b002a134401880170032081c022803708fe00fc46781630082011c5f88042808f00040108ba123620f5c58b4043869a389c3548407187e1a040c3404197b237ec64b834d039e30fc15f80f91b7500de23f88cf0002005c36b801509a200c400c82070b42010401b8531015e00e2020c3390d2a1a5c0218bd8806f000402b801909a200c401f80170dae00dc00a8207069a389c35480410b5207f40d486890d0e0e041b8854b0a4a3f0c1768383047e07e46f340418002006400a84d10062389c103834d00ae16bc2d08045006e008402c8dfb1bce364c64b819700822c0402381b880b318b401d405780020064268803100a7000400a84d1040e013608387ce808b0c640004041936a031c4d5403f800213440ee85e30b3611bc06986bf1da500ee000801509a200c400b8019040e00ec5c78453020602bc2338fe110623f0c2988e9702be00842f78e1f1c461b744d389e9010a28ca01dc00109a200c400b8019000200dc00a84d1040e11fc01c83390c8e194c34a87f50046166201cc34d1c4e04f201bc163000100c6000807303b2033a00cc00109a20b4c0ed80d2802f042400040139aee009c6c14003814a00060188019002e0304001800115e2019c01081e121fa0282001c00100322bc40338017018201043ac806f08fe030c010803f0142130422c8e5900d2174405680eb0e6609bc864400180a600e4009801900de019c01080370182000c00080a108b211fc44587170e6616bc3e2803a8003030c01f8631000100fe87e8018800700dc0608019004202f40228063006212ac02b806903c202842668467042a410c04b80950b1e04ec0c98847009a1cdc39c80df022a03ec3908771014e02cc10280d907e6000c043805f089a047c28e852f0bce18ac01f818680071cdc3a8873300d20b7c022841b04e2020c0014057812e00dc060802100ae07840504057803212ac10a9043012a163c09d8193108e013439c80df0ee208141fc8151016500e602b8039003241ac0188019095211cc86084fb00b6008403480bd012a02e40c980b3022e00040888ee10185015e5f98030801b00341a7405385fa0062025c27d05f5010e2088186807f07d43c7403b88b203ac4b49060805f00bc03c802f23ae000201cc0c1006f005c018c117000100be01f8031224a167c0ea802f0236014a018c049007e0702017c1d509ae01d4086402b97be042c0b740298982041200ac0150027018400980bf0c6a016200ac16317ae18d40f140138c6a0582004c0130012268401880370381004e00489a102da00ac01880f70026038c73a8148802700ac07b807f05be00244d0803107160ddc009801506523a8c012827313b90056015837707ea285401583f500620e2c20b83e50586280a009c02b056a0ddc0c583f5058605540bd40099cea00c476d802b005e05bc00981a31a4a00a40a2841b16a20c44092878b0ea21de4004805700f5004e012816f005600540e08017005600c41c582af1ebe004c0e984171096050a00ac04306220b7c00a809904e641fc0748774805f00ac018838b005d00c600b8edb00620692015cedb0056005c01c810903e100e625986cd0c1a0adc30f402b805600e424c90d8805700e42508499002e07c4474804b00d600ac008c01101e500ae07981c111d2068c3bd809908b201940d6816f02da04ec01d84b30146022439587290e5e1e243e28771036e41dc81583fb004a143c78780d5005501ae00b877b013212cc47481ad034601ac56d816d02de03cc012808d00ca11640e0808f1e29012e00b80771da223a40d681b702da05bc0da804d0d62050a01cc017096600e40f882b70096114c7b2846d204a147430e84ff01ae07b2025c0170ef602640d688e9056e12cc05186b10c3a012c035c1a302da05bc07980f102761d8439081648097012c2ae80ef03f613fa01cc109002f0064835807900d6006401c810f041e06cc7af8017055e027a03cc759003101ae00c8039021e02f401c8fdf013a006401c903d1dae0de403580691ebe00cc25980db0176026c045875900f1036e04a841b01be088c06d87590f0601bc0508f6100ca3d4a01cc0390185022e026808a822f18b404b41018d2a1a5c0c381e6805f07c401081ef036605bc0a18f0f005e009207ec555020903de02b809881c7) (ReplayFast.packedGroup 5 0x1c01781b4800f0004008800102c6005400c80070442005c17e80050012004c2618d91002a34940108005006a009c6be82a301f9002600a80070032360401080150032001c1108d2505fa001401a84591afa0a8c2aa8028800f005c00382fd002a00640108005006a003c00588cf0b1e14bc05587330fa600240068e1f0042005408c84c71bfe46146a2400d801a18b4710400d8042001401a800d0c5a00540108d4f08b2351a004c0010042001401a84d101561ce43b887370e42233c17e8bf10e66163c23f8207002a006416f81e510d228cc514800905a600e403980cf0376080c37c8e210ae615dc3a640098002134400280090041002e00a8019002e003c005400981a2002402f8fd0801f001405480150546129401b85568017000400a801905fa005c268820708fe03b44678bf10b1e0084002803501561ce43b8800b034e38346fd80371c45002e00084d107e60bbc0488202800f000426890d906960d14329864708fe1fd40118052800b001c8358007001e002c0024019800205fc05740098002134400a8008801f000400384d1002a15a40078077106204a409880ae801f002c6418007119e163c00584c1083a003c2aa8c63192e06fc36e8436801f002c00a8c5680170114003400989d60be40698073083d001e16f81e517be007c00381fb0002200c2458207054e4554762833708160062003c015028600245ef801f0016415c0f8802f0042003c040820d036a0094003816f10b203fa007c00917be068c00f800b20ae07c400a82108017007c01780550016102415582f705f606f413782bf004a0c4c0d1400b80a200540f880310002002c45981f100a201541368021006600ec007802d00d900ee00a8021029205040cf8168801f0ddc2aa800f230500ce00e8179033e04d2007c7650ec61c74150800f091100c60a781cd03be25140e3400b80023f0c15f8831037607c4028805500660054018800b029205640b480931c59002e1bb8555053e1e2c3c687790ec605c40ba818f001600740bc8e770b760322018c14702e6063c0ff401f800200460088015003e135410382df03ca01dc038402d834600b403e401f803e0042004c00917bd007e7b28000802b000400a803b003e07ec0c6401f8002010c0208021006a00fc00a803b10e207cc01882df03ca072c34881fb02ba0b4c0e980d3003e125c0c1837301621cec38e89e10049010e0008015007621c45ef4041802a06dc000801505be079401d81cb005e07ec020821d0c5a06f406b8bf3105201743cf85390a123a6c0d340418002005401d803103e207ec0108035007e21c40f982df03ca072c34883f30816)) (q (ReplayFast.packedGroup 3 0x2c40158295063a0662001c0010006002c00382df03ca0024516840b00ee074c26a82071062114c143912100360662005c00103e200247e182bf0042001401a8015236a050a004c001000e00bc004800d0016417c089841d001e035c027400f80020014003905f002a0524091803d0039002e006800b0012001c0028015029e077c2aa828b237607c40c880dd02b5003600a814300420034032841d00160024003802f116600142aa800f016a07c2007c021000a00d4111800f02b61cf43c8871f0162059c4f0400f800e03d438c400d80160024003802f03ae04dc00a81410246044409a894503e1002e8eb80068013) (ReplayFast.packedGroup 2 0x8017000d00060008631029a00060018017000a18b400040078092000a000c0011bb100160008dd680070704000c00720d6000c0128001000e002426a820700ee074c16f81e500163f0c15f8a2d08160084002803501520054716871d0e76))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25375 : (runProg 6 (evenMask 217) (s25375,get4 s25375 0) p25375).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.H4 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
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
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1376 := (m.upC 26 0 [10, 58] (by decide))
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
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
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
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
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
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6255 := (m.poolC false [12, 33] [58] 0 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6663 := (m.poolC false [45, 53] [58] 0 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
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
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  intro h8 h21 h22 h38 h46 h52 h55 h56 h72 h85 h108 h110 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u53 := (R u55 (R u37 (R u21 Z2716 21) 37) 55)
  have u119 := (R u55 Z2806 55)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s25375 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3763,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z799 u8 8),(R (R (R Z4812 u8 8) u22 22) u72 72),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1634,Z6784,Z1634,Z1634⟩,⟨(R (R u116 Z2695 116) u120 120),(R (R Z7770 u46 46) u110 110),(R (R u116 Z2695 116) u120 120),(R (R u116 Z2695 116) u120 120)⟩⟩,⟨⟨Z149,(R (R Z4044 u8 8) u72 72),Z149,Z149⟩,⟨(R u116 Z1019 116),Z5159,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u108 Z1862 108),Z7001,(R u108 Z1862 108),(R u108 Z1862 108)⟩,(R u121 Z2977 121)⟩,⟨⟨Z485,Z4402,Z485,Z485⟩,⟨(R u57 (R u27 Z1269 27) 57),Z6018,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R (R Z2140 u44 44) u46 46),Z7238,(R (R Z2140 u44 44) u46 46),(R (R Z2140 u44 44) u46 46)⟩,Z3277⟩,⟨⟨Z669,Z4668,Z669,Z669⟩,⟨(R Z1494 u85 85),(R (R Z6380 u46 46) u110 110),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2418,(R (R Z7455 u46 46) u110 110),Z2418,Z2418⟩,Z3508⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3854,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z830,(R (R Z4852 u8 8) u72 72),Z830,Z830⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z6842 u46 46) u110 110),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2804,(R (R (R Z7836 u46 46) u110 110) u128 128),Z2804,Z2804⟩⟩,⟨⟨(R Z193 u72 72),(R Z4132 u22 22),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R (R (R u21 (R Z1067 u5 5) 21) u22 22) u53 53),Z5230,(R (R (R u21 (R Z1067 u5 5) 21) u22 22) u53 53),(R (R (R u21 (R Z1067 u5 5) 21) u22 22) u53 53)⟩,⟨(R u101 Z1901 101),Z7043,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R Z3074 u52 52)⟩,⟨⟨(R u27 Z522 27),Z4468,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1350,Z6110,Z1350,Z1350⟩,⟨(R u108 Z2201 108),Z7297,(R u108 Z2201 108),(R u108 Z2201 108)⟩,Z3331⟩,⟨⟨Z702,(R (R (R Z4736 u8 8) u22 22) u72 72),Z702,Z702⟩,⟨(R Z1526 u22 22),(R (R Z6548 u46 46) u110 110),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u108 Z2479 108),Z7523,(R u108 Z2479 108),(R u108 Z2479 108)⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z3976 u8 8) u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z920,(R (R Z4883 u8 8) u72 72),Z920,Z920⟩,⟨Z1773,Z6892,Z1773,Z1773⟩,(R u57 Z2921 57)⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z4204,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R u21 Z1151 21),(R Z5493 u22 22),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u37 Z1969 37),(R (R Z7112 u46 46) u110 110),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u121 Z3149 121)⟩,⟨⟨(R Z588 u44 44),Z4530,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u91 Z1387 91),Z6203,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2266 108),(R (R Z7356 u46 46) u110 110),(R u108 Z2266 108),(R u108 Z2266 108)⟩,Z3384⟩,⟨⟨Z729,(R (R Z4766 u8 8) u72 72),Z729,Z729⟩,⟨Z1545,Z6619,Z1545,Z1545⟩,⟨(R Z2563 u52 52),Z7633,(R Z2563 u52 52),(R Z2563 u52 52)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4004 u8 8) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u91 Z971 91),Z5071,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u108 Z1846 108),Z6936,(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R u121 Z2945 121)⟩,⟨⟨(R u65 Z434 65),Z4312,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1206,Z5851,Z1206,Z1206⟩,⟨(R Z2058 u120 120),Z7173,(R Z2058 u120 120),(R Z2058 u120 120)⟩,(R (R Z3258 u119 119) u128 128)⟩,⟨⟨Z612,Z4588,Z612,Z612⟩,⟨(R u91 Z1421 91),Z6294,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u101 Z2317 101),Z7401,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3445⟩,⟨⟨Z770,(R (R Z4789 u8 8) u72 72),Z770,Z770⟩,⟨(R u91 Z1585 91),Z6721,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2594,(R (R Z7706 u46 46) u110 110),Z2594,Z2594⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3782,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z807,(R (R Z4824 u8 8) u72 72),Z807,Z807⟩,⟨Z1646,(R Z6792 u128 128),Z1646,Z1646⟩,⟨(R (R u116 Z2699 116) u120 120),(R (R Z7782 u46 46) u110 110),(R (R u116 Z2699 116) u120 120),(R (R u116 Z2699 116) u120 120)⟩⟩,⟨⟨(R Z163 u8 8),Z4060,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1027,Z5171,Z1027,Z1027⟩,⟨(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u53 53),(R Z7008 u128 128),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u53 53),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u53 53)⟩,(R u121 Z2981 121)⟩,⟨⟨Z498,Z4418,Z498,Z498⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6069,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2157 108),Z7252,(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u56 Z3281 56)⟩,⟨⟨Z673,Z4688,Z673,Z673⟩,⟨(R Z1499 u85 85),Z6456,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2432,Z7463,Z2432,Z2432⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3861,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z859 65),(R (R Z4860 u8 8) u72 72),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1712,Z6853,Z1712,Z1712⟩,(R u56 (R u55 Z2815 55) 56)⟩,⟨⟨Z247,Z4144,Z247,Z247⟩,⟨Z1134,(R Z5421 u22 22),Z1134,Z1134⟩,⟨(R u101 Z1932 101),Z7065,(R u101 Z1932 101),(R u101 Z1932 101)⟩,(R u116 (R u108 Z3098 108) 116)⟩,⟨⟨(R u91 Z544 91),Z4488,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1357,Z6138,Z1357,Z1357⟩,⟨(R u108 Z2252 108),(R Z7306 u128 128),(R u108 Z2252 108),(R u108 Z2252 108)⟩,Z3351⟩,⟨⟨Z709,(R (R Z4751 u8 8) u72 72),Z709,Z709⟩,⟨Z1531,(R (R Z6578 u46 46) u110 110),Z1531,Z1531⟩,⟨(R u121 Z2516 121),(R (R Z7533 u46 46) u110 110),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z3984 u8 8) u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z930,(R (R Z4892 u8 8) u72 72),Z930,Z930⟩,⟨Z1811,Z6909,Z1811,Z1811⟩,(R u121 Z2931 121)⟩,⟨⟨(R Z326 u5 5),Z4250,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u55 (R u21 Z1163 21) 55),Z5546,(R u55 (R u21 Z1163 21) 55),(R u55 (R u21 Z1163 21) 55)⟩,⟨(R u37 Z1973 37),Z7132,(R u37 Z1973 37),(R u37 Z1973 37)⟩,Z3173⟩,⟨⟨Z596,Z4542,Z596,Z596⟩,⟨(R u91 Z1391 91),Z6222,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2271 108),Z7362,(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3390⟩,⟨⟨Z751,(R (R Z4770 u8 8) u72 72),Z751,Z751⟩,⟨Z1550,(R Z6627 u128 128),Z1550,Z1550⟩,⟨Z2574,(R (R Z7646 u46 46) u110 110),Z2574,Z2574⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4011 u8 8) u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u91 Z980 91),(R Z5092 u22 22),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u116 Z1850 116),Z6951,(R u116 Z1850 116),(R u116 Z1850 116)⟩,(R u57 Z2949 57)⟩,⟨⟨(R u65 Z450 65),(R Z4326 u22 22),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1222 u8 8) u22 22),Z5966,(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨(R (R Z2062 u72 72) u120 120),Z7183,(R (R Z2062 u72 72) u120 120),(R (R Z2062 u72 72) u120 120)⟩,Z3265⟩,⟨⟨Z634,Z4610,Z634,Z634⟩,⟨(R u91 Z1425 91),Z6314,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2382,(R Z7410 u128 128),Z2382,Z2382⟩,Z3462⟩,⟨⟨Z774,(R (R Z4798 u8 8) u72 72),Z774,Z774⟩,⟨(R u91 Z1592 91),Z6731,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u116 Z2630 116),Z7733,(R u116 Z2630 116),(R u116 Z2630 116)⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3823,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z816,(R (R Z4835 u8 8) u72 72),Z816,Z816⟩,⟨(R Z1655 u128 128),(R Z6805 u128 128),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u56 Z2764 56),(R Z7790 u128 128),(R u56 Z2764 56),(R u56 Z2764 56)⟩⟩,⟨⟨(R Z167 u8 8),Z4095,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u116 Z1031 116),Z5177,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u101 Z1892 101),(R Z7015 u128 128),(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z506,Z4432,Z506,Z506⟩,⟨Z1324,(R (R Z6077 u46 46) u110 110),Z1324,Z1324⟩,⟨Z2188,(R (R Z7266 u46 46) u110 110),Z2188,Z2188⟩,Z3317⟩,⟨⟨Z679,Z4706,Z679,Z679⟩,⟨Z1506,(R (R Z6512 u46 46) u110 110),Z1506,Z1506⟩,⟨Z2443,(R (R Z7476 u46 46) u110 110),Z2443,Z2443⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3868,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z885,(R (R Z4866 u8 8) u72 72),Z885,Z885⟩,⟨(R Z1737 u38 38),Z6860,(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u56 (R u55 Z2863 55) 56)⟩,⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),Z4156,(R (R (R Z272 u5 5) u22 22) u38 38),(R (R (R Z272 u5 5) u22 22) u38 38)⟩,⟨Z1138,(R Z5461 u22 22),Z1138,Z1138⟩,⟨(R u101 Z1938 101),(R (R Z7076 u46 46) u110 110),(R u101 Z1938 101),(R u101 Z1938 101)⟩,(R u57 Z3124 57)⟩,⟨⟨(R u91 Z557 91),Z4510,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1378 91),Z6158,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2256 108),Z7317,(R u108 Z2256 108),(R u108 Z2256 108)⟩,Z3359⟩,⟨⟨(R Z719 u110 110),(R (R Z4756 u8 8) u72 72),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨Z1537,(R Z6600 u128 128),Z1537,Z1537⟩,⟨Z2547,Z7541,Z2547,Z2547⟩,Z3602⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z3991 u8 8) u22 22) u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z934,(R (R Z4903 u8 8) u72 72),Z934,Z934⟩,⟨Z1815,Z6922,Z1815,Z1815⟩,(R u121 Z2935 121)⟩,⟨⟨(R Z349 u72 72),Z4264,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1180,Z5710,Z1180,Z1180⟩,⟨(R u101 Z1988 101),Z7140,(R u101 Z1988 101),(R u101 Z1988 101)⟩,(R (R Z3205 u110 110) u128 128)⟩,⟨⟨Z603,Z4550,Z603,Z603⟩,⟨(R u27 Z1396 27),Z6256,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u37 Z2287 37),(R (R Z7371 u46 46) u110 110),(R u37 Z2287 37),(R u37 Z2287 37)⟩,Z3415⟩,⟨⟨Z755,(R (R Z4777 u8 8) u72 72),Z755,Z755⟩,⟨(R u27 Z1559 27),(R (R Z6662 u46 46) u110 110),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u116 Z2580 116),(R (R Z7661 u46 46) u110 110),(R u116 Z2580 116),(R u116 Z2580 116)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4018 u8 8) u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z992,Z5126,Z992,Z992⟩,⟨(R u116 Z1854 116),Z6974,(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R u57 Z2953 57)⟩,⟨⟨Z469,(R Z4358 u22 22),Z469,Z469⟩,⟨Z1238,Z5986,Z1238,Z1238⟩,⟨(R u57 Z2074 57),Z7199,(R u57 Z2074 57),(R u57 Z2074 57)⟩,(R u56 Z3269 56)⟩,⟨⟨(R Z642 u5 5),Z4620,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1446,Z6337,Z1446,Z1446⟩,⟨Z2392,Z7434,Z2392,Z2392⟩,Z3472⟩,⟨⟨Z778,(R (R (R Z4802 u8 8) u22 22) u72 72),Z778,Z778⟩,⟨Z1603,Z6749,Z1603,Z1603⟩,⟨(R u116 Z2681 116),(R (R Z7742 u46 46) u110 110),(R u116 Z2681 116),(R u116 Z2681 116)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3835,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z826,(R (R Z4842 u8 8) u72 72),Z826,Z826⟩,⟨Z1659,(R (R Z6823 u46 46) u110 110),Z1659,Z1659⟩,⟨(R Z2800 u120 120),Z7809,(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨(R Z189 u72 72),Z4120,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1036,Z5191,Z1036,Z1036⟩,⟨(R u101 Z1896 101),(R Z7030 u128 128),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z510,Z4458,Z510,Z510⟩,⟨Z1331,Z6090,Z1331,Z1331⟩,⟨(R Z2195 u44 44),(R (R Z7278 u46 46) u110 110),(R Z2195 u44 44),(R Z2195 u44 44)⟩,Z3323⟩,⟨⟨Z688,Z4726,Z688,Z688⟩,⟨Z1516,Z6540,Z1516,Z1516⟩,⟨(R (R Z2458 u44 44) u46 46),Z7502,(R (R Z2458 u44 44) u46 46),(R (R Z2458 u44 44) u46 46)⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3876,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z906 u22 22),(R (R Z4876 u8 8) u72 72),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1761,(R (R (R Z6873 u46 46) u110 110) u128 128),Z1761,Z1761⟩,(R u56 Z2873 56)⟩,⟨⟨(R Z296 u72 72),Z4178,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R Z1143 u85 85),(R Z5472 u22 22),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u37 Z1959 37),Z7092,(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u121 Z3138 121)⟩,⟨⟨Z570,Z4520,Z570,Z570⟩,⟨(R u91 Z1382 91),Z6186,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2261 108),Z7343,(R u108 Z2261 108),(R u108 Z2261 108)⟩,Z3376⟩,⟨⟨(R Z723 u110 110),(R (R Z4760 u8 8) u72 72),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨Z1541,Z6610,Z1541,Z1541⟩,⟨Z2559,(R (R Z7554 u46 46) u110 110),Z2559,Z2559⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z3999 u8 8) u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u27 Z945 27),Z5065,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1822,Z6927,Z1822,Z1822⟩,(R u121 Z2940 121)⟩,⟨⟨(R u1 Z408 1),Z4288,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R Z1197 u85 85) u119 119),Z5750,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨(R Z2009 u119 119),(R (R Z7158 u46 46) u110 110),(R Z2009 u119 119),(R Z2009 u119 119)⟩,(R (R Z3210 u110 110) u128 128)⟩,⟨⟨Z608,Z4578,Z608,Z608⟩,⟨(R u27 Z1401 27),(R (R Z6272 u46 46) u110 110),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u37 Z2296 37),(R (R Z7385 u46 46) u110 110),(R u37 Z2296 37),(R u37 Z2296 37)⟩,Z3433⟩,⟨⟨Z761,(R (R (R Z4784 u8 8) u22 22) u72 72),Z761,Z761⟩,⟨(R u27 Z1570 27),(R (R (R Z6672 u46 46) u110 110) u128 128),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2585,(R (R (R Z7677 u46 46) u110 110) u128 128),Z2585,Z2585⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4032 u8 8) u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1014 u52 52),Z5137,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u116 (R u108 Z1858 108) 116),Z6993,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,(R u121 Z2973 121)⟩,⟨⟨Z478,Z4376,Z478,Z478⟩,⟨(R (R Z1252 u72 72) u120 120),(R (R Z6006 u46 46) u110 110),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨Z2112,(R (R Z7209 u46 46) u110 110),Z2112,Z2112⟩,(R u56 Z3273 56)⟩,⟨⟨Z647,Z4646,Z647,Z647⟩,⟨(R u21 Z1456 21),Z6362,(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨Z2401,Z7445,Z2401,Z2401⟩,Z3491⟩,⟨⟨Z789,(R (R (R Z4806 u8 8) u22 22) u72 72),Z789,Z789⟩,⟨Z1622,Z6771,Z1622,Z1622⟩,⟨(R u116 Z2688 116),(R (R Z7756 u46 46) u110 110),(R u116 Z2688 116),(R u116 Z2688 116)⟩,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3773,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z801 u8 8),(R (R Z4815 u8 8) u72 72),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1635,Z6785,Z1635,Z1635⟩,⟨(R (R u116 Z2696 116) u120 120),Z7771,(R (R u116 Z2696 116) u120 120),(R (R u116 Z2696 116) u120 120)⟩⟩,⟨⟨Z151,(R (R Z4046 u8 8) u72 72),Z151,Z151⟩,⟨Z1021,Z5162,Z1021,Z1021⟩,⟨(R u116 Z1863 116),(R (R Z7003 u46 46) u110 110),(R u116 Z1863 116),(R u116 Z1863 116)⟩,(R u121 Z2978 121)⟩,⟨⟨Z488,Z4412,Z488,Z488⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6030,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2141 u44 44),(R (R Z7242 u46 46) u110 110),(R Z2141 u44 44),(R Z2141 u44 44)⟩,(R u56 Z3278 56)⟩,⟨⟨Z670,Z4670,Z670,Z670⟩,⟨(R Z1495 u85 85),Z6382,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2429,Z7458,Z2429,Z2429⟩,Z3509⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3858,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R Z4856 u8 8) u72 72),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z6847 u128 128),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R Z2805 u120 120),(R (R (R Z7841 u46 46) u110 110) u128 128),(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z4136,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R (R u21 (R Z1068 u5 5) 21) u53 53),Z5234,(R (R u21 (R Z1068 u5 5) 21) u53 53),(R (R u21 (R Z1068 u5 5) 21) u53 53)⟩,⟨(R u101 Z1902 101),(R (R Z7047 u46 46) u110 110),(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R (R Z3076 u44 44) u52 52)⟩,⟨⟨(R u27 Z528 27),Z4470,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨Z1354,Z6114,Z1354,Z1354⟩,⟨(R u108 Z2205 108),Z7299,(R u108 Z2205 108),(R u108 Z2205 108)⟩,Z3337⟩,⟨⟨Z703,(R (R Z4744 u8 8) u72 72),Z703,Z703⟩,⟨Z1527,Z6552,Z1527,Z1527⟩,⟨(R (R Z2485 u110 110) u128 128),(R (R Z7525 u46 46) u110 110),(R (R Z2485 u110 110) u128 128),(R (R Z2485 u110 110) u128 128)⟩,Z3578⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z3978 u8 8) u72 72),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z924,(R (R Z4886 u8 8) u72 72),Z924,Z924⟩,⟨Z1787,Z6893,Z1787,Z1787⟩,(R u57 Z2924 57)⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z4210,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u55 (R u21 Z1152 21) 55),(R Z5506 u22 22),(R u55 (R u21 Z1152 21) 55),(R u55 (R u21 Z1152 21) 55)⟩,⟨(R u55 (R u37 Z1970 37) 55),(R (R Z7122 u46 46) u110 110),(R u55 (R u37 Z1970 37) 55),(R u55 (R u37 Z1970 37) 55)⟩,(R u121 Z3150 121)⟩,⟨⟨(R Z589 u44 44),Z4532,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u91 Z1388 91),Z6204,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2267 108),Z7357,(R u108 Z2267 108),(R u108 Z2267 108)⟩,Z3385⟩,⟨⟨Z733,(R (R Z4767 u8 8) u72 72),Z733,Z733⟩,⟨Z1546,Z6620,Z1546,Z1546⟩,⟨(R u116 Z2568 116),(R (R Z7637 u46 46) u110 110),(R u116 Z2568 116),(R u116 Z2568 116)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4006 u8 8) u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u91 Z973 91),Z5072,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u116 Z1847 116),(R (R Z6940 u46 46) u110 110),(R u116 Z1847 116),(R u116 Z1847 116)⟩,Z2946⟩,⟨⟨(R u65 Z437 65),(R Z4316 u22 22),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u56 Z1208 56),Z5852,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R Z2059 u72 72),Z7178,(R Z2059 u72 72),(R Z2059 u72 72)⟩,(R (R Z3259 u119 119) u128 128)⟩,⟨⟨Z618,Z4592,Z618,Z618⟩,⟨(R u91 Z1422 91),Z6295,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u101 Z2320 101),Z7403,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3446⟩,⟨⟨Z771,(R (R Z4791 u8 8) u72 72),Z771,Z771⟩,⟨(R u91 Z1586 91),Z6722,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u55 Z2606 55),(R (R Z7718 u46 46) u110 110),(R u55 Z2606 55),(R u55 Z2606 55)⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3810,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z809,(R (R Z4826 u8 8) u72 72),Z809,Z809⟩,⟨Z1649,Z6796,Z1649,Z1649⟩,⟨(R u101 Z2732 101),(R (R Z7784 u46 46) u110 110),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R Z164 u8 8),Z4070,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u116 Z1028 116),Z5172,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u101 Z1889 101),(R (R Z7010 u46 46) u110 110),(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u121 Z2982 121)⟩,⟨⟨Z499,Z4420,Z499,Z499⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6070,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2158 108),(R Z7256 u128 128),(R u108 Z2158 108),(R u108 Z2158 108)⟩,(R u56 Z3282 56)⟩,⟨⟨Z674,Z4690,Z674,Z674⟩,⟨Z1500,(R (R Z6470 u46 46) u110 110),Z1500,Z1500⟩,⟨Z2433,Z7465,Z2433,Z2433⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3862,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z866 65),(R (R Z4861 u8 8) u72 72),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1726,(R Z6855 u128 128),Z1726,Z1726⟩,(R u55 (R Z2832 u53 53) 55)⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z4146,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1135,(R Z5442 u22 22),Z1135,Z1135⟩,⟨(R u101 Z1934 101),Z7068,(R u101 Z1934 101),(R u101 Z1934 101)⟩,(R u57 Z3106 57)⟩,⟨⟨(R u91 Z546 91),Z4496,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1358,(R (R Z6146 u46 46) u110 110),Z1358,Z1358⟩,⟨(R u108 Z2253 108),Z7310,(R u108 Z2253 108),(R u108 Z2253 108)⟩,Z3352⟩,⟨⟨Z711,(R (R Z4752 u8 8) u72 72),Z711,Z711⟩,⟨Z1533,(R (R Z6580 u46 46) u110 110),Z1533,Z1533⟩,⟨(R u121 Z2529 121),Z7536,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z3986 u8 8) u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z931,(R (R Z4896 u8 8) u72 72),Z931,Z931⟩,⟨Z1812,(R (R Z6911 u46 46) u110 110),Z1812,Z1812⟩,(R u121 Z2932 121)⟩,⟨⟨Z346,(R Z4256 u22 22),Z346,Z346⟩,⟨(R u55 (R u21 Z1164 21) 55),Z5550,(R u55 (R u21 Z1164 21) 55),(R u55 (R u21 Z1164 21) 55)⟩,⟨(R u55 (R u37 Z1974 37) 55),(R Z7136 u128 128),(R u55 (R u37 Z1974 37) 55),(R u55 (R u37 Z1974 37) 55)⟩,(R Z3181 u46 46)⟩,⟨⟨(R u108 Z598 108),Z4544,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u91 Z1392 91),Z6223,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2273 108),(R (R Z7364 u46 46) u110 110),(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3403⟩,⟨⟨Z752,(R (R Z4772 u8 8) u72 72),Z752,Z752⟩,⟨Z1552,(R Z6628 u128 128),Z1552,Z1552⟩,⟨Z2577,Z7647,Z2577,Z2577⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4012 u8 8) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u91 Z982 91),(R Z5099 u22 22),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1851,(R (R Z6953 u46 46) u110 110),Z1851,Z1851⟩,(R u57 Z2950 57)⟩,⟨⟨Z455,(R Z4328 u22 22),Z455,Z455⟩,⟨Z1228,Z5969,Z1228,Z1228⟩,⟨(R (R Z2063 u72 72) u120 120),Z7192,(R (R Z2063 u72 72) u120 120),(R (R Z2063 u72 72) u120 120)⟩,(R u56 Z3266 56)⟩,⟨⟨Z637,Z4612,Z637,Z637⟩,⟨(R u91 Z1426 91),Z6320,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2383,Z7424,Z2383,Z2383⟩,Z3463⟩,⟨⟨Z775,(R (R (R Z4799 u8 8) u22 22) u72 72),Z775,Z775⟩,⟨(R u91 Z1596 91),(R (R Z6742 u46 46) u110 110),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2646 u119 119),(R (R Z7735 u46 46) u110 110),(R Z2646 u119 119),(R Z2646 u119 119)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3824,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z819,(R (R Z4836 u8 8) u72 72),Z819,Z819⟩,⟨(R Z1656 u128 128),Z6819,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R (R (R Z2778 u22 22) u38 38) u53 53),(R (R Z7803 u46 46) u110 110),(R (R (R Z2778 u22 22) u38 38) u53 53),(R (R (R Z2778 u22 22) u38 38) u53 53)⟩⟩,⟨⟨Z176,Z4110,Z176,Z176⟩,⟨Z1032,Z5180,Z1032,Z1032⟩,⟨(R u101 Z1893 101),(R (R Z7022 u46 46) u110 110),(R u101 Z1893 101),(R u101 Z1893 101)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z507,Z4434,Z507,Z507⟩,⟨Z1327,(R (R Z6078 u46 46) u110 110),Z1327,Z1327⟩,⟨(R Z2191 u44 44),Z7267,(R Z2191 u44 44),(R Z2191 u44 44)⟩,Z3319⟩,⟨⟨Z682,Z4708,Z682,Z682⟩,⟨Z1507,Z6534,Z1507,Z1507⟩,⟨Z2444,(R (R (R Z7478 u46 46) u110 110) u128 128),Z2444,Z2444⟩,Z3545⟩⟩,⟨⟨⟨Z35,Z3873,Z35,Z35⟩,⟨Z887,(R (R Z4867 u8 8) u72 72),Z887,Z887⟩,⟨Z1758,(R Z6862 u128 128),Z1758,Z1758⟩,(R u56 (R u55 Z2867 55) 56)⟩,⟨⟨Z293,Z4158,Z293,Z293⟩,⟨Z1139,(R Z5462 u22 22),Z1139,Z1139⟩,⟨(R u101 Z1941 101),(R Z7081 u128 128),(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R u121 Z3132 121)⟩,⟨⟨Z560,Z4512,Z560,Z560⟩,⟨(R u91 Z1379 91),(R Z6166 u128 128),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2258 108),(R Z7319 u128 128),(R u108 Z2258 108),(R u108 Z2258 108)⟩,Z3372⟩,⟨⟨(R Z720 u110 110),(R (R Z4757 u8 8) u72 72),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨Z1538,(R (R Z6606 u46 46) u110 110),Z1538,Z1538⟩,⟨Z2548,Z7543,Z2548,Z2548⟩,Z3603⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z3992 u8 8) u22 22) u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z935,(R Z4906 u22 22),Z935,Z935⟩,⟨Z1817,Z6923,Z1817,Z1817⟩,(R u121 Z2936 121)⟩,⟨⟨(R Z350 u72 72),Z4270,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨Z1182,Z5735,Z1182,Z1182⟩,⟨(R u101 Z1995 101),(R (R Z7146 u46 46) u110 110),(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R Z3206 u128 128)⟩,⟨⟨(R u108 Z604 108),Z4552,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u27 Z1397 27),Z6258,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u37 Z2290 37),Z7372,(R u37 Z2290 37),(R u37 Z2290 37)⟩,Z3417⟩,⟨⟨Z758,(R (R Z4781 u8 8) u72 72),Z758,Z758⟩,⟨(R u27 Z1564 27),(R (R Z6663 u46 46) u110 110),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u116 Z2581 116),Z7662,(R u116 Z2581 116),(R u116 Z2581 116)⟩,Z3666⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4022 u8 8) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1001,Z5131,Z1001,Z1001⟩,⟨(R u108 Z1855 108),(R (R Z6976 u46 46) u110 110),(R u108 Z1855 108),(R u108 Z1855 108)⟩,(R u57 Z2954 57)⟩,⟨⟨Z471,(R Z4360 u22 22),Z471,Z471⟩,⟨(R Z1249 u120 120),Z5990,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u57 Z2076 57),(R Z7201 u128 128),(R u57 Z2076 57),(R u57 Z2076 57)⟩,Z3270⟩,⟨⟨(R Z643 u5 5),Z4638,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1447,Z6338,Z1447,Z1447⟩,⟨Z2394,(R (R Z7438 u46 46) u110 110),Z2394,Z2394⟩,Z3475⟩,⟨⟨Z780,(R (R (R Z4803 u8 8) u22 22) u72 72),Z780,Z780⟩,⟨Z1606,Z6753,Z1606,Z1606⟩,⟨(R u116 Z2682 116),Z7745,(R u116 Z2682 116),(R u116 Z2682 116)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3839,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z827 u72 72),(R (R Z4846 u8 8) u72 72),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6829,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R Z2801 u120 120),(R Z7811 u128 128),(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨(R Z190 u72 72),Z4124,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),Z5192,(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,⟨(R u101 Z1897 101),(R Z7035 u128 128),(R u101 Z1897 101),(R u101 Z1897 101)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z511,Z4460,Z511,Z511⟩,⟨Z1344,(R Z6100 u128 128),Z1344,Z1344⟩,⟨(R u108 Z2197 108),(R (R Z7280 u46 46) u110 110),(R u108 Z2197 108),(R u108 Z2197 108)⟩,Z3325⟩,⟨⟨Z698,Z4728,Z698,Z698⟩,⟨Z1519,(R (R Z6545 u46 46) u110 110),Z1519,Z1519⟩,⟨(R u108 Z2466 108),(R (R Z7506 u46 46) u110 110),(R u108 Z2466 108),(R u108 Z2466 108)⟩,Z3568⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3880,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z908 u22 22),(R (R Z4880 u8 8) u72 72),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1762,Z6875,Z1762,Z1762⟩,(R u56 Z2874 56)⟩,⟨⟨(R Z297 u72 72),Z4184,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R Z1145 u85 85),(R Z5473 u22 22),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u37 Z1960 37),Z7108,(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u121 Z3142 121)⟩,⟨⟨Z576,Z4522,Z576,Z576⟩,⟨(R u91 Z1383 91),Z6194,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2262 108),(R (R Z7347 u46 46) u110 110),(R u108 Z2262 108),(R u108 Z2262 108)⟩,Z3378⟩,⟨⟨Z724,(R (R Z4761 u8 8) u72 72),Z724,Z724⟩,⟨Z1542,Z6612,Z1542,Z1542⟩,⟨Z2560,(R (R (R Z7556 u46 46) u110 110) u128 128),Z2560,Z2560⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4000 u8 8) u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u91 Z964 91),Z5066,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1825,(R Z6931 u128 128),Z1825,Z1825⟩,(R u121 Z2941 121)⟩,⟨⟨(R u1 Z411 1),Z4304,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R (R Z1198 u85 85) u119 119),Z5751,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨Z2011,(R (R Z7160 u46 46) u110 110),Z2011,Z2011⟩,Z3211⟩,⟨⟨(R u108 Z609 108),Z4582,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u27 Z1402 27),Z6276,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R Z2299 u46 46),(R (R (R Z7387 u46 46) u110 110) u128 128),(R Z2299 u46 46),(R Z2299 u46 46)⟩,Z3436⟩,⟨⟨Z764,(R (R Z4785 u8 8) u72 72),Z764,Z764⟩,⟨(R u27 Z1572 27),Z6678,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2586,Z7688,Z2586,Z2586⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4038 u8 8) u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1015 u52 52),Z5149,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u108 Z1859 108),(R (R Z6995 u46 46) u110 110),(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R u121 Z2974 121)⟩,⟨⟨Z480,Z4378,Z480,Z480⟩,⟨(R (R Z1253 u72 72) u120 120),(R (R Z6008 u46 46) u110 110),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨Z2117,(R Z7214 u128 128),Z2117,Z2117⟩,Z3274⟩,⟨⟨Z665,Z4648,Z665,Z665⟩,⟨Z1470,Z6364,Z1470,Z1470⟩,⟨Z2406,(R (R Z7447 u46 46) u110 110),Z2406,Z2406⟩,Z3493⟩,⟨⟨Z790,(R (R (R Z4807 u8 8) u22 22) u72 72),Z790,Z790⟩,⟨Z1626,(R (R Z6773 u46 46) u110 110),Z1626,Z1626⟩,⟨(R u116 Z2689 116),(R (R (R Z7758 u46 46) u110 110) u128 128),(R u116 Z2689 116),(R u116 Z2689 116)⟩,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3775,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z803 u8 8),(R (R Z4816 u8 8) u72 72),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1640,(R (R Z6787 u46 46) u110 110),Z1640,Z1640⟩,⟨(R u116 Z2697 116),Z7773,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨Z161,(R (R Z4048 u8 8) u72 72),Z161,Z161⟩,⟨(R u116 Z1022 116),Z5165,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u116 (R u108 Z1864 108) 116),Z7004,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,(R u121 Z2979 121)⟩,⟨⟨Z492,Z4414,Z492,Z492⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6034,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R (R Z2143 u44 44) u46 46),Z7249,(R (R Z2143 u44 44) u46 46),(R (R Z2143 u44 44) u46 46)⟩,(R u56 Z3279 56)⟩,⟨⟨Z671,Z4672,Z671,Z671⟩,⟨Z1496,(R Z6400 u128 128),Z1496,Z1496⟩,⟨Z2430,(R Z7460 u128 128),Z2430,Z2430⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3859,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R Z4857 u8 8) u72 72),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6850 u46 46) u110 110),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R u56 (R u55 Z2811 55) 56)⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z4138,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1132,(R Z5318 u22 22),Z1132,Z1132⟩,⟨(R u101 Z1903 101),Z7058,(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R (R Z3077 u44 44) u52 52)⟩,⟨⟨(R u27 Z531 27),Z4476,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1355,Z6130,Z1355,Z1355⟩,⟨Z2222,(R (R Z7301 u46 46) u110 110),Z2222,Z2222⟩,Z3339⟩,⟨⟨Z705,(R (R Z4749 u8 8) u72 72),Z705,Z705⟩,⟨Z1528,Z6558,Z1528,Z1528⟩,⟨(R u57 Z2490 57),(R Z7530 u128 128),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3579⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z3980 u8 8) u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z927,(R (R Z4887 u8 8) u72 72),Z927,Z927⟩,⟨Z1788,(R (R Z6895 u46 46) u110 110),Z1788,Z1788⟩,(R u57 Z2929 57)⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z4242,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u55 Z1158 55),(R Z5507 u22 22),(R u55 Z1158 55),(R u55 Z1158 55)⟩,⟨(R u37 Z1971 37),Z7128,(R u37 Z1971 37),(R u37 Z1971 37)⟩,Z3155⟩,⟨⟨(R Z590 u44 44),Z4534,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u91 Z1389 91),(R (R Z6210 u46 46) u110 110),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2268 108),Z7359,(R u108 Z2268 108),(R u108 Z2268 108)⟩,Z3386⟩,⟨⟨Z739,(R (R Z4768 u8 8) u72 72),Z739,Z739⟩,⟨Z1547,(R Z6625 u128 128),Z1547,Z1547⟩,⟨(R u116 Z2570 116),Z7643,(R u116 Z2570 116),(R u116 Z2570 116)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4008 u8 8) u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u91 Z977 91),(R Z5073 u22 22),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1848,(R Z6945 u128 128),Z1848,Z1848⟩,(R u57 Z2947 57)⟩,⟨⟨(R u65 Z443 65),(R Z4320 u22 22),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u56 Z1210 56),Z5954,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R (R Z2060 u72 72) u120 120),Z7180,(R (R Z2060 u72 72) u120 120),(R (R Z2060 u72 72) u120 120)⟩,(R Z3260 u128 128)⟩,⟨⟨Z621,Z4596,Z621,Z621⟩,⟨(R u91 Z1423 91),Z6310,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u101 Z2322 101),(R (R Z7405 u46 46) u110 110),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3447⟩,⟨⟨Z772,(R (R Z4792 u8 8) u72 72),Z772,Z772⟩,⟨(R u91 Z1590 91),Z6723,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u55 Z2613 55),(R (R Z7720 u46 46) u110 110),(R u55 Z2613 55),(R u55 Z2613 55)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3813,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z813,(R (R Z4828 u8 8) u72 72),Z813,Z813⟩,⟨Z1653,Z6798,Z1653,Z1653⟩,⟨(R u101 Z2734 101),(R (R (R Z7786 u46 46) u110 110) u128 128),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z165,Z4072,Z165,Z165⟩,⟨Z1029,Z5175,Z1029,Z1029⟩,⟨(R u101 Z1890 101),Z7011,(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z501,Z4426,Z501,Z501⟩,⟨Z1307,Z6071,Z1307,Z1307⟩,⟨(R Z2168 u110 110),Z7257,(R Z2168 u110 110),(R Z2168 u110 110)⟩,Z3283⟩,⟨⟨Z676,Z4692,Z676,Z676⟩,⟨Z1501,Z6496,Z1501,Z1501⟩,⟨Z2434,(R Z7467 u128 128),Z2434,Z2434⟩,Z3522⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3864,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z878 u85 85),(R (R Z4863 u8 8) u72 72),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R Z1734 u38 38),(R (R Z6857 u46 46) u110 110),(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R u56 (R u55 Z2861 55) 56)⟩,⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),Z4148,(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨Z1136,(R Z5445 u22 22),Z1136,Z1136⟩,⟨(R u101 Z1935 101),Z7072,(R u101 Z1935 101),(R u101 Z1935 101)⟩,(R u57 Z3112 57)⟩,⟨⟨(R u91 Z550 91),Z4502,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1376 27),(R (R Z6148 u46 46) u110 110),(R u27 Z1376 27),(R u27 Z1376 27)⟩,⟨(R u108 Z2254 108),Z7312,(R u108 Z2254 108),(R u108 Z2254 108)⟩,Z3353⟩,⟨⟨Z714,(R (R (R Z4753 u8 8) u22 22) u72 72),Z714,Z714⟩,⟨Z1534,Z6582,Z1534,Z1534⟩,⟨Z2537,(R Z7538 u128 128),Z2537,Z2537⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z3988 u8 8) u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z932,(R (R Z4901 u8 8) u72 72),Z932,Z932⟩,⟨Z1813,Z6912,Z1813,Z1813⟩,(R u121 Z2933 121)⟩,⟨⟨(R Z347 u72 72),Z4260,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u55 Z1167 55),Z5637,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨(R u101 Z1985 101),Z7137,(R u101 Z1985 101),(R u101 Z1985 101)⟩,Z3193⟩,⟨⟨(R u108 Z600 108),Z4546,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u91 Z1393 91),Z6234,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2274 108),Z7367,(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3410⟩,⟨⟨Z753,(R (R Z4774 u8 8) u72 72),Z753,Z753⟩,⟨Z1553,(R (R Z6653 u46 46) u110 110),Z1553,Z1553⟩,⟨(R u116 Z2578 116),Z7652,(R u116 Z2578 116),(R u116 Z2578 116)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4014 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z985,(R Z5100 u22 22),Z985,Z985⟩,⟨(R u116 (R u108 Z1852 108) 116),(R Z6958 u128 128),(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,(R u57 Z2951 57)⟩,⟨⟨Z459,(R Z4342 u22 22),Z459,Z459⟩,⟨Z1229,Z5974,Z1229,Z1229⟩,⟨(R u57 Z2067 57),(R (R Z7196 u46 46) u110 110),(R u57 Z2067 57),(R u57 Z2067 57)⟩,Z3267⟩,⟨⟨(R Z639 u5 5),Z4616,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u91 Z1427 91),(R (R Z6326 u46 46) u110 110),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2388,(R (R Z7428 u46 46) u110 110),Z2388,Z2388⟩,Z3465⟩,⟨⟨Z776,(R (R (R Z4800 u8 8) u22 22) u72 72),Z776,Z776⟩,⟨(R u91 Z1597 91),(R Z6747 u128 128),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u116 Z2675 116),Z7736,(R u116 Z2675 116),(R u116 Z2675 116)⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3830,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z822,(R (R Z4838 u8 8) u72 72),Z822,Z822⟩,⟨(R Z1657 u128 128),Z6820,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2797,(R (R Z7805 u46 46) u110 110),Z2797,Z2797⟩⟩,⟨⟨Z187,Z4116,Z187,Z187⟩,⟨(R u116 Z1033 116),Z5182,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u101 Z1894 101),(R (R Z7024 u46 46) u110 110),(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z508,Z4436,Z508,Z508⟩,⟨Z1329,(R (R Z6079 u46 46) u110 110),Z1329,Z1329⟩,⟨(R Z2193 u44 44),Z7269,(R Z2193 u44 44),(R Z2193 u44 44)⟩,Z3321⟩,⟨⟨Z683,Z4722,Z683,Z683⟩,⟨Z1510,Z6536,Z1510,Z1510⟩,⟨Z2445,(R Z7482 u128 128),Z2445,Z2445⟩,Z3550⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3874,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z898,(R (R Z4869 u8 8) u72 72),Z898,Z898⟩,⟨Z1759,(R (R Z6869 u46 46) u110 110),Z1759,Z1759⟩,(R u56 (R u55 Z2868 55) 56)⟩,⟨⟨(R Z294 u72 72),Z4160,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1140,(R Z5463 u22 22),Z1140,Z1140⟩,⟨(R Z1957 u110 110),Z7087,(R Z1957 u110 110),(R Z1957 u110 110)⟩,(R u121 Z3136 121)⟩,⟨⟨Z565,Z4514,Z565,Z565⟩,⟨(R u91 Z1380 91),Z6174,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2259 108),Z7333,(R u108 Z2259 108),(R u108 Z2259 108)⟩,Z3373⟩,⟨⟨(R Z721 u110 110),(R (R Z4758 u8 8) u72 72),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z1539,(R (R Z6607 u46 46) u110 110),Z1539,Z1539⟩,⟨Z2551,(R Z7545 u128 128),Z2551,Z2551⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z3996 u8 8) u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z936,(R Z4960 u22 22),Z936,Z936⟩,⟨Z1818,Z6924,Z1818,Z1818⟩,(R u121 Z2938 121)⟩,⟨⟨Z352,Z4272,Z352,Z352⟩,⟨(R Z1195 u85 85),Z5736,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u101 Z1997 101),Z7147,(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R (R Z3207 u110 110) u128 128)⟩,⟨⟨(R u108 Z606 108),Z4556,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u27 Z1398 27),Z6263,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u37 Z2291 37),Z7374,(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3418⟩,⟨⟨Z759,(R (R Z4782 u8 8) u72 72),Z759,Z759⟩,⟨(R u27 Z1565 27),(R (R Z6664 u46 46) u110 110),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u116 Z2582 116),(R (R Z7673 u46 46) u110 110),(R u116 Z2582 116),(R u116 Z2582 116)⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4024 u8 8) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1003,Z5132,Z1003,Z1003⟩,⟨(R u116 Z1856 116),Z6983,(R u116 Z1856 116),(R u116 Z1856 116)⟩,(R u57 Z2955 57)⟩,⟨⟨Z472,(R Z4366 u22 22),Z472,Z472⟩,⟨(R (R Z1250 u72 72) u120 120),Z5992,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R u57 Z2080 57),Z7205,(R u57 Z2080 57),(R u57 Z2080 57)⟩,Z3271⟩,⟨⟨(R Z644 u5 5),Z4642,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u21 Z1449 21),Z6339,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨Z2398,Z7441,Z2398,Z2398⟩,Z3488⟩,⟨⟨Z783,(R (R (R Z4804 u8 8) u22 22) u72 72),Z783,Z783⟩,⟨Z1620,(R (R Z6758 u46 46) u110 110),Z1620,Z1620⟩,⟨(R u116 Z2683 116),(R Z7747 u128 128),(R u116 Z2683 116),(R u116 Z2683 116)⟩,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3840,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z828 u72 72),(R (R Z4847 u8 8) u72 72),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6833 u46 46) u110 110),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R Z2802 u120 120),(R Z7816 u128 128),(R Z2802 u120 120),(R Z2802 u120 120)⟩⟩,⟨⟨Z191,Z4126,Z191,Z191⟩,⟨(R (R (R u21 (R Z1065 u5 5) 21) u22 22) u53 53),(R Z5210 u22 22),(R (R (R u21 (R Z1065 u5 5) 21) u22 22) u53 53),(R (R (R u21 (R Z1065 u5 5) 21) u22 22) u53 53)⟩,⟨(R u101 Z1898 101),Z7037,(R u101 Z1898 101),(R u101 Z1898 101)⟩,Z3052⟩,⟨⟨Z512,Z4464,Z512,Z512⟩,⟨Z1345,Z6102,Z1345,Z1345⟩,⟨(R u108 Z2198 108),(R (R (R Z7282 u46 46) u110 110) u128 128),(R u108 Z2198 108),(R u108 Z2198 108)⟩,Z3326⟩,⟨⟨Z699,Z4732,Z699,Z699⟩,⟨(R Z1521 u22 22),(R (R Z6546 u46 46) u110 110),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u108 Z2468 108),Z7512,(R u108 Z2468 108),(R u108 Z2468 108)⟩,Z3569⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3881,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z914,(R (R Z4881 u8 8) u72 72),Z914,Z914⟩,⟨Z1763,(R Z6877 u128 128),Z1763,Z1763⟩,(R u56 Z2875 56)⟩,⟨⟨Z298,Z4186,Z298,Z298⟩,⟨(R Z1146 u85 85),(R Z5478 u22 22),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u55 (R u37 Z1961 37) 55),Z7109,(R u55 (R u37 Z1961 37) 55),(R u55 (R u37 Z1961 37) 55)⟩,(R u121 Z3143 121)⟩,⟨⟨Z579,Z4526,Z579,Z579⟩,⟨(R u91 Z1384 91),Z6198,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2263 108),Z7353,(R u108 Z2263 108),(R u108 Z2263 108)⟩,Z3380⟩,⟨⟨Z726,(R (R Z4762 u8 8) u72 72),Z726,Z726⟩,⟨Z1543,Z6617,Z1543,Z1543⟩,⟨Z2561,Z7558,Z2561,Z2561⟩,Z3633⟩⟩,⟨⟨⟨Z87,(R (R Z4002 u8 8) u72 72),Z87,Z87⟩,⟨(R u91 Z967 91),Z5067,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1831,Z6932,Z1831,Z1831⟩,(R u121 Z2942 121)⟩,⟨⟨(R u1 Z415 1),Z4308,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R Z1200 u85 85) u119 119),Z5773,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨(R u56 Z2028 56),(R (R (R Z7162 u46 46) u110 110) u128 128),(R u56 Z2028 56),(R u56 Z2028 56)⟩,(R u55 Z3219 55)⟩,⟨⟨(R u108 Z610 108),Z4584,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u27 Z1403 27),Z6282,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u101 Z2313 101),Z7389,(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3441⟩,⟨⟨Z765,(R (R Z4787 u8 8) u72 72),Z765,Z765⟩,⟨(R u91 Z1580 91),(R Z6708 u128 128),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2587,(R (R Z7691 u46 46) u110 110),Z2587,Z2587⟩,Z3691⟩⟩,⟨⟨⟨Z139,(R (R Z4040 u8 8) u72 72),Z139,Z139⟩,⟨Z1016,Z5155,Z1016,Z1016⟩,⟨(R u116 Z1860 116),Z6996,(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R u121 Z2975 121)⟩,⟨⟨Z481,Z4380,Z481,Z481⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6010,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2137,Z7228,Z2137,Z2137⟩,(R u56 Z3275 56)⟩,⟨⟨Z666,Z4662,Z666,Z666⟩,⟨Z1476,Z6370,Z1476,Z1476⟩,⟨Z2414,Z7448,Z2414,Z2414⟩,Z3495⟩,⟨⟨Z796,(R (R (R Z4810 u8 8) u22 22) u72 72),Z796,Z796⟩,⟨Z1628,Z6781,Z1628,Z1628⟩,⟨(R u116 Z2693 116),(R Z7762 u128 128),(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3776,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z806,(R (R Z4819 u8 8) u72 72),Z806,Z806⟩,⟨Z1643,Z6790,Z1643,Z1643⟩,⟨(R (R u116 Z2698 116) u120 120),(R Z7775 u128 128),(R (R u116 Z2698 116) u120 120),(R (R u116 Z2698 116) u120 120)⟩⟩,⟨⟨(R Z162 u8 8),Z4052,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1026,Z5169,Z1026,Z1026⟩,⟨(R u37 Z1879 37),Z7006,(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u121 Z2980 121)⟩,⟨⟨Z497,Z4416,Z497,Z497⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6064,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2145 108),(R (R Z7251 u46 46) u110 110),(R u108 Z2145 108),(R u108 Z2145 108)⟩,Z3280⟩,⟨⟨Z672,Z4682,Z672,Z672⟩,⟨(R Z1498 u85 85),Z6454,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2431,(R (R Z7462 u46 46) u110 110),Z2431,Z2431⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3860,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R Z4858 u8 8) u72 72),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6851,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R u56 (R u55 Z2813 55) 56)⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z4140,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1133,Z5402,Z1133,Z1133⟩,⟨(R u101 Z1904 101),(R (R Z7062 u46 46) u110 110),(R u101 Z1904 101),(R u101 Z1904 101)⟩,(R u116 (R u108 Z3092 108) 116)⟩,⟨⟨(R u91 Z541 91),Z4484,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1356,Z6134,Z1356,Z1356⟩,⟨(R u108 Z2250 108),Z7304,(R u108 Z2250 108),(R u108 Z2250 108)⟩,Z3341⟩,⟨⟨Z708,(R (R Z4750 u8 8) u72 72),Z708,Z708⟩,⟨Z1530,Z6571,Z1530,Z1530⟩,⟨(R Z2511 u53 53),Z7531,(R Z2511 u53 53),(R Z2511 u53 53)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z3982 u8 8) u72 72),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z929,(R (R Z4888 u8 8) u72 72),Z929,Z929⟩,⟨Z1801,Z6907,Z1801,Z1801⟩,(R u121 Z2930 121)⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z4246,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u55 (R u21 Z1161 21) 55),(R Z5508 u22 22),(R u55 (R u21 Z1161 21) 55),(R u55 (R u21 Z1161 21) 55)⟩,⟨(R u55 (R u37 Z1972 37) 55),(R (R Z7131 u46 46) u110 110),(R u55 (R u37 Z1972 37) 55),(R u55 (R u37 Z1972 37) 55)⟩,Z3158⟩,⟨⟨Z592,Z4536,Z592,Z592⟩,⟨(R u91 Z1390 91),Z6221,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2269 108),(R Z7361 u128 128),(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3388⟩,⟨⟨Z747,(R (R (R Z4769 u8 8) u22 22) u72 72),Z747,Z747⟩,⟨Z1549,(R Z6626 u128 128),Z1549,Z1549⟩,⟨(R u116 Z2571 116),Z7644,(R u116 Z2571 116),(R u116 Z2571 116)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4010 u8 8) u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u91 Z979 91),(R Z5089 u22 22),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u108 Z1849 108),Z6949,(R u108 Z1849 108),(R u108 Z1849 108)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u65 Z447 65),(R Z4324 u22 22),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u56 Z1219 56),Z5962,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R (R Z2061 u72 72) u120 120),(R (R Z7182 u46 46) u110 110),(R (R Z2061 u72 72) u120 120),(R (R Z2061 u72 72) u120 120)⟩,(R (R Z3262 u119 119) u128 128)⟩,⟨⟨Z624,Z4604,Z624,Z624⟩,⟨(R u91 Z1424 91),Z6312,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2325 u110 110),Z7408,(R Z2325 u110 110),(R Z2325 u110 110)⟩,Z3449⟩,⟨⟨Z773,(R (R Z4797 u8 8) u72 72),Z773,Z773⟩,⟨(R u91 Z1591 91),(R (R Z6725 u46 46) u110 110),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u116 Z2623 116),(R (R (R Z7722 u46 46) u110 110) u128 128),(R u116 Z2623 116),(R u116 Z2623 116)⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3816,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z815,(R (R Z4831 u8 8) u72 72),Z815,Z815⟩,⟨(R Z1654 u128 128),(R (R Z6800 u46 46) u110 110),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2753,Z7788,Z2753,Z2753⟩⟩,⟨⟨(R Z166 u8 8),Z4078,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u116 Z1030 116),Z5176,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u101 Z1891 101),Z7013,(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z504,Z4428,Z504,Z504⟩,⟨Z1319,Z6072,Z1319,Z1319⟩,⟨Z2170,(R (R Z7259 u46 46) u110 110),Z2170,Z2170⟩,(R u56 Z3284 56)⟩,⟨⟨Z677,Z4704,Z677,Z677⟩,⟨Z1504,(R (R Z6510 u46 46) u110 110),Z1504,Z1504⟩,⟨Z2435,(R (R Z7474 u46 46) u110 110),Z2435,Z2435⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3866,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z883,(R (R Z4865 u8 8) u72 72),Z883,Z883⟩,⟨(R Z1735 u38 38),Z6858,(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u56 (R u55 Z2862 55) 56)⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),Z4154,(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨Z1137,(R Z5454 u22 22),Z1137,Z1137⟩,⟨(R u101 Z1937 101),Z7074,(R u101 Z1937 101),(R u101 Z1937 101)⟩,(R u57 Z3118 57)⟩,⟨⟨(R u91 Z555 91),Z4504,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1377 27),Z6150,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2255 108),(R (R Z7314 u46 46) u110 110),(R u108 Z2255 108),(R u108 Z2255 108)⟩,Z3355⟩,⟨⟨Z718,(R (R Z4754 u8 8) u72 72),Z718,Z718⟩,⟨Z1535,Z6590,Z1535,Z1535⟩,⟨Z2541,(R (R Z7540 u46 46) u110 110),Z2541,Z2541⟩,Z3598⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z3990 u8 8) u22 22) u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z933,(R (R Z4902 u8 8) u72 72),Z933,Z933⟩,⟨Z1814,(R Z6916 u128 128),Z1814,Z1814⟩,(R u121 Z2934 121)⟩,⟨⟨(R Z348 u72 72),Z4262,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u55 Z1168 55),Z5692,(R u55 Z1168 55),(R u55 Z1168 55)⟩,⟨(R u101 Z1986 101),(R (R Z7139 u46 46) u110 110),(R u101 Z1986 101),(R u101 Z1986 101)⟩,Z3202⟩,⟨⟨Z602,Z4548,Z602,Z602⟩,⟨(R u27 Z1395 27),Z6255,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2276,(R Z7369 u128 128),Z2276,Z2276⟩,Z3412⟩,⟨⟨Z754,(R (R Z4776 u8 8) u72 72),Z754,Z754⟩,⟨(R u27 Z1554 27),(R (R Z6654 u46 46) u110 110),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u116 Z2579 116),(R (R Z7654 u46 46) u110 110),(R u116 Z2579 116),(R u116 Z2579 116)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4016 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z989,Z5116,Z989,Z989⟩,⟨(R u108 Z1853 108),Z6973,(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R u57 Z2952 57)⟩,⟨⟨Z463,(R Z4344 u22 22),Z463,Z463⟩,⟨Z1232,Z5982,Z1232,Z1232⟩,⟨(R u57 Z2070 57),Z7197,(R u57 Z2070 57),(R u57 Z2070 57)⟩,Z3268⟩,⟨⟨(R Z640 u5 5),Z4618,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u91 Z1430 91),(R (R Z6328 u46 46) u110 110),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2389,Z7431,Z2389,Z2389⟩,Z3470⟩,⟨⟨Z777,(R (R (R Z4801 u8 8) u22 22) u72 72),Z777,Z777⟩,⟨(R u91 Z1598 91),Z6748,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u116 Z2677 116),(R Z7740 u128 128),(R u116 Z2677 116),(R u116 Z2677 116)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3833,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z824 u72 72),(R (R Z4841 u8 8) u72 72),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R Z1658 u128 128),Z6821,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2799,(R (R (R Z7807 u46 46) u110 110) u128 128),Z2799,Z2799⟩⟩,⟨⟨(R Z188 u72 72),Z4118,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u116 Z1034 116),Z5190,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u101 Z1895 101),(R (R (R Z7026 u46 46) u110 110) u128 128),(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z509,Z4444,Z509,Z509⟩,⟨Z1330,(R (R Z6080 u46 46) u110 110),Z1330,Z1330⟩,⟨(R Z2194 u44 44),(R Z7271 u128 128),(R Z2194 u44 44),(R Z2194 u44 44)⟩,Z3322⟩,⟨⟨Z685,Z4724,Z685,Z685⟩,⟨Z1513,Z6538,Z1513,Z1513⟩,⟨Z2455,(R Z7487 u128 128),Z2455,Z2455⟩,Z3563⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3875,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z904 u22 22),(R (R Z4874 u8 8) u72 72),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1760,(R (R Z6871 u46 46) u110 110),Z1760,Z1760⟩,(R u56 (R u55 Z2869 55) 56)⟩,⟨⟨(R Z295 u72 72),Z4168,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1141,(R Z5471 u22 22),Z1141,Z1141⟩,⟨Z1958,(R (R Z7089 u46 46) u110 110),Z1958,Z1958⟩,(R u121 Z3137 121)⟩,⟨⟨Z567,Z4518,Z567,Z567⟩,⟨(R u91 Z1381 91),Z6178,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2260 108),(R (R Z7337 u46 46) u110 110),(R u108 Z2260 108),(R u108 Z2260 108)⟩,Z3375⟩,⟨⟨(R Z722 u110 110),(R (R Z4759 u8 8) u72 72),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z1540,(R (R Z6608 u46 46) u110 110),Z1540,Z1540⟩,⟨Z2558,(R (R Z7552 u46 46) u110 110),Z2558,Z2558⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z3998 u8 8) u72 72),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u27 Z941 27),Z5041,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1819,(R (R Z6926 u46 46) u110 110),Z1819,Z1819⟩,(R u121 Z2939 121)⟩,⟨⟨Z406,Z4280,Z406,Z406⟩,⟨(R (R Z1196 u85 85) u119 119),Z5737,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨(R u101 Z1999 101),(R Z7151 u128 128),(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R (R Z3208 u110 110) u128 128)⟩,⟨⟨(R u108 Z607 108),Z4564,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u27 Z1400 27),(R (R Z6270 u46 46) u110 110),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u37 Z2294 37),(R (R Z7383 u46 46) u110 110),(R u37 Z2294 37),(R u37 Z2294 37)⟩,Z3432⟩,⟨⟨Z760,(R (R Z4783 u8 8) u72 72),Z760,Z760⟩,⟨(R u27 Z1566 27),(R (R (R Z6670 u46 46) u110 110) u128 128),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u116 Z2583 116),(R (R Z7675 u46 46) u110 110),(R u116 Z2583 116),(R u116 Z2583 116)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4028 u8 8) u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1011 u52 52),Z5135,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1857,(R (R Z6986 u46 46) u110 110),Z1857,Z1857⟩,(R u57 Z2956 57)⟩,⟨⟨Z475,(R Z4368 u22 22),Z475,Z475⟩,⟨(R (R Z1251 u72 72) u120 120),Z6000,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u121 Z2100 121),Z7207,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u56 Z3272 56)⟩,⟨⟨Z645,Z4644,Z645,Z645⟩,⟨(R u21 Z1455 21),Z6340,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2399,Z7444,Z2399,Z2399⟩,Z3489⟩,⟨⟨Z784,(R (R (R Z4805 u8 8) u22 22) u72 72),Z784,Z784⟩,⟨Z1621,Z6759,Z1621,Z1621⟩,⟨(R u116 Z2687 116),(R (R Z7754 u46 46) u110 110),(R u116 Z2687 116),(R u116 Z2687 116)⟩,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3841,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z829 u72 72),(R (R Z4849 u8 8) u72 72),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6840,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R Z2803 u120 120),(R (R Z7834 u46 46) u110 110),(R Z2803 u120 120),(R Z2803 u120 120)⟩⟩,⟨⟨(R Z192 u72 72),Z4128,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u53 53),(R Z5213 u22 22),(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u53 53),(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u53 53)⟩,⟨(R u101 Z1899 101),Z7038,(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R (R Z3073 u44 44) u52 52)⟩,⟨⟨(R u27 Z518 27),Z4466,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1347,Z6106,Z1347,Z1347⟩,⟨(R u108 Z2200 108),Z7284,(R u108 Z2200 108),(R u108 Z2200 108)⟩,Z3327⟩,⟨⟨Z700,(R (R Z4733 u8 8) u72 72),Z700,Z700⟩,⟨(R Z1524 u22 22),(R (R Z6547 u46 46) u110 110),(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨Z2470,(R (R Z7516 u46 46) u110 110),Z2470,Z2470⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z3974 u8 8) u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z918,(R (R Z4882 u8 8) u72 72),Z918,Z918⟩,⟨Z1765,(R Z6882 u128 128),Z1765,Z1765⟩,(R u56 Z2879 56)⟩,⟨⟨Z300,Z4190,Z300,Z300⟩,⟨Z1148,(R Z5480 u22 22),Z1148,Z1148⟩,⟨(R u37 Z1962 37),Z7110,(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u121 Z3144 121)⟩,⟨⟨Z582,Z4528,Z582,Z582⟩,⟨(R u91 Z1385 91),Z6201,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2265 108),Z7354,(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z3382⟩,⟨⟨Z728,(R (R Z4765 u8 8) u72 72),Z728,Z728⟩,⟨Z1544,Z6618,Z1544,Z1544⟩,⟨(R Z2562 u52 52),(R Z7560 u128 128),(R Z2562 u52 52),(R Z2562 u52 52)⟩,Z3635⟩⟩,⟨⟨⟨Z88,(R (R Z4003 u8 8) u72 72),Z88,Z88⟩,⟨(R u91 Z970 91),Z5070,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1845,Z6935,Z1845,Z1845⟩,(R u121 Z2943 121)⟩,⟨⟨Z429,Z4310,Z429,Z429⟩,⟨Z1201,Z5842,Z1201,Z1201⟩,⟨(R (R Z2033 u8 8) u38 38),Z7164,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,Z3234⟩,⟨⟨(R u108 Z611 108),Z4586,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u27 Z1404 27),Z6293,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u101 Z2316 101),(R Z7391 u128 128),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3443⟩,⟨⟨Z768,(R (R Z4788 u8 8) u72 72),Z768,Z768⟩,⟨(R u91 Z1584 91),Z6714,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2592,(R (R Z7699 u46 46) u110 110),Z2592,Z2592⟩,Z3694⟩⟩,⟨⟨⟨Z141,(R (R Z4042 u8 8) u72 72),Z141,Z141⟩,⟨Z1018,Z5158,Z1018,Z1018⟩,⟨(R u116 (R u108 Z1861 108) 116),(R Z7000 u128 128),(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,(R u121 Z2976 121)⟩,⟨⟨Z482,Z4396,Z482,Z482⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6012,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R (R Z2138 u44 44) u46 46),(R (R Z7232 u46 46) u110 110),(R (R Z2138 u44 44) u46 46),(R (R Z2138 u44 44) u46 46)⟩,Z3276⟩,⟨⟨Z668,Z4664,Z668,Z668⟩,⟨Z1483,(R (R Z6378 u46 46) u110 110),Z1483,Z1483⟩,⟨Z2415,(R Z7452 u128 128),Z2415,Z2415⟩,Z3496⟩,⟨⟨(R Z798 u8 8),(R (R (R Z4811 u8 8) u22 22) u72 72),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1631,Z6783,Z1631,Z1631⟩,⟨(R (R u116 Z2694 116) u120 120),(R Z7767 u128 128),(R (R u116 Z2694 116) u120 120),(R (R u116 Z2694 116) u120 120)⟩,Z3760⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25375 ok25375)
