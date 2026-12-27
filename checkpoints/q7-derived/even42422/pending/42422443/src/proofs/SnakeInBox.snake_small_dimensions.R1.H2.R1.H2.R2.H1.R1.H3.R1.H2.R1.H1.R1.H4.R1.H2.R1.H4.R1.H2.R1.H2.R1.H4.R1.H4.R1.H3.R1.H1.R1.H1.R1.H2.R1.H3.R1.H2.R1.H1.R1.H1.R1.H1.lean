import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s35465 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326269) (lf 57349) (lf 57349)) (node (lf 55528894308389) (lf 136350717116456) (lf 55528894308389) (lf 55528894308389)) (node (lf 96718788228421268288241712) (lf 9372063005305799114848) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16846266603) (lf 9445723845626832846880) (lf 16846266603) (lf 16846266603))) (node (node (lf 110511187370117) (lf 3408255) (lf 110511187370117) (lf 110511187370117)) (node (lf 59926672416805) (lf 126458870415456) (lf 59926672416805) (lf 59926672416805)) (node (lf 876635) (lf 78074720927756) (lf 876635) (lf 876635)) (node (lf 1666398940121808978) (lf 130856648556636) (lf 1666398940121808978) (lf 1666398940121808978))) (node (node (lf 14429642899) (lf 131952670761000) (lf 14429642899) (lf 14429642899)) (node (lf 1080969475564880040) (lf 1080987066340999196) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 14430134423) (lf 9445669791436188024844) (lf 14430134423) (lf 14430134423)) (lf 141304224719037)) (node (node (lf 121506840682637) (lf 1144031962425442390) (lf 121506840682637) (lf 121506840682637)) (node (lf 33539064438813) (lf 9371810775139363586092) (lf 33539064438813) (lf 33539064438813)) (node (lf 70925010313249) (lf 87971265249306) (lf 70925010313249) (lf 70925010313249)) (lf 3383707))) (node (node (node (lf 1335431) (lf 3178833) (lf 1335431) (lf 1335431)) (node (lf 125906229469349) (lf 105564793733166) (lf 125906229469349) (lf 125906229469349)) (node (lf 141300197695649) (lf 7231754255613330292744) (lf 141300197695649) (lf 141300197695649)) (node (lf 139104127639781) (lf 8117360116132747804708) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 24740957888517) (lf 15301959780) (lf 24740957888517) (lf 24740957888517)) (node (lf 130304812884133) (lf 139654620758136) (lf 130304812884133) (lf 130304812884133)) (node (lf 15906611405) (lf 6051252709085342334988) (lf 15906611405) (lf 15906611405)) (node (lf 16980582645) (lf 120958090969136) (lf 16980582645) (lf 16980582645))) (node (node (lf 828750302635278472) (lf 1135002772938129454) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1515687) (lf 8412580075608140677150) (lf 1515687) (lf 1515687)) (node (lf 16711852185) (lf 87970459942926) (lf 16711852185) (lf 16711852185)) (lf 1720445434923532350)) (node (node (lf 88521357582479) (lf 1135043454868357240) (lf 88521357582479) (lf 88521357582479)) (node (lf 106115557187741) (lf 1080966177230372916) (lf 106115557187741) (lf 106115557187741)) (node (lf 15772459235) (lf 129752707727386) (lf 15772459235) (lf 15772459235)) (lf 3260687))) (node (node (node (lf 9463472261) (lf 3408225) (lf 9463472261) (lf 9463472261)) (node (lf 11745435815) (lf 123157785346106) (lf 11745435815) (lf 11745435815)) (node (lf 125908377247941) (lf 8707601867903835865096) (lf 125908377247941) (lf 125908377247941)) (node (lf 9298226494919463764140) (lf 9445723847825856102436) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 9961593105864873598986) (lf 131951597019160) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 131404458762415) (lf 9150341751067296202780) (lf 131404458762415) (lf 131404458762415)) (node (lf 1080987069898653896) (lf 90169349013516) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 140754200461496) (lf 9445804930211334963268) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 8043492070650799079562) (lf 963872584167505978) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12416622761) (lf 9371810772940340330536) (lf 12416622761) (lf 12416622761)) (node (lf 14698569883) (lf 96766553096206) (lf 14698569883) (lf 14698569883)) (lf 70927023611969)) (node (node (lf 35736342732825) (lf 95667980976156) (lf 35736342732825) (lf 35736342732825)) (node (lf 7084401006900703232156) (lf 9371954901322555981888) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 134706081079461) (lf 140747824168986) (lf 134706081079461) (lf 134706081079461)) (lf 3490079))) (node (node (node (lf 10134610055) (lf 3252619) (lf 10134610055) (lf 10134610055)) (node (lf 89462576903014139050622984) (lf 123158724870216) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 44535120437257) (lf 8781496930589865377800) (lf 44535120437257) (lf 44535120437257)) (node (lf 132507192107185) (lf 129754989428796) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 5704687641) (lf 1144000076588236828) (lf 5704687641) (lf 5704687641)) (node (lf 1369129474381430828) (lf 7379562406379015110684) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 6241820741) (lf 8117360102938608271372) (lf 6241820741) (lf 6241820741)) (lf 70926889492573)) (node (node (lf 4093911069) (lf 963880280748900424) (lf 4093911069) (lf 4093911069)) (node (lf 138001528627387) (lf 1117024660258488360) (lf 138001528627387) (lf 138001528627387)) (node (lf 139103322218715) (lf 103363622961166) (lf 139103322218715) (lf 139103322218715)) (lf 141304224555201)) (node (node (lf 123708011454617) (lf 109961766567966) (lf 123708011454617) (lf 123708011454617)) (node (lf 12953575599) (lf 1080990367828721736) (lf 12953575599) (lf 12953575599)) (node (lf 8121016393) (lf 8117360113933724549152) (lf 8121016393) (lf 8121016393)) (lf 3178801)))) (node (node (node (node (lf 155655) (lf 3522881) (lf 155655) (lf 155655)) (node (lf 88255274378863047984037892) (lf 102266124582956) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 141300197744829) (lf 1117024664285020260) (lf 141300197744829) (lf 141300197744829)) (node (lf 68726792478821) (lf 9445804910420125663264) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 900803497552822404) (lf 10470121500) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 33538124849165) (lf 139653010145376) (lf 33538124849165) (lf 33538124849165)) (node (lf 1679499) (lf 78074720927756) (lf 1679499) (lf 1679499)) (node (lf 2056419) (lf 2097280) (lf 2056419) (lf 2056419))) (node (node (lf 7895918115861830975622) (lf 864785695783780396) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11363716799950966136868) (lf 9150611967044938924060) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 14430150809) (lf 9445723834631716569100) (lf 14430150809) (lf 14430150809)) (lf 139104664527069)) (node (node (lf 990879889489084556) (lf 1117015862219309152) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 35738221977629) (lf 8412724198492798189612) (lf 35738221977629) (lf 35738221977629)) (node (lf 15101305041) (lf 8707583863400931000346) (lf 15101305041) (lf 15101305041)) (lf 3260681))) (node (node (node (lf 729663413244969092) (lf 3293521) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 125905692565637) (lf 136351119769646) (lf 125905692565637) (lf 125905692565637)) (node (lf 9445602264933595545760) (lf 6936615357632695353352) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 132507057823917) (lf 7674692301558441803812) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 9887652997285959254020) (lf 16912572540) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1062952877965025444) (lf 9150287705672744402968) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 5436465167) (lf 7231844329804901122060) (lf 5436465167) (lf 5436465167)) (node (lf 16980549861) (lf 8117450201319434911804) (lf 16980549861) (lf 16980549861))) (node (node (lf 85232590957988797898440714) (lf 954862086377865268) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1368215) (lf 8264916056523206393896) (lf 1368215) (lf 1368215)) (node (lf 16711753881) (lf 87970459942926) (lf 16711753881) (lf 16711753881)) (lf 140204578824383)) (node (node (lf 7010483411371519295630) (lf 94568200896536) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 139100906021037) (lf 1080973873811882036) (lf 139100906021037) (lf 139100906021037)) (node (lf 1053968771944571042) (lf 96767358402586) (lf 1053968771944571042) (lf 1053968771944571042)) (lf 3195157))) (node (node (node (lf 13221601413) (lf 3309929) (lf 13221601413) (lf 13221601413)) (node (lf 15503515811) (lf 138550948364346) (lf 15503515811) (lf 15503515811)) (node (lf 1026937276696404100) (lf 114358336749576) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 132507192090855) (lf 9445804912619148918820) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 95667109314694) (lf 774704907143184412) (lf 95667109314694) (lf 95667109314694)) (node (lf 855780697969049742) (lf 7084324429206577840156) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 131956429430984) (lf 96766418878476) (lf 131956429430984) (lf 131956429430984)) (node (lf 8523833403) (lf 129756331606096) (lf 8523833403) (lf 8523833403))) (node (node (lf 1286173) (lf 1144016569262653498) (lf 1286173) (lf 1286173)) (node (lf 12953526425) (lf 9150485872852442087464) (lf 12953526425) (lf 12953526425)) (node (lf 68725987057755) (lf 120955809267726) (lf 68725987057755) (lf 68725987057755)) (lf 70926620958785)) (node (node (lf 10625756950164884652056) (lf 109961632350236) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 9298010295745849426076) (lf 1144046259633373248) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1099008066820260004) (lf 90170691190816) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3277089))) (node (node (node (lf 1368199) (lf 3449251) (lf 1368199) (lf 1368199)) (node (lf 101716705222821) (lf 138551887888456) (lf 101716705222821) (lf 101716705222821)) (node (lf 1646789) (lf 8117504215927661133832) (lf 1646789) (lf 1646789)) (node (lf 141303419347153) (lf 120959433146436) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10182981059645553180690) (lf 1008893187278503966) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 132503030849709) (lf 1080969474154692636) (lf 132503030849709) (lf 132503030849709)) (node (lf 14832804051) (lf 7231970430594467725324) (lf 14832804051) (lf 14832804051)) (lf 68726792364093)) (node (node (lf 51131384602653) (lf 963886877818667092) (lf 51131384602653) (lf 51131384602653)) (node (lf 137451705696443) (lf 9372080988917983051816) (lf 137451705696443) (lf 137451705696443)) (node (lf 139103322218709) (lf 8707745986390446866446) (lf 139103322218709) (lf 139103322218709)) (lf 9482770506747171700960)) (node (node (lf 1008911880453079196) (lf 138549069316126) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 12819325087) (lf 1144046260170244168) (lf 12819325087) (lf 12819325087)) (node (lf 8120999977) (lf 8117414157129253093408) (lf 8120999977) (lf 8120999977)) (lf 3326257)))) (node (node (node (node (lf 548883) (lf 3227973) (lf 548883) (lf 548883)) (node (lf 125905424130211) (lf 117659287601196) (lf 125905424130211) (lf 125905424130211)) (node (lf 106115557171377) (lf 1117024664419237990) (lf 106115557171377) (lf 106115557171377)) (node (lf 1639378441399517284) (lf 114360215797796) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 900812294652502148) (lf 11678081070) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 11068532865974057410596) (lf 138553766936676) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 128657491853450) (lf 5903651734897633214476) (lf 128657491853450) (lf 128657491853450)) (node (lf 2007157) (lf 8117414165925346115632) (lf 2007157) (lf 2007157))) (node (node (lf 10330428900450345598984) (lf 131952939196460) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 103366442524836) (lf 1135039057962696732) (lf 103366442524836) (lf 103366442524836)) (node (lf 16711868617) (lf 9445795892225754628108) (lf 16711868617) (lf 16711868617)) (lf 9445872513900345131228)) (node (node (lf 990895282853224588) (lf 131956697292900) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 68723839311901) (lf 1080989266438029356) (lf 68723839311901) (lf 68723839311901)) (node (lf 123709890896033) (lf 8781388854094412939290) (lf 123709890896033) (lf 123709890896033)) (lf 3195149))) (node (node (node (lf 2483101701) (lf 3424599) (lf 2483101701) (lf 2483101701)) (node (lf 8412490009117514285188) (lf 109963242962996) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 565315) (lf 6051252706886319079432) (lf 565315) (lf 565315)) (node (lf 139104127590605) (lf 7674728330355460833316) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 918820095354028164) (lf 810731505138958360) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1433647) (lf 1080950782456741916) (lf 1433647) (lf 1433647)) (node (lf 1513262256791076936) (lf 8781370831999322030092) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 16443547829) (lf 114362363281476) (lf 16443547829) (lf 16443547829))) (node (node (lf 102814874558611) (lf 1035926879670681652) (lf 102814874558611) (lf 102814874558611)) (node (lf 3825639449) (lf 1080962877890134056) (lf 3825639449) (lf 3825639449)) (node (lf 1117010369560772760) (lf 6493992582353198022670) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 140754603065534)) (node (node (lf 855771900802154638) (lf 125354526933016) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 139101174472885) (lf 9298023806540972556346) (lf 139101174472885) (lf 139101174472885)) (node (lf 7315693605) (lf 8117450182627737239578) (lf 7315693605) (lf 7315693605)) (lf 3375385))) (node (node (node (lf 1006706695) (lf 3260781) (lf 1006706695) (lf 1006706695)) (node (lf 8486285992611741450374) (lf 125357211287616) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15503908999) (lf 130851011411976) (lf 15503908999) (lf 15503908999)) (node (lf 131407411994799) (lf 120958090969136) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 221203) (lf 900805696709787676) (lf 221203) (lf 221203)) (node (lf 8781505959783715618958) (lf 6862999529118679597084) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14295916691) (lf 120955675049996) (lf 14295916691) (lf 14295916691)) (node (lf 16980598971) (lf 130856648556636) (lf 16980598971) (lf 16980598971))) (node (node (lf 51129505521691) (lf 1008911878976176192) (lf 51129505521691) (lf 51129505521691)) (node (lf 16711622809) (lf 8412724196293774934056) (lf 16711622809) (lf 16711622809)) (node (lf 53332555767837) (lf 140747018862606) (lf 53332555767837) (lf 53332555767837)) (lf 141304358969569)) (node (node (lf 106113677910173) (lf 125354795368476) (lf 106113677910173) (lf 106113677910173)) (node (lf 4362592303) (lf 8412670170690432434248) (lf 4362592303) (lf 4362592303)) (node (lf 1892455) (lf 107762877497376) (lf 1892455) (lf 1892455)) (lf 3260709))) (node (node (node (lf 9740205143286557491204) (lf 3219847) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 828759099802173604) (lf 16107864148) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1646729) (lf 120955406614536) (lf 1646729) (lf 1646729)) (node (lf 1153054011731837136) (lf 140750642741316) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 2080579607) (lf 774711504212951080) (lf 2080579607) (lf 2080579607)) (node (lf 106114751766697) (lf 8265042150715703230492) (lf 106114751766697) (lf 106114751766697)) (node (lf 16443482325) (lf 8117450174931155845132) (lf 16443482325) (lf 16443482325)) (lf 114852565098911132447113276)) (node (node (lf 51131384569869) (lf 131955623551060) (lf 51131384569869) (lf 51131384569869)) (node (lf 1548349) (lf 8264952087519248678956) (lf 1548349) (lf 1548349)) (node (lf 8265136760400524181660) (lf 120955809267726) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 9482770504547611443392)) (node (node (lf 11208532131) (lf 105564391079976) (lf 11208532131) (lf 11208532131)) (node (lf 17114325151) (lf 9150612004428334268512) (lf 17114325151) (lf 17114325151)) (node (lf 1621351947657871400) (lf 107762877497376) (lf 1621351947657871400) (lf 1621351947657871400)) (lf 3359031)))) (node (node (node (node (lf 1204357) (lf 3162443) (lf 1204357) (lf 1204357)) (node (lf 99517413531813) (lf 136350985551916) (lf 99517413531813) (lf 99517413531813)) (node (lf 141300197728433) (lf 5682227753418909384712) (lf 141300197728433) (lf 141300197728433)) (node (lf 1639378441399468076) (lf 130852890460196) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 1155211) (lf 13422911560) (lf 1155211) (lf 1155211)) (node (lf 103915728511117) (lf 16644964472) (lf 103915728511117) (lf 103915728511117)) (node (lf 14027432077) (lf 7674539165976971395084) (lf 14027432077) (lf 14027432077)) (node (lf 8389566565) (lf 8117450194722365145136) (lf 8389566565) (lf 8389566565))) (node (node (lf 101715631349897) (lf 810743599766863918) (lf 101715631349897) (lf 101715631349897)) (node (lf 134153036538020) (lf 8412471989217083588638) (lf 134153036538020) (lf 134153036538020)) (node (lf 16711950549) (lf 6936669404126758780942) (lf 16711950549) (lf 16711950549)) (lf 9335178535360133824700)) (node (node (lf 10551816850933027127318) (lf 1135033559263707238) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 68723570745373) (lf 9372062976718496792620) (lf 68723570745373) (lf 68723570745373)) (node (lf 17248821409) (lf 107762474844186) (lf 17248821409) (lf 17248821409)) (lf 3326221))) (node (node (node (lf 4630618117) (lf 3277149) (lf 4630618117) (lf 4630618117)) (node (lf 1368103) (lf 139650057355316) (lf 1368103) (lf 1368103)) (node (lf 11953868501719538221060) (lf 6493992579054663139336) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 9298240007368016167116) (lf 8117504231320823922724) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1171471) (lf 963853892469833752) (lf 1171471) (lf 1171471)) (node (lf 11142328850567594819598) (lf 7822176177757792567324) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 184724396580936) (lf 6936714439023520940044) (lf 184724396580936) (lf 184724396580936)) (node (lf 1693423836756607032) (lf 9445723865418042146884) (lf 1693423836756607032) (lf 1693423836756607032))) (node (node (lf 120407194820755) (lf 1144013270727770164) (lf 120407194820755) (lf 120407194820755)) (node (lf 8120705081) (lf 8412580081105698816040) (lf 8120705081) (lf 8120705081)) (node (lf 6241869851) (lf 90169483231246) (lf 6241869851) (lf 6241869851)) (lf 70927023841377)) (node (node (lf 35736342749213) (lf 139648178307096) (lf 35736342749213) (lf 35736342749213)) (node (lf 103915996946589) (lf 8412724209487914467392) (lf 103915996946589) (lf 103915996946589)) (node (lf 130307497681093) (lf 8707854079378573721626) (lf 130307497681093) (lf 130307497681093)) (lf 3277083))) (node (node (node (lf 9597689991) (lf 3309935) (lf 9597689991) (lf 9597689991)) (node (lf 3288670245) (lf 138551351017536) (lf 3288670245) (lf 3288670245)) (node (lf 126458200129670) (lf 8117360100739585015816) (lf 126458200129670) (lf 126458200129670)) (node (lf 1144046262788374702) (lf 107764756545596) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 115459056910483) (lf 1035913685531148316) (lf 115459056910483) (lf 115459056910483)) (node (lf 35737416622125) (lf 7084387479601361141788) (lf 35737416622125) (lf 35737416622125)) (node (lf 981902380739747986) (lf 140746884644876) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 16846250171) (lf 140753327095916) (lf 16846250171) (lf 16846250171))) (node (node (lf 33537051025421) (lf 1116998270033264704) (lf 33537051025421) (lf 33537051025421)) (node (lf 1414197357364871227) (lf 1080989266169593896) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 12839366271999406669852) (lf 8707655914397899292686) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 141304224751857)) (node (node (lf 123708011454623) (lf 139648446742556) (lf 123708011454623) (lf 123708011454623)) (node (lf 4228341791) (lf 8486529204579442917448) (lf 4228341791) (lf 4228341791)) (node (lf 130857387704486) (lf 129753110380576) (lf 130857387704486) (lf 130857387704486)) (lf 3440941))) (node (node (node (lf 9740205152083657170948) (lf 3441021) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 828759099802157192) (lf 123159664394326) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 14027399305) (lf 129751499767816) (lf 14027399305) (lf 14027399305)) (node (lf 1153054011597390000) (lf 130855843250256) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 10671562903) (lf 954855489308098600) (lf 10671562903) (lf 10671562903)) (node (lf 864788446912544936) (lf 8412670146501176623132) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1761367) (lf 8117504218126684389388) (lf 1761367) (lf 1761367)) (lf 139105067180253)) (node (node (lf 103914386186381) (lf 1026938372113596502) (lf 103914386186381) (lf 103914386186381)) (node (lf 68723839311931) (lf 8265006130714777223212) (lf 68723839311931) (lf 68723839311931)) (node (lf 9298167940976408625308) (lf 129751902421006) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 3318163)) (node (node (lf 1351717) (lf 123156577386536) (lf 1351717) (lf 1351717)) (node (lf 70922862567473) (lf 1117024664016584800) (lf 70922862567473) (lf 70922862567473)) (node (lf 8255283307) (lf 114359947362336) (lf 8255283307) (lf 8255283307)) (lf 3391803))))) (node (node (node (node (node (lf 155653) (lf 3350935) (lf 155653) (lf 155653)) (node (lf 55528894341157) (lf 138549740404776) (lf 55528894341157) (lf 55528894341157)) (node (lf 96718788228421268288241696) (lf 9372081019704308629600) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040943843) (lf 129753110380576) (lf 16040943843) (lf 16040943843))) (node (node (lf 110512261111941) (lf 3441023) (lf 110512261111941) (lf 110512261111941)) (node (lf 33538393350157) (lf 16107962464) (lf 33538393350157) (lf 33538393350157)) (node (lf 12175328519692063621130) (lf 6493893502061884063756) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 2056437) (lf 140752253354076) (lf 2056437) (lf 2056437))) (node (node (lf 10671546503) (lf 1134999474403246120) (lf 10671546503) (lf 10671546503)) (node (lf 1080969475564863656) (lf 9150593952646429409308) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 15101255893) (lf 120955675049996) (lf 15101255893) (lf 15101255893)) (lf 141304224653533)) (node (node (lf 121508719763613) (lf 1026943869671735392) (lf 121508719763613) (lf 121508719763613)) (node (lf 68723570860077) (lf 1080973873275011116) (lf 68723570860077) (lf 68723570860077)) (node (lf 70925010214945) (lf 6936696432321592819738) (lf 70925010214945) (lf 70925010214945)) (lf 3178761))) (node (node (node (lf 1204363) (lf 3211601) (lf 1204363) (lf 1204363)) (node (lf 125905424130181) (lf 109962840309806) (lf 125905424130181) (lf 125905424130181)) (node (lf 141300197630113) (lf 8117197971152999383048) (lf 141300197630113) (lf 141300197630113)) (node (lf 130307900350637) (lf 96768029491236) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 1206980094170578948) (lf 15436177510) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 130303739076749) (lf 139654889193596) (lf 130303739076749) (lf 130303739076749)) (node (lf 14832738445) (lf 87970325725196) (lf 14832738445) (lf 14832738445)) (node (lf 16712114405) (lf 8707854091473201627184) (lf 16712114405) (lf 16712114405))) (node (node (lf 1269787) (lf 837768496066019380) (lf 1269787) (lf 1269787)) (node (lf 1515671) (lf 9150539910550412492830) (lf 1515671) (lf 1515671)) (node (lf 16711950537) (lf 6493974567954688507918) (lf 16711950537) (lf 16711950537)) (lf 1720444884832075838)) (node (node (lf 105014166282383) (lf 1144050654123114616) (lf 105014166282383) (lf 105014166282383)) (node (lf 139101174472891) (lf 9297996781644673400884) (lf 139101174472891) (lf 139101174472891)) (node (lf 15772475619) (lf 130852219371546) (lf 15772475619) (lf 15772475619)) (lf 3293455))) (node (node (node (lf 11074084997) (lf 3440993) (lf 11074084997) (lf 11074084997)) (node (lf 11342766215) (lf 125356808634426) (lf 11342766215) (lf 11342766215)) (node (lf 1026937276964864197) (lf 96766150443016) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 9298240007367613317292) (lf 129753378816036) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 81605370723245044522893318) (lf 1134990678310223896) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 131403519221903) (lf 9297915703657241051164) (lf 131403519221903) (lf 131403519221903)) (node (lf 123159329734856) (lf 8707601870102859120652) (lf 123159329734856) (lf 123159329734856)) (node (lf 2056315) (lf 120960238452816) (lf 2056315) (lf 2056315))) (node (node (lf 8043618172539944263818) (lf 1008908580441292858) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12416622745) (lf 8412616109902717845544) (lf 12416622745) (lf 12416622745)) (node (lf 16846119067) (lf 103363622961166) (lf 16846119067) (lf 16846119067)) (lf 70926889590881)) (node (node (lf 53328528777241) (lf 98966515908636) (lf 53328528777241) (lf 53328528777241)) (node (lf 9298023808194401697964) (lf 9298185939426093072448) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 130307497435301) (lf 8781713113267584204826) (lf 130307497435301) (lf 130307497435301)) (lf 3178785))) (node (node (node (lf 11208351879) (lf 3375481) (lf 11208351879) (lf 11208351879)) (node (lf 97318121824421) (lf 125357748158536) (lf 97318121824421) (lf 97318121824421)) (node (lf 4899512329) (lf 107761266884616) (lf 4899512329) (lf 4899512329)) (node (lf 141303419363537) (lf 130854501072956) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 5704687645) (lf 837756401438113822) (lf 5704687645) (lf 5704687645)) (node (lf 1369129474381430824) (lf 7822284264148849655836) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 7852499029) (lf 96766418878476) (lf 7852499029) (lf 7852499029)) (lf 70926889492541)) (node (node (lf 6241394717) (lf 1008916277022687304) (lf 6241394717) (lf 6241394717)) (node (lf 138001394393243) (lf 1135039058768003112) (lf 138001394393243) (lf 138001394393243)) (node (lf 123709890977949) (lf 8781496933888400261134) (lf 123709890977949) (lf 123709890977949)) (lf 141303956250817)) (node (node (lf 864779649745649816) (lf 123155906297886) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 12953575583) (lf 9150620998433449492552) (lf 12953575583) (lf 12953575583)) (node (lf 8121016361) (lf 96767761055776) (lf 8121016361) (lf 8121016361)) (lf 3211569)))) (node (node (node (node (lf 286727) (lf 3547567) (lf 286727) (lf 286727)) (node (lf 88255274414894044227608580) (lf 105564659515436) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 106115691323553) (lf 9298276031209849946212) (lf 106115691323553) (lf 106115691323553)) (node (lf 59930565189677) (lf 96768029491236) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 900812293645844612) (lf 10604339230) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 59927477723173) (lf 126459138850916) (lf 59927477723173) (lf 59927477723173)) (node (lf 1925339) (lf 8707502790911056789516) (lf 1925339) (lf 1925339)) (node (lf 2056403) (lf 130857722298476) (lf 2056403) (lf 2056403))) (node (node (lf 1253401) (lf 1008900883859898412) (lf 1253401) (lf 1253401)) (node (lf 103916265447589) (lf 9298185919634883772444) (lf 103916265447589) (lf 103916265447589)) (node (lf 15101255881) (lf 129751768203276) (lf 15101255881) (lf 15101255881)) (lf 139104664527037)) (node (node (lf 990895282853224602) (lf 1135030260728823904) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 68723839311925) (lf 1080987067414741036) (lf 68723839311925) (lf 68723839311925)) (node (lf 17248821469) (lf 6936714446720102334490) (lf 17248821469) (lf 17248821469)) (lf 3293449))) (node (node (node (lf 1089541) (lf 3342673) (lf 1089541) (lf 1089541)) (node (lf 125906229436549) (lf 139649654702126) (lf 125906229436549) (lf 125906229436549)) (node (lf 9445602264933595480224) (lf 78074452492296) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 139104396091597) (lf 8117414159328276348964) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 95118293049477) (lf 17046790270) (lf 95118293049477) (lf 95118293049477)) (node (lf 1062946280693858444) (lf 7379481339386699038744) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 7449731087) (lf 8117288045344570212364) (lf 7449731087) (lf 7449731087)) (node (lf 16980549845) (lf 9445615774628938547260) (lf 16980549845) (lf 16980549845))) (node (node (lf 87421711769747) (lf 963869285632622644) (lf 87421711769747) (lf 87421711769747)) (node (lf 104465954029718) (lf 7084360464600666636328) (lf 104465954029718) (lf 104465954029718)) (node (lf 1117015867253227720) (lf 8707583856803861233678) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 140754603163886)) (node (node (lf 720663361889681550) (lf 105563317338136) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 139100906021021) (lf 1080987067951611956) (lf 139100906021021) (lf 139100906021021)) (node (lf 1876069) (lf 7231970438291049119770) (lf 1876069) (lf 1876069)) (lf 3227925))) (node (node (node (lf 13221798021) (lf 3178861) (lf 13221798021) (lf 13221798021)) (node (lf 11745419399) (lf 139650460008506) (lf 11745419399) (lf 11745419399)) (node (lf 1026937276964839556) (lf 120955406614536) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 140203907735783) (lf 103365904662576) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 95668115988618) (lf 810733704162213916) (lf 95668115988618) (lf 95668115988618)) (node (lf 1071961176731410598) (lf 1080958479038251036) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 5839167571) (lf 103363488743436) (lf 5839167571) (lf 5839167571)) (node (lf 17114833147) (lf 130855843250256) (lf 17114833147) (lf 17114833147))) (node (node (lf 2214830107) (lf 900825487919087680) (lf 2214830107) (lf 2214830107)) (node (lf 16711688377) (lf 8265096200508301541416) (lf 16711688377) (lf 16711688377)) (node (lf 51133398294557) (lf 1163278) (lf 51133398294557) (lf 51133398294557)) (lf 141304359002361)) (node (node (lf 10625756967207516225564) (lf 116558702215196) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 9298023808193998979228) (lf 9298276011418640646208) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1062975421309026468) (lf 8707601881097975398432) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3326241))) (node (node (node (lf 1122313) (lf 3473785) (lf 1122313) (lf 1122313)) (node (lf 97318121808009) (lf 139651399532616) (lf 97318121808009) (lf 97318121808009)) (node (lf 13490495625) (lf 114358336749576) (lf 13490495625) (lf 13490495625)) (node (lf 141303419347121) (lf 1605700) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 10182981059645553131524) (lf 1035914785042776094) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 106114751783081) (lf 9150449837458353291292) (lf 106114751783081) (lf 106114751783081)) (node (lf 14295916741) (lf 8117414146134136815628) (lf 14295916741) (lf 14295916741)) (lf 114852675792889672658419772)) (node (node (lf 4093878285) (lf 1008922874092453972) (lf 4093878285) (lf 4093878285)) (node (lf 1126004373065261210) (lf 1080959579623637036) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 139103322218653) (lf 9445615749340171108366) (lf 139103322218653) (lf 139103322218653)) (lf 9482770506747171700928)) (node (node (lf 1008911880453079192) (lf 94569274638376) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 17114325179) (lf 8412724220483030745172) (lf 17114325179) (lf 17114325179)) (node (lf 6778593321) (lf 103364830920736) (lf 6778593321) (lf 6778593321)) (lf 3375413)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260741) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 99517413499043) (lf 123156845821996) (lf 99517413499043) (lf 99517413499043)) (node (lf 106115557171361) (lf 1135043461646352504) (lf 106115557171361) (lf 106115557171361)) (node (lf 1639370194860933164) (lf 120957285662756) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 106507) (lf 12080734260) (lf 106507) (lf 106507)) (node (lf 103915728511141) (lf 139653278580836) (lf 103915728511141) (lf 103915728511141)) (node (lf 14027432133) (lf 84671790792716) (lf 14027432133) (lf 14027432133)) (node (lf 8389599349) (lf 103365904662576) (lf 8389599349) (lf 8389599349))) (node (node (lf 88520954929289) (lf 1116987274916986924) (lf 88520954929289) (lf 88520954929289)) (node (lf 1098981675520925860) (lf 1144046257217454108) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 14430052505) (lf 6051225688587089690638) (lf 14430052505) (lf 14430052505)) (lf 9445872513900345131196)) (node (node (lf 1302559) (lf 1117018061242564708) (lf 1302559) (lf 1302559)) (node (lf 33538661785629) (lf 1117024660526923820) (lf 33538661785629) (lf 33538661785629)) (node (lf 141302345474209) (lf 9445471640749164757018) (lf 141302345474209) (lf 141302345474209)) (lf 3244301))) (node (node (node (lf 4630585349) (lf 3178845) (lf 4630585349) (lf 4630585349)) (node (lf 8412526037914533249156) (lf 123157382692916) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1613893) (lf 6936696422425988169736) (lf 1613893) (lf 1613893)) (node (lf 139104127590573) (lf 8117450188125295378468) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 918828891447050372) (lf 864774700667502616) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 34637904994319) (lf 6346436651858344083484) (lf 34637904994319) (lf 34637904994319)) (node (lf 1513262256791076936) (lf 9445453618654073847820) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 16443416757) (lf 9445669822222513602628) (lf 16443416757) (lf 16443416757))) (node (node (lf 120407060603027) (lf 131953476067380) (lf 120407060603027) (lf 120407060603027)) (node (lf 8120639541) (lf 7084387486198430908456) (lf 8120639541) (lf 8120639541)) (node (lf 1117015867253129368) (lf 6936714440123032567822) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 140204511707326)) (node (node (lf 855771350710796430) (lf 16107372568) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 106115557073053) (lf 8412670162993851039802) (lf 106115557073053) (lf 106115557073053)) (node (lf 7852564549) (lf 107762474844186) (lf 7852564549) (lf 7852564549)) (lf 3424537))) (node (node (node (lf 1543577607) (lf 3309933) (lf 1543577607) (lf 1543577607)) (node (lf 1384489) (lf 126456722931776) (lf 1384489) (lf 1384489)) (node (lf 15436792008) (lf 140746616209416) (lf 15436792008) (lf 15436792008)) (node (lf 140203773452463) (lf 1441840) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10403111059) (lf 954848892238331932) (lf 10403111059) (lf 10403111059)) (node (lf 1071961176664227982) (lf 7084360458003596869660) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14698602707) (lf 1146892) (lf 14698602707) (lf 14698602707)) (node (lf 17114816747) (lf 140752253354076) (lf 17114816747) (lf 17114816747))) (node (node (lf 1946378253) (lf 1026926277485690944) (lf 1946378253) (lf 1946378253)) (node (lf 9150449853405299277976) (lf 1080987067146305576) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 68725987057693) (lf 7231916388498450808846) (lf 68725987057693) (lf 68725987057693)) (lf 141304358969537)) (node (node (lf 123705863954589) (lf 16107405340) (lf 123705863954589) (lf 123705863954589)) (node (lf 4362592287) (lf 1080980472223924296) (lf 4362592287) (lf 4362592287)) (node (lf 16040911075) (lf 114359947362336) (lf 16040911075) (lf 16040911075)) (lf 3309861))) (node (node (node (lf 9740205152082650513412) (lf 3375485) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 792726454291169416) (lf 136353669906516) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 14027399365) (lf 8707854069482969071624) (lf 14027399365) (lf 14027399365)) (node (lf 1153054011731837104) (lf 120960238452816) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 5838675991) (lf 810740301231980584) (lf 5838675991) (lf 5838675991)) (node (lf 132503030833321) (lf 8412616103305648078876) (lf 132503030833321) (lf 132503030833321)) (node (lf 16443416773) (lf 107761535320076) (lf 16443416773) (lf 16443416773)) (lf 114852675792886373586534460)) (node (node (lf 88521223397517) (lf 1135023663659057236) (lf 88521223397517) (lf 88521223397517)) (node (lf 35738222026805) (lf 9297969755648862617644) (lf 35738222026805) (lf 35738222026805)) (node (lf 9298167940976811344028) (lf 8707854072781503954958) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 9482761497348356702400)) (node (node (lf 15235063971) (lf 109962437656616) (lf 15235063971) (lf 15235063971)) (node (lf 9371810785588751483038) (lf 9298185957018279116896) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1621361843262521384) (lf 8707745996286051516448) (lf 1621361843262521384) (lf 1621361843262521384)) (lf 3408183)))) (node (node (node (node (lf 1335429) (lf 3195211) (lf 1335429) (lf 1335429)) (node (lf 95119098552453) (lf 138550008840236) (lf 95119098552453) (lf 95119098552453)) (node (lf 141300197728417) (lf 76974940848136) (lf 141300197728417) (lf 141300197728417)) (node (lf 132507057873125) (lf 140748495257636) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 1171595) (lf 14228217940) (lf 1171595) (lf 1171595)) (node (lf 130304812916909) (lf 16913399932) (lf 130304812916909) (lf 130304812916909)) (node (lf 14832738501) (lf 8117261023746805940236) (lf 14832738501) (lf 14832738501)) (node (lf 8389566549) (lf 107763951239216) (lf 8389566549) (lf 8389566549))) (node (node (lf 10805780617) (lf 954858787842981934) (lf 10805780617) (lf 10805780617)) (node (lf 516153) (lf 8412490003615593103390) (lf 516153) (lf 516153)) (node (lf 15101239449) (lf 84671925010446) (lf 15101239449) (lf 15101239449)) (lf 9445872510601273245884)) (node (node (lf 88521357615255) (lf 136355549110392) (lf 88521357615255) (lf 88521357615255)) (node (lf 95509714830349899516968988) (lf 9372080991117006307372) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 141302345375905) (lf 114359544709146) (lf 141302345375905) (lf 141302345375905)) (lf 3162383))) (node (node (node (lf 303109) (lf 3293533) (lf 303109) (lf 303109)) (node (lf 3154452519) (lf 105565599039546) (lf 3154452519) (lf 3154452519)) (node (lf 11953940559313576148996) (lf 6936714436824497684488) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9298240007368016167084) (lf 114360215797796) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 9961448981879698046982) (lf 1008889888743620632) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 97318524477583) (lf 8264898035527627112476) (lf 97318524477583) (lf 97318524477583)) (node (lf 132505178579145) (lf 7231862344203410636812) (lf 132505178579145) (lf 132505178579145)) (node (lf 17249018101) (lf 129755526299716) (lf 17249018101) (lf 17249018101))) (node (node (lf 120409073901723) (lf 864793392365174842) (lf 120409073901723) (lf 120409073901723)) (node (lf 8120639529) (lf 1080969474959999016) (lf 8120639529) (lf 8120639529)) (node (lf 14832853203) (lf 8707601871202370748430) (lf 14832853203) (lf 14832853203)) (lf 70927023841345)) (node (node (lf 35736342749209) (lf 86871887822876) (lf 35736342749209) (lf 35736342749209)) (node (lf 139100905971885) (lf 1080987068756918336) (lf 139100905971885) (lf 139100905971885)) (node (lf 130307497681061) (lf 9445723842328297963546) (lf 130307497681061) (lf 130307497681061)) (lf 3326235))) (node (node (node (lf 10134560903) (lf 3482023) (lf 10134560903) (lf 10134560903)) (node (lf 2751766537) (lf 139650862661696) (lf 2751766537) (lf 2751766537)) (node (lf 15436791942) (lf 96766150443016) (lf 15436791942) (lf 15436791942)) (node (lf 1144045712696983726) (lf 114361826410556) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 5704458259) (lf 131951865454620) (lf 5704458259) (lf 5704458259)) (node (lf 35737416622121) (lf 1080966175619760156) (lf 35737416622121) (lf 35737416622121)) (node (lf 1744981) (lf 6936768482219049484300) (lf 1744981) (lf 1744981)) (node (lf 16846119099) (lf 140753461313646) (lf 16846119099) (lf 16846119099))) (node (node (lf 51129237069837) (lf 1135012668542779456) (lf 51129237069837) (lf 51129237069837)) (node (lf 11585104751533025091610) (lf 9150611973642008690728) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 12839492374438441861148) (lf 8781442890692871716878) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 141304224751841)) (node (node (lf 106113677893785) (lf 92369580261406) (lf 106113677893785) (lf 106113677893785)) (node (lf 8523341883) (lf 1080989268317077576) (lf 8523341883) (lf 8523341883)) (node (lf 8121016421) (lf 130852622024736) (lf 8121016421) (lf 8121016421)) (lf 3457325))) (node (node (node (lf 92919001325703) (lf 3539325) (lf 92919001325703) (lf 92919001325703)) (node (lf 1417261) (lf 136353804124246) (lf 1417261) (lf 1417261)) (node (lf 745551) (lf 130851011411976) (lf 745551) (lf 745551)) (node (lf 1007733) (lf 140751448047696) (lf 1007733) (lf 1007733))) (node (node (lf 10268893319) (lf 1008898684836642856) (lf 10268893319) (lf 10268893319)) (node (lf 8855301943827497320616) (lf 9150539909450900865052) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 188022327492630) (lf 114358605185036) (lf 188022327492630) (lf 188022327492630)) (lf 139105067180221)) (node (node (lf 121506572230797) (lf 1035945571368353878) (lf 121506572230797) (lf 121506572230797)) (node (lf 33539064504365) (lf 8412580083304722071596) (lf 33539064504365) (lf 33539064504365)) (node (lf 1843297) (lf 130851414065166) (lf 1843297) (lf 1843297)) (lf 3416479)) (node (node (lf 55528088969251) (lf 125355600674856) (lf 55528088969251) (lf 55528088969251)) (node (lf 70922862567457) (lf 1135039062526099552) (lf 70922862567457) (lf 70922862567457)) (node (lf 8255299691) (lf 9445669802431304302624) (lf 8255299691) (lf 8255299691)) (lf 3440955))))) (node (node (node (node (node (lf 286725) (lf 3408193) (lf 286725) (lf 286725)) (node (lf 88253503491431971867082756) (lf 139649252048936) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 106115691421873) (lf 1080990369707769956) (lf 106115691421873) (lf 106115691421873)) (node (lf 16846282987) (lf 130852622024736) (lf 16846282987) (lf 16846282987))) (node (node (lf 110512261243017) (lf 3539327) (lf 110512261243017) (lf 110512261243017)) (node (lf 59927477755949) (lf 136354475212896) (lf 59927477755949) (lf 59927477755949)) (node (lf 1794253) (lf 6936615359831718608908) (lf 1794253) (lf 1794253)) (node (lf 2007267) (lf 1933420) (lf 2007267) (lf 2007267))) (node (node (lf 14429708439) (lf 1144006673658003496) (lf 14429708439) (lf 14429708439)) (node (lf 1482805) (lf 9371954881531346681884) (lf 1482805) (lf 1482805)) (node (lf 14430150857) (lf 8707854071681992327180) (lf 14430150857) (lf 14430150857)) (lf 141304224653501)) (node (node (lf 121508719730829) (lf 1035951068926492768) (lf 121508719730829) (lf 121508719730829)) (node (lf 68723570860061) (lf 9298059827641410191404) (lf 68723570860061) (lf 68723570860061)) (node (lf 1585320401323032608) (lf 7231844337501482516506) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3211529))) (node (node (node (lf 1335435) (lf 3244369) (lf 1335435) (lf 1335435)) (node (lf 99517413499013) (lf 123156980039726) (lf 99517413499013) (lf 99517413499013)) (node (lf 7121298999747529801888) (lf 76974940848136) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 139104396091621) (lf 8707655926492527198244) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1206988890263601156) (lf 1966219) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 130304812884109) (lf 6198808653873847435288) (lf 130304812884109) (lf 130304812884109)) (node (lf 15906480269) (lf 6493974566855176880140) (lf 15906480269) (lf 15906480269)) (node (lf 16712114389) (lf 129754184122416) (lf 16712114389) (lf 16712114389))) (node (node (lf 32437673631771) (lf 864790093830291508) (lf 32437673631771) (lf 32437673631771)) (node (lf 1564839) (lf 6641602578033813061672) (lf 1564839) (lf 1564839)) (node (lf 15101141145) (lf 6936696425724523053070) (lf 15101141145) (lf 15101141145)) (lf 141304358985967)) (node (node (lf 87421577519247) (lf 1144052853146370172) (lf 87421577519247) (lf 87421577519247)) (node (lf 103916399665309) (lf 1080969475765305396) (lf 103916399665309) (lf 103916399665309)) (node (lf 15504007331) (lf 6936768489915630878746) (lf 15504007331) (lf 15504007331)) (lf 3326223))) (node (node (node (lf 13221568645) (lf 3490145) (lf 13221568645) (lf 13221568645)) (node (lf 15503532199) (lf 16107651130) (lf 15503532199) (lf 15503532199)) (node (lf 954875284611965060) (lf 103363220307976) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 1957999) (lf 130852890460196) (lf 1957999) (lf 1957999))) (node (node (lf 96217938911367) (lf 1143997877564981272) (lf 96217938911367) (lf 96217938911367)) (node (lf 131403384938639) (lf 6641602571436743295004) (lf 131403384938639) (lf 131403384938639)) (node (lf 131955422757064) (lf 8781388846397831544844) (lf 131955422757064) (lf 131955422757064)) (node (lf 8523849851) (lf 8781641085360360095824) (lf 8523849851) (lf 8523849851))) (node (node (lf 8043618171440365453450) (lf 1116994971498381370) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 16711622837) (lf 8486403086197690269736) (lf 16711622837) (lf 16711622837)) (node (lf 1126020867820241050) (lf 107761669537806) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 70926889590849)) (node (node (lf 53330676293657) (lf 102265050841116) (lf 53330676293657) (lf 53330676293657)) (node (lf 9298023808194401697948) (lf 1117024661869101120) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 134705543946405) (lf 90170691190816) (lf 134705543946405) (lf 134705543946405)) (lf 3211553))) (node (node (node (lf 1171591) (lf 3408249) (lf 1171591) (lf 1171591)) (node (lf 92919941079177) (lf 16107765832) (lf 92919941079177) (lf 92919941079177)) (node (lf 5436416009) (lf 8781532959386884407304) (lf 5436416009) (lf 5436416009)) (node (lf 141303419363505) (lf 140750105870396) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10182836931263069306884) (lf 864777999202385950) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 1369129474381414440) (lf 8265006121918684200988) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 7852433477) (lf 8707655913298387664908) (lf 7852433477) (lf 7852433477)) (lf 70926889361469)) (node (node (lf 33537319477261) (lf 1135017066589290568) (lf 33537319477261) (lf 33537319477261)) (node (lf 138001528610971) (lf 9298275998224501112872) (lf 138001528610971) (lf 138001528610971)) (node (lf 121510733455517) (lf 8117450176030667472910) (lf 121510733455517) (lf 121510733455517)) (lf 141303956119745)) (node (node (lf 1008894837821505688) (lf 16107421726) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 17114341567) (lf 1117024662405972040) (lf 17114341567) (lf 17114341567)) (node (lf 6912811049) (lf 8781442900588476366880) (lf 6912811049) (lf 6912811049)) (lf 3244337)))) (node (node (node (node (lf 548871) (lf 3178821) (lf 548871) (lf 548871)) (node (lf 95119098552483) (lf 109962706092076) (lf 95119098552483) (lf 95119098552483)) (node (lf 141300197744817) (lf 9372063007504822370404) (lf 141300197744817) (lf 141300197744817)) (node (lf 68726792478765) (lf 103365099356196) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 7379454317793297612932) (lf 11275427880) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 59926403915789) (lf 16107995236) (lf 59926403915789) (lf 59926403915789)) (node (lf 1794187) (lf 8781289767206029213708) (lf 1794187) (lf 1794187)) (node (lf 1859795) (lf 140753327095916) (lf 1859795) (lf 1859795))) (node (node (lf 1677910025) (lf 1026915282369413164) (lf 1677910025) (lf 1677910025)) (node (lf 134702591025317) (lf 1080990364875931676) (lf 134702591025317) (lf 134702591025317)) (node (lf 16711950551) (lf 130851279847436) (lf 16711950551) (lf 16711950551)) (lf 139104664395965)) (node (node (lf 8117414157133615939724) (lf 1144037459983581280) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 35738221912093) (lf 9298167914032467279916) (lf 35738221912093) (lf 35738221912093)) (node (lf 15101304993) (lf 7674584209669826576410) (lf 15101304993) (lf 15101304993)) (lf 3326217))) (node (node (node (lf 872488965) (lf 3424597) (lf 872488965) (lf 872488965)) (node (lf 6641602578041397330052) (lf 102266661453876) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 9445602264933327044768) (lf 8117261021547782684680) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 139104396091565) (lf 103365099356196) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 112711552966797) (lf 756688309610414104) (lf 112711552966797) (lf 112711552966797)) (node (lf 1062952877965025420) (lf 1080973871932833816) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1712209) (lf 87970325725196) (lf 1712209) (lf 1712209)) (node (lf 16980549813) (lf 130854501072956) (lf 16980549813) (lf 16980549813))) (node (node (lf 102815008792731) (lf 1008905281906409524) (lf 102815008792731) (lf 102815008792731)) (node (lf 1515577) (lf 8264952085320225423400) (lf 1515577) (lf 1515577)) (node (lf 1008923978503880856) (lf 8781370833098833657870) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 1153061709118554302)) (node (node (lf 855771900802187414) (lf 109961363914776) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 106115557138605) (lf 1117024661063794740) (lf 106115557138605) (lf 106115557138605)) (node (lf 6778806341) (lf 8117414153830718210074) (lf 6778806341) (lf 6778806341)) (lf 3277077))) (node (node (node (lf 882795696314450053) (lf 3195245) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 15503581351) (lf 109964048269376) (lf 15503581351) (lf 15503581351)) (node (lf 15503909065) (lf 1114120) (lf 15503909065) (lf 15503909065)) (node (lf 132507192058031) (lf 107763951239216) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 783713206178758790) (lf 837755301926486044) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1071953480082833550) (lf 9150359765465805717532) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14430150867) (lf 107761535320076) (lf 14430150867) (lf 14430150867)) (node (lf 16980599019) (lf 140751448047696) (lf 16980599019) (lf 16980599019))) (node (node (lf 18143888236557) (lf 954868683447631936) (lf 18143888236557) (lf 18143888236557)) (node (lf 12416524441) (lf 1080980470076440616) (lf 12416524441) (lf 12416524441)) (node (lf 68725718605853) (lf 129751902421006) (lf 68725718605853) (lf 68725718605853)) (lf 141304359002337)) (node (node (lf 10625756967207516209176) (lf 117658213859356) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 1564735) (lf 9372062987713613070400) (lf 1564735) (lf 1564735)) (node (lf 1099004218327990436) (lf 96767761055776) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3195173))) (node (node (node (lf 40134926082057) (lf 3506553) (lf 40134926082057) (lf 40134926082057)) (node (lf 101716168319113) (lf 123159530176596) (lf 101716168319113) (lf 101716168319113)) (node (lf 1712329) (lf 8781587002582412951560) (lf 1712329) (lf 1712329)) (node (lf 132507057660081) (lf 129755526299716) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10182981059645553180676) (lf 1116979578335592478) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 132503030849705) (lf 9371810766343270563868) (lf 132503030849705) (lf 132503030849705)) (node (lf 121510330785989) (lf 8707709956493916209164) (lf 121510330785989) (lf 121510330785989)) (lf 114852675792889672658288700)) (node (node (lf 6241361933) (lf 1026937272601968724) (lf 6241361933) (lf 6241361933)) (node (lf 137451571470490) (lf 6862999537914772619308) (lf 137451571470490) (lf 137451571470490)) (node (lf 139103053717661) (lf 8117504219226196017166) (lf 139103053717661) (lf 139103053717661)) (lf 9482770506747171569856)) (node (node (lf 1008911880453062808) (lf 98967321215016) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 12819226783) (lf 1080989269122383956) (lf 12819226783) (lf 12819226783)) (node (lf 8120770601) (lf 7674728328156437577760) (lf 8120770601) (lf 8120770601)) (lf 3391797)))) (node (node (node (node (lf 1106053) (lf 3293509) (lf 1106053) (lf 1106053)) (node (lf 125905692565667) (lf 125355869110316) (lf 125905692565667) (lf 125905692565667)) (node (lf 141300197728441) (lf 1144050660901109880) (lf 141300197728441) (lf 141300197728441)) (node (lf 1639378441399517228) (lf 1343524) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 122891) (lf 12483387450) (lf 122891) (lf 122891)) (node (lf 97318390243469) (lf 16108011622) (lf 97318390243469) (lf 97318390243469)) (node (lf 14832771277) (lf 6936669403027247153164) (lf 14832771277) (lf 14832771277)) (node (lf 8121131093) (lf 8707709976285125509168) (lf 8121131093) (lf 8121131093))) (node (node (lf 10805780631) (lf 1135001673426501676) (lf 10805780631) (lf 10805780631)) (node (lf 134153036562613) (lf 9372062967922403770396) (lf 134153036562613) (lf 134153036562613)) (node (lf 16711868569) (lf 84671925010446) (lf 16711868569) (lf 16711868569)) (lf 9445872513900345000124)) (node (node (lf 18144022454287) (lf 1135032459752079460) (lf 18144022454287) (lf 18144022454287)) (node (lf 68723570810925) (lf 1144046258291195948) (lf 68723570810925) (lf 68723570810925)) (node (lf 17248821457) (lf 96767358402586) (lf 17248821457) (lf 17248821457)) (lf 3260685))) (node (node (node (lf 106501) (lf 3195229) (lf 106501) (lf 106501)) (node (lf 8412526040113556504708) (lf 16107601972) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 55531042054213) (lf 87970057289736) (lf 55531042054213) (lf 55531042054213)) (node (lf 130307497500845) (lf 107763145932836) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 918828892453707914) (lf 900803497686532120) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 61026184060943) (lf 6862945485923151052828) (lf 61026184060943) (lf 61026184060943)) (node (lf 184723389923400) (lf 90169349013516) (lf 184723389923400) (lf 184723389923400)) (node (lf 9298276040562678857908) (lf 120959433146436) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 120409073885339) (lf 1116991672963498036) (lf 120409073885339) (lf 120409073885339)) (node (lf 4362543145) (lf 7822257249148155150376) (lf 4362543145) (lf 4362543145)) (node (lf 1117015867118911640) (lf 7231862345302922264590) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 2105473)) (node (node (lf 1318945) (lf 136349643374616) (lf 1318945) (lf 1318945)) (node (lf 139101174472877) (lf 9150539925943575281722) (lf 139101174472877) (lf 139101174472877)) (node (lf 6778560549) (lf 114359544709146) (lf 6778560549) (lf 6778560549)) (lf 3162395))) (node (node (node (lf 2617319431) (lf 3342701) (lf 2617319431) (lf 2617319431)) (node (lf 2751782921) (lf 16107700288) (lf 2751782921) (lf 2751782921)) (node (lf 14362935430) (lf 7231916385199915925512) (lf 14362935430) (lf 14362935430)) (node (lf 1144046262788374758) (lf 129754184122416) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 14161207443) (lf 1008892087766876188) (lf 14161207443) (lf 14161207443)) (node (lf 1450033) (lf 1080962877084827676) (lf 1450033) (lf 1450033)) (node (lf 14430134419) (lf 129751768203276) (lf 14430134419) (lf 14430134419)) (node (lf 17114816731) (lf 9445804943405474496604) (lf 17114816731) (lf 17114816731))) (node (node (lf 4093878299) (lf 1035933476740448320) (lf 4093878299) (lf 4093878299)) (node (lf 1531963) (lf 9298167911833444024360) (lf 1531963) (lf 1531963)) (node (lf 68725718556701) (lf 8117360104038119899150) (lf 68725718556701) (lf 68725718556701)) (lf 141304358904001)) (node (node (lf 106113677910169) (lf 136349911810076) (lf 106113677910169) (lf 106113677910169)) (node (lf 8523358271) (lf 8412724213885960978504) (lf 8523358271) (lf 8523358271)) (node (lf 15504007335) (lf 120957017227296) (lf 15504007335) (lf 15504007335)) (lf 3326245))) (node (node (node (lf 79791760605869319544422404) (lf 3391869) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 828755251310133384) (lf 138552693194836) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 114912455598217) (lf 8781641045777941495816) (lf 114912455598217) (lf 114912455598217)) (node (lf 1085498367919390896) (lf 1704016) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 5838725143) (lf 837761898996252712) (lf 5838725143) (lf 5838725143)) (node (lf 132504104607917) (lf 1080973872201269276) (lf 132504104607917) (lf 132504104607917)) (node (lf 134705007206597) (lf 8707745985290935238668) (lf 134705007206597) (lf 134705007206597)) (lf 141304224768237)) (node (node (lf 103914654638235) (lf 1144030862913814612) (lf 103914654638235) (lf 103914654638235)) (node (lf 35738222026797) (lf 7084387488397454164012) (lf 35738222026797) (lf 35738222026797)) (node (lf 9298167940976811278492) (lf 8781641049076476379150) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 3162371)) (node (node (lf 15235080355) (lf 116559507521576) (lf 15235080355) (lf 15235080355)) (node (lf 1581121) (lf 9371972933313251541088) (lf 1581121) (lf 1581121)) (node (lf 1925227) (lf 9445615759235775758368) (lf 1925227) (lf 1925227)) (lf 3424567)))) (node (node (node (node (lf 1138823) (lf 3293515) (lf 1138823) (lf 1138823)) (node (lf 125905692598437) (lf 139649520484396) (lf 125905692598437) (lf 125905692598437)) (node (lf 106115288670369) (lf 6493884492663606050824) (lf 106115288670369) (lf 106115288670369)) (node (lf 139104396091627) (lf 6936768495413189017636) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1269899) (lf 14362435670) (lf 1269899) (lf 1269899)) (node (lf 130304007577741) (lf 17047617662) (lf 130304007577741) (lf 130304007577741)) (node (lf 15906480325) (lf 84671790792716) (lf 15906480325) (lf 15906480325)) (node (lf 8389566517) (lf 8707746005082144538672) (lf 8389566517) (lf 8389566517))) (node (node (lf 12416458905) (lf 963865987097739310) (lf 12416458905) (lf 12416458905)) (node (lf 1396149973103722518) (lf 7379562407478526738462) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 16711852233) (lf 9445426598155821203470) (lf 16711852233) (lf 16711852233)) (lf 2089087)) (node (node (lf 88521357615247) (lf 138554572365948) (lf 88521357615247) (lf 88521357615247)) (node (lf 106115557187765) (lf 1135039059170656302) (lf 106115557187765) (lf 106115557187765)) (node (lf 1153045214430625952) (lf 120956614574106) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3211535))) (node (node (node (lf 565253) (lf 3342685) (lf 565253) (lf 565253)) (node (lf 6912548903) (lf 109963645616186) (lf 6912548903) (lf 6912548903)) (node (lf 11953940565910645915652) (lf 8117306057544056471560) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8855504637150434525356) (lf 120957285662756) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 9961593097067773902854) (lf 1026904287253135384) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 131403519221927) (lf 8412471988117571960860) (lf 131403519221927) (lf 131403519221927)) (node (lf 132506252353741) (lf 7674584201973245181964) (lf 132506252353741) (lf 132506252353741)) (node (lf 16712114361) (lf 130855037943876) (lf 16712114361) (lf 16712114361))) (node (node (lf 120409073868947) (lf 900822189384204346) (lf 120409073868947) (lf 120409073868947)) (node (lf 8120639513) (lf 9150449844055423057960) (lf 8120639513) (lf 8120639513)) (node (lf 16846135515) (lf 8781388847497343172622) (lf 16846135515) (lf 16846135515)) (lf 70927023808609)) (node (node (lf 53328528793625) (lf 92369446043676) (lf 53328528793625) (lf 53328528793625)) (node (lf 139100905971869) (lf 9150593972437638709312) (lf 139100905971869) (lf 139100905971869)) (node (lf 125909316706469) (lf 129752707727386) (lf 125909316706469) (lf 125909316706469)) (lf 3408159))) (node (node (node (lf 11208302727) (lf 3359091) (lf 11208302727) (lf 11208302727)) (node (lf 3288670217) (lf 116561655005256) (lf 3288670217) (lf 3288670217)) (node (lf 1646665) (lf 8707655911099364409352) (lf 1646665) (lf 1646665)) (node (lf 141303419363565) (lf 120958896275516) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 3557007385) (lf 1116978478823964700) (lf 3557007385) (lf 3557007385)) (node (lf 35737416605737) (lf 9150422815860589019164) (lf 35737416605737) (lf 35737416605737)) (node (lf 51132995625029) (lf 7231916387398939181068) (lf 51132995625029) (lf 51132995625029)) (lf 9372081034554964132026)) (node (node (lf 51131384569883) (lf 1144019867797536832) (lf 51131384569883) (lf 51131384569883)) (node (lf 1414197357230645274) (lf 1080990365681238056) (lf 1414197357230645274) (lf 1414197357230645274)) (node (lf 12839492372788973043740) (lf 7231970431693979353102) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 141304224751809)) (node (node (lf 123705863938201) (lf 94568603549726) (lf 123705863938201) (lf 123705863938201)) (node (lf 4228243487) (lf 9150611991234194735176) (lf 4228243487) (lf 4228243487)) (node (lf 6913040457) (lf 7231916398394055458848) (lf 6913040457) (lf 6913040457)) (lf 3440943))) (node (node (node (lf 110511187370119) (lf 3359103) (lf 110511187370119) (lf 110511187370119)) (node (lf 33538393350181) (lf 138552827412566) (lf 33538393350181) (lf 33538393350181)) (node (lf 876623) (lf 140746616209416) (lf 876623) (lf 876623)) (node (lf 958547) (lf 1802332) (lf 958547) (lf 958547))) (node (node (lf 14429659287) (lf 1026913083346157608) (lf 14429659287) (lf 14429659287)) (node (lf 1080961229026328744) (lf 9298113862040845713436) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1761491) (lf 8707800028486463782924) (lf 1761491) (lf 1761491)) (lf 139105067049149)) (node (node (lf 121508719730843) (lf 131955757768790) (lf 121508719730843) (lf 121508719730843)) (node (lf 33539064504349) (lf 9150449846254446313516) (lf 33539064504349) (lf 33539064504349)) (node (lf 70925010313297) (lf 140747018862606) (lf 70925010313297) (lf 70925010313297)) (lf 3449251)) (node (node (lf 29140078370853) (lf 126455112319016) (lf 29140078370853) (lf 29140078370853)) (node (lf 70922862469153) (lf 1144046261780856928) (lf 70922862469153) (lf 70922862469153)) (node (lf 16040960235) (lf 120957017227296) (lf 16040960235) (lf 16040960235)) (lf 3473723))))) (node (node (node (node (node (lf 548869) (lf 3440961) (lf 548869) (lf 548869)) (node (lf 88255274414894044227608610) (lf 98967589650476) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 106115691421857) (lf 9150621013826612281444) (lf 106115691421857) (lf 106115691421857)) (node (lf 1941613) (lf 140748226822176) (lf 1941613) (lf 1941613))) (node (node (lf 756688309476966532) (lf 10201686040) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 59926672416781) (lf 138553498501216) (lf 59926672416781) (lf 59926672416781)) (node (lf 1925325) (lf 8117206980551277395980) (lf 1925325) (lf 1925325)) (node (lf 2007251) (lf 1949806) (lf 2007251) (lf 2007251))) (node (node (lf 14429642887) (lf 810742500255236140) (lf 14429642887) (lf 14429642887)) (node (lf 4094074917) (lf 1080989265364287516) (lf 4094074917) (lf 4094074917)) (node (lf 16711868629) (lf 8781641047976964751372) (lf 16711868629) (lf 16711868629)) (lf 141304224522429)) (node (node (lf 846764701413228684) (lf 131956428857440) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 35738221977645) (lf 1080980470344876076) (lf 35738221977645) (lf 35738221977645)) (node (lf 1585337444088905760) (lf 8117288053041151606810) (lf 1585337444088905760) (lf 1585337444088905760)) (lf 3227913))) (node (node (node (lf 1335443) (lf 3260753) (lf 1335443) (lf 1335443)) (node (lf 125906229502117) (lf 16107552814) (lf 125906229502117) (lf 125906229502117)) (node (lf 9445602264933595545776) (lf 78074452492296) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 132507057823949) (lf 7231970443788607258660) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1206988891270258698) (lf 16644137080) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 846773498580074636) (lf 7379400274593406222360) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 7449747535) (lf 6936696424625011425292) (lf 7449747535) (lf 7449747535)) (node (lf 16712114357) (lf 130853695766576) (lf 16712114357) (lf 16712114357))) (node (node (lf 85232590831888008332066826) (lf 900818890849321012) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1564823) (lf 7379472340983537303592) (lf 1564823) (lf 1564823)) (node (lf 16711950489) (lf 8117288046444081840142) (lf 16711950489) (lf 16711950489)) (lf 141304358887615)) (node (node (lf 105014032031887) (lf 85772107743256) (lf 105014032031887) (lf 105014032031887)) (node (lf 139100906021045) (lf 9298023803242437673012) (lf 139100906021045) (lf 139100906021045)) (node (lf 15772442787) (lf 8117360110635189665818) (lf 15772442787) (lf 15772442787)) (lf 3178773))) (node (node (node (lf 11074117765) (lf 3514795) (lf 11074117765) (lf 11074117765)) (node (lf 11745419427) (lf 136351925076026) (lf 11745419427) (lf 11745419427)) (node (lf 1026932878649892996) (lf 107761266884616) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 13503516619794991923246) (lf 140748495257636) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 86871016292486) (lf 756690508633669660) (lf 86871016292486) (lf 86871016292486)) (node (lf 131404458745999) (lf 6862963500321660567580) (lf 131404458745999) (lf 131404458745999)) (node (lf 131956429430988) (lf 9445471633052583362572) (lf 131956429430988) (lf 131956429430988)) (node (lf 8389615675) (lf 9445723872015111913552) (lf 8389615675) (lf 8389615675))) (node (node (lf 8043618172539877081226) (lf 1135009370007896122) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12953526441) (lf 1080973873006575656) (lf 12953526441) (lf 12953526441)) (node (lf 1810525) (lf 114358739402766) (lf 1810525) (lf 1810525)) (lf 70926889394241)) (node (node (lf 10625612834976808796184) (lf 105563585773596) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 9298023808194401632412) (lf 1135039060378615872) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1099008066820260036) (lf 7231862355198526914592) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3244321))) (node (node (node (lf 1237127) (lf 3424633) (lf 1237127) (lf 1237127)) (node (lf 97318121824393) (lf 136352864600136) (lf 97318121824393) (lf 97318121824393)) (node (lf 14027399365) (lf 9445615746041636225032) (lf 14027399365) (lf 14027399365)) (node (lf 132507191877809) (lf 114362363281476) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10182981046451145162756) (lf 963857191004717086) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 106114751783085) (lf 8412580074508629049372) (lf 106114751783085) (lf 106114751783085)) (node (lf 12544308438262509879364) (lf 8781442889593360089100) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 68727329366109)) (node (node (lf 51129505521677) (lf 1144024265844047944) (lf 51129505521677) (lf 51129505521677)) (node (lf 104466222637210) (lf 9372062974519473537064) (lf 104466222637210) (lf 104466222637210)) (node (lf 139103053766813) (lf 107761669537806) (lf 139103053766813) (lf 139103053766813)) (lf 141303419248833)) (node (node (lf 8265006124671624773784) (lf 136350046027806) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 12819325103) (lf 1135039060915486792) (lf 12819325103) (lf 12819325103)) (node (lf 8121000009) (lf 7231970441589584003104) (lf 8121000009) (lf 8121000009)) (lf 3309873)))) (node (node (node (node (lf 286739) (lf 3195205) (lf 286739) (lf 286739)) (node (lf 99517145063587) (lf 116559775957036) (lf 99517145063587) (lf 99517145063587)) (node (lf 141300197744801) (lf 9372081021903331885156) (lf 141300197744801) (lf 141300197744801)) (node (lf 68726792429613) (lf 107763145932836) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 900812294652502150) (lf 11543863340) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 59927477723149) (lf 136354743648356) (lf 59927477723149) (lf 59927477723149)) (node (lf 1925259) (lf 9445372553860781031436) (lf 1925259) (lf 1925259)) (node (lf 137455329886418) (lf 7231970450385677025328) (lf 137455329886418) (lf 137455329886418))) (node (node (lf 2214797321) (lf 1035922481624170540) (lf 2214797321) (lf 2214797321)) (node (lf 134702859460773) (lf 1117024659453181980) (lf 134702859460773) (lf 134702859460773)) (node (lf 15101255833) (lf 140746884644876) (lf 15101255833) (lf 15101255833)) (lf 139104127525053)) (node (node (lf 990895282651873420) (lf 1035953267949748324) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 68723839311917) (lf 9371954890327439704108) (lf 68723839311917) (lf 68723839311917)) (node (lf 141302345474257) (lf 90170288537626) (lf 141302345474257) (lf 141302345474257)) (lf 3178765))) (node (node (node (lf 73733) (lf 3359063) (lf 73733) (lf 73733)) (node (lf 8412526040113757855906) (lf 105565196386356) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 9445602263833815416992) (lf 84671522357256) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 132507057627309) (lf 8707709969688055742500) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 774704907278172292) (lf 774702708119928856) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1062952877763625100) (lf 8412426952121298173980) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 53331750412361) (lf 8707583855704349605900) (lf 53331750412361) (lf 53331750412361)) (node (lf 16443547861) (lf 8117504248913009967172) (lf 16443547861) (lf 16443547861))) (node (node (lf 120407194837147) (lf 1026919680415924276) (lf 120407194837147) (lf 120407194837147)) (node (lf 4362543157) (lf 8412526037910170271784) (lf 4362543157) (lf 4362543157)) (node (lf 1117015867253227672) (lf 90169483231246) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 140754603163838)) (node (node (lf 855771900802187406) (lf 123155503644696) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 106115557138589) (lf 1080969476167958586) (lf 106115557138589) (lf 106115557138589)) (node (lf 7315693637) (lf 7674728324857902694426) (lf 7315693637) (lf 7315693637)) (lf 3326229))) (node (node (node (lf 1105927) (lf 3244397) (lf 1105927) (lf 1105927)) (node (lf 15503515783) (lf 123158187999296) (lf 15503515783) (lf 15503515783)) (node (lf 15503794311) (lf 129751499767816) (lf 15503794311) (lf 15503794311)) (node (lf 140203907735727) (lf 114361021104176) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1204243) (lf 864776899690758172) (lf 1204243) (lf 1204243)) (node (lf 1071961176731410574) (lf 9297933718055750565916) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14698586323) (lf 114358605185036) (lf 14698586323) (lf 14698586323)) (node (lf 16980599003) (lf 129757136912476) (lf 16980599003) (lf 16980599003))) (node (node (lf 33537319477275) (lf 963875882702389312) (lf 33537319477275) (lf 33537319477275)) (node (lf 16711622825) (lf 9298113868637915480104) (lf 16711622825) (lf 16711622825)) (node (lf 68725987057749) (lf 130851414065166) (lf 68725987057749) (lf 68725987057749)) (lf 141304359002305)) (node (node (lf 88521357631641) (lf 123155772080156) (lf 88521357631641) (lf 88521357631641)) (node (lf 4362592315) (lf 9372081002112122585152) (lf 4362592315) (lf 4362592315)) (node (lf 1099008066820014244) (lf 103364830920736) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3227941))) (node (node (node (lf 9740061028098481635332) (lf 3187075) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 101716705222793) (lf 125358553464916) (lf 101716705222793) (lf 101716705222793)) (node (lf 14027399305) (lf 9445669789237164769288) (lf 14027399305) (lf 14027399305)) (node (lf 141303419117745) (lf 130855037943876) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1237015) (lf 1144001176099864606) (lf 1237015) (lf 1237015)) (node (lf 132504104607919) (lf 7822320292945868685340) (lf 132504104607919) (lf 132504104607919)) (node (lf 14832804037) (lf 7674728317161321299980) (lf 14832804037) (lf 14832804037)) (lf 114852675792889672121417788)) (node (node (lf 6241624093) (lf 1035944471856726100) (lf 6241624093) (lf 6241624093)) (node (lf 137451705688218) (lf 7084360466799689891884) (lf 137451705688218) (lf 137451705688218)) (node (lf 9298167940976811344076) (lf 114358739402766) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 9482770506746634698944)) (node (node (lf 6644080675) (lf 102265856147496) (lf 6644080675) (lf 6644080675)) (node (lf 17114325167) (lf 9298185950421209350228) (lf 17114325167) (lf 17114325167)) (node (lf 1621361843396968488) (lf 8117450185926272122912) (lf 1621361843396968488) (lf 1621361843396968488)) (lf 3522869)))) (node (node (node (node (lf 1138821) (lf 3342661) (lf 1138821) (lf 1138821)) (node (lf 125906229436579) (lf 16107536428) (lf 125906229436579) (lf 125906229436579)) (node (lf 106115557105825) (lf 1144052859924365436) (lf 106115557105825) (lf 106115557105825)) (node (lf 13429788191944845590572) (lf 129753378816036) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 221195) (lf 12886040640) (lf 221195) (lf 221195)) (node (lf 130304007577765) (lf 138553901154406) (lf 130304007577765) (lf 130304007577765)) (node (lf 15906513101) (lf 7231817308207136849932) (lf 15906513101) (lf 15906513101)) (node (lf 8121131061) (lf 7674728336952530599984) (lf 8121131061) (lf 8121131061))) (node (node (lf 10268893321) (lf 1144008872681259052) (lf 10268893321) (lf 10268893321)) (node (lf 134152768102564) (lf 7822176178857304195102) (lf 134152768102564) (lf 134152768102564)) (node (lf 15101239497) (lf 6493947546356924235790) (lf 15101239497) (lf 15101239497)) (lf 9445872513899808129212)) (node (node (lf 17044242358287) (lf 1144039659006836836) (lf 17044242358287) (lf 17044242358287)) (node (lf 68723570810909) (lf 9298276000423524368428) (lf 68723570810909) (lf 68723570810909)) (node (lf 15101206689) (lf 103364428267546) (lf 15101206689) (lf 15101206689)) (lf 3293453))) (node (node (node (lf 2483134469) (lf 3244381) (lf 2483134469) (lf 2483134469)) (node (lf 8412526040113757855876) (lf 138550545711156) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 11953940565910847266882) (lf 90169080578056) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 139104127393965) (lf 9445615761434799013924) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 7527046286980775231620) (lf 954846693215076376) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11142328850567662002214) (lf 7379454319987958022172) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 184724396580942) (lf 6493992581253686394892) (lf 184724396580942) (lf 184724396580942)) (node (lf 2039929) (lf 8707854102468317904964) (lf 2039929) (lf 2039929))) (node (node (lf 102815008776339) (lf 1135006071473012788) (lf 102815008776339) (lf 102815008776339)) (node (lf 4362543129) (lf 8265006128515753967656) (lf 4362543129) (lf 4362543129)) (node (lf 1794139) (lf 8117306060842591354894) (lf 1794139) (lf 1794139)) (lf 70927023841401)) (node (node (lf 18144022470681) (lf 138548666662936) (lf 18144022470681) (lf 18144022470681)) (node (lf 139101174472861) (lf 1080973874617188416) (lf 139101174472861) (lf 139101174472861)) (node (lf 59930162274341) (lf 120956614574106) (lf 59930162274341) (lf 59930162274341)) (lf 3195163))) (node (node (node (lf 2617368583) (lf 3285391) (lf 2617368583) (lf 2617368583)) (node (lf 26940786647049) (lf 136352327729216) (lf 26940786647049) (lf 26940786647049)) (node (lf 15436677254) (lf 7674638242969750470664) (lf 15436677254) (lf 15436677254)) (node (lf 1080995317913796782) (lf 140749300564016) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 14161240211) (lf 1026906486276390940) (lf 14161240211) (lf 14161240211)) (node (lf 26941189365801) (lf 9297969746852769595420) (lf 26941189365801) (lf 26941189365801)) (node (lf 14698569875) (lf 130851279847436) (lf 14698569875) (lf 14698569875)) (node (lf 17114816699) (lf 130857722298476) (lf 17114816699) (lf 17114816699))) (node (node (lf 6241361947) (lf 131954281373760) (lf 6241361947) (lf 6241361947)) (node (lf 1414164371881811994) (lf 8486529186987256873000) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 12839492374438441861204) (lf 96766553096206) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 141304358772929)) (node (node (lf 123705863954585) (lf 138548935098396) (lf 123705863954585) (lf 123705863954585)) (node (lf 4228341807) (lf 1080987069293789256) (lf 4228341807) (lf 4228341807)) (node (lf 16040911015) (lf 1310752) (lf 16040911015) (lf 16040911015)) (lf 3457321))) (node (node (node (lf 9740205152083657170950) (lf 3416479) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 828759099802173576) (lf 139652204838996) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 13490495625) (lf 9445723832432693313544) (lf 13490495625) (lf 13490495625)) (node (lf 1153054011731607728) (lf 129756331606096) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 10268893331) (lf 864783496760524840) (lf 10268893331) (lf 10268893331)) (node (lf 132504104607913) (lf 9150485866255372320796) (lf 132504104607913) (lf 132504104607913)) (node (lf 1098999269653364932) (lf 9445615748240659480588) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 141304224768189)) (node (node (lf 121506840682651) (lf 1008923973604081750) (lf 121506840682651) (lf 121506840682651)) (node (lf 35738222026781) (lf 9297996777246626889772) (lf 35738222026781) (lf 35738222026781)) (node (lf 9298154428528259072156) (lf 9445723835731228196878) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 3252619)) (node (node (lf 124255955353763) (lf 117659019165736) (lf 124255955353763) (lf 124255955353763)) (node (lf 35738221944865) (lf 1080990369439334496) (lf 35738221944865) (lf 35738221944865)) (node (lf 7449976939) (lf 8117504229121800667168) (lf 7449976939) (lf 7449976939)) (lf 3359035)))) (node (node (node (node (lf 1204359) (lf 3342667) (lf 1204359) (lf 1204359)) (node (lf 99517145063557) (lf 102266258800686) (lf 99517145063557) (lf 99517145063557)) (node (lf 141300197695665) (lf 6936606350433440595976) (lf 141300197695665) (lf 141300197695665)) (node (lf 132507057873069) (lf 7231916400593078714404) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1155085) (lf 15033524320) (lf 1155085) (lf 1155085)) (node (lf 103915460010125) (lf 138555109113976) (lf 103915460010125) (lf 103915460010125)) (node (lf 13758931085) (lf 9445426597056309575692) (lf 13758931085) (lf 13758931085)) (node (lf 7852433461) (lf 114361021104176) (lf 7852433461) (lf 7852433461))) (node (node (lf 12416393353) (lf 1026916381881040942) (lf 12416393353) (lf 12416393353)) (node (lf 1564857) (lf 7822284265248361283614) (lf 1564857) (lf 1564857)) (node (lf 14295834777) (lf 6051252710184853962766) (lf 14295834777) (lf 14295834777)) (lf 14093889002893577404478)) (node (node (lf 105014166282395) (lf 139654083993726) (lf 105014166282395) (lf 105014166282395)) (node (lf 106115557187757) (lf 7084387492795500675124) (lf 106115557187757) (lf 106115557187757)) (node (lf 15504023779) (lf 1261594) (lf 15504023779) (lf 15504023779)) (lf 3244303))) (node (node (node (lf 4630814725) (lf 3318163) (lf 4630814725) (lf 4630814725)) (node (lf 11342766243) (lf 116560715481146) (lf 11342766243) (lf 11342766243)) (node (lf 125908377215173) (lf 90169080578056) (lf 125908377215173) (lf 125908377215173)) (node (lf 9298240007368015970476) (lf 8707854084876131860516) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 9961593105863866925062) (lf 1035911486507892760) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 105015240155279) (lf 1080956280014962716) (lf 105015240155279) (lf 105015240155279)) (node (lf 132506252353737) (lf 8117306059743079727116) (lf 132506252353737) (lf 132506252353737)) (node (lf 17249018041) (lf 140750642741316) (lf 17249018041) (lf 17249018041))) (node (node (lf 6862900449933387776138) (lf 954865384912748602) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12953526453) (lf 9298023796645367906344) (lf 12953526453) (lf 12953526453)) (node (lf 14832853147) (lf 9445471634152094990350) (lf 14832853147) (lf 14832853147)) (lf 70927023808577)) (node (node (lf 53330676293663) (lf 94568469331996) (lf 53330676293663) (lf 53330676293663)) (node (lf 139100905906333) (lf 9298167925027583557696) (lf 139100905906333) (lf 139100905906333)) (node (lf 134706081079493) (lf 130852219371546) (lf 134706081079493) (lf 134706081079493)) (lf 3440927))) (node (node (node (lf 1122439) (lf 3424627) (lf 1122439) (lf 1122439)) (node (lf 3825541129) (lf 117661166649416) (lf 3825541129) (lf 3825541129)) (node (lf 5436416069) (lf 7231970428395444469768) (lf 5436416069) (lf 5436416069)) (node (lf 132507192107217) (lf 1540156) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 5704491033) (lf 1134992877333479452) (lf 5704491033) (lf 5704491033)) (node (lf 1369121227842879528) (lf 9297996768450533867548) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 5704933445) (lf 7674638245168773726220) (lf 5704933445) (lf 5704933445)) (lf 2072701)) (node (node (lf 2214830093) (lf 954873081494143048) (lf 2214830093) (lf 2214830093)) (node (lf 105016045559963) (lf 9150620980841263448104) (lf 105016045559963) (lf 105016045559963)) (node (lf 12839492374438441811996) (lf 8117414147233648443406) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 141304224686273)) (node (node (lf 123708011454621) (lf 105563719991326) (lf 123708011454621) (lf 123708011454621)) (node (lf 12953575611) (lf 9298185943824139583560) (lf 12953575611) (lf 12953575611)) (node (lf 6913040425) (lf 7674638256163890004000) (lf 6913040425) (lf 6913040425)) (lf 3506479))) (node (node (node (lf 92919001325701) (lf 3383707) (lf 92919001325701) (lf 92919001325701)) (node (lf 26941055082509) (lf 125359358771296) (lf 26941055082509) (lf 26941055082509)) (node (lf 647179) (lf 6051171644292049518604) (lf 647179) (lf 647179)) (node (lf 1007699) (lf 129757136912476) (lf 1007699) (lf 1007699))) (node (node (lf 10671546515) (lf 1035920282600914984) (lf 10671546515) (lf 10671546515)) (node (lf 1080969475564880044) (lf 8412724189696705167388) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1761431) (lf 8781587004781436207116) (lf 1761431) (lf 1761431)) (lf 141304224719085)) (node (node (lf 103914654638221) (lf 1135024763170685014) (lf 103914654638221) (lf 103914654638221)) (node (lf 68723570860085) (lf 9298023798844391161900) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332555735073) (lf 9445804900524521013262) (lf 53332555735073) (lf 53332555735073)) (lf 3547567)) (node (node (lf 55528357437477) (lf 16107503656) (lf 55528357437477) (lf 55528357437477)) (node (lf 96716463925156082222497824) (lf 9298276029010826690656) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 15906726115) (lf 8707854082677108604960) (lf 15906726115) (lf 15906726115)) (lf 3522875))))))
set_option maxRecDepth 524288 in
private def p35465 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ec43a08f7b12711fc63be892d09f2008c24684d9091e009449787f10d820c7c1a589250f621d0449989390d961a3c396864b0b511fc634186a10f6224dc39c893312720f94396864b0bbe24c211ec4f9003a08f23bec6a7068a1b0234fc1c509f2007411e8025060a005c34f86c10d4608cc35286a10d0622343f8891d0efa25cc4b6873912e225d41f2872d0c96177c4b7477d911a1a7c36086a30d421a940128305002e08cc48e87f10d061df44ca87391e9e265a3bec5eb0efa14a44b287391e9e259a3bec0e10efa0f9439688c10bbe24ae32588be923b25ac4c185eb12c614a407088ba8fe31fc44b589830bd624744b147f192561d1c3f8899501c23da429485eb12c924ae244848d0ade005c225894d12a2254c4ad82010a9e38cc21a894b123b14a40708f6890bb1e0442e868092371234244891a8d3f071427c801d0d3e116a48dc1830ae11a7e48d851d0a460d4435e834b038a13e4011848d09b20c7c48e869f125624f42e9864b0d1e1b2c7b6899c927b0c8418f872d0d121762495c92b0e8203844b5492b81c225d248ec94d01c222ca48dc1c509f2246600e8454900b201445cc8770fd922de191831f013a026c0d948b58dae1cba0e2c01d038a0cb6286823d8a4611520e2c32d0d820d141a881c50a3a14444b4823d1255071619686c1038a0d2c18f888d116a141c4a7897712c21d1c3a0897f12fa2604365872d0c9617944bd48b58d820d44191831f013a026c45a88bb01e206cc47448b58d820d441a2834b116e1b041a8834b06460c7c04e809b116a22cc07881b311c922d63608323063e1d0445c8351127a179445a48b9813a026c0788f7b036623ba45bcf690f6203843f8c9730e8e25323d8c9370e8e2492196c88d0d461a9c196892b125e14442f58926865b1a8c352888d065a144428a87b112da17ac4af47b181c222f42f588b48efb231439c88c2865b1a8c3508683111a25e44bf832d12ee1d1c39c894f12fa26041f285df0e5a192c4bd432d8d4a25a4293823d81c222e20e2c88d063e0cb41a583510f6208f428e85070a3225844a788b9128225dc03683cf06e61d1c3a081c512fa25fc4c081110d961ecc396877d0c9e201c3f8891c847b22343d8835106960cb418f809d047a22dc4b4894d0a2214344af896b00da1d1c3a081c512e225cc4ba81110d961ecc1b7872d0efa24fc3278807079e0dcc48d87f185b60ffa3d8c34506a20d2c196831f013a22c4492892b0a221434493892d00da1d1c3a081c5126624dc49c81110d961ec41b7872d0f02248c32787f1079e246411d831c9f0717342e38629045908f6446823d01c224f61a8834b063e22cc45f88b90a1a1a7e45d8f690e82230446286cb0b9f192c396423d847a1a7c2e7893d12830c7c04e894106de1b5c36889810e7625fa49ec31f013a144428685e512c624f43a0836f0dae259a34fc34b129e14442f2894a8b9f1a7c1a886bd06960cb42448017079e0dcc18e87f10f021fac18480e103f207f410088b9115e22f4288850d088a3da431985ce9f031ecc43488069eff1a843604f7d87ca3dee365872e9eeb027447088ef122e3dd44a44f79876e06327bbc89b110e037c4444f75824a0e046cb4f738d620c5a7b8c3ef0e620af41954f6f82120caa7b6c747130d3dae36b868e921b24340ff81fd125d24364868201120d3da645d88c30e8e22ca7b3ce9d0dc23a627b2c0991ec7382c72a828d19913d861478e4a9dd71b1c1ac49a18dae3baa417c74713410b3e43f882e859b0b3419282ce9ebb3d740734f5f83e209427aec8130f5b215c3d64f5b8a7e05027acc19f03360caa38dc71b0d061c5a7abc6d106d92d0634485c88b9709242d285d8885f172c34285ce885710bc18f842a967b2d0459b873d16793d5618f832504e930565e28c130e7630527a9cc891ae205c46b04f518eae3d3e1f2872e9e9b0d3413b4f4b808e3bd2206c41f081a0caa424cf270b5e17c640a85f10ef31de44244f4981320a8c252804701653d1e427881190c220427a2c34704ee3d0e19284269dcb012477247dd8fba21a43fa4f418132012424f80b29347268c4c4874112b13cfe1a3834d03d53cf614a80b29e7703fc776427384e60c8413c4f39891a00a279bc09b01913cd6126890f8b3e1762478c90f0bc623c2799c03704fe3cc60528f2f85be3cb63c888710fc53cae04d80c70192022c044810507da0d347764f29893202640328029098602c406480c701fe04ac1f681d303593bd604c8ef49e4f10c42d7803308751dde05287930eee204421d4f258b5e184a791c55b1e431e5478fc85710713c7621885b7007e10ea78dc03104b601ca78cc5fd09213c5e33684c69e2b20543e9c83f0fa53c4e32f85fd0c793c4615a80be9de700dc77980a58126029205fc095017d3c3e01f82590b6a0822786c08b01123c2e1a682709e130d242164f0786120c743f5887f0fe13c16135808a9e07043c0e44f01892e197c2624eff87e23bbe3658eee9dfb1e3c77dc86f0f35044e089832a9df321bc3da4ef790a620fc3cb4ef5893202ca779c2091de31e4c3e7c8610f9d211642388449ddf1d343974eed848a0caa1abc37506ad3bae1f5836e9dd30fac36b836a9dcf084411180289dcb127c2234ee39822177c5b04ee1848a176276fc06708b51006197837308013b76106821b0051) (ReplayFast.packedGroup 6 0x25a46ea490d81360bbc4864907813a026416b89039ca236540ad8cc884a3009400e864b0c9e0942462c9870e862672460c14912da23cc13d89370792231446083df0dae1cb246dc1c5038223cc1db83b11206236c462c905118a1cf445d80dd1259231646280dd1271241646a873d11c1236e1f286cb0e5a241446085e311b6192c46c49059266192c2f189309183178c06e892b1181240e0e281c111e623d61db83b11ed923ce13d809d0132009400b87b1113e1d0c39e8901120e240c47a89050e361b2c3128715031e08c447e86ad118e23cc1c082031221241e13d889f0e861cf448087b1120e251c4a483e5123d241e13d889f0e861cf44808907123a0f9448f88a89223027404c8910923f1c6c36586250e5a192c2f185e9131d247613d809d0132009400b88e1134a0e0438d86250462265c0ff89119c56362c0ad8cb8920f026404e818e9203123c244899f133a1c6c365863d11d31aa438a48e5884e0f8c47488b3824a365a435c89f0e7a22aa34fc73d133e0bd448b41c1838a1adc0e0852f091212342b78571013a026443588b3030e1a7c447809912e20ab43848915120d1a7e47888e5131a1a7c0f548e58132009400b87491192242435686a90e1208cc15748b3876e0efc472486b838a0704244848d0ade15c404e80991166061c48e83b712021d24435490192d622ec070892c916722cc39e889e91671224246856f1236227c3a488b30d061b2c462891112b922ce13d8025002e22cc384890112ae1894118831910d524064808911922a226c0708892920322b44608625120122ce38986ad0d5222cc45689018bd222f2459c8af11e6038447c48af8bd22282435c94d1166038449241c1838a13a427784f1038221ac0c1896f0dfa1c3c45781e711e224043a488f712ae25741f8872d0c9625ea480c1c511e223ec4c683f1130e1cb4325893a91e31cf439f8950915f0714012801707620ed420b8407045a22bc485873d1222245c396864b11e122be0e288af0e7a25dc47d48af9eca22bc16b8900921b193c16649018136178c2f4842f131e247c4cb89910c960b32457c72f120921ae012801710d609ec4578915045a256c3a1873d121a240c4798901120a15b449186cb118e1c4c4c08625040623f2486c27b004a005c11681af121a248c70647b1813a1ec2491c09d0ada3d5c7c288cb0702248a486c27b03fa24344998f871271260604e80991b16054c65c495b91f622ec49681af01ba15b446a48af813a25942b68f5703ce256c4a888af0e7e261c4c686cb07e21c4c330872c92b71cf43a4895d11ee255c36587130c4a17a44a948af813a026447d895111aa250c16e83751b4a054c66d486b915e227a3ebc7d710b621aa457c48d09121d0c39e88c9122a22bc0a4857512b6223c4b8c2f51149256e45886cb0e262604483c099004a005c1538633046522c604c899f120e245a457c8af1161245619f831491933e044ad48b1813222c42b688db1192241e31682ac916302640128017122a267415382ad0c5208ca457cf690ada245417a899c83831234244809d013222c40c3857512e207047148f810856241c45780dd1ed3236c17a88c8915f22bc17a88c0920f241c17a89329c53027404c81871ed1070604e8f570132061c04d8315063e0c8c19f81a91f0222ec46a894312a223a40e083771c513e0639e874912ba24244ab86cb0c5a1c4a4b8c09d0912123404c81870aea3d5c04d8025002e09ec4b88319062a08c418f8323067e06a47c0873d0e9225744ab8f878d963e0e31287129f03027445d88d512862544474838d038238a60928d8292e30274244848d0132061c2ba8f6904f6009400b822d013a02640c3873d0e923e044b88e2912fd25c636586f912e224e2714c42b013a3d5c04c81870e263e0c0fe8dc50b063e146c58e29029619b446d4f8587260dec4664f83926624e433083e50e593e0604e8099030e3db64568995932a231a458c96f0ada1bf438788b1115a23ec463874911ee0ec44cac0dd11e522c6458897d132a3da649688bb01ba23524cac74912fe0ed44648981915e0374483497f924a22cc06e88ce92fb0ec41dd88e592121d2448548b1891e009413d88b107620e9c47289510e7e261c4c6868f12fa0c5c18f872d0c9610bc2d4497d804a005c118859f1277178c4c248e584f6009400b8749116624ec46781c30d1e239418b82310b3e25ee2f1895491cb027404d831f064606a44728979824a3602458c27b004a005c11688b112ef17a42178982916302644b888b11196070c4bacdc51bb20a3465149718bd210bc46b80dd117925be24684890aea25944b683af035d25b647d8743120524de4968743126d25964ad898b0e8a25424adc7430e92256a0d7c5e30bd206bc3a18983130e25944c241af933a26544b28998835706ac19381ae92cb167c4b2492f925e25a60b6896782ae32424b2c025002e3e0a4b0c79112bf21c43e2494f8d5218942e3894b8d121c4234fc3f10d3d25063568714927b054c681492f813a026465581531b0d24762468489013a02640c48187077a15ba1ffc3ff0fe33e0408847b390d21eca3d8c3df06cd1a7e04e809b09f304140d9423d867e1acc11e41c5838a229a11ec3b10629071600e81c509f208f428e8454847b1df434f81c5111a08f449687f10d461b0418f834b124a)) (q (ReplayFast.packedGroup 6 0xd1c4738025002e1614312823504e209e41928245085a046c449877b11ae176c46c477b81ba22fc2ed88bc8b0b071443583b1076e0ed407982f7068e239c1b8848f091a122401280170cf212b447281b511ee09cc13b81f9046a090412286a90cb61b2c38885470ae223e428f88cb11260ccc34b83090fda1dec420858501ba22ea465c8d5119616141998697061222e442048f98912130a47bc48911eb11e426148e581e621ac17b8679038a0ec41db83b5068e230c2478489004a005c216832507ca0f84138827711ca196c11a84790d52167c2e3844509de06ba479c68f0c4a16a2435c86b11cd23c6274868e91db1aa4312871091cf03cc46188a691cb241446e48c98d161c520e2c0f3038a0d042b441c581e60714461c34f1efd07f61f78656838b03cc0e288c5068e07f44cd88b107ca109c17888c2918b261c4cd874912ad230e36f80f3091e1234244898713361cf43a488b11202255c3658571068e0f94396842708520bac0ed8657116714d4226852e915b1aa47c1423d864a0c7c13b41c5838a03cc11e88a710d7227c3a48896847b0d1c1f282f7084d07160fe80f3004a005c3c0834705ee10ac2138325038a076c29a8f4504e211e433c86250c5a08d20e2c781013a3d5c24684890ae208f40e2871a8f031e044d141fd81e6009400b86ab03fa15b438a871b0d9622b44358781068e22c4312862d05ee08d4213832504e122c64c3873d133d22b638980f290d702747ab8025002e251449a899b0c4a18b44c98913046a080c1bd8e2c83fb1aac07981fd114e1c4e1a786c0847b0d1c04e8945126a23741be899b05ee109c1f188b311d907f635581fd01e608f438a871b0d96071211ec0f30d5607f41a3809d1eae1c4c36586f9120a08f4435894306fa261c17b88e490d70d1c04c873d133e0bdc21382ad07c63dd2389c6ab03fa03cc3898f4f038b24140e2823d925a1cf449c41c5813a3d5c0128017047a1cf44cf894905ee1894316837d116208d40e28996847b02747ab8025002e250c1be823c83fb07f44968749124907f63c086cb0e2602747ab8025002e07f44a188d512a20dcc11ec9870c4a18b411a8983038a242a0fec09d1eae009400b87491192255c467827b1f0a18944a98235038b080c4c041c38cc21c42079c0f3047a071443587810d9607f447d89870bc617a44c281c3130507f60e2874910d608f4079878112ae1b2c0fe478191e21e02435c0f3047a07147be886a84a305540b5816f193503ce07988ad038a08f446188e711e62594462890707ca0d2412848f3822a06ba128c73104a20caa475c4690889239e46a874311bd230e45681c5047a2594079809d0132076c0c448ad838a08f44b2890707ca03cc1a4848d091215d42b784ef09e2076c4b784288fdf0fac461477f8efe1fba11ec0f30a4a08f40e248a38d961caa11ec23d111906e60dc8896847b17b444c41af813a0264497809d013208f2079c0f3115607140d78737115106be0d78886913b15ac0ef88e6847b057c0a58163193506be45181af047a136c44e81df1eed227647988cd09b6038444e423d914606bc456823d11d623ce2b588e691d7234c46680dd125123361d8833f0ad31ab418a423d915a23340e288a3035e15a411e88e7813a02647bc423d8a2e08f42f688d0847b145c11e80dd0bda249a466c8a3035e027404c88f90ad223d411e818d132922b644681af114607140ef85ed1136145c11e892701ba2342451c0f3038a225c3f9c73f115503ce0e281af0fe603ca44ec92901be232a3f9c8a50d961fcc395864b0b1a227435488a311fe176c47e48a38d5222ba44ec89d091e123401280230e2218942d4868f09b2142c44c888d0bd6228244ec517113222342f288a28fe71fcc46d86cb11d615ac2b4872f0e560fac32588ad11ce227446681bb036e233a466c8f3119a037c49f48f3813a25e42f188d8915b22b446380df11f123ae365872b003a192c2ce84bf08ad1fce3658f5081e703cc3f948e78bc622fa44ec5e311d51fce0e2843f91521d1444b40f3887e223c45280f3121a2242079c1af038a221c1f288c3067a2234454889504760e0c36383d706b21fe43bd87f3063a17b407988990a16227246dc09d013606aa461c09d0dae0dba21fc887087e0eb41d988c191120374449443f87ca10fc19f8971084d1a7e07980f111cd10fe45281c181320bd41568099004a005c17a862904660a9a0d7c89f035e071439e81c1087e1a7c4618917076a22c238bc62d0e3510fe0e2874311523df40e0c1c50e921cf40d781c112ca24244ab895d0c5a1b2c38b83bf12fa25fa0d7c1c5035e23c421f878192ba1d244c6443f838a06bc4b281c10d6e1e0447d89870bda17a44888963130614bc21f894e900f201c3f5c86910cd1e060e289650d961d244ab81fd91ee178c2f4895512a6070e325859f0bb20c9439641af8382071447988db120e06bc3a181fd075e070c46f41fd918a241c486892107ca25b419d88f306e224dc460869703fa237c18485e307421fac4cc89470f02192c1eb87f70e5a1b0c1ac41af838a236c4b681c111e61adc48e85ed0bd224444b189830a5e1abc21f81ae923b241c1d781c311a924462f685e312c611344c249079186263439b898a91871d0c39e89a4838723144b6809d0132227c3a188c3038624344908907082e) (ReplayFast.packedGroup 6 0x24c6234870180ca115237bc6f70e021a3a497c05f08d6115a496c2591e65248e49380a4923b245c25784a7095211fc23e847b095a39ac24f849b1246247400a8021009e11a402f8065185635e46b88c891af600b448f8d61125a05b405187970f3220fc4018853107a18442ae85ab09b61122496c49f191200b424d8d710a9e154c051879110e21e14039825304ba096c6ab8d390cca0a4c5e984410461249614982f8923f1ba414781710c2a3bdc053491d8936127c2bd846908aa115c27e84ff123e136c28384f3124a174c2eb868f0e4a24a43b687710dbe1bdc48e86651ac23d4c6bc8d711aae0a142ae86151257240441d4929881e108419549279dee1852492c4571a1a35ec7688ed7006a05b40518799100620f42ae86df0dd23ab420d876d0ee6249433a85d91e6e1a2415f8732924b1224493491f88d2115c2bd8489123e35ec4928927849a0322492c57b0912249c29a86bf1249249e244811d124b2424063491f88d2115427f84fd08ae126c24f85d30bae121c2448925124e1afc35d891f06561a3c6bc8d711912103c49486590ede0b0437b8d57055a0a1c5c14929991235e424384850cca1d646ab86dd050e0d846b082ad0dd22e12493c535023a046c195840f0ee219943268f4d124e30ac6ab825d13e5249e48480cc924b1c94393868f06561aec08e8534924712bc25384a9124a15fc70289231a51247e24384890d7e0cac39382c7019a247c32c492589363b446b8892388d20194490c91d08ad247e24384850eb21afc35d832b0d1e0fa436e491d9e6e1934532491b805a097479849198d7e1dca48bc49d1cd5244e75f89118afa3ad23f3c83f0fcd2436415883d096611ec2ac469f80721a7a485c093006a057c05149098342068c19549078afe12e2482c03501523bdc3094901907e214a47fc49f016d23f60258448916b0fac45a48fb808a11dc22448f9869e09da47bc343062923ce33184c691af01c43cdc79b10de1e0a417c8d712ca20bc4c448ef86460c7c0d9481f903e120a472c80f104522be01c80a50966226e3cc88031055219e2c685748fdf0fa41b347b191ca1ec472b88a910ce077c0ec888b0b1a222404e88af0aaa226c3f78895024a36523f7c7ef11561cdc28c88a6915f222404e809919c2054c6d348679152219c3d88e5711ca1234244889f11b21ce41a588ab07ca109c45785751112154c72848af8306221e727857d1ca1219e24488870986117443388a90f62395c4728025002e026c07988f708e6094c1a382731e8a22bc453851d0d821df448d86a3046a09ec1508f67007223bc4798051014a1e4c039878790c21e1a479cd550dc23562477cc5d0dc2316246cc8a7115f1d0c44f48878b2e2392433c09919911ec6472841b0f62123c244809911522254477888703a2222c46c837f0706224c44782a7055a089c31c8763114e219c45748d988363a4a443c89f1152123424485751112154c1c28e9090cf1a4c20d88ef113e1ec444a873511b2027404c81251112076c443833d0d72219c4348843031e151c2c348af9152027404c8da506fe0e0c449888f054e086411388af111923be3d88895013a077c0ec888911160e140928da491cf0b24126865491cb23646e648e390e221320dcc73503711d561f2875508592386092835a90ff0f3c1ea88e30fde23ba43ec87f10f9236646c888b013a026c6d481951aad23660da88da91af25944ac48d5864e10b2456c1df08552276068812691330ffc052480f90e2203a435cf470875202609387f79df21e3a34fc0a308720ffe3cc8803102d0716404880b10f5070e43f87f6837306e444c80f3038a2294435889d115a16340da88c3091a008c292850b09b2235c3f982f305aa009400b86cb1dfe228c32581c30e5e198446a86a9079a1c6c11a83711eaa01ac4438897066e1a7c1ff48d790d6008c24681c50a16136445280f3113a165c2c68025002e19dc33c86250c5a235c365864b0e5e235418f8325046a09c246bc89d038a229407988ad11861fca467c2410592230618f8270917b0fb416448ad8b2e123c0128017068e0bdc46686770cf21894316823504e20c941208245084e196c37d8f50913b06e445281c5113a12fc44c489d838a16742b581b910d6222444d88990a4a037c44341b990d622940e280f30912027404d801708ba111444e858d0b1215ac0d588c1037237c40e2889d0ad6163407988a50b122304461886b114e005c244845d088a22f446988cf086a1cfc46b88e10c4a1b2c3f78679085e22b417988cb84420f020dcc1b91111230617b842b0e1e19e20dcc1b9111522f645e8435113522fe04c8cac917b226c00b848908ba111407188a10c4a10bc1108892913b03cc46188a7038a22fc45e889d119a230245ec86b002e122422e8445114a22f44a788ca917b21ac452873f117a117400e88a30c96115a45fc1c5117e143c44348d5891e009435688f30e21232e2f38952917f117448c48bd802e122422e8445129e179c4cb48bb85b222420e1c6cb0386228a435c1c50a060074420c51708a91fce44b87f3114d1dee1f0877a835f06bc44447ed8a4a143c22a477b84820bac16441c5838a22922c2c01d002e09e608d8088838b07140798025002e21ac1a382f7076a0ec42c286730cee189411a88f704f116160e2886b07620edc1da80f305ee))) (q (q (ReplayFast.packedGroup 6 0x3f3e2fe82971f9d3fde0b684e10d3d3fd61a782709f6701147d94ff38dfe1a3a7f8c4a11fdf1c0c31c4fed893a11ac2e18f689fd716d42004fe9808a046c7d94fe789c210e27f2c29d1e813f8e2cc87729fc3012c2e1844a9fbf3f142214fdd8ee61dc436587329fb70fac36b87329fb31d2c38a4fd7833a063a7eac0c700c20caa7e9c7cf0f2602a27e8c5fd1f9f198431e4f8989563e227e6c5ab0c793f2e12e846300e63d6421c4fc98236021a7e3c6010bfe3f1627584f30d1d044e08c81129f87205c7e0c79901453efe27f81089f7b16d4231840083ff07fc2004fbb88e2022a7dcc6ab0e293e767ce8fac9f6f011c14a80ae9f1b00f47c64fb589a203627d9c46b1f63017c0444faf88d23b927d6c0d102ae049a1b5c6db06d53eae1958fa981fe040c0144fa79df602f27d2c7b90f4202f27d1c0d1024d3e860cf814512b2219a7cfc6af09ed183637086188c1318242ae460b89c200f4306860b0aba20e47ba4f9d92f23dd27cdc01f01113e662228f978d5e17227cac6e10c293e4e28484549f233d642004f8f8236023a7c6c6131e8e3dd27c5c49f009202c27c4c0511e213e1e21181ea9f0b019415880cc9f0707c401448858ffe22127c0c16d014d3df630a8f798902156a7bbc5bd0b8a1a3a7bac4e108753cf6351859f0b913cae022805f08d6022a4c6c53901a204a24c1c04304d6021a499c02d014524161618f3690ef014405e4875850e24ea438c2c3019521be02880be90d31b5c1f5836884cf099c137832a90bf0194063485b865610744c645f1886217c2424c0591e551a7e049869e905b025c499481d81262412404c0351011206e21889829017118c424477788621dda21ec0991e7910e62188438887710c421e4437886210da200c431087504a604b8128824f025c09340c1812a030205dc0950175030e04a80c2817b025405e43d7879e10021abc3d706ad028e04980a2814f024c05340a9812602a23ffc80b0ffd1a064348680863b21a418e480390d220b2400c80310011f5640187d48f77200c3dd47af90061eba3d2c8030f49120e43884828f9b21c43e647db90b61f6a40cc87710e91fe643b87f88eeb21bc3ba401390de004a340c85f0d01120e40d84828feb207424147759032120a18ec7f50639004e3ba80129d2710c423185af00663a4a7b6c173016212140a04f69808a111a47fc09911fd3d6e04e8f5a828702740a1413f813a04fa0a2c09d0289051e04e81469e4f118c79340cd813603320a0c09d028102d604c80b4816f026405b40af813202ba063c09b018d02ce04c80b2816302640584f678eb2230a43fc3d310fd03ce39a80f29013024c0a980d1101202a27b2c47101113d66407878489eb012c24d84f50b8a112a4abc58d12ad1f0e29e87c29eab09bc1338f5892af126c4ab485985760caa41fc83f10b13d4e022849b09de3d4623b84448eef00e414685b70eed3cc604a87850f3a01c405e810b03260792755c05b1d553ab620582c106013aae02e832a927f0264251893e9d2710ec748cf470c2538b604c84a303020104058478d90061e32048c28d1c19023e0478015012138a624d84ef0096111211bc4950b1e131a117c237003608ba064c09b00c60b14064495f834a0caa3e1c53b0d1d1ed63da886f0f86072a0c6c18d137d1ede43887b6906b257c41a4da5892611126c1cd83194e32540a88cea9b07360c0a681671b59360e6f4815b1b05362e12e80769ac31e143c8c8710f21336e10e82729923012c22348579d521b8475548399072215c4094c5d868e07b25e9c6d50e5d2e16374861496d300b412e80a516cb3cb41724913805a244a4d2cb6516aa1cf45b449a38e4e0b1c32c499387c6264c0d8499f869225f64be812086d70fa41b5499d933a05940a78169193526764ce817102ba32424ceccab02b2361a4ccc499098d265e52d8a4f0e7a295a4cac5810ab5264e191842493230fdc170498f823607aa4c6c11d03d51fa640187e8931307a40f28349084d1f7600a87dc930f1334347498584ba01ba423c02104611f76010822c8f83211c3e042b9863a1f7415c4983807216bc3bb498194aa12fc526497f92a6208a426c84d10e2208a430c49b10c11ea63c2807990e21ea203bc079000201da4bec327084921ae79285af10d52186430856e92f71e543e481cc90c313d4276896e8f5721843d549798f6a21bc406483190d220c24bbc241059525c61a8832a8f97200c3e5496f892225b630286030d1d254623289508197026c06548538072214c0524969808a11dc22348538f2e20fc4298f2492cb03440724963813a12424aec4950b22130a4adc4950b2223d24acc6d106d123ce1a48424913b166c479447f88fe11ec44e479990061e624abc4ef0ae1255602c8f368f93215c3e4495390e220d24a8c25d00e5253e04d8943002a031a4a2c099128925360b4855a9293119425c49478136251602c80c69287128c04d893f830202c249dc02d0149248625c891d85ca245e3f388288be317c421d491381461e3c3c8886f10e21ed43c28127001201ca257ce6b0936244c48e8917095e129c25484ad1ae23b440328469124219e45324939830607b2490c48905860322489c91d095e129c25485470afa244c6be80651db611a449049378912031a49ac02d00e524ce0a6890b01a220223dcc8570f71) (ReplayFast.packedGroup 6 0xddc1be8b6e96eb0a3c8b947b9852e436a094c0d1006a1ee40944b6d958e2db41c48b749cab0a0c7b08e54997345d48af8cb8a2eb45d47b08cc8a2eb33b4672517196ee45c466a91738512385a8b8cb7705160a3c65a4b77a2e22dfc5b9837316ed45c68b88b7506fe2dba8b8c37907162db28b7c285050238328b4c0f903653e460198f9122d145b607d80f7005145ae47284b2a2d311840198070a2cf00e40525165895202fa46bc05111ae02fa8b1c64d08ad45860c187070ae5457e1438ceca2bb1e4441184b4a2b709648acc3070415455e2d7845f0801455632e90daa2a7100478a820aa2a3117c81dc0392075453e08080289d2b174c22d47b98f721e540544e2f8d660c5a70ec28f051a3872676cced1d2a0a247124ced850609fc7174cb9997233b413e8cc2a29b03fc01440bb80a202ea871c6c521c61bb48a5c8191101345e8138d16a29312a425a514791ca12d289dc4b5007a43fa89cd13b227132e61438281050a32e28a2c48b090a197431c477f8efe21ea586c5e31619450e0e18872a28300e444c8438a27f00c489ec05100e54376232805121b93f2e0198fca9d271184749513ba2762d842f58c08a27717b42f38b58a2732d1c5ed85e917c944de2268534a26b198c26051338bee129c3ba4fa780a23e9c3c751318972184c22e85ab089144be1438614a25b0104044512b82da4404790cf210ab144a6411880f1fcd449e02f8454a24b141c22a45798f261e444088823087212cc26d857b0ae715cc2428578a2470fb41655121893202c2834c14b20d1440e3c88efb2206028a88fc4990989447601c90baa23702240458241022d446678f855ea22f01048395115830a0a6405a5113869a09d2493c92701513d6e0bb8f5aa22301142359082a21f2634075837f0ab93eb629c8faca21b20e42ae510b8872442641c8558a20f06740635105913612da7d0cfa10281440e00080bca20300d40b680a2a1ff239421c506b8072028a304c60908751e9e087814b01a2039c3d38efb1df241aa839c4a520e543f6238808d21f7145422a46438efa08b231dc63b090e190a87cc64d21ef09342ec50f5848209c2879c029048e0caa088c0f1037a0442366c6cd0d9e1242878c015004208d2877c2c721db068c06550eb8936124284fc0370b62427a874c4950b22131a873c6c906b543960328f36a1c71b1438f4be380be1154287808897bb0f4c2014bd989263da25a4c3bd11ed2d1635688f696872f645a48b450bb62d0a5eccbdd0bd2178c5ec4bdd97c6177c5ee50e187a6201e3a283390d72201c2014e939e4e3a4c40890df88fa209425a50dd895212d43d280bea1b717f431f50d98f861be42b750d7806e435614680a4a1a7198432b50d188fa184a867c4a7096943362d88ef2a197059c85190a8a193136480f50a58b1642922a4c5490c21431e0bd80b4887b011c21e50c5891618f2861c177218314fc2b85039805e40e285fc4e909e2408285ec02d2177059c05150b9a14e12ca85bc181206542d629f8144a167047408a832aa03f190c31e86cd203d42c6466822ea15f108c18150ad9f4e20823d2c7a5105542ae0ca80bca15315fc25947d58faa2152853c78d10553fe60168ff8a14b1c0c2b750a39136028a850c02d213f184c84ecef70149426e44d80a4a13314e4241487190e20b0c484841d04d20be284bc03501491f8677d87e090d710c443550958bfa1962844c6b1211108262008815102e1f4c3c682092127002c03950918f1a01ca847c03f0b6e10ea846c80f1e4d422e27f8454a113089c1895087928a0fb44aa5085856a0302821c14520860502841c05f08ae212422a4f1189563c42840c4a302f602c283fc6e10b02157a83ec3290595417e82f8f5aa0f73be409350799026205c3d6878d20ef039c0048070a0eb1b5c1f5872c9eb3014401e90391eb23f9e01e8fe6a0e70a7405950718bb2114a837c5430a8241b62dc85bf0d1d41ae028847ea0d300bc02890390f0a1e0c3db8efb08fd23ae0ca88768b4b13bc4754249849216940fb50678b563bca08fc5f70c25045e08f81170655419635485c890b3031c42c8f36a047408c0545063858a0b1c195485987da2162830c2b11e6d417e0d38491028a1b641b4505d8f0a416e3c88932a0b3085c014505784b601da82ac58b0add3fe60af8ff92071414e27f832aa0831274820495f834e257a828d02109213e9629c81951f4a049a827c021046541360c980bc8f4307243e487a0a097010c044504980d20caa23fc19508fe02f2823c3e906d1411605e8efd0145410e1f48958a083170c7e7503f80a201c281ec0390b5e40ee81180a2a073043c0385037808202c281ac4a50546011c05b5033894a0a7405a503187fe3dd2817c7ad0f2940b613f80a4a057083c0145029819224244a35027807209fc2da9025814a408e1ff8400a043180480fc5ff0d1d407631f84910dbe14dc2ae501b845a08c42e08314a0331f0c347860109212b062f38ac0a02f1274248501589fa1362808c49d2021404e0138230a023170c648500f9276358449a500d80163bca805c06510be3cdc15d8909083a402608e81eca00f00b412d8fbd1eb224d27fec4a10b8216ec7fe50058a821a3a801c4a10c7240063848fff8f8612427fec7c30aea15c437c88f09ff70f9c4ac4fa382a63e8a7fccd610145)) (q (ReplayFast.packedGroup 6 0x45862c99160a22b128c88a52c7893202d2873c3db21cd26360ab898c9d233a44200522189464882927c3b1249d469602491a48897127c2254e2f868638ba5a4c6ad16914b164729148a5872a8452d874515454ade95b84b492e712844b952c1882e0c0a95fc315045d4af629f8490a577017c95cc46f1e094ade4728400a51711bc94552b58a7e05dc2ba52b387c20b42958c70f25214abe22f8401255b239486752ab88be433a954c597245d07f60fe8654a497010c92552a7833e102c0f452a58b3e3b82951c58d2543046c49c5031807240c4880529f8afa12da94ec4310d3d4a6e24f843c91ff012447f5299821e03925ecc47517b14a5e89490a8a52b1254949c58909854a4629f817d0aed4a3e0ba835f033e04fa946c2a5016546fe24a91bea517125c33684c49e0b010c78252898cce4982943c3ff1f014a1608b808ca5070a1c940d20f1136489213cc05904f149fe8f3832aa4fb057c81e4f17892e3c5a798c0511e6121762c484c68ddb217443986eca4f70a1c40d509188c609748488f269e531264059846d00ca4394794885f098a115c12383ed05d21934165527980a2118c81c505f8032417a93bc2a30c811ebe2bf8461006613840878163121a1e343d79076a4eb1194532527388ce1312938c4731dc949be4a988e30ab21204309526d8a06114a935c6670989255e29f817712ad3f8624e8fe09ea301147a8526984b6119401891f48b4b126c2d250c1902e1e346c5436b8946430209dc13b06d5499e12b91f4a4cb012427791a4a4c712a48545091a122205a930c5970991497e33384750926131292ec059120946760ea919ca4b70ea47fd488587b61b241ac88850e3d496625280b69f0701a47c144418882171c25084f6a4af1cc445a83e5078d495636386ec9b07027404c899d933a360a929c6b311ed494630786ea97bb01ac13a48e78fd61ae23f8c48f0136239c166440381e20cdc3f88bdc838b0ce434983790d8e100c0e286ea8d2f1a5c184524f867e49363568312a3531a5c8d4524b84d608c2924c3ef0e61491e1f3836ea48b0f9c32c524389523e9e7d38932a4831ae437688199032219211cc2390639435601c90d507fe423a403c693100d48fe37b876ca47b0fbc7bd523b8aee48e62d584db0875266e3648720916322c44cd505d805a014482e80728f7319843dc523786821ac41108316a46b16ac81d523387c610a2918c3450629262e2478489052e18fa4b5c66721d1234e469898b0aaa25aa5a2c78700dd237e04e8099030e077446f818e92e71c3c31f48df891a12241a18183062a2d14359856e91a7234c2a8855312e5234e469854f11bd3db644f802892fb0d240ed897c926f06740b98f6d0162007c49b522f88da1322916c2e11e5a02a2915c6a30e2548a62f38a84a44f0ecc215522582ce029a911c043061609b4116433585be0cd41705221830a482a90fc17b016d40b601b902ca3e712a4028825d23e54876386868ea43715f48ee521989fe485e2eb832aa42b09f48e54985805e043c4c252139f120ad43f0c7e105bd482e023920aa423119425a520f8afe12da906c047053e02ca905c29f016d3c0e0b18f02a413165c261520786860c428d7c10f235d481602f808a92ff25fc2ad520385864392900c051005a12d44118821104a1e4477d8787126602f403881490326042c0f351ff86a23dfa423c015108d47f601085cb08ad47ee23787a980be115a03ac0750f5203928fcc10b0af607aa8fbc46523eb12a402884b5214e01ca8f9c465096a429c49a51f180823bd28f7c2b51e5e029a8f6c79d0f22440249cc417127147ae0bf8299015d47a6251817b206d479e069819b028147961a08310a3c705fc05751e184d60c0a8efc5c10b761a3a8eed1052201476e0e9885e895f12d425784b8a18b106c20b86768ffb129c75e47db890a43121abc2d906ae0a443ed87fca3b3011422451d780ca174c22b51d5894e12da8e9c597131d32462498c90a3a3117c8a39156a39f08c411781f3061e1a3a8e6c4a5054a02d28e5c3f705c9472624c843ca36311e40208be32361049e29c8151024d471e020849f1ea1471601984610871446e4aa90872235468624991a0a38712542c484c0a00f118c0289006a3831284245861d0aed46fe2c491bd88da130a8ddc287014946e623e828d0c2546de21c88390aad46d606381eb00c2018c49451b38b2a13228d8c49911e93f060b3883d8ab63f0441e51af84ae01da8d6c7050c7546ae208826906053c8679080a6a14b128485251a986661ae28d3c499206d41260339048a34b127c22250c182f643028d1c32904ed112e024844aa173014425490b900e146862398442a33f0f8c0d6832308510ae602a82b895cf05348354ae3a14e01da570cae115c610d4573519d869210a28cdc9d5233327442f489bca32f11a4221519588c212ca827c015209d464e254918ca08f051482381409f7b00fc7de5191804e08ca8c7c375145d463622f84b4a31712a4259518982d6028a8c3c2890151461624d8442a30727244e5843513a146065308a6d086a29fa8bfc4a3030202d28bec6950d7135a61f887309a7735a469a85af1a7535a62da85b11ad145ee2518185016d45e67bb9174a2ef28d452a8373148945d6025844aa2e70e341c98381173d2db65b6915f158a0dcc564515f96da) (q (ReplayFast.packedGroup 6 0x4e960a980a291cb239497953a3913624ca9d0c4a721054e7e02c937f20514e76182822ea73716643b7531382ee4c4a1d1c3df07462562009c01300e11b9e3738e74a73317a458346e788be1b9a9cbc30b06a53cbe79791baa72b129c9c75393830615ca9c3c33f06554d56289845aa6971e4c408933c8dcf394c373927b1d094b9e23892e6a3c700e48e84f9d8b0612e2748c27f1c2d39de29c8f9c9287011c8f1484980ca115c872824d22451b9e3738943109211749c98e91264d36560218278926f365449b494390be21243738943033a366a4a1c19312f24e4c4a180471cee1b9c9aa8e9f1cf217dc9a58e3aa6ab1b9c7398849270e4e4a4a1c84927261b9c9aa89431ce539de3738e76a727333c373c45f0dcd4e3e2fb8646a11b24ac30c4e91808209e2373c84919a6423401986e71d0a4e4c9c780471b2a10c47118ea71b523c742db85f7101a3a449ab827b22fe3a829c9ce8521be4e3c0238e14a723147c0f64d95802a441a373c6e7271e00540638193033a36549c389791ca14e1e06490ef270d4e3e3738065126e031c0c9938f12f236529c7c9431ca11b9e74286e7008e437c70a46e79d0a4e3c7938815102e20443bc878d104a12d425c847d0dcd4e3e4a18e7ca71b14e427081570ab14236424908d19a54e2e2178a8ca11b3134020908ca3c70a7c8f153879faa42cc9c35389850a1ba430c5387928645fc2c68181008e07b420982a8a70b15f425c46e78afa437c0198f270b5e09747498815102617cc0398077050a24043d6833d0012184437385530a9e1ae443288b9061203aa9c1c72f0cb54e0692983150d5a15ca9bfc04302323f4a9bec97919254dee1f08426a6f316bc50a516ba2d63f9a846c47104f1374e1f082ca90932124997908d1ba525960a7810f060e25926e9cdd31c9d430636f85729ba7374c62490c11ced41e6019810f1fce13840b19078a6ef1d9c215537587ca1cc29b9c6e30c3142369978849211a334a9b8c4a71d4d42368468e52a6df00cc8e8536d9fce13840b19119a232204a9b5c49126d31b641b653678bae116a846cdd7189a4234860c10f21823c9a846d08d189a043c12e8e4300ee3ef63c2880f1f79424e8498204a6cb0a148e55363894e4d12846ce85189a4d8c84692ed09714d8e9108e5f050a3a4a9abc09726ad4d86411880f26794d7e01e886a8c2b17dc30a535d850a1ba47bec1691ef9036e01382348027036c009535b8066335c25391d0a11b4234411535990d617dc73c53578a7244ca9aac19312f141f6193907ca6a720549a8c9010c314d3e2d78a8ca69b034c014534b807e16dc1408e90a693149428f856ea68f15fc7505345807a47429a1c5af0c314d0625a933f922e0b7a99ec03f1fd54cee2f48a98a6732a6454ac5e315294cde19281aca66b09b4132832aa66703e41954991850a264286fcf1d007e16dc140881121be3a42998c5f71d214cbe669911b88e2446a7c2c1931f094cb6013822ca6570b1c0655329a652032c1f183f10ed94ca61f783e10ed92e161428b84a64f118c62453238a724c8a992c2b121c94c6e1fe931b0c1920d60e688350abd20064008854a64705442ac521f8946487a990c0d3028d4c7e0bd853f0aed4c764808616a6370b9447187e2a62714fc0a1512390be448c872511b80b2010488d484988ba019422a845708be333c4249312a63305e40d64b879716140c5c3531787fa0b922b8d3150ae21c343e1531388c64c4a98ac5750ae613c43e1531388be3122988c1650395361e0a9815f02da361a82cc22b20b1404e00c9012a61f14e40ad855aa61b105c1e5530b890a122c31f485980c62162984c06510be068442c5307833a050a8e0c4a10c7647043204de982da05ac6f4510989c244247f3530581520ffc21c530182364c0297cd2f91c314c0e15f81a301994c06041808ea5ff14e461749799fce25e47d652fd894e3b4297dc57d18f94be61448e6282071984081525d85361c3c31d514da50e3f9a84dc0392107426c25a4e078afa381a041d0e5057e217c02c826f2106020c22b8455020a3bb2841c26f21ca0afc15d885f24ba016484192d108b6172c8a652f7853625ca80cc4a120314bd62508639091615ba979c4a709614bc613492d8a5df14e46da52ed8afe39f2975c5831da54ba64ac81449fa709b40434f0f807209fc7e98f0ea5cf010c84152e58d6223da802c54320094b8e253920ea5c3239425c52df890a122c32052dda20a028a96dc4fd0d1d4b66185822e86271ac418952d7878605d41b750d38d061a242e64fd592123f52081c2c30bfa434c482865905fa0bfc065810307e20d1c7765061809e418296ac4e90aed4b4e22d92d1820a0caa967c3c3025a0f2a966c7051ef54b2e2da92aea5930bf417f834704e9453602c809b04ce020c8a65257883a0c0a8adc03b22b511fe0a5847e9f4b05447d24849808221227cec03d1f3945ce4519256880706ec20141c58e8a07121abc37506ad457e8b9915e9f2311847c850fd80be43f2094c1530251438634990e097c711c45f1509f851a427a305c4810c15247e049891e91a705244695189807a46223d3c02f0f4d39561b88e549c3b0a1c70e4f61850e3d82048c28f0121434e16190d29fef10c47fb4f75807a3dd2946c4a52519467624992728d2f0f8c8ce433386661a5a4cdc3db1335) (ReplayFast.packedGroup 6 0x9ec39a80710c0e19c417f830305760afc70882691fa924964928c7580e22dee87282c31d0d249625391e2909f480c03847f585264bc23e7c83f1052433a304c28d1c310bce01c84011e8e24d205dc417124901c605d845d0f9e4a240388d93046f16bc30440718f9e0bcc6c98071237e08dc76a43ff9f020ffc7ba42f38f9e364c05d845d0072165c264866705e6214c5bd8c750dc216bc2318619109e215448088110f3210ec054854b274e024c21885f70fea12ac6154c7596f602ec22e82f310a6118c6254b7ba37e1f3a179cd931c8202ec22e8d930f9e165c2648607086610bc01c8c7502363e3c17982f703da05240548797120216bc5bd8b890e8e186263ac0bb08ba364c3e785970992199c4ae8463046e31d2720c6e11c8140f684e861897872fcc60587491785390684e93428c2b1b8430a4c6f88c631ba3e7ce410f9e02ec22e88532079456614982fa8f9f01c47208ecd264e094c72085af1b2600e49748e5b26a24d4c42787cf22b14d4e9b98e5aa6a3390471d52e9a5d2046c72085af1b2600e420b8e3b26a2423c40a881712021e6430c80a90dc205240f6858d1ce54d466c98e41264e38ec12985af0072136c9a8884f10aa1f3c3cc820b01c602a29a8cd931c8216bc30c86df0dc24a847395327817611747c792e99c8240f699380ba9c83117c05d4da3a6a21e5a6c9c0bb08c6117453188531899298e1468e1492d7017c22c470d8dfa1c343e1868f09d213f426c8777803e1152305d3bb051a118470840bb903601c401c809308620a3c6a580bb1cca16bc2008815101a204448088252292396c3058e5d0b2212544b58e630bee12ac49a87750dbe14dc2b78d9309b6052434f40bb94c601c43bb8d4b1c8200e42d78401102e1e344068efb102a240420b827b0176368c95d85af18a6182c6254da39b461b7c49a896b25763142720c0390b5e10044088825229239d2305c6e102da182a6d1c4170b2207a424a83c727520fa42c8889d036607a26c9c591092a15d249ac5f70c211dde0388777126a206a68ec6190dbe1b840a98e810b2212549d48da2926b24d420b8090926b24d40484a63829240f249ad3bf0b5e0a343038433085e24d47088667151924d681d81490c0e10cc2178a630072100440a8901126a34747248ff702a617dc7208d930c22164424a86df2751347649a8a51151a12fc53f81ed0e8e1d2454891ff151d24d63038671151902ee028903f126a042c12981e301760be2305c60b0c2104a60948d1ca54316349c952878af6462a060c4a922921e9406052198902155a8abc4850989409600c92e89f0f0a3c6a14ead8b6e4d4c78e4d619276358481f4e3985620be26c6c417276115262d5902480e3108c038854908ba4edc756827b051a0a3c2d7845f1cb6166408d81ed1f0e486449c8175032638e473b8d8c9d5b1524038845d276e108c01c8ead0b5e117c2cc811b03da052405487970f261f4c408811b0072023c1298e3b04163dd41838e5b127239ca756c45d10a709ac7c745498a9201c423c93b68a93214c33292870a923ab48ab528790a61994038854922ae09ec14793bf1cb6046c90cc26b08460be44c18021244616647c383ed1d55455e01c935910d712a4841454990a621ac1478d4700e216bc3328039012610c48ab8815101a204448088251a8615242c992a090d721ac4294f8d8b5e4cc2435c665007216bc9988d4e90a7214c435881b1d5b0a349df8e1090d7214c9d780390c0e214c2198d3b0802205c3cc8423015221ac7568593229a35b2756c14903da45340b58d6d1cb61c1c9e0486b8072181c2198d3b0802205c3cc80a90292204441288151202108c435861908fa1b7c258857b0aa607b49e08d4890a701c4211803923c209ec1498853277e396c2d78401102e1e640b580a890a7351c211807104d64784149827b007216bc9988401102a205c40889010f322094054886b0c3211f42588d431a9e15ec1c283911d5a4ecc5d742378bee214a038d3c5277a08dc3378c4908c619bc62480390b5e100440b878d101a3bec0288071207a042c0a480510cca19bc211859903ce064c7c680bc846f4ef411b845d08c64edc624509d80724272630c7730ede1afc39386b7a092166e22a921908ad08de9e285af08464f2c2cd82370d6e09ec9e48c4c913b4f1c0f646b780724a1c20042378b3616bc01c8401102a1de44808423046e09ec14783032792094c44e86b718ea4f0c63042378b5e00e420088170f322054480893b113a3c942fb823718e9227644e8c4aa7974ef473a53c98b5e00e420088170f1a203477d805100e240f4039810b0292094c0f380bb05f54f069e08572a78f03e40f446b78bee17cc30886b70dbe1dca9e2d3bd1a8e11b49db53c3a76e166c8b0851f12714ede33793b6a78314843b953bd80724ef46a553bf80724ef625491d0a5e70e2c50347778eee34ba2a4d3bd1a9e17dc979854922654ef68678d74a7770a3461b53b9a00a051a9dbc59b09914ed626d90ffa1fe12d29d9c95910d21dba44ec49511394ec61498302a75f0a346974f8d895639e205dc193056202ea304c03902da13847c686091f014eb62b788f189e223c22c7c4950b1e44d29d5c1671329182624087951e3e1e4c4088608932b1b844ca5305807215bc2ba84db02924c129d4c53f02fa15d29d3c4e118e9))))) (q (q (q (ReplayFast.packedGroup 6 0x509e04186e6a84b2904519837f150d508e51e8a3106e62932a10c62913fd4a5e02880bf0f3e1e1c78dc4651e350b7e16f87e7105248424cdd14b133515e601c903b014a05242bc510b8afe00f494b84e108f6442aa0fc46513e528be5178a3b06fe2962a0ec4810ab9506e01684652105440e4119103104121de254819510ee3bec410920ea83320848ea54178a7e0274a07541580921692a09c7931022117c99e540f89423c62441c71f110620c427d53ed821e119485c536386360d628c2c2a524b1407e250901f0e1218ea77bcef7023d3e169aa8456909f117c631455f88c2213a0e4c1690abd033e0e480cf26c6020c61284a7010600d49f98c7108d21c0427f806508ae181c322849b09de38a47c291850216243c79a859f0b920c9406586a30d5206b429a853f0af615dc8ea8149214507269b180cf27da043c032808308d2115c2e88f85281e07240b18d029f0b019423484570ba21c0427f86070c8a126c2778e29230a243c79a859f0b920c8419280cb0d461aa409081ad0a6a14fc2bd8577029207268ea882910561f2c41f81c91f0a4e52a07c57f1a054fb62539412819f033c9f653cd80961692067ccfb26c6057c03285f70c8a11a438091fd09fe13f49e6885f12161e4c3d5815f005e043c04d8e3b009600a406780d901ce03940d384db060a4ef447e822d0b5609ec40e45a38b461762a04c3f101954d8e0419409281e4d8c631540fa81e50242538cf32827242ca08c79110464842a07d409281b129c9b7540b82c633c2a04c0831892333c733940788c6213a9e1c4fd278550164af832b057e0332a01c40d1fb94d5e9ab8820a8030a647a053ff8c020dba20fc41f0ee54ff626d91a4a787035c9e1538186864e02472c57f11ca3f9a9fac66b27e94fee33592f4a7f31c3c8e053f78fd61efa97ac58b0e06128497a90bf0c714ea625093a8a7eb1c0c31d439b82c20c1c14586e307354fce2bf91dca7e314e40a88994a7df185475f50818dc224d282fc4a30136420429f817b20bd4fb60418c4890030a640bc92c687370e6c40086188abf1ba42af53eb8d5a0c6213cc04508ee09e29f4c159230f00dc8c353e78b0612da9f2c04508ee045c04453e39c1e0a3466653e1960e2afc1008ad4a79b16c49e64b89807605849f04b7196e22ca41008b88a7c30c1c07253df851a383a9eece590512383a426c84d023d4ab69568f1ca59700fc96553db8afe32b29bed37d1a0d4f662538d0c9b5b054c6d6530182ce4c02464c68711914f5e2b38640a7ab1c3c25093d4a38300e43c8880f0146100421c814923814f5694885172751020e2388082a7a703e40d6509d828e05040ba83688107020c84e53d18b6a057c81d509d811e427487253a98e1e4ea29e7c3a902894f36146921d8bee207237ec6fd24394bae2bf92eaa79716047615353a6a6396a9e4c38b159d2dd688280a4812302445ba53c78b6a0ffa5f0cbe517c2178c5a353c580a240e25bacb751cc14f0e27484d8a78311b453053bd84d2098c19553bb909e3a128aec03922ba028a9c6c5b51c7d47e67f388131e3e1eb4270897901a24e340c991f901cd4ece02f846f08a94ec62008439238316ac26d91c09e2f165c78b53a785f64d661909358a46b128431d930b246a15d29bcc0df08714dce14d9288a6b30c7c16952fba5f631c29a9ce650b0637aa9a8c29b23594d3e76a8656a687122c2bb5327894e35ea91ac14924694c060a68db8a5e337fc0ad8d88a1931f6c8644127832a049a970d2e108014ba638784a10c814a2638791c0a4fb0cac76a830123c70f9432c509d85760afc08b4ed5857a3b52805c66f23653b56160832a9c83498c44d911c901306544044d93828a035c3474d61851a371268ec46d0981217624a885c98eb02943c888230f1e3bec2548d6118a721dc0de918a909f49f40388dd68c17106417d456d8952208c41088250f223bec3c3893310ee06dc81f439b8dc60fec1cd42f38e3a265c39f8741150901c603890e5109e1174038930100e20afc16182bb109e1174179809f0c1615b44ae859709920ba415f82c30576217c0328457033a068479a832b20164bc40c7456d88ba181c22f885f00ca1c0422b81a10bb20cac85986850d121074134873318de166435f900b226e1db41a983bd0ada1c62305c84f08ba0bcc3038433085e182c9db85af18ea165c26482e91429182e03882bf05860aec42782f318a6108c2cc885f03420cac35f8fdd0c16181c219842f05d24de2305c60b109d314e62984611cf531d61468e1a909f31d44278d9290e31514248484f98ea01c4179884f051e0a3413d8e151d12397c984866f2355213e01c85af255e39d2179c07105e6117498082f308c63132179c071240601c401c887105e639042d78401102a240430c86e3109e1b8c15d82bf1cc63f5420b829306163472720c2f31b25213e79b80cb00c6398c42789089a3b1b7c37083cb03063a02427c26901750bce147827b10e201c442790e500ca0aec1798e6326124bc4487892588da115a179c84f0b5e0bcc37091bf1cf921c6531884f0072364c2d78401102a205c48087990c3202a43718d1d1cc5213e427845d0e6a01c430390e500ca115c1618f350ce24d3a427c84f124a39e44388d9380723e32438c92500e209ec1468d93019221c47084d93924a0a3c72d8417051a) (ReplayFast.packedGroup 6 0x397c1288ab515860e0c5594add953e2b345238a8515420e1439c8e64959b2b3456e83831cbd2bde2f585e714012ade53385e913e5237e55b85e915ed17762ee8b4291a70c5434380d8918f481c2d58c0508164e1c12682fd052e494c8ba81db1f6e108c0f083430bae0c5446693810d061cb472f88c715b23afc76c94ab1da5231e0b5816f1a0a16bc67848b18b56481c9298343002e009404c8489091a237c463823105ea301418a88cd0d0615dc6c181e10816108c46993870bae1cb44588e6502d63422463c8dd0bd2231a2eecb570bba17ac2f38b5e96af2d5c2f085e516b52d5e5ab85ed180d302e6068c0b0e722fc2604c1b1027d30166028ee3181152de2aa855314d9390622f8e40a96b0f7c1b454b380c6031aa58c34307be0c543418368a95f52b44e7854f139552b64eb8a750aa22a1aa55c6e902de138457e4e559caa338c1428d0aa953144c22b54a786860c5409086b1249508fe121823ea94b11749fe4f6580be046c7b2512d8236017c238912c8adb00b42b6516380ca458c872497ba17a059c4bd46f384321bca11fc23f0051528e369872aa94319a468e548189c244aa8fcc3630db9424e04d8f188fcb119ca408ee48fc7055c8fc420b80621f8c3f287cd0f0e424a103c03100dd00161058005040d527e6f98e2104ba30f26f9c25904b631625a0c683168121c634686890a89169e0fb868d0d12169c4384c05980a2d642ed8b5c980b17a42f18c049b8f371c6e585b51be5371e2d785b11b8d527650185ed14d142460288033212150662bf8948a69712747a85133a26650628c3d22b0a69213642691d49f7b4d2c8c34b7388c641e202ec08f0116017408b4b6f9f7a44f21c8c39116de0e641c98ba696df0e445bf839716dd0e461c6839107122dcaa21c6c70dd64fde8a1835a8de70d0492646ef8dde19ec3794eeb81ea06649fb86b897470d041954adf87b23baa56bc74b11452b46568837b072a0e4c56f4ad195ae2b441cc8ba295af0e0c1c08ad6973f0e541c18b9e982f0dd41c7838717453056a218c15182e2f22a4dc32106520482a4cc05f08d601147d9808b0a124a944b554978b724062a45c04508d6017c0464c3b84ba096461d54818932522a804c5992011519e72a9480a8b7124ca3354438e3a516a5dfc73f177d4e9613f9442a04b445481251ab806a4e92703c57f1c0d0f3e14991aa838b0f3c0e241f38b7607ca713c34b1c4d525624c926aa89b1294a2653c38a824f0a9a8c66b26a1244e04b891280eb00bc03a5077805e41da176c2ed12a9524e3698490a92311cc714548f88c64eeaa46c4631fed44d62ca91349f9701447e5548ba1ca50c4a2a84c4a913095c016902d1de61e4c0058b44a90f067442f5485904612e2a41c195215b12a402890ad232944c606490ef1fa9402621090089e433c843cb879109b624044119130a9033d84730512f88464e6a2a6c0a70a9a44baa3fcf9323b149be907926f104551f6254936188be4d848c6547b807e117ca3cc5b525c150f6018825700e544fe20088390ab507ce0f985d32879429e12b913ea07f12d4853903ea8ef11948a4547589524dbaa39c469202107fe0198787102207fc89e4c75805a31d22e4c68d0b9151c60fe82c8a8df19540fe8bd2a8db140c380546b87fa3992897c5f7225d51a615a892c92470a342fb89229f47124c7d1508589564212a33c475098549962399264a8cb043c6c5c4631b1551563268f34a1d712542c4853f09de15bc23984430d5238a404e91c321d61894a2a54638dc21ba473251f9807a47e27cdc0191f3551861438e909f0310d45074f2382da3c8c7c04e1d8032007c0454ced9c3a33b271fc27f050e38faa2fd43b059551761f083ed03d5516e60a945b182f1cfc60b545b8e6e2f1a60bc745182d482639c8bbc977f1cdc39e8bbe85db046c23c8597011e1324a2d834f0a6a14cc266895d0986124c176805908ae13dc34290f885db165c23c811b011e1324176824124120b2270fc28d050e387a7e1c0391f8610eaa2dc11b08f2023c2cb84c905da090490490f51b2a0b22904c3e107da474a3f0c8ef1e7d02fe3f080bea1eb0bb487a4fa388e64822328c651049a168a3fbc0351f461fdc9d2444b8b56112a009c02f002551662cf8456a8af01147b484450d5e51562d085c8a2f70a948bd5453a1a618e2a28c01500d2243c223544f8bee2e129aec57f241e208c4a988e326b95136152944b8e0a45527cac287244a1e5c3ca89011e3e3e5424093aaa2c7458c262544992d23e5c7a8544788da1312a22c15b12654dae1b686db26d5482e01680a8a2bf05e49054f79814e1e5c3ca89011e3e3de430b4e278ec61b025b6cb6d050609fc7134b6d9d1e0a2470f4ad996262c3c39e8b0095a72db48af8ad915a20dd45694ad9870e0dec56c54438512392a07dc0f901f6031a64acceb02ae3252a20c73714b150fe1798a88a87b17fc2d451258a3a44927dac0ff02563ed2491c6e1124550ee79b83ed018d50e6021823106824cd4755934ca86f12843819154a86b056c05152a789aa040406c502582f614fc251858d127e15d49539024a86700dc146909f08fa420aa18c06508ad50be0bf9034a85b12a443753938e1e4e4aa15c17f23991e9623090cf0f4a3e228c9c0a50f22208c8c95413a82640b234fc43108be1a7aa14c271010d)) (q (ReplayFast.packedGroup 6 0xd0c127807d064a10940ed919a80fb0d0c3968bef015a234c03e80b7049e2b041a182711e9a01fc03d80850442083c4688add0bce23740144add914200a2468c8d100512b06056807d016e2fbc972919a8d2b272c34a89d4957b01640664a9393ae276439b89d4939b0b5c4de40b783b6061a03ec0ad11a6026403e84a3016e076c56e92070086017c6068213016502de03e84a3016d1d7e19d917c80fb01f45a48343249a40d438d875f17de2d244e9407d97de0bd4127807d0856076c92989cb0856076c0f08343062a1a9c4e789d70a9e3b4c46fc7430e722c521c1c8df070617ac5604383961217b455e407d868602b4494818b11a6481c090804700fa02bc0238219240901f6023809900fa00a410980ae816f481c02380b0815b2fbc9c383e3049e52c492980ad0bea121c2458143028e076c5a488f715ba006421586a70d62481c47d905503222734809827b0546387422e84791cbe2f5464a8eb526be3b3a056d38707c60f3460882f5049e52c492980b7090a050c0a381db169223dc56e842b0d221a9c35892070e6a02b40c885470b16429424a8769055a404c04286750c8a0ab45668db928ce0e0c3078cd48707290c549838321c502b60ed817b093212940569013010a39547308af31cfd395672f8acd0dd23a841428db9941a28642f38a14959b2a4454f85e714d102de92980b703b62d2456e920700862b343f68191139a3626021805f1f752bce0658d7915e63a9264ac6e91cda380c8858ec897ab2a4454f85e914052bce7428e751bae12a49ae4acd849e02dc56e81db240e23dc35880430d4e10ac3b385250b16064489c89cd843202ca3f6c53f0add02de12787ed016e231e0f09376816f231ca58938707c6050c09f801f06860c5435886a70d0a494c06b8543240e45e400c88cd17de093c72f89cd295202dc5ea8acd15e645142ec4af3a30627544e789d70e863afa566c0b10559237e46f8af2816f086405b8641192927361a183150d4e494c29548c7a70e0d0c18a86b10d4e1a4490388cd02462fbc2898acd0c82086446383e3079a06d40f089d5139e27344dd89d7137a1d0c19d8eea95b32c0c57f85e915752b36a58938707c604fc0a18343062a1a9c29f8019119a2fbc127925315b22b340904ad986860c54358813f0032021405882ad17a92b360f0840f0162272c4e789d7055a2b323f6d4b1270e0f8c09f801f06860c5435886a7003223345f782f5049e18e43f681e1081e2b640588e65055a325672a89be8fdb10ac3f6876897df4e1c1f194b1029232545f7813f1927143c00f852508a92fbe64a81e10292234c649809917de121c6c480b7002a006c6064d899b72481a5f7c343049e32540f0842b0ece1d846498d891dc6422486f858b17dd437e25286389b1332540f08c931b123b8e0a492071bff011c0574d89849e36246dcc3432112093c64a81e108561d9c3b282190a4a44e26c4c6070551324e6c48c931b5b053c6cbc1591945324e64981651b0136266658d97029a373a5f7cdad1cc205a40ae8d8897d72fac2a8855317dd2fae5f5855517e536b67308dff029e36e26c2cec321be3b3a64ac149270e0f8ca589253119a4e046c18c95027e050c00c84850162340c0b58e5c992b05249c08c949b070524a5b94ac992b36740aa8e5e96972d2c2aa8b5498230f849c34c0f818e0b22606c3430052481c0218120980f07545adc3e30359092e1f0824b270d234e1a188d2835307540d44acd959a153c5ad4b1380d24d9a588cb110e6e2c4a602c74316212b761a18adc97c305940ac8d8497ab04fc809920696c307c4118425184a22d840b68dac96c3094464a4b5d8ec61df2586cea902da33a257bc48726852ade4df89c50706275a54aca9514920e0450d4a9587320e145044857952a215c7304a958dca1b8c75b47d7851e39b2127c343049e1cb635383148bcb17945f085e10bda2d7234bcf830bb1173e5878b0d157d06a61f181a8849f0d0c5a1824e8847136436e868e85eb0f949c3424f8fae0bd49038ab72026211ca588af7049e0d0c18a88cd0d061a5c39685dd1e0a04840f0840b03b6108c7db813f2702274454a8b610b9e2d7a5b0c2511cc92d7e39e8743181d2a565a885ed17a91a5e34b81d5081a07c4a53472d86860c5434188cd0fae0bd49038ab72026211ca588a9515ee093c23881210a4a102c0ed842321663edc09f93811ebe27445af85d70e592d7e1288e6515261cdc5484b5b8e863b4a3ebca95240e2adc17e824f044e2a32130c33b04c21f5c35c4a9595ee2adc1778b57152a27fa5abc3e1049a4e1a2f2cbe1182217945b041a9981206a25a1c6b106292bde12788f70d622a3a56ec1db02412ade903822105ee2a34127d207049e098c55b840b17452ade127920704d62ad61a18120956723ec090424f849e0d0c55a88c788e20482458c28f1cb1093e45885ab2962102c0ea81db118e12140a1824f15652ad657b8ab6849f481c1a18213044a0bd46029387049e234c0144ab3a40e075420585ab0686211c0638ab515661a0c95f4ab5980a0bf41268ed505a52ace46382ef03aa481ca5881db090a050c7db8423081616ac42381db03c252c446693811565231e0ed92071f6e108c0ea840b03c216aca588343118e0bd41778847202604fc18a88cd27021a0c559d3871ebe175c3968add0bd2) (q (ReplayFast.packedGroup 6 0xeb429283af162e132c17a84e7161202b403f8343010202bc5858121010a404c9c383e3081204fc57f44e7943628245098b350e42266c50e44cb80fa0ec41d78525162e2c2428980ad00fe0eb41ce837106860c945a58081085a02bc39a8b55161628545088a1b1412283c39084cb0d321b1c43c86ed100616b42734b55810201f41d6834316c202140904b4b88da2d2a5a7c2871cfd2d2e03e83af075a01fc056845d0a4a2c241d88b1703aa2d2c08d94b308ba042c6388d031d8635c40168ac29697250c7c580b509323ad46c28e3c96131494056807d075e0ec458b8e5081030d0c0408120958712a481f4ab98dce3a722a8c3af07622c5a127cbeb049d153e2a88b090aa6153c55c4551969e2d542a88ac2966b1d0c39c8b98961738fc6828281197d2c265a58aba8e43286c5048a190d264952089ca75152210d453440ad815a324c08944238a7e14ec06c4113815a143c03e80ad03c2044c1f2872106861d5c2168b0904ce0eb41a185251615044e03e8721015a078403f834302261a9c1878422961301f4187834300fe02b40f087210d4e108e292858b0b12108c2028eab08a923769f18e6c884710b433c832504e244e2089c07d07620ebc056851b0e422bdc1d6839d0686108c08983168eef51847b141138d121a3402191cf022601ec24685768e4302b40f08ab488471f0c21140ad80fe01f41d7839d07620d0c2b98e2f0e42048427485210a3e0754203931301b21ddc107821f1dda4e1c05680b70b524c523bbc41b082e257433c91388ecf09945b0472180fa0ebc1d885731c5e0eb428484e90a3e1d9c246853f01b201ec390476780fa0ebc1d885730a3e13a42848e2f073a15d43b3877702891d9e03e83ad01b2044c390c84708a9044e244807b808601ec815407f80fa0eb41d783b125be01fc94484a10a3615d203fc07d075e0eb459a811300fe1c82089c04124b101fe1a1807d07620e741d783ad00fe2cd408992df0c7605140a1801f07c606c4041842d1e6e197416547218ece01f41d8839d075e0eb403f82f5166a044c1b88b5b11ba26ec4eb89c513a226fc4ec89cf0d8e0f6434c873924a2452c39048dd80fa01fc59a811316b601f41d8839d075e0eb403f8b3502261d9c31d8b5d270e10242028d8711ba02145848c9c8ecf01f41d883ad0c761d9c03f8b350226167432f84970c82168c8fd4b0b96860c5a46ec07d07620eb431d8b5d166a0e741d7807f25be050c8e688dd1616010c5a1807b041e00a45d9d2a701b213442954b438086211c0454b0b868638bc1388b0a91eb125c47a4113880e044a59ac07f00fa2ad4470c407270d0f6e54b8a3e80ff01f41d6834307b6105c03f81f12496048203fc34300fa0ec41d683db0c7621641ce83af239a2d7420b841900fe0c94717928911c2006400a8c090352048404084550a1e2c2e58b8aff96123672470c07d06860f6c20b88e102410f6e03f807d07620eb431d83af073a0d0c5ae83db15fe2c2a591cc1d04b632da585d289239a18ec192831b25be04840ea841b02862c245858b179b0652ba585cc2d1b76369c12e8a0314021d0c4fc4b09947e2a5c56e919895ff01f41d6807f1c5e211c28f8f9295e7395c63e8ecd1a1e47cc6be43db80fe01f41d683db1c5e07c4021823095bb055c0a98d08952f2a5c5608125139e1d0c4eb4ac194921d0c5204a9793c61d0c4f44a3f93aa291c09289e691cf273c422c74313a90f6e03e83ad075e0c941a18eab076218ec5ae831b00fe181c1ce8371023610b43aa873511ce3cdc5ab8ac116c2211418b86870d22036409183db1b0628fc3778a97153e178c5014a3f90f221cc3f581c3147e439c5508a050ebe29da51fca4713de1d7c51f43db93ae27144ec83db28852b0604085dc91cf0d0c03e83b1075a18ec1d7807f064a0c6c5ae811b251247341ce88e1003230248cd8d831b0e3342470c343064a01fc7558fba91bb12242478640908b0c94422486d82c632a2422c09b21e63cda3ffc16d220240bc076407f80fa0ec41d6863b05ee1ffc03f821f04e51ffe03e83b1075a18ec192834305ee0c6c3ff8e2f0d660994090851f2022211425080b709a213da3ffc243048a1ffc0428456908b211431d47ff848609149aa807d07620eb431d8325156a106c3be81d505ee0ebc1a1831b073a14ac3ff88458c82130c2fe90c48fff121405b8143254d1cb6230909a863707843b3842c849f2c2c57c854f15fd02de244823e815b123c11f407d80fa02b412282431f0902b646683430e5a52c405b831b149252c452380ad296227bc1a1824f00fa0c9421281e129622904127834300fa0c942138425036a155439a875f10da21142c3431b816e0d0c127807d064a109405684270e6a07543ff85550d360e1436388d110f221cc3f581c310f60c6c127834300fa0c9421281d513cd21ee1ec88e086371d7c8be831b06b604944ed47ff94060d0c18a86b1152217a454f40b7a4a629d41a1824f00fa0c9421281e124a629b40568343049e01f419284270e6a10940ea94b124a6154c05b8b23176a0f6409283850d8e0d6c3ff887b062a1a4446840b7815a154c1a1824f00fa0c942138735084a0754a5892530d2602dc19d85e911ba2344473887891bb494c1a18b43176523461c29254816f2c5c59a83d9024a0e1436393f724a902b61a1872d25ca) (ReplayFast.packedGroup 6 0x1b1c1ae869b22861bc2089ca1b0226286207acb171d05022e03d923700fa106c0ea81b50d2a1ef40d783af073a0ec41b88551162e022c74180f5153e29f452489e9152e179a07ac60f150a27e452089e314f20cec39b8a9707b21b1c07a8a8906b60bd411c87fa8c1f1d0c5238a7b147e179c4f3408b8116239c4eb455180f648dc03e841b03aa06d434a87bd035e0ebc1ce83b106e2147c307855113aa17b44de45518aa229045238a491582154c76945518aa2276c2f689e68aa304941ec855113ee17b453d469580ba1ef40d7807b00fa0ebc1ce83b1068615cc71782170456048428f81d5080e4c4c5d990491e721a52307ca3d14be278430789c880bb046c02e46958aea122482c405d88e20172045cb17139626f44eb869513aa271492a88190ebd017603d883100ba08ac110808a8a4339341438ccc80bb0d0c03e805d08123aaa130c039113210ea02ec26100fa20c4290807b075a0ebc1ce8dff00ba0f8c436801f027e1fac669486d84563eea02ec34310da01f41d783ad106237fc130807b045614843de85ab073a0ec4216805d1812007c70e92b908ba147c23b857309962c5c43d8d0919f232ac2c188e1807a4b8243dc03908022044412815f1bee4524693405d863615cc28f805c84c30d0c03e883100f608ac29083ad075e098428f887b080a017243dc42d07c2394c43cc9c1139a26fa439cb01180a2c3a2e7cb03157617b45784261868601f429081af075e173c03e883103f2148403587bd035e0eb41d783b104c121b60418873085909864e089bd13ae1a544ea89cf137e0b5c11d874304c120c603d83431ee5200e5a6855516c51fae0a9815f1b011efe39b8a048f7b07841a1850f02421494893476795ee25ca2e7c5cf0d330f84177842c8b9f2d5c2e74521a46e01ea182ccd11ca209fc70941af80f614a403e83431ee606bc182812089972344a058ca88637361c47e8c9b029632aa182c22b246e132c02e41af900601f20d4c2871ca102b664b808182ae33c203fceb502da33ca03dc0810a420204717807d075a0d0c03d8417080a048418d938680f7020471784db00fe01f41d683af073a0ec41b88343021637fc0d4807b0242146c28f8509036a075420d8305015a06bc52489e914fa183e09285e787b2154607a81990f7e1ef441887f909f619fc43d41af8aa629fc9148a60815b27444df89d713aa273c30787430bce344203dc07d075e0eb40408e2f0d6602b41ce83430636046c28f8b43035e01ec26880d909ee3da4242814307c6257c0d8431b80861d9a0d4c0ad00fe06a418d8b4f1ca10c6e03e83ad0102147c6dc41a980fa0ebc1d680811c5e37fc0d4424f9432070e50a85e913d506a60568cd082271d0c50940af88c631a2042c8e11d6d020603e83af075a0d0c0578121133602b40e18d0300fa0ebc1d683b110f20d0c05781210d32020403e83af076202141f181a90226183c18d824e822702041a180af024201f41d783ad13362acc0e183b1022506a603e83af073a1fac0418019035102160408343015e048403e83af075a266c559869903860ec42a8808505aa259c089c11310da275a4b3c60f0dc2259c18dc31b17da15545834967881232cc0b189d0810b0d0c03e808103861a640578121156602142a889670c1e1b844ee8409080a395a4eec07d075e0eb41a180af0242266c55981c313ba337418d84e117d927761d783ad1336106466c4967875e0eb44cd83b113ba10144b349dd99ba3294270816315f9259e1d783ad13360e743f58267003204fc1c188fd82c6259a057c07d075e0ec40f08b17015d1c867b18281196902be03e84170d32070c05680af19a2250c47e40af80fa07540e18081015a0eb41d7839d015e1c846788449088600642428a09137e27740a2812519351c865068f81142902be7c580ae8d3302b403f807d0e42078450740af815e02d400c8485028a1a62507c3af07622c5c73f472183860204056807f00fa0eb41d7834302422acc0428721133701040574721995e341467a84e102c62be43908aee91fb39441408e1291c316c471948d182da057c6f747ffa6024bc22f3c0350ffd139e6b08dd8838701f41d781c309ce02040b689c913a2179c4ea4879943626fc2aa8a0e90e70f8c1f08abc8fd71014133805c8387070c0f080ad00fa0ebc3f589d102be37523f5c07d07620eb404084e71b7202b403f87eb11c22a7a3f5c07d075a02042738db90bce01f41d88a690c1e266a0e1c4e7010201f41d68db900fa0ebc1d88b1703851c862f38afa8387020405687eb0386112473441c380fa0e7403f80ad01021fac73f828d050e070c27383af07620d0c00c813f10e61c846d88419147e2a5c75c487391fa2acc20b8e2083871fac2738081015a01fc03e83af073a0ec41b8834303aa070c5598eb6838721cc0e189d090e7183c56641c394fe2a3c5378a4303862a423f5c4e7010201f41d7839d07620dc48c091830226266c3078a8f14de290c0e1c7430d261b1c468887910e61fac0e1936322f9266e056807f1cfd23863078e7e89cf01f41a184e70242200e20d877c8e433adc1438e988d33283450a8a09137e283c4ee8435024a36c2273c0810109132e204877c810b0d0c353831700fa0eb45a1877d08124cd2040c529010211c403e84171569020603e84cb11c201f41b883b1073a)))) (q (q (ReplayFast.packedGroup 6 0x3a6a65fc043008e170c6108cbf19b933d601580170c4218c431986250b5640ec56b840110263c7c678c4e120392b5e0218047184632fc67047338e0a1c0c3a7818f1dd22b4c72f45e58d96088c2dd86310c4a477c3658cf115ae228c3998cb30bc933c600b801508aa134c78c4cbf8c4a097411189fe997309744ff4aff8d9e2bfa659c3250e4e1762655d1a51dca136c2d5908d0ab902fe14380bf056a00047974ca99bf605cc6804a3f869a28fa17bc34705ee1d52653c29f11fd32966f48c9502de32aa64dc6d10e31325664a815f02c633aa64acde9194d016e04e805b26991d761f183e101951bbe3ae8a6e86131bbc3bf83088de716643be43bb87761bca649c21923c90bc61a382f1084d31a63518e26983b13bc2b94c11a092116a606c6a514dd302e5be8c9a8aa72df4654814b192d0cf63a185530679301e19f83ad084d301632a824d0cb1300e24e85c30c7930062348c9697e300dc14480a497df0ff41714b4388e6124c261495d81f2301a47ac703094219ac14b93fb0c7e4c2c2e0902109d24292460c27f19991dde72682b51cdd1d66390877719a90bb62cb84790992046c04782ed03d60bdc79f91fb1eca09145f842ed85da4eca27cc37f15890bb608d8479011e04142cb84c90eb230243428b43118223d42618499055613e44ae868323f60bb47708eed23ca32e45f78e610cc60d1c38d8b769687165c23c84c90236023c3338ee123f513e623c811b011e30244608b4305db04142cb84790236023c17691fb1dda13e41a3817503d9230619288c096871d64341811b0b2e11e408288f50986126404784c918122fbc155872112ba1a148fd8ee10c963bb48f28663069e0d1c38d917116852fbe60083688e431ddc3904763808a36923acc4790b2e2fbc6028c030a0e13243ac8c1118161d8c35f81051819304624a9054981b046c2cb81ed08f2023c606819f1dda47ea606d1b1031d302e08d8597180a11e42648c030ec607b435f93b7020a023c176817503660c941388c0980863d92601c4790b2e046c29a84cd1f46300a602c59708f2046c0478fa30e2614d42668c029687399459fcb43167d300e4ad84f698030f7c1f491d297e3010c1384bef890a130a51fc241147d2fae01c91ba96eb12a45ba4bbb97f22fec3a28bba97ab13bc9504bc388e2174c3d44bc1950e2a143a28a4e97734414816476d8c961db25dad10523752e662c88495237915c698a857109d21bf25cbc4971a392e0e8dd8efd1e212e062cb91bc82a705b40a98d9c96fb054c6cf4b6384fe52225afc82304f647025aecc0118061d145e04b578cc2436a5aac323063e06c25a7c34d069e14ca5a5c6210c6212425a3c31f0646074c09681ac96872d0c5bf873716f92d0e39f873b172d2cfe5cd8b810e8a2e623b3c70f0ecd2b9619f83470465220e01992b690fb1204308486387ee15fc572420988c200cc104471f830a4a2235cc0d10a7213847f3880d10263be43d68f1f221d19fe23290568cfb05e414c88fe8cf717f412e802d0cb2195415885d1123617c413d8fcc8a9318fc31e86df0b5644fa27dc0390e1e25cc31c827b0a910b3e16788630d7219ec33e8882859f21f4167871f0cfe13ea59ec3d1100d20de1fc827d05c120ce24984428eeb13842188559106620dc3ba88110bea3f347ba4b33927e43a48bf8b2b802a0ba479b4b158bee427a378c2870de12c2612b9212960f12a42309146960b09748fb4b0389aa116a580cf830b452bfe26991de95db129c8ee4aeb95fe2bac576873d15c92bfe57f8b150e822c0a57fc73f0e922c120ffc46100a207fc3cf916495fb119c8084afb8086023257cc25d24252bc6a1d81ac95df125c78942d1863e0b42566cb8319b62d1a560c0690bae115a55ac45f24f52ace2d58ff08f37014489e879b1e212a5e3748eac951f017c2388f0494fb17f433092f694f7096c6e54a738a12116a19ec33d0d264902537c34b0d81297e1f28bd294930fb47d54a3f87da4cca515c69d07160c22514c3bd12811a9e3539230942b04b43f74107820e453a508d16d00b9283e17892268487090c76e49fda946228c31f49f788ca433a4f4c4a7253d112e26d844a93cf06148e649e38952129c64649dd8932511a40fc5f70956207a4ddc1891375276e26d88fa939b17449ca49cb832a26ea4e0c51d0a2e1dca4b3d3a3242123f60a381888f4f41a4a5287a691cf0ba4872489988d250c2089cbc31032044a43dc503098521b616580ca90632cf44d2873b0e8a1d1c600481996be302a3f5c46d28611ef623394308ebf2894514873d14551bc62fb86131096215477d87991e220004052469b9dee24ea34ac1b303c5183e24c920c817f0ad425580be8bcf11848fa455196562ccc1bf8b3e87b71d1473243d98952506a1aec4f7226d0d6e50089fd0bb627ea19dc17f1f150bd651b8373149108e63cb82611202136c8608618835f1184561411397721d145f840f580a23e42045c57d0b0237b202ec05d068601ec090407d950a2a1c39b8a8880f701ec03e83430116250c7b9408b80fa075434a87bd035e01ec1a18f7301161424289841b075e0e741d880f507b60ec41d6839d075e105c20d923701ea044c58b8cd1162e0dc411c8da7027e050c06b81a90a86477c7514239850e08e4a4e8a9e847308e43a189f90bda298211cca4714e6) (ReplayFast.packedGroup 6 0x32487790b3236945e60bf9184a2eb0104252928d031602c28b8cf491cfd459626b8f38a2b71f9c90a514f8a6e124243ec87d1a85452e3738c26970b1ba490c8b84a28f215c75c4eb78dce3ada4a6c87d0896072243ec6e910fa25328a1c5831a1d3fbe2fe8feea27f43cc72b83fb1c9544d639d8a9ca23342fc2b7510f8b063b6a885c70f054a45ec0c2802b276144162c18e4693b716ac4ed4f7d8dd215fc907882312a6238c7be499b853205e44cd494d8dd22532879c3f728d5426604b90989fd7117c7f550e9817e17ac37850e78072117c84150c58cc24312305c2930c15431614d86fb21b543064eb93eb138542be2be92dca1371b342a24e019c0e3802846c0d523bd42262b58146a10f1f6c82150578b6a4ada0c6c99d031941568868436a08f4d5c867503f89c200f422f90fe93d313842ac497f93d21b942be897e9fe316c412c8ff0a05f47a48438059008225140648f49035a0c8c07d9428a05725142529093025e40da6e2c6db06d907ee9b08dc480e7135c8ef40138062208c4108825101e1e1c200843900e607ec009502380622dba80ec27313fd3ffe12d82089fe70fe41724ff18c3200141c582e49fb31a1c2a2491da70a0fe448e4f998dea3fca7b4c535130e14ca559c791104627da2bcc703094248d413d93050af2122c5594b219ea6359a58fcf991ed11ace3598914963b2c745908435163d3f3604e854312dd1a5e26984d51e321a5a4c3c6af130d3eae9d991fb17b211d4952850929153e4e29c882c9f23208ca0c4f858b62388a7c0c4db23b13d8e22f93849e873a6c076c6e71aad03a639d873f153d000e076800301d10e5e8518db087270e5c1c98a1a86fb0dfc1be89d69e5f29144e9837d14693c4e254918d1ce10c4e1a0822106253c265e994930e5d3c1699d8a8c9def124c23991348edb1db43b949cd80ca439415889cd08b53bae23587009dd3124c233845528a2114a771c46d0e013ab612e825b1c451bae1c586ea9d47106c3b94e9d82ca0a3c0534e998fce0b8a0d7c033035d3a3e8558d8e8eff090432b46eb8d3a28ac3bf86ea9d0705e48c2477b8ef6196272ac6ad0d1d1b2e36586a11fb138fe1df87169c674be466b4e2f83c23c22713c0392045387672782b51a8d37fe19191a28e3f0a9438f4df7894a49da5cfc4972941234e1c78b9e8ec703dc46946ef8d421bba23ac4750ec51d5e3ab8a5e9bdb14ec96a4de782c6442a6dcc02f253136c625393e691cb117c47240cf836a033a4b2c03112c9110635784409b4f09f48ad4d9d828a0c6a3efc3df067e0e7421347c18f821f7a64bcb7d19d2055464b43e18d421b2c38841b787c2478a092c125036e36022a9c0ad0b1a154a3ebcccd0a431f5c72c41538a4239b2056c15301591dde3bb8d449b0b361474783fd1bcd36161fc83fb1bb932ee1908f4294570cbc51542f785ee0d1c34c865a96db2db46748cdd04fa32ea6b0d3dd1999022e0458eaf0b0637ba46bc02d11ad349e746828b1c3533c6270913a997f09743cd4ca59dfa24ea35cc155007a1ae264cc6a90b8d2dbe12d846316dd300610982250051235619188d4959332640ab8cf8958b2b149e48ac89727121ca2b4b0d893613bc8cb4ad78ad6411a321d22b0c8519ee02f84712095188639490948ad7035c8ef408183364c8203fc5ab0c4a18cc31085c3172615ac22e808100fe1bd438280470056005c00c863123be3294679840110263c7c6788cd0810301fc3828b93008e00543128081018e040c0ce81530bcb063c4e9408180fe1c145c980470c4a0204081cc950322274a040c5e5010201fc382856b08ba2e4c11180470b8618cc31290af0cf6040c726467b961a3574725825d20b9179604080430b86318a081c25d050627aa040c56b08ba16ac81d8b9300fe1bd43828047003232948ef407f80fe020431886251a3901fe2e181031d7e170c75885c30ad611745c9807f10464e1475a407f8b86011c5c98cf300861e4403f893318c5040e2b5845d1726011c01585ab0802204441281031a1e33ec9c28d02820715ac22e85ab00562e4c20088170f3218cc02185e50c62189456b810322023b0a081c45d080240c497d8811104a1174081918d0cf64bf2081d2fb102220944fb8ed11d4245240818d7095af15ac22e85ab207605b42b5845d0b5600ac5c992e11d8502062b5845d1726088c01580170c4218c435486250b5615ec693859d09221b3429b871523be15046c680810802205c3cc8c0102a602042b5845d0056349c5c982230c4a1aa431886210b3a005c36687151b1a124429b857b0dbe2b5c27091b6980315ac22e8b930056188431886330c4a41ac2a48ad68103011c31886210b862e4c2b580170d9a12448ef85410a6e15ec01586df0102300441e8eb498032e4c69380170c62189435486cd0e2a16741118d8d197d02060a980811801349e236856a9a23142c22d4ca5829209442a09042992b32940b08c949a0b138488c8f748ad7005c00a86210c6215ac2484cf5a21a3dd257fc01509fa11522b5caff08a915862b0856b20852e5673282831cad2e4e35486310c42005c2dd8ffe97172e4c5ca873d17151cce28884d88bcb1794365822b008e005c2dd86210c6218cc35491df092215043998bd314be1f0c45a83ef0e2a0f040a482230c66189417d845d0086170c67a8c471972)) (q (ReplayFast.packedGroup 6 0x1e6481693e91a4629f46924e419b4e322269acd351b4f39046d38cef282e3cb422f84a920ae363c0ca814d2206389c882918a9e5b39046d3856520ae3722757c58b18c139068c38da78aca33bca0b81ab1c82369c25085fd1d5e38d425480371b6606540a6888b208a028c24880090f1e14dc83d4eaf9ea633ba720d21919dd369e67785651ea637c2677cda719de15946948e411ae200e488e879310224d0a720ccef1911369e6778d35997a3512677ccef1a6a369c6818e3d08be4f42718c1651f79369e69a8cef1c82117c80192629a6b32f47354cf58492116a677c5651bad32f602f847108aa12747a885091f652db624e903712d12d9689f89c693d301047414565a25a15922c2d3130a8a134c58945659fd216144f484a1282e15948518e5b22ea33bc5b249e980be11c422a84ff0b0a2db469a8cbd19f638ec74f8039205a1e4c4088cf490733dd441c89e89a6b16147f48e66997b198414d8d3525812db602f847108aa13f427f8bc30b0a3fa472d8cbd16da33be67d8e3b1d3e16d45f887970fa6369a5b6ce5b1c6233bc74b8b6d1f3209648fb8f2d1d6532f672d805f08e2115427e84ff1786046c2fe86611f1e3d947cd826f1f324f8c133802b1daa102c8be819f212a09ec4c781e307d615ec0a481470a6e36bc65e80a90f26204471d8cf58b6a10ec2708e72997b32f467c8d010b6a1b942708cf49b5f33bc75793c91d652d9672d8e3119de36bc7598e9716da00dc0ac83f904b22d940544d35a2fa099a2c2d08b0942428c2c2908b282e017c7f484711786115427f84fd1f3232245be80350aca502c05487970f261f9c408940b1a6a4d0e7f58d389a6b34d46ae8d53268635aa2c2d08b09421614851c1830b1a2f0c2b84585a116505c7f4858522ea4d9c01a93b108be45245be90a2a76300d45b680a50f2e1f9c74d8e351cbe4d0c75f536799e6461e254845f096a400e411880f267a33022c2d08b0acb128402f85fd0cc2046c2c684711786023c22a858520024c5427f84fd281e400c7cc8565230d422e7f48cd326ce4ec48458d6727d650829d8d36719a64ec484593eb27ef0c148c953dd96260caa9d8ccd326ce017c7f4908b08e22f0c22a84ff09fa3e6475a8035276238d413f8e9aa117017c330829b21164b029b3ccd31fd24f749fb941d27f65084a05805f26ce11c45e1845509fe13f47cc803901521e44411845f26c63d8c69f53e380be4f8aa0ecfe919a64f746b393f7a83a4fec9fb54298506439aa0ec05f27f62db42388bc308aa13fc27e8f991d6a4ec401b8e34a7f7017c2fe866127c7046c238808f08aa063c13784ff04ce3b54205865907e2078a9eeccd327ba4f8c9fd941d28433554a098d36a83b502c22f914ca8174e9469982831a614fee02f847108aa13fc08d80390bfa19847c78f9b04de099c76a840b22fa067c32c827b131e078c1f5857b0292051c05485370f261e544088f1f13d23fac69b53e389524f8c9fbd3eb1c42464a9f5c45f1fed4f9e0b892dca7c7017c238845509fe046c3308f8f04ce102c8be819f03d609ec2bd845f115d464e01c9192a0af117c254803920ad38869d28e21050638aa9eecfe91cd54f263728f22a7632dd42be8ebe9f332b0432e859912523e64630508ba2fa099c238908aa7471e4c4088fea854f0a9c31d53878eda17f4687882f25aa1242785c46b1f663cac5608f0aa703063c12888889f4315ac7d0517d8582102c17f4fd7819243bc7ea917d1fae4022713cfef286e16ac13d8e26a6ef1a2c06c52d7a5ae4c329b3c17102b634629b2c8ef03d53e86250817782ee3e829b1c5b51c4d08fe11f8270a5b30a8496c535f8c6e4d763668940a6af128429f909281873bec0614fa18a7e3e829aad33b028d40be716902e9e2b3c546d3534d854a25ca9a1c2591fe545d615394369e5b3cb47f9502b87fa16040e541a1a05645d40209179094a0684849533b90d24252904c17f20652f36869930497972cfc16e8bcb24122f32989c5450b4e135c0145299a5323ee47f0530590e2151434385cca60306e40798cdb21b54be64388490992706444de8c9313854bc6a3886569fb31b347ec8714a06f02748378490987709644ff49559876392a4a2ca0313da0dfc4f741a1813601644aa8945008240dc162812f0316068496ac5a7257300a4958c4d701b14a7e00f813ea35b33f48d68d00851f0a3c72e52998bfa0a846014c45988a310a854c60111e131161418c4483933a743c888230f2a3c7c147857f215211740e451d386c21b724edc287014e1e5478f87971202276c8e9527b89d6111293bd45f1e6d49661418e58a4ab1b9c6a65251a27e10ac52a524d89424ac2920c2a125d148d615091aca463404428b8fe09fdf128432e8fee93b7276c9c4519180324642914d06d088548667a98ccc928f12744b447c1833a251a15bc1591cbd066615b87c10331484e3ac9082a42316640f651ad8cba46b2903c5390fed47de8168e4ca3cb1d245d24f8182e2384a0e4c1670dd207247c08f78a3c706444e751d98512350a2abc6df12a6155a8e9c6e9283a247a8dbc27f006e15f45ba4f818b563e0275bc2851cb135ce75b8d729f6f05cc7db51b582e63e2a8d1c4a30879180e30188f0a33334c49658d5a95732ae46ac518584ba4d928c1d4211e8146060aa89d2994f05fc653517d8b32) (q (ReplayFast.packedGroup 6 0x96c5a680e316611b2e2fe84b321be052404c84a51e32152400089371e461bfc356859d085609cc12d8b3b16a62cc41c4935283ff17f42598099094a3c642a185490a6e0004519863d261616ac35488e904e640142cf81fd0cae195415886cb0e9e3e647478e311ffe07fc7efcd5f04fa35527ccc06523ae0b1474a851309fe0cac18c8352946715240008a3319b6390612d89fe9467390425985fd0132129478c85490002437c0fa90050dfe1ab413d827327c205cc2ce85a914663cb6975808b1be928ce51989f9040229fa2d4c5b51ffd07d62e985a903ea4bc2720c4b30132129478c8549000217f478d8e410c663c8c356827327c13c8e80285d30b52006c0584e41896602642528f191e3617f42a4800121be336c7204f1b825e217a720cead157d152625980011c8240cc04c85fd0cc2129414e8f1926161b3431e8549260a02642528f190cc20a7498586cd0a8a133c77945498292129431e8537206e05cc623803f18e23c5422f85489e2b15fc61a4e41896640cc0a484b30132129478c85fd0cc20a7498586cd0c7a1aa49018e411d1e15142678bcd1de711a48d24e8f8bfa40dc802859f0cae0ac46b384a9252d390604c85fd0cc2129414e8f1926161b3431e8433260a12942fe8661053a18f42d5803108c210044068efb01323c6498586a9240614dc802859f0cae0ac4718942d1a9138c623086df09c24152713c3f11ef5369e8028f189a7f281c50483731415229623488a4896712cc73a48a5893a17f404e9037202e18e42238443002a1aac22b85d3200912ce2598e148f071f0c452940e896712cc3c14b6f8cba27fa259ccd308ca12cc69f80011c4e12842fe827316de096c44684910a7a14ec720825b1c62369c25485ab161a359a5b7c03116de409c6ab4e318062420a713c4b30942424c29d853d1a7e17f47138e4108ca38c2720c27b04fe4e9474d906d25d138c62598d3f1d5a389c6d385ab161a39aa713c461204e394a69fd2031a7d369e806900e9a7f29f472f846517e21e4c3c3803104b644f46a54d3588ca1f02259c4b31c2933be2308ff6896700042598c4b24d2334c259800119de119412d82731a6a355481389f308d2359269accd309664394158892d1ca133be9018d70896712cc3c1c001189912ce6778cd3096649a412d8465000209cc4f993eb08d2359a259c66104b611946698037000217f42598051227a403c3c1827b1df650b415886570bae4b22259ccd319de34d469f84b31ace44043c987871e36013c2be8d7d08d2115422b85d31a4512ce6b3849d0bfa00dc2599435014a09ec7e890371a3512ce24e85fd04b611943c987950f221e1c78f88231e3612cc005847b1b4e09ec5ab8fd10dbe40dc9878d1a9b4f19842fe8ef30b5618e436f8f229a7f34fc2bf8d289a7f34a4330825b08ca00dc2fe90bb02ce432c3c9847b0f0e20f478d86df0016359c24e8b570c7209ec8334d3588ca3fdc6694d2389fa13fc7cc4cef99a6000467792031a2f4394158892d1885244e0ad8539122533be12d846519a6000490182730f82119487282b1125a3fdc7264b6d893a40dc2a18fde913716744fc47c188d227ca3ccc89b129100060008e748acb16d481841a184b24c5a000c0010106159481781a08acb1594000879908be2db49ab87c1198237246c7814d15ce389c3c8910529091f0604d940f0a7a40a408c87c096db1594000879919824fac71e4799a222383a2b2c001223615922f8c03f0b6a17c22b2c001010615945b680371a2e33bc3cc85b508be40ec0a68da89a2f33bc5b680370f32345a578caf1018d345e6778b6d0002020c6f184710f52174408d808f04a600dc2da845f0be133be5b6800119de4c944964cef810644447264b6d99de2db40004cef8002159467792191a0533be2a380590106026c2fe8ccd093a01147a8846b125e405c7758ac1099e151428491250a0613fc366948b04e20d1c9c34b6d8106338c01f85b508be09642f885d1120f11c4a1847c188e22f0c2c6808f11e20d3c29a4799a74640b22b2c7c10aca00049ab803f08be3fac40b88110f3220945b69027120e340a5b6c0831d4242ec4f4c08319c51f062fe8b6d1cd5159600087c11bad00060008e7483f73c547ba40018aca33bc88b804113d200040fd917b1a52355c69c803f1fd6096440a915b1cbd07ee2b28cef13d2000468b81fa9a3f15fc6b84d179a7235c42bf947a83f7445c68f8d23007e16d422f82590be21744689400183f6159468b941719de06ac020917b095227a488b845f26c246344108efb1d1e000495b90ff0b56136c7f7913f085634d40ca8d8e9a6b11c458e4d17895227a49b08d171c79349623884549a2f27a40fd845f1bcd07ee4f48565095207ea689c4710f5127a667789e91642344c6b349e993d23d4c73549e999de344c25280990082017c68b82a513d217f42488bcd0c821b342c24d178aca33bc68b8d130952445c72f8eb51c6a3a6c12c9215122e483a689c5fd094a02642488d131a49345e68b8df11a4b17f425280990922010402f846b1a33115456084ff25a9345e2fe84a5013212446e88d13a0de25a2677c56519de505c6d38d351c82349468c8a7d08be34fc68b8d129a33505c692845f1a7e344c7188d189a7f117c0a68ae72076389c3c885b510463e7469f4d258072347c6c08feb102e) (ReplayFast.packedGroup 6 0x6401380d301ae08b411a91df04d24ef476a86209263247400085fd0cc20a5c0f989310b82401456b91e7028a21a41b28c0506564ef492b49558afa343c8188ebe923b19840008191123a252414b863b126215a4134901292930a5c2e08221122a0c0a498d0870c7524760c88c951cbe000414b89bf10c6270c1ca837b13ae25644e248a58cc20b04452490d923a24340e5492187ea305c5bb490d8f8a1f2c407890d086e3ad248eccad207637c2452d09507ca0bea431c661058242541f282fe90074b4482484548d974bac700465789660c7c1ef8f73079512ce1e483c7067e3dca0fdc5b503f508262da88388063118c7f340019cea38540008c4d096600c44f382088a0b141422d4209896600c432b86cb041239aa365c4b3282a00c2358c27d1cb1082612d85b50412397c13e8e528caf02642528f190bfa198414e8b57286e40042e9946e8b531c2c32045a78e6e22122c2c6db06d1153e0198b04806300c470a454989b63bca071c02f160900c600084b301c600c42a4944d25f651ec63140318966038c018854980924a32101c10f1bf900c625980e3289a152400080311be650ac1018f2d1bde11942a7894884073b4c6fe858328f500c625980e3285612cc071944d00021674a268e070a9202642528f190bfa09cc018825b0b0a080c5e681791ba2058c55d4203854a2ca4252864116a2080c596924f166e39c41fe8dd08b0b395c6ee84651f3a153e0878ae280635134703803108c251e22a4c099094a3c64a2682a50bfa19848628fd116ae51bc38585d30b9a40143478049099e161422791a483ff0fe449041f598b205bc72540e383fe1524259800101c611a4772827318b609648c140e3800215240ff84b303ea02642528f19179a038c2d4865704e6153c32e8b590b6a318a0fac4b303ea2cec45241f5800215240ff8657000215240ff80e30b5212cc2d381f50a9f4bec62d827d18fa0fe417287e7105212dc2548c2a83fb21a4922836883eb17f432e859902e609cc04c84a51e3215040fe8c4b0a9e18cc37f81f52009153e8a28f9f0a9d07f62fe865d0a86455437f90050632174c0fe865506d21d3c56945a9985251f462f45a78002152413981ff16de16a20b4c0650d61038e25980650132129478c80e302d201242d34169800215240ff865701c612cc04c84a51e322f34000854904e601940ff85fd02d24bec7ec90df21ca27e432686b19a2250c22d4d2fb186a10ac2ce913f166d05a61398b6e81c712cc25285fd167212cc49b80010a9209cc0ff8099094a3c6407192fb0856167461a913f166e527c4aa8c5b02d23c6c43140e3800212cc0ff854904e616a4071865784b2316a2d4c65d0bfa268c2598099094a3c6403291550c7a1bfc802859f23ae3a5432a86570a221d3c7cc40e38cba17f404c84a51e3215041398f1b0b52437c0718f9f0a9e312a2d4c099094a3c6478d85fd0c661bfc79140e38132129478c8f1b0cba17f42a0827300ca437c7cf85a90a163a5407145a98a823e7c78d827323ae038e80286b116622afc0718b4c8403117c62a41ff8966080459d81fe8b4f11a468c41ff800212cc252854903fe169c10080490bfa026478c82730d96161436a84690caa301422a8249020e4b52100c5a703fe15242598099094a3c64100865d1fb22f3496f825b04f616a448e42018bfa169c0ff8549096602642528f1900022f3486f87db0d9a3f642a286ff099e0c6440182730156080412d89f501c627b2401c099094a3c642fe8273179a437c36685850d9701a4978844f04b6507a2d3c4b30d962cec2598099094a3c640ff80650092161436a85fd180a169c96a810712611b2e401865d000215242598099094a3c640ff82730bfa2f347ec86cb04b62c948778a0306ce27bc1c28e5e964b2cbc59246cb896612942fe81ff01323c640328bcd100619747ec8641000215241398ead0d9644c406489bd064602ac96a46cb8d962c92401c0010a92200a100c9c313a208044de480384e639020ffc1ff0966200c59dcf410c523eba59cd0371f5d200e0ff865d0a9200044018b3b006211842d48b391be647d47ef4b3ba4d2359a48ec27b1cd211949348d6b1aa624746ae4b3988c200c42da92e1256e15f42548d7c900700042a481ff04e61974259893710062c92597c6cb0c812c962ce842b04b63cb459b913f1b0a37d2401c4b3126e07fc32e803108c2200c2d592e125d628ce7038dfc900711842598099094a3c640ff865d126e16742a4842b000209cc2a180310d964b7c4a088031be628cc2da8b39165e2d441c39352946716745b88b25060e4d4a401ce0728f11b2e13d85a883ff12cc2a488a50bfa129400081ff0d9616ac1398a330d521abc31f827b1ffe096c4018e68946728cc2598099094a3c6436585ab0a9222940ff8149000240142cf8b3b0c6602d259dc4a50bfa09cc31f827b1ffe4bc412d8b131582142c282854f1cd128ce0008549096612942fe86cb04e616ac45281ff126e2cec35486af0c7e09ec7ff825b100628ca59dc4b3126e019400085490132129478c85fd0d9609cc2d588a503fe0524802859f23ae3a540fe86570caa1414289850b09fe3c24288906306320d4c3a7863f04f63ffc12d854f146737bc0b08ea88d9712cc2a488a503fe17f404c84a51e32000486f86cb03ea401435586ad04e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ba43a6445188a214ca3a6c0010bfa18e42428421031e02040819191209e1bfc42f81eb028e34440fe86d70bae377237fc12d0d570bd472f44218102040c2fe81ed03c60fb42108eff180a19643f8808100f6040c00086ab0fb608bc80989410da2051437a46ab83e618dc92d82c91e3238c47ec442195d2181c2fe800100f6040c0f183ed03da06d4827840f0a46252460a886916a5103e68885d708aa200c286835280f701ec3a6865d0236040a07bc05f0002010c7dd407b8e9a197404085fd00f60d3411e877e80f7020432e874d020617f435581d5081e108442f904900f61d3c5a6407b80021974081840f03aa25f42fe91450dfe2ddc07b807a8dff000431d85fd19521bd612889d28d57000432e874d020617f40f986ab031e07740e7809d0dea1bfc5a49005045e18dc24846f58cba45143b9876f0d4e1c9c392919121391aae000865d0e9a040c0f985fd0d561d4c0f483ed0eb61bd48b4475b8cba3f5c08147538eb62dba355c65d0e9a040c2cc8773113a1aac28a8b128e9b000433d8ad50bfa197404089710ea608f45988af5031e02743a681eb025a04bc24886370efe0d045b8ce5f16770dec69f474d847a17f432e874d23b62d32598c74f0842301413b4af5a42225c23a9c97115aa197404080010bfa1d4c2cc8af503a223343a7840f209e2e9a57ac18f013a17f400081eb025e124431b822f15d31a9c5b74ad5800219ec56a4ae1975e2e941bf8bc695ab000432e863b0bfa4514040897115aa2ba410c821b1bfe08f457a818f16e223e45704af58bfa2cc40f64ae995aa25c4000865d0ea6063c5748af503a2103c210904916de1a9c288919116263dba57ac5fd0cba07ac3b983ed0336144435f93dc95d31d4c0c78ad512e2000432e914515822b84353904f08aa00044b881f31a452b863b9876903a221a499089288ea72b5404089710cba17f40f681e5081e10845a88adb16de14443a98b1316752b6e560880295ab16644b8c65d02051aae3b787730e4e25c206dc01901b50e26000809d03e60e24356935f20264ee21c4c0010bfa07cc8c893b9028e1aac35088b328dd07d60008081047a25647a28dff04a64394983819d05620b1429b87db0d9e079c5d1827b25323ee42bd838908ba2bd456a8921165a12e441188290f221f9c7f981f5127605bc6704ad595d22b6c1b98ad487132b841c48acf165a117c232816b18410e2657a8ba907122eda57ace4b267e3952570caf5159e294c6c98daf08c62b841fc8c569b272ba422f846507f23152567cacf1cb51bd62fe86ff0dea40140fe8d929cab12e472d4e4189a6133c2974e31833a4c1c09f85410d9e39548c84133813a17f43178c0102661242700c09d03e617f411786b50c5e40142484df5a54e00a26f9c57d1a0635c48c98eb49bdf3e0c0a3886903fa377632c8365059136160a081451f0622f499d4d5387da4caa654d1e702822cc48c846c78d8e1baa637ce671ce63fdc67d4bad80ca3cdc326816892933994490894897572eb48f28baa951732a4759914d1d8d294e4d18c6f1d651fce7a2888f0fe62e52528d45d03d60fc4310c6210cb50d6e1ad85e38bd2178c5454a1f9cae287c50185e91521287e4f78a1f14a2177c5294a1f85b60de450f49ef93de07144f84a57948e2a7c1bc8a5681d34b0c074944114ad093e5ca824e8f7f280c3df8a009a3327144ea89d7038a271a688c45b0a16115a67cc64b1a2533a61f88f08942b07ac50a83f117792e565ca8cd8990b32143c888231e2635f2642c0a71a1d307e56784b910461e440538c1f19d2153c6424bff96d231225dec2f519f1237e4eb88df139d2d765ae8bbf17fe1cec5de4cf998523992633c5e913a9226e2ce889b149e0b745094c59a1ca032432692d298530bcc9614a2d949e289416c8a1286f728b41bd918e945b28b41c38a3a982f0fb49dc836503f92f3629490fa976308f45b74ba7980a2e86607865896ef18e431d848918012dc619081f10efe08ca5b7cf0513fd2d5e1bd8bae8a0b0194282943096a7291454c8a9b038a29525a8c0c91fa92d366028b3b85921962517c38706ea2e8217aca2f05ea0de41c58a2c8a67113c2994b3985e62a723bfcdff0efe09da59bc40f26f60f9484a43ed87e20fb432c4b3185e21084494877f9dda1dfa597cd011d8e40c47594b2d82d605bc67c4b2983a20c0a057ccfb1d6240ec81880ae964b3ac4571d03b19f52b5e802814095a308841814acf88ca117c62f459ba09211742cd4ac7a0a6115255fc63100fe23a436688d3804a08b227ccad1159e13e45634081810209440c788d292274bec6e08d0f12263b4a55dcdc118fa511468749f993f217a45424949957e4e64587486380020a5c431492182d605bc684491d92620c0a469c66113a50af64908b7711a62e9c1bd8bb08103000448e82bd129202024fac955177627b6687903b1d7d268e232845f18cd252614b8661063e22942b482210c750206330894901011886227853481030a5c31d87db119a020418142bd923a198400081f301a6268c2e090050c42000448e89a301a6027415e893184d2412477342bd8002198448e80d312620a5c15e495592aa340c81d8eb4857b0c0c17e841d03a2076c15e90491f7e0caa4d1c0d30cc20a5c31d87db045e0204310c2c1033e4d52040d3bd12b20202069c661052e) (ReplayFast.packedGroup 6 0x4cc09c862d0ea618ac3668941048608f478c8bd303aa04ec1be81e313123d342878b1286fb32542ce8aea827704ec5b842439cca24844e389c3070e26fa09cc05d0bfa020411e877f064204cc03d81390322063c3a6885f04863cfa0fac1f514a9090e1648eef212907d654c873f153904e637a805d0bfa0204000823d0efe0d040998139090a18dc06d9042827301742fe8081047a1dfc1a68321026601ec3a98f0913a6196464a81f5059104ce099808100f601740ea8f450ea600042fe8139031e090c09a886902621244074862f06ca0d0410f80b704ed0d96732824f972a092e50592f31435090e09c818f032204cc040807b00ba075411e8f451bfe1d4c000824325be092c0a38019004e08d41a08ba31dda3044560850b0a2607aa125c12b1cbe0bd41a0820f043e412401442438c5e090a09cc133010201ec02e81d51e8a1d4c0008607033e03a4434813904a22d9468c419f9cca24840cf89c713ae08641c589c28273075411e8f45000204e40a1848525be090e784821901d20bd473241d591f22c4c2888ac0833f3994490813f938e275c1c789be827308f46ff80010bfa04e496f81450032009c11a834117460c5479d82410d064e0a09cc23d1e8a18bc10c8f1905ea04e47848e65048623e407441338bfa0174040823d0efe0d041a7832100f63d1408a82f510d2196460a82c91242019406387ef025a274a08ace6500cf2a6c54c874514a90176040875300f6000408a836500ce0df4210813312fa07544638989064e0f7c02e824f232204fa099c00100f6019c1be8081022a0d940da85fd0266063c0ee81cf033e190496f9013093a051c43480e9172a284c12589ea86fb1a9c28a8529209e11520cfc133031e027408a862f1e3204d4040800100ce01ec1b281dd036a181c0cf92531fc2397c52b88bd1292070c1adc7490e8629620e1ca41149e0de4543419fa09e2ef4700864b14e504ce0338001010201ec08a836502664b7c11790130d4e466c1288141028a075c4348c290eb504ce0338001010201ec08a8365036a181c317813304a2067c0f48527111234646e28f18833f075c4e389d7139e0e243a38e64826704540338001010201ec1b2813303d2149c287852508a6192c0748e6512420e0a099c1150c5e027478c80810002019c03d8365033e04ec09c81330686412460041338002020403d811506ca019c0eb904f179a178a033c1150002070c033862d2161019e0e183f50002020403d811506ca06d41ad818f03a222b404e885f026609ec31780671e321a9c53786a5026a3f8472f9425128a0e14125c18f1cae294c12e92fb151504ce96f822f20261f7c0a340678102000403d811506ca070c1ad81d110be063c04e88ad07ea17f413d862f1e3204d42a18a5f06fa04cc3598067049618821bec07b0102397c0c78001022a0d940da81f31c0250947e2837d070b37cc67d8bff1d3d0df60c7814914a63214545435b83860004040807b022a0d944b8885f03ca15ec1c28251270217a411789c304f618bc78c8dc5138a0df4918835a8bd31a9c127438590061d5c2a194b5027e46443538e5f233624843df89ef0bd2290c1c28a9093df291c1c28a9e92e30004040807b022a0d941f181d9084e0cfc1a5822f038218bc78c813b0bc708bc13d824f033a103c72f8921165a5094a398df2881f27144e1837d1cbd093e128919a8387000403d8115081e063c04e84210386178c96f822f2026051c353886901d2000411786a700f6020412745e38002020403d811506ca103c0e181eb0af6217c0c7809d084205240da860704f618bc78c813524620d6c17a86a714ae22f44a480e90c96178a4a4c14914a617a44f648bd93de280a1adce5b183e392a0e1c00100f604540c7809d084202042fe812d025e1244317822f0d4e397c52b81c301d2192c1ad47f194161d1450d41c3972a070a207c00100f6045420784210ea702749c0440f8102000403d811506ca07b40f1840f0d4e1d4c96f9013233609440a288b50fe11d4e040800100f604541b28bad0c5e1d4c128809d033e3c645e987f181d21d6e4908e64881f0004040807b022a0d940f68bad03c607cc117904f0c5e1d4c128809d033e3c6420790050a2e148c35a475384f602042bd8001138e275c1c48e5b1c9651cc60f4365885632540c889c7137a2744444913f06ca10844eb838b13861a9c63344218c5a18ac9ae822e871322242fe8379071e27144df813b0c5e12421b2ce4b04ba30ca08ac07b0102040c1c4811512fa07540f08349166e262208ac389000207cc210818f013a04545a48752822b00042fe8639090a0e240818421039e063c08a811d03fa051c574919083fb07f436b8365180a0caa210c389020610840f4852716dd10861c481030bfa03e408e875a8713020403d8103000210843f8818f03a222b445e83a3071122f665d85fd0c7218ec24288bd180e0cfc59b48bda322413c0a381fd0dae0f7c5d047f188421fc43778b6e8fe31084040807b000217f431c84850fe21bd4401c14102861f7c8c847f187da109c1a58b6e8eb70fb4299c32b15b6144c5894421810201ec081800103e610840c785330e9a1d6c04e86ad12824d7c80286d12026051a3adc0010842063c299809d03e61d4e11786371e3240143508b6e8e9b17f41f6819d1ef6301445e86588a67)) (q (ReplayFast.packedGroup 6 0x16ac317c149015f2a0c4aa80ae871b016c00082a1079605d41e1838d13424e6a1c6cac100b6000415083c3094a034c2fe849d116a0e3432c4621982a0e621c6c2a107860f9c1e5838d23b60b221c6c2a10c7616ac1c68a648843315c2318e96871b0e345418a550e8e2a6a069c00100b60a8431d85fd094a122421082690c42218c49893bd2092034c06a80ff0312477c06383c907961b5c3bd462180021084131826900b60a8431d8211044616ac2fe849d094a122420b930d02920fac32c8ed5149217a48b6845d03d644bc2918c1513d90fae20b83c307d61b5c22845e985823b54824810708a91086000805b054218ec24e88a508423e7c3458451060610642ce8f4f0bc72a0c04084f9953a1ce454d4451882e4b5a210c00100b60a8409d88a50c7617042d585fd093a12940f9842108ba11441818411083229bc2ce84f9084a2b5c18d887313d913e627c8b13266614ba27cc105089a4d3a228c0011b1a016a212c18907424ee2210cac10002016c15088a5079e0f6a1f1c465109d0f6e8248ac6827317b44ff405b80023d2402d41319b3e39f435c8e6a8207193ca048bd281031b2c766405b8002020402d81310086103c08180011812000431286290cba10ac33d92e50271040e098810307273024000407380be010c01480731e310d9602f84710a6a11542668f9e822f48ac87e408d822e017c021808d08aa08440839334827b010c21288f31fa504e632e8cf906c904c6000805b0b8202040f981310cba18a4313862500f6063c128813918d23d1448a87531e32371427c8e4b1cca21e44eb89d50c9e04f209cc05b0262189431386290cba00042e083930d4e0c5410b822b25ca0c8c18f83950d2a04e21cac09b00ca4ae4849439384a2016c09886250c4e18a432e80810c0e1d4c78c8dc5057a392c73289c7137e0ff416e8d19245626f21bec88f0f62223416b889083fb2a5455b413fa456229a09cc99d027e275c4e383db13a904c6000805b0b8202040f985fd027207f409881b70322063c48a838703a204ec42f837d2771092e2808108826304e4000805b0b8207cc3a9818f200a2d2c125839302622954522837915350e4e040800100b60e4c3a9905900ca170418a831f06424b9435381f30bfa04e40c7900503220df41ca4399965e268c4f6439580ca17f40a392f103a611421c9c24b00b602043a9800103e617f42e08139031e40145a581fd057a04b4098885f182e0df21c6c9a3165d0e26518839514d10df64348b4c849700040f9805b0b82020409c818f0ea640145a581fd070a0df43b78725070215ac1254381938231821bec5990321092e000876f0e4a40548ef41fd8272000402d85c103e618d403d818e833f295489a8a9a827317f4000805b0b8202040f9819f0ea604e448a8387036e04ec0fe863100fe1bbc5a58abf00f61b341168f830e9e1d848ef80210cb2133c2698c0f12ba14ba0fec001033e016c2e08139122a397c0c6c18d072628dc1cc8a06831b270c4df839513ad04ee00c932c827302043a98001033e016c2e081f302720c54110831f027618c45a5807b1fb22564804818c8277016c09c92e5000208ac11080810ea6067c985813b06fa04fc64a81e304a207f409b8d848277016c09c8001044202040cf8380827302043a98001033e016c2e085c303e607e43038139027618c45a5807b1b8904ee1258acf070a1cd44e98c9514aa28d454d8a650d3a0cbc4e083090b32360a09cc0010102067c02d85c103e604e4318813a82732b4c00081f90c0e0e1439a813887030df41bbc38906ee0e341c08a3a86ef28241bb8a0a871327141c489be831b26740c6837d138a0e261ba89c686fb0df47254387847a0d1c3bf424b8722092c4e3838713850e16725811524560df652a8a1705ba27fa0fec09b0bfa17040f99005033a4c1c5a591e7028221a40fe8019004e0df43538915182a1dac3ad8b9515950df6116834f068e30543b5875b172a2b14732419f8002016c2e081f30c6a04ee03d86f4827329545228a350d8e2a6a099c73717f901ee04e8da680bb031ca1d8c5880b70174000804300f6020402d8133027204ec0cf424381d239945ca8a571416286c0e28a08833f017c1c283150d0e15a43538753008636241078029033e094406c92a7137e0c9c22d8b95084e192c074419f841e017c1c2856925be1a9c3a9943919f2067c3ef83e3028504e609c80008267016c02e8001008601ec0408133081e04ec121436581d20d92121c001008633e41c480010086090c7b2837c881f017c23880890a2a449a09ec73713b104ce02e8001008604ec03d805d00b61d4c3178cf91e3218b402f8001008602040998edd027a067c1c4cf650855067e074819e827b135c3898f650d06151464a813d081d016e02e805f0002016c1c28569027218ea1c2c04304da0d0c043413980be010c10c8fba80b70174000804300f602042fe805b0c7a18ec3ed82350912009c09c8191031e4e7c3a68dee827318ec3ed90430de9016e000805d008601ec040813304da04e402d813b9eca064209cc42b166e0bc202dc6f5000208341368253008617f402d81fd1eca325464989c7138a0dcc72f41338002362402ec07b026602043a981390c561b344a08f190c5a01747a2813b031e04d45b84383938e275439f89d8827701ec040805d1e8a) (q (ReplayFast.packedGroup 6 0x1c1431886fb0e161294242800103e619143fa82c11efe41242cd832b0d1e03bc28080d508aa136428b851f1f7e02840fa8081149e2a145448a7906720f5416740a18336028444e40b7816e034e5be8ac8816f1a942be893d181502860c9800105422ca412981f51d9a244c541408b893a129424284890002016c150837103e6022c32e86610c4e034c187830b0efa02dc1ce83af0202193c32583e50eaa3d3c1d28c112092166c34586c304a6083c10f84f7295200a468892a7260e2c5c09180a11cae35dc76380e318ed028612580a11352286419e8a1a814331bc10b80a11a05092e42289d68247273c53680df135d04062fe808b0cc2000402d80d3016e0e741d7865d0efa0c2c1878627094a121415081f303761b7480988470d1e0514080859d03c2101c0ec8d110496485a080c1010636466a080c3710c8a101c5a881010d4a276444289c482031efc03e888709fa2c4c164875f05ae2cd450d40b781161974069805b00020c2c18786270cc2127425282a103e607e430381010c9e192c45a83c7074a087c11e82770b36304405b92a7024605d4210859d06ad1086040842118dd12be3f88a188843160c6eb4357944a293c509835714810e964238f5f08b613fc27e832b0e521a3a080c08b0cba034c3be805b00020c2c3138661094a121415085fd0376404c42381010b3a344407485d70c9a0e948cd86a5251e49fa1d2c3a503ba074c7df83f306550406045800100b60a842fe866101a60c2c0dd865d0efa109472b81010102226a080c00100b60a8404586610cba034c3be85fd061606ec24e84a5020210841e3444196fa327a212cb3f16ba20c44438bcb05ba2efc3a18bce884307a40f6889d07d214ca080c14918520e6476689a30832208c3c889f925f624cc68740d38116189c330865d093a1294000805b054217f4878822f04a637fc11e81d501a60d1c13b8eed0b3606ec0f88b131582090445a82350a160f2401581491e6e04042108ecd25f610648fa882320b6323a210cc6f042f15f497d91f51ae1040653f8a850bb62a02069c0010116189c02d82a1045e19741e583c3116a034c080859c81a717f404586610002189c02d82a1045e19741e188b503760c841e581d5047a43c425280d3031230a49678e57181e020451641bb847a37fc13b8eed0482196a080c05b02ea022c32e866103aa1274252857b01d23b344d181ba81a7016c00082a1079605d4045865d0cc2189c11781d521e21f8479b864d28621174252849d00020a841e58149078622d40ba835501a6085c63792fb0832208c3c88101126600cc67b4419895e3b4c7fb8d0e842f000415083cb02ea39ec0ddc4b910461e4455d8dbb23563422080c7910f6e028c684898d193d034e5ae8c6f015f15f473e408b894a1214244800100b60a840f985fd0c761704057830b0442085c115808b073a0ebc0db8a11209200a40698101084a3d3c216868b088206ec0ec8d110286194c16c890313a506ee58b8a831d4239cc65c92fa8203106420b8a6f0b3a3d3c34584410a5e040489b934e81a717f460286dd211a0caa045c00100b60a8431d80af0456085c110830b0b5617f424e84a5090a122406981bb084a22d43be8421078e05240c4808b0b360fb43949088811716744fa89ed01162eea212c7250e4e477c824802901aa13549ee44218bfa016c00082a109121214252849d0c7616ac057830b0442085c11580d30376181c45a877d036a2d4a16cc9ff0d8e285a0ddcc050cb229240dd82d90ede1dac291850d07b611541f3801f11fa0f1a16cc77d182a395c59786cb113506ee0dd876f0de61daa0ddc77d182a04240a48add078e0f9c19591e71b81034e000805b054218ec56880af8002016c150863b0b5617f424e84a509120dc406980af070e08f43bf83cb07860c841a7834d0292042445a86d70ee62d1c7f1818910be15ac97882c91dce113c16c89e114d2293453389ad0376438216cc421142e295416c8a26884312741c0c42108ca0802084c76b0c4102be00084a501a6016c150863b0b8216ac2fe849d090a07cc09d80af02120fd40db8381084a105439290490b36477c35b84fd1626304426c832b0ca6136c28f8fbf0326178c592890d142e18dc4ff86c785ae289a31bd3471bc5178e51a80dd81ba26ca212c5ab0b3a10b445a83c9029210945aa90e51506194ca18845d13da2554045cae301150e062fe8109036e1294057800100b60a8409d863b090a30141c08415065618dc1ed84ff0a2e178a31bc41506564124150813b0c761da489284ff0bc713648ef86dd06c60e84226c31b13a50e062ce85e2825b02045414109894a034c057800100b60a8409d863b0bfa12141e583c303120d7c096836310be477c5a688b5021241241c084fd071b210426c438187024052084c9190ea20d4c27e851b09b102be000805b054204ec25280d30c7616ac2fe849d071a101c209841b021222d41e4814903be166c0574109a092301432a832b021207647178fbe821318dc195904907b611348598109033613e4359c9ed0d4b2b746e044f989f22a0a33dca99153a1cdc54d463788ba0f6a1c6c00100b60a8409d863b0b8212140f983c3071a18dc4e085990ede1dcc3998f6a8c6f12741c6845d00b6000415083cb02920f0c31d85ab094a22d44f68c150a460a8422e83cb0c76) (ReplayFast.packedGroup 6 0x142c5898277003a0ec4966822f0c4a2d3200ec0d500b60004150808b289602dc2ce8413080e3d24918859b03b2077c0f0857b020617f432090db0b5631a40ee801d1e122a4c2a9803d25c2034a00ec023003a03cc6888fbf1dd902de000805b049602da080c9a50e721d0c5b340b781b60354000805b0542022ca2585fd016e190437d83b11e9e085c11740b78002016c06d80d50542022ca2581f30bfa170453780b70df601fc31283b11e9e06dc1c3822d180a19543478b4d004a1a5c84984cf0a5e0d24859842c816f000402d82a10116512c06a85c114de040c05b8101025a3c6452f81b90636083a10bc3470375083e46f808083730c6c4e74101816e022c0818188816f000402d82a10116512c06a85c114de170c2d58103080e04040968f0903ba237c05b807c825b227c05b88888203035402d8413080e036c00082a10116512c2e08a6f0b8616ac2fe81490732166c0808f0900fa06ec44389550f7e0974635410191b222a206dc0d50002016c04581f30cc23f3c3dc84170b820edc03d903508990356000805b0542022ca2585fd01b6040c080857b0b3a3d24918812d0c7a19045d686df0df606e429b854509a62c4c10780d516261b7c2bd830b077a09dc4238d1108aa193422e852503c6064c10b855301a612e4411880f16fa087c60c81571845087e85691c509c2321a10bc879042d0356878822f07821154129814908ba085c10f8c6b01aa33ea10fc4b910461e444a9855b043e00f4175421f8146321c5828c22842f3a7c25c88230f22254c10f855b20d63382107c3ab074e08bc11e8dff1e9a1a520dcc5fd00020a84320849103720b22096c1010002016c150808b289648c47a481030b56077400085c100b6036c08082a10116512c7a4923103e617f410786fb00fe18940dc8f190d1e14dca3784d709a6133c0dc85ab0af604b45328523089e07d47739059116a194c1e082d902920b3a096c59d08ba1154010812d042e0f04110877d03ea194c16c8380842f0e9c45a822d118607d2107c0010b8216ac080805b0542022ca2592310b3a3d240da857b01b6040c30390db027e3c6429b820f0a8a134c10b82210efa12bc074864f0c9622d422983c708ba052417982cf05ba0b5c51042f3917a2802175cc63126633ca167ce9b20764424670421f99ba24cc62a4217878622d410f80e8827f03cc21f813e8203022c06d81030002016c150944b0bfa040472b82170c7a190438586fb01de0b242a284d3162639047a6822f108e0ef422d90350c9a1a9443c42c98bfa000415086412896124400b8025013208d435283bd1111085e02d8001042e092e023928c842f000402d82a10116040c080944b0b86294c2d586b28207000402d82a103e617f404e8f190a82150c80291df0b51040606d800100b60a84045944b0bfa040431e86410e161bec07781031e3215142698b131c823d34423845b0c96066e4cb82f3287e1d245504103802e00943c08231047a3dea080c0db0002016c150808b289617f42d585c30202040c37d86252602477c78c84d728de066c0328d5320b20dbc1e08f490c5d066e3128001054217f40cd8f7f063e4b345a6419b83ea3dec329823d05b2221c54141038116000402d82a12896436c0cd8f19020217042e185ab01b6085c081821f084a088c1088dff0729087e3be86c107860c7c36d836e842f000410f942f0002087c10b824b178202dc4aa8c6e84971b042949364842f29a453087471499040600080db00b60a84045944b042e1bec31291df26023c6426984cf08ba04048ff852c842f022c000805b0542512c0cd8f19042e087e7a481890636275c4e78747138d085e000845d0b820a8410791df09a6133c2968101023a1b02107c6d50db603a43be83c28337005c0128643105d036e000805b0542022ca2581f320823f3c3dc85ab0b8201fc03d80db0b3a45e40cd81b903bb294c359419b83e617f43308fcf0b8201ec86291df0f720a84a258f1928de135c267819b089e3b9c181419b8bfa19848ef84fd00fe0a8422a8021025a066c32c82c10bd20dbc18583c0825b0ef40ee822d118614c206dc0011e92036a091c5831465036e00081f301163f3c2e0807b00b60a84a2580db025a1a94330800102463f3a0cdc2a11ef622d446588a4825b00040458fcf0b56016c150944b20820e6406d80010cc2022c7e7805b024743148ef88c51e32135c33080010542218c48e410188ba14aa06dc0010cc2022c7e7805b0542512c050d22b0605022e000805b054217f404586fb0c6218ac38280a107623d3c1178c050cb20d1c17582768143000402d82a101161c2c318870501de18ac0508f7b10c62ec206ad05d005a35b4977883c814317f4045862b00b618c437d870b090a000415081f3180a028434780d509fa04046ff823d174643c422a851701b61362080c4852026211c1c640d58002016c150808b0e1618c438280ef0c5603540fa812c81df1df4389822e81ab016c045870b0bfa1bec00081f301421a3c3188485054203540dd822f2026211c1de84fd08aa4e4426c40d580b6022c38585fd0c561bec00081f3094a02843478c050e0a18c424e82a10c0e4b644618f4d03da052454184fd169e14bc22e84db03ea03548d6929d1d65035697d841910461e444078933238a33da050c5fd011618ac32c8c0500b6)))) (q (q (ReplayFast.packedGroup 6 0x1a9c8bb40f784a21792079cfa90365035614b8302816f397c1fc80b7178e22d439c8bc881a72e3c5bc873b171902de1fc8ae081431b5434784d3099e14c2039c51d1fc101765348a3114d62934362873b0dd5009653780a0803b1df453782bc8003034c02e805f0002010c00e84a103e617f403980b70e121c0c3879001085600949bf8427166e18943168915046902de03980d300ba017c00e80010bfa035405b865d286e06dc150813c816f01740008043003a07cc2fe864508560dc4150924112e6170408b87c3281e009491188a9114e10b43aa83df1156169c44a407381a6007403980f301ee1c0c06a80b681ef007402e80f70cba11c475740f781e6123404c80730002017460480f6824b225c454838b112503de06980f7003903ce2fe800103e60074a0b805d00e61284800849101aa128429e853b23be37dc0218be3030e4c5206ac39300b901ce069805d0002010c00e94170942151c0f985fd0c8a0dc415092410e1e512c4b985c1022e1f0ca079093214606ac44b888f114e22a443f843f0d26395c87188bb0c9e22aa02ec001003a07cc06a8001003a01cc02e80f30bfa10ac1508973024a17f4079842b2482170415089730e1e07cc3e181b9281e1a641be412591aa08f41a38eed05ed03ce25085fd0cc20a5c53e8fcf036e50dc2e0842904d206e202ec01d000207cc02e80d58cba3fbc2e0878280bb034c039801d094200040f985fd01aa017480080b7912e44fc6eb405d8002007406a81f300e6034c2fe80f31bee03dc3e1853d094218e4478812d016e019402e40b78002007403980d301aa03cca0b81f30bfa37dc07b87c30a7a23c409680b71b8a181c0d581330d4e08640c3813f17a60c9c0908e5f037644fc4ef8a3b138e04944d541bb9b02365c68c413f830e03a48cd8e651b5a1102099c001003a01cc06980d501e6505c2fe8df701ee371435540f7a82e503c44b913f1b0222fc6f58159030e2222079c00103e617043e1940f1152225c89f8deb07160e3c4498227111d0356069801d0a8e00040f985fd0c0e0dc415092410e1e17043e1940f03f203544548897027e0884449869d065e0c22069c01d094200040798fce80e7000400e85fd094207cc03987090df240043e180d30d1d01ce00e858d00e612840008fcf0bfa49047f780f71e8a02dc151941703e618e498a81db03a2217c099868309e20db47a7812d26f6196c45986a70382397ca1281bb15e5070651b89b701c229d20ddc73914720dfc52541338f8624540e0940e81ef0074250800100e63f3c099823d064e02dc151827b282e17f49208fef036a07cc3038b0d0b1a03dc34386830e1213c41b693150ade036424681c50d4e300452881cf03aa06ec227820f07de397c0e18a5706b6287a107cc2907e6395c1588c7d1236343a0eacacf14a6070c1ad8a56838b0004039801d09423f3ca0b85fd248204cc11e80f70e121a0c1b686aa837728f45268a69038a299a099c00100e602dc00e84a11f9e3fbca0b85fd0b1a04cc6ff821b041a0e543f081b303761adc0f58f7b17a64d22099c01d0b1a01cc00080b7282e17f49208367094203dc38484f10ade04b4824848d0d563004211876301fe07aa096c6bd061a1ad207bc58d000217f492081f30f86503c00b802504660c5447b88b703d502de000801d0bfa49042508fcf1fde07cc32080b72002005c0128099046208f47bd87f280e7007400081f30b8204b400e943701ee01cc00085c103e604cc7a281b9084e4dec59b87c30c4a0df4a0741b983e60cfc3e1940f002e234a099c0f3003903de00085c1003a07cc07b812d8c521e0a07bc07301ee007400081f30b821f0ca078025002e0c7c079823d203503de039801d00021704a0b81f30f86503c1b3888f112a225c1ba8e5e81e700042e084a103e617f43dc86f920021f0c8ef80d391e2008c80a4073800200742e081f30b1a060c38784a10f8615d202dc1b303d50076079800100b601cc91a801d06e219142ce808101ee034c096826b085a0f341ef83e514822a2436483590ff22204391412da46a0a842fe822f20261df4466839d075e37dc96f814506362b6207bc01d08e2000402d8073246a03cc040859d003a03dc135805f03720a840f987a908aa04cc31d812d0c9a28b472b41b980020074021840e82671c2c37d92da825b18ec3258b5c81e70e4c00e408d808601ee02f8fc880e703cc00081f3003a1704046807b00b60a84a2585fd0b3a01cc53780f704d609b410888d5085a0f7c1f281b70c4a017c02185fd08e2115427e91df0dba2ecc79c40818102048c9e58df88233359c6f881951b65040e02f847115824a12039c00100b60a84046944b01e6167400e805f008603dc11082112456040c08c80730046236c7b6888b112e229c0df87490d9637ea08cc6fb06c20f0a081c00104ca09b408140f781ee0072081c47107b503ce000801d00862f8c000805b05420234a25801d0b8203cc3608fed02360d92079c04304da43f4136830b082604641a940db97f204cc5fd408d8002007402d808d00be18c424285fd08e22b041ed845509fa477c39491d2811b0074000831f06421224238808c81ab223c44b888d027e0b7472b40d3868e4b6205bc77d03aa08ba045c18913a50076000805b054217f4045944b01aa036c05b859d03b2101c209885f0d6e) (ReplayFast.packedGroup 6 0xb401c8c5f25fe25fc63240d5852e007400081dd09421be4387870901aa18f42ff80f7083a102c0fe8ee1209203ca07bc297094218f42ff87090e1e1be400082211dc2407c47884fd01e6007c86440d5803a077437c80d50dde477c2dd858d11e23ff427e81db0a5d035600e81dd04461c3c07b8e65052e03541898b3a81ef007407b86ef03ba0004451821a84231bbc10d40f7803a0774384870f0df2128414b8001042218f42ff822104c609a407b856921e1088617d822f26b215a2108c22300020a5c09d822105f609a410842238e1e1be47d08f568443000414b813b0e1e3fec9ac8210843f2edc5f2873f17d108463878001114616345c58e5f0ad22eac5178b5683bb077474441fd845e1ab495f41dd852e000400e88a303ba0e8c20b82110fb607f43778216842300740ee8417000223a436784170dde0e8c451821703fb077c0ec81430de9077614b8001003a228c09d81f4831b15f497e83e325f6220c488413b91864e9c7bf411599fe3b14a468c6c820f11ec97e948127b103de2ec80f3a5b6116a046ca9b153a1cdc39c8a990a322a0a034cedb144e0ad46a8405d93fe295416d8a26803b007402e81812069017600e84a100ba170c7f084ed09ea408431c405d81e60174083800126ea0074046813b18123d140348b6f0942163495a8e650b56089c08a8dc501ed04562c681150aea136c0a48210827732ec00092b3094218ec985863f0b76243c3008115130e116c02f8f4500d204ea08ac56f03be15da034c58d09f1017603480f3031a041c00e8c091cca07e40008a53022a0174113821916dd017625080010c0e0bd483a805d0b1a4ad46e28367269228542ba4115894206d4303863b13fa18fc08a8242831b019c034c001024a041c00e80f300d21df4250818d0c72180472f82f506d20fa49b4823d23223d6a0c6c77d094207e430385c10d82163495a8220822b18047d09368820f007425082970c7e180431d85bb261616349d640f7948a2a6c1bf8a34816f2f945f4873717cd00767a48c09000203cc00e808d016e0a5c7a28b6f016e0a5c00e80f31e8a32ec000808d26ea16ac2e1890f04624ce43df40b78c7616ec00e80f3000202dc7a2898b0816041a05bc00101e600749ba80b719764acc16c8e571c9604240fe87df031902de00e841d0816412431d85bb0b8616ac00080f3011a4dd417e90f71a22115c22e8217044502363be8a6f0d0a170431d829700d232ec7a285d9209e077200ecc09003901ce2c2896306cd01a6046871308e21a1477087a8803b007407980f7043201a408a821f153501a60008297047a1cc40fc860711f201cc12280691a2202da07bc01d01e603dc5b7829703f20004303877d209e0cb403980b7024b1cc4395831f0d061b0205bc77d016e0492039c073202104963be8e6505ea294c02e852903d607b437f87ee816f2a0c05b888681ef007400080f30c6a188c2dd822701ee045409282f513fe08cc19285d9267108ce2c2849081ef007411385c10b8603cc0fc80010c0e1b041a8831f0e6203da118ca5304471d6c4f64221863e0d44477836703d60bd42918acf00b903de07b82230dfe07b4291805d04422a6a111c1eb0a32148c0e0805d04432b3c10fca55071628d200ec21f0c7617040798385003a1c4c1898067049d007631d80f3043e0e142e085bb0002088c033801d20ea0882111c21f0002395c16682d884431b04118832105a1087e31d85c10b76170c07980011316478418182690e260c4c0838327043e30547b882fe843f18ec2d58e6514a60e444f642119d7e3f0c68741dd88b6144422b410983be13e2079d42f054218ec2e0930b000203cc250897303062bdc4fe848f204218042ba84d10a32042416681dd0826101c0ec909d20920dbc82c83c883bb0f2c60a822102770b6472b410985424c2c25081830aea25cc2478af70c760004986851704562c0493640f3854218ec2e085bb000203cc247902103ba0b340848413080e4124108813a8213077408442119dc22c0c77341dd81e61804150863b0b82408424785bb0b86000420b91e103ba041c228915904560c2c87b82d32092116c26a8f8281e70004150863b043e08cc20382cd082641249ba863f091217042dd930b0276084477082231dce116c22b8d1109aa144c34786dd07420d8c07981e4827700049ba82a10c761704537930b05b2395c27c81d903be2a4c481814102861f7c09d4233843e0426150863b0b8216ec2e1800102120c9418f85d90d820b341198d13047908ce2d582311fb645cc1e18149045601ec033839882130a8431d85c10b76170c2d580010e620b341188ee10e2608841e581491a260422118c2d91cae305444386c115060c84286852320e1087e150863b0b82170c20b91e1043e077620b863b0b560c7c360823105f648dc1f583c3182a0d7c0ee4231863e0c9c20b83e71ee20f1c60a817503b9087e150863f091218ec2e085bb0b8616ac9858001020e087c8ac4107842209a477093bd0446041c608421f8e620b4c87b832100d2115c3608c1108ba305427e86b323f21a3a10dc58d042f2a0c54c873d1539083e22f85f083e70a247c041d5a21e3812091c735024507160af8de8838716545cf41bb894213ea0dcc03f22a506ce3038720827f1cd442b413d812a207a099c57b103104b61948858822f)) (q (ReplayFast.packedGroup 6 0x94c2d584db1b92404c3ed9015203d01a673a81dd011a05640a78e5f02c201a20aec033044d01a60ac800103ba02340a78e5f02ba160c1fd82231cbe343401c816501461e543e481cd0216043c63d84710106017c825806882bb33cc75e81650401056604681dd004a00046568e051be2053c72f816b0435053e14d8176811b0774012800102b2023472f815d1d0e088c0b2814f1939088e669822180720e5a0aec3fb0b0633cc75e8be1072e36c4016882b18c61f2c0418119262102360ee84a10e1e0a6c97b925d011a05240ae8766811b00040ee802502b2088411184a70b060234669422788c24ada111d25d0b564544686422199e63af46d9814d040300d41cb4159995a38146f88d81094e08042bd82111cbe056410dd06b0f22085e41192aa84231284387829b25ee4c2c88c42018072023415b92dc83fb05e48e641e18a72367a0efcdbf18f6520c6bd41dd804a1cd40ddc59d01022a0a0bdc0251bad05de250870f249a05f44b9863b02bb37b4357902081ef10f405a806501ed0456a51872b0daa1242083c4a10072459c835827b029218ec985923a81ef05ec06ec08321ca217c57882bb233e0c8c13a8302815f000466b4097a69a061415290bf0ecd023614d8039096e4b744118149101e497491c876680bb1e4483540259cea0094a4380250002023404b805d1cbe0fe439a82d514aa32ec891405d80ba023404b8e5f015e338c6d48181230102be02e808d216e334a04bd42b19a502360128001011a397c04b83f9050639ac07b9166812f397c7358e87012e31340418e52812f118486788231b3e1e440ac8932811b0174012873500021c3c0c18e6b1d0e129c04b8c4d020e0234950409780721c3c230811521fd017673a802500ba24dc6698e7d000215f45768e8680bb39d40128001015e017472f82d502621174424405d9cfa000401280af1cbe0374735805d094e15f46cf809702ba14e466984a51ca60a743ba405d9d4e020c02e40dd9cbe027c12880dd07f20a0c05380f78f2e1f9c99282e081bb397c07b8e871cfa129c01c80dc81ef027c1288e5f1d363ad404186e501ed02bea158cd3000205dc0b980af094e00e40c6cb7d25b905de3fe891123ba3ad20b9c0011d0d04ee2388848820f1cc492481a3157900fe23088ae804b39d4012873500020074083813b1c5a50ac72f803f1ca60fe40b98d671a7230ac13e846104ae0b9448b90ce82e705cc3d28c4c82e738d4631827d161100fe75e8ea71c8a35ec63d803f08c2499a09dcd4b02e600040128735003a041c09d82b5059a289a0b9c0251ca504ee75e8ea71c8a3b446bd857d095212dc412912d0f0e31ec23090a6820f1cd400e810719e6045e8c38c88820f009439a801d020e000408b8e531a96129c00082b51c2a09fc8168bb90f2e1f9c41b82e11cbe1d1c38782cd1739045e75e8e4528fa35ea08ac1bb09b62bda083c735003a009400080ef094e38540838d57191204266b8857d1771041e7298cd3236e39f2077cea71c8a343476891b71af5009673a8025206605cc88b9209216e39ac72f8c4d08c204c202ecc7b1da236fc23086b8804b017467d805d0002009439a801d020e33cc01f93d909421cd464480ef08be16d49348feb184a20544088779104a12c42388f8f17d2094c39e85f2820f017439a801d1981017608a802500ba042472d8117051205dc08385b50512117409d8f8e82ef04246a38109022a045c8038c488277094c092c30717e23bc400241178e6a00740848e10822b399c084c02500ba1cd400e8e6b1cbe3854144845f020f05ac9b140efa9461cac451945280bb1284387818305364c2c4334025804a017467d402580ba1cd400e8e3b1d863ac42da80251cb60a241ff405d8e6a0074000805d1a1a33cc06ad2cb1981017639a801d0002009472f80d5094e017401c8e7d01bb15f49f3405d92223ad471a816d00b9035675e80699c8a415c6bd40258e6a009202ec03725b9009600080251146105c0fa841705360094000813a804b0174012800126ea19ec24e8a6f181a16fc8cb405d80ce0004092819e804b0004012806726ea19ea012c01d004a0004092819f15362a741a584070e723aac1968a82804b0094000827300ba019c9ba81090f7e274ca4f8a9b011a1554538405d84e60004092805d033e2a6c04689ff14e20ecca4f855513a5017631d86a314de067a012c0010536105c31d90d30e5630543518024803b3d24604801c80b72fe42f08bf6803b0074034870f01aa000416688a301ba18cc02d8e571cca045402e83bb047a25648bb405b8002228c108870f094207d44618f7f0efa4644191831f06a216340bb805a81bb1c3c06e8b95142d0376384870f01ba03bc0fa88cd1e8a08ba06ec70f044608440fa88c30efa0b6459d8e4a80d30354000801d01ba0a8431982cd114601a408381158dde3d145b7410783ea1a84461871500ba1b4408b8e4a81bb03747f08fc71805037606a8001003a228c06e85ab020e01a40fa8217119a08bc8788bb11bfe0d1c7768d1080d30b3403441078d4203ba06ec2cd1146045408386ef119a01a410b81df03c228d406e89d2822b0b3451387771c3a0452083c2cd020e01a60348e56820f0b3445181f511863dfc51389ff031a0b6408e8777020e26cc01e92b700da080207bc57d01ee20f423d90ae81ef) (q (ReplayFast.packedGroup 6 0x1dcc3b786bb0d7e3f6c16d8849059a05240538777144d029e83587930f22204441192ab1da2117c7f34057800e39d408d8599000206d4175854709421c0c97a92b5054e16ac17984db09d213c4810863f04f6098464b80a70f2e1e3c3c887e71df6208c75e91d5164236cc2c382b51e2242140cb884305c20cd402b83d306390bce38184a108e215bc29a848d0a761aec3d4859f20310bae0038e75000204ec238805f0236001c00082eb1d7a0bcc6b38e5f056a0a0c49691ef1c6a094c57d42f382da05ac75442eb80020bcc25382ea85e74fac76842a788e243946ca94311e6a0a9a175d4291cbd0b6e1e283c705420c5a16cc46514c10b5e02f8d2485a721c44b742d190be402448442cf851a506a100d161224a0802164c4611e6108e611c9166830b061430c42b788ba1744a1840dd907e037213cc287212d09b60a68be11b55099601985e684c71c6c54d424f885e16bc22f8bda849716bc4fd4245850a3fc202dc05b17ad090e12b91ca846b4e242258b84846740b43cb87d312020a1c12c892d0b623fc41728619167a17ba111c4cd224d080e37b8c608403164c3838ea2838f1a1c2e4417780ca1c04a1891250a0614242cf81771ed1056624f8f5112d23d047959499043a3c2a09cc02d1f8102560878b62800f394c73a8007012a056475d813918f1056604a8007038e39ac62690911a9502fe5668ee4812b39d4003846914ca11946264007800e44b474280951cea05646694095800e44b40038e85008a0804101807b04da334c022807b04a6017c7a98477017e3a2473e8e870b32088c22a8bc30d6e397c27e84070129088e0b889da840709e46a54201808a09e408d84771a9601ec15581b3119e2dac15a8e151d123a1c2d8859915822f0c5c88b411fea3da204ac6f70129001e0038e8482731b9c0198b051af1001e0038e750272375c1008223008e39ac10184a3016609ec7498c4c840739ac22f85af25da2382100c1391cea080473541b78b6205ee2d78e34827339d4003817b027206dc61a41399cea001c0bd849f0406088c9068e5f07ee2954215899313ca04e40de899f136504e624f8223241a397c1fb8a551e822a0c23487651dca299454c8cdb0271088e139822313fd080e73a800702f6012411882330afe11a42d291a50e0231c4101850908ca2ab2119c49f013211a40328ee5234a1c0489285bd0b8a140c2848fc517ae05dc2328c7c846311a4113cee5234a50c42cf8f9684473ab412c8c3e82f7375c7a992ed02f5077e7e6822082f7017c8e384771dca127c04c817b03be0a1472f915f08aa088602f8509254e3b9ca4541df80be11dc77291c709b611542848b87043a522a0bdc4771dca16ac24f944917863a1c42682811c29001e7428e75000e077c1108cf302f651d46124221850e2ad463191f312364c946b341df800e39d40ef8cf30403117c2388a6483bf39d40038159956a39aa07bc5af2715001e73a800701ee077c0ac846914ca119461590e918f50566143846921ca50c40ac8f35186a31ec58684a7250231c2083c46921ca2c3479a943081ef39d400381df050e041c50b80f708d229942328c2b09524a046388b0d1c52336c61d8c3e83bf30940dbc46924e9041e73a8007050e285c083815908d20aac78a8e2918e10566143825d08ca246c830900e820f39d40038287142e0324541810718fa345c234806510be30fc380943b0a06012c968850d0a1e0ab42248415043a4e5a083c79910e903de69491f31869001e73a8f53036e001c795825319a60a1c08380bf1c0a056476840079ea6080407b8cd31ea60a1c003857b010208842fb82231bfa077c47d85ab02be48720efceeb09fe1424283948b02be00d40ef4223800e15fc6eb41dfa66a249c36f9328800f3d4c00392fd006a2ed2003c2870126077c25b8bb52502208c0038e050f22238c2a6913283bf11ec23e84a703be381447d81670b562072100c20104422c540a742219c0a15fc768420184020a045dc8d0d0b622132100c47d213e4f620dbc0451ea6017c23b8ac108aa13f47858fb327ca2f8c28a850915063d4447d8081090e3ddc39281b70ee1077e26d912a83bb0a1c12c90cc838f1b9c73541858faa00120bdccf30dce32220bbc6cd0a061da436980a109210566143810709524a020a7d3db1a05041e6b88d7b1a523224253928081ef39146e48e3d1982129c94140dd8bee0ad425586f1017e177c323409780720a1c6d191ba812b11ac63040139cea1cd40128069002602540bd809724a102560bd80250e6a16742c18a8280d339d40bd80011d0e01a472f8e6b19a602360b2822080d300040bd8e8703ba1c3c7358db110461e44407810719a5004e01281dd094201a414e80131bf2025c72f83fb218e37e472f8161222e31ac0878db5011a071c6fc8193032a217c6b7408d8f8a01e44b2843d1c75004e03481dd053a12840128001002602348638583222e128439a80951cbe0fec0b080dd0b0636c441587cb039a072c0c9810f185e065442f8c2a81bb0a7488b81df087a41cc00a80dc812b0a7438792f724ba48840c284b30cae4ffa046c0130b0601a40ee911718c6025c0878e5f07f605840e687c9104e11947ce401380d2077414e91170942009439a80011c0a37c461a84a70862025c019846101ee34a404a805123ea057425a913b0026) (ReplayFast.packedGroup 6 0x16ac08f890104c320a44fb41bb9e823f9414a81ba84ab32540c889d6849311a493d420f894e34cc8ec941a838f38548088e84837b083c66941bba4d2385a0ccc10f04c20152078d021206d01e65bd807880bb50c4032809b093e012494d91a50162092402e885e80f339ac03c8d4a81a3096c721407980f203440da802d00a212a4232947721ba208c4108ac323ea1e4477d8255288a02f41ee80f1033101e603c8cd2821b49a465a40d180f203440dd802f08ca2b0c0878ca281a301e406840e588ca2722068cd21037a320203cc0791fca3d048da829501ca151c0688e8a81cb3d0414a827b009247ac8da8fe501ca04340c2d2691c3104362a380d081cb34bc2d8825b1a861ba4183818481a3127c04c84691dca46940e386af05a63e5a03cc10d00f212b417e83131c0901e608680e510ee38140688157005e21dc254853908ca49a486e91f5096a0ac4129882312a601e43db898d08d2469426d855901d615746e48e0706fe19943058dea85fb15fca0c882312a6152499140e59a52043c2bf80d102ae00bc29c941910462094415895300f21edc3c387cb27e2156c072898d0cfe0734515880507ad043608682fd061e381425683138002380a187c02f0afe4fb2184cd2b000234b217ecd7b047712b40008d78821b043417e8d80821b0c246908051095200bc23290dd096a2b0c8fa823b1042043477d80bd07ba0662184c67d1cbe15fca0c882312a6238c4a642fd82c6043c23294191046209403c878708d24ff483b42f78e020bce03284ff15e1098613089f685c327dc0878261904a1e1c33f405582c6015212fc2531c7108e61458f7c846712b40008e6c841f05b40dc4055821e15fc4fb84651046209441580790f0e1f2c83b903900ee3c0c0e684e300120154029825f07a63c1c6dc41bda17a1e447c841bb8952504488041b9956624ca0a8c6db092104ee068803d0a72054441c8f751cee06f47ae411781da06ea088c71b14b10426a2782b510aa1fa44c840dd8dd216dc84780dd102a120498e40dda21a423a02ecfb5005100767f4801d01ba0074a13805c80b70a3411c401d80b6393400e805b021238b46714109a25a042402d801d08be044400089e319e23382088c10900b600748968c8305b6339200ec01d00bb016c726401d98120072012c86b2106129c6ad401d803a03b402d8109004a0174725916109b600e404f845f228243fc3ac84a90002466202ec05d0072117c435881b233200046ac405d8512382a012c05b0212017401c809f004a117c8cc886b1fee0c1202ec05d08be00040884025803a0094076405d9c9600e422f919910d64524710882302e20172088ce4b007233b44358ab91a622a5c6aa41099c9e016e604805b1c5a0424666810902224394158892d1c1d04460848d45021206d408881171cde51a47074117800239b4707902d28661e5c22e82328223399c084c05b1c5a04240888117199d044673a94131c29042637380dd800204ea060c28704c1016e89680c1003a439402d86750c9a241a02dc00100b5030673580dd1a0639d406e801d01da1cd40848d4927ee010c254806b023611c403d8253059a044422f90e7231a2aac06082831052100c74c410981ba39d40008109181212a458590e681bb39d40dc80dd0002278c81f40dd837239d406e8c8b04c64d1206ec4a9207d029614380dd014906e69f58e7482b33bf48424109841e35ca077c5b7037103b633c80010ced016e08d801d08e24b9c87287012862023c87a90f909fa19dc35f86850b320d72012c05f08e2115427f8ac11252166427e84571786046c37b876d0d7e09c4047401d804a3d4c01280ed2222056402d801d01de000402b888719c6477475040ef9d3e016e0128f5305c20094076849d12d216fc000801d0e6a11ac9a58fed22220564022807b00ae03bc1298713254a25ac281805b05e60ad40848d3880b7340c2be805a85e73ccc90d8e3c85c3009407681591fda44441708d6e804b03b4012801c85d70a0c01a816b24590b860008e3b19f651a476540ed9fd203b2131c4a91911093e4a1824e81db44b4076424f8e6a04fc13140ed849e3a941278e9b1cea509c12780ed19060b6e254934481db39d49df80ec849f30241278ebb049e39d4a1382db198651f464542db9cea093ca138d791d22464a119c7e70ef21ea42e88232849f39ac73a84711812093a11cc5b704710a9e5d183c482230ad474040e78a7203447d6898d0aba039c0758adf06621fec3d98110841f2ad46b2420188aa47f46fa419782ea07a204bc5af012d037606e8796803b44b400e40a7a56a2df202bc4a9264d0076003801d000211dc08d894729164a943d4401d80ae11c408d8007014e33dc680801d1b2a50c40478cc70ba2094c107401d9a02323c00e947d198d029e23880071cae00047668849000200740538ec11ad651a471b40a7814e129c9b08e46814f35fca3e8e4880af001c02b8e750236166405392f505e6136c679800127b216ac22f8437102220948c640a79cea000467993d9207e340a02bc0070236166402b80a709421c0c97a85ab05e6136c27484f1204218fc13d82611d35029e73a85990002029c20d87050ee61dbc35d86bf1fb60b6c0a48e9b04363a9a053ce9b1c9639d4750817109c21a7a02bc0071cea1664238805f0002015c20d87050402))))) (q (q (q (ReplayFast.packedGroup 6 0x312c23485a509de2c342c68ac11c52005422a845709fe174c79e913720ca047485991131daa102c3b683010c9605360cd8c7c821b024402a8c4b021a11a42d28b0d002e2bfc0de8c4e821b024402a8c4b183604346284129806a12a496e8b7502be0a34618410d962a4f3461b40cf895a000473f40798092127c234824900f23b92048c09100aa39ac02485a51cf902c60ca87a111d502460589203019e02c402a80911a8a079c1198d451cd211941ec858d095222c420b92008123033c0588055029a13bc24d84ad025200042348b0d0b4a38a42d5801508ae174c83280911af24ebc49d879712024344a0d4091895a00040be810d09ce0244948815f248606546de410d88ca31d4086417d94c60f620a6c1291a9207946ea4129829a255c2c684ad000211a458685a5158238a45a08015002e115c22a85d31e7a13fc8328f6910c2307408e90b32226076c2458537039e3b5493e876d05f2192c13d819b07e60d541ec8128829b352425680011cfe00b41ec827b051e105c0d8410d80a212b40008a7b09ce403a067c0b100aa33349018cd10b4a012c0868c8881630154058817d199a39a47378261019e06e41088df1029a36cc9ea93a928da49320a6c02d029a0e5c75f42118cd6162c10841b98942129c016809b1ba206e429f93c3092217fc300902111e21c2457b87ed029215ec96e41b984da06e2067c4ad1ba2033c75d4261a612521c2c6811d1272325c0dc417d816233340be8d4503cf37440f2c46503cd05f60588e6f00aa02c47348ccd0b1a05f40f289f710461e444998b7d02d64ea46ae41e58b1a2acc499814908ca0144253802d219e2b0c410810b1df641340f2417d88ca351486788211df600b4253908304f612b48fa8253285a0ac40be841724020bec2c9867082fb129c3eb9082816305f402a80b084bf0ca499b41f388f61fdc6df41bd8b7e525a058c10701610666380845d0f9e2732058c1f3016239fc24e8065013612b423494310e0213fc27e8199202e06f45b680f10baa110ca0291250a060c7c107808105b1083e3359402816302c473f41f39d0212b40678dd519a207cc02580650136521c13041f3a1ca0ac40f987970f2220fc4119395056e433a0f9d0d71c25079e2b6914882fb01540be8e7d00ae334c2348b0d1c5206140f382cf1a79079e2d593af0d3506162348e29030a2c342d584691c5217dc53190a08363119486e825f23e906362d28469161a163457f831682fb015c0f981e71cfe126c10784ef0b4a11a45868019002a2bfc66a817d031a15ec0d8814912cd06c6a2c857082fb14fc0be9291028242d41f481b1020a1bf42cf8458841f079c73f85a508d22c3418a8bd483cf015c24e81e70e1e13bc2d28469161a3f840158aff0b7e16e418b830f0af6162c2b1814925ba1194532861b041e4dd41d086dd20d9083e387829b05c2083c45a83c2841f29345348a6b0e76343a0f3c05719a200b423284b51046208441287911df61e1c49981491a920144a16913d158602f415882530216064c0f3856d1ba9079e234829b093a105c10782fb03ce189422184470a06005422a420f882e11a4808829b261a083c170d2371ee64d6417c420f88d212742218fc70c8107ce0f98e7f19aa015c2d2804b0122506a0f9c057061a00b40f984ef0b4a11a45868fe115fe0c5c2bd92dd28360bf4719816b041d07ce186805708d2404401682e108ca12d4841882303e6416a186c49d19a20c3427785a508d22c347f08aff0b7e16e418c83170b1a061c1878f570c4a3cbc72f43178b7216fc277849d21b241b2187c7c30aed0c36668849d0a7e0c5c27785a508d22c347f090a5003216fc18c830d061e158418e862924e90c762328a0d0712332a187c30f15050c5e4ab8cd0831b00b40c64315802a5164386430f8c4a1fb2186d14319590bf601684a925ba05ac17e42e19abe49a471542d39eee473a130c469040106ee342894a833312743008fc72451015602a8e52831f382c9348d4080ab015462640b18376226203ccf770b8a3f3202ec1951f250156735807900aa02c4234805c81cb217c032809b031d02c6735807900aa02c40cc84ad019e03946eb419981ca19142a38199063606f468582610afe380a130c02d094e4b720a8c6d902a106f6234870109fe50c404d81bd10bd066607284690e0213f42a381990afa15fc3658e0301e24d420cccaed01ca11a438084fd06e2026c25393db04c206646574261893a0a6c078844309b63f1c25b90170c82208c29b855681cb11a4a1885d10c8a151c87282b10376039442f8193290e36f49038d0a83774394a43809b21ee19440dd418f831e2bc2128c3c1068607b2072d395107e0982058c547016232540c880e4837b06b419285d90b4606ee438901681cb11a407240f1893a16fc078418f8652041422d85d90b464be2039c3690db201ca058c0650136151c9849487260610741b38251031e397c4e389c506460ddc1b98379138643044eb830d18020a5c9bb871880ab06f40dd80b106e20cec69482d303f20152058c1bd03760b8405884a708d23b942d58d210afe483c411895311c621f2170c0b105c211a48088d4c85c334a4169c2e11a7102c6024849f236a3d047f2827b016205246a68d150a7211a465586e91cbd06ee0de82d303750bf69348e0c85a73d0413d84691dca) (ReplayFast.packedGroup 6 0x2346738de503aa0592046c4ad00024dc486790ff1046338c6f184db0f222b9c0468da9249a392a094d07d15e1029e01f84ad00024dc4049805508660554673858d014e01a60348e56814f128438180a70251055601f84ad00024dc404980550066118486790ff02ba208c67184db0b561e448b3906b231209ec0a492891c9504a6230915c812700fc728803f00aa00cc2198093012203d68e88ea4812700fc02a84ad00024dc404940d1807e3d240c74091895a12a47a140698cee01a201fc055012203d4068803e81ab19ac38193f50b1618fc985856f0b4242a2068d1150946026c901806521ca217ca1d905f0576034414e90b7016a06b40828edf121e19449eb849081a303540da90e50576445482f80652876217c90181ad01f6041476f890f01a23b5c2d7810f1361034688a84a3087a0194a1d885f20be03540da81ad06460c440828edf06ce439415d809b0332398432882750922034417482e722ed034673084a3016a159c068894481ab439415d911520be0194a1d885f2406128c21e803308c212b406a8129035a467c1918dd904ea16bc33883031bb609ec9984129830245fc859858d05ce07b206ad0e50576445482f9203094610f40198461086604a46e382f31bb20354200412983020b4206ac815107e27346ed403f81ea024402a815501aa12b40008cd3007e04a47434165a32a208c3c8815f20d504a62308129011a36c472f882305364fe2094c03308c2085c3c8880f20d610e4200814902ca136c2d593731cc900fe25680010cd600fc2538e86823b0afc87640d5895a000406a8dd708c2521c984885f083a04742c6819303da052483587911046086c0f984b4807f1c0c23085790af646545af803e81ab12b4000846102524f64019815d21fe136c65685ab095a0004250809b022a4c242c6841d2726035414b8269045e1a9c0cd8cd881ab03542da8cc4825312b409484ad000232c496588f5194104a6032800126124c0c094415580aa3a142af8cd281eb352c0b8809100aa03d40aa810f035d055685b8dd681eb05c4048805502aa03d414a9475039d03d623084a901ea011c90f906926de36f207ac4610066043c9e2906921721e142bd880f0872136c1b58dbd01ea363a0aac171012201540ed8295030a0a5414c803308c206040d990250b1a10e426d85730dbe07947218e61060e43040aa8da083cb0a5478e8e1483b701540488171095200cc8bf91d11c050616a3a90231b9505c6048805508c2334c9dd8171030a12b4000805708c234a46bd92ab10461cb43c8827b20d647040b2818d8e1e397a0c2c1e51bad05c625684612776000402b84a1006612d487f882309b61e44835858d21862df2077c25b05160c1c07741319cfe03de0008e8081cb25e46df409181ee480c098809101ee01540c28171031a0a7425280b510be439415d80652876026407281a5025e12442d185052862116c288850b041e381c2708a6c831b05c42308de71c05061607b930900ca4c0c0488055026205c423081851dae04a4894818c830b024402a8131029a05c68b881711d0104c607b920300aa04c40c28461281a06f66f38e0483731ebc6ed41b180ca217c578810519ea3ea2098c09101ee01542308937030a04c44a1841703621f8c6df41b1886206c2098c055012203dc49b8461086604c472f41b1a08e4ab46c7418580664bf48e840f7830a06c411d81b103720614048805503b6118407b8fb7128606f207bc4ad000200cc23084331a7610044088825270a03dc3328d7c83b71ebc69441b1837206c402a41cfa046390a0dcc18500aa3524256800128ea3b3a07ac4a908c216dc78e80f5101a204477d882518a506ce254803308c220444078825250e0b220c2c18500aa06cc0dc41bd9cbe1ae468d41b9829a353a0d9c055030a06c623092c51fcd061602a8091030a39fc7a481b11aea4b2c69b41b1a046384a0c2d36f0952129c6ba4091895a0154048818508c200049dd41858122480c256809100020154685826326dd024602a8185012106367b18eda830b33bc73e417d90461e444854171a596384a048c05519a202442308de71945024602a809108c205c4a43885f03264df20b8c05519a20536253809282530c8419185990d7e083a048c055012204a46778e808253024402a8d0713c6024e2308cf08123129c0488055006611842188cd301264aac96592af0b5a16cc411872d21fe1e44835812902e213742a584830bf60a4434087d88253118495588230f2241ac253803321fe352406f81ae821b4b2c63f409180aa157c9ad40558122310c02a80911c9901560948054820f181c11840558122015408393cd095a000408684651c4a09cc3ac82ab04b611a4593410da79a33240d9893b0f2e2404a0d847d1f0a184a083c055020e0434094d41500a904360488055021a35049e684ad000204a4232802d0952484a094d269196d043602a8091021a4f34698827308ca096c3e0410d80aa4f3402a8091025204340a6818d03ca37320a6d2691c4904a60488b2304e634d2086c18519c5015602a8e5101230244623809100aa043402485a5189504360488055021a480c625817d183630ac9e684ad000231e4256800108d216945868015002e2d0422a845709fe174c79e9065025215ec7b4886102420d2418f876d17a605320bec4ad0002)) (q (ReplayFast.packedGroup 6 0x352c01f80490b4a0244032849f009201a404c8007126e44c47a0832308d2092477280d90141001e0488065009201a404c800708d201e4772870103164a9c47f80a1842a00a2003c091093e0194034809922be11a40038ee50e024a9c7734007893e457c14f806500920264049801300aa0b5430384ad08d2092477291a523ae1c04a1882d30b8a449427f85030a124a9c366896f0142416436d83c316b6032c87c80d1000d0246083809280d312b404986070026015416a8675012201a405780bf094e036c91087771d6e097416f40db8126004c02a82d50c0e09cc12e842f16b2036c69d40bf817e02bea0a809080d3024425680930c0e004c02a82d50cea02bc07a8069244202fc23290cf105237c472f87e7230902be009805501260b5430384ad01c9024607b80af012202fa06dc2b521b902fe0098e6e815f03dc25680930c0e004c02a82d50cea11a4003805701ea036c65380af04ba119405f82851cb902be2be80af1cbd03de25680930c0e004c02a82d501ca00fa034c069000d03d625680930c0e004c02a82d50cea0092072c0650cea0264024849f08d211142238007044e1c04a18912509e6140c0bb8f35121e080408a80cb064224dc8af92331671036e02b91a509b63b942d5801300aa024c7a08f8b04f6052406d811f109a212c77d8f891a3e34a206dc0931da238142bf926e81a3048c06d40af8126004c02a84b71046254c4718234815701b44d340938126313201cc25d0071024e742801300aa0b5401f846920220974139941e8123004c02a89f710423bec7c48d4480d3011c49f824e807f004c7354039805e1e6a012c2d504ba4072009c01305b60092009c0130071009601284ad007e0b54009914a807f004c01f80690026024462840138066004c5828025095a004c16a86e71a9502466268013004a12b43d2940d05aa4952046cae7032a056201ccc4f004b12b4000802518a200e40128f49259630da01cc4ad00020094628809301220234387845f0072433c5af93a0814f0fe417540918122024e0128c1a8123117c0128090811b117c046802518360b5401c8c452741009605580d113ce0344012809300261184256800100ae029c7a484b5105220943f387871c3205348538128814f12b4000802500ae034404980ab002600cc2308181206a12d487f8823104a1f343c38e19029a02ba012c0930156004c23084ad00020094068942b2442442c40b878d1c0a46bc722402581a23d2406880930156004c23080251cbe0b542568001014e075470c84b910521f9c12b827d242a07fc70440a7926e06048bf894f22461fbc1908cbb06220bd43168f2e804b024c25680011cc612b400982d501560344032809308c200040128e051c8a095c13e830704164852012c1810049024e0538f490126004c3d280dfa59634ba057c257287a01dc00580e10409029e04980130f4a02ba049c4610066129c87f84db02ba16ac0558093014e1c7c66940a7802602ac0688f4908c2433c053827b22fe20943c384611c2a095c13e8077021e373a068c09319a5029e253806508c2029c79b40ab8126004c06880ab01ea0394946804701be12b400080f704ae09946a740f581a203d2057c093190102ae06880ab002612b400080f5026212b40008013029a024c0578f4901ed053612b827d04ca358a07bc4611a7a2c1c7f340f5802600cc23084a70f4a43fc2708d4881a312b406880f701a203d42568001029a50ac0dc414d895a0004068809319ad034607a801308c2433c4128787029a0344a15815481eb03d4055801302ca3d2425680011cc612b4000827d1c31059604980ae81eb02ac0098461095a000486788250f0e053406880f502ab51946ea40f5894a09ec16a8f49126e217c05a91230fde0744190831106f63972068c14d01263342055c0ab01a203d2098c54f1ae904a625680010c0e358c18482431a7903d6256800101ea12a46a740f581ea118425a88250f0e004c25680011e9204a48538e18825300046a740f58126004c072c033095a00045828c8c81a3004c3d280ab012603449658f491a5d03463d28c80815712b400080ab1d0203440558461095a00040de40d18156024c23084ad0002037c06880af895a02ba06fc4ad01ed034649b885f03260392055c4610026129c87280a784ba0ac49a04093895a00047438093002600cc23090cf2742208c13d8283031a4702049c0930c0e12b467781308127118400990cf10461e4449988250f0e00cc25390ff01be362a048cff7189502360098c4c80d3480c613403f8026310a012c0010e06164c2b9943b1e6e0b2c126850480270154219803f0026024401980f48027004c0688024802701a402a803f095a00042198e570cee004a034c025007e12b400093710126128402a803308c21c0c87f84db263e00fc256800126e201542308025096a208c407933d00d240d4711406980aa00fc256800126e2024c012806902ba16ac230803321fe136c3818099214a122c96f8df7015606c2034c0930e06009401f84ad00024dc402a803308c206042c980a6804b00fc256800126e2024c02a8433011a338c0348703095a00040198461096a2d7c01240a7a76a15ca046c03f095a00049b8809300aa00cc23080a7011a4ed42c5870321ca019425080010fda04a2046c4ad00024dc401984611cae) (q (ReplayFast.packedGroup 6 0x375c5f5879712020a1c6cf8195105a1204792418f80f6063c626419989322e020c7d1b119a5060603d92bb188e063c0c0807b2576061463c418f80f64aec0c6c66708da470c62541858b5e40c20c0c1812576472460d4181951e034206dc6e30dd2036a0aac09d02aa2d2a0bec6e10c2105de84d849082e717f4000810717b105c6143801282cb027495e415d87fa1b8441a41598f4e36a20abc47b105905562a0854323be1f6a0a7cf771921053684c879d215504ee141920a826305fc14c92c6814b029474d40e782ae039a012c06b004904b62098250806f00dc49140dd85160372094c48b28dd048e190812c81eb03d486d411f95de000208bc0f5212504567808000821b197c0004107893a40da081c28701bd028e5be80a281fb4fbc75d40f79256420207ac497000103be0198463197d03b60ca8c9c800f001c97740e5800e396a071c00719f9037e0038ec881b7001c76340d9800e377a06ac0071b3503460038c48817f001c72740bd800e39ca057c0071ccd01ee0038e7480ef001c6a34057800e39e202ac0071c2101160038cde807b118c0774013999e001e00384ad02e601da003c03d000e12b40098083003a015c955817d1bad00f601e80072236004e0098d4a807b001c256805505aa007401e804501b2328a02ac00700aa446c003807700aa445c0098d4080ab001c4f4803d008a129c0098007190e320c22f8055008609ac03d814f22d501560578044807b001c997804500aa00f400980de80ab004c6404045800e015488d8044815f004c086405580aa004e25680770002004c743403d800e017c23880770546026402184ad0002487c100401380ae117c01e82b5002602e425680770002001c1668471144500f67298013807a004c10d803d02be0342009c0d1015e004c01e817d01a1004e00992e31d6902be0688077094202fc14b80d5017a00f4254817d096d00f6057803d00ee001c88b80d101b32394668403d815e01dc25080bf052e0354003847101b216ac01e92ae81b301dc14b800704d612b4000924b01b208ba068c0d11bad03662e5877d0bb903460038c09017d033e2d5939c817f02fc068947d019d034605f84ad00ee00040098ebc819f12b403b80011c8902fe02b92cb1c2902f600985831d7d02be0038077222e011203bc0771d0901e6332840d19661dc203bc057000e12b4a1382db1a9501a614584e102de037202bc0131cd501560098d4480a7138409d4045999a004e003805703f211ac0e380072222001c0228f5300aa014c00980771a91004e00384ad002600740228d2080a7001c02b805300f20114644405580263504022c00700ae014c03c80691ea6015402284a927e6033a03cc92f0ba6017c23580bf08a901a602984ad008a00046854055802612b4003801d00a60c4c022c007008a01e403480571e563ecc7a980af050e2f8c02a92ed043a284a057c00700d23d4c03c84a927e6004c7284091a05a1e3c77d87970fce0a1c0ee825900160b940df80bc80d3001c235805f08aa015c0578069015e014c003892f0ba6015c02f846b08aa12b4009801d008a412c79580fd266a02442a384fd17c6145408b86f708121db2057c053000e24bc2e9805700be11ac22a80af017f026424f8ee5234a171411181df130d02be03c84ad000e004c00e80450122151c2bf8be302c6478a03cc4ad000e004c00e8053008a11ac02f8455125e174c02b807920963cac07e9335015e151c27e8be30a2a045c3938409247d02be7a98dd480d3026424f915f00d101e625680070026007402b805f08d601e47b0904b1e56027c7a98055038a064410e89be80f3001c009805700be11ac029845500f212b4003801d195901e604c807900d33b9411091a480af014c0038f0b0027014c00984ad00023a12009c0070106352c03480af00260a4c003826b00ae12a4029846b00be11547f4804501420b0420282fb0cca381c8ee4069800e3d4c73e4013817e001c7f4805700d2004c6eb4069817e12a400384ad00a600047f4805727e601a205fc0071ea6015c7f48e131baa00dc14692ed16e902be057800700ae020c05f8f8700263fa46eb40bf80ae02bc25480071fd2397c00381c91bad02be057800701063d4c6a440af800e02bc7a98e5c815f001c7f480570952001c7a98dd51d3a1e4441192ed096d028627f82670205015e02b940119a502460488cd081270efc9e74057800e11dc049929b04d6015c048804519a20b5ca4590fd0a1e4f6c64a81910b9d024e00384ad00a600040228093093e11dc5e18b1e812712b4029800119aa001c02b80910106332c6818263195a08e466040919ea6001a029c0071ea6014a03bc2870025014e02980579fd2001a029ce7d00a6015c03b93f31bad01de0038cd308d63b94a4c91a480d309ec7a0897480ab017c235947e802748943c888230afe12dc23d847d0025014e88880068027001c022922502ce3c82003cc4d002601540498007050e00b443a87930f221e1c411825d08ca2da48f9891b12a227dc03b833707a2014c15c400780d2001c0098ccc80d3004c02a82d50126181c256825d08ca11a493a89f30cea03b4139823d1bfe2b0439a81f91c521adc7a68ba311f20d1c4d68a3114ce29348d480e110ca297445c84f314560ccc53483711936508a01fcf3d226d001e009805501c6) (ReplayFast.packedGroup 6 0x62404580b1002e017401690bd0f1e1e4c77d8ef90f0e036c6de8afd0181036e0ca8ab081830144087847f00de096c6c7405d80ba30ba00bc0c1217a1e5c3ca89011e3e005c2d580d0816301746e04017892611cc33384c10af6111c419801701bd022e0158013092611cc33384c10af6470c92f8db718e206540878157016100ae009809d011603b401581071d0900ae24984730cce13042bd8447106600ac26d84eb09e642ec3ca8f1f01b503b60098473011602742498667098215ec77b80c1217a1e5478f80df1b4a20cc02585ab14c63de43708e8881bf136c27584f301b7156429b896e8183497c626408b802611cc33391c31cf902266eb801300f611cc04580890182499406f81630222052c61640c188e6124c949831a8113022c009807b1dee11cc24980db0a8e022407691a501be136c275813502b205747c5818b023203043d38dbc8183043c060415d8f4e370209acc7d18b630bc2c083fd032a1ed47d64119813217f408682a502ee03d2076c08b01b6151c05c81ab01da26ea044c547017206ac333949501da022206dc08b002601ec23980db24ca037c63881118f4e36da06fc0490132124c8d38cbd031648345c992f9163d036e23984932526340a045c01300f643ac04581631cf9022e009807b1dee036c06f81190116004c03d8473234a13ac77290eb1dee044409a805102ba03c476c415d88e6469427984eb1dca16040ae81078bfa041a0aec09d09263a944b683fd005e043c24881cd0a861f1c0a78ead168904d60788c788223004c77285ab234a136c744860700261b8483f883b120204d4215913f022104d60bc88ff04f61832045cce31a1e30941fe802f0b020144087808b0399046603d801308e6525466940df802601ec875809d1dee11cc2498bd908ea497c0b98cd3223e516c8d391f101b2146c04792271c7e087472f92371726124409a82f481b7004c03d90eb1cf903660bc91a681a32654240817c803b0bb400e409788da14d2045c25d168a1f1a040c10d288d016e24b9446807b165c68e4013802600042368114802739ac01e801300b6020404b8cd5291e118c7528ff704ba3b3c82e808b16f9025e0cc808180a2020468580971c05020624c8e0308c641a47ac8dbd1d9e1624040403d81be004e009805b007a0614a0390911d4100f602d803d2122394a060c58102b900f602d801300f639f401e86670b2e131c24c8cd2807b199c27080c109324724a4a842f0b5e00f426340c196e632b201ec51717d9004e8df801300b64244050803d00e202fa050c051012f118c7fc403da80e0362009c05b212246fc02d80bf002644548d180e5007a0152045c589092a027495a90c302ca1b34301408182ca0dac302860280bf198c8d9405b80b6311c03c805b00be06040408c410aca31ca040c05f00f2016c0c0808b0b5e020414683ff1895020661c80811879022e02d805f00f6060403c808b051a16dc1ff818c8117061461e4079a37e01ea02dc07b00be060402d8e6d08de00d403c808b1c3e0bb44688e9b01521e5c48087e71c6a3ad40db82590c1a0b9430c8ebf07ea1b7c2ca866318c1022e03c93b308de027c05c866724d6455c264848705da13fc8058be30a1e234400c808f04de099c76a83ed0cb222d40a3811901130624558407988de00d424a895b0b1e49ac70f8e9b23761e5c6f887e71c6a068475f405b80f60604217805f00f2016c75280891c8609fc9e38ece81133a9417691fb08de12548e1864902ca380c721827f011214dc24885b5114102264048dbc80b7060402f807b00f210bc17685af23f6174402d8089051a0ffc86b879712021f9c3e9877901163784122809704b23ccc17285ef0566201a045d0d509be139414683ff02be022c86b87970fa61f9c480828d1e1e184c122809704b207bc2fc93170dd9022e14683ff1d4102262d790311c79016e1768dd7092a47ec23791c30c9205945be906b0f2e1f9c48085d30b5e228424887c30d2214dc32585890a8e0bb404f864501120a3402d91b9207a061c1b888091b520a34496825901220acc98b90e317e902260d78e22810313840604079a76611bc333926b0992455c243849500f20bb427f900b17c6143c00c808f04de099c76a83ed0cb222d40a387ff013e022a03cc46f24d61254243866722ae132421793b3013e16bc03884ff20162f8c2878019011e09bc1338ed507da196445a81471b0e06244e8405f8302017c62691b1199a46c468591b10b5e47ec2e993b3085e11bc03c808105da13f46608ce30502340c6568f7503f6096440a8e5f26361f9c68782e50b2a198c1fa8202810316bc45091fb0ba611bc05c849512b6163c8e1864902ca12440d5853d11e233046718cad1a1e3274140825901da0ff40a58b1b16322c745078aae80f316bc21793b308de199c93591570992121c24a82ed09fe402c287808f1f3609bc1338ed507da196445a814703120c6c4e8405f83020344057842f00f211c40098ac100be0104786407981be16bc0c7847115822f0c0fb8079225a004a03cc01311420b5c27f84710f522b045e1805f008202840148be301124a9c28a899b00f20394040871b01b62fca0c7c47115822f0c0fb85af11420b5c02f8013008247a46fa4181989a39ac03d818f03023a147298287046e39f40d7c2ed23f6125442e864902ca)))) (q (q (ReplayFast.packedGroup 6 0x12e03d8007001a00fe24c866d288d0036006807b0386013c729800d056a00d4003803f1f1203bc12e87a30fce0b8c1fe90f31d7e0124741815c807f01ec00391b11899003674280351ca6013c00680511f121e7c3c38984801b00d40278e53001a042403d80071cbe367c06c8c4c807303dc83f4037893246f201ac00700f606646eb401180223d1c7934007800e334a015c66d00b500462d78934801b00ac00684ab002200ae29c85f70956053409e80090f76049a008c0111f49008e27086b902de370c06e8d9080432584815401b8046035c8029050802f040c05f4013892e2e02003c017000e00dc003802100f6004c8df801700ae043c028803500563b4485d8ff90f26118c3c38ebd00de2bf412d8e4480273a1400b802b002e015c485878f1df6014477c847f0f261e1c03d8dbf00263b4424a81650bea49e484f80388027004c00b805700a23fe403d801b1db616543378d1d0926118c75e401b802e015c48587951e3e1e5c480807b08da057c37093ab20fe120426d84e11d7a36948d0804b0b56182430b4013802e015c485878f1df601ec8df8013007e3e24768801b1f2a165476d403f802e00ac7534013802e015c485878f1df63a947c48ed6800f005c03d91bf002601ec0038ed11c7a2c54767946925163a82009c007007e004c2b28e44807f015c01a90bb0f2e1f9c03d8fab000e00fc94581c300aa3fdc818805d1c46391c2f582b517dd017602b807b1f5600fc945856500ab001c71a94691d3500fe01a90bb0f2e24040038055007e38d202ad0310b5e1594721403f80f600d475d828d014a015407e4007802e001c743401380f63eac75e40078c8a001c735805700f6242c3c78efb0f2e20fc3f391fb0ba212ac0af803f056a0234788800900ba125c0e18d9f1d120ff40538e5f0c8e0b8c15085f504a605940098e7c80bb015c485807b09561e5c41f803f23f6174415a938f1d0900fe95d8e52806f3134015c00700ae0284735400780f611b42498ee910f601ec7748fab09fa11b402b815f000e027c6d291a1002a012c492890f254a0c84a4d803f005600dc087805d0b7e03c43608189154e2a942f68aa880bb01ec015846d1b4a0054492804b23423cf402e8e3d162a3b3a02ec051021e00d485d8ff90f261e1c03785ed136900fe0e18595007d00de03d846d1b4a012c8d0802b18e200dc078805c806f31e46388c3f006e31f202bc0071bad015623c900a80733af4a488e44800f01ec0038039009f005c743401b802e42445a18ebc800f005c743804f1ca6001c25591010f1e3bec43782b10f261e1c3cb890102da3e9c0c9859708da014401a93b7003617dc48f8e5f082e07ac085806f04a602ec17c827b0c2a42842d88e1a803711b42cb801b000e523c5a18e6c809f013c2cb8007173211b400d8055168639a202ac43300e2523c7364039800e00e48f68f88809f2e647284039800e014401a84ab17063c4415a879d0f2200e402a893b05aa001c13f804f00ae027c0a94057a922390a02ac055000e0144788879d0f22165c01a93a90145015600380511e221e743c88055006a2e0c7308057011602448359258812312542cb800716fa430c26d8fcb24b1022e0288ca51e21015e02a8afd12ae2df4905827f1c1900e601a800700a22e0c73f800700ae00e42318e6880af0b5404f8afd060a2be2027c463009d01560b5813a809f00d443788d70f3a1e44407937920d5001e03d82ed000d008600b8c50800f001c2cb8b43188d006e3369260800f001c6264013a0d61e4c3d5803509c240c406780ea800f007400384711f1d001e009802116fa006c176803504a6013c02a8057000e13841b885b504123dd440688131df21eb478f80e701a9015e17680bc80ab015c072404f84d60bb402a40218236008420b817503c611c47aa8f8e80430bb407284710115006e048845d05da4a8c072816b1f7a046c04a804f0042006c043404f85da4a8c048845d277603940b58fbd012a163408d84ab006a027414b80431306492c116804f0b56170448a8401131e0be440681930562030a04ec0e502d63ef402a409584d60152048c2ed25460394045cf8f10a6094c02b80548027004c04540578b6a0a24092401385da10cc0098056811710cc0098c50802f004c00b8fa300f502264e983bf1535005e044801702da0244009808b00f50246044815f002f005c6eb408b8056375200bc01300f6022400b8ef708e6022c04880b10b0200d488080950f1e1e4c26d8efb1df21e1c23a8da5026a012c060409583c244aa048c08b0112005c009807b1dee11cc249809d01220454261857b012a3b6463c8ea5021e0ff44bd40959dee11cc24991010f2e1e544808f1f01be3694419804b0b56034463e8e57012a391a048c09d00263bdc249847502e6136c27584f301223b642c0896d229e44aa048d101002611d427984eb09b62f642d5809d1dee11cc24987970f2a240478f907f1cae037c143896d0922150c0a786131c8e11f4048408b811202e4009807b013e005c0158ef71d423b4c1fe808b035606244e58db6811700ac7508473011631c408a8ecf03522da2045c09d1d4211cc249847502e613ac2798ecf12da06a413c84910f2e150c3f3814f05ca096471e402b88e6124c94940179bae01ec00984730cce470c92f8089013e3bdc05c802b0356) (ReplayFast.packedGroup 6 0xbe872804e8047013c0418c4d239200bc0298e651ce2181c7c680231d01025608e804e812701ec954808580f6014c03b401199e600446864077809e0bcc771403f809e01ec333866f010631347448d0d1a061b84008803f19e50016002804e80e7051c039814080b72eec02d87470e862f1202dcbc70e92304a029c07b00a619bc2ca899900b5014e02780a3007e013c0348093012a014c2369295014a021403b80a30e62027c0158123010601943f58ee310be43948fe83db0bb2243c287850d08221a1434487f50e22013404e8c15005205241748137078d01de027846d252a027c0298095012600ac04281231686028c26480a50e621fac42f90e507b6176448782e905de1a1434487f50e2201dc967877d0225027e236804f00a60254049802b010a4a5438d809f0142028c26480a5014e1cc4057819d01960bbc05540af81260254029929500561c6c04f80a5014e1b8c12a40ab8dc60ba4007828f19a1028602780a10246028c4878168814f013c0418c4d1d52501c67540a18056024c04a8053252a027c2cb80a0814b013c0418c4d1d72501c68440a18e36064464a8255228e16bc4e8409f814600fc027405388da014c027409588da013c04a80538932048c935911f098601d404c812f00a6168c0b44099809e031c065801505d23bd204ac04f0a8e016c01587eb2406048c2ec86850d121c448728f3508da47f401f80951dc6143c42f80650b2e024c0418c4d0132118c04f84cb01390266027854700b600ac3f592030246176434286890e22439479a846d23fa00fc04a8ee30a1e140c42f80650b2e024c0418c4d013e027426585af013215545e8409f8a8e518c12a409d809e01a40488123010a0cac0418c4d08221fd40268029025604dc153809b939202ac4de4095809e024404281230656013c917854700b600ac04a87eb21ca06ec87c4095809e48bc473804f245e021402d80a3012600ac0918095121e1faa04ac04f012a0bbc87240958e62013c5a18083189a11b404d94071d1202543eb87f511b9026e66c86e119e6026623185af17bd0256370800e80b7013c0488085024619bc2ca805b0139024e8df802b1cfe025404f809b0142016e02785950cde131c24280910056021409189050586007c195840d00b60bfc04980988143013c04d85950cde02440428123013b0cac20686bf1fb9026e02780950a8e00ac04281230106313404d809d02ce42f43ca87c9014215ec05187310fd63b8c42f85d90a1a064c342868903961c441fa80e91d19028e901804e8143026c04e802b009e020c6268b431db23aec2c08463278102760158dd8812b00ac04a8dd90137013c0488085024606742cb885a812b013c015809b0cde33543f28094813700ac4ee8cd4812b013c0158083189a3aec6858ed908c620042c0809526d9026618082ff277a0aba04ac6e50dc23982048c04f00c20694063408d8a4607d2045c85f009d021602782bf034e032a03bc0850b5e4e3203ac04f0932448459580b480e70eac7fd406f80ca013a034c09b009d003604d80c71e6e257c162800c80bb06740cb403fa33a43942498ee908ce00fc3de405782a20dba02ac1290ba64b6c771405381361242028c073034e0f9c065404b830604b2022c6a10e21005e00b8044809307445ad403fa37a51542818832806b122c883819d003e032c0a383e7213900ce194806124ed00962318980801f034c5bf87411735001628b946c80030004024928d0009003683e80c515e249dc09582470051001600080e51e8200140728001094a49ca004c3ef1e11001631492708003000472f8601094a0a9437d86411e92434a001d24706de0fa406640018002279c72f40019cbe000c00085ff0bfa50ac8e6928d02f2005479b80c715e2041487b845a8003001407281fd0006129404c849128560004032854510e21a1c07990f70bb2097c0664005894a026424880050d0e1a342a080091cbd002e93b8061035a21b2004c00328564a3400a8af10652002c336800880170a947a484a50b9a18f2004c10d24ed001e00189370a89001625280990922397c8e681790a89000e01a803f0096000ca15805700a2279c02e40039e920094025805700a6000c8bf8055086601a40064003800e00cc0288055021e058412b827d060e00240018005040a10d4005800f00e9017623190790019012e012805d0095015e0128f4100ad009601a8199004901a600381fb00ad009603482a300aa0a94003805304b20a8c152803500a2012c1fb827313e210ac334802480d346c401a405da3e200d202dc6bf083d00ee7a080ae80070c1c0b0803b04fa095c0878009000608143d6800b0f1201ba004c10f0fa21f4c3d6878b171200241034007800e350a02bc0071a8901560038d2e80a7001c6a04051800e3482027c0071a95012e0038c26808b01140b880e28073280416e8a18806b001c03b400d9a92001e03d91bf1cfa001c03d800d2392385403d8007001a013c01a849900a2012423991a5088e3e2c80584db0b56052402580391d11012e0258e8480a30144025807b000e00d475d803b09c216d421d88170f1a49e48d88c7880a3014403d8007001a013c01a85b100aa058c02984e100d200e472f88011b81015675f90810736214472f8f1f10024fc46d940518096001c03d800d239219bc21781b71519)) (q (ReplayFast.packedGroup 6 0x1e403d800f003a165c01c8005011601f41cf80cb01d602b4059407d80721cd403d80e70b2e029c178810f0696048403e801d0b2e027c08041218012125c24c80a48117074404540d381a6031208ec3fd00a5043e03c8717172e1c6a057c3f1015e021207fd23d1c4e021207cc0f914b6296439c8a4e81f303e45518747151103e639d8741150d03564ec89c70e76275a065c2a500ed028e03c81491b3901b6051807a809f00c41a7808701ee027201cc07b009e287401c8a0b0e761d0439f8a171436284c50c8f670a4e12fc0364039809e287401c807b0e6a025c01f8349069601b450c873d142e12fc509404f8e6a002401c807b0e6a285c25d80cb1416013c04b834900d9032e03c807b142e12f450984970e921d1c50c80d5143501b64d489eb141a01b4047403980f201ec0028735001e02840658a1d116a031400480bf01a6125c7bd8a1b027e104c1e18a0b06820d143a2803881971c74065859700f503ae038929f01b9022652a80890e8e2a0a016c02d245903361db80aa8197284c50e873d0e821ce450c8a0b0dde286a001c003079102ce059809f137902d6158802e815309743df409980c6016487888470682026204bc0e7015100fe073803e801f004c00e84630b2e02d4043834d069e02cc007814901464a7426d8096816b007404f846308da27ca059c087069a3172051c1b51946033408d92a8810f00c404c4077801e01ea034c053140a1cec39f8a0314020304022400f80ee003c034407783323a14002860f085e01dc7358095004e09741254077893201640208083019e44840598087263101a600b80a31dea0104013825d012a27aa01dc10b021d005e00b8069019609ec01d4069802e09ec24c8ef51e9602d402080271d0a45bc0bf817900ed005e00b80eb00d23a14143802701ed01a666a8017000a03cc075806901ef016408a810b00860444041406980d2041206cc10b098501a62e880d8800701a400140e5868208645ee4087864603fc07c80e5010e083407b411b805e19340824119812202f4195411786420c7c058411580b201d2089c0f1006d04460878a3f022101ae0358120809b01ac026409980d6026204ac06b012904467d88c4c821f48146264087810e3132047c08f1899042e23c8c4c803b0074626404180823132021c0431899016602c8c4c820718cc0aa405180a2040a084c6b1014103d646080a081b3027c40540d58e960f82043c059010d027e12e8026809f0f9401fc3470151009e013802f00d6027c0508433007e041423680f5022a193404a842f245e143489c4027813e009c24b846d009d02de05580e8804f01bc04f80cf005e028421980f5237e00fc082846d0d6e19342e9865300be132406a85970a1a01dc06c80b70212326400c802715ca087a084c0d5013e455c05b871b021205141d181f4821302dc1db81f481eb027c066c46d0199036623180a0818b35a4924808481430284002809e809f03640664047821a03d2007c04701890036027800f0019017602e804e8017003c005804e80d301a40a8405180a2013a083c00f24ee013a082c7eb009d000e001804e806b00d4027405580aa013a00bc00f002d0076007801c820701a49b540fd80d205da07dc00f1ba503de034800f047d03ce007815281e3003c4bb40ef801e32ea076c069169503ae007875881cf1d7402740e580d23ea2071c0691491037e007830481bb441c02740db822e013a06cd163009d035ea59804e81ab003c72b40d3a262013a068c0fb009d033ea1d804e819b003c424804e8197013c00786e68193003c891804e818f257c02740c59e52013a061c00f244d030603486cc817f43bc02740bd8192013a05dc1a7009d018e031804e80c3018402740b980d21242058c00f059502be163804e8157003c21540a9801e10b2053c00f084d029600782ac8147003c15440a1801e393204fc00f017d027600782708133003c13b405980b2013a04ac00f04e5024e0078e22805301a401440858196013a041c0c7009d01d679b804e80e3067402740658346013a02bc00f19c5014e4d58a4d00da27c2025c00f0ce50016239804f00ca013c24984c5000a3cdca2a9431009d00fe771804e806f013c0078b61108e49da019c04f001e00ca018c04f00c6090479b402b801e0c84192842c801301a40278ce90012032a002c473106600145a140238556003e042807b1e2e003c01180711d09008e027802b04f601ec0428123012a00c40118fd504d21fd41e7830b017651543ee8924804700ac007802300f602147d193de806300ac042807b1f463c5c290800e80570214007802b00e201ec7d18e6a805700ac042807b1e2e46fc73f402b809e003c0418c4d005a00ac0ad80a90f2620440188022805701ec0428f1700a636f2011c08500f63c5c7d18e6c80232c44587400f801e01ec24c8011288e013c42f805300ea12fc0e982f68023003c01b807a801f003c66a802b00f5003e03d80851f4601a4027807b010a025430380a30246014c049866f0e6200bc17782e9002212648e48b33026201d404c80570e36074c261845d1faa008c72f8607085e1b8c15e800f150e0d14145817b0265008e8e486071cca349c011401180f6024c3378d0f009e01a4042930900f60254049802f05d2028c0298083189a004401f86e3092a164472f80570095) (q (ReplayFast.packedGroup 6 0x2a2003c0270e6a01ec0068017092e0024000800301d203e42918527012a09740298a030e762812002c005001e005c009942b0212383a001c0790002003413d807b000a1cd47a580030022003c00b8497008e19040048601006a026400f80750106033c0188113045e010c3be80ad000e002a008c0110032005403a801b8002003413d807b0e6a005c24b80470012045c04b80e88033000c000800d04f6005c02380370062007a008c003001a09ec03d8735009e1df4117400b800201ec6148c15097e074c0eb809a800f01e403d80830002001400780dd03b2074405688de8007003413d807b00021cd400b8497008e17040048011000e005411580750106041c08b800b005603bc0e880dd0005002e39a86c10015004639a807b001a005c24b8009000209ec02380310e26041c02c8087068e03a2003c07900f60004006827b002e011c24b8f4b000a1cd4003810700b21f74013877d0022039c19f80fb014e025c04283af001e01c4056887880231cd4004800b800203a2003c07900f60004006827b002e011c0198735092e00242dd85c11e960014031832101ae07c401486c10036001c00792b1015a02e430d8c1500920042003c25f01ad0006006827b00f6000400b800b00c602f4018800703e2007401b40078e6a002c1908f7f000e00ac03d80310652003400b84970012006413d80011e96010c013806b03ea066c25f811d1945007624b80c100fe477c8b280ec801701e403d800d002e125c060873504f6000400f88ed0d5200240038103003a002c073803a803f047c04c8106803b043402a80da8033007400c8027000e375c1fe801f20d61e5c3f3809f016a0b8a00fc00702be375a00ec07900f600147348019004e001c6eb807b0dbe00142c08167217a04e43ca85370a721f2481581930106021400f80731b31006603d80f7000301e4003800d00f60014000801301be008c02c80830326375c00c801d02ce0084835401d80f2003400080df000e375c2c0807b000a004c36f801c803301e4003800d0002375c03d80df000a004c36f80570b02059c00c80928047001c6eb807b001a005c24b808100f2003400080df0b02009c1fe807b000e00140098735004600ac064402380f60094527400180f201ec0068017092e0304003827b0e6a3bd49638001002a0334514837100ea3fec1bd401d82c6330400cc5b51a09004e07a8e0e800f003413d807b0e6a001c009817f258d004e03d800d001e001400980f2800f01e4007827b000a232438d8497007a0304312861d128202e407e800701ba43c46b0400d803200e401680cb003a01ec39a800d0096002406288b5092e02bc011872f01ee1a0c344804d0236019a026c497090a032c00280c3012e00fc1d6834908da026c05185c72321012e0068019003a01ec39a80e9012e00fc1a487bf013e0116085808e801b006401c802d003a01ec39a80410096014402280f901aa149c2918519077200340678059009e014c02d873b0381003603c807b0196062404883b9000a0cac0318031011e014c006802707fa0134114805b0e762a4453a8a69086a374202dca391372038453b404580f20144025873500f600740208019007200b40658009018a125c05e80af00460464195818900c2011403a8083044a084c071405180f2012c01c802d0196007439a831b00a20314057811880a301ec00e804b0e6a010400c80f90a4e148c02880f7011e00c404e405180f200e401680cb003a0c6c048814900961cd4020801900a200c407280c706560f141f3808480a3009c39a801d0082006407c85230a4e00e401680cb00a60ff4651807902da3752025c0790e6a01ec00e8041003200e401680cb000a0d3c1a883450096052426583c5116a03e4291808f08c6027c4f9404b80f20d1418f83210e6a01ec00e8041003200e401680cb008a062402580f90a46067c25e8051021a187c05c80b1025e0212028c079069e0d4404787350082027c034404b868a1af41a7831f0e6a01ec01c802d0196001400480c50e5e125c34480230b8e413c03a86530209011639a83c5116a0352020c34b012d006603c802d00720ea41df83b50196007439a80ff0082121400c804513a607d418d8091028602ec025809f13fd012e018834f0655011603c873500f603fc2428497003212f425d819b009e0114344804b01a20d44035404b8136028c00f807521f2041200cc07b00b204540858083019e044400c80a3028a0e0c9e9804f011d010603d8735007200b41da80ff0076046c316804a807701ec01d8d1c805b01e400e803900f61cd4055802d021e1c5c38d849701fe00ee04684c4805b01ec39a802d00761264004403b805a1cd401c807b0012125c052402d80f21cd400e80ab005a32540c880d4805b1cd400e80ab00f600ec353804f00ee01ec0168027093200041fc805104ba154201dc735003a02da016c0410075007601c807b0e6a165c03e801d021e048407c401d80f201f403d800f0b2e00e4002873501960174056805b01fe0efc00e89d90e82273a00ec07b0b2e07b40f480652166018c03a82b1001e028400e802d00d9016e03e807b0b2e1cd40448c2900b6046c062408980f201ec002800f00fa165c02e8039019602b439a80f9001203140698497017e0d3c35e834500461cbc34485c7209e01d4327808880fb) (ReplayFast.packedGroup 2 0xf60004037810508da00bc126805f020d0006744807b001a09ec0008017092e011c0038059022a033c0788003008a149c06c400380f600340018005000e006c08a4007804e1cd403d800d002e125c004800100060014003803f0082)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35465 : (runProg 6 (evenMask 217) (s35465,get4 s35465 0) p35465).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 50] [4] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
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
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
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
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6429 := (m.poolC false [20, 46] [24] 0 0 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6431 := (m.poolC false [20, 46] [58] 0 0 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h38 h47 h52 h56 h72 h74 h85 h99 h103 h108 h111
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u35 := (R u99 Z1765 99)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6429 u21 21) u47 47) u85 85) u111 111)
  have u89 := (R (R (R (R Z6430 u21 21) u47 47) u85 85) u111 111)
  have u59 := (R (R (R (R Z6431 u21 21) u47 47) u85 85) u111 111)
  have u123 := (R (R (R (R Z6432 u21 21) u47 47) u85 85) u111 111)
  have u10 := (R (R (R (R (R Z7222 u21 21) u47 47) u74 74) u85 85) u111 111)
  have u97 := (R u101 (R u99 (R u65 Z1698 65) 99) 101)
  have good : Claims4 f s35465 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3604,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z898,(R (R Z4796 u8 8) u72 72),Z898,Z898⟩,⟨Z1628,Z5851,Z1628,Z1628⟩,⟨(R u101 Z2734 101),Z7478,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z182,Z3882,Z182,Z182⟩,⟨Z1108,(R (R Z4884 u8 8) u72 72),Z1108,Z1108⟩,⟨(R u37 Z1885 37),(R (R Z6888 u21 21) u85 85),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R Z7621 u21 21) u85 85),(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩⟩,⟨⟨(R u91 Z554 91),(R Z4298 u56 56),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R Z1252 u72 72),(R Z5174 u56 56),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u99 Z2211 99),Z7015,(R u99 Z2211 99),(R u99 Z2211 99)⟩,Z3197⟩,⟨⟨Z712,Z4646,Z712,Z712⟩,⟨Z1508,Z5463,Z1508,Z1508⟩,⟨Z2451,(R (R Z7294 u21 21) u85 85),Z2451,Z2451⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3689,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z924,(R (R Z4815 u8 8) u72 72),Z924,Z924⟩,⟨Z1651,Z6721,Z1651,Z1651⟩,⟨Z2784,Z7506,Z2784,Z2784⟩⟩,⟨⟨Z264,(R (R Z4026 u8 8) u72 72),Z264,Z264⟩,⟨Z1139,(R (R Z4902 u8 8) u72 72),Z1139,Z1139⟩,⟨(R u101 Z1939 101),Z6932,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u121 Z2973 121),(R (R Z7673 u47 47) u111 111),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z612 u74 74),Z4414,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u91 Z1380 91),Z5262,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2265 108),(R (R Z7069 u21 21) u85 85),(R u108 Z2265 108),(R u108 Z2265 108)⟩,(R (R Z3234 u47 47) u59 59)⟩,⟨⟨Z755,Z4722,Z755,Z755⟩,⟨Z1529,(R Z5594 u56 56),Z1529,Z1529⟩,⟨(R u121 Z2519 121),(R (R Z7329 u21 21) u85 85),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3759,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u91 Z967 91),(R (R Z4842 u8 8) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1755,Z6803,Z1755,Z1755⟩,⟨Z2804,Z7556,Z2804,Z2804⟩⟩,⟨⟨(R Z324 u8 8),(R Z4106 u56 56),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1183,Z5085,Z1183,Z1183⟩,⟨(R Z2058 u103 103),(R (R Z6954 u47 47) u111 111),(R Z2058 u103 103),(R Z2058 u103 103)⟩,⟨(R (R Z3100 u116 116) u123 123),Z7768,(R (R Z3100 u116 116) u123 123),(R (R Z3100 u116 116) u123 123)⟩⟩,⟨⟨Z666,Z4482,Z666,Z666⟩,⟨(R u91 Z1422 91),Z5372,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u101 Z2320 101),(R (R Z7095 u21 21) u85 85),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3274⟩,⟨⟨Z789,(R (R Z4754 u8 8) u72 72),Z789,Z789⟩,⟨Z1547,Z5737,Z1547,Z1547⟩,⟨Z2585,(R (R Z7391 u47 47) u111 111),Z2585,Z2585⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3854,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1010,(R (R Z4861 u8 8) u72 72),Z1010,Z1010⟩,⟨Z1831,Z6837,Z1831,Z1831⟩,⟨Z2889,(R (R Z7585 u21 21) u85 85),Z2889,Z2889⟩⟩,⟨⟨(R u10 Z475 10),Z4186,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R (R Z1225 u8 8) u56 56),Z5138,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u10 Z2135 10),Z6976,(R u10 Z2135 10),(R u10 Z2135 10)⟩,Z3172⟩,⟨⟨(R u10 Z683 10),Z4558,(R u10 Z683 10),(R u10 Z683 10)⟩,⟨Z1477,(R Z5412 u56 56),Z1477,Z1477⟩,⟨Z2358,(R (R Z7123 u47 47) u111 111),Z2358,Z2358⟩,Z3306⟩,⟨⟨Z822,(R (R Z4774 u8 8) u72 72),Z822,Z822⟩,⟨(R u91 Z1584 91),(R Z5779 u56 56),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u52 Z2655 52),Z7428,(R u52 Z2655 52),(R u52 Z2655 52)⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3619,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z906,(R (R Z4801 u8 8) u72 72),Z906,Z906⟩,⟨Z1636,(R Z5857 u56 56),Z1636,Z1636⟩,⟨Z2758,Z7488,Z2758,Z2758⟩⟩,⟨⟨(R Z189 u72 72),(R (R Z3978 u8 8) u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1112,(R (R Z4888 u8 8) u72 72),Z1112,Z1112⟩,⟨(R u101 Z1893 101),(R (R Z6896 u47 47) u111 111),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u121 Z2939 121),(R (R (R (R Z7626 u21 21) u47 47) u85 85) u111 111),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z560,Z4326,Z560,Z560⟩,⟨(R Z1329 u25 25),Z5180,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R u108 Z2253 108),Z7026,(R u108 Z2253 108),(R u108 Z2253 108)⟩,Z3201⟩,⟨⟨(R Z719 u74 74),Z4662,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1512,Z5488,Z1512,Z1512⟩,⟨(R u108 Z2472 108),Z7304,(R u108 Z2472 108),(R u108 Z2472 108)⟩,Z3355⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3694,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z928,(R (R Z4823 u8 8) u72 72),Z928,Z928⟩,⟨Z1655,Z6737,Z1655,Z1655⟩,⟨Z2792,Z7514,Z2792,Z2792⟩⟩,⟨⟨(R Z272 u38 38),(R (R Z4042 u8 8) u72 72),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1143 u85 85),Z4918,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u37 Z1962 37),Z6936,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u121 Z2977 121),Z7691,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z643,Z4434,Z643,Z643⟩,⟨(R u91 Z1390 91),Z5320,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2269 108),(R (R Z7077 u47 47) u111 111),(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3252⟩,⟨⟨Z771,(R (R Z4736 u8 8) u72 72),Z771,Z771⟩,⟨Z1535,(R Z5613 u56 56),Z1535,Z1535⟩,⟨(R Z2537 u97 97),(R (R Z7338 u47 47) u111 111),(R Z2537 u97 97),(R Z2537 u97 97)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3799,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u91 Z977 91),(R (R Z4847 u8 8) u72 72),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R Z1762 u97 97),(R (R Z6810 u21 21) u85 85),(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨Z2833,Z7566,Z2833,Z2833⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4130,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R Z1195 u85 85),Z5091,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R (R Z2062 u72 72) u103 103),(R (R Z6959 u21 21) u85 85),(R (R Z2062 u72 72) u103 103),(R (R Z2062 u72 72) u103 103)⟩,⟨(R u57 Z3118 57),(R (R Z7809 u47 47) u111 111),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z671,Z4510,Z671,Z671⟩,⟨(R u91 Z1426 91),Z5379,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2332,(R (R Z7101 u21 21) u85 85),Z2332,Z2332⟩,Z3283⟩,⟨⟨(R Z799 u8 8),(R (R Z4758 u8 8) u72 72),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1551,(R Z5749 u56 56),Z1551,Z1551⟩,⟨(R Z2589 u116 116),(R (R Z7406 u47 47) u111 111),(R Z2589 u116 116),(R Z2589 u116 116)⟩,Z3472⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3861,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨Z1026,(R (R Z4866 u8 8) u72 72),Z1026,Z1026⟩,⟨(R u108 (R u99 Z1846 99) 108),Z6857,(R u108 (R u99 Z1846 99) 108),(R u108 (R u99 Z1846 99) 108)⟩,⟨Z2899,(R (R Z7591 u21 21) u85 85),Z2899,Z2899⟩⟩,⟨⟨(R u10 Z482 10),Z4226,(R u10 Z482 10),(R u10 Z482 10)⟩,⟨Z1231,(R Z5144 u56 56),Z1231,Z1231⟩,⟨(R u108 Z2144 108),Z6982,(R u108 Z2144 108),(R u108 Z2144 108)⟩,Z3178⟩,⟨⟨Z687,Z4590,Z687,Z687⟩,⟨(R (R Z1495 u85 85) u89 89),Z5417,(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,⟨Z2367,Z7134,Z2367,Z2367⟩,Z3311⟩,⟨⟨(R Z827 u72 72),(R (R Z4782 u8 8) u72 72),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u91 Z1591 91),(R Z5785 u56 56),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u52 Z2662 52),Z7438,(R u52 Z2662 52),(R u52 Z2662 52)⟩,Z3551⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3635,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z913,(R (R Z4805 u8 8) u72 72),Z913,Z913⟩,⟨Z1643,(R Z5863 u56 56),Z1643,Z1643⟩,⟨(R (R Z2774 u38 38) u56 56),(R (R Z7493 u21 21) u85 85),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨(R Z193 u72 72),(R (R Z3994 u8 8) u72 72),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R Z1117 u21 21),(R (R Z4892 u8 8) u72 72),(R Z1117 u21 21),(R Z1117 u21 21)⟩,⟨(R (R u101 (R Z1904 u97 97) 101) u103 103),Z6917,(R (R u101 (R Z1904 u97 97) 101) u103 103),(R (R u101 (R Z1904 u97 97) 101) u103 103)⟩,⟨Z2946,Z7637,Z2946,Z2946⟩⟩,⟨⟨(R Z590 u44 44),(R Z4354 u56 56),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R (R Z1354 u74 74) u89 89),(R Z5188 u56 56),(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R u108 Z2257 108),Z7035,(R u108 Z2257 108),(R u108 Z2257 108)⟩,Z3205⟩,⟨⟨(R Z723 u74 74),(R Z4678 u56 56),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1516,(R Z5495 u56 56),Z1516,Z1516⟩,⟨Z2476,Z7318,Z2476,Z2476⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3719,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z932,(R (R Z4828 u8 8) u72 72),Z932,Z932⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6779,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2796,Z7523,Z2796,Z2796⟩⟩,⟨⟨(R Z295 u72 72),Z4070,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1148,(R Z5069 u56 56),Z1148,Z1148⟩,⟨(R (R Z2032 u38 38) u56 56),Z6944,(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,⟨(R u121 Z2981 121),(R (R Z7743 u47 47) u111 111),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z650,Z4450,Z650,Z650⟩,⟨(R u27 Z1397 27),(R Z5348 u56 56),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2273 108),Z7083,(R u108 Z2273 108),(R u108 Z2273 108)⟩,(R (R Z3262 u111 111) u123 123)⟩,⟨⟨(R Z775 u111 111),(R (R Z4745 u8 8) u72 72),(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1539,Z5661,Z1539,Z1539⟩,⟨(R u52 Z2554 52),Z7356,(R u52 Z2554 52),(R u52 Z2554 52)⟩,Z3432⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3814,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z985,(R (R Z4853 u8 8) u72 72),Z985,Z985⟩,⟨(R u99 Z1811 99),(R (R Z6816 u21 21) u85 85),(R u99 Z1811 99),(R u99 Z1811 99)⟩,⟨Z2845,(R (R Z7572 u21 21) u85 85),Z2845,Z2845⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z4150,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1199,Z5115,Z1199,Z1199⟩,⟨(R u121 Z2100 121),(R (R Z6965 u21 21) u85 85),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z3138 121),(R (R Z7835 u47 47) u111 111),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z675,Z4526,Z675,Z675⟩,⟨(R u91 Z1430 91),Z5397,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2342,(R (R Z7106 u21 21) u85 85),Z2342,Z2342⟩,Z3296⟩,⟨⟨Z806,(R (R Z4762 u8 8) u72 72),Z806,Z806⟩,⟨(R u27 Z1558 27),Z5755,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2594,(R (R Z7413 u21 21) u85 85),Z2594,Z2594⟩,Z3493⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3868,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R Z1037 u116 116),(R (R (R Z4872 u8 8) u56 56) u72 72),(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u108 (R u99 Z1853 99) 108),(R (R Z6869 u47 47) u111 111),(R u108 (R u99 Z1853 99) 108),(R u108 (R u99 Z1853 99) 108)⟩,⟨(R Z2906 u116 116),(R (R Z7596 u21 21) u85 85),(R Z2906 u116 116),(R Z2906 u116 116)⟩⟩,⟨⟨(R u27 Z518 27),Z4254,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1238,Z5150,Z1238,Z1238⟩,⟨(R u108 Z2155 108),Z6995,(R u108 Z2155 108),(R u108 Z2155 108)⟩,Z3183⟩,⟨⟨Z691,(R Z4606 u56 56),Z691,Z691⟩,⟨Z1500,Z5436,Z1500,Z1500⟩,⟨Z2377,(R (R Z7158 u47 47) u111 111),Z2377,Z2377⟩,Z3315⟩,⟨⟨(R u65 Z859 65),(R (R Z4788 u8 8) u72 72),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u91 Z1598 91),Z5840,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R (R u52 Z2670 52) u56 56),(R (R Z7448 u47 47) u111 111),(R (R u52 Z2670 52) u56 56),(R (R u52 Z2670 52) u56 56)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3661,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z920,(R (R Z4810 u8 8) u72 72),Z920,Z920⟩,⟨Z1647,Z6715,Z1647,Z1647⟩,⟨(R (R Z2779 u38 38) u56 56),(R (R Z7499 u21 21) u85 85),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),(R (R Z4010 u8 8) u72 72),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1135,(R (R (R Z4898 u8 8) u56 56) u72 72),Z1135,Z1135⟩,⟨(R u101 Z1935 101),Z6924,(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨(R u57 Z2951 57),Z7646,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z608,Z4370,Z608,Z608⟩,⟨(R (R Z1358 u74 74) u89 89),Z5202,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨(R u108 Z2261 108),Z7057,(R u108 Z2261 108),(R u108 Z2261 108)⟩,Z3209⟩,⟨⟨(R Z747 u47 47),Z4702,(R Z747 u47 47),(R Z747 u47 47)⟩,⟨Z1520,Z5507,Z1520,Z1520⟩,⟨(R u108 Z2480 108),(R (R Z7322 u21 21) u85 85),(R u108 Z2480 108),(R u108 Z2480 108)⟩,Z3380⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3746,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z936,(R (R Z4837 u8 8) u72 72),Z936,Z936⟩,⟨(R Z1734 u38 38),Z6794,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2800,Z7540,Z2800,Z2800⟩⟩,⟨⟨Z300,Z4090,Z300,Z300⟩,⟨(R Z1174 u21 21),Z5079,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),Z6948,(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,⟨(R (R Z3075 u44 44) u59 59),Z7758,(R (R Z3075 u44 44) u59 59),(R (R Z3075 u44 44) u59 59)⟩⟩,⟨⟨Z657,Z4466,Z657,Z657⟩,⟨(R u27 Z1401 27),Z5367,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u37 Z2285 37),(R (R Z7090 u47 47) u111 111),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3267⟩,⟨⟨Z780,(R (R Z4750 u8 8) u72 72),Z780,Z780⟩,⟨Z1543,Z5732,Z1543,Z1543⟩,⟨Z2573,Z7385,Z2573,Z2573⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3824,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u52 Z1002 52),(R (R Z4857 u8 8) u72 72),(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R u99 (R Z1815 u97 97) 99),Z6823,(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨(R Z2856 u103 103),(R (R Z7578 u21 21) u85 85),(R Z2856 u103 103),(R Z2856 u103 103)⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z4170,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨Z1203,Z5127,Z1203,Z1203⟩,⟨(R Z2112 u97 97),(R (R Z6970 u21 21) u85 85),(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨(R u121 Z3149 121),(R (R Z7847 u47 47) u111 111),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z679,Z4542,Z679,Z679⟩,⟨(R (R Z1469 u21 21) u25 25),(R Z5404 u56 56),(R (R Z1469 u21 21) u25 25),(R (R Z1469 u21 21) u25 25)⟩,⟨(R Z2351 u38 38),Z7115,(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3301⟩,⟨⟨Z813,(R (R Z4767 u8 8) u72 72),Z813,Z813⟩,⟨(R u27 Z1565 27),Z5774,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R (R Z2642 u116 116) u123 123),(R (R Z7420 u21 21) u85 85),(R (R Z2642 u116 116) u123 123),(R (R Z2642 u116 116) u123 123)⟩,Z3530⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3876,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R Z1041 u116 116),(R (R Z4876 u8 8) u72 72),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u108 Z1862 108),(R (R Z6875 u47 47) u111 111),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R Z2911 u116 116),(R (R Z7610 u21 21) u85 85),(R Z2911 u116 116),(R Z2911 u116 116)⟩⟩,⟨⟨(R u91 Z544 91),Z4278,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1248 u72 72),Z5159,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2170,Z7010,Z2170,Z2170⟩,Z3192⟩,⟨⟨Z705,Z4626,Z705,Z705⟩,⟨Z1504,Z5457,Z1504,Z1504⟩,⟨Z2381,(R (R Z7164 u47 47) u111 111),Z2381,Z2381⟩,Z3326⟩,⟨⟨Z883,(R (R Z4792 u8 8) u72 72),Z883,Z883⟩,⟨Z1621,(R Z5847 u56 56),Z1621,Z1621⟩,⟨(R u37 Z2708 37),(R (R Z7463 u47 47) u111 111),(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3613,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z901,(R (R Z4797 u8 8) u72 72),Z901,Z901⟩,⟨Z1629,Z5852,Z1629,Z1629⟩,⟨(R u101 Z2738 101),(R (R Z7480 u47 47) u111 111),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z183,Z3883,Z183,Z183⟩,⟨Z1109,(R (R (R Z4885 u8 8) u56 56) u72 72),Z1109,Z1109⟩,⟨(R (R u37 Z1888 37) u38 38),Z6889,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u121 Z2931 121),(R (R Z7622 u21 21) u85 85),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u91 Z555 91),Z4306,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R Z1253 u72 72),Z5175,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u108 Z2250 108),(R (R Z7022 u47 47) u111 111),(R u108 Z2250 108),(R u108 Z2250 108)⟩,Z3198⟩,⟨⟨Z713,Z4650,Z713,Z713⟩,⟨Z1509,(R Z5469 u56 56),Z1509,Z1509⟩,⟨Z2455,Z7296,Z2455,Z2455⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3690,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z925,(R (R Z4816 u8 8) u72 72),Z925,Z925⟩,⟨Z1652,Z6725,Z1652,Z1652⟩,⟨Z2786,(R (R Z7507 u47 47) u111 111),Z2786,Z2786⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R (R Z4030 u8 8) u72 72),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1140,(R (R Z4903 u8 8) u72 72),Z1140,Z1140⟩,⟨(R u101 Z1940 101),(R (R Z6933 u21 21) u85 85),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u121 Z2974 121),Z7675,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z618,Z4422,Z618,Z618⟩,⟨(R u91 Z1381 91),Z5282,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2266 108),Z7070,(R u108 Z2266 108),(R u108 Z2266 108)⟩,(R (R Z3237 u47 47) u59 59)⟩,⟨⟨Z758,Z4726,Z758,Z758⟩,⟨Z1530,Z5596,Z1530,Z1530⟩,⟨(R u121 Z2525 121),(R (R Z7330 u21 21) u85 85),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3760,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u91 Z970 91),(R (R Z4843 u8 8) u72 72),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R Z1759 u97 97),(R (R Z6806 u21 21) u85 85),(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨Z2805,(R (R Z7558 u47 47) u111 111),Z2805,Z2805⟩⟩,⟨⟨Z326,Z4114,Z326,Z326⟩,⟨Z1184,Z5086,Z1184,Z1184⟩,⟨(R (R Z2059 u72 72) u103 103),Z6956,(R (R Z2059 u72 72) u103 103),(R (R Z2059 u72 72) u103 103)⟩,⟨Z3105,(R (R Z7803 u47 47) u111 111),Z3105,Z3105⟩⟩,⟨⟨Z668,Z4486,Z668,Z668⟩,⟨(R u91 Z1423 91),Z5376,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u101 Z2322 101),(R (R Z7096 u21 21) u85 85),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3276⟩,⟨⟨Z790,(R (R Z4755 u8 8) u72 72),Z790,Z790⟩,⟨Z1548,Z5741,Z1548,Z1548⟩,⟨Z2586,Z7395,Z2586,Z2586⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3858,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1016,(R (R Z4862 u8 8) u72 72),Z1016,Z1016⟩,⟨(R u52 Z1834 52),(R (R Z6843 u47 47) u111 111),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨Z2893,(R (R Z7586 u21 21) u85 85),Z2893,Z2893⟩⟩,⟨⟨(R u10 Z478 10),Z4206,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R (R Z1226 u8 8) u56 56),Z5139,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u10 Z2136 10),(R (R Z6977 u47 47) u111 111),(R u10 Z2136 10),(R u10 Z2136 10)⟩,Z3173⟩,⟨⟨(R u10 Z684 10),Z4562,(R u10 Z684 10),(R u10 Z684 10)⟩,⟨Z1483,(R Z5413 u56 56),Z1483,Z1483⟩,⟨Z2359,Z7126,Z2359,Z2359⟩,Z3308⟩,⟨⟨(R Z824 u72 72),(R (R Z4777 u8 8) u72 72),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u91 Z1585 91),Z5780,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u52 Z2656 52),(R (R Z7429 u47 47) u111 111),(R u52 Z2656 52),(R u52 Z2656 52)⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3620,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z909,(R (R Z4802 u8 8) u72 72),Z909,Z909⟩,⟨Z1640,Z5860,Z1640,Z1640⟩,⟨Z2760,(R (R Z7489 u21 21) u85 85),Z2760,Z2760⟩⟩,⟨⟨(R Z190 u72 72),(R (R Z3982 u8 8) u72 72),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1113,(R (R Z4889 u8 8) u72 72),Z1113,Z1113⟩,⟨(R u101 Z1901 101),Z6898,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 Z2940 121),(R (R Z7630 u21 21) u85 85),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z565,Z4342,Z565,Z565⟩,⟨Z1344,Z5181,Z1344,Z1344⟩,⟨(R u108 Z2254 108),(R (R Z7028 u47 47) u111 111),(R u108 Z2254 108),(R u108 Z2254 108)⟩,Z3202⟩,⟨⟨(R Z720 u74 74),Z4666,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1513,(R Z5490 u56 56),Z1513,Z1513⟩,⟨(R u108 Z2473 108),Z7309,(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3357⟩⟩,⟨⟨⟨Z35,Z3696,Z35,Z35⟩,⟨Z929,(R (R Z4825 u8 8) u72 72),Z929,Z929⟩,⟨Z1656,(R (R Z6743 u47 47) u111 111),Z1656,Z1656⟩,⟨Z2793,Z7516,Z2793,Z2793⟩⟩,⟨⟨Z290,(R (R Z4046 u8 8) u72 72),Z290,Z290⟩,⟨(R Z1144 u85 85),Z4969,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u37 Z1974 37),Z6940,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2978 121),Z7696,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z645,Z4438,Z645,Z645⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z5341,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨(R u108 Z2270 108),Z7079,(R u108 Z2270 108),(R u108 Z2270 108)⟩,(R (R Z3258 u111 111) u123 123)⟩,⟨⟨(R Z772 u111 111),(R (R Z4740 u8 8) u72 72),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1536,(R Z5634 u56 56),Z1536,Z1536⟩,⟨Z2541,Z7343,Z2541,Z2541⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3810,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u91 Z979 91),(R (R Z4848 u8 8) u72 72),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R Z1763 u97 97),(R (R Z6812 u21 21) u85 85),(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨Z2837,(R (R Z7567 u21 21) u85 85),Z2837,Z2837⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4138,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R Z1196 u85 85),(R Z5098 u56 56),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u57 Z2067 57),(R (R Z6960 u21 21) u85 85),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z3132 121),(R (R Z7810 u47 47) u111 111),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u10 Z672 10),Z4514,(R u10 Z672 10),(R u10 Z672 10)⟩,⟨(R u91 Z1427 91),Z5383,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2336,(R (R (R (R Z7102 u21 21) u47 47) u85 85) u111 111),Z2336,Z2336⟩,Z3291⟩,⟨⟨(R Z801 u8 8),(R (R Z4759 u8 8) u72 72),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1552,Z5750,Z1552,Z1552⟩,⟨(R Z2590 u116 116),Z7408,(R Z2590 u116 116),(R Z2590 u116 116)⟩,Z3475⟩⟩,⟨⟨⟨Z141,Z3862,Z141,Z141⟩,⟨Z1027,(R (R Z4867 u8 8) u72 72),Z1027,Z1027⟩,⟨(R u99 Z1848 99),(R (R Z6858 u47 47) u111 111),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2900,(R (R (R (R Z7592 u21 21) u47 47) u85 85) u111 111),Z2900,Z2900⟩⟩,⟨⟨(R u10 Z484 10),Z4234,(R u10 Z484 10),(R u10 Z484 10)⟩,⟨Z1232,Z5145,Z1232,Z1232⟩,⟨(R u108 Z2145 108),Z6986,(R u108 Z2145 108),(R u108 Z2145 108)⟩,Z3180⟩,⟨⟨(R u10 Z688 10),Z4594,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨(R Z1496 u89 89),(R Z5427 u56 56),(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨Z2371,Z7136,Z2371,Z2371⟩,Z3312⟩,⟨⟨(R Z828 u72 72),(R (R Z4784 u8 8) u72 72),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u91 Z1592 91),Z5796,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u52 Z2663 52),(R (R Z7439 u47 47) u111 111),(R u52 Z2663 52),(R u52 Z2663 52)⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3637,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z914,(R (R Z4806 u8 8) u72 72),Z914,Z914⟩,⟨Z1644,(R Z5869 u56 56),Z1644,Z1644⟩,⟨(R (R Z2776 u38 38) u56 56),(R (R Z7495 u21 21) u85 85),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),(R (R Z3998 u8 8) u72 72),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1132,(R (R Z4893 u8 8) u72 72),Z1132,Z1132⟩,⟨(R u101 Z1932 101),(R (R Z6919 u21 21) u85 85),(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨(R u57 Z2947 57),(R (R Z7638 u47 47) u111 111),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z596,Z4358,Z596,Z596⟩,⟨(R Z1355 u89 89),(R Z5189 u56 56),(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u108 Z2258 108),Z7054,(R u108 Z2258 108),(R u108 Z2258 108)⟩,Z3206⟩,⟨⟨Z724,Z4682,Z724,Z724⟩,⟨Z1517,(R Z5503 u56 56),Z1517,Z1517⟩,⟨Z2477,Z7319,Z2477,Z2477⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3742,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z933,(R (R Z4831 u8 8) u72 72),Z933,Z933⟩,⟨Z1712,Z6782,Z1712,Z1712⟩,⟨Z2797,Z7525,Z2797,Z2797⟩⟩,⟨⟨(R Z296 u72 72),Z4078,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1156,Z5073,Z1156,Z1156⟩,⟨(R (R Z2033 u8 8) u38 38),Z6945,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u121 Z2982 121),Z7747,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z651,(R Z4454 u56 56),Z651,Z651⟩,⟨(R u27 Z1398 27),Z5352,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2274 108),Z7084,(R u108 Z2274 108),(R u108 Z2274 108)⟩,(R (R Z3263 u111 111) u123 123)⟩,⟨⟨(R Z776 u111 111),(R (R (R Z4747 u8 8) u56 56) u72 72),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1540,Z5674,Z1540,Z1540⟩,⟨(R u52 Z2555 52),(R (R Z7357 u47 47) u111 111),(R u52 Z2555 52),(R u52 Z2555 52)⟩,Z3434⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3816,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z989,(R (R Z4854 u8 8) u72 72),Z989,Z989⟩,⟨(R (R u99 (R Z1812 u97 97) 99) u103 103),(R (R Z6817 u21 21) u85 85),(R (R u99 (R Z1812 u97 97) 99) u103 103),(R (R u99 (R Z1812 u97 97) 99) u103 103)⟩,⟨Z2850,(R (R (R (R Z7573 u21 21) u47 47) u85 85) u111 111),Z2850,Z2850⟩⟩,⟨⟨(R u65 Z443 65),Z4154,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1200 u85 85),Z5116,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u121 Z2102 121),(R (R (R (R Z6966 u21 21) u47 47) u85 85) u111 111),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z3142 121),(R (R Z7836 u47 47) u111 111),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u10 Z676 10),Z4530,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨Z1446,(R Z5399 u56 56),Z1446,Z1446⟩,⟨Z2345,Z7108,Z2345,Z2345⟩,Z3297⟩,⟨⟨Z807,(R (R (R Z4764 u8 8) u56 56) u72 72),Z807,Z807⟩,⟨(R u27 Z1559 27),(R Z5757 u56 56),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u99 Z2632 99),(R (R Z7415 u21 21) u85 85),(R u99 Z2632 99),(R u99 Z2632 99)⟩,Z3495⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3873,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R Z1038 u116 116),(R (R Z4873 u8 8) u72 72),(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u108 Z1855 108),Z6871,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R Z2907 u116 116),(R (R Z7606 u21 21) u85 85),(R Z2907 u116 116),(R Z2907 u116 116)⟩⟩,⟨⟨(R u27 Z522 27),Z4262,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1240,Z5151,Z1240,Z1240⟩,⟨(R u108 Z2157 108),(R (R Z6996 u47 47) u111 111),(R u108 Z2157 108),(R u108 Z2157 108)⟩,Z3184⟩,⟨⟨Z699,Z4614,Z699,Z699⟩,⟨Z1501,Z5441,Z1501,Z1501⟩,⟨Z2378,Z7160,Z2378,Z2378⟩,Z3316⟩,⟨⟨(R u65 Z866 65),(R (R Z4789 u8 8) u72 72),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1603,Z5841,Z1603,Z1603⟩,⟨(R (R u52 Z2673 52) u56 56),Z7450,(R (R u52 Z2673 52) u56 56),(R (R u52 Z2673 52) u56 56)⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3663,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z921,(R (R Z4811 u8 8) u72 72),Z921,Z921⟩,⟨Z1648,(R (R Z6718 u21 21) u85 85),Z1648,Z1648⟩,⟨Z2780,(R (R Z7500 u21 21) u85 85),Z2780,Z2780⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),(R (R Z4014 u8 8) u72 72),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1136,(R (R (R Z4899 u8 8) u56 56) u72 72),Z1136,Z1136⟩,⟨(R u101 Z1936 101),Z6926,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u57 Z2952 57),(R (R Z7647 u47 47) u111 111),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u108 Z609 108),Z4386,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u27 Z1363 27),Z5216,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2262 108),(R (R Z7063 u47 47) u111 111),(R u108 Z2262 108),(R u108 Z2262 108)⟩,Z3210⟩,⟨⟨Z751,(R Z4710 u56 56),Z751,Z751⟩,⟨Z1526,Z5508,Z1526,Z1526⟩,⟨Z2481,(R (R Z7324 u21 21) u85 85),Z2481,Z2481⟩,Z3382⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3747,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨(R u27 Z941 27),(R (R Z4838 u8 8) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R Z1735 u38 38),Z6795,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2801,(R (R Z7541 u47 47) u111 111),Z2801,Z2801⟩⟩,⟨⟨(R Z321 u8 8),Z4094,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1180,Z5081,Z1180,Z1180⟩,⟨Z2049,Z6949,Z2049,Z2049⟩,⟨(R u108 Z3090 108),(R (R Z7760 u47 47) u111 111),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z660,Z4470,Z660,Z660⟩,⟨(R u27 Z1403 27),(R Z5369 u56 56),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u101 Z2307 101),Z7092,(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3268⟩,⟨⟨Z783,(R (R Z4751 u8 8) u72 72),Z783,Z783⟩,⟨Z1544,(R Z5734 u56 56),Z1544,Z1544⟩,⟨Z2574,Z7387,Z2574,Z2574⟩,Z3449⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3830,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u52 Z1005 52),(R (R Z4858 u8 8) u72 72),(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R (R u99 (R Z1817 u97 97) 99) u103 103),(R (R Z6824 u47 47) u111 111),(R (R u99 (R Z1817 u97 97) 99) u103 103),(R (R u99 (R Z1817 u97 97) 99) u103 103)⟩,⟨(R Z2858 u103 103),(R (R Z7580 u21 21) u85 85),(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨(R u10 Z463 10),(R Z4174 u56 56),(R u10 Z463 10),(R u10 Z463 10)⟩,⟨Z1206,(R Z5134 u56 56),Z1206,Z1206⟩,⟨Z2117,Z6971,Z2117,Z2117⟩,⟨(R u121 Z3150 121),(R (R Z7848 u47 47) u111 111),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z680,Z4546,Z680,Z680⟩,⟨(R Z1470 u25 25),Z5405,(R Z1470 u25 25),(R Z1470 u25 25)⟩,⟨(R Z2353 u38 38),Z7116,(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3302⟩,⟨⟨Z815,(R (R Z4768 u8 8) u72 72),Z815,Z815⟩,⟨(R u27 Z1566 27),(R Z5775 u56 56),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u52 Z2649 52),(R (R Z7421 u21 21) u85 85),(R u52 Z2649 52),(R u52 Z2649 52)⟩,Z3531⟩⟩,⟨⟨⟨Z175,Z3879,Z175,Z175⟩,⟨Z1095,(R (R Z4880 u8 8) u72 72),Z1095,Z1095⟩,⟨(R u37 Z1879 37),(R (R Z6876 u47 47) u111 111),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u57 Z2915 57),(R (R Z7611 u21 21) u85 85),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u91 Z546 91),Z4286,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1249,Z5162,Z1249,Z1249⟩,⟨(R (R (R Z2194 u35 35) u44 44) u59 59),(R (R Z7011 u47 47) u111 111),(R (R (R Z2194 u35 35) u44 44) u59 59),(R (R (R Z2194 u35 35) u44 44) u59 59)⟩,Z3193⟩,⟨⟨Z706,Z4630,Z706,Z706⟩,⟨Z1505,Z5458,Z1505,Z1505⟩,⟨Z2435,(R (R Z7165 u47 47) u111 111),Z2435,Z2435⟩,Z3331⟩,⟨⟨Z887,(R (R Z4793 u8 8) u72 72),Z887,Z887⟩,⟨Z1622,(R Z5848 u56 56),Z1622,Z1622⟩,⟨(R u37 Z2714 37),Z7467,(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3615,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z904,(R (R Z4798 u8 8) u72 72),Z904,Z904⟩,⟨Z1634,(R Z5853 u56 56),Z1634,Z1634⟩,⟨(R u101 Z2740 101),(R (R Z7481 u47 47) u111 111),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z187,Z3886,Z187,Z187⟩,⟨Z1110,(R (R Z4886 u8 8) u72 72),Z1110,Z1110⟩,⟨(R u101 Z1891 101),Z6890,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u121 Z2932 121),(R (R (R (R Z7624 u21 21) u47 47) u85 85) u111 111),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4310,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1307,Z5177,Z1307,Z1307⟩,⟨(R u108 Z2251 108),Z7024,(R u108 Z2251 108),(R u108 Z2251 108)⟩,Z3199⟩,⟨⟨Z717,Z4654,Z717,Z717⟩,⟨Z1510,Z5471,Z1510,Z1510⟩,⟨(R (R Z2457 u44 44) u47 47),Z7297,(R (R Z2457 u44 44) u47 47),(R (R Z2457 u44 44) u47 47)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3691,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z926,(R (R Z4819 u8 8) u72 72),Z926,Z926⟩,⟨Z1653,(R (R Z6726 u47 47) u111 111),Z1653,Z1653⟩,⟨Z2790,Z7509,Z2790,Z2790⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R (R (R Z4034 u8 8) u56 56) u72 72),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1141,Z4905,Z1141,Z1141⟩,⟨(R u101 Z1941 101),Z6934,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u121 Z2975 121),(R (R Z7679 u47 47) u111 111),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z621,Z4426,Z621,Z621⟩,⟨(R u91 Z1387 91),Z5314,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2267 108),Z7071,(R u108 Z2267 108),(R u108 Z2267 108)⟩,Z3239⟩,⟨⟨Z761,Z4730,Z761,Z761⟩,⟨Z1532,(R Z5604 u56 56),Z1532,Z1532⟩,⟨(R u121 Z2529 121),Z7332,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3762,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u91 Z971 91),(R (R (R Z4845 u8 8) u56 56) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1760 u97 97),(R (R Z6807 u21 21) u85 85),(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨Z2806,(R (R Z7559 u47 47) u111 111),Z2806,Z2806⟩⟩,⟨⟨Z343,Z4118,Z343,Z343⟩,⟨Z1193,Z5089,Z1193,Z1193⟩,⟨(R (R Z2060 u72 72) u103 103),Z6957,(R (R Z2060 u72 72) u103 103),(R (R Z2060 u72 72) u103 103)⟩,⟨(R u57 Z3106 57),Z7806,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z669,Z4502,Z669,Z669⟩,⟨(R u91 Z1424 91),Z5377,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2325 u111 111),(R (R Z7097 u21 21) u85 85),(R Z2325 u111 111),(R Z2325 u111 111)⟩,Z3277⟩,⟨⟨Z796,(R (R Z4756 u8 8) u72 72),Z796,Z796⟩,⟨Z1549,(R Z5747 u56 56),Z1549,Z1549⟩,⟨Z2587,(R (R Z7398 u21 21) u85 85),Z2587,Z2587⟩,Z3470⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3859,(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨Z1018,(R (R (R Z4864 u8 8) u56 56) u72 72),Z1018,Z1018⟩,⟨(R u52 Z1837 52),Z6846,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨Z2894,(R (R Z7587 u21 21) u85 85),Z2894,Z2894⟩⟩,⟨⟨(R u10 Z480 10),Z4210,(R u10 Z480 10),(R u10 Z480 10)⟩,⟨(R (R Z1227 u8 8) u56 56),Z5141,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u10 Z2137 10),Z6979,(R u10 Z2137 10),(R u10 Z2137 10)⟩,Z3174⟩,⟨⟨Z685,Z4582,Z685,Z685⟩,⟨Z1489,Z5415,Z1489,Z1489⟩,⟨Z2362,Z7131,Z2362,Z2362⟩,Z3309⟩,⟨⟨(R Z825 u72 72),(R (R (R Z4780 u8 8) u56 56) u72 72),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u91 Z1586 91),(R Z5783 u56 56),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u52 Z2657 52),Z7432,(R u52 Z2657 52),(R u52 Z2657 52)⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3632,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z910,(R (R Z4803 u8 8) u72 72),Z910,Z910⟩,⟨Z1641,Z5861,Z1641,Z1641⟩,⟨Z2762,(R (R Z7490 u21 21) u85 85),Z2762,Z2762⟩⟩,⟨⟨Z191,(R (R Z3986 u8 8) u72 72),Z191,Z191⟩,⟨Z1114,(R (R (R Z4890 u8 8) u56 56) u72 72),Z1114,Z1114⟩,⟨(R u101 Z1902 101),Z6899,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u121 Z2942 121),(R (R Z7631 u21 21) u85 85),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u10 Z567 10),Z4346,(R u10 Z567 10),(R u10 Z567 10)⟩,⟨Z1348,(R Z5183 u56 56),Z1348,Z1348⟩,⟨(R u108 Z2255 108),(R (R Z7029 u47 47) u111 111),(R u108 Z2255 108),(R u108 Z2255 108)⟩,Z3203⟩,⟨⟨Z721,Z4670,Z721,Z721⟩,⟨Z1514,Z5492,Z1514,Z1514⟩,⟨(R u108 Z2474 108),Z7312,(R u108 Z2474 108),(R u108 Z2474 108)⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3710,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z930,(R (R Z4826 u8 8) u72 72),Z930,Z930⟩,⟨Z1657,Z6773,Z1657,Z1657⟩,⟨Z2794,(R (R Z7517 u47 47) u111 111),Z2794,Z2794⟩⟩,⟨⟨Z293,Z4058,Z293,Z293⟩,⟨(R Z1145 u85 85),(R Z5017 u56 56),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z2011,(R (R Z6941 u47 47) u111 111),Z2011,Z2011⟩,⟨(R u121 Z2979 121),(R (R Z7725 u47 47) u111 111),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z647,Z4442,Z647,Z647⟩,⟨Z1394,Z5345,Z1394,Z1394⟩,⟨(R u108 Z2271 108),Z7080,(R u108 Z2271 108),(R u108 Z2271 108)⟩,(R Z3259 u123 123)⟩,⟨⟨(R Z773 u111 111),(R (R Z4741 u8 8) u72 72),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1537,(R Z5647 u56 56),Z1537,Z1537⟩,⟨(R u52 Z2544 52),Z7347,(R u52 Z2544 52),(R u52 Z2544 52)⟩,Z3417⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3811,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R u91 Z980 91),(R (R Z4849 u8 8) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u99 Z1799 99),(R (R (R (R Z6813 u21 21) u47 47) u85 85) u111 111),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨Z2839,(R (R Z7568 u21 21) u85 85),Z2839,Z2839⟩⟩,⟨⟨(R Z352 u103 103),Z4142,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R Z1197 u85 85),Z5099,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u121 Z2093 121),(R (R Z6961 u21 21) u85 85),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z3136 121),(R (R Z7811 u47 47) u111 111),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z673,Z4518,Z673,Z673⟩,⟨(R u91 Z1428 91),(R Z5386 u56 56),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2339,(R (R Z7104 u21 21) u85 85),Z2339,Z2339⟩,Z3293⟩,⟨⟨(R Z803 u8 8),(R (R Z4760 u8 8) u72 72),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1553,Z5751,Z1553,Z1553⟩,⟨(R Z2591 u116 116),(R (R Z7411 u21 21) u85 85),(R Z2591 u116 116),(R Z2591 u116 116)⟩,Z3489⟩⟩,⟨⟨⟨Z161,Z3863,Z161,Z161⟩,⟨Z1029,(R (R Z4869 u8 8) u72 72),Z1029,Z1029⟩,⟨(R u108 (R u99 Z1849 99) 108),Z6861,(R u108 (R u99 Z1849 99) 108),(R u108 (R u99 Z1849 99) 108)⟩,⟨Z2901,(R (R Z7594 u21 21) u85 85),Z2901,Z2901⟩⟩,⟨⟨(R u10 Z485 10),Z4242,(R u10 Z485 10),(R u10 Z485 10)⟩,⟨Z1234,Z5147,Z1234,Z1234⟩,⟨Z2148,Z6989,Z2148,Z2148⟩,Z3181⟩,⟨⟨(R u10 Z689 10),Z4598,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R (R Z1498 u85 85) u89 89),Z5431,(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,⟨Z2374,Z7146,Z2374,Z2374⟩,Z3313⟩,⟨⟨(R Z829 u72 72),(R (R Z4786 u8 8) u72 72),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u91 Z1596 91),(R Z5803 u56 56),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u52 Z2667 52),Z7445,(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3639,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z916,(R (R Z4807 u8 8) u72 72),Z916,Z916⟩,⟨Z1645,(R Z5870 u56 56),Z1645,Z1645⟩,⟨(R (R Z2777 u38 38) u56 56),(R (R (R (R Z7496 u21 21) u47 47) u85 85) u111 111),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),(R (R Z4002 u8 8) u72 72),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1133,(R (R (R Z4894 u8 8) u56 56) u72 72),Z1133,Z1133⟩,⟨(R u101 Z1933 101),Z6921,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨(R u57 Z2949 57),Z7640,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u108 Z598 108),Z4362,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R (R Z1356 u74 74) u89 89),Z5191,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u108 Z2259 108),(R (R Z7055 u21 21) u85 85),(R u108 Z2259 108),(R u108 Z2259 108)⟩,Z3207⟩,⟨⟨Z726,Z4686,Z726,Z726⟩,⟨Z1518,(R Z5505 u56 56),Z1518,Z1518⟩,⟨(R u108 Z2478 108),(R (R Z7320 u21 21) u85 85),(R u108 Z2478 108),(R u108 Z2478 108)⟩,Z3376⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3743,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨Z934,(R (R (R Z4834 u8 8) u56 56) u72 72),Z934,Z934⟩,⟨Z1726,(R (R Z6788 u47 47) u111 111),Z1726,Z1726⟩,⟨Z2798,(R (R Z7526 u47 47) u111 111),Z2798,Z2798⟩⟩,⟨⟨(R Z297 u72 72),Z4082,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1158,Z5076,Z1158,Z1158⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R Z6946 u21 21) u85 85),(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,⟨Z2998,(R (R Z7754 u47 47) u111 111),Z2998,Z2998⟩⟩,⟨⟨Z654,Z4458,Z654,Z654⟩,⟨(R u27 Z1399 27),Z5354,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2275 108),Z7085,(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3264⟩,⟨⟨Z777,(R (R Z4748 u8 8) u72 72),Z777,Z777⟩,⟨Z1541,Z5677,Z1541,Z1541⟩,⟨(R u52 Z2557 52),(R (R Z7372 u47 47) u111 111),(R u52 Z2557 52),(R u52 Z2557 52)⟩,Z3441⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3817,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u52 Z999 52),(R (R (R Z4855 u8 8) u56 56) u72 72),(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R (R u99 (R Z1813 u97 97) 99) u103 103),Z6819,(R (R u99 (R Z1813 u97 97) 99) u103 103),(R (R u99 (R Z1813 u97 97) 99) u103 103)⟩,⟨(R Z2853 u103 103),(R (R Z7575 u21 21) u85 85),(R Z2853 u103 103),(R Z2853 u103 103)⟩⟩,⟨⟨(R u65 Z447 65),Z4162,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1201,(R Z5123 u56 56),Z1201,Z1201⟩,⟨(R u121 Z2106 121),(R (R Z6968 u21 21) u85 85),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z3143 121),Z7842,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u10 Z677 10),Z4534,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨Z1447,Z5401,Z1447,Z1447⟩,⟨Z2348,Z7112,Z2348,Z2348⟩,Z3299⟩,⟨⟨Z809,(R (R Z4765 u8 8) u72 72),Z809,Z809⟩,⟨(R u27 Z1560 27),Z5768,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u99 Z2636 99),(R (R Z7417 u21 21) u85 85),(R u99 Z2636 99),(R u99 Z2636 99)⟩,Z3496⟩⟩,⟨⟨⟨Z165,Z3874,Z165,Z165⟩,⟨(R Z1039 u116 116),(R (R Z4874 u8 8) u72 72),(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z1857,Z6872,Z1857,Z1857⟩,⟨(R Z2908 u116 116),(R (R (R (R Z7607 u21 21) u47 47) u85 85) u111 111),(R Z2908 u116 116),(R Z2908 u116 116)⟩⟩,⟨⟨(R u27 Z531 27),Z4266,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1242,(R Z5153 u56 56),Z1242,Z1242⟩,⟨Z2160,Z6998,Z2160,Z2160⟩,Z3186⟩,⟨⟨Z700,Z4618,Z700,Z700⟩,⟨Z1502,Z5443,Z1502,Z1502⟩,⟨Z2379,Z7161,Z2379,Z2379⟩,Z3317⟩,⟨⟨(R u65 Z872 65),(R (R Z4790 u8 8) u72 72),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1606,Z5842,Z1606,Z1606⟩,⟨Z2700,Z7452,Z2700,Z2700⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3668,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z922,(R (R Z4812 u8 8) u72 72),Z922,Z922⟩,⟨Z1649,Z6719,Z1649,Z1649⟩,⟨Z2781,Z7501,Z2781,Z2781⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),(R (R Z4018 u8 8) u72 72),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1137,(R (R (R Z4900 u8 8) u56 56) u72 72),Z1137,Z1137⟩,⟨(R u101 Z1937 101),(R (R Z6927 u47 47) u111 111),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u57 Z2953 57),Z7649,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u108 Z610 108),Z4390,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z5258,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨(R u108 Z2263 108),Z7067,(R u108 Z2263 108),(R u108 Z2263 108)⟩,Z3211⟩,⟨⟨Z752,(R Z4714 u56 56),Z752,Z752⟩,⟨Z1527,(R Z5582 u56 56),Z1527,Z1527⟩,⟨(R Z2485 u111 111),(R (R Z7326 u21 21) u85 85),(R Z2485 u111 111),(R Z2485 u111 111)⟩,Z3384⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z3749,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,⟨(R u27 Z945 27),(R (R Z4839 u8 8) u72 72),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z1737 u38 38),Z6800,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2802,(R (R Z7552 u47 47) u111 111),Z2802,Z2802⟩⟩,⟨⟨(R Z322 u8 8),Z4098,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1181,Z5082,Z1181,Z1181⟩,⟨Z2051,Z6951,Z2051,Z2051⟩,⟨(R u108 Z3094 108),(R (R Z7761 u47 47) u111 111),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z663,Z4474,Z663,Z663⟩,⟨(R u27 Z1404 27),Z5370,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u101 Z2310 101),Z7093,(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3270⟩,⟨⟨Z784,(R (R Z4752 u8 8) u72 72),Z784,Z784⟩,⟨Z1545,Z5735,Z1545,Z1545⟩,⟨Z2577,(R (R Z7389 u47 47) u111 111),Z2577,Z2577⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3833,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u52 Z1008 52),(R (R Z4859 u8 8) u72 72),(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨Z1818,Z6826,Z1818,Z1818⟩,⟨Z2887,(R (R Z7582 u21 21) u85 85),Z2887,Z2887⟩⟩,⟨⟨(R u10 Z471 10),Z4178,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨Z1212,Z5135,Z1212,Z1212⟩,⟨Z2122,Z6972,Z2122,Z2122⟩,Z3155⟩,⟨⟨Z681,Z4550,Z681,Z681⟩,⟨(R (R Z1472 u21 21) u25 25),(R Z5408 u56 56),(R (R Z1472 u21 21) u25 25),(R (R Z1472 u21 21) u25 25)⟩,⟨(R Z2354 u38 38),Z7118,(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3303⟩,⟨⟨Z816,(R (R Z4769 u8 8) u72 72),Z816,Z816⟩,⟨(R u27 Z1570 27),Z5776,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u52 Z2650 52),Z7424,(R u52 Z2650 52),(R u52 Z2650 52)⟩,Z3539⟩⟩,⟨⟨⟨Z176,Z3880,Z176,Z176⟩,⟨Z1106,(R (R Z4881 u8 8) u72 72),Z1106,Z1106⟩,⟨(R u37 Z1880 37),(R (R Z6877 u47 47) u111 111),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u57 Z2917 57),(R (R (R (R Z7618 u21 21) u47 47) u85 85) u111 111),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u91 Z548 91),Z4290,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R Z1250 u72 72),Z5163,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u108 (R u99 Z2198 99) 108),Z7013,(R u108 (R u99 Z2198 99) 108),(R u108 (R u99 Z2198 99) 108)⟩,Z3194⟩,⟨⟨Z707,(R Z4634 u56 56),Z707,Z707⟩,⟨Z1506,Z5461,Z1506,Z1506⟩,⟨Z2449,(R (R Z7166 u47 47) u111 111),Z2449,Z2449⟩,Z3333⟩,⟨⟨Z894,(R (R Z4794 u8 8) u72 72),Z894,Z894⟩,⟨Z1626,(R Z5849 u56 56),Z1626,Z1626⟩,⟨(R u101 Z2729 101),(R (R Z7474 u47 47) u111 111),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3616,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z905,(R (R Z4800 u8 8) u72 72),Z905,Z905⟩,⟨Z1635,Z5854,Z1635,Z1635⟩,⟨Z2753,(R (R Z7482 u47 47) u111 111),Z2753,Z2753⟩⟩,⟨⟨(R Z188 u72 72),(R (R Z3974 u8 8) u72 72),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1111,(R (R Z4887 u8 8) u72 72),Z1111,Z1111⟩,⟨(R u101 Z1892 101),Z6895,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u121 Z2933 121),(R (R (R (R Z7625 u21 21) u47 47) u85 85) u111 111),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u91 Z558 91),Z4318,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u10 Z1324 10),(R Z5179 u56 56),(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R u108 Z2252 108),Z7025,(R u108 Z2252 108),(R u108 Z2252 108)⟩,Z3200⟩,⟨⟨(R Z718 u74 74),(R Z4658 u56 56),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1511,(R Z5477 u56 56),Z1511,Z1511⟩,⟨(R (R Z2458 u44 44) u47 47),Z7301,(R (R Z2458 u44 44) u47 47),(R (R Z2458 u44 44) u47 47)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3692,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z927,(R (R (R Z4822 u8 8) u56 56) u72 72),Z927,Z927⟩,⟨Z1654,(R (R Z6735 u21 21) u85 85),Z1654,Z1654⟩,⟨Z2791,Z7512,Z2791,Z2791⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),(R (R Z4038 u8 8) u72 72),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R Z1142 u85 85),Z4911,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u37 Z1961 37),Z6935,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u121 Z2976 121),(R (R Z7680 u47 47) u111 111),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z640,Z4430,Z640,Z640⟩,⟨(R u91 Z1388 91),Z5317,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2268 108),Z7076,(R u108 Z2268 108),(R u108 Z2268 108)⟩,Z3246⟩,⟨⟨Z764,(R (R Z4733 u8 8) u72 72),Z764,Z764⟩,⟨Z1533,Z5606,Z1533,Z1533⟩,⟨(R u121 Z2532 121),Z7337,(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3763,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u91 Z973 91),(R (R Z4846 u8 8) u72 72),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R Z1761 u97 97),(R (R Z6808 u21 21) u85 85),(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R Z2829 u56 56),(R (R Z7560 u47 47) u111 111),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4126,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1194,Z5090,Z1194,Z1194⟩,⟨(R (R Z2061 u72 72) u103 103),Z6958,(R (R Z2061 u72 72) u103 103),(R (R Z2061 u72 72) u103 103)⟩,⟨(R u57 Z3112 57),Z7807,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z670,Z4506,Z670,Z670⟩,⟨(R u91 Z1425 91),(R Z5378 u56 56),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2329,(R (R Z7099 u21 21) u85 85),Z2329,Z2329⟩,Z3280⟩,⟨⟨(R Z798 u8 8),(R (R Z4757 u8 8) u72 72),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1550,(R Z5748 u56 56),Z1550,Z1550⟩,⟨(R Z2588 u116 116),Z7401,(R Z2588 u116 116),(R Z2588 u116 116)⟩,Z3471⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3860,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨Z1021,(R (R Z4865 u8 8) u72 72),Z1021,Z1021⟩,⟨(R u99 Z1845 99),Z6847,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨Z2895,(R (R Z7589 u21 21) u85 85),Z2895,Z2895⟩⟩,⟨⟨(R u10 Z481 10),Z4222,(R u10 Z481 10),(R u10 Z481 10)⟩,⟨Z1229,Z5142,Z1229,Z1229⟩,⟨(R Z2138 u44 44),Z6980,(R Z2138 u44 44),(R Z2138 u44 44)⟩,Z3175⟩,⟨⟨Z686,Z4586,Z686,Z686⟩,⟨(R (R Z1494 u85 85) u89 89),Z5416,(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,⟨Z2365,(R (R Z7132 u47 47) u111 111),Z2365,Z2365⟩,Z3310⟩,⟨⟨Z826,(R (R Z4781 u8 8) u72 72),Z826,Z826⟩,⟨(R u91 Z1590 91),(R Z5784 u56 56),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u52 Z2661 52),Z7434,(R u52 Z2661 52),(R u52 Z2661 52)⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3633,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z911,(R (R Z4804 u8 8) u72 72),Z911,Z911⟩,⟨Z1642,Z5862,Z1642,Z1642⟩,⟨Z2771,(R (R Z7491 u21 21) u85 85),Z2771,Z2771⟩⟩,⟨⟨(R Z192 u72 72),(R (R Z3990 u8 8) u72 72),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1115,(R (R Z4891 u8 8) u72 72),Z1115,Z1115⟩,⟨(R u101 Z1903 101),Z6900,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R (R u121 (R Z2945 u89 89) 121) u123 123),Z7633,(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩⟩,⟨⟨(R u10 Z576 10),Z4350,(R u10 Z576 10),(R u10 Z576 10)⟩,⟨Z1351,(R Z5187 u56 56),Z1351,Z1351⟩,⟨(R u108 Z2256 108),(R (R Z7030 u47 47) u111 111),(R u108 Z2256 108),(R u108 Z2256 108)⟩,Z3204⟩,⟨⟨(R Z722 u74 74),Z4674,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1515,Z5493,Z1515,Z1515⟩,⟨Z2475,(R (R Z7315 u47 47) u111 111),Z2475,Z2475⟩,Z3372⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3716,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨Z931,(R (R Z4827 u8 8) u72 72),Z931,Z931⟩,⟨Z1658,(R (R Z6774 u47 47) u111 111),Z1658,Z1658⟩,⟨Z2795,Z7519,Z2795,Z2795⟩⟩,⟨⟨(R Z294 u72 72),Z4062,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R Z1146 u85 85),Z5067,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z2016,Z6943,Z2016,Z2016⟩,⟨(R u121 Z2980 121),Z7742,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z648,Z4446,Z648,Z648⟩,⟨(R u27 Z1395 27),Z5346,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2272 108),(R (R Z7082 u21 21) u85 85),(R u108 Z2272 108),(R u108 Z2272 108)⟩,(R (R Z3260 u111 111) u123 123)⟩,⟨⟨(R Z774 u111 111),(R (R Z4744 u8 8) u72 72),(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1538,(R Z5659 u56 56),Z1538,Z1538⟩,⟨(R u52 Z2553 52),Z7354,(R u52 Z2553 52),(R u52 Z2553 52)⟩,Z3420⟩⟩,⟨⟨⟨Z88,Z3813,Z88,Z88⟩,⟨(R u91 Z982 91),(R (R Z4852 u8 8) u72 72),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u99 Z1801 99),(R (R Z6815 u21 21) u85 85),(R u99 Z1801 99),(R u99 Z1801 99)⟩,⟨Z2841,(R (R Z7570 u21 21) u85 85),Z2841,Z2841⟩⟩,⟨⟨Z406,Z4146,Z406,Z406⟩,⟨(R Z1198 u85 85),Z5100,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u121 Z2096 121),(R (R Z6963 u21 21) u85 85),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z3137 121),(R (R Z7834 u47 47) u111 111),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z674,Z4522,Z674,Z674⟩,⟨(R u91 Z1429 91),Z5388,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2341,(R (R Z7105 u21 21) u85 85),Z2341,Z2341⟩,Z3294⟩,⟨⟨Z804,(R (R Z4761 u8 8) u72 72),Z804,Z804⟩,⟨(R u27 Z1554 27),Z5752,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2593 u116 116),(R (R Z7412 u21 21) u85 85),(R Z2593 u116 116),(R Z2593 u116 116)⟩,Z3491⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3866,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1032,(R (R Z4870 u8 8) u72 72),Z1032,Z1032⟩,⟨(R u99 Z1851 99),Z6862,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨Z2905,(R (R Z7595 u21 21) u85 85),Z2905,Z2905⟩⟩,⟨⟨Z512,Z4250,Z512,Z512⟩,⟨Z1236,Z5148,Z1236,Z1236⟩,⟨(R u108 Z2154 108),Z6993,(R u108 Z2154 108),(R u108 Z2154 108)⟩,Z3182⟩,⟨⟨(R u10 Z690 10),Z4602,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨(R (R Z1499 u85 85) u89 89),Z5432,(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,⟨Z2376,(R (R Z7147 u47 47) u111 111),Z2376,Z2376⟩,Z3314⟩,⟨⟨(R u1 Z840 1),(R (R Z4787 u8 8) u72 72),(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R u91 Z1597 91),Z5805,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R (R u52 Z2669 52) u56 56),Z7447,(R (R u52 Z2669 52) u56 56),(R (R u52 Z2669 52) u56 56)⟩,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3641,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z918,(R (R (R Z4809 u8 8) u56 56) u72 72),Z918,Z918⟩,⟨Z1646,(R Z5871 u56 56),Z1646,Z1646⟩,⟨(R Z2778 u38 38),(R (R Z7498 u21 21) u85 85),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),(R (R Z4006 u8 8) u72 72),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1134,(R (R Z4896 u8 8) u72 72),Z1134,Z1134⟩,⟨(R u101 Z1934 101),Z6922,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R u57 Z2950 57),Z7644,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u108 Z600 108),Z4366,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R (R Z1357 u74 74) u89 89),Z5199,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R u108 Z2260 108),Z7056,(R u108 Z2260 108),(R u108 Z2260 108)⟩,Z3208⟩,⟨⟨Z735,Z4690,Z735,Z735⟩,⟨Z1519,Z5506,Z1519,Z1519⟩,⟨(R u108 Z2479 108),(R (R Z7321 u21 21) u85 85),(R u108 Z2479 108),(R u108 Z2479 108)⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3745,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z935,(R (R Z4836 u8 8) u72 72),Z935,Z935⟩,⟨(R Z1733 u38 38),(R (R Z6793 u21 21) u85 85),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2799,Z7530,Z2799,Z2799⟩⟩,⟨⟨Z298,Z4086,Z298,Z298⟩,⟨(R Z1170 u21 21),Z5078,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z6947,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨Z3052,Z7756,Z3052,Z3052⟩⟩,⟨⟨Z656,Z4462,Z656,Z656⟩,⟨(R u27 Z1400 27),Z5366,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2276,Z7089,Z2276,Z2276⟩,Z3265⟩,⟨⟨Z778,(R (R Z4749 u8 8) u72 72),Z778,Z778⟩,⟨Z1542,(R Z5713 u56 56),Z1542,Z1542⟩,⟨Z2560,(R (R Z7383 u47 47) u111 111),Z2560,Z2560⟩,Z3443⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3823,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1001,(R (R Z4856 u8 8) u72 72),Z1001,Z1001⟩,⟨(R (R u99 (R Z1814 u97 97) 99) u103 103),Z6821,(R (R u99 (R Z1814 u97 97) 99) u103 103),(R (R u99 (R Z1814 u97 97) 99) u103 103)⟩,⟨(R Z2855 u103 103),(R (R Z7577 u21 21) u85 85),(R Z2855 u103 103),(R Z2855 u103 103)⟩⟩,⟨⟨(R u65 Z450 65),Z4166,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1202,Z5125,Z1202,Z1202⟩,⟨(R u121 Z2109 121),(R (R Z6969 u21 21) u85 85),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z3144 121),(R (R Z7846 u47 47) u111 111),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u10 Z678 10),(R Z4538 u56 56),(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R (R Z1468 u21 21) u25 25),Z5403,(R (R Z1468 u21 21) u25 25),(R (R Z1468 u21 21) u25 25)⟩,⟨(R Z2350 u38 38),(R (R Z7113 u47 47) u111 111),(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3300⟩,⟨⟨Z810,(R (R Z4766 u8 8) u72 72),Z810,Z810⟩,⟨(R u27 Z1564 27),(R Z5770 u56 56),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u99 Z2639 99),(R (R (R (R Z7418 u21 21) u47 47) u85 85) u111 111),(R u99 Z2639 99),(R u99 Z2639 99)⟩,Z3512⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3875,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R Z1040 u116 116),(R (R Z4875 u8 8) u72 72),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u108 Z1859 108),Z6873,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R Z2910 u116 116),(R (R Z7609 u21 21) u85 85),(R Z2910 u116 116),(R Z2910 u116 116)⟩⟩,⟨⟨(R u91 Z541 91),Z4270,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1245,Z5154,Z1245,Z1245⟩,⟨(R Z2168 u74 74),Z7000,(R Z2168 u74 74),(R Z2168 u74 74)⟩,Z3188⟩,⟨⟨Z701,Z4622,Z701,Z701⟩,⟨Z1503,Z5452,Z1503,Z1503⟩,⟨Z2380,Z7162,Z2380,Z2380⟩,Z3322⟩,⟨⟨(R (R Z878 u85 85) u89 89),(R (R Z4791 u8 8) u72 72),(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨Z1620,(R Z5843 u56 56),Z1620,Z1620⟩,⟨(R u37 Z2703 37),Z7462,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3670,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z923,(R (R Z4814 u8 8) u72 72),Z923,Z923⟩,⟨Z1650,Z6720,Z1650,Z1650⟩,⟨Z2783,Z7502,Z2783,Z2783⟩⟩,⟨⟨Z247,(R (R Z4022 u8 8) u72 72),Z247,Z247⟩,⟨Z1138,(R (R Z4901 u8 8) u72 72),Z1138,Z1138⟩,⟨(R u101 Z1938 101),Z6931,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u57 Z2956 57),(R (R Z7662 u47 47) u111 111),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u108 Z611 108),Z4398,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u91 Z1379 91),Z5259,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2264 108),Z7068,(R u108 Z2264 108),(R u108 Z2264 108)⟩,(R Z3233 u59 59)⟩,⟨⟨Z753,(R Z4718 u56 56),Z753,Z753⟩,⟨Z1528,Z5587,Z1528,Z1528⟩,⟨(R u121 Z2516 121),(R (R (R (R Z7327 u21 21) u47 47) u85 85) u111 111),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3385⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3756,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u91 Z964 91),(R (R Z4840 u8 8) u72 72),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1752,(R (R Z6801 u47 47) u111 111),Z1752,Z1752⟩,⟨Z2803,Z7554,Z2803,Z2803⟩⟩,⟨⟨(R Z323 u8 8),Z4102,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1182,(R Z5084 u56 56),Z1182,Z1182⟩,⟨Z2054,Z6953,Z2054,Z2054⟩,⟨(R u108 Z3097 108),(R (R Z7762 u47 47) u111 111),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨Z665,Z4478,Z665,Z665⟩,⟨(R u91 Z1421 91),Z5371,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u101 Z2311 101),Z7094,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3271⟩,⟨⟨Z787,(R (R Z4753 u8 8) u72 72),Z787,Z787⟩,⟨Z1546,Z5736,Z1546,Z1546⟩,⟨Z2584,(R (R Z7390 u47 47) u111 111),Z2584,Z2584⟩,Z3463⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3837,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨(R u52 Z1009 52),(R (R Z4860 u8 8) u72 72),(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨(R u52 Z1830 52),Z6829,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨Z2888,(R (R (R (R Z7583 u21 21) u47 47) u85 85) u111 111),Z2888,Z2888⟩⟩,⟨⟨(R u10 Z472 10),Z4182,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R (R Z1224 u8 8) u56 56),Z5136,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u10 Z2126 10),Z6974,(R u10 Z2126 10),(R u10 Z2126 10)⟩,Z3158⟩,⟨⟨(R u10 Z682 10),Z4554,(R u10 Z682 10),(R u10 Z682 10)⟩,⟨Z1476,Z5409,Z1476,Z1476⟩,⟨(R Z2355 u38 38),Z7122,(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3305⟩,⟨⟨Z819,(R (R Z4773 u8 8) u72 72),Z819,Z819⟩,⟨(R u91 Z1580 91),Z5777,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u52 Z2651 52),Z7426,(R u52 Z2651 52),(R u52 Z2651 52)⟩,Z3542⟩⟩,⟨⟨⟨Z181,Z3881,Z181,Z181⟩,⟨Z1107,(R (R Z4883 u8 8) u72 72),Z1107,Z1107⟩,⟨(R u37 Z1881 37),Z6887,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u57 Z2924 57),(R (R Z7620 u21 21) u85 85),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R u91 Z550 91),Z4294,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R Z1251 u72 72),Z5172,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u108 (R u99 Z2205 99) 108),Z7014,(R u108 (R u99 Z2205 99) 108),(R u108 (R u99 Z2205 99) 108)⟩,Z3195⟩,⟨⟨Z711,Z4642,Z711,Z711⟩,⟨Z1507,Z5462,Z1507,Z1507⟩,⟨Z2450,Z7172,Z2450,Z2450⟩,Z3339⟩,⟨⟨Z896,(R (R (R Z4795 u8 8) u56 56) u72 72),Z896,Z896⟩,⟨Z1627,Z5850,Z1627,Z1627⟩,⟨(R u101 Z2732 101),Z7476,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3596⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35465 ok35465)
