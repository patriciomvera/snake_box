import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s19028 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136352529055840) (lf 57349) (lf 57349)) (node (lf 1044936279962452104) (lf 7969687072256372719630) (lf 1044936279962452104) (lf 1044936279962452104)) (lf 53332690051105) (lf 3350935)) (node (node (lf 10805682313) (lf 756690505747988508) (lf 10805682313) (lf 10805682313)) (node (lf 8120705081) (lf 108861986488346) (lf 8120705081) (lf 8120705081)) (lf 16712016101) (lf 954846693215076376)) (node (node (lf 1270046982769180699) (lf 6862999537914772619308) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 1153027620231119008) (lf 127557845188696) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 13872528070710125068344) (lf 878307491728326696)) (node (node (lf 35736342732825) (lf 87970057289736) (lf 35736342732825) (lf 35736342732825)) (lf 999917878962176150) (lf 70927023743041) (lf 864793392365174842))) (node (node (node (lf 1597587) (lf 1135033559263707238) (lf 1597587) (lf 1597587)) (node (lf 3020251149) (lf 8117261028144852451348) (lf 3020251149) (lf 3020251149)) (lf 59930430971941) (lf 3318163)) (node (node (lf 46732801155093) (lf 9150395794262824747036) (lf 46732801155093) (lf 46732801155093)) (node (lf 34638576050203) (lf 8707908122574102265882) (lf 34638576050203) (lf 34638576050203)) (lf 1957999) (lf 878288799225069596)) (node (node (lf 1946378253) (lf 1135006070466281524) (lf 1946378253) (lf 1946378253)) (node (lf 1630345) (lf 127557845188696) (lf 1630345) (lf 1630345)) (lf 17114833147) (lf 878300894926897196)) (node (node (lf 2885984291) (lf 5903597691702104670220) (lf 2885984291) (lf 2885984291)) (lf 16711885015) (lf 141304291885304) (lf 963875882702389312))) (node (node (node (lf 4764852231) (lf 6198808653873847435288) (lf 4764852231) (lf 4764852231)) (node (lf 61026049810447) (lf 118757188632596) (lf 61026049810447) (lf 61026049810447)) (lf 57731273482311) (lf 3539313)) (node (node (lf 5838675991) (lf 1116978477548699676) (lf 5838675991) (lf 5838675991)) (node (lf 8389091357) (lf 93469494558756) (lf 8389091357) (lf 8389091357)) (lf 958563) (lf 1035935127148740636)) (node (node (lf 121506572230797) (lf 1135012667536048192) (lf 121506572230797) (lf 121506572230797)) (node (lf 14698586323) (lf 140753461313646) (lf 14698586323) (lf 14698586323)) (lf 141304224719069) (lf 878304193596047406)) (node (node (lf 125905692598437) (lf 8191048000041778364428) (lf 125905692598437) (lf 125905692598437)) (lf 1810525) (lf 3162383) (lf 116557561462868))) (node (node (node (lf 1269899) (lf 954846690329395224) (lf 1269899) (lf 1269899)) (node (lf 134152566636692) (lf 8707908119275567382548) (lf 134152566636692) (lf 134152566636692)) (lf 1071984270166769830) (lf 3383707)) (node (node (lf 84628054252196339615170568) (lf 9297969753449839362088) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 12953575599) (lf 129753781469226) (lf 12953575599) (lf 12953575599)) (lf 8389566517) (lf 878307491057238046)) (node (node (lf 88521357615255) (lf 9150621013826612281444) (lf 88521357615255) (lf 88521357615255)) (lf 1098999269854716114) (lf 140204578824415) (lf 864790093830291508)) (node (node (lf 15503532199) (lf 120955675049996) (lf 15503532199) (lf 15503532199)) (lf 69825498701911) (lf 3211553) (lf 1026938372113596502)))) (node (node (node (node (lf 1106053) (lf 139651063988320) (lf 1106053) (lf 1106053)) (node (lf 1342104577746755618) (lf 1163278) (lf 1342104577746755618) (lf 1342104577746755618)) (lf 70925010313305) (lf 3162439)) (node (node (lf 87970460827784) (lf 9150341751067296202780) (lf 87970460827784) (lf 87970460827784)) (node (lf 12953526453) (lf 127553684439066) (lf 12953526453) (lf 12953526453)) (lf 1117020816129425576) (lf 83572212629528)) (node (node (lf 6862900449933387776138) (lf 9298113870836938735660) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1630403) (lf 127558247841886) (lf 1630403) (lf 1630403)) (lf 141303956283609) (lf 92368305651752)) (node (node (lf 10625756950164884652056) (lf 120955406614536) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 1777753) (lf 70926889590849) (lf 107214866743354))) (node (node (node (lf 872488965) (lf 136352529055856) (lf 872488965) (lf 872488965)) (node (lf 7315234853) (lf 87970862596116) (lf 7315234853) (lf 7315234853)) (lf 130307497681061) (lf 3391845)) (node (node (lf 99516339658901) (lf 837755300114546716) (lf 99516339658901) (lf 99516339658901)) (node (lf 137451705688218) (lf 8191120068630932701216) (lf 137451705688218) (lf 137451705688218)) (lf 69826438291503) (lf 878300893853155356)) (node (node (lf 2214830101) (lf 1135009369001033786) (lf 2214830101) (lf 2214830101)) (node (lf 1777801) (lf 127558113624156) (lf 1777801) (lf 1777801)) (lf 17114816699) (lf 963877534184423468)) (node (node (lf 11476983971) (lf 5903624713299868942348) (lf 11476983971) (lf 11476983971)) (lf 16711884953) (lf 3318163) (lf 1026926277485690944))) (node (node (node (lf 13355901063) (lf 702645111196188696) (lf 13355901063) (lf 13355901063)) (node (lf 131404458745999) (lf 129752305074196) (lf 131404458745999) (lf 131404458745999)) (lf 61029808365639) (lf 3375481)) (node (node (lf 10671546515) (lf 1035913683719208988) (lf 10671546515) (lf 10671546515)) (node (lf 4362444829) (lf 122056797306916) (lf 4362444829) (lf 4362444829)) (lf 2007251) (lf 1116999920441557020)) (node (node (lf 121506572181645) (lf 9372081002112122585152) (lf 121506572181645) (lf 121506572181645)) (lf 8043744303020015894674) (lf 1153060609606975708) (lf 963865987097739310)) (node (node (lf 125906229436549) (lf 87970325725196) (lf 125906229436549) (lf 125906229436549)) (lf 68725718556701) (lf 3326223) (lf 1035944471856726100))) (node (node (node (lf 11610988677) (lf 1116976278525444120) (lf 11610988677) (lf 11610988677)) (node (lf 1515671) (lf 7969714100451206758426) (lf 1515671) (lf 1515671)) (lf 57731273498665) (lf 702645114081869848)) (node (node (lf 119307280507029) (lf 7822284270745919422504) (lf 119307280507029) (lf 119307280507029)) (node (lf 12819325087) (lf 1769560) (lf 12819325087) (lf 12819325087)) (lf 16980582645) (lf 86870747512862)) (node (node (lf 7010483411371519295630) (lf 1135043453861691504) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 1098999269854716052) (lf 1153061709118554302) (lf 98965375418420)) (node (node (lf 15503581351) (lf 130851279847436) (lf 15503581351) (lf 15503581351)) (lf 1576329145255452758) (lf 3457321) (lf 117660831318102)))) (node (node (node (node (lf 1597573) (lf 1117018061242564708) (lf 1597573) (lf 1597573)) (node (lf 783720904639398026) (lf 122055320911886) (lf 783720904639398026) (lf 783720904639398026)) (lf 12987084341976450695200) (lf 3342663)) (node (node (lf 10403094675) (lf 7822194192156302082076) (lf 10403094675) (lf 10403094675)) (node (lf 12953526441) (lf 8191246166121964421146) (lf 12953526441) (lf 12953526441)) (lf 68727060930605) (lf 1035935126880305176)) (node (node (lf 1286173) (lf 837768494254080052) (lf 1286173) (lf 1286173)) (node (lf 179227241136199) (lf 120959567364166) (lf 179227241136199) (lf 179227241136199)) (lf 1153058410180968664) (lf 1035935127954047016)) (node (node (lf 10805829785) (lf 108860778528776) (lf 10805829785) (lf 10805829785)) (lf 66526963769431) (lf 70926621089889) (lf 107214866874426))) (node (node (node (lf 10000343173) (lf 139651063988336) (lf 10000343173) (lf 10000343173)) (node (lf 130303739125925) (lf 90169885884436) (lf 130303739125925) (lf 130303739125925)) (lf 134706081079461) (lf 3309929)) (node (node (lf 117110136348821) (lf 7896071240443822080028) (lf 117110136348821) (lf 117110136348821)) (node (lf 4362559533) (lf 118757993938976) (lf 4362559533) (lf 4362559533)) (lf 16040902830) (lf 954848892238331932)) (node (node (lf 6241394717) (lf 9298276008120105762874) (lf 6241394717) (lf 6241394717)) (node (lf 1794243) (lf 127558247841886) (lf 1794243) (lf 1794243)) (lf 8658067565) (lf 1026927928967725100)) (node (node (lf 55528357437477) (lf 8191020978444014092300) (lf 55528357437477) (lf 55528357437477)) (lf 16846135515) (lf 3383707) (lf 107215269527616))) (node (node (node (lf 1188963496369373188) (lf 7084333434206809341976) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1071961176664227982) (lf 129752305074196) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 131407277777095) (lf 3473785)) (node (node (lf 14429642887) (lf 7084306415907579953182) (lf 14429642887) (lf 14429642887)) (node (lf 8389042205) (lf 127554355527716) (lf 8389042205) (lf 8389042205)) (lf 137455329886418) (lf 1144021518205829148)) (node (node (lf 990879889489084556) (lf 117655261151318) (lf 990879889489084556) (lf 990879889489084556)) (lf 102762974726248130400632852) (lf 2089087) (lf 1026916381881040942)) (node (node (lf 8412526037914533249156) (lf 93467883945996) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 139103053766813) (lf 3408153) (lf 1117009265149542484))) (node (node (node (lf 148436083138566) (lf 7822131141761518780444) (lf 148436083138566) (lf 148436083138566)) (node (lf 104465954029718) (lf 90170288537626) (lf 104465954029718) (lf 104465954029718)) (lf 66528037642341) (lf 756688309610414104)) (node (node (lf 6789122479188201341064) (lf 1026913081534218280) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 17114325151) (lf 1933420) (lf 17114325151) (lf 17114325151)) (lf 16980549861) (lf 1116979578335592478)) (node (node (lf 8191210140077751713934) (lf 76974940848136) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 52232641372183) (lf 70927023841401) (lf 1035935128759353396)) (node (node (lf 57727112224777) (lf 8781641047976964751372) (lf 57727112224777) (lf 57727112224777)) (lf 122610245099679) (lf 3375413) (lf 1135024766928781398)))) (node (node (node (node (lf 1204363) (lf 1144039659006836836) (lf 1204363) (lf 1204363)) (node (lf 1417261) (lf 8707908115977032499214) (lf 1417261) (lf 1417261)) (lf 15504007331) (lf 3195229)) (node (node (lf 1220629) (lf 6862999529118679597084) (lf 1220629) (lf 1220629)) (node (lf 16711622825) (lf 8781641055673546145818) (lf 16711622825) (lf 16711622825)) (lf 16913375460) (lf 1116999920173121560)) (node (node (lf 51129505521691) (lf 864790092018352180) (lf 51129505521691) (lf 51129505521691)) (node (lf 15503777927) (lf 130855172161606) (lf 15503777927) (lf 15503777927)) (lf 1153058409375531192) (lf 1116999921246863400)) (node (node (lf 106113677893785) (lf 129751499767816) (lf 106113677893785) (lf 106113677893785)) (lf 53332287332377) (lf 141304359002361) (lf 1144016569262653498))) (node (node (node (lf 11074183301) (lf 1144050657881211000) (lf 11074183301) (lf 11074183301)) (node (lf 129753983303820) (lf 93468420816916) (lf 129753983303820) (lf 129753983303820)) (lf 1099008066820260004) (lf 3441009)) (node (node (lf 7822230218758660702340) (lf 9298023790048298139676) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3959857181) (lf 129753110380576) (lf 3959857181) (lf 3959857181)) (lf 70926084186217) (lf 107212853477404)) (node (node (lf 6241361933) (lf 1116998268757999680) (lf 6241361933) (lf 6241361933)) (node (lf 761869) (lf 129757942218856) (lf 761869) (lf 761869)) (lf 141304224768237) (lf 1116987274916986924)) (node (node (lf 125905692565667) (lf 5903651734897633214476) (lf 125905692565667) (lf 125905692565667)) (lf 14967070875) (lf 3178765) (lf 1135014321366990912))) (node (node (node (lf 1384585) (lf 837753101091291160) (lf 1384585) (lf 1384585)) (node (lf 101716973625493) (lf 8560280123490093989908) (lf 101716973625493) (lf 101716973625493)) (lf 131407143297191) (lf 3219847)) (node (node (lf 48930482233365) (lf 86868935573534) (lf 48930482233365) (lf 48930482233365)) (node (lf 4228341791) (lf 120957688315946) (lf 4228341791) (lf 4228341791)) (lf 8121131093) (lf 878297595452440606)) (node (node (lf 18144022454287) (lf 139646433362016) (lf 18144022454287) (lf 18144022454287)) (lf 121510330785941) (lf 141304358985967) (lf 1135014320159031342)) (node (node (lf 3154452519) (lf 127552744914956) (lf 3154452519) (lf 3154452519)) (lf 138553297944732) (lf 3244315) (lf 1144030862913814612))) (node (node (node (lf 783713206178758790) (lf 9150296715071022415900) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 3825639449) (lf 122056126218266) (lf 3825639449) (lf 3825639449)) (lf 13282160193960349040680) (lf 783709907374686232)) (node (node (lf 7969822190145161560200) (lf 9298194933431208296488) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 141300197744801) (lf 122059079008326) (lf 141300197744801) (lf 141300197744801)) (lf 16443547829) (lf 878296496611885096)) (node (node (lf 53328528793629) (lf 8781316786604770230280) (lf 53328528793629) (lf 53328528793629)) (lf 122609976631495) (lf 70927023808625) (lf 1116999922052169780)) (node (node (lf 828755251310133384) (lf 5682263785514463297550) (lf 828755251310133384) (lf 828755251310133384)) (lf 139652943790238) (lf 3408183) (lf 126456924258400))))) (node (node (node (node (node (lf 155655) (lf 138547794247776) (lf 155655) (lf 155655)) (node (lf 32438747504683) (lf 87970459942926) (lf 32438747504683) (lf 32438747504683)) (lf 70925010329689) (lf 3375425)) (node (node (lf 1155209) (lf 8412471988117571960860) (lf 1155209) (lf 1155209)) (node (lf 3825541145) (lf 118757591285786) (lf 3825541145) (lf 3825541145)) (lf 136904835899561) (lf 954870333587488792)) (node (node (lf 1270046982634954770) (lf 7084360466799689891884) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 140750441922720) (lf 130856380121176) (lf 140750441922720) (lf 140750441922720)) (lf 13872496542763149099064) (lf 954855489308098600)) (node (node (lf 53328528777241) (lf 1114120) (lf 53328528777241) (lf 53328528777241)) (lf 972895731106496662) (lf 70927023611969) (lf 878307492936286266))) (node (node (node (lf 1597603) (lf 1135033563021803622) (lf 1597603) (lf 1597603)) (node (lf 7315234859) (lf 8191048004439824875540) (lf 7315234859) (lf 7315234859)) (lf 13134604257418583777378) (lf 3342687)) (node (node (lf 46732801187861) (lf 9297969746852769595420) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015911211163) (lf 9445777885523826507802) (lf 105015911211163) (lf 105015911211163)) (lf 69826572574823) (lf 756690508633669660)) (node (node (lf 51129237069837) (lf 864793389479493690) (lf 51129237069837) (lf 51129237069837)) (node (lf 15638143175) (lf 129756868477016) (lf 15638143175) (lf 15638143175)) (lf 16980599003) (lf 878304193461829676)) (node (node (lf 11208532131) (lf 78074720927756) (lf 11208532131) (lf 11208532131)) (lf 14564384921) (lf 141304291885248) (lf 963877535526600768))) (node (node (node (lf 10134560903) (lf 6641530511643681980440) (lf 10134560903) (lf 10134560903)) (node (lf 131403384971431) (lf 120956211920916) (lf 131403384971431) (lf 131403384971431)) (lf 61029942616135) (lf 3359091)) (node (node (lf 5838725143) (lf 1144000075715575836) (lf 5838725143) (lf 5838725143)) (node (lf 4362510381) (lf 93469494558756) (lf 4362510381) (lf 4362510381)) (lf 1666398940121808978) (lf 85771236016156)) (node (node (lf 88521223348365) (lf 1144019866925006912) (lf 88521223348365) (lf 88521223348365)) (node (lf 14698602707) (lf 8560289170271767347292) (lf 14698602707) (lf 14698602707)) (lf 141304224653533) (lf 864786795295408174)) (node (node (lf 99517413499013) (lf 8559982881516640485388) (lf 99517413499013) (lf 99517413499013)) (lf 68725987057749) (lf 3211535) (lf 116561319559252))) (node (node (node (lf 1400971) (lf 9150539907251877609496) (lf 1400971) (lf 1400971)) (node (lf 1396149973103722518) (lf 9445777882225291624468) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 1908841) (lf 3441023)) (node (node (lf 84628054252200188107210760) (lf 8486340035802906968104) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12953575583) (lf 130853293113386) (lf 12953575583) (lf 12953575583)) (lf 7852564565) (lf 954849991749959710)) (node (node (lf 105014166282395) (lf 1117018059967430756) (lf 105014166282395) (lf 105014166282395)) (lf 990910679573217428) (lf 140204578824383) (lf 878307492533633076)) (node (node (lf 11745419427) (lf 122055186694156) (lf 11745419427) (lf 11745419427)) (lf 53332690001951) (lf 3277089) (lf 1026938375871692886)))) (node (node (node (node (lf 1138821) (lf 1035953271707844708) (lf 1138821) (lf 1138821)) (node (lf 96218878664867) (lf 118756785979406) (lf 96218878664867) (lf 96218878664867)) (lf 53332555800609) (lf 3227975)) (node (node (lf 1204243) (lf 6641602571436743295004) (lf 1204243) (lf 1204243)) (node (lf 12416622761) (lf 129752707727386) (lf 12416622761) (lf 12416622761)) (lf 1941613) (lf 107212585041944)) (node (node (lf 8043492070650799079562) (lf 1135001672419639340) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1728707) (lf 130856782774366) (lf 1728707) (lf 1728707)) (lf 136905641107641) (lf 107213658783784)) (node (node (lf 10625756967207516225564) (lf 127552476479496) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 53332287348821) (lf 70926889525345) (lf 1026922978950807610))) (node (node (node (lf 1409359877) (lf 138547794247792) (lf 1409359877) (lf 1409359877)) (node (lf 59926403915789) (lf 8117288049742616723476) (lf 59926403915789) (lf 59926403915789)) (lf 134706081112293) (lf 3424613)) (node (node (lf 117108525703317) (lf 9150422815860589019164) (lf 117108525703317) (lf 117108525703317)) (node (lf 137451504222362) (lf 1310752) (lf 137451504222362) (lf 137451504222362)) (lf 1648379043718676526) (lf 837755301926486044)) (node (node (lf 51129505521685) (lf 1035930176393625658) (lf 51129505521685) (lf 51129505521685)) (node (lf 1908873) (lf 129757136912476) (lf 1908873) (lf 1908873)) (lf 16846119099) (lf 94567328907308)) (node (node (lf 15235113123) (lf 81373255860236) (lf 15235113123) (lf 15235113123)) (lf 1117012018962530456) (lf 3416479) (lf 1026927930309902400))) (node (node (node (lf 13356032135) (lf 702645112269930520) (lf 13356032135) (lf 13356032135)) (node (lf 855780147877691534) (lf 118757188632596) (lf 855780147877691534) (lf 855780147877691534)) (lf 61029808136231) (lf 3408249)) (node (node (lf 14429642899) (lf 9150620974244193681436) (lf 14429642899) (lf 14429642899)) (node (lf 8389140525) (lf 129753378816036) (lf 8389140525) (lf 8389140525)) (lf 2056419) (lf 1134992877333479452)) (node (node (lf 720662262378037388) (lf 963886874932985940) (lf 720662262378037388) (lf 720662262378037388)) (lf 1744981) (lf 1153060609606910172) (lf 963877534318641198)) (node (node (lf 6641602578041397330052) (lf 8117288045344570212364) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 12839492374438441811996) (lf 3178773) (lf 1035944475614822484))) (node (node (node (lf 11611119757) (lf 9298275989428408090648) (lf 11611119757) (lf 11611119757)) (node (lf 1564839) (lf 8117288053041151606810) (lf 1564839) (lf 1564839)) (lf 66528037642343) (lf 878287699444989976)) (node (node (lf 101715631349909) (lf 864783493874843688) (lf 101715631349909) (lf 101715631349909)) (node (lf 17114325179) (lf 1802332) (lf 17114325179) (lf 17114325179)) (lf 16712114405) (lf 107212987695134)) (node (node (lf 8191075032088930599054) (lf 1144050653250650224) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 1761367) (lf 1153061709118423230) (lf 107214464090164)) (node (node (lf 15503515783) (lf 8560181039900245147660) (lf 15503515783) (lf 15503515783)) (lf 1576312652513853470) (lf 3522857) (lf 1117010364661170262)))) (node (node (node (node (lf 1138823) (lf 1117018065000661092) (lf 1138823) (lf 1138823)) (node (lf 837765199746654346) (lf 127552879132686) (lf 837765199746654346) (lf 837765199746654346)) (lf 12987084341976316444704) (lf 3375445)) (node (node (lf 14161191059) (lf 774704904257503260) (lf 14161191059) (lf 14161191059)) (node (lf 12953526425) (lf 8191327230915257237530) (lf 12953526425) (lf 12953526425)) (lf 68726792429613) (lf 83572212760600)) (node (node (lf 18143888236565) (lf 9150422829054728552500) (lf 18143888236565) (lf 18143888236565)) (node (lf 179226167271430) (lf 122059079008326) (lf 179226167271430) (lf 179226167271430)) (lf 1153058410180968632) (lf 92368305782824)) (node (node (lf 106113677910169) (lf 118756383326216) (lf 106113677910169) (lf 106113677910169)) (lf 53332287348761) (lf 70926621089857) (lf 1116994971498381370))) (node (node (node (lf 11074084997) (lf 1135043454868357240) (lf 11074084997) (lf 11074084997)) (node (lf 130303739125901) (lf 90169885884436) (lf 130303739125901) (lf 130303739125901)) (lf 1099008067021611234) (lf 3195245)) (node (node (lf 6641530511650192507012) (lf 864776896805077020) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4362559517) (lf 120957017227296) (lf 4362559517) (lf 4362559517)) (lf 17047609518) (lf 954870333855924252)) (node (node (lf 1946329101) (lf 954868680561950784) (lf 1946329101) (lf 1946329101)) (node (lf 1794187) (lf 129757271130206) (lf 1794187) (lf 1794187)) (lf 8389566573) (lf 1035935128222482476)) (node (node (lf 55528894308389) (lf 8559955859918876213260) (lf 55528894308389) (lf 55528894308389)) (lf 14832853147) (lf 3178761) (lf 1116998270033264704))) (node (node (node (lf 1188972292462395396) (lf 7084360455804573614104) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1482805) (lf 130851816718356) (lf 1482805) (lf 1482805)) (lf 131407277777063) (lf 3506553)) (node (node (lf 7895918115861830975622) (lf 9150395795362336374814) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11658900736126092673052) (lf 129753378816036) (lf 11658900736126092673052) (lf 11658900736126092673052)) (lf 2007157) (lf 756691608145297438)) (node (node (lf 990878240020267148) (lf 1117010363385905238) (lf 990878240020267148) (lf 990878240020267148)) (lf 12544308436063486623764) (lf 70927023726687) (lf 1035935128356700206)) (node (node (lf 8412526040113556504708) (lf 1146892) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 139103053717661) (lf 3490073) (lf 1117009268907638868))) (node (node (node (lf 148437156880390) (lf 7895918118056491204636) (lf 148437156880390) (lf 148437156880390)) (node (lf 1515577) (lf 1261594) (lf 1515577) (lf 1515577)) (lf 62129454227497) (lf 878294296514854936)) (node (node (lf 7969714099905612644488) (lf 9150611973642008690728) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1581121) (lf 1949806) (lf 1581121) (lf 1581121)) (lf 16980549845) (lf 1134993976845107230)) (node (node (lf 1318945) (lf 76974940848136) (lf 1318945) (lf 1318945)) (lf 12617996333166656897046) (lf 70927023841393) (lf 98965375549492)) (node (node (lf 10920940896786378440740) (lf 9445723834631716569100) (lf 10920940896786378440740) (lf 10920940896786378440740)) (lf 140202699579551) (lf 3391797) (lf 1144031966183538774)))) (node (node (node (node (lf 1335435) (lf 1144039662764933220) (lf 1335435) (lf 1335435)) (node (lf 3020251173) (lf 5903651739295679725588) (lf 3020251173) (lf 3020251173)) (lf 1035953273856082082) (lf 3211615)) (node (node (lf 46732801122323) (lf 7084360458003596869660) (lf 46732801122323) (lf 46732801122323)) (node (lf 16711622809) (lf 9445723842328297963546) (lf 16711622809) (lf 16711622809)) (lf 15906668716) (lf 1134990678310223896)) (node (node (lf 15944730714125) (lf 1135006070466150452) (lf 15944730714125) (lf 15944730714125)) (node (lf 1035945575395639430) (lf 140750776959046) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 2056315) (lf 1134999474403246120)) (node (node (lf 12953329821) (lf 130851011411976) (lf 12953329821) (lf 12953329821)) (lf 66526426865689) (lf 141304359002305) (lf 1144021520219095098))) (node (node (node (lf 738671712145571973) (lf 1144052853146370172) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 1062944631225090188) (lf 8117333085738890510356) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 1099008067021611172) (lf 3457393)) (node (node (lf 7822230220957683957892) (lf 963856088607408156) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8389091381) (lf 130852622024736) (lf 8389091381) (lf 8389091381)) (lf 13577380161132323242088) (lf 1026906486276390940)) (node (node (lf 88521223397525) (lf 1135012667535917120) (lf 88521223397525) (lf 88521223397525)) (node (lf 892941) (lf 130857453863016) (lf 892941) (lf 892941)) (lf 141304224768221) (lf 1116999921515298860)) (node (node (lf 125906229436579) (lf 84671790792716) (lf 125906229436579) (lf 125906229436579)) (lf 14698569883) (lf 3195149) (lf 1144019867797536832))) (node (node (node (lf 11342651529) (lf 7822284261949826400280) (lf 11342651529) (lf 11342651529)) (node (lf 134702322458773) (lf 8781641052375011262484) (lf 134702322458773) (lf 134702322458773)) (lf 1071984270166999238) (lf 3416479)) (node (node (lf 48929945329673) (lf 9298275992726942973982) (lf 48929945329673) (lf 48929945329673)) (node (lf 8523341883) (lf 122057199960106) (lf 8523341883) (lf 8523341883)) (lf 8121131061) (lf 810734803673841694)) (node (node (lf 52229017165851) (lf 1135043453861691488) (lf 52229017165851) (lf 52229017165851)) (lf 134705007239381) (lf 141304358985951) (lf 1144021519413788718)) (node (node (lf 6912548903) (lf 129751768203276) (lf 6912548903) (lf 6912548903)) (lf 1135028616763703452) (lf 3277083) (lf 1144030866671910996))) (node (node (node (lf 1171597) (lf 9371657643955939688476) (lf 1171597) (lf 1171597)) (node (lf 8120639541) (lf 127553684439066) (lf 8120639541) (lf 8120639541)) (lf 15638257893) (lf 878300893584719896)) (node (node (lf 32437673631771) (lf 1116985074618597416) (lf 32437673631771) (lf 32437673631771)) (node (lf 141300197695649) (lf 127556637229126) (lf 141300197695649) (lf 141300197695649)) (lf 16443416757) (lf 878300894658461736)) (node (node (lf 35736342749209) (lf 84671522357256) (lf 35736342749209) (lf 35736342749209)) (lf 118211661586583) (lf 70927023808609) (lf 1135006071473012788)) (node (node (lf 1044936279962468516) (lf 5903624714399380570126) (lf 1044936279962468516) (lf 1044936279962468516)) (lf 139652943757470) (lf 3473719) (lf 9329049696))))) (node (node (node (node (node (lf 286727) (lf 138551552344160) (lf 286727) (lf 286727)) (node (lf 10994520702001000833058) (lf 7969714093854136991758) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 53332690018337) (lf 3522881)) (node (node (lf 1319053) (lf 8486258964412544385052) (lf 1319053) (lf 1319053)) (node (lf 8120639529) (lf 120956614574106) (lf 8120639529) (lf 8120639529)) (lf 15638241449) (lf 963853892469833752)) (node (node (lf 1270046982769172498) (lf 7084387488397454164012) (lf 1270046982769172498) (lf 1270046982769172498)) (node (lf 1153027620231119008) (lf 127558113624156) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 13872528070709319761976) (lf 954870334661230632)) (node (node (lf 53330676293657) (lf 108860778528776) (lf 53330676293657) (lf 53330676293657)) (lf 999917878962077846) (lf 70926889590897) (lf 954865384912748602))) (node (node (node (lf 7158066364012550996100) (lf 1144040762276560998) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 59926403964941) (lf 8781343814799604269076) (lf 59926403964941) (lf 59926403964941)) (lf 130307766132963) (lf 3490145)) (node (node (lf 46732801122309) (lf 7084387479601361141788) (lf 46732801122309) (lf 46732801122309)) (node (lf 104466155389082) (lf 9445804907121590779930) (lf 104466155389082) (lf 104466155389082)) (lf 62129856897071) (lf 783712106397941788)) (node (node (lf 6241361947) (lf 864793390553235514) (lf 6241361947) (lf 6241361947)) (node (lf 15637995657) (lf 130856380121176) (lf 15637995657) (lf 15637995657)) (lf 16980598971) (lf 878307491996762156)) (node (node (lf 11476967587) (lf 8559928838321111941132) (lf 11476967587) (lf 11476967587)) (lf 16711885013) (lf 141304291852480) (lf 105562445185088))) (node (node (node (lf 11208302727) (lf 7084252369413516525592) (lf 11208302727) (lf 11208302727)) (node (lf 131404458746027) (lf 122055723565076) (lf 131404458746027) (lf 131404458746027)) (lf 61029942616103) (lf 3391859)) (node (node (lf 10671562903) (lf 1026906484464451612) (lf 10671562903) (lf 10671562903)) (node (lf 4362510365) (lf 1343524) (lf 4362510365) (lf 4362510365)) (lf 2056437) (lf 107212853608476)) (node (node (lf 121506840682645) (lf 9298276011418640646208) (lf 121506840682645) (lf 121506840682645)) (node (lf 14430134419) (lf 9445777921807710224476) (lf 14430134419) (lf 14430134419)) (lf 139104664527069) (lf 878307492130979886)) (node (node (lf 125906229502117) (lf 8781343810401557757964) (lf 125906229502117) (lf 125906229502117)) (lf 53332555767837) (lf 3244303) (lf 1026937272601968724))) (node (node (node (lf 1155085) (lf 963853889584152600) (lf 1155085) (lf 1155085)) (node (lf 1564857) (lf 9445804903823055896596) (lf 1564857) (lf 1564857)) (lf 62129454243941) (lf 3473791)) (node (node (lf 88520954929301) (lf 837761897184313384) (lf 88520954929301) (lf 88520954929301)) (node (lf 17114341567) (lf 8560280135584721895466) (lf 17114341567) (lf 17114341567)) (lf 7852564533) (lf 963857191004717086)) (node (node (lf 122606352326811) (lf 1117019159479058534) (lf 122606352326811) (lf 122606352326811)) (lf 1098997070630109332) (lf 140203773386943) (lf 954870335466537012)) (node (node (lf 15503515811) (lf 127552744914956) (lf 15503515811) (lf 15503515811)) (lf 69825498701855) (lf 3326241) (lf 1035945575126450262)))) (node (node (node (node (lf 1204357) (lf 125353654616164) (lf 1204357) (lf 1204357)) (node (lf 102816082665643) (lf 122055320911886) (lf 102816082665643) (lf 102816082665643)) (lf 70925010313249) (lf 3260743)) (node (node (lf 1812111379) (lf 6862963500321660567580) (lf 1812111379) (lf 1812111379)) (node (lf 12416622745) (lf 130852219371546) (lf 12416622745) (lf 12416622745)) (lf 68727060930661) (lf 1026904287253135384)) (node (node (lf 8043618171440365453450) (lf 7084387492795500675124) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1859779) (lf 130857453863016) (lf 1859779) (lf 1859779)) (lf 141303956185305) (lf 1026913083346157608)) (node (node (lf 10805829789) (lf 129751499767816) (lf 10805829789) (lf 10805829789)) (lf 66526426882133) (lf 70926889525313) (lf 1035935129162006586))) (node (node (node (lf 2483101701) (lf 138551552344176) (lf 2483101701) (lf 2483101701)) (node (lf 7315234829) (lf 8191075026037589147668) (lf 7315234829) (lf 7315234829)) (lf 130307766132901) (lf 3457381)) (node (node (lf 99516071190661) (lf 9297996768450533867548) (lf 99516071190661) (lf 99516071190661)) (node (lf 1126004372998013082) (lf 118757993938976) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 140203773452463) (lf 878304192388087836)) (node (node (lf 2214830093) (lf 1116994970223247418) (lf 2214830093) (lf 2214830093)) (node (lf 15638143113) (lf 130856648556636) (lf 15638143113) (lf 15638143113)) (lf 1144052860663316666) (lf 107213927219244)) (node (node (lf 1351717) (lf 81373255860236) (lf 1351717) (lf 1351717)) (lf 14967087323) (lf 3514795) (lf 1035935129564659776))) (node (node (node (lf 7305658333200028598407) (lf 7084261376612771282968) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1071952929991475342) (lf 120956211920916) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 13208364209916567371814) (lf 3424633)) (node (node (lf 10671546503) (lf 1116978477548830748) (lf 10671546503) (lf 10671546503)) (node (lf 3557138461) (lf 108862657576996) (lf 3557138461) (lf 3557138461)) (lf 2056403) (lf 1135014318951071772)) (node (node (lf 8117288054694580748428) (lf 9150548947436481200212) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 51133264076821) (lf 1139548161054703836) (lf 95666840535086)) (node (node (lf 8412526040113757855906) (lf 8191075021639542636556) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 139103053766869) (lf 3195157) (lf 116557561593940))) (node (node (node (lf 774704907278172292) (lf 6198817663272125448220) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1564823) (lf 8191075029336124031002) (lf 1564823) (lf 1564823)) (lf 62129454243881) (lf 711652313336627224)) (node (node (lf 119307817394325) (lf 9150449844055423057960) (lf 119307817394325) (lf 119307817394325)) (node (lf 12819226783) (lf 1818718) (lf 12819226783) (lf 12819226783)) (lf 16712114389) (lf 1026907585788018718)) (node (node (lf 8191210140627843104910) (lf 1144052852273938544) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 52232775721031) (lf 1148555359906676926) (lf 1026919680415924276)) (node (node (lf 1384489) (lf 8560262104693537964044) (lf 1384489) (lf 1384489)) (lf 1576329145255452702) (lf 3195179) (lf 1117010368419266646)))) (node (node (node (node (lf 1335431) (lf 1135032459752079460) (lf 1335431) (lf 1335431)) (node (lf 837764100167843978) (lf 129751902421006) (lf 837764100167843978) (lf 837764100167843978)) (lf 6913040483) (lf 3391829)) (node (node (lf 10403111059) (lf 9297933718055750565916) (lf 10403111059) (lf 10403111059)) (node (lf 16711688377) (lf 8191345245313766752282) (lf 16711688377) (lf 16711688377)) (lf 13429788193594314358828) (lf 107212585173016)) (node (node (lf 18143888236557) (lf 7822284277342989189172) (lf 18143888236557) (lf 18143888236557)) (node (lf 179227241013254) (lf 127556637229126) (lf 179227241013254) (lf 179227241013254)) (lf 1153058410180837560) (lf 107213658914856)) (node (node (lf 12953329823) (lf 120955406614536) (lf 12953329823) (lf 12953329823)) (lf 66526426882073) (lf 70926620958785) (lf 1135009370007896122))) (node (node (node (lf 10000375941) (lf 1135043458626453624) (lf 10000375941) (lf 10000375941)) (node (lf 130303739076749) (lf 8117306064141126238228) (lf 130303739076749) (lf 130303739076749)) (lf 1062977070778040484) (lf 3285391)) (node (node (lf 7822122132367603810436) (lf 864776897878818844) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 8389140539) (lf 122056528871456) (lf 8389140539) (lf 8389140539)) (lf 62129856946281) (lf 963856091493089308)) (node (node (lf 51129237020685) (lf 963875879816708160) (lf 51129237020685) (lf 51129237020685)) (node (lf 14631321738) (lf 130856782774366) (lf 14631321738) (lf 14631321738)) (lf 8389501021) (lf 94567329038380)) (node (node (lf 55528894341157) (lf 8781316788803793485836) (lf 55528894341157) (lf 55528894341157)) (lf 14967070931) (lf 3211529) (lf 1116999922857476160))) (node (node (node (lf 11342520453) (lf 9150395792063801491480) (lf 11342520453) (lf 11342520453)) (node (lf 3557072917) (lf 8781623037976501747732) (lf 3557072917) (lf 3557072917)) (lf 131407143526599) (lf 3539321)) (node (node (lf 1253401) (lf 7084387480700872769566) (lf 1253401) (lf 1253401)) (node (lf 4362592315) (lf 1392682) (lf 4362592315) (lf 4362592315)) (lf 8389599349) (lf 774706006654812190)) (node (node (lf 990879889489035404) (lf 136347495825504) (lf 990879889489035404) (lf 990879889489035404)) (lf 121510599237843) (lf 14093889002893577404478) (lf 107214061568046)) (node (node (lf 8412526040113757855876) (lf 120955675049996) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 138553297944788) (lf 3162395) (lf 1135023663659057236))) (node (node (node (lf 148437157003279) (lf 711654509474201628) (lf 148437157003279) (lf 148437157003279)) (node (lf 4362543157) (lf 118757591285786) (lf 4362543157) (lf 4362543157)) (lf 66527500738601) (lf 774702708119928856)) (node (node (lf 7969822186296669536392) (lf 1035920280788975656) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 8657575969) (lf 2097280) (lf 8657575969) (lf 8657575969)) (lf 16980549813) (lf 1144001176099864606)) (node (node (lf 18144022470681) (lf 81372987424776) (lf 18144022470681) (lf 18144022470681)) (lf 12617969311018801217558) (lf 70927023841377) (lf 107214464221236)) (node (node (lf 128104447402149) (lf 8560289126291302236172) (lf 128104447402149) (lf 128104447402149)) (lf 139652943790294) (lf 3424565) (lf 125353654517856)))) (node (node (node (node (lf 1597579) (lf 126456924340326) (lf 1597579) (lf 1597579)) (node (lf 24741897609229) (lf 84672327663636) (lf 24741897609229) (lf 24741897609229)) (lf 1876069) (lf 3244383)) (node (node (lf 29139004497941) (lf 810733701276532764) (lf 29139004497941) (lf 29139004497941)) (node (lf 1531963) (lf 8560289133987883630618) (lf 1531963) (lf 1531963)) (lf 16913375404) (lf 1135014318682636312)) (node (node (lf 1946378261) (lf 9150620987438333214772) (lf 1946378261) (lf 1946378261)) (node (lf 1777863) (lf 120960775323736) (lf 1777863) (lf 1777863)) (lf 8389615675) (lf 1135014319756378152)) (node (node (lf 12953329817) (lf 8781641045777941495816) (lf 12953329817) (lf 12953329817)) (lf 66526963769369) (lf 141304358969537) (lf 954868683447631936))) (node (node (node (lf 1006706695) (lf 1144052856904466556) (lf 1006706695) (lf 1006706695)) (node (lf 129753983254668) (lf 1212436) (lf 129753983254668) (lf 129753983254668)) (lf 1892455) (lf 3482023)) (node (node (lf 7822230220957885309060) (lf 9371909845535072895004) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 3959791645) (lf 8191327234213792120864) (lf 3959791645) (lf 3959791645)) (lf 1657395039200723052) (lf 1026927927893983260)) (node (node (lf 86322065875085) (lf 1144019866924875840) (lf 86322065875085) (lf 86322065875085)) (node (lf 5839167571) (lf 140753058660456) (lf 5839167571) (lf 5839167571)) (lf 139105067180253) (lf 1135014320024813612)) (node (node (lf 99517413531813) (lf 84671790792716) (lf 99517413531813) (lf 99517413531813)) (lf 16846119067) (lf 3244301) (lf 1144021520621748288))) (node (node (node (lf 1155211) (lf 864774697781821464) (lf 1155211) (lf 1155211)) (node (lf 134152768102564) (lf 9445723839029763080212) (lf 134152768102564) (lf 134152768102564)) (lf 1071984270166999206) (lf 3441021)) (node (node (lf 48930482233353) (lf 6862999535715749363752) (lf 48930482233353) (lf 48930482233353)) (node (lf 8523341871) (lf 127554758180906) (lf 8523341871) (lf 8523341871)) (lf 8389566565) (lf 837756401438113822)) (node (node (lf 52229017165839) (lf 1144050653250650208) (lf 52229017165839) (lf 52229017165839)) (lf 121510599237781) (lf 141304358887647) (lf 837768496066019380)) (node (node (lf 6912598055) (lf 108861046964236) (lf 6912598055) (lf 6912598055)) (lf 138553297895580) (lf 3293467) (lf 117657073090646))) (node (node (node (lf 1171593) (lf 6862945485923151052828) (lf 1171593) (lf 1171593)) (node (lf 4362543145) (lf 129752707727386) (lf 4362543145) (lf 4362543145)) (lf 16712016103) (lf 864774700667502616)) (node (node (lf 10404224882845128286226) (lf 1134999473396514856) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 106115624272032) (lf 120960775323736) (lf 106115624272032) (lf 106115624272032)) (lf 13872528070710125199448) (lf 878304193193394216)) (node (node (lf 53328528793625) (lf 84671522357256) (lf 53328528793625) (lf 53328528793625)) (lf 122609976533143) (lf 70927023808577) (lf 1135014320561684532)) (node (node (lf 1044928033423917192) (lf 84671925010446) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 53332690051161) (lf 3522871) (lf 13087146080))))) (node (node (node (node (node (lf 286739) (lf 139647305891936) (lf 286739) (lf 286739)) (node (lf 1342097980676988962) (lf 90169483231246) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 70925010329633) (lf 3547567)) (node (node (lf 1319049) (lf 756690506821730332) (lf 1319049) (lf 1319049)) (node (lf 8120639513) (lf 122056126218266) (lf 8120639513) (lf 8120639513)) (lf 16712016041) (lf 963877532842246168)) (node (node (lf 120409073901723) (lf 954857685445673004) (lf 120409073901723) (lf 120409073901723)) (node (lf 140750441873568) (lf 130856648556636) (lf 140750441873568) (lf 140750441873568)) (lf 141303956283625) (lf 963877533915988008)) (node (node (lf 10625612834976808796184) (lf 118756383326216) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 999917328870719638) (lf 70926889590881) (lf 102263910301754))) (node (node (node (lf 1089541) (lf 136348770959472) (lf 1089541) (lf 1089541)) (node (lf 3020201997) (lf 9445426601454356086804) (lf 3020201997) (lf 3020201997)) (lf 128108474425509) (lf 3514795)) (node (node (lf 83418980732527781374738436) (lf 837755299040804892) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 137451705688234) (lf 90170691190816) (lf 137451705688234) (lf 137451705688234)) (lf 69826572574767) (lf 810733704162213916)) (node (node (lf 18143888187405) (lf 102262098362426) (lf 18143888187405) (lf 18143888187405)) (node (lf 1908953) (lf 122060555403356) (lf 1908953) (lf 1908953)) (lf 17114816731) (lf 954870334929666092)) (node (node (lf 15235063971) (lf 5682263784414951669772) (lf 15235063971) (lf 15235063971)) (lf 14564368537) (lf 141304157634752) (lf 107215269396544))) (node (node (node (lf 13355786375) (lf 7822122132363240767512) (lf 13355786375) (lf 13355786375)) (node (lf 131403384971407) (lf 127553281785876) (lf 131403384971407) (lf 131403384971407)) (lf 57731273252903) (lf 3252619)) (node (node (lf 14429659287) (lf 9150611967044938924060) (lf 14429659287) (lf 14429659287)) (node (lf 8389140533) (lf 120957285662756) (lf 8389140533) (lf 8389140533)) (lf 2007267) (lf 1116978478823964700)) (node (node (lf 121506840682637) (lf 9372062987713613070400) (lf 121506840682637) (lf 121506840682637)) (node (lf 14698569875) (lf 8707908159957497610334) (lf 14698569875) (lf 14698569875)) (lf 1153060609606975724) (lf 954858787842981934)) (node (node (lf 125905692565637) (lf 9445426597056309575692) (lf 125905692565637) (lf 125905692565637)) (lf 68725987057693) (lf 3260687) (lf 1026937276360065108))) (node (node (node (lf 1206988891270258692) (lf 9150548914451132366872) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 1515687) (lf 87971265249306) (lf 1515687) (lf 1515687)) (lf 66527500755045) (lf 3539327)) (node (node (lf 84122774184073) (lf 9150422822457658785832) (lf 84122774184073) (lf 84122774184073)) (node (lf 12819325103) (lf 1622086) (lf 12819325103) (lf 12819325103)) (lf 7852433461) (lf 963877533244899358)) (node (node (lf 122608365609119) (lf 9298276032309361573990) (lf 122608365609119) (lf 122608365609119)) (lf 1098999269653364884) (lf 1153061709118554334) (lf 963877534721294388)) (node (node (lf 11745419399) (lf 129751768203276) (lf 11745419399) (lf 11745419399)) (lf 69825364418591) (lf 3375401) (lf 117657073221718)))) (node (node (node (node (lf 1335429) (lf 125357412712548) (lf 1335429) (lf 1335429)) (node (lf 102815948431523) (lf 127552879132686) (lf 102815948431523) (lf 102815948431523)) (lf 70925010280481) (lf 3293511)) (node (node (lf 10134659219) (lf 7084324429206577840156) (lf 10134659219) (lf 10134659219)) (node (lf 16711622837) (lf 8117459189826991996954) (lf 16711622837) (lf 16711622837)) (lf 62129722662957) (lf 1026927927625547800)) (node (node (lf 8043618172539877081226) (lf 837768493180338228) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1630279) (lf 118760544075846) (lf 1630279) (lf 1630279)) (lf 141303956054201) (lf 1026927928699289640)) (node (node (lf 106113677910173) (lf 130851011411976) (lf 106113677910173) (lf 106113677910173)) (lf 48934106603545) (lf 70926889394241) (lf 102263910432826))) (node (node (node (lf 2483134469) (lf 139647305891952) (lf 2483134469) (lf 2483134469)) (node (lf 95119232770189) (lf 8781370836397368541204) (lf 95119232770189) (lf 95119232770189)) (lf 134705812644005) (lf 3359079)) (node (node (lf 117110136316053) (lf 7822284264148849655836) (lf 117110136316053) (lf 117110136316053)) (node (lf 4362559541) (lf 108862389141536) (lf 4362559541) (lf 4362559541)) (lf 17047609574) (lf 864776899690758172)) (node (node (lf 51129505521677) (lf 1135009369001164858) (lf 51129505521677) (lf 51129505521677)) (node (lf 127557845958792) (lf 140752253354076) (lf 127557845958792) (lf 127557845958792)) (lf 2072701) (lf 1026915282369413164)) (node (node (lf 29140078370853) (lf 8117234002149041668108) (lf 29140078370853) (lf 29140078370853)) (lf 14832853203) (lf 3547567) (lf 105562445316160))) (node (node (node (lf 1122313) (lf 711652310450946072) (lf 1122313) (lf 1122313)) (node (lf 1071961176664260750) (lf 127553281785876) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 131407277777123) (lf 3449251)) (node (node (lf 14429708439) (lf 9298275991627431346204) (lf 14429708439) (lf 14429708439)) (node (lf 8389042221) (lf 122056797306916) (lf 8389042221) (lf 8389042221)) (lf 1859795) (lf 1144000076588236828)) (node (node (lf 990879889489084564) (lf 1117009263874277460) (lf 990879889489084564) (lf 990879889489084564)) (lf 12544308438262711230546) (lf 1153060609204256988) (lf 107214061436974)) (node (node (lf 8412490009117514285188) (lf 90169349013516) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 121510733455517) (lf 3375385) (lf 116561319690324))) (node (node (node (lf 1171471) (lf 7084261378811794538524) (lf 1171471) (lf 1171471)) (node (lf 1368215) (lf 90170288537626) (lf 1368215) (lf 1368215)) (lf 66527500754985) (lf 878288798956634136)) (node (node (lf 119309428007061) (lf 8486529186987256873000) (lf 119309428007061) (lf 119309428007061)) (node (lf 17114325167) (lf 1900648) (lf 17114325167) (lf 17114325167)) (lf 16712114357) (lf 86870747643934)) (node (node (lf 8191210140627843072142) (lf 9372081032898448162936) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 52232641470535) (lf 2105473) (lf 1026927929504596020)) (node (node (lf 57727112241161) (lf 8191345237617185357836) (lf 57727112241161) (lf 57727112241161)) (lf 140202699612375) (lf 3309867) (lf 1135024763170685014)))) (node (node (node (node (lf 1597575) (lf 1135032463510175844) (lf 1597575) (lf 1597575)) (node (lf 837765199679471754) (lf 8191327224318187470862) (lf 837765199679471754) (lf 837765199679471754)) (lf 15504023779) (lf 3359063)) (node (node (lf 14161240211) (lf 6862972507520915324956) (lf 14161240211) (lf 14161240211)) (node (lf 12416524441) (lf 8560280126788628873242) (lf 12416524441) (lf 12416524441)) (lf 139104127590573) (lf 1116976279800709144)) (node (node (lf 2214830107) (lf 864790090944610356) (lf 2214830107) (lf 2214830107)) (node (lf 15503909063) (lf 129755660517446) (lf 15503909063) (lf 15503909063)) (lf 1121530463204868280) (lf 1116985075893731368)) (node (node (lf 10805813401) (lf 127552476479496) (lf 10805813401) (lf 10805813401)) (lf 66526963769429) (lf 70926084087873) (lf 1135014320964337722))) (node (node (node (lf 11074117765) (lf 1144050654123114616) (lf 11074117765) (lf 11074117765)) (node (lf 95119165653132) (lf 8560027921910960783380) (lf 95119165653132) (lf 95119165653132)) (lf 1099005867797004452) (lf 3309935)) (node (node (lf 7822230220957885309074) (lf 9150449837458353291292) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 3959857197) (lf 127554087092256) (lf 3959857197) (lf 3959857197)) (lf 70926084202601) (lf 85771235885084)) (node (node (lf 6241361941) (lf 105560633245760) (lf 6241361941) (lf 6241361941)) (node (lf 893021) (lf 140752387571806) (lf 893021) (lf 893021)) (lf 114852675792889672658419804) (lf 107213927350316)) (node (node (lf 99517413499043) (lf 9445399575458545303564) (lf 99517413499043) (lf 99517413499043)) (lf 16846151899) (lf 3227913) (lf 1135012668542779456))) (node (node (node (lf 1253513) (lf 9297969744653746339864) (lf 1253513) (lf 1253513)) (node (lf 11363716797751741415444) (lf 8191345242015231868948) (lf 11363716797751741415444) (lf 11363716797751741415444)) (lf 127008828350631) (lf 3187075)) (node (node (lf 18143619751945) (lf 864777996316704798) (lf 18143619751945) (lf 18143619751945)) (node (lf 4228341807) (lf 118758665027626) (lf 4228341807) (lf 4228341807)) (lf 8121131109) (lf 783713205909569566)) (node (node (lf 1302559) (lf 138546787516512) (lf 1302559) (lf 1302559)) (lf 119311307530389) (lf 14093889002893577273406) (lf 1135002772938129454)) (node (node (lf 1368103) (lf 122055186694156) (lf 1368103) (lf 1368103)) (lf 121510666338460) (lf 3195163) (lf 1135023667417153620))) (node (node (node (lf 11745353871) (lf 711654510547943452) (lf 11745353871) (lf 11745353871)) (node (lf 3825639465) (lf 120956614574106) (lf 3825639465) (lf 3825639465)) (lf 66528037642281) (lf 878296495538143256)) (node (node (lf 7969822190145161576584) (lf 9150620980841263448104) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 11806492703664705568800) (lf 120959567364166) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 16443547861) (lf 1144021518340046878)) (node (node (lf 35736342749213) (lf 81372987424776) (lf 35736342749213) (lf 35736342749213)) (lf 122610110882003) (lf 70927023841345) (lf 1116991672963498036)) (node (node (lf 128105521160357) (lf 8781650055176219508748) (lf 128105521160357) (lf 128105521160357)) (lf 122610177982622) (lf 3359031) (lf 125357412614240)))) (node (node (node (node (lf 1335443) (lf 1117019164512288870) (lf 1335443) (lf 1335443)) (node (lf 59926403964965) (lf 84672327663636) (lf 59926403964965) (lf 59926403964965)) (lf 64328745951333) (lf 3277151)) (node (node (lf 46731190542357) (lf 810733702350274588) (lf 46731190542357) (lf 46731190542357)) (node (lf 3959775259) (lf 8781650062872800903194) (lf 3959775259) (lf 3959775259)) (lf 138554371768492) (lf 711654512359882780)) (node (node (lf 51129237069845) (lf 1116991671688364084) (lf 51129237069845) (lf 51129237069845)) (node (lf 1908935) (lf 122060286967896) (lf 1908935) (lf 1908935)) (lf 8523833403) (lf 1144021519011135528)) (node (node (lf 864779649745649816) (lf 5682236762817187397644) (lf 864779649745649816) (lf 864779649745649816)) (lf 14564384981) (lf 141304224751809) (lf 954870336271843392))) (node (node (node (lf 4764803079) (lf 5829873772398985314328) (lf 4764803079) (lf 4764803079)) (node (lf 1433647) (lf 108861583835156) (lf 1433647) (lf 1433647)) (lf 61029942616163) (lf 3506545)) (node (node (lf 2080579607) (lf 85769423945756) (lf 2080579607) (lf 2080579607)) (node (lf 8389091373) (lf 8781623044573571514400) (lf 8389091373) (lf 8389091373)) (lf 1657395039200723048) (lf 1035913685531148316)) (node (node (lf 121506572230805) (lf 1116998268758130752) (lf 121506572230805) (lf 121506572230805)) (node (lf 14430150867) (lf 130857722298476) (lf 14430150867) (lf 14430150867)) (lf 141304224719085) (lf 1144021519279570988)) (node (node (lf 95119098552453) (lf 8117261023746805940236) (lf 95119098552453) (lf 95119098552453)) (lf 9224371956933029675162) (lf 3293453) (lf 963886881576763476))) (node (node (node (lf 1171595) (lf 7896161310237346398232) (lf 1171595) (lf 1171595)) (node (lf 134152768102548) (lf 8560289130689348747284) (lf 134152768102548) (lf 134152768102548)) (lf 1044962122311188646) (lf 3359103)) (node (node (lf 84628054252200188107210772) (lf 9150395800859894513704) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12953575611) (lf 129753781469226) (lf 12953575611) (lf 12953575611)) (lf 8389566549) (lf 864777999202385950)) (node (node (lf 52228882915343) (lf 1035953266137808996) (lf 52228882915343) (lf 52228882915343)) (lf 134705007206549) (lf 141304358887615) (lf 878304193998700596)) (node (node (lf 11745435815) (lf 118756651761676) (lf 11745435815) (lf 11745435815)) (lf 1826911) (lf 3178785) (lf 117660831187030))) (node (node (node (lf 1319055) (lf 7084306414808068325404) (lf 1319055) (lf 1319055)) (node (lf 4362543129) (lf 130852219371546) (lf 4362543129) (lf 4362543129)) (lf 15638257833) (lf 878307490654584856)) (node (node (lf 1270031589472165906) (lf 9298275998224501112872) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 140750441922744) (lf 122060286967896) (lf 140750441922744) (lf 140750441922744)) (lf 13872528070710125199416) (lf 864783496760524840)) (node (node (lf 53330676293663) (lf 87970057289736) (lf 53330676293663) (lf 53330676293663)) (lf 999917878962176198) (lf 70927023743073) (lf 1144021519816441908)) (node (node (lf 1044936279962468488) (lf 84671925010446) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 70925010329693) (lf 3309885) (lf 136348770959456))))))
set_option maxRecDepth 524288 in
private def p19028 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x97c14487168be307bc0c986c706a202a434b85f1028a0ccc031806107aa131c3c987170ffe0ccc031806105120c0417282e3106e0fe437883e502fa29b414f8aa88be307bc0c986c70b62066c2f8460589ea15222f8c7ff0f660da42c7883309ea2e222d8c06100ba05422d7c5af0c09064e0f783510fa20ccc030805d0032002c0888193016a03b43ff83d7078a16c4535812d137d16c609081171395064e088835106660f5c0f783510fa2018402e81930b6217c430b8127022626fa30bc06100ba185a0c9c1ef06a21f442d881ef06a21f44321869707461c4c0c98717970e209a389c7eb0ffe0ccc030805d0de20fdc1f18a57152a046c4f74643813e290a30bcb85144117c6030805d139628ac08d8a6a8b9f0ccc1eb45b1878a1ffa2bbc8330b1a209a1bac2df05490d460f78351104d08ae030805f019e08aa1a8c7ff09f6162c2bf8b87106620dc144852104be0d742a441ef864e07bc187876906a2144c14a87990ec10d46274877b0b161dca187c4ef051e144a0f7c01b04a6002c19381ef0a2613ac0e884ed09d21bfc18783510faa162c3e64351864e1bfc3f381ef0a26134c27584e909da006c129800b03a20c3c1a888150b1620321a8c33307aa0e241d481b304ee094c00c800b01720d4434d858b0d250d4606080a104ae28d42f883ff0b620dd2187c00b04a600643e087f503660ea405c8689014228ca150c65b0ba107be37f827704a61f9c1b583270666018402f801900160e241328269052a142c14d83a501720d44187879d0f4a19f427380a1018215dc3c086430f7607bc290856b07be0fdc1b981690c2e05cc2d885cf01bd07be3ce84e70f4a0ccc031806107aa1edc1e18a59144228ec15081ee8c870dac199855107c20b6c1fa81ef14bd15de0318061055a149429487b70aea1eea187c36b003a0064199834904ca1c4c187864309960abc3c38525044a200c2bb88068c87018c03082ad055e1e1a230c5b10c86130a187c0c104d2099c132827706d6018c03081850b2e160c230830f055a1f340c280c10142037c38b85cf0ad616c41ef83758c2e0dca187c0c109961e1422f833d01420c3c06f837511d2173a230c583003a0064199834908c2132c3c28747044a1c6a3c2cb950a421f623a3c58f030a09dc05080df0e2e173c29085b110421e542fb81db17311186199806300c20ab423083f70ad61c5a230c58f00c2017c0b48461055e1e52230c3330a9206341eb43518fce0dac00e83a505360a5437f8277064e004c1c48a3706362e04389826704ca09dc031806101820d443e084610e8e2e542c180e30fb2173c29085b1055a17dc3c28b9985aa098a1a8c0c100c6018419e84e7014203842e785d10b6216ac30b861506e60d4415783ff054a1e1a5c0c79d0f4a19f419e84e70142030407085cf0ba216c42d586170c2a0dcc1ff8350946f0e9414d850b052a1bfc13b82530fce0c9c00d800b07122e040e88a370f3a19f43d484e7014203040d980e104ae2e5e5ab85d0946f0064005825301721c4c0608b970f821fec3fa80a108e606cc51b4b9784ee06142cb80e30f9a20342e884e7014206cc2d585f304ad2e0600d800b082e10dc21981cb092e2e2c4158b810f5d2e4e20b845e96af196c2f947c98a5215aa3a3c26904ca018402f817302f605a4371446183b607643e4874708c212b43e685810fb107be13b81f103de2d5c12b47e7864e1f9c289829507422e4a317c6610c5d2e563ea858f0f391f9e1d084e90fde1f742c587e697271e843ee85970fcd1e662cb87728e37163c2c187170a4a20ea38bc583055e1e62389c6890b2e1a4a37fc3270e2e1c4c38485970b161bfc38d8295172313a4289463b8c7a18ea097c12f14352e3e2cb857f0f752e3629084d097172e2c2cb858b0f6d2e2e3d2858d10052e262908548970f1ecc2cb87fe970b2e0c4d48119135d2e0e091811514552e062c787fa8b5b16b42e94adf9066131c3c9422b87e605c2112c52909a1087e031805d044a087c56f822b13a1087e10e821f13b50896031805d1596273c1128ac096ff160c3d748ed86762662474c6610c2d093e2908568849b0934135824e8e07018c0d28210852f0a5c06380f48a9f0cfc1b2454d8766042a2a5c54f098a152a263c52505551176279854c88771c2438b83970e0510d647688e9072e23aa183c1e50832117207cc435098e10ea079c0f904d203ca181c30704ca0c0a5bec4ed0a2d2dee49e89590b2625725bcc93f12d215dc4b54b7789ee10ca5bac29703fd18c6149819301ed16a62d4863096e70a440ff886984d60bfa1b4c8370ffe160c3d9436386c613241b44867898a13341b0420183c211820fec1fd04ce0802432c2990a2d218e432886310ce0e2c4344b71815e0d925b7c29b0a2d219642f8865071a218242fc391072e217a5b6c4eb0a212dae06783f305e20e04266856a96d305645b3c04100e12d961a084d096c707940f184b08bdf16a42f74b61876a13422f6c6590bd92d7e01e807292cb25942f64b5d87720cd25adc03f00a52d6627485148c8b196c32246098cae18225abc2630be219842fb4b55808201ca5a9c6570b812d4632b85d4969f175c4b2c6590b851896313862486e70cf41b948fb85d614a415448f791f6259423988f691f7119423488fa969b01ac11e4b4b818e0e025a4c0490635) (ReplayFast.packedGroup 6 0x17c2ae89a10dde19b43788089065601641ce86f516011fae384835102d208ac38982e5100e05cc57a83050b0e103c14a89fb0de11c261a8816904561c4c0b986e913421c242ae83028e13017402f80890606018c02f824d0e9a16743fd87ff0656016438486e588ee2b745078241161905a61a888070a5e05cc030806300be1b94178816904de092c3f586890fba1d3441b87a514461cac2ce8a0b072a1ffa41bc06300be0d4437282f102e601840b4826f04961fac3a687dd0d1227e40b588070a5e01740448a2b1416157441b8af494570e541c787ff145a1f023f5c06300be0d4437282f102e601840b4826f049627e40b588070a5e01743f586790d0a28ac2c78af501121574505839107161a5c3408a2d86562df2515c06300be0bc4030816904de092c33c867d14461cac2ce8a1b94160e4434b47eb8dca0d44403852f02e6061450d8a231416103c1ce839315ea1fac2ce87a09417018c02f8a0a9447018402f816b0aba2bd43958b8b0f5d286e031805f05e201840b4826f049627e417e87428dcb0d442e888070666018403183f713421ba433686e50dba0e4c56b829f14e91bd623b86d286a3201c0b9833300c2017c1a883f502d6268437286e90cda1bd41c983e115fd0d461a88a1b100e14bc0b9833300ba017c41083f9011216841958321052a145c264837e94172b5c505824116052086030805f05c6033c0b443518a5e168c57a8b8b06a1201e0b98a0c8aeb1adc2ba86ce8e271c4c3d288070d111c4e38988210cf91c4e0c28712943705cc1998af50e560fe44d086e90aea1bd2506c05d00be27f6194808893f7018402f8a0b02b229d24fcc06100be2736134826502d11cae030805f0e5526c6330865e9343018402f89a114f2056450649a180c2017c0ad815d13f920de1798b8b0ff520ce0c987b2905f057c07f435186a21fea39cc19b0605190e17086428e570b8c182826902d119d63958739073a19d2415c60b0c8e1712413c071000603fa2fac64f0be920860bf866c900f05ec0c286e88fcf200c0c2869a8fb30bb412547cd80c2017c02e89cd1372057c4d047bb882a108a3cec06300c2131a3ccc1e108bd1e1600c800b01da02d239ac2e10e691da608a8a248e8f1094268473583be092a1aac35509a1133626685488be305b42f8871b853213a424385128d4f0bbc25845f182da07bc14886a70be21ffc2bf818f106d17c60b681ef052217c2353c16d03de0a4441385f1831e1c6a0f7c5f10ff607bc41345f1970e17c42c887a48be3164c2ca87fa86d31a9c1b44351971e2dfc4174301849612c20c7c2e505fd05b60b685f102da0d442bd85910e8e063c1498301105d0d463a3818f02da0d4439a829306030b94180435186a205b23a3c16d0f0a0d440b685950f0a1da2353c6a70e8d1e160ce818e8ef704dc4df45d185d617422b3c5210acd1d86030805d0ec21dec4d8811514451dee030805f02ba056c4fc476180c2017c4fd8a2d02be286a361c6610c9117a631e85e88c87018c02f830504ce092a2e8c06300c214a415645ab8d961614361427785120bfa0c7c16d0b56174413b818f0e561cd4290854b0a9213d4321427782da16442bd882f02da063c13b816d0b2216ac030805d0a420dd43b0854902a61e3c27a86c305721dca3b4c5910f5d1d1e3dd8595100d17460b685d10be11936327864c831f063c2c28591100517460b685ab043217442c885870af61d1a3b0c019001614842a484f309ea02e23a3c82f1056152c290849b0e2f13c42a445d18e2e066c1ba85d10f0d1c5e1ba878700c201740a885d1857a1ada2d5c16d0666006400585d107ae1c5c0a280b90b560a2418082e50e371c6c39ac8070af21fea38dc5910af620ba38bc16d0ba20ccc1eb806100ba052c0cd85aa8e2705f436f46ff89ea17ca2d6c5ad0ca517460b6835d06b61742353c57b0afa1e922f8c35104ef09dc0b645d18be216ac2f983750dfe161c2bd85d10e2d0dd6031806106e91746031806107a6131c2e887130d4d1c5e03180610ef620ec15b82e5054a1e52389c2bd0eb91bfe3c382b70ed117c62f8872b06a2018c02e85f30472190c40185850ff517c619985910b0e15ec13b85f30be204441ec882f0a42151c39a864380c6017400d800b046e125c0e845f38512097a2f8c6c307a620aa2e8c2cd056e1aaa2d5c27706a31e942c987fa84ef16440f7c5950f5d064e0c988030b121e920c9c5870b2a1eda0c7c82b0b0e1fea0b6c06100ba1bfc0f781930eee0d442f8816d031e09dc1ae814a84ef018402e8019001602e40a5418f8dfe07bc0c9877706a217c40b6833300c201740c7814b06ba0f520c7c1ef06a217c43ff86ff03261ddc0b6806300c201740a584c701de1e4c15787b306020b94413857f106d05b60cb87ff0d2e05b405087d107a6063a0b6c7ff02da063e419858f03361eca0b6c69702e609dc031806100ba0e241e984c70fa20eac3c984e7031e1bc405f80df0ba216ac2f98257056e06b40d987391022125c11d416b82d609b40b64617823e26e21a8c35100c201740a885f183de064c2f8877700c6018436384c705721e4a2f8c8330ffe162c413435183de064c1a886c703361c5a0c7c18f06d208ae178822a86a31ddc031806105a20ae456f419383de018402e81930d8e17c40a985f103de0d4419983d509ea)) (q (ReplayFast.packedGroup 6 0x6ee0dd802481df03bc3384ba585d614a415345d582b203fc2ea81889747176c07f4ba1802a07425cfc2410342259403a4b9d86120cd25cdc15d080a2e665c38b9583122e3e2f185c69717012c1384b8982b201c25c3c15d00e10dde1bb8348970b01845ae4b838356106a5c0c1f116b52dfe06b805096fb08d401b806c96e313bc14785149693057c03a4b03816613ec05a4b01816602d427d825c95ff13e41304adf811a046c4174adb835610da56bc5430939087618a823f087a12c20d0c21d0341081e1b68312834306841034aa9803202d2536c42d14d929e60498348906720cc12f40bd862a02de4158b54801b02f400680b694db109c5364a7587761342536c4990fcf151429e85ef0fce134252fc53f09a129662a1849894af063403c456d85d614a42b6474788561d1a51dc5990a9128de1208b5e946b069410a4a3385ce0aa2516c4f30a9128ae30485b2944714ac3ab4a1b819203340124a0f96a601c22edc5db0b8e01c2505c08d01fd27ee2d986090625109e0d3842693f304ec4d042078482081a4f7c1a3004920de01c88369373110c18a46378c6e183a4d0c0910215217e22884b08cb700f4038464f81ca03ac1384427884e191e227841a84c718ec13145f7842e17dc109463d82be20bc00180708c5b018c19a462b82362e0a314c4fb16e1181e1ce885e8bd7181c2f546018c9e18aa2e4c6010b91188631e862c8c17196c31445ff8c4217fa2fdc6470c15098e2fd82629163018402f816a8b830d142e0410980c20422086c0610219043e030810e842b018c10a431b86120c6a03cc05f00f11c0e1848b488427018c109421180c60842085c06102150d26185834880db0174036441b861a106a367c0630d9d17c62b785f082db15bc0b6463584621c0a30fc6350c3d20ee030801f041e043241bc27101d6096405945ef876217ba31bc6210c6d20ce01c81ce8087010c0228270842f018c10b4743875a0fda322c02b01b60142313c03f0c4d17e601f87428987098c26186450bf107560fb8270839b075400781cc8cb30d041df45ef875e1342124c8fb1066092415245dd8bde17722fec2630c0e17f22ebc6590bad20ce12384b2900f0a4417e47fb86b213423f7c5b50b7719642dd47eb838207f23f3c30b06691f763d387bd0af61ed23e4c3ad07ad1ede3db89ef024a27023dbc12102722a52293c5270ad509262af824909651a8e1ec83d70a4a13cc351475785d20aa23a1c0dd00a11cae395812d022e04c44df472b8e5604e409289b88e57272c0908a6a8e130cfc1cf83828deb103449d41878bc6061a379c05d045e069410a46f186ba0f5a377c39511611a8e1ac86a28dd3101406e81888b9b19642e646e584da0bf2318c0c50c61195e0d281d08bab175432b85de8dc714342d046d7875a0f622f2c6010bc9185614482fc85430a8430a46d3828a0f5a367c1ab042d1b0e13483828d7f157425946ab80ba00dc117806c8d4b149415346a3866a1a6e18684d085270a4c17e468585220bfa338c2590171178e31a85e28c33196430c466d8a1a1692330c3ad0ba5190e1d683f88a9b0184048854c8c4f00a402945db8c6a176a2fbc1a50479174e2ae83f88b83032c1c0457785d61f222bac25f04ba0a9401c81b7012200921b4c29903fd02a6054822b851a097a0eec07103b301440ebc5c10cae16ca0c9c833032615da0b4c26904ca05c2071c33300ba08ac0cd83d901c605a4092812113a905a6030805d06d1038e1ba822b032a06740cd816900c6017c35b86cb0cd21a7c35580bf05b215d457a82f905f6190c2ce86c709aa0a1c1ce85010c92194c33086270bee174c13180e303ae013c12586a503b2077435186bf08fe07fa321c69f0d6e0ccc030806307f21b3c1f285ab94f20a7c56d45758d9615bc2d58575052a063a2dbc5bd00a616c632385b68b5716ac3634369937604e453b4305849607a4257422b955605a6030817300be08ac0b4830502d62684374805d0112283433883510dde19b402c81830da61a7c2d8830307a6167c37186f1073211dc580430580ba017c0448a0d0ce20c841b482e50b360c14127436986660fe441083f4860b0ccc172855d060a1cac321826904ce0fdc2588383099e117a0b4c1730d360da4506868504560bcc0b48173066627ec379882114460fd234dc16900c6017c126875702e60da45068a0a8d0b05a40b9806100be05ac36b436982d2200c0b9822b06a21a6c0be83930de620843f7422b82d208ac1b487b7100620ec2c185a315e9197e361865e86d305cc50683688c6719643194369845605cc37289f906d22bd42d281730dca27e427485170ce3017402f8519865602221b4c56f06d217c45ac422b8ce21c4c28c867102d205cc030805d00c6017c0b589f9045628342ae8089049a1bd42cc86850e121e943a187fb0f651a16031805f049a1a243428a1b0cf11c26031805f049a06143a687dd1456282a37ac7e70f6d14660b9805d00be2bd437289f903de2834044832b0a311b9633887128daf2684379469385362d620b4c1690ce305cc1a8c05d00be015c044416982e60174031805f100e0d440b4822b0e261c243f5859d0dea0934044832b00b21b5c0be86790d2e1a4c37286708daf018c02f824d0cda1bc436b87fb873a282a37ac35102d208ac38987eb0b3a1c24403817300ba) (ReplayFast.packedGroup 6 0xe7c1d983ad134506fe21285ee8353032c01240c987660ec401d83d111f60aa42d14015848e295c00a8249042d00ee03f803a80ab115418d403b8766098c511805500760eb41d9826302d208540d281a9035607ec2f785410a0e0c42034c227159501561d982631446015403480c880ab0eb41d982630076288c0b4800f037e085c121805503f100ee13183b3075a0cc4199803b0582082c174820f143605c2105c2c10076098c0648541084e0f72064c3b3075a0cc41998bd302e2033406486cf04160092160c2630766288c10a81ab0bde01a62a0841307b900ee1d98263001e00ec5118214807701a401d82c104c60eb41d9800f0bfa05c40678a23042e2964256823d0e062e0c01985ef0a820f74276835b09120cba01dc1c70ca617bc01d8425168d00ee1d682630766003c2fe81710ca617bc06784bb038e2f5c2a1823307ba021c197835d00750b0616086530bde105c25746538a82140e27b83dc8583098c1d683b3001e17f40b8826f0a0605a425984af14b208fc32983cd0a8217bc2278069047a2eec160833b1386253c04689b28ca706542d145fd85da0ba410b4503875a0ecc13183310666140c1ee85430a82288c5e98171019a03242f786cf035608fc012821502d205c41378069047a2eec50a450384c6118c2138503079a0eb41d985a7074a169c2d185170abe09a40b84503832a098a25dc4550e05109e1e68263082713b4188c1950b4d098e18883dd04c613dc24c84ed033e0ecc1d882a90b42104c25680850bed104e04283b30622098c1ee835f096208fc1d689a3073f28f4539808d084d0b6608e89ba8583254c550426386220f740cf83b307620aa417d8173073e127411886cf0486021c13189eb14c1098e0fc825d091615bc25083c110c6238c281826311ca12ec31c864d11be0a0c46e82c111c10a0e26d8bae84c7104c131886b05a22152131c2d90506247c48e88d304c6244a16cc28305a225a44b388db1262098e25d81db05b202fc1314413850a104c28284ff09aa136c48d839d10ad104e32886530c76189425d88e710b2104c493450389162104281887710da17f443c4841915221f445585fd897617f432686388a07122c28184bb0c7218fc3268625109617f4440884108270e74209484b91420aec46745fd850a13fc26a84db1145140e16c88e5119a212c45f889f11920a141ce80bf0a06076c2fe48e383f2097447188e511f2239c46688fd88de232247cc92d08de24aa473c2c105722482472c8fd110e0b0447248e3934a238c473888508d62222473c8e7058223fa473c46b058223e2471c8e708d6238a4d2c47708da232c48e82d112cd237e47f82d111bd268e4dd89a3135602344eb494f9366270c4d2894f13e92866020803d13091bce01e8052873f067c50c831107660ec415482f905f612c4121839f17aa08545ee86f31492106c2f74a49833e12c411f82fb05f22f740e381c504e2292404780b294930eb41d98a1597be29f4524808d14292f7e5ef8be117c602345f2c33b13552f8e19d89d6884f28f408d842693af275c4a789aa97c30cec4dd4bdf8676268a50aca1514f92f76042823c942b2944599894f1429109e576894d14110e7e1ee83b307620aa41d783ad06620ccc213839f0b820e0406885ef0356085420d802517af071c07c439f873e0f72213c39f075e0eb419883330b820e0406885ef0356109c10a8025168f01a411e4a618b3a12ba50cc19f05f60c441ee83b307620aa4367886313d711f41d2851692a729845a38a19011a253e08e894d9692252e5a7882e90c712b42d04311833e15042cd84af062211542f7460790c6181c4a58393071e253a4a5c94d0732254a303c39b0c0e0e544a54311833e0ecc1d882a905f60be42cd84b3095e150c1e685410b3e08fc1888bd5042a0eac12189eb00ca08f45dd86ff17ae00cc02c81d117b711ec5c94bd793da0cba5eac3310666007c00a800f01a6078a5ddc039177602d24f5c19f0b3e0f341d983b10552150c2a0859b095e12cc11f831107562f540cf83b307620aa418883ab087a0eb44f6808513d527b622785ee93d727b45eb89f506da27aa5eac08708c60cba188c43d075e0eb4198833306d62f5406880cb0bde06ac22a8215004a01a45ec89dd0622268a5ecc33b15e12f5e4d289eb062302dc1884bd5862e0e1a5e9c2ed0d9f1b3c2f74bd182ae0fda5e2c10d178a042a5e7c55307d92f361b6831380820c4a5e5c03f0625172e06b8113011a029c2e58b53175116b624383a510c9078e01281e304e1148e291833480ef064403b816e85bb0b742aa450389b6140a154c2df0551037e26c839b01be16b42804bc989ea02a25e3c0a101bd2e8e290856a8c1f0eb419a45a980822e8a23cc4790b52183a5d6c525042926865d689a0978b0ba43524bc387660f5a5e0c035029201b25bfc02b16fd2efe1dc813d1341283e50785b282cb04ec0b289a0977b150c1ea4bb189f22ec25ddc08f04e12ee620b84d0976f0edc19a45fd8bfa19525dac3ad02921bc25d9c5c9170d2ec60e2825c974f03745d34baf84f613fa5aac24116a914a62e185d701fd0bae29482eb0ad12eb6174810c973305742008b98975700ac01e8b7f0b662d4c5c44ba982b2196a5d3c03d173517662fd85d8868b0d141c149fb827e19c6048810c8bf317e401f836d13f5))) (q (q (ReplayFast.packedGroup 6 0x1a6e10a8a330421058e0b180fb106d1a3600880230395199e048810e84bb13e412e4663898a132c21b464d893610dc278849c8bab085442c8ada855304642ea429b85520a6a301c1110d95155e2c285568be300a442545cb8056172a03bc2ed00ed030e1c580c28a9b0b6c46f451f89b6218a1bbc3b506ed073641981cc8a030ecc5ce445d818a05ba1ffc54307b10dd61ff8bce860b13e421942e78d4e12ba16ec063176d0af609f854c8573000c2f085cd014d0a5e06c8188850f08cc0364281807a2e1a12fc30b0d3508ee2768510843b08742d9416587720592083c107144501c60ae840100e108ae19f837e841b083417386a4843f024408440fb8612012c4f740c387c6030a071c4fb015e08aa022c28509fd00ee0308063043e15bc0718815098e1e2c01d872f05620adc15e87a90eda1aec2cf825f0be62f2440886630f8a1a343268287008900ee0718815043e15bc01d838901f61ea42cf880d1022097c331864d05021c3411d87030ed90a0614284770a09097e030806301c6205426382970f1503ee071881500c2018c263878b055e1db415986bb17921a343fa818504fe097c40c82db043e15bc40682f701f6180a12fc06100c6038c40a84c70f16087c2b7859b0b321ea43fa881105660b54157825f05021aec3b68655179216bc346818505ed097e0718815043e15bc01d83890b321484408880d0502140428284d309b6136423b876d0f8a1c34145825f04760d7424d845c852f087c07188150b362064406856f052e0b6c28f82f90aaa0ae42538750852f038c40a821f0ade166c41087f510321bb416d88da81c714bc07184990ba21e2c02e8063057e0a5a071c0e30a5e168c10f42b980c6017c182824c81c714bc071429784721cba10fc03b15ea17c4071803b15ea17c440a87a90b1a203207dc9b105b900ee01d80fb0f520c0c39c8375033a1aec3c587f50d1a0ae43b68ae916e2199a07dc03b043e1db45b880fb1021087e15788e081f720342c98af4807703ec10f88cf0e5e017400d800b00c60a5c01d421f81f60174031823901f6006c00581d3043e1cba2d6c4ed0b59199e1ce8810852f073c57487f5052e1e5424388108aaf135423b84fe81f715bc03080630932131c2a1878b01f6204447185990f5220643fa88ff0aae23e216ec51f05aa018c02f82dc8aaf05cc0308063098e1e2c28f82d5032e063434686ed04fe0f942ab86670b5e0bda07dc06100c61264263878b0a8603ec3d488ff05661aec0cb87f50d1a0e7457448ff80c201740a888f985661aea07dc06100c61264263878b0a8601742cd80fb02a21cac35d40fb90321fd41998061033a066c0ca868d0d761bb41fc839d01f60f9454942dd85ba15543a884a10499239e14488e589ea0972471c59f052a2d62470c2c70f161e7440a470389b61c0a3f0c4e90a210b7625385810a3e0b72156c2e705591e5614b881109de219214bc391072e0e743f087c50d1a02bc02d82968f030b9c259475d8f021d7416387949043018402f816b066620842cd83f491bf147c2ab48dd82ba2a4a46dc51f07ca155a457c4ef115d234e0278088919f01740318238916305cc458871291930a3c12f48af851e145a455c28f09de0972401c56b095d08ee02e8063051606f411d825d09f213d424c45f389f602c42f946cb8d96200c1e487c091530ce457e47d58faa28140ad8a168fab057c0ac8abc8d971b2c1e283c70fa91b2e35883c30d95229e184830b06212286020882b137101c603883ea913f172431142cd859a108a44ec3391655223e5c7865a911b044c505488b808226e2054c4ef01512206570822113cd21f60168b8090ef105c22d40718c461724038486d8b8e187c1f64161807e2d6c51589b882070a7c0928102812b02540b0810a90d710c421484d090c709ec12b485b82ba098a42cc2311469215e2168855846a126a10ec04116a6182410e807290a72f340208bb30c21212e0968066862718245a98041062601c41b58bd0862b00fc18a4097812e0d22421c3ad177921061d6862c86e709e45e340c381860dca381c27b0a0101260248b8a8d9f1b3c49f857f128d1b3e2bd85911285195e0a08bc28c7b06441fb460b80ae065c07945fd875a0fd22fbc8a711660abc44e4541927224cc1c689348977007c00780b8884f08e432b823c873f06bc56942c985920e7c04f809d12290e7e1cf884488270954421439f90a6028c42d4311818e0e0a07bc26d04ca03da174c03f040d0b36305864a801300245d042c9908a226c05088ae8583057c32d41a38266089c033404587361364280403383460cc41998033008a0092154c2c9059a0af44864247848e0a6c44582af111d0a6e12382b30572240a131c03d141e014a123c88d12020b14482403b807608b4034c22313a100ee03489da802b091c2a080850a8600ec00a83b3075a01fc0ce85a50abe23ec367823f0486193c50a4249947a04745394247802a00ec0ce85a683b300f40ec8072848b1664107c47d095d051e121824504e100ee01d83a9002903262198231086d00ee01d80150536145c24085ef089e2e0a01dc0150a8213b40cb83dc802b0ecc1d6803b07a205140a380150192066c2d385a309d623ec24c85f7047e2852105cb5116a618f206fc2870142037a064c3b30076005406486cf075a0ecc0a28147047e) (ReplayFast.packedGroup 6 0x23429441d783ae1bca4a9c379063525262eb8100924f0ed419a485990b2069434d85250939242e119821083af075c0394909807e087402943738b322e8a147c2950a25073614784ef039a22aa14dc29b172e0dca483c06b02a923262cd82fe835313bc46440d181a206a2070c0c1071e0382482c035050d0fa620183e885530234154488f83e2216a0c4c88f031123f61d285a691ef15cc4a98948834306844b28a368a4f0fbc2934569896215a2477c30b07b20d9a296c52d04bd185e24e8438879313e421c43c785ca15aa183c3c713920c1c4d6412f825e0f244df89af0226272a1e4c3c90c2e26a21e4c12b0232269a1e3c139149a049c559425d84ba0f1c477890a878f0f241e3890691df0f1448446bd86660cc4012465f92e227640f889ce8237046c091811f136d046e4f9811b14b913f635686b30da21ae436484d909f915ee35e803b004913f61cb857b09f9153624088ae89fb13f432f854c81e3015c07848cb97621272461c8c31566045c54248c382620494533472f827204944dd404b80961cba45ec6b1072e1ada078c19d01e122ee19883d6910b2a2409089e4845b08841168ae088eb11d445d888508d6221a45dc47711f911d644488cd08da232a20ec41d08ea22ea3bdc8bd0ef6269c09289ae8ef704743bd48bd8266241223ac47508e21c5245dc719105211cc409463b8c7623dc4b188ef12c122561e483c70f85224e19c89e490f721ec44988bb07ce230a449c3e507c622f243dc87510e60f8443d4891862e0e0a15cc33b13c509764498895078622420ddc1bb04b9082e0ac820b124d0a5e0ae8b9b05720a5a4e8c03d00e1270e11a81ce91b70d7446d49b980c608c442c81a509361274218842911fe149412f84d107760cd205ec041017914462888b6d09d21262145c1bd051526ce20b84369363135c23884fe9313017c19a48dd8a860f723eac7d514d2237450048c58936127421584251189257e295869a92372b1c58281f11311079e12081e691eb0c2419748f394e20a7c56148f192360abc49d44cb899e132c1df4555898a1552477c46d11e519960ae8159153918ee31d866511e2119c47a466588ea11bc4af463b88ee11ac23888ee897f128c25f4555899610e225fc555097e18ec33249ab84d609940fc49a5896612bc0f4845e8bf300a42fc49a195be2d3c16048a191422da24aec15d052d0a2e14588e492870a2c13840a781ae029a410c57316f225744a145738aa215ca40ac35d1029106e214841a89cf02444d0429b89ce0a6a2abc14510410d16142855680ef031403b40cb81960d12351c3ad0d4524d606b893493471564257496f8082157405ec4b3095e08fc21e80bc8837069c22a841a92db071405c4969895e0b9c293463790ce28b230dc61b0b85061e0c385c689732bc457784b915e9079e445863703cd259e5398aed02be28224a9c95d16f225164ae89668ae715cc5bc895d12a515ce2bc85810ae625124b3c58d12dd25762c9857d0b1225b24a9c5710af624ea4a7c2910f2910862108ac4852f101414b493f82562e6249ac15d03b924ce01f82e914561912498c35d114b0ecc09f83d680cf00a4033441983ca106422f429b84f2028412b4227844e2b12123c2470536229444c82b11135229616182b7114924b64968931127216044ae49318afe165c4a3492d8b2616442bc893c81eb09bc13380f48dd3056c374492b828a03b41ae800c90bb0d941ea417590ba05f40ba88b290bb21740bc884492230b1c15a8910917322e415d88a4851b02d414680ba924f177c0c4491f819e0e0243bc4f909a10c1e09589e0837f10ac0df4201840221dc18381ce8c1b00fc4dc43e986da0ba42a9860d0c3e0fa20b0c02d03e2058223cc33715650c5622184b503e2108423c8314923b0cec19b89e0922b0cec4b94913850a07ca446c337163920de19b8a4c8c3b0cdc4ca461b8bae2232255c33b13c90fae39081b30e61031e063838483cf110c25a84aa81ff0db40ad83eb022e186c30e85d70bf6079c07f45dd844620da07ec5dd01f91936186864c921b031458044cd89921332482c12102722882481c359012602d2480c4f706c2133c21b4207807a2dfa04ac1450129079e001820683c7078c0f3827091ff2eb434d48f9973a0cba470c4e90a91237e00f800f0976065c05d48db875a1b4a467c17903060772462c53909a1218e0af8bce90970b942594837853e082400380fc86fb01241be831a83bb00f40ee4833803e003c05d416381da05141ae878b104102561d98095028a00e403083b313f202440b1435b862e181a1aac35b06a90da60ef836889870b54261482186ba0f7240cc14507b92056076814507ba067c473800c8f5303b41ae87a881df00e4077481188ea2312406c4f108711fd604983608f8b07540e844ad895a122212cc25900191ea60a280b48f2b0b8417f478b91ca00323b6c4f706c1029e09480a68ea30cfc1c1437786ae0dda397c45906350dde04983768e1b069c20d4671827a19c2381c33d098507d62ae85a4811f00c4073808f016907560fa81d48ddb05041d983da87d7056c1f5462b85c60bf2206c13d043d07261d989fa826b103417a818a825f18ac0978127026a29aa097c62b025e28820ddc1c90375199e0aa866702a11b2e19f83608d77069434d46a789ee0d92352c3bd14e9)) (q (ReplayFast.packedGroup 6 0x124c4164143883a282a040c1f9093207e40fd8aef028602040f68af5061a008c008801d0a5e1f9c575821b0f5606c410c87b105c62b140e889c304a618144e9852102721f741698b710bfe0cb42df806713050b8e0d681b3146e1d8a0d8c7ab03da008c00881cf0e4a06c456241af87d606bc0d8876e84370c3400e87e703f207ec5778af504360bfc17282df00f1086e0118011052a0a244b28ac5064e1c2a03cc3310046005c01082ff0f2a0b8c10b84b300f2043c27e41f983f62bbc57a8023061610b43a38ac503f2125c292821515aa086c2408a348d271ee457a85718f62162c3d341f983f62bbc57a84811465050e0a1849903f62bbc0a182f315ea064e2408192828707ec5778af50d26050c27a825f0a420bcc3bf4143810207b42b8869315ea0c3400e81f9158a1f9c575870b028628f412a87790b261dd20a1c011004203b405981430e011c2e575830b15d21024385886909e60d82434c0110616008418480b9062220043e98791871a1f7a385cae915d60d8c3858a3c8d2702040f6830d00220c2c00e802109d20c9c5b886930ae21f9c1b080b915d62ba451e8ac50e170d3412a87648e030ce44e945718046004421681d081032bd42b8808110d2121c2c345899062160c3fe45878e16165c38a42998b1220a2040c0810b0e1c043d8857115ea288c3da8299064e2d622c3c58701021e4457a486981022bd4370885795ea1fbe50b8a75105116262cb8800849f0bc41274587810215c457a87ef0b0e162441a8595100916262c48af48b0f2bd43dc85870f691fbe24184988e332bcc504857984822b5227ecad514122bcc5398241053e1d020fcc2f5155502062b8871901022bd424c84831465020638c82910ae20bfc14881fb15ea0c3400e826d04d60b9417182df0fce0c0c040828b03f2215c243830300420cc4087801106160c241938383033a066c059877b117221ec27e41f995ea0a4413582e506060b8416f80810046085c4e781f88103126c21684830af207e404082268e331c6438f8af50e2a15fc3854719831e2bd414a87190e2a164438547918e2a1c042c6871c8b0f161c3d345898b12163c40046e1944e1ec22b8c1fb15dd144e13388688a17274c101c33915d507ee0fd846315ea0c341848203096e2bcc2b885110a26099c14a850b08be097c25787ad0a421634411457195ea080c23181fb061a0c242b88193144229243428799083a1b843d54685903e11c4405457188c62bd410184b715e615a40fd830d06120bfc133829108be1fbc40f4569861a0c244ed420388c607ec1868309103a1e6422f826704d6144c20e86e105fe1ec20fdca2b15122a145158a8908de10f40fd846b14d21ed4173868483f7118c5158a8908de10f440788290f620a441018af5093a20b40e085710cc607ec418826b03be15a2101c4970e6e1934278830904be29244a789b90a4a27bc418875504061e42237ca1508de20a2544c4630a262a2414a87b114af11b43804a2b88c62bd4549830f0a22144c544850b14ae11a4515846d0b1a1c3c24b871c945711a44078497145620b2234c46508d21c52549c6e1150b119c23288288dc30bcc57a8a850dc12a2614c85128dc3118c18588290326204c51084970dc12a1657a8a7d8b2629d62ca87fc94e3148412f42798ede1f1c34787e304f2038605080e094d70f0c35c4227844e274a534c30915e6110c5734a618612277422189e894bb13ac21b4203840612a4571446f88de1c5252bc30d0d1a10dc24d45139722144c275849894930c3400e87e70a421c5a51bcaf50c0a22ac2908a20946b0c2c24d85790a421d1a0c9c193105a20a42c487b0946728cc40088050b0a1ff2519ca33105a164441a4a338b16161c414477f944220c42be88288ed71dac2c1877e8af31cfc39b85790e75288651085810b2620e2515c58f0ff9289e3da8a238b221e9a510c7bd0af21ed20c9c193142f165c2c9880083270cc40c9858b0f711b86326852110d517762eb85ed0bb905f60be86eb030a1b820ecc02903b12856235846d0e311fbe23b87108c4f17c43f78626941f1d8c15d87829417203c387847710250ac61588725056e1d8a158c2b1055e1c820bec17d02f61e9a3cbca0b0e460b3c3cb4a0b856e0aec39e4a058ce6061438549c38046004421689c28fa71f0c3e98a0186160c241ce83910d060c443df49fb89e210ca4fcc36d07fa1f7a45cc33106160d8c1b284f307b1070e0db81c3004922b645c82af058e22b24f2c42d13c9064e0c987a7066927d61ea80b107b11fd600687f5016503262148431085a032424e49ef83d22e4c25749eb867226b24f0c3b710d5276e135845f05cd276645580b8808f011c0f5845e9363148427485990a8d09ee13d89b086a70b8418dc19d05250a861a0836081c30cf407082a106a50a6e060829a83330664149404980920c6a4ebc019001602ca051ca270266271a04fc0a3013e19ea4e7c081046d18ae4e6862a83d312bc0f484b28833106422f830d0049272e29c8498937f0cdc57549bb866e2c422f7c25f0bde26224d7c3b10a460f6a4abc95512ae162449b49a987fe06fc52c49a784d209940b7496585120a440e84963861a0c2c217847b134613424b0c5390a7e097a48fc26b04ca07fa1f8c3f1123d252e47f849c920b04f448246f392960b02294c2c102be) (ReplayFast.packedGroup 6 0xc2c3eb882d09461e6c1b2883d1782089410a8068808b07fc15f81db00f215bc18682cb08720f2426982cf008a19442f4891304522bc2167c2190afe0e7c3bc42bf8cfe0afc2428aee857f1b4438a88350e3a124410c808100f20c3418582cf057e1bec37e84f9079208944b188010e3d20d610c843d004612fc27884850e2a2094257871f09462cfc12f880d8a4a088c10a8ae28da30864337467f843207fc337c49d0523258403c41ff88c6086421e8079097e020402c85a7052207fc0ef84b114d105f618583090da20c440be866f0d1605fc33f4809866217fc1fa469d832e0f622b6c33107b21a7445d410d8ada0432333c331056201ac33347918106277a3adc53b111914b61b68790895312a43aa84a90a5a1d6a400c4a3167d1b8e03c85590dc61c6a34ec079061613cc1b3855b8a76097a067c07906160c241bf8383019e156c321468f8d1e1a723f7c36d16651d6641184a50eb11fb602c8487065d1c462ad825e897302ac1ec4469897211a440e84730e211dae38a876b10390b4e2d382d28f2301040384763831a043a3afc33107b2004401085f301660d8a30bc4f7061a008c008849d0c2e2ddc24281ca8e47066c008806b100e109a368c30b06120fcc1bf45f3866217cc1ec879a8cd71acc04e866b01421aa2366c01100421b44364468f8d2a123434741938e461f5c0c986cc8e47225453586b281bf2c1425a8b06817f19ac05f80de88bf0c34184876508be099c17e46c98022008430a80b881bf1b2433586b301be1aa2372c2690dc906a60088021035202d40cd8722897312e43874723852a004401080b909de027c17e46d1833602d2356c30d0612119c3cc8142883b0c2c1848791083a1a0c400838b06221fb225fc30d13f50b6e36886ad0d8a1b0416d84be88670c3424084328def149437346eb943a049452146e789d2097a158c2b10f061fbc3af42cb861a2032162c2c50d520acc3af42c5858a0abc35642c38662156c1fa425385861ee4129876285870b2c3be82c30e790b2e1658512810303e4040868c8dc30a7c391457f909620d21f2c6e10b4a2bd21f0c3e1101215fc37b43e187ca1bac1f086e687cb0f941f387de8fe70c3418587f290af0c2c3b6484b9052124439d425384a60b3c2894831866213dc477423980d608e2412c4f114e10786186830903c11fce27a84d08fdf0b0c39147dd8a4213a451d46e18fde1b823c8c3890d06107445383970f210f4e279830b07a60d9a3e9c30d06161d940a1857109e22e322b8c30d06121c6c22d44a9895215c441844a9894e12a440e47b58ff20e443f243f1914e0c2c1c883f10fc618a40d987668f370c2c27d83608f2f1f5c24687ce8f2b07141e4457b8af61b323bfc8cb09311dae0ed89128ecb11bc388881d08ee207a16fc2df054d1ce639281b30eea12343be47258e3a123438a471b8022007400b8021061207a420c84ae8d331204249468588d61cea2bdc0230022005c010857b091a1b121e4c30d07911606186830b10ed144e39282c70e41120e2898a0e88cf120c4148483103a119c40744838d0a1194235881288ff120c2c041e183c211fc22f468784d209bc0ff4683883a1a0c1cd839910011a0e1c4868b07e21a622c4c71b0d0e1624341471b8e3616241c987c28e371f7c1cc87be8e1717fc349c6930b1e1f7c1ce87ec8d271a2c34c83910d0d17fe198830b06120dfc1c180cf07f116fe3cb87208b1f0e541c988008b130e3c1c5868a8b0f13e421b42d385a61a4a02dc3a900b623d22c0c30d092613ac0e0849d086508b60d8873d045a1cda0d8c1b10922123c40b457f87c61fca2b8c4a5104914b625187528a270b1c15a875e89fb14d459444b9901e11b44054493861a2972053c02b014d027e172809e831f13ac0c7441d87121f4a1f8c39714010fae185892687af0b9446443c580ba0cd21bec58112890c161a183f0836b09a41be4135826204d20d7c1af0e1e1bec0da86f885b3057c53342998662004401080b907aa054a10dc1c101f1027e19882df0a59027604f8765013a1a0a0fcc1f902660b620fcca1f024226b20c9c3c5100901e61eb8af514fa01e41eb829915e90206186830480f30f5c0408af500f226c42c485970b02202203cc21b07d601e40408af5061a008c00881f903a213ac0c9843283f307e419889f50351086e57a83d703da107410d43eb87d622ac24943eb87d6124e42b83d6883b0f5c57a871b0b0d0fae1f583d701022bd4274825f136214943b582af0f12160c3cd43eb87ae0b4e57a821b84360b4c1ebc07901022bd43d886930f4e15fc2c887bd13621ed20fcc079010207e41eb854b0f710f5e57a80790ae10b8e24381d083f307e4169caf50b1e16343fe41f983f22bd410dc82d0b2e20120fcc0810a95063e18684330872120c34640798606066c18181f9002200840ce80b30512086c0c7807884370b7c17f4079851201e20fcc1f901020cc4185821b0a960f5c279832706c9086e57a8a330352086c362882d05a21dd210dc02106620c0c0ca810b15ea021419883d90ef6086a147c2e1109503fe1848b2516322aec59a80ff151908b6246873084371b342c586b883f70cdc57841f9861a0c24289845f010212e440e87390d8a00841988303032a042c043808516e62214234846f101e13ac1474069910208b403441b1901e)))) (q (q (q (ReplayFast.packedGroup 6 0x44040847b103a1ccc57884911046209416581cb0136029417083530dfe1b3419380e2814b0114040803f00d211ec399881d15e212440f98822813712bc01182110952088c5714081808a02041168af0810301140088023039e0afc02280110046073c0d78ac480d3011404d808100d1026e022803f06620c341848799103a1ccc3fc8069097e2ddc41183d50f9612441e18b2a80d31ab4577404580f20c3403480590656015c19480870136011425f8b770b421a0c172845f164101160348083065601640a184ab0089026e034832b00b201e42d387d315dd01a61858309013601a42b88079061a116c2ae80110042005c00e841904de0e1c2b4832f03c22bbc35687d316ee169c18d83aa80d3026c0f0807900460044193847b15e22ba4034841d03a2038c56285a10b4e1ce4172872310261c3c3fb83f10ebd026e01f881f014a2bbc193809b15d1029623381ff0ec9026e3fc830b06121ed41ce83110d2101a6198830b083a13ec1b280e313ea1e6a022c6ad167100fe04d80bf00d22ce4022803f00f20c9c2d385f3083a2c8a04dc04500f200fc3bf82890b4d014e19c89e880a310f425287590e820ad43a2404580f2258401f84f514e202fc022843d00d212bc59c8b3f00a21e54145848880a31cdc251873e807f02fc02280230136014c02880a5007e01ac09e8a8b11fe2b8426386e0814b0a44028c09b014a01ac01f81db00a62bbc24c80790022008421580510172169c04f819880a302ac03c83090b4e066c37283c8807f014c04d8111017e011421e8011004201a44f38b390186122401f8999065a015c59180b909ee215c12f80cf0d2500fe05f80691672011404d811106122c5c01f802900ce16e42de86090b6201445e583270b1e2c8a061c309162e07b402c8999007e00a42db8066814b014c04c80bf008a01e42b7873b0e421cf426d849d00d20a0c328864b0a2616fc3108b570a3e06b405287bb0e61029601180110042185c2aa80b905be0d4c108405380a6076c04d8079061602945278961118a1264215807906620c2c2d3819b120e0c9c42e40a580a6076c04d807906620c2c0528499093a169c0cd890707aa13dc1b2832715dd029604d83d300a601e429f854303b601142b780f900d61cec39087270e5a0a0c05080a50c9219dc47480570c160e8c394832700f6030c4cb81dd142503e6198830d061600840aa8153033606341f28225021d014e04d80bf087a01e452880691672014c24480f9026e13c4412825f07ca14ec0cd8906826f01ac03c830b0b4e16840cd82e5064e08f414982cf085e0d9207cc0bf00a60114346872104aa2b4a029c0bf00d22ce41848b170136044402280790ade07b42428059133200ac01f80530b6a16ec03389e700d61cdc39d87310e42105426b82cd04f501a6022846300d211bc07c81c10d0a1cda04dc0bf008a0cc4081809b08c601a409b81db097e03e423783db0382097459541db80d2118c337846f037b01643f5413780f20cc4186830b16ee13dc1b3854311dd040e03c83310022008405d80b3074e015c0818b2301c60f642d38b2b033a18c455c810b08162a2c08c86b8820701e4198830b04520ffc1b0409b817e086c04d81db14a1026e05f83310022008418481db162e0a1406a80570ada2664595802b007e01442da85d70672279c0368345032604dc0de86a90d662b4c04d822f15c22f140818a8a868b0e9c1b14285813a15b41938362845313cc27b8498813b027433541db80f2258424c883103b5086e05f807906122ce44b0821b00ae15b41978b29074e064a10dc0bf167201e44b08229093106f612a81370d5102fe0de848b008a02fc39b879504360b2c416877505a22d34362421b887a122c0de80bf1052011439b879503fe11bc3ba80790ade0a0c32885e9035a1daa0ffc485043502fe0de848b008a0cc418680bf090a12fc07c8b7703820f5439d873d08d613f205fc1bd091610f405f84bf104a12bc0ff84a9064e2c94071841c83ff0c9c1f285ff05c20c6c1cf41f3904a0f9205fc1bd09160c3405f80f9087213dc0edc32703fd02fe23781bd008a06b405f873b0e7a1be41a281db050a19442f481f2817f01e42d085a705ca122c3ca830d06120c6c05f86e504520b3c5bb83c98e120c9c1cfc69315d10b3e19883d50d92241a114c331002200841ec80b31062064c3418b29064e2c7205fc0790ade0cc4008802102e602140ca819b021602cc0fc8831017e1a820dec43d00d208a40de848915dd06f6116848b00f201640de89ab047a021440385a6837b08b40de822d091601e41988011004216842d382e50e460c6c40380b3010a065408581f90af50afe47384f514e20f92114c06915de0c9c07181ff883a2ba20d8c0291211038e03c830b09e6156c1b040458432011424d80e303622bc2071c0450432126c57880e30432008c00881d30fe6088c292821515a9038e1148ac480d310f423340458432011424e804500f20c2c29c886b00f214e410c830b0e8e1932022c21900d201142bf8af0808b08640348829057e07b4022868d087a008c41284af1072128c59f880d0b0101a610c82bf03da0204022842f0d1a06b40ff81db00f215bc14281f30bce17ac31786550a0a13fc1c484c109b213542268069104a038c3e784a30fb5038e1c480e30e1501a610c830d0046) (ReplayFast.packedGroup 6 0x1e5c04040a5807e00440228053090212641988309014a0db458b80ab07260ff4202868f16221a7455740a580f200fc0088507008a12041c4801704be146c23e846300a615bc3f487f10fbe1f8c3f283fd091a105429b84230c02197204ec3890047005c03c80218586097a00bc07906160c241bf87110bfd0046022838900a200fc03c8331061a0c2c00e830911f2021c008837f0bfe0e0c2ae859d04d2116c0be8517156e13ac2344011861201141c4801d066223e403e8087007e22bc02d805100220c2c00b80210b12008c276836506c2145c059813f04ce273412f841907ee029459a8abb080a03fa028c03f06121fb2011c0450942014c1c4803f00f20cc4186802306160074184807700b623e422d858900fa13b428b826704ca0a5412885a3044a085c38c875300a21d5203bc053007e01e4011801106121204283849903a2097c161807715a62b34567836d01371fa43f8848d0fc501de03c803f0a0e097c16180110902014c24c8389061600840d7809d01360d941b0807701660524213409d8ece1f8c0d987068137014c24c830901021ce43f78b1681031fdc1c587c680ef014c1c48331061612e41b04053807e014c23e8463071201e42cc85ff10121bdc2cf856f0662008437380e30a3614ec2c48081095201dc1f0810f164e2a1c09282db0152065c333408180f200fc2cc805308fa12bc1c485ff10120c245968b1913f22cd2029c38900f200fc2cc85ff00b6038c2c44045807e01e402980450b32167c05087bd0f621eac06085710e361eb425184651675011601f807901c200fc03c833100460044010830900b6011414a859d0ae21c6c04083a507420f540d480b900d2066c483849d031e027411681d3162e2ce459f816115a5020601f8517098a0202022c053066200743d8809b11f22c84022805914ae1eb204dc0530f7200fc03c8331061a0c2c18483a50a120e841ea879f0f4e168c3d1833d078608941a78b1116521e0c309825f0a3a1184371844108b61eb202dc03f066200741d4805711f1014e179805304e609f413f82750136016c01f80790902121c28684990e1e1c94591405b807e016c33986fb075222ba02dc03f00b611fc347849915e1026e01f84e90136030428b83a90ce60a2c33d405380a60bcc04d80c100f200fc37b802312c2030c02c828b06d2085c11c82c4818700fc03c85990ae20bcc050846915dd030603c803f0a1a2584373875b1645026e050803f0dee008c04d8487039a0ac204dc079007e028424d85990ae21c6c04d8b39167e11a4254805906d1026e01f80790b321c6c2b880a10046004406081cf00b20da4254809b16761cdc39984650e61030601f86f711560ac2050c03f09d21bdc03c84330a72125c3f982b080a7028401f807901c2014a055c7fd100a12343fb4053807e13bc12f851b05e601e4198830d06160c2445783a507420f542d182c30dc6089422d80ab00a62c5459d8b2916620dbc1b880c10ff21e242258449098503062008ab7010a224a029c03f074a0e84055830d0612116c19883d501822cb458c8b3506de0dc406184011576021402940c38ff21e2422384410985030601f83a5074202ac186830908b60cc41ea83a90186110c21f844516262c4406f87890d161f0c16a80c10e05037e1848401155e021419c8a608187208c15a878c81570c34184845b06620f543f887bf0fbe1f941e18b111652110c59640a1807e008c008830901e202840618045093a063c055822d03a601641b48b171672266456984b102c22cfa061c0f105e600fc06184eb15d20e941d480ce8187011410c803f06121264055805900b616b41b484b1065e01a406f811100d6030a06fc03f06620e841ea87df0fd21fc43df83c301bd02ae24c8045007e02ac23487e307422c82078c03f00f203862868ae881430bcc01f807906120284027832f074a0ea428480ce8187030c4f340cf861a0c2c03c85a3044a094c0348021002202e419883d500d6241c3b1829880d3008400880b906620f5403440a186d60bcc01f8079061a0c2c022809d093211fc24984eb035a2ba41d283a90b46089405080e1019e2bba070c6950eea03843e740cf85e611b42418822814319cc50286fb05361c1204ec045007e0274262843301422c8443284688143011404e80a5007e1314219801100420c241d283a9017209e405580591332265c4cd899112ee1a3c3cb844301421dc2055c023002207442348b390e722b42052c9a300f1027601f80790102142412f4081807e0cc400e88f91642016423484eb04bd011601f8079061a0c242b8845b0ab2097c2848ae8807f011401f82d2808b0a44022403f80f200fc4b08044807f0114040849d09320294055803f013a06f43b2409d8102011403c8499014a02ac24e82e509160cc41868011003a005c010830908b610642ac826f04ce097c11483d5017e064c0818a4d01e2027201fc081008a01e424c80a5015612741728331061a0c2401f845b0ab2097c11483d51652064c05fc19b03320b3a01fc0450102029424e82e5007e0c3418588230ee20b4415d831b0d821e340cd822504520b3a055c045007e0c34185842b08f60894411877105761e32052c2890efd02062d0807880d302740c98a4c808b00fc0228069010212140f0881d0e66202c2478af0810301a4022803f0046)) (q (ReplayFast.packedGroup 6 0x27e182819e800b24140224003853e05644a485c317120014001809e857f157425742bb81362af2058c0b106c50ad608b8159171217742e142b182b22e545d442af822e2e9a14cc4f30a9d0a4e14c829301b628a2071c21b01c502360468bcd0bb220ba155cb9f15a902a61d780a8854f2c0c15080b481f7012c2e080fa85130a245a442398b46169c47d88af04710a9618b84ae8537150c14283fe85330374149caad130e035c520426f84de0e0402541238252104a00ac0150039047e08f81231369047e09989f1023e2712148c303020624da144c89f10c50a1e4ac88d907ce254203cc0790155087e496821f050e16542c1896a850f1b3c10f40f581ea2dd2091ca5b02462892142c3b1075e21ac24c42838462127213fc23110b108b608a820a83ef109432341d585120f5a0b8c4290e19038e071817081fb017407e41b58d7a0d22068c34709a10126068838680131144257852105ce10b420d8049064606d42ae81d509122dc4274800912a61342024c45105ce12bc216885f08362e8c1b9859b095a08b40fb81d506f6012208ec19b07b1028e0518121023a26da11ec28f0479056e0ad8a11156a0564543415b8386280c0ad89fe84fb22f4363427b876a27820e5c27b039623342ca88b48397165c0e5427b918222fc2c988b28237046c05142798d8e1ac41cd8668847308e449289190576250213ac8450dde22da132cba50f020a9212fc95704be256c2c9893a84bf16342c5858512710976456889911460ad444d42598f821ffc1cd868884ab1ebc157877284a71e3c238879284a30944478892884a3094416382bb1245094648782b5122d08f60f4824b096508e64888921055e24ba116c5a70ab2297a114c6690d8e0e5435a421b85e20bb425941398272086c4f941398272048454d422589e62e32111c4f30d95087e4968b7b12aa15f449b421b824a271a0c9c193043611dc408421b919a11cc4634215907e21c41cd8878842315cc47b882106fa16144a341d7807a075a104c52b054d081606b803d127d07fe5d28781054d059e0b3856507f501b601a813d00d907ce53782c1140d07ae173880283cb15dc10f41e38bc2177c2eb8b53104d078620580d90551076e1c183fa83a713ac28b41cd802a08da0e5c591116d003e1198287001e252a0e1c15d05b1070632983af06c9032606483b114b210a421885ee837b03441c241bb88fa181a07ec10f01f906ce016888e8143057c050418f8d0e247c0c741af84ca092a0d4c66309960efc26484368333024c04883be82f3015c30340e980c2024401240e189620b9c1254079818601e42a4402381d20384011827082ef05e40bb88ea8327221c44184711111008e01184b0831f250c0e9417f84d62e4c173417d815e07420bdc0cb0c0d05d61a1837e82ab0d74452815482df29cc0918aea82d3051c10b416396d2056430d415591b6050e40a816902c504de12c8bba821f0edc055410580ba0302081c2f515e9040605f80fc81ff08cc24d40fd96c202aa07cc0c3077d004600881c281e300444d740e38022286a070c01103c5034600880d081bf00441e240cf80222d72066c011037503260088988818b004442040c38022148a060c0110c1d02fe00882dc816700445c240ab80220cd2012c011004902a6435849e800f0a7c0af8b490b86175c2f68105000e0812052c95f042902862ed8100813f03f4104409d8a560aaa04dc11d0a510206172859b174501e626483be80ef091c34d82aa80d305d40bf817b02ee212202dc149178201741d980538022024401a86710216139c0b789a7018a286c0668b03016620ec2ba405195d22bac1a68a3c808b04fc1d98091178a0f6201fc9a7121a05ba011c01103ca07ac012402180220bbc0f1401d802218b200bcb0903e22b22008c01109a600fc00b848b0866008c00e8053018215c438d8021101e206c40584a314d22cea010c01d00a6030400b8011083e2bba00ec01109a600fc00b848b08660cc41858021074a0d941b0804513ea0072022c0110a66005a011c01109a600fc00b848b086601e4198830b0b3a166401088fd06ca0d844fa801d09ba13843b740218022008440b84e30fad008600884df00a10076008881709ca1df200bc01109a600fc03c8023074200840118017003a2ccc02284988047005c576801109a6008a028c4dd0f8d007601f80790662166400e83a107ea2584599401d80a601e401f859910122c7a00bc03f00f2007400b8599041e1c6a00bc01d0022134c0288499002e1b8c12f40518022134c01f8079061212044f7855904bd007603c8051167e258400e849880a30c34184801d00b6014c060845b00d201442348b2080d3016c01f807900a6166418683090182116c254801d06520da423489611671016e00e8011007e01e4186830909322c5c00b83a50a1a2ce422d84431046137c3e5401786122c5c1ef801106160dfc591836d002e1fc200ec3df0022134c01f83310616007418484810d3210cc03480c9008a0dfc47c8517010e01f44d3824d0e321b643a783e30e95011601f80690022134c219849d0902016c03c83a50a1e1dfc0224069807e01e42cf80a0808b01a4067809f017d005e26e87e2802301141c4805100a600fc03c80110902141c24c8017013a01dc0528b330136014c055838906160e4c1c5868f0c52) (ReplayFast.packedGroup 6 0x3dc10481798a72132c1df8343064226943ee817881ef01bc002816b025e05341c480f30312085441f887111c60e6407b418982b205741688339152900ce03780050266011424e84990436071c14184290372011c0198088808f01bc002816b025e05340ff403381560c844f7817f0ab20efc1a380250066011c180404182660c940c48040843701bc002816b026604bc0a681a9041302ac0ffc15b0d3d07064f7817f174504ce09981a0837f02ac4f68968830706fc0554165815625a41e6835a82bf0f1c11e4133808a00141c4806f02660cac06083510296072436b809100a61f8408182290f4a060c33e4133808a00141c4806f02d6052c19080910606040c09980ab065604f61c483af06fe0ec4288807309320f340bc407380e627ba048ca590a860242099c6af02661b7a048c3d903820f72039c56b12d209ac5c9403f80c202ac1de80b30122241409e81ff007d00160af804501660e240378005010601ca0afc0b302be0ce44f18131174e0ce44b9832102c9057e03080ab07662baa01fc40d043600fa020cb27149a0c1c06c815d080a01040af412b800208244da41138256044c54c424187120d8c1168846823f047c0a6808907120d8c162822d869a2cb2105ca6502262a920c2c0d5030a03da104c001024e03644e2820b13ed07ee0ac815d153d049e09381131389076618186e50c5615741fd83f90686224425741c9860618ac33041a5809e0682052c22f034a1aac00e813d0149062619c8164830307a43ec416593c614b44ee4157952a214c54740e786fe031c481408f8062039c0478b030d9504fe05d828d11c903de42788d7030221d2029c7c905321b5a022c04501ba041406e804501ee01bc02d80530247260c57682af14e5042e202815d109d03de029807393062bb416d8a3c80a7020c06e4051881e097a022c1fb15d500be1c4802e80832e545b3402f81b207644ba402987120b0406c8978800300a40008aaa800b24140368005010602cc048813d006a014c15380f708ba042a000c07300de000401784a113062bac0208aed018a1c64028404180de00044e98045147a049c06c8aeb094210140ae822d12ba2e6c53985df00820ecc5a98ae700ea02dc38c40018816048c06c800106720aa44f180b31379048e02289ea80030d3409580d9127e000406c8296816f018c5ce4045808a01ce01782dc808b00bc250806f01ba260c02282c700a30cac57780b700a10116017870113a6260c0188aeb00520cac577804500e629ca022cac500de0af40228157055503765ec89d280e72284028c32115cd011615e81c9012204fc15180c5007d00be0178165059d00be1048165071201bc0178aeb024601141c4802f02ca01bc5758123041200f42508a3d05aa19140a085b30d562d4c38c8072808b05245e086ab0432011416c402f84120374027802907120f04205802f14e604c45d3818915da055c5df80f306c601444304209809e00a40d0c06f0111042e09e8091021608242064165809e00a403780650111046603083b30155033e1a583ca816f02dc445409587760ef4435849a805f0464158402980520ce4166402982e60b3c04380cf005e2bac250806f02ca05cc0328029058e260c5af85c50bf60ba40a284a100de05940b98029058e2b9c14d809515ea0a24539402f894201bc0b28173059e01940148087058e260c0178a3c819f033c576416595e205cc19d82ce819f02140b240bf80c602fc06781a082cb05cc037802913a6021c0b241e795e22b5457381e715dd07ce0b9829080a704f402941d9809e0a4a0d0c2310d75025e1dd809682671d8403081330f9a017408989c100be05744cf405380c2014a080c0630201059619c84a113062bac1d681a1147a05940a280c514e60f64126871915aa0cec578829b0a7a0b2c14f8121112d0686250802f047e1c6431a8bd882f70e2430380cb0171057e1908b10805300a428540db8712057c0bd80b4805f036c0ec4029805e00a40d088d3005e00a40d0832b130106861678145038607cc56281a1063e2b5457389a9018a2bd41f48aec83e72f641674029955600bc16781c3158a0684577802903e2098c56a8157018a0af44b341c3810e260a0d1c157057a070a0afc30f04760032017ca3d059e00bc56281a115aa018c0628aed134224cc539850115cd00be4c1832b059e09840178ad1148e262c0d08add00c60314584893313422bec2808a7a805f0984167802f12ee00a451881a102c207c451c8a3f04c6018c0628b9d148a0ecc0af8a1c805f0b3c0d1803d01b619140ec85b50b6609042dd8b53005e2b04062801d15920ecc0f941a384c2260a017c02f034509860438aaa83bb2ba4091c2cf13a601740b9808303ba05041d9812300b61a8c338412382e603cc5628a3d0282098409141dd958a0b740168a7301ba05640ee42dd8106260a130c26109ea13ec37642db82522e9a091c0d902450b66539800315a90b565d58a728417101410541bd837a181a169c7490e9a0e4c33c42d182ba05644e04003822e000a127c88b10562d52124c7c90dae13cc2a7824e811b2ba45768a3d14e609240468ae6849f093c1fb42cf95560b3604289d28513100c14442cb85d61d5c321424f849e0fd2163c23f0c6a1c62162c057108d0b0e18b83f485830b0406e80db145d0b0652a80d7157d))) (q (q (ReplayFast.packedGroup 6 0x127424c823700c6060a066c389010e0cbc066854501aa018c00e87e708aa25a206ac2370936053421b80e1099e09ba066c3890a22021c197849d019a08dc0cb801d12d20f3c1ad40cd87b2126406683dc80130014062808707122bd4004819b01aa29b4216800b003607bc5b882e281ab144406c81ef011b0a140554009800a031408c8087071209fc57a806f01aa14f40af80d90012023206cc32f0a22106c0f787e681ab0a141ec40cd875e1a9a065c005018a021c08c848b02e600041c4806f012229642a18ad7002a066c0cb818d008e099411b85a70ab2157c2168431038a145c197826704e60a14435824b177a2e7419f82d30ade08e43ae8251097a0b5c320863f0b5e189417b84110f420f8c36f40c581ba0214002409d94ee0a7c56c4095813a02aa03cc55d0ba6060435f40518aba010a022c33b13a500ce151864e8063018404a80aa805f03541a5839904b100165558005005300045794005808a00cc0178029000a0e2403780510936126403c83ad076a0edc01880ff10aa01ac26381d9018a0c7c0998103145a18142a4800d09d20c4457a840f0a8103161c481d903fa03f40818a2d0c0a144421a891b081604c42fb4079805e01bc055805d011101460228033000a0e24037803100ba043c1f581d90e8e017408780ab01820e2403c87170a22014457a40798aba12bc03c85a2811f0fbc152407984f6053202cc2c3095d015e36d86dd056e1b52021c4af062e17f2019c02f000a048a018c1a1005f020c195806f07120114002803300f200bc01480310a221cac0a8832100ae076408180db04ea1d44065808e80831ac435a838d0d8d00ce022802f00de00140b5872b02a20104014832b0065010602b830300b100ce19080310066056434f80ab099626942ac855f077e06641a0828d017605e402180cd093100ce4de833902ad00be0228005071201bc017807901820cac28883510392040c33e87a5073a1eca017c32b008a01bc002816b064200bc0ac8033027a0c0c08186df015500ce0228005005200cc037816b064200bc01883890a862964023817f00ae23ec020859d0c2a0bf40bd8267079e2f6c00e80e08083015c2a1849d02b2044401885a70e2622bc05583cf050a02e425d82370116085c2d4823f129a2c4a019c389005200c4002806f02d60c84073803302b2045c43a88730726015c41f4033800a0c84017ca8710a62a02014c005005e00cc01480010082294c000822d03c2172c4ce404180022a32014c02f0002294c0008005005e00cc0228041018a263c1c480f3005229fc03780d90696172a06cc24d10860c0c081871910a10106002802f00660004014838901e601bc0b5810b161500ce0418005029600bc0028001071200cc04180f3008203640898a52808300040178045006600140418029071203cc0378091008205ac0fd883f0416103c42740d9824e294a019c389008a00bc0028033008200040378a5301b2047a093c0d9048101061d68091049100ce002802f008a0004037816b03f600cc1c48091000207ec0958b410082103c43a4041824e1da2019c389025e0d8c438822d14a500be019805d0156001402083ad029e0e24022803300ba02ac02083ad06c6043c002806f010603cc0178133030a238402e83eb021e02ac1d6838900de01a425981e9095e1c5c22880ff049609b41c18606830b01741f5810f02cb1d1c24c41338aba0afc0ec847d0b4900be1c4808301e62df402e80ab075a0d8c08780fd0a2204cc03484af029a03fc11e81030c0a00ba0a6c4f1136504ce0418b7d071203cc02e80ab075a126457f81d9020600be01782c90dd503f6041855d065e12bc02384550a7e03f2020c04500660014020814f01ef017409980aa80830e24019804501ee020c079805d015605341b1804112d20c7c23e81750c0d01061c4806f008a00cc07b808301e605341b1800502d6017405581650082272c1df8343030a20fc439838f10e10616002806f02b50106022803301ee0e2404180f3029a01040b2c0051185053602e80ab07120ebc0488969063e0dfc0a683cd0375053602e8183093103de00280f7029e0e2407b836300de00140b58045006601740558b7d010606a407981fd0932230c1c4818911c6016207bc0450066017405580f702670f44035849c81ef0e240228033010603cc02e80910a2203dc0b2832e81ef0e24048805d01562df44b48499082e140c21b402f871203cc017884480d30fbc303405980d220fc0c2886e806701bc28c806f011201140378389000a00cc03c8511026604bc0a680f7060601640e5819315462d140f08a6281ef0e241b1832100ae27bc30383ef04fa02aa03cc5190aba011c29f80890aba0c844d281d9099e169428b8269139a076a023c4af0932168c2d0847b052a074a019c13307120d8c0028033008e03dc19580f3060622c403c41bd81f202aa07bc045071204cc037800502d604bc0a6851101ee0c8402b80590382062610a81930cc903de037800502d604bc0a6838901e60622023c0450932011c19580f6808f011424c849d071204cc019806f06c6144410d8089038e06e41908057008e06f2019c06f006602220c4c189042903de1c480f3000a04cc097814d008301bc002816b07120d8c240815b042900ce020806f000a05ac099838906c604bc0a680450066) (ReplayFast.packedGroup 6 0x761c4849d0182126408580ab04f6240400e8053001a0a3c13b401d8712021c19780e501d602f42b28527000f012c3274001801200141c48043003a00c4019800100ae065c31b800680af0004019801d0086001400483890c6e00ee030800b003202d40ce81ef027209f2000c0c50062126c02180330f3a00ec0098063003200741c48005010e0cbc0048099091600042b78237035a015c0cb818d033616942af8007044602c402580d304e209cc577825304aa12f423886390eee17d42728256800f018400580630032031424d821907120014043832f0c0e096405c8317051612c431d823f000e0ff45984007952e2b940038b4280af03141c48005010e0cbc018849b0066018c0218237083614fc29c879d0076018400d800b003a002426880570446012c0468229110a094c397809c811b2dd40be405780c2006c0058013003202ec0da828b062e18ec442827c80670314018849b003a010c1c48005010e0cbc004806f0156015c4b4831701fe181c0cb8389018a0024021801d0062126c06180ab033201bc0028057010e0cbc4b4831900220c5c22c8607032203e411b80330211004601c80110c6e02ea02bc0c301560e24043832f0a7e009406a82a100ae04ec0cb80e70379015e055838901b6157c2cd805301ca03ac472883300ae23ec0b44057877609bc32740538712027c3034025815600e420d8231004a06dc5b288de8063007402180c507120014043832f001201bc278803100a6018c08880d500c20e2407a819d03de133431b813916960102029c0c30e2d00c602180c5092e00741c48005010e0cbc004806f01b2157c01885d1011a088c0258053031a02c4030896700ad014e32780610452014c39780a2811b010c27880c500de0e240028087065e002400e803100c60354214853909a20ccc0308a79062e12c407081df011a065c575825907fa2bb2046c08d15de05bc23a40a3824229da046c9e508ea014e39789d480630e2404380d90b36157c29c84f1092e0cbc05580310352053406a813b0962090c2ea864f020e067a018c0ab09e2125c1c48039085203ec01884d10c9e1964073401d808603141c48005010e0cbc004806f028a151429e801d0936014c03185cf046e0d6420d84d080a714f42a2854301560ebc4b4845509a1007629e85450a86021c1978053003a1b4c06a835910d5014e1d78bb912d1010e0628389000a021c197800900de127424c808d0216010c09d81970336014c03181ef046e099459781c504a20ff459b4053871202ac4b481a909960c5c01c8431037208c430388670049010e1c4849d093202340858053033a010a029c389093a1264046810b010e028c031806103de03a44338901019a014a074c00b00321fac21d80bb038a246c301811e81470e2404684990156040424e8499071202340558087065e042c4b483170c0e03940758191176220cc05181a903ca02f2051c0ab12d20c6424c841708b2127401c8431046203a4012826504e2158c051410b8b4e0bec0cd819d1762275c00680ab020313dc150408d8932021c197814510320f641af8333020225a404689b2820305141ec83b10666126424e8015046e00e421481b90049010e14780f50cc624041e381e9095e105c02140ff89e60a8207cc237099a018c07c801c81eb00e421887f5038a127438b88671552030a05ec4b3095e053424e8147046d028e24e821100a7071409c825c808704dc2c3800c80130314002838900de0024043804300a211f424082bf09322d64274826701c22e0c08040518a220cbc2ae8047095e14fc06584550201010e0628005001202cc1c4806f0086014402981530336042c060405380de0e2400280c50012010c028831f01460a3c0ca819d00a60d8c30380bd08a62f6c24c82ff099a1b0a05ec0b3095e01a4055877b04f1014e0298742814701bc1c48005018a002402180510166028c3bd8389018a0024037804300a2047a05bc0bd1635028e05983890182014c0f787430322028c11440518aba07d415f8047047a113c29f81008087002405980ff02a60e2407f8363000a0024043832f008602cc028819d00d21dec13c8b9c80a302dc1c480ff06c600240028087065e010c02880b3022603d43bd81cb03262cf2089c389033e2dac30340b7871203fc1b18009000a021c197804300a202dc0cb819b00d2042c5ce40b7871203fc1b18009000a0314043832f0086158403780510166044c0ce80690c0e2e7405b8379062e09e412c84b102361cd4204843b10d6246a089c38901fe00240028087065e010c2b080510e2e0e2407f80050012021c19780510166044c08f811b0812097a08fc1cb15e9044e07f80050012021c1c4832f00a202cc3bd81cb165d03fe1c4800500120304043832f00a203fc088c19b021707bc57a40ff801203041c480050166014c3a1819103f208a2021c389095e010c18b83630c0e06441fd4051871201442ae836301b503f623e8481095e0b9c1b9849881cf0d0c30340dd871216940ce823d0c0e05d400e40db895e169418b819d0c0d0026380800881b3011c257814d1372032c11e85a48013002457540d18fba083a066c577055a12ca065c53f0b32145c25981e9035d009605580fb01c20c64068802480130314002806f0196002406680d90a8a14f40df8063046e126c23d81ea81b3)) (q (ReplayFast.packedGroup 6 0x7c00a804301c6067a004c00500de005c0048377064e0c741948a0d0112043c00c800d156e2abc4c08aa7043a21f2006ca0d01660c7406088c314e62b9c00d8aea80132aac00b800500de00740068009064e004a004c06f000a00340b5815b00ba0d740a48009064e003c5be88dd0606004404a810311aa00b4479401795562bc4010801d000a2ed45758535002e0c744b78ae6804300745558af1004229cc57689bf022e001401a835d02920f740418983007a1bcc15a808b15aa029409f402195e20014037805b137d007603789fc803705644b781e3026a2bd200cc86b10a9005e2a5830315ea040c37a401380ba02ac01a84cb0026215411a849d037a024c1ab834301de0c744d2817f06e6008c1d5401380ba02ac01a81a9093612640de809306ae01ac09f4011809e0d740a48b7d11ba0c0c0fe81030022005c43f817711a100460ae886f119e235a006c03500da08d401f400981060d7408c814911ba0c0c4bf806f02d625ec0818159022e21ba002c005000f00045744005800e080c0038005063a003457380c112de06c40f6816d15e9001e1668a3d1556001405982d5001900160068001000e292c58f800513422a0c08c88a8800b00040038b1f149600344ef8085156200141028b1c800f001c04289d315da28f400689a114e604641014007947a0024555800d000e00ac49a8b26801300340158119063a0024555400d800200341948982801b264c04380010106277c45480011562292c08c8a8302c60c84587400b880221b2002c00100de001408c87d502d6013c07981a501ee0244181800b01ae040c426400b80020aec5334009926a081c5d5821d15210016578800517ca00140048105106d001619d82cd00022ba40028009001a0c74082847905aa26ec1dc800a801b002400289c9123a0eb418e89dd00170c4c2d98206801328f4004800b010a0ae2005c33b0012021448e8009000a021408c809b137900265768005005624d45554007955608145764005800e266430e8007133224540038977000a264408c897d02c602144c040078002001c1948b22800f0cec00083290f210016002832111d900160028001063a264a002c001063a1e42000c029000a0214062838900de00040038063001213a4005847d048a038413385148017032c2884009800e000400480c5000a0e24037849909d6021c240854d0a22014428b8b6f01b2275c14a85d1028a2bac030806304a21d741fe85aa800f000400480c5000a0e240378007010e002c06080d100a1002e0628389000a002400080ab00de001c061808709d203f42888b6f0b32032c2a184b313720a840cc823f13b2009c57583390cbe075c4b840078156127424c84eb000e0a8404384810a9a144402880d916de0cbc0068559004a04ec0d44007893213ac24e80ab075a20641d8808701fa0cbc11d80250399000600480c5000a0e240378001000e002c031801b066601e40fb8011003a18dc01781970075004600580c500260002005c0c5000a001c000831f00120e2405580c10016006407f8021032e066c034801080430e2406280ab000e030400c80ff000a0024005810f00420674302800c80430e2406280ab000e030400c80ff000a002400583eb021e000418f805301ca03ac18881670e2e09c422984b103be122200cc0c5000e0fac08781650001002e06080ab0aba07d402381e905f60be40cd819d01fe04dc3c54007800a03140008009071201bc003806300360c7c0fb800b0032010c0f7801d0c6e01841c4802f032e031c09c8040803b05142a2853d0ff6173a00cc0c50002001c009c063093a12642168236801703140028001000e006c0fb8013063e0ccc030800b00c60064004838900de00742a185390a7e099402185a50abe008411580330062065c0c680b101a619d424b87c5046d0086199800b00320e240108197005f096401787d1073a1a02017c02f072e1a5a010c02109a1010e040823c8067086424d842d044d00c6030803115d60ff43db86c707221ad2018c6b70f0e0acc3d24021816a031c53c401d893a12642d3811d0215004610f80b6800f00140628001010e02ac1c4831f000e007401080ff02ea181c0cb8009018606640c8896908f6126c03780e508a601340088031021203e2018c20d0aee12ca010c0c5000a0e240558001063e05d4003801d01fe181c0ce800901d603940cb80c3033201bc06e853f0abe00c4327845316c612c40108147007202b411b80768063193c3528b6303ed007606280ab0a8625a422787e6800f0e2406280ab00020024002849d093210b423d8969039a042a000c009018a00141c4806f0002021c1978007066601642b0855d003a00c451681450666016400983590066275c0ea8225033e0fcc02a4033866601642e8801b0016018c0ce8191015e1d0c18b82470962038424b823703be0742018c01d0712021c197833300b215742b0800b00321b4c01881970c0a02e2018c3330da600ea00ec389010e0cbc19980590aba127424c801d09ee00c40a2818d0d960fda018c49909ee021c19780590aba1b5c48086cb0c7a03d200ec3330016018c00c86d3003a065c4b68236803b002c00c80b5033a03a2003c389010e0cbc05580c1003a03fc018808f02ce001a00ec3eb0712021c19780c10156126400e81970eda00c603482a50c0d) (q (ReplayFast.packedGroup 5 0x17c2002c07f0001000e02f80c080032824001800115d9000e00d81050041000600d8007001a000404c800b000a0024042802102922f041ae81a304320f7432d852f0b8618cc555801515e60c9c5778003096a2b5424a822f0841003616e801a8003006c04189830036008400680130282002c245800115d20c74573800f15de0c5456286ab03cd003e00d8021002600440008ae90cae0d2c1d98141147a0f7c002808515560a0409485c3001e173417980a70cda022c08640138036020c5398983013628f2008c019001a0c0c55583df001600140818af50aa614c4203893d0ace24ea007c15d01ae061c140400b8036004c02e80c1001e0c74193801b00260464041801d002e002c4c5897b11422612005c06f00362bc40098119003a05cc0b5800f064e002c0168011003e291c49a8b08803f002c0168017001e0c7400e81f102c2216c57c4017801e0c9c002801b01060074005898f161a06cc585400f8026002c0d6800f00de0772009c017002600244ca4013800a007c009800b00120c9c18e8b0502c22bda005cac500362bc40058021046a009401b823501060014010832700460d5401380a907a9009e0108b7d07a2037a012c53d0939008e0b881a70852080422b818f039d00860048aea803f0024596400b8016004e00480011639002e07b8b7c8013001c004831d15cd0026004833715e2001c00d8327010600344c18aef02c2093c56280bf15a90026576800d003a057400480750b8e187c20083ed0aa2178c2e285fb00422bd400d8083000e04c418e840103160bcc2d2850d0026260a004c02115ea006c041801d0802001c11f80230262002c19b898d04660c744858213143212740d5829d0a4a2e1c038852f0a7e002426885c306d625ec04b8619019d002e00e8023080200340b9801b00de002c4e88551094e0dac19b8025003e2414578401f8036020c00f402587be05ac14340238af20032010c01d02ba00341ba86230bca04d200fc01d1306081451e401d80360214555401b801e274a00cc00f0599005e1948006802b29cc51e893115d5003e0008ae9001e0052009caef0c1a2b9a007cbd9001a001c193831d000a070c0378aef15ce222c0b08611158a17241638b5e801b0014579400b82ba002c1404009824a0282002c007063a003c0028009001a236c101400d801a003c0048005064e01bc10180ed028a24ac1ae855711ba1e14378830f0fce05541d783ab034e00e4024400d80de0014004800f001a004a00ac065003900361ae88db001a22940a1400d91b60032009c89d0676003e1668008801b00e4076814512560d7408c85570f52096c2e780f10a8e) (ReplayFast.packedGroup 3 0x22000c0028aab0016274c003800f15d6004c0068983064e2bbc5738ad70002086456281f10c4d000e0028aab0016274c0968007001e2bac009832715de000c5768af50606040c20388b303e612dc5798009076201cc1e884988027000c576800715ce2ba40058005001a274c55585f91305001e0028aab001e2bac00589d3002204645398115001a260c0018aed063a2ba437485e10b76019c003822704fe2b52008caf100160112001c00f00062baa007c00b0e010006064800080130024055400d80fa0002001c0030001002e03d80008013017c00040078442))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19028 : (runProg 6 (evenMask 217) (s19028,get4 s19028 0) p19028).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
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
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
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
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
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
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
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
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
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
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  intro h8 h24 h34 h38 h72 h88 h94 h98 h103 h104 h112 h117 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u39 := (R u38 (R u37 Z1873 37) 38)
  have u33 := (R u38 (R u37 Z1874 37) 38)
  have u45 := (R u38 (R u37 Z1875 37) 38)
  have u53 := (R u38 (R u37 Z1876 37) 38)
  have u5 := (R u38 (R u37 Z1877 37) 38)
  have u102 := (R u38 Z1905 38)
  have u40 := (R u104 Z2011 104)
  have u100 := (R (R (R u104 (R (R Z2058 u102 102) u103 103) 104) u112 112) u120 120)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6453 u24 24) u34 34) u88 88) u98 98)
  have u89 := (R (R (R (R Z6454 u24 24) u34 34) u88 88) u98 98)
  have u59 := (R (R (R (R Z6455 u24 24) u34 34) u88 88) u98 98)
  have u123 := (R (R (R (R Z6456 u24 24) u34 34) u88 88) u98 98)
  have u30 := (R (R (R (R (R Z7633 u24 24) u34 34) u88 88) u94 94) u98 98)
  have u36 := (R u100 Z1818 100)
  have good : Claims4 f s19028 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4664 u112 112),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1041 u88 88),Z7061,(R Z1041 u88 88),(R Z1041 u88 88)⟩,Z2439,Z3613⟩,⟨⟨(R u72 Z390 72),(R Z5081 u112 112),(R u72 Z390 72),(R u72 Z390 72)⟩,⟨(R u27 Z1401 27),(R (R Z7353 u34 34) u98 98),(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R u100 Z2687 100),Z4086⟩,⟨⟨(R (R Z642 u5 5) u45 45),Z5431,(R (R Z642 u5 5) u45 45),(R (R Z642 u5 5) u45 45)⟩,⟨(R Z1655 u94 94),(R (R Z7669 u24 24) u88 88),(R Z1655 u94 94),(R Z1655 u94 94)⟩,(R Z3075 u59 59),Z4272⟩,⟨⟨Z789,(R (R Z6783 u34 34) u98 98),Z789,Z789⟩,(R Z2219 u123 123),Z3273,Z4470⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4702,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u30 Z1103 30),Z7182,(R u30 Z1103 30),(R u30 Z1103 30)⟩,Z2554,Z3756⟩,⟨⟨Z475,Z5124,Z475,Z475⟩,⟨Z1461,Z7392,Z1461,Z1461⟩,Z2806,Z4124⟩,⟨⟨(R u30 Z679 30),(R Z5648 u120 120),(R u30 Z679 30),(R u30 Z679 30)⟩,⟨(R u104 (R u100 Z1851 100) 104),(R (R Z7750 u34 34) u98 98),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,(R u121 Z3132 121),Z4320⟩,⟨⟨(R u1 Z836 1),Z6886,(R u1 Z836 1),(R u1 Z836 1)⟩,(R u100 Z2257 100),(R (R Z3311 u112 112) u120 120),Z4522⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4905,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1164,(R (R Z7231 u24 24) u88 88),Z1164,Z1164⟩,Z2597,Z3832⟩,⟨⟨(R u27 Z522 27),(R Z5175 u112 112),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u30 Z1510 30),(R (R Z7489 u24 24) u88 88),(R u30 Z1510 30),(R u30 Z1510 30)⟩,(R u57 Z2916 57),Z4172⟩,⟨⟨Z706,(R Z5748 u120 120),Z706,Z706⟩,⟨(R u121 Z2096 121),(R (R Z7768 u34 34) u98 98),(R u121 Z2096 121),(R u121 Z2096 121)⟩,Z3196,Z4376⟩,⟨⟨Z922,Z6927,Z922,Z922⟩,Z2329,Z3382,(R Z4594 u112 112)⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),(R Z5022 u112 112),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R (R Z1358 u89 89) u94 94),Z7287,(R (R Z1358 u89 89) u94 94),(R (R Z1358 u89 89) u94 94)⟩,(R Z2645 u123 123),Z3881⟩,⟨⟨Z589,Z5350,Z589,Z589⟩,⟨(R u91 Z1584 91),(R (R Z7594 u34 34) u98 98),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u57 Z2953 57),Z4212⟩,⟨⟨Z751,Z5854,Z751,Z751⟩,(R Z2164 u98 98),Z3251,Z4426⟩,⟨⟨(R u91 Z971 91),(R (R Z6995 u34 34) u98 98),(R u91 Z971 91),(R u91 Z971 91)⟩,Z2388,Z3470,Z4626⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4672 u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1067 u5 5) u53 53),(R (R (R (R Z7108 u24 24) u34 34) u88 88) u98 98),(R (R Z1067 u5 5) u53 53),(R (R Z1067 u5 5) u53 53)⟩,Z2447,Z3642⟩,⟨⟨(R (R u72 Z400 72) u88 88),Z5085,(R (R u72 Z400 72) u88 88),(R (R u72 Z400 72) u88 88)⟩,⟨(R u91 Z1421 91),(R (R Z7358 u34 34) u98 98),(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R Z2695 u120 120),(R Z4094 u112 112)⟩,⟨⟨Z665,Z5479,Z665,Z665⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z7678 u24 24) u88 88),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z3090,(R Z4286 u112 112)⟩,⟨⟨(R Z799 u8 8),(R (R Z6823 u24 24) u88 88),(R Z799 u8 8),(R Z799 u8 8)⟩,Z2223,Z3277,(R Z4488 u112 112)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4712 u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u30 Z1113 30),(R (R Z7190 u24 24) u88 88),(R u30 Z1113 30),(R u30 Z1113 30)⟩,Z2574,Z3776⟩,⟨⟨Z497,(R Z5134 u120 120),Z497,Z497⟩,⟨(R (R Z1496 u89 89) u94 94),Z7418,(R (R Z1496 u89 89) u94 94),(R (R Z1496 u89 89) u94 94)⟩,Z2824,Z4140⟩,⟨⟨(R u30 Z683 30),(R Z5691 u112 112),(R u30 Z683 30),(R u30 Z683 30)⟩,⟨(R u104 (R u100 Z1862 100) 104),(R (R Z7755 u34 34) u98 98),(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,(R u121 Z3144 121),Z4340⟩,⟨⟨(R u65 Z868 65),Z6902,(R u65 Z868 65),(R u65 Z868 65)⟩,(R u100 Z2269 100),Z3326,Z4530⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4914 u112 112),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1194,(R (R Z7235 u24 24) u88 88),Z1194,Z1194⟩,Z2606,Z3858⟩,⟨⟨(R u91 Z550 91),(R Z5183 u120 120),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u30 Z1514 30),(R (R Z7507 u24 24) u88 88),(R u30 Z1514 30),(R u30 Z1514 30)⟩,(R u121 Z2933 121),Z4180⟩,⟨⟨Z715,Z5752,Z715,Z715⟩,Z2112,(R Z3207 u94 94),Z4390⟩,⟨⟨Z929,(R (R Z6936 u34 34) u98 98),Z929,Z929⟩,Z2348,Z3390,Z4602⟩⟩,⟨⟨⟨(R u72 Z285 72),(R Z5039 u112 112),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u91 Z1381 91),Z7300,(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2651,Z4050⟩,⟨⟨Z595,Z5364,Z595,Z595⟩,⟨(R u91 Z1591 91),(R (R (R (R Z7645 u24 24) u34 34) u88 88) u98 98),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u121 Z2973 121),(R Z4226 u112 112)⟩,⟨⟨Z771,(R Z5869 u120 120),Z771,Z771⟩,(R Z2169 u98 98),(R Z3259 u123 123),(R Z4442 u112 112)⟩,⟨⟨(R u91 Z980 91),(R (R Z6999 u34 34) u98 98),(R u91 Z980 91),(R u91 Z980 91)⟩,(R (R Z2403 u39 39) u45 45),Z3512,(R Z4636 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4682,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1091 u117 117),(R (R Z7132 u34 34) u98 98),(R Z1091 u117 117),(R Z1091 u117 117)⟩,(R Z2459 u40 40),Z3651⟩,⟨⟨(R u65 Z437 65),Z5093,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u91 Z1425 91),Z7365,(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2768,Z4104⟩,⟨⟨Z671,(R Z5594 u120 120),Z671,Z671⟩,⟨(R (R (R Z1786 u33 33) u36 36) u39 39),(R (R Z7735 u34 34) u98 98),(R (R (R Z1786 u33 33) u36 36) u39 39),(R (R (R Z1786 u33 33) u36 36) u39 39)⟩,(R Z3099 u123 123),Z4296⟩,⟨⟨(R u72 Z808 72),(R (R Z6839 u34 34) u98 98),(R u72 Z808 72),(R u72 Z808 72)⟩,Z2229,Z3281,(R Z4500 u120 120)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4720 u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1128,(R (R Z7203 u24 24) u88 88),Z1128,Z1128⟩,Z2585,Z3799⟩,⟨⟨Z504,Z5140,Z504,Z504⟩,⟨(R u30 Z1502 30),(R (R Z7446 u34 34) u98 98),(R u30 Z1502 30),(R u30 Z1502 30)⟩,(R (R (R Z2855 u103 103) u117 117) u120 120),Z4154⟩,⟨⟨(R u30 Z687 30),Z5705,(R u30 Z687 30),(R u30 Z687 30)⟩,⟨(R u101 Z1898 101),(R (R Z7759 u34 34) u98 98),(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u30 Z3173 30),Z4348⟩,⟨⟨Z896,Z6912,Z896,Z896⟩,(R u101 Z2310 101),Z3341,(R Z4540 u120 120)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z4968,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R Z1199 u88 88),(R (R Z7254 u34 34) u98 98),(R Z1199 u88 88),(R Z1199 u88 88)⟩,Z2626,Z3862⟩,⟨⟨(R u91 Z558 91),Z5197,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u30 Z1519 30),(R (R Z7527 u34 34) u98 98),(R u30 Z1519 30),(R u30 Z1519 30)⟩,(R (R u121 (R Z2945 u89 89) 121) u123 123),Z4188⟩,⟨⟨(R Z721 u94 94),(R (R Z5819 u112 112) u120 120),(R Z721 u94 94),(R Z721 u94 94)⟩,Z2140,Z3211,Z4398⟩,⟨⟨Z933,(R (R Z6959 u24 24) u88 88),Z933,Z933⟩,Z2365,Z3433,Z4610⟩⟩,⟨⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),Z5064,(R (R (R Z322 u5 5) u8 8) u39 39),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R Z7310 u34 34) u98 98),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,Z2658,Z4058⟩,⟨⟨Z612,(R Z5404 u120 120),Z612,Z612⟩,⟨(R u91 Z1598 91),(R (R (R (R Z7649 u24 24) u34 34) u88 88) u98 98),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u121 Z2977 121),Z4242⟩,⟨⟨Z776,(R (R Z6719 u24 24) u88 88),Z776,Z776⟩,Z2188,Z3265,Z4452⟩,⟨⟨Z1005,Z7025,Z1005,Z1005⟩,Z2421,Z3563,Z4644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4690,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1095,Z7167,Z1095,Z1095⟩,(R u121 Z2529 121),Z3743⟩,⟨⟨Z459,Z5115,Z459,Z459⟩,⟨(R u91 Z1429 91),Z7386,(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R (R (R Z2800 u102 102) u117 117) u120 120),Z4112⟩,⟨⟨Z675,(R Z5604 u120 120),Z675,Z675⟩,⟨(R u100 Z1801 100),(R (R Z7739 u34 34) u98 98),(R u100 Z1801 100),(R u100 Z1801 100)⟩,(R Z3103 u123 123),Z4304⟩,⟨⟨Z815,(R (R Z6845 u34 34) u98 98),Z815,Z815⟩,Z2236,Z3291,Z4510⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4728,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1145 u88 88) u94 94),(R (R Z7215 u24 24) u88 88),(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,(R Z2592 u98 98),Z3828⟩,⟨⟨Z509,Z5146,Z509,Z509⟩,⟨(R u30 Z1506 30),(R (R Z7450 u34 34) u98 98),(R u30 Z1506 30),(R u30 Z1506 30)⟩,Z2870,(R Z4164 u112 112)⟩,⟨⟨(R u30 Z691 30),(R Z5735 u112 112),(R u30 Z691 30),(R u30 Z691 30)⟩,⟨(R u38 (R u37 Z1914 37) 38),(R (R Z7763 u34 34) u98 98),(R u38 (R u37 Z1914 37) 38),(R u38 (R u37 Z1914 37) 38)⟩,Z3186,Z4358⟩,⟨⟨Z916,Z6917,Z916,Z916⟩,(R u101 Z2317 101),Z3372,Z4548⟩⟩,⟨⟨⟨(R u100 (R u72 Z186 72) 100),(R Z4998 u120 120),(R u100 (R u72 Z186 72) 100),(R u100 (R u72 Z186 72) 100)⟩,⟨Z1347,Z7279,Z1347,Z1347⟩,Z2639,Z3868⟩,⟨⟨Z578,(R (R Z5294 u112 112) u120 120),Z578,Z578⟩,⟨(R u27 Z1565 27),(R (R Z7572 u24 24) u88 88),(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u57 Z2949 57),Z4200⟩,⟨⟨Z726,(R (R Z5849 u112 112) u120 120),Z726,Z726⟩,Z2150,Z3239,Z4416⟩,⟨⟨(R u27 Z941 27),(R (R Z6978 u24 24) u88 88),(R u27 Z941 27),(R u27 Z941 27)⟩,(R (R Z2379 u102 102) u112 112),Z3445,Z4618⟩⟩,⟨⟨⟨(R Z352 u103 103),Z5070,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u27 Z1397 27),(R (R Z7338 u24 24) u88 88),(R u27 Z1397 27),(R u27 Z1397 27)⟩,(R Z2670 u36 36),Z4066⟩,⟨⟨Z617,Z5410,Z617,Z617⟩,⟨Z1642,(R (R Z7655 u24 24) u88 88),Z1642,Z1642⟩,(R u121 Z2981 121),Z4256⟩,⟨⟨Z781,Z6762,Z781,Z781⟩,Z2207,Z3269,Z4460⟩,⟨⟨(R Z1036 u88 88),Z7037,(R Z1036 u88 88),(R Z1036 u88 88)⟩,(R (R Z2432 u103 103) u112 112),Z3574,(R Z4656 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4666 u112 112),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1044,(R (R Z7072 u34 34) u98 98),Z1044,Z1044⟩,Z2441,Z3614⟩,⟨⟨(R u104 (R u72 Z392 72) 104),Z5082,(R u104 (R u72 Z392 72) 104),(R u104 (R u72 Z392 72) 104)⟩,⟨(R u27 Z1402 27),(R (R Z7355 u34 34) u98 98),(R u27 Z1402 27),(R u27 Z1402 27)⟩,Z2688,Z4088⟩,⟨⟨(R (R Z643 u5 5) u45 45),Z5432,(R (R Z643 u5 5) u45 45),(R (R Z643 u5 5) u45 45)⟩,⟨(R (R Z1656 u88 88) u94 94),(R (R Z7671 u24 24) u88 88),(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,(R Z3076 u59 59),Z4278⟩,⟨⟨Z790,(R (R (R (R Z6819 u24 24) u34 34) u88 88) u98 98),Z790,Z790⟩,(R Z2220 u123 123),Z3274,Z4472⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4704,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u30 Z1104 30),Z7183,(R u30 Z1104 30),(R u30 Z1104 30)⟩,(R Z2562 u34 34),Z3757⟩,⟨⟨Z478,Z5125,Z478,Z478⟩,⟨Z1487,Z7394,Z1487,Z1487⟩,Z2811,Z4126⟩,⟨⟨Z680,(R Z5656 u112 112),Z680,Z680⟩,⟨(R u100 Z1852 100),(R (R Z7751 u34 34) u98 98),(R u100 Z1852 100),(R u100 Z1852 100)⟩,(R u121 Z3137 121),Z4324⟩,⟨⟨(R u65 Z859 65),(R (R Z6889 u24 24) u88 88),(R u65 Z859 65),(R u65 Z859 65)⟩,(R u100 Z2258 100),(R (R Z3314 u112 112) u120 120),Z4524⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4908,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1187,(R (R Z7232 u24 24) u88 88),Z1187,Z1187⟩,Z2600,Z3833⟩,⟨⟨(R u27 Z531 27),(R Z5177 u112 112),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u30 Z1511 30),(R (R Z7491 u34 34) u98 98),(R u30 Z1511 30),(R u30 Z1511 30)⟩,(R (R u57 (R Z2929 u25 25) 57) u59 59),(R Z4174 u120 120)⟩,⟨⟨Z708,(R Z5749 u120 120),Z708,Z708⟩,⟨(R u121 Z2102 121),Z7833,(R u121 Z2102 121),(R u121 Z2102 121)⟩,Z3198,Z4378⟩,⟨⟨Z926,Z6928,Z926,Z926⟩,Z2341,Z3384,(R Z4596 u112 112)⟩⟩,⟨⟨⟨(R u101 (R u65 Z239 65) 101),Z5026,(R u101 (R u65 Z239 65) 101),(R u101 (R u65 Z239 65) 101)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z7289,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,Z2647,Z3883⟩,⟨⟨Z590,Z5358,Z590,Z590⟩,⟨(R u91 Z1585 91),(R (R Z7595 u34 34) u98 98),(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u57 Z2954 57),Z4218⟩,⟨⟨Z753,(R Z5857 u120 120),Z753,Z753⟩,(R Z2165 u98 98),Z3252,Z4428⟩,⟨⟨(R u91 Z973 91),(R (R Z6996 u34 34) u98 98),(R u91 Z973 91),(R u91 Z973 91)⟩,Z2389,Z3472,Z4628⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4676,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1069,(R (R Z7111 u24 24) u88 88),Z1069,Z1069⟩,Z2448,Z3645⟩,⟨⟨Z406,Z5089,Z406,Z406⟩,⟨(R u91 Z1422 91),(R (R Z7359 u34 34) u98 98),(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2753,(R Z4096 u112 112)⟩,⟨⟨Z666,(R Z5492 u112 112),Z666,Z666⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z7680 u24 24) u88 88),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z3094,(R Z4288 u112 112)⟩,⟨⟨(R Z801 u8 8),(R (R Z6825 u24 24) u88 88),(R Z801 u8 8),(R Z801 u8 8)⟩,Z2224,Z3278,Z4490⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4714 u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1114,Z7196,Z1114,Z1114⟩,Z2578,Z3778⟩,⟨⟨Z498,Z5135,Z498,Z498⟩,⟨(R (R Z1498 u89 89) u94 94),(R (R (R (R Z7424 u24 24) u34 34) u88 88) u98 98),(R (R Z1498 u89 89) u94 94),(R (R Z1498 u89 89) u94 94)⟩,(R (R Z2829 u39 39) u53 53),Z4142⟩,⟨⟨Z684,(R Z5698 u120 120),Z684,Z684⟩,⟨(R u104 (R u100 Z1863 100) 104),(R (R Z7756 u34 34) u98 98),(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,(R u121 Z3150 121),(R Z4342 u112 112)⟩,⟨⟨(R u65 Z875 65),(R (R Z6905 u24 24) u88 88),(R u65 Z875 65),(R u65 Z875 65)⟩,(R Z2272 u112 112),Z3331,Z4532⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4917 u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1195 u88 88),(R (R Z7250 u34 34) u98 98),(R Z1195 u88 88),(R Z1195 u88 88)⟩,Z2613,Z3859⟩,⟨⟨(R u91 Z554 91),Z5184,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u30 Z1515 30),(R (R Z7509 u24 24) u88 88),(R u30 Z1515 30),(R u30 Z1515 30)⟩,(R u121 Z2939 121),Z4182⟩,⟨⟨(R Z718 u94 94),(R Z5789 u112 112),(R Z718 u94 94),(R Z718 u94 94)⟩,Z2117,(R Z3208 u94 94),Z4392⟩,⟨⟨Z930,Z6940,Z930,Z930⟩,(R Z2352 u45 45),Z3412,Z4604⟩⟩,⟨⟨⟨(R u72 Z287 72),Z5054,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u91 Z1387 91),Z7301,(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2652,Z4052⟩,⟨⟨Z603,(R Z5366 u112 112),Z603,Z603⟩,⟨(R u91 Z1592 91),(R (R (R (R Z7646 u24 24) u34 34) u88 88) u98 98),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u121 Z2974 121),(R Z4228 u112 112)⟩,⟨⟨Z772,(R Z5870 u120 120),Z772,Z772⟩,Z2170,(R Z3260 u123 123),(R Z4444 u112 112)⟩,⟨⟨(R u91 Z982 91),Z7005,(R u91 Z982 91),(R u91 Z982 91)⟩,(R (R Z2404 u39 39) u45 45),Z3515,Z4638⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4684,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1092 u117 117),(R (R Z7133 u34 34) u98 98),(R Z1092 u117 117),(R Z1092 u117 117)⟩,(R Z2461 u40 40),Z3707⟩,⟨⟨(R u65 Z441 65),(R Z5095 u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1426 91),Z7378,(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2771,(R Z4106 u120 120)⟩,⟨⟨Z672,Z5595,Z672,Z672⟩,⟨(R (R (R Z1787 u33 33) u36 36) u39 39),(R (R Z7736 u34 34) u98 98),(R (R (R Z1787 u33 33) u36 36) u39 39),(R (R (R Z1787 u33 33) u36 36) u39 39)⟩,(R Z3100 u123 123),(R Z4298 u120 120)⟩,⟨⟨Z809,(R (R Z6841 u34 34) u98 98),Z809,Z809⟩,Z2230,Z3282,Z4502⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4722,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1131,(R (R Z7205 u34 34) u98 98),Z1131,Z1131⟩,(R Z2588 u98 98),Z3811⟩,⟨⟨Z506,(R Z5141 u112 112),Z506,Z506⟩,⟨(R u30 Z1503 30),(R (R Z7447 u34 34) u98 98),(R u30 Z1503 30),(R u30 Z1503 30)⟩,(R (R (R Z2856 u103 103) u117 117) u120 120),Z4156⟩,⟨⟨(R u30 Z688 30),(R Z5718 u112 112),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u101 Z1902 101),(R (R Z7760 u34 34) u98 98),(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R u30 Z3176 30),Z4352⟩,⟨⟨Z898,Z6913,Z898,Z898⟩,(R u101 Z2311 101),Z3351,Z4542⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z4980,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1307,(R (R Z7255 u34 34) u98 98),Z1307,Z1307⟩,Z2627,Z3863⟩,⟨⟨Z560,Z5244,Z560,Z560⟩,⟨(R u30 Z1526 30),(R (R Z7528 u34 34) u98 98),(R u30 Z1526 30),(R u30 Z1526 30)⟩,Z2946,Z4190⟩,⟨⟨(R Z722 u94 94),(R Z5820 u112 112),(R Z722 u94 94),(R Z722 u94 94)⟩,(R Z2141 u34 34),Z3219,Z4404⟩,⟨⟨Z934,(R (R (R (R Z6972 u24 24) u34 34) u88 88) u98 98),Z934,Z934⟩,Z2374,Z3437,Z4612⟩⟩,⟨⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),Z5065,(R (R (R Z323 u5 5) u8 8) u39 39),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨Z1394,(R (R (R (R Z7333 u24 24) u34 34) u88 88) u98 98),Z1394,Z1394⟩,Z2660,Z4060⟩,⟨⟨Z613,Z5405,Z613,Z613⟩,⟨Z1606,(R (R (R (R Z7650 u24 24) u34 34) u88 88) u98 98),Z1606,Z1606⟩,(R u121 Z2978 121),Z4246⟩,⟨⟨Z777,(R (R Z6721 u34 34) u98 98),Z777,Z777⟩,(R Z2193 u59 59),Z3266,(R Z4454 u120 120)⟩,⟨⟨(R Z1011 u24 24),Z7026,(R Z1011 u24 24),(R Z1011 u24 24)⟩,Z2427,Z3564,Z4648⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4692,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u30 Z1100 30),Z7173,(R u30 Z1100 30),(R u30 Z1100 30)⟩,(R Z2537 u117 117),Z3752⟩,⟨⟨Z469,Z5116,Z469,Z469⟩,⟨(R u91 Z1430 91),Z7387,(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R (R (R Z2802 u102 102) u117 117) u120 120),Z4114⟩,⟨⟨Z676,(R Z5636 u112 112),Z676,Z676⟩,⟨(R Z1817 u103 103),(R (R Z7740 u34 34) u98 98),(R Z1817 u103 103),(R Z1817 u103 103)⟩,Z3105,Z4306⟩,⟨⟨(R u72 Z817 72),(R (R Z6846 u34 34) u98 98),(R u72 Z817 72),(R u72 Z817 72)⟩,Z2239,Z3294,Z4512⟩⟩,⟨⟨⟨(R Z87 u98 98),Z4730,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨(R Z1146 u94 94),Z7221,(R Z1146 u94 94),(R Z1146 u94 94)⟩,(R Z2593 u98 98),Z3829⟩,⟨⟨Z510,(R Z5165 u112 112),Z510,Z510⟩,⟨(R u30 Z1507 30),(R (R Z7451 u34 34) u98 98),(R u30 Z1507 30),(R u30 Z1507 30)⟩,(R Z2880 u40 40),Z4166⟩,⟨⟨Z698,(R Z5736 u112 112),Z698,Z698⟩,⟨(R u38 (R u37 Z1915 37) 38),(R (R Z7764 u34 34) u98 98),(R u38 (R u37 Z1915 37) 38),(R u38 (R u37 Z1915 37) 38)⟩,Z3187,Z4360⟩,⟨⟨Z918,(R (R Z6920 u24 24) u88 88),Z918,Z918⟩,(R u101 Z2320 101),Z3373,Z4550⟩⟩,⟨⟨⟨(R u100 Z187 100),Z5003,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z1353,Z7281,Z1353,Z1353⟩,(R Z2641 u123 123),Z3875⟩,⟨⟨Z580,Z5310,Z580,Z580⟩,⟨(R u27 Z1566 27),(R (R Z7573 u24 24) u88 88),(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u57 Z2950 57),Z4202⟩,⟨⟨Z728,(R Z5850 u112 112),Z728,Z728⟩,Z2155,Z3240,Z4420⟩,⟨⟨(R u27 Z945 27),(R (R Z6979 u24 24) u88 88),(R u27 Z945 27),(R u27 Z945 27)⟩,(R Z2380 u102 102),Z3446,Z4620⟩⟩,⟨⟨⟨(R u104 (R u72 Z383 72) 104),Z5072,(R u104 (R u72 Z383 72) 104),(R u104 (R u72 Z383 72) 104)⟩,⟨(R u27 Z1398 27),(R (R Z7339 u24 24) u88 88),(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R u100 Z2676 100),Z4072⟩,⟨⟨Z621,(R Z5412 u120 120),Z621,Z621⟩,⟨Z1651,(R (R Z7656 u24 24) u88 88),Z1651,Z1651⟩,(R u121 Z2982 121),Z4264⟩,⟨⟨Z783,(R (R Z6767 u24 24) u88 88),Z783,Z783⟩,Z2211,Z3270,Z4462⟩,⟨⟨(R Z1037 u88 88),Z7038,(R Z1037 u88 88),(R Z1037 u88 88)⟩,(R (R Z2433 u103 103) u112 112),Z3577,(R (R Z4658 u112 112) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4668 u112 112),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z1063 u5 5),Z7075,(R Z1063 u5 5),(R Z1063 u5 5)⟩,Z2442,Z3619⟩,⟨⟨(R u104 (R u72 Z394 72) 104),Z5083,(R u104 (R u72 Z394 72) 104),(R u104 (R u72 Z394 72) 104)⟩,⟨(R u27 Z1403 27),(R (R Z7356 u34 34) u98 98),(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R u100 Z2689 100),Z4090⟩,⟨⟨(R (R Z644 u5 5) u45 45),Z5443,(R (R Z644 u5 5) u45 45),(R (R Z644 u5 5) u45 45)⟩,⟨(R Z1657 u88 88),(R (R Z7674 u24 24) u88 88),(R Z1657 u88 88),(R Z1657 u88 88)⟩,(R Z3077 u59 59),Z4280⟩,⟨⟨Z796,(R (R Z6820 u24 24) u88 88),Z796,Z796⟩,(R Z2221 u123 123),Z3275,Z4478⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4708,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1105,Z7186,Z1105,Z1105⟩,Z2568,Z3762⟩,⟨⟨Z479,Z5127,Z479,Z479⟩,⟨(R (R Z1494 u89 89) u94 94),Z7397,(R (R Z1494 u89 89) u94 94),(R (R Z1494 u89 89) u94 94)⟩,Z2813,Z4134⟩,⟨⟨(R u30 Z681 30),(R Z5659 u120 120),(R u30 Z681 30),(R u30 Z681 30)⟩,⟨(R u100 Z1854 100),(R (R Z7752 u34 34) u98 98),(R u100 Z1854 100),(R u100 Z1854 100)⟩,(R u121 Z3138 121),Z4328⟩,⟨⟨(R u65 Z862 65),Z6897,(R u65 Z862 65),(R u65 Z862 65)⟩,(R u100 Z2263 100),(R (R Z3315 u112 112) u120 120),(R Z4526 u112 112)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4910,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1189,(R (R Z7233 u24 24) u88 88),Z1189,Z1189⟩,Z2601,Z3835⟩,⟨⟨(R u91 Z544 91),(R Z5179 u120 120),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u30 Z1512 30),(R (R (R (R Z7502 u24 24) u34 34) u88 88) u98 98),(R u30 Z1512 30),(R u30 Z1512 30)⟩,(R u121 Z2931 121),(R Z4176 u120 120)⟩,⟨⟨Z710,Z5750,Z710,Z710⟩,⟨(R u121 Z2106 121),Z7839,(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z3201,Z4380⟩,⟨⟨Z927,Z6930,Z927,Z927⟩,Z2342,Z3385,Z4598⟩⟩,⟨⟨⟨Z247,(R Z5029 u112 112),Z247,Z247⟩,⟨(R u91 Z1379 91),Z7292,(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2648,Z3884⟩,⟨⟨Z592,(R Z5359 u120 120),Z592,Z592⟩,⟨(R u91 Z1586 91),Z7619,(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u57 Z2955 57),Z4222⟩,⟨⟨Z754,(R Z5863 u120 120),Z754,Z754⟩,(R Z2167 u98 98),Z3257,Z4436⟩,⟨⟨(R u91 Z977 91),(R (R Z6997 u34 34) u98 98),(R u91 Z977 91),(R u91 Z977 91)⟩,Z2392,Z3475,Z4632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4678 u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1070,(R (R Z7113 u24 24) u88 88),Z1070,Z1070⟩,Z2451,Z3647⟩,⟨⟨(R u1 Z411 1),Z5090,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u91 Z1423 91),(R (R Z7360 u34 34) u98 98),(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2764,Z4098⟩,⟨⟨Z669,Z5587,Z669,Z669⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z7683 u24 24) u88 88),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z3095,Z4290⟩,⟨⟨(R u72 Z805 72),(R (R Z6826 u24 24) u88 88),(R u72 Z805 72),(R u72 Z805 72)⟩,Z2226,Z3279,Z4496⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4716 u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u30 Z1115 30),Z7197,(R u30 Z1115 30),(R u30 Z1115 30)⟩,Z2580,Z3780⟩,⟨⟨Z499,Z5136,Z499,Z499⟩,⟨(R Z1499 u89 89),(R (R Z7427 u24 24) u88 88),(R Z1499 u89 89),(R Z1499 u89 89)⟩,Z2850,Z4144⟩,⟨⟨(R u30 Z685 30),(R Z5702 u120 120),(R u30 Z685 30),(R u30 Z685 30)⟩,⟨(R u100 Z1864 100),(R (R Z7757 u34 34) u98 98),(R u100 Z1864 100),(R u100 Z1864 100)⟩,(R Z3155 u117 117),(R Z4344 u112 112)⟩,⟨⟨Z883,(R (R Z6907 u34 34) u98 98),Z883,Z883⟩,(R u101 Z2304 101),Z3337,Z4536⟩⟩,⟨⟨⟨Z139,Z4926,Z139,Z139⟩,⟨(R Z1197 u88 88),(R (R Z7251 u34 34) u98 98),(R Z1197 u88 88),(R Z1197 u88 88)⟩,(R Z2616 u59 59),Z3860⟩,⟨⟨(R u91 Z555 91),(R Z5187 u120 120),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u30 Z1517 30),(R (R Z7522 u34 34) u98 98),(R u30 Z1517 30),(R u30 Z1517 30)⟩,(R u121 Z2940 121),Z4184⟩,⟨⟨Z719,Z5793,Z719,Z719⟩,Z2130,(R Z3209 u94 94),(R Z4394 u112 112)⟩,⟨⟨Z931,Z6941,Z931,Z931⟩,Z2361,Z3413,(R Z4606 u120 120)⟩⟩,⟨⟨⟨(R Z298 u102 102),Z5057,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u91 Z1388 91),Z7302,(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2654,Z4054⟩,⟨⟨Z604,Z5370,Z604,Z604⟩,⟨(R u91 Z1596 91),(R (R (R (R Z7647 u24 24) u34 34) u88 88) u98 98),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u121 Z2975 121),Z4230⟩,⟨⟨Z774,(R Z5871 u120 120),Z774,Z774⟩,Z2175,(R Z3263 u123 123),Z4446⟩,⟨⟨Z989,Z7018,Z989,Z989⟩,(R (R Z2406 u39 39) u45 45),Z3519,Z4640⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4686,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1093 u117 117),(R (R Z7134 u34 34) u98 98),(R Z1093 u117 117),(R Z1093 u117 117)⟩,(R u57 Z2490 57),Z3708⟩,⟨⟨(R u65 Z443 65),Z5100,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1427 91),Z7383,(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R Z2775 u53 53),(R Z4108 u120 120)⟩,⟨⟨Z673,Z5599,Z673,Z673⟩,⟨(R (R (R Z1788 u33 33) u36 36) u39 39),(R (R Z7737 u34 34) u98 98),(R (R (R Z1788 u33 33) u36 36) u39 39),(R (R (R Z1788 u33 33) u36 36) u39 39)⟩,(R Z3101 u123 123),(R Z4300 u120 120)⟩,⟨⟨(R u72 Z811 72),(R (R Z6842 u34 34) u98 98),(R u72 Z811 72),(R u72 Z811 72)⟩,Z2233,Z3283,Z4506⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4724,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1140,Z7209,Z1140,Z1140⟩,(R Z2590 u98 98),Z3823⟩,⟨⟨Z507,(R Z5144 u120 120),Z507,Z507⟩,⟨(R u30 Z1504 30),(R (R Z7448 u34 34) u98 98),(R u30 Z1504 30),(R u30 Z1504 30)⟩,Z2860,Z4158⟩,⟨⟨Z689,(R Z5725 u112 112),Z689,Z689⟩,⟨(R (R (R (R u101 Z1904 101) u102 102) u103 103) u117 117),(R (R Z7761 u34 34) u98 98),(R (R (R (R u101 Z1904 101) u102 102) u103 103) u117 117),(R (R (R (R u101 Z1904 101) u102 102) u103 103) u117 117)⟩,(R u30 Z3178 30),(R Z4354 u120 120)⟩,⟨⟨Z901,Z6915,Z901,Z901⟩,(R u101 Z2313 101),Z3352,Z4544⟩⟩,⟨⟨⟨(R u72 Z179 72),Z4988,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R u30 Z1324 30),Z7276,(R u30 Z1324 30),(R u30 Z1324 30)⟩,Z2632,Z3864⟩,⟨⟨Z565,Z5247,Z565,Z565⟩,⟨(R u27 Z1554 27),(R (R (R (R Z7568 u24 24) u34 34) u88 88) u98 98),(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u57 Z2947 57),Z4194⟩,⟨⟨(R Z723 u94 94),(R (R Z5847 u112 112) u120 120),(R Z723 u94 94),(R Z723 u94 94)⟩,Z2144,(R Z3233 u59 59),(R Z4408 u120 120)⟩,⟨⟨Z935,(R (R Z6976 u24 24) u88 88),Z935,Z935⟩,(R (R Z2376 u102 102) u112 112),Z3441,Z4614⟩⟩,⟨⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),(R Z5066 u112 112),(R (R (R Z324 u5 5) u8 8) u39 39),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨(R u27 Z1395 27),(R (R Z7336 u24 24) u88 88),(R u27 Z1395 27),(R u27 Z1395 27)⟩,Z2662,Z4062⟩,⟨⟨Z615,(R Z5408 u120 120),Z615,Z615⟩,⟨(R u30 Z1622 30),(R (R (R (R Z7651 u24 24) u34 34) u88 88) u98 98),(R u30 Z1622 30),(R u30 Z1622 30)⟩,(R u121 Z2979 121),Z4250⟩,⟨⟨Z778,(R (R Z6752 u24 24) u88 88),Z778,Z778⟩,(R Z2194 u59 59),Z3267,(R Z4456 u120 120)⟩,⟨⟨Z1019,Z7027,Z1019,Z1019⟩,(R (R Z2429 u103 103) u112 112),Z3566,(R Z4650 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4696 u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1101,(R (R Z7176 u24 24) u88 88),Z1101,Z1101⟩,Z2541,Z3753⟩,⟨⟨Z471,(R Z5120 u112 112),Z471,Z471⟩,⟨Z1447,Z7388,Z1447,Z1447⟩,(R (R (R Z2803 u102 102) u117 117) u120 120),Z4116⟩,⟨⟨(R u30 Z677 30),Z5644,(R u30 Z677 30),(R u30 Z677 30)⟩,⟨(R u104 (R u100 Z1849 100) 104),(R (R Z7748 u34 34) u98 98),(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,(R u57 Z3112 57),Z4308⟩,⟨⟨(R u72 Z820 72),Z6872,(R u72 Z820 72),(R u72 Z820 72)⟩,Z2242,Z3297,Z4518⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4732,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1147 u88 88) u94 94),(R (R (R (R Z7228 u24 24) u34 34) u88 88) u98 98),(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,Z2594,Z3830⟩,⟨⟨Z511,Z5171,Z511,Z511⟩,⟨(R u30 Z1508 30),Z7469,(R u30 Z1508 30),(R u30 Z1508 30)⟩,(R (R Z2883 u24 24) u40 40),Z4168⟩,⟨⟨Z702,(R Z5737 u112 112),Z702,Z702⟩,⟨(R u57 Z2067 57),(R (R Z7765 u34 34) u98 98),(R u57 Z2067 57),(R u57 Z2067 57)⟩,Z3192,Z4364⟩,⟨⟨Z920,(R (R Z6922 u34 34) u98 98),Z920,Z920⟩,(R u101 Z2322 101),Z3375,Z4552⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),(R Z5005 u112 112),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R (R Z1355 u89 89) u94 94),Z7282,(R (R Z1355 u89 89) u94 94),(R (R Z1355 u89 89) u94 94)⟩,(R Z2642 u123 123),Z3876⟩,⟨⟨Z583,Z5340,Z583,Z583⟩,⟨(R u27 Z1571 27),(R (R Z7574 u24 24) u88 88),(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R u57 Z2951 57),Z4206⟩,⟨⟨Z733,(R Z5851 u112 112),Z733,Z733⟩,Z2156,Z3245,Z4422⟩,⟨⟨(R u27 Z954 27),(R (R Z6992 u34 34) u98 98),(R u27 Z954 27),(R u27 Z954 27)⟩,(R (R Z2381 u102 102) u112 112),Z3447,(R Z4622 u112 112)⟩⟩,⟨⟨⟨(R u104 (R u72 Z386 72) 104),Z5076,(R u104 (R u72 Z386 72) 104),(R u104 (R u72 Z386 72) 104)⟩,⟨(R u27 Z1399 27),(R (R Z7340 u24 24) u88 88),(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R u100 Z2681 100),Z4078⟩,⟨⟨(R Z639 u5 5),(R Z5413 u120 120),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R (R Z1653 u88 88) u94 94),(R (R Z7667 u24 24) u88 88),(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,(R Z3073 u59 59),Z4268⟩,⟨⟨Z784,(R (R Z6769 u34 34) u98 98),Z784,Z784⟩,Z2214,Z3271,Z4464⟩,⟨⟨(R Z1038 u88 88),(R (R Z7056 u24 24) u88 88),(R Z1038 u88 88),(R Z1038 u88 88)⟩,Z2436,Z3579,(R (R Z4660 u112 112) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4670 u112 112),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1065 u5 5) u53 53),(R (R Z7083 u24 24) u88 88),(R (R Z1065 u5 5) u53 53),(R (R Z1065 u5 5) u53 53)⟩,Z2445,Z3620⟩,⟨⟨(R u104 (R u72 Z397 72) 104),(R Z5084 u120 120),(R u104 (R u72 Z397 72) 104),(R u104 (R u72 Z397 72) 104)⟩,⟨(R u27 Z1404 27),(R (R Z7357 u34 34) u98 98),(R u27 Z1404 27),(R u27 Z1404 27)⟩,(R u100 Z2693 100),Z4092⟩,⟨⟨Z660,(R Z5474 u112 112),Z660,Z660⟩,⟨(R (R Z1658 u88 88) u94 94),(R (R Z7676 u24 24) u88 88),(R (R Z1658 u88 88) u94 94),(R (R Z1658 u88 88) u94 94)⟩,Z3089,Z4284⟩,⟨⟨(R Z798 u8 8),(R (R Z6822 u24 24) u88 88),(R Z798 u8 8),(R Z798 u8 8)⟩,(R Z2222 u123 123),Z3276,(R Z4486 u112 112)⟩⟩,⟨⟨⟨Z35,(R Z4710 u120 120),Z35,Z35⟩,⟨(R u30 Z1112 30),Z7187,(R u30 Z1112 30),(R u30 Z1112 30)⟩,Z2571,Z3763⟩,⟨⟨Z481,(R Z5131 u112 112),Z481,Z481⟩,⟨(R (R Z1495 u89 89) u94 94),(R (R Z7401 u34 34) u98 98),(R (R Z1495 u89 89) u94 94),(R (R Z1495 u89 89) u94 94)⟩,Z2815,Z4138⟩,⟨⟨Z682,(R (R Z5689 u112 112) u120 120),Z682,Z682⟩,⟨(R u104 (R u100 Z1861 100) 104),(R (R Z7754 u34 34) u98 98),(R u104 (R u100 Z1861 100) 104),(R u104 (R u100 Z1861 100) 104)⟩,(R u121 Z3143 121),Z4336⟩,⟨⟨(R u65 Z866 65),Z6901,(R u65 Z866 65),(R u65 Z866 65)⟩,(R u100 Z2264 100),(R (R Z3316 u112 112) u120 120),(R Z4528 u112 112)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4912,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1190,(R (R Z7234 u24 24) u88 88),Z1190,Z1190⟩,Z2604,Z3854⟩,⟨⟨(R u91 Z548 91),Z5180,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u30 Z1513 30),(R (R Z7506 u24 24) u88 88),(R u30 Z1513 30),(R u30 Z1513 30)⟩,(R u121 Z2932 121),Z4178⟩,⟨⟨Z712,Z5751,Z712,Z712⟩,⟨(R u121 Z2109 121),Z7843,(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R Z3206 u94 94),Z4386⟩,⟨⟨Z928,Z6931,Z928,Z928⟩,Z2345,Z3386,Z4600⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),Z5033,(R (R Z268 u5 5) u8 8),(R (R Z268 u5 5) u8 8)⟩,⟨(R u91 Z1380 91),(R (R Z7297 u34 34) u98 98),(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2649,Z3886⟩,⟨⟨Z593,Z5360,Z593,Z593⟩,⟨(R u91 Z1590 91),(R (R (R (R Z7643 u24 24) u34 34) u88 88) u98 98),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u57 Z2956 57),Z4224⟩,⟨⟨Z760,Z5866,Z760,Z760⟩,(R Z2168 u98 98),(R Z3258 u123 123),Z4440⟩,⟨⟨(R u91 Z979 91),(R (R Z6998 u34 34) u98 98),(R u91 Z979 91),(R u91 Z979 91)⟩,Z2401,Z3508,(R Z4634 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4680 u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1073,(R (R Z7114 u24 24) u88 88),Z1073,Z1073⟩,Z2454,Z3649⟩,⟨⟨(R u65 Z434 65),Z5091,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1424 91),Z7364,(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2766,Z4100⟩,⟨⟨Z670,(R Z5591 u112 112),Z670,Z670⟩,⟨Z1765,(R (R Z7734 u34 34) u98 98),Z1765,Z1765⟩,Z3097,Z4292⟩,⟨⟨Z806,(R (R Z6827 u24 24) u88 88),Z806,Z806⟩,Z2227,Z3280,(R Z4498 u120 120)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4718 u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1127,Z7200,Z1127,Z1127⟩,Z2582,Z3784⟩,⟨⟨Z501,Z5139,Z501,Z501⟩,⟨(R u30 Z1501 30),(R (R Z7444 u34 34) u98 98),(R u30 Z1501 30),(R u30 Z1501 30)⟩,(R (R (R Z2853 u103 103) u117 117) u120 120),Z4146⟩,⟨⟨Z686,(R Z5703 u120 120),Z686,Z686⟩,⟨(R u100 (R Z1868 u98 98) 100),(R (R Z7758 u34 34) u98 98),(R u100 (R Z1868 u98 98) 100),(R u100 (R Z1868 u98 98) 100)⟩,Z3158,Z4346⟩,⟨⟨Z894,Z6911,Z894,Z894⟩,(R u101 Z2307 101),Z3339,(R Z4538 u120 120)⟩⟩,⟨⟨⟨Z141,(R Z4930 u112 112),Z141,Z141⟩,⟨(R Z1198 u88 88),(R (R Z7253 u34 34) u98 98),(R Z1198 u88 88),(R Z1198 u88 88)⟩,Z2621,Z3861⟩,⟨⟨(R u91 Z557 91),Z5190,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u30 Z1518 30),(R (R Z7526 u34 34) u98 98),(R u30 Z1518 30),(R u30 Z1518 30)⟩,(R u121 Z2942 121),Z4186⟩,⟨⟨(R Z720 u94 94),(R Z5799 u112 112),(R Z720 u94 94),(R Z720 u94 94)⟩,(R Z2138 u34 34),(R Z3210 u94 94),(R Z4396 u112 112)⟩,⟨⟨Z932,(R (R Z6947 u24 24) u88 88),Z932,Z932⟩,Z2362,Z3432,(R Z4608 u120 120)⟩⟩,⟨⟨⟨Z300,Z5062,Z300,Z300⟩,⟨(R u91 Z1390 91),(R (R Z7308 u24 24) u88 88),(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2656,Z4056⟩,⟨⟨Z607,Z5403,Z607,Z607⟩,⟨(R u91 Z1597 91),(R (R (R (R Z7648 u24 24) u34 34) u88 88) u98 98),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u121 Z2976 121),(R Z4238 u120 120)⟩,⟨⟨Z775,Z5872,Z775,Z775⟩,Z2181,Z3264,Z4448⟩,⟨⟨Z999,Z7022,Z999,Z999⟩,Z2420,Z3524,Z4642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4688,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1094 u117 117),Z7153,(R Z1094 u117 117),(R Z1094 u117 117)⟩,(R u121 Z2516 121),Z3716⟩,⟨⟨(R u65 Z450 65),Z5103,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1428 91),Z7384,(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2797,Z4110⟩,⟨⟨(R u30 Z674 30),(R Z5601 u112 112),(R u30 Z674 30),(R u30 Z674 30)⟩,⟨(R u100 Z1799 100),(R (R Z7738 u34 34) u98 98),(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R Z3102 u123 123),Z4302⟩,⟨⟨(R u72 Z814 72),(R (R Z6844 u34 34) u98 98),(R u72 Z814 72),(R u72 Z814 72)⟩,Z2235,Z3284,Z4508⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4726,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1142 u88 88) u94 94),Z7211,(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,(R Z2591 u98 98),Z3824⟩,⟨⟨Z508,Z5145,Z508,Z508⟩,⟨(R u30 Z1505 30),(R (R Z7449 u34 34) u98 98),(R u30 Z1505 30),(R u30 Z1505 30)⟩,Z2864,(R Z4162 u112 112)⟩,⟨⟨(R u30 Z690 30),(R (R Z5734 u112 112) u120 120),(R u30 Z690 30),(R u30 Z690 30)⟩,⟨(R u38 (R u37 Z1913 37) 38),(R (R Z7762 u34 34) u98 98),(R u38 (R u37 Z1913 37) 38),(R u38 (R u37 Z1913 37) 38)⟩,Z3179,(R Z4356 u120 120)⟩,⟨⟨Z914,Z6916,Z914,Z914⟩,(R u101 Z2316 101),Z3353,Z4546⟩⟩,⟨⟨⟨(R u100 (R u72 Z185 72) 100),Z4989,(R u100 (R u72 Z185 72) 100),(R u100 (R u72 Z185 72) 100)⟩,⟨(R Z1331 u25 25),Z7278,(R Z1331 u25 25),(R Z1331 u25 25)⟩,Z2636,Z3866⟩,⟨⟨Z576,(R Z5261 u112 112),Z576,Z576⟩,⟨(R u27 Z1564 27),(R (R Z7571 u24 24) u88 88),(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R u57 Z2948 57),Z4198⟩,⟨⟨Z724,(R (R Z5848 u112 112) u120 120),Z724,Z724⟩,Z2147,(R Z3234 u59 59),Z4414⟩,⟨⟨Z936,(R (R Z6977 u24 24) u88 88),Z936,Z936⟩,(R (R Z2377 u102 102) u112 112),Z3443,Z4616⟩⟩,⟨⟨⟨(R u72 Z334 72),(R Z5069 u120 120),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u27 Z1396 27),(R (R Z7337 u24 24) u88 88),(R u27 Z1396 27),(R u27 Z1396 27)⟩,Z2665,Z4064⟩,⟨⟨Z616,Z5409,Z616,Z616⟩,⟨(R Z1631 u24 24),(R (R Z7654 u24 24) u88 88),(R Z1631 u24 24),(R Z1631 u24 24)⟩,(R u121 Z2980 121),Z4252⟩,⟨⟨Z780,(R (R Z6754 u34 34) u98 98),Z780,Z780⟩,Z2197,Z3268,Z4458⟩,⟨⟨Z1030,Z7029,Z1030,Z1030⟩,(R (R Z2430 u103 103) u112 112),Z3572,(R Z4652 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4700,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1102,(R (R Z7178 u34 34) u98 98),Z1102,Z1102⟩,Z2552,Z3754⟩,⟨⟨Z472,(R Z5123 u120 120),Z472,Z472⟩,⟨(R u30 Z1455 30),Z7390,(R u30 Z1455 30),(R u30 Z1455 30)⟩,(R (R Z2804 u102 102) u117 117),Z4122⟩,⟨⟨Z678,(R Z5647 u120 120),Z678,Z678⟩,⟨(R u104 (R u100 Z1850 100) 104),(R (R Z7749 u34 34) u98 98),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,(R u57 Z3118 57),Z4312⟩,⟨⟨(R Z826 u112 112),Z6885,(R Z826 u112 112),(R Z826 u112 112)⟩,(R u100 Z2251 100),Z3303,Z4520⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4904,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1148,(R (R Z7229 u24 24) u88 88),Z1148,Z1148⟩,Z2595,Z3831⟩,⟨⟨(R u27 Z518 27),(R (R Z5174 u112 112) u120 120),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u30 Z1509 30),Z7472,(R u30 Z1509 30),(R u30 Z1509 30)⟩,(R (R Z2884 u24 24) u40 40),Z4170⟩,⟨⟨Z704,(R Z5747 u120 120),Z704,Z704⟩,⟨(R u121 Z2093 121),(R (R Z7766 u34 34) u98 98),(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z3195,Z4368⟩,⟨⟨Z921,Z6926,Z921,Z921⟩,Z2325,Z3378,Z4592⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z5021,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R (R Z1356 u89 89) u94 94),Z7283,(R (R Z1356 u89 89) u94 94),(R (R Z1356 u89 89) u94 94)⟩,(R Z2644 u123 123),Z3880⟩,⟨⟨Z588,Z5349,Z588,Z588⟩,⟨(R u91 Z1580 91),(R (R Z7575 u24 24) u88 88),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u57 Z2952 57),Z4210⟩,⟨⟨Z739,(R Z5853 u120 120),Z739,Z739⟩,Z2162,Z3246,Z4424⟩,⟨⟨(R u91 Z967 91),(R (R Z6994 u34 34) u98 98),(R u91 Z967 91),(R u91 Z967 91)⟩,Z2382,Z3469,(R Z4624 u112 112)⟩⟩,⟨⟨⟨(R u104 (R u72 Z388 72) 104),Z5077,(R u104 (R u72 Z388 72) 104),(R u104 (R u72 Z388 72) 104)⟩,⟨(R u27 Z1400 27),(R (R Z7341 u24 24) u88 88),(R u27 Z1400 27),(R u27 Z1400 27)⟩,(R u100 Z2683 100),Z4080⟩,⟨⟨(R (R Z640 u5 5) u45 45),Z5415,(R (R Z640 u5 5) u45 45),(R (R Z640 u5 5) u45 45)⟩,⟨(R (R Z1654 u88 88) u94 94),(R (R Z7668 u24 24) u88 88),(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,(R Z3074 u59 59),Z4270⟩,⟨⟨Z787,(R (R Z6781 u24 24) u88 88),Z787,Z787⟩,(R Z2217 u123 123),Z3272,Z4468⟩,⟨⟨(R Z1040 u88 88),(R (R Z7058 u34 34) u98 98),(R Z1040 u88 88),(R Z1040 u88 88)⟩,Z2438,Z3603,(R Z4662 u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19028 ok19028)
