import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s34877 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141303419248833) (lf 57349) (lf 57349)) (node (lf 1008911880453079192) (lf 1144024269602144328) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 17114341567) (lf 9297969755648862617644) (lf 17114341567) (lf 17114341567)) (node (lf 64328745918533) (lf 107763951239216) (lf 64328745918533) (lf 64328745918533))) (node (node (lf 900812293645844612) (lf 3359035) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1417261) (lf 139648446742556) (lf 1417261) (lf 1417261)) (node (lf 98531217785703672605851654) (lf 9372081028500401651824) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8855504637150434525356) (lf 8707800060372300988486) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1677910035) (lf 3359091) (lf 1677910035) (lf 1677910035)) (node (lf 132503030849705) (lf 109964048269376) (lf 132503030849705) (lf 132503030849705)) (node (lf 123159329734856) (lf 107761535320076) (lf 123159329734856) (lf 123159329734856)) (lf 2056419)) (node (node (lf 10805813389) (lf 1135014318682636312) (lf 10805813389) (lf 10805813389)) (node (lf 16845889723) (lf 8855220867485170778140) (lf 16845889723) (lf 16845889723)) (node (lf 1117010369560772760) (lf 7231916391796985692180) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 139104664527037))) (node (node (node (lf 1597587) (lf 3227913) (lf 1597587) (lf 1597587)) (node (lf 12148088965) (lf 1035951072684589152) (lf 12148088965) (lf 12148088965)) (node (lf 96716463925156082222497824) (lf 9372080991117006307372) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1612349146650951718) (lf 8707863098672456384560) (lf 1612349146650951718) (lf 1612349146650951718))) (node (node (lf 1171471) (lf 3162439) (lf 1171471) (lf 1171471)) (node (lf 130304812916909) (lf 102265856147496) (lf 130304812916909) (lf 130304812916909)) (node (lf 13490512069) (lf 87970057289736) (lf 13490512069) (lf 13490512069)) (node (lf 140203907735783) (lf 9445804931310846591046) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 18143619768329) (lf 3391869) (lf 18143619768329) (lf 18143619768329)) (node (lf 1387172460663054356) (lf 138552693194836) (lf 1387172460663054356) (lf 1387172460663054356)) (node (lf 1531287650685304900) (lf 122055186694156) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 16712114405)) (node (node (lf 10551960982613844549654) (lf 1144021518340046878) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 35738221912093) (lf 8855337961075482624028) (lf 35738221912093) (lf 35738221912093)) (node (lf 69825498701855) (lf 8781541973183208931348) (lf 69825498701855) (lf 69825498701855)) (lf 141304358756543))) (node (node (node (lf 13221601413) (lf 3375385) (lf 13221601413) (lf 13221601413)) (node (lf 6912598055) (lf 1135043458626453624) (lf 6912598055) (lf 6912598055)) (node (lf 141300197728433) (lf 9298113878533520130106) (lf 141300197728433) (lf 141300197728433)) (node (lf 16040960235) (lf 130854501072956) (lf 16040960235) (lf 16040960235))) (node (node (lf 1237139) (lf 3408215) (lf 1237139) (lf 1237139)) (node (lf 7449468943) (lf 116559775957036) (lf 7449468943) (lf 7449468943)) (node (lf 1794243) (lf 1114120) (lf 1794243) (lf 1794243)) (node (lf 70926084202545) (lf 1949806) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 101715631349909) (lf 11677491246) (lf 101715631349909) (lf 101715631349909)) (node (lf 1515671) (lf 136355548954736) (lf 1515671) (lf 1515671)) (node (lf 14967038163) (lf 7231970431693979353102) (lf 14967038163) (lf 14967038163)) (lf 16712114361)) (node (node (lf 122608365592719) (lf 1080971124630487086) (lf 122608365592719) (lf 122608365592719)) (node (lf 139100906021037) (lf 7822176178857304195102) (lf 139100906021037) (lf 139100906021037)) (node (lf 1144037465621479582) (lf 8707655924293503942688) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 70927023808577))) (node (node (node (lf 10134610055) (lf 3309867) (lf 10134610055) (lf 10134610055)) (node (lf 1333091880732508168) (lf 86871887822876) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 1728707) (lf 9372026958916594040896) (lf 1728707) (lf 1728707)) (node (lf 132507057873125) (lf 9445669822222513602628) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 99516071190675) (lf 3408231) (lf 99516071190675) (lf 99516071190675)) (node (lf 26941189365801) (lf 105565196386356) (lf 26941189365801) (lf 26941189365801)) (node (lf 7449731143) (lf 87970325725196) (lf 7449731143) (lf 7449731143)) (lf 132507057660081)) (node (node (lf 12550660243) (lf 878287699444989976) (lf 12550660243) (lf 12550660243)) (node (lf 12416622761) (lf 8264852999531353325596) (lf 12416622761) (lf 12416622761)) (node (lf 16711868617) (lf 114358739402766) (lf 16711868617) (lf 16711868617)) (lf 16846250171)) (node (node (lf 10625756967207516225560) (lf 954870336271843392) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 9298010295745849426076) (lf 9371810772940340330536) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 123710025113761) (lf 114359947362336) (lf 123710025113761) (lf 123710025113761)) (lf 141304359002337)))) (node (node (node (node (lf 286727) (lf 9482770506746634698944) (lf 286727) (lf 286727)) (node (lf 811043) (lf 1035944475614822484) (lf 811043) (lf 811043)) (node (lf 12819226783) (lf 8855301941074556616748) (lf 12819226783) (lf 12819226783)) (node (lf 15906676963) (lf 108863462883376) (lf 15906676963) (lf 15906676963))) (node (node (lf 1155085) (lf 3277117) (lf 1155085) (lf 1155085)) (node (lf 4094009357) (lf 102265185058846) (lf 4094009357) (lf 4094009357)) (node (lf 127008023044231) (lf 7231754255613330292744) (lf 127008023044231) (lf 127008023044231)) (node (lf 1957999) (lf 1622086) (lf 1957999) (lf 1957999))) (node (node (lf 10268893331) (lf 3539315) (lf 10268893331) (lf 10268893331)) (node (lf 132504104607917) (lf 138551351017536) (lf 132504104607917) (lf 132504104607917)) (node (lf 5839167571) (lf 108861046964236) (lf 5839167571) (lf 5839167571)) (lf 2007157)) (node (node (lf 12684861581) (lf 1116999920441557020) (lf 12684861581) (lf 12684861581)) (node (lf 35738222026797) (lf 7822257242551085383708) (lf 35738222026797) (lf 35738222026797)) (node (lf 6376087635) (lf 8707655917696434176020) (lf 6376087635) (lf 6376087635)) (lf 1139548161054703804))) (node (node (node (lf 872488965) (lf 3195149) (lf 872488965) (lf 872488965)) (node (lf 15369412781) (lf 1144037463741677664) (lf 15369412781) (lf 15369412781)) (node (lf 96718788228421268019740704) (lf 9298276001523035996206) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 130857387704518) (lf 140749300564016) (lf 130857387704518) (lf 130857387704518))) (node (node (lf 1216014783430770703) (lf 3195211) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 15906218125) (lf 123156577386536) (lf 15906218125) (lf 15906218125)) (node (lf 13490512009) (lf 103363220307976) (lf 13490512009) (lf 13490512009)) (node (lf 140203773485231) (lf 130855843250256) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10330320810210796666888) (lf 3539325) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 16443220149) (lf 139652339056726) (lf 16443220149) (lf 16443220149)) (node (lf 14295916741) (lf 130851279847436) (lf 14295916741) (lf 14295916741)) (lf 16980549845)) (node (node (lf 14966595743) (lf 1026927928699289640) (lf 14966595743) (lf 14966595743)) (node (lf 68723570810925) (lf 8265105201110486532124) (lf 68723570810925) (lf 68723570810925)) (node (lf 69825364418591) (lf 8781587009179482718228) (lf 69825364418591) (lf 69825364418591)) (lf 1153061709118554334))) (node (node (node (lf 1105927) (lf 3490077) (lf 1105927) (lf 1105927)) (node (lf 15503532199) (lf 92369177608216) (lf 15503532199) (lf 15503532199)) (node (lf 141300197695649) (lf 9150666026733141884986) (lf 141300197695649) (lf 141300197695649)) (node (lf 16846282987) (lf 140750105870396) (lf 16846282987) (lf 16846282987))) (node (node (lf 15944596496403) (lf 3162463) (lf 15944596496403) (lf 15944596496403)) (node (lf 105015240155279) (lf 131952938975276) (lf 105015240155279) (lf 105015240155279)) (node (lf 14027432133) (lf 122054918258696) (lf 14027432133) (lf 14027432133)) (node (lf 62129722499121) (lf 140753461313646) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 12416393365) (lf 13087801408) (lf 12416393365) (lf 12416393365)) (node (lf 104465954029718) (lf 139654620758136) (lf 104465954029718) (lf 104465954029718)) (node (lf 14430036119) (lf 7305793436785970806798) (lf 14430036119) (lf 14430036119)) (lf 8523849851)) (node (node (lf 35736342749213) (lf 963877534721294388) (lf 35736342749213) (lf 35736342749213)) (node (lf 139101174472885) (lf 7084324435803647606824) (lf 139101174472885) (lf 139101174472885)) (node (lf 70925010329681) (lf 103364830920736) (lf 70925010329681) (lf 70925010329681)) (lf 70926889590897))) (node (node (node (lf 13356032135) (lf 3309873) (lf 13356032135) (lf 13356032135)) (node (lf 11342766217) (lf 98966515908636) (lf 11342766217) (lf 11342766217)) (node (lf 11953940565910847266882) (lf 9150666041026793046100) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 139104396091621) (lf 130855037943876) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 117108525703317) (lf 3178861) (lf 117108525703317) (lf 117108525703317)) (node (lf 62125695688745) (lf 138550545711156) (lf 62125695688745) (lf 62125695688745)) (node (lf 7449731087) (lf 8781370831999322030092) (lf 7449731087) (lf 7449731087)) (lf 1085498367919390896)) (node (node (lf 102265185861778) (lf 878300893584719896) (lf 102265185861778) (lf 102265185861778)) (node (lf 12953526425) (lf 7084306414808068325404) (lf 12953526425) (lf 12953526425)) (node (lf 16711950549) (lf 1163278) (lf 16711950549) (lf 16711950549)) (lf 70926889492541)) (node (node (lf 123705863954589) (lf 1080971125838446656) (lf 123705863954589) (lf 123705863954589)) (node (lf 4362592303) (lf 9298113868637915480104) (lf 4362592303) (lf 4362592303)) (node (lf 17248821409) (lf 1310752) (lf 17248821409) (lf 17248821409)) (lf 141304358969537)))) (node (node (node (node (lf 1106053) (lf 3195139) (lf 1106053) (lf 1106053)) (node (lf 12148088995) (lf 1144030866671910996) (lf 12148088995) (lf 12148088995)) (node (lf 1581121) (lf 9150485875051465343020) (lf 1581121) (lf 1581121)) (node (lf 15906676933) (lf 8707800048277673082928) (lf 15906676933) (lf 15906676933))) (node (node (lf 147337511141389) (lf 3440961) (lf 147337511141389) (lf 147337511141389)) (node (lf 59927477755949) (lf 123155906297886) (lf 59927477755949) (lf 59927477755949)) (node (lf 8486466154191170060422) (lf 8781280757807751200776) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 69826438291503) (lf 122059079008326) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10671546515) (lf 3424633) (lf 10671546515) (lf 10671546515)) (node (lf 1080961229026328744) (lf 131954818023496) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 14698586323) (lf 8707800028486463782924) (lf 14698586323) (lf 14698586323)) (lf 8121131061)) (node (node (lf 103914386137229) (lf 878304192522305566) (lf 103914386137229) (lf 103914386137229)) (node (lf 33539064504349) (lf 7379562406379015110684) (lf 33539064504349) (lf 33539064504349)) (node (lf 1827035) (lf 7305793440084505690132) (lf 1827035) (lf 1827035)) (lf 14093889002893577404510))) (node (node (node (lf 4630618117) (lf 3326221) (lf 4630618117) (lf 4630618117)) (node (lf 1026919682631073954) (lf 1135032463510175844) (lf 1026919682631073954) (lf 1026919682631073954)) (node (lf 141300197744829) (lf 7822284277342989189172) (lf 141300197744829) (lf 141300197744829)) (node (lf 1071983720075411622) (lf 8707746011679214305340) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 10604372102) (lf 3211601) (lf 10604372102) (lf 10604372102)) (node (lf 3288719399) (lf 136350717116456) (lf 3288719399) (lf 3288719399)) (node (lf 14027399305) (lf 8191237149027105013768) (lf 14027399305) (lf 14027399305)) (node (lf 1144046262788374702) (lf 129756331606096) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 10330428900450345582600) (lf 3441023) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 516153) (lf 138553498501216) (lf 516153) (lf 516153)) (node (lf 14295802005) (lf 7305577264003856629774) (lf 14295802005) (lf 14295802005)) (lf 16443416757)) (node (node (lf 122606352326799) (lf 900827139401121836) (lf 122606352326799) (lf 122606352326799)) (node (lf 95509714830349899516968988) (lf 9298167905236374257692) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 140202833862875) (lf 130851816718356) (lf 140202833862875) (lf 140202833862875)) (lf 1148555359906676926))) (node (node (node (lf 4764803079) (lf 3326241) (lf 4764803079) (lf 4764803079)) (node (lf 15503581351) (lf 109961363914776) (lf 15503581351) (lf 15503581351)) (node (lf 9445602264933595545760) (lf 9372062984415078187066) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 68727060930661) (lf 8707755023276515573828) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 46731190542357) (lf 3490145) (lf 46731190542357) (lf 46731190542357)) (node (lf 131404458745999) (lf 102266258800686) (lf 131404458745999) (lf 131404458745999)) (node (lf 13758931085) (lf 6936615359831718608908) (lf 13758931085) (lf 13758931085)) (node (lf 141303419363565) (lf 130857722298476) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 12416393353) (lf 15033983072) (lf 12416393353) (lf 12416393353)) (node (lf 8120639541) (lf 6346436649659320827928) (lf 8120639541) (lf 8120639541)) (node (lf 999917328870719638) (lf 8707745986390446866446) (lf 999917328870719638) (lf 999917328870719638)) (lf 8523833403)) (node (node (lf 53330676293663) (lf 1116999922052169780) (lf 53330676293663) (lf 53330676293663)) (node (lf 103915996946589) (lf 8264925063722461151272) (lf 103915996946589) (lf 103915996946589)) (node (lf 1585337444088922192) (lf 107762877497376) (lf 1585337444088922192) (lf 1585337444088922192)) (lf 70926889525313))) (node (node (node (lf 9740205143286557491204) (lf 3473717) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12416524425) (lf 116558702215196) (lf 12416524425) (lf 12416524425)) (node (lf 8412670172896167502018) (lf 9150666047623862812768) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 139104396091565) (lf 8781650085962545086532) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 117110136283269) (lf 3309933) (lf 117110136283269) (lf 117110136283269)) (node (lf 62126769446957) (lf 116560715481146) (lf 62126769446957) (lf 62126769446957)) (node (lf 1513271052884099144) (lf 8191147079233580695564) (lf 1513271052884099144) (lf 1513271052884099144)) (lf 958547)) (node (node (lf 119859250970770) (lf 954870333587488792) (lf 119859250970770) (lf 119859250970770)) (node (lf 16711622809) (lf 7084324429206577840156) (lf 16711622809) (lf 16711622809)) (node (lf 16711852185) (lf 122055320911886) (lf 16711852185) (lf 16711852185)) (lf 14020102025499227553852)) (node (node (lf 106113677893785) (lf 954873085252239432) (lf 106113677893785) (lf 106113677893785)) (node (lf 4228341791) (lf 9298275998224501112872) (lf 4228341791) (lf 4228341791)) (node (lf 7181492323) (lf 122056528871456) (lf 7181492323) (lf 7181492323)) (lf 141304224751857)))) (node (node (node (node (lf 1204359) (lf 3547567) (lf 1204359) (lf 1204359)) (node (lf 15369412771) (lf 1117010368419266646) (lf 15369412771) (lf 15369412771)) (node (lf 70922862567473) (lf 9150666019036560490540) (lf 70922862567473) (lf 70922862567473)) (node (lf 61029808365639) (lf 129754184122416) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 112160656171140) (lf 3195205) (lf 112160656171140) (lf 112160656171140)) (node (lf 12685025453) (lf 138549069316126) (lf 12685025453) (lf 12685025453)) (node (lf 40136939708425) (lf 7305577260705321746440) (lf 40136939708425) (lf 40136939708425)) (node (lf 110621361578709332299202606) (lf 130855172161606) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 14429642887) (lf 3539321) (lf 14429642887) (lf 14429642887)) (node (lf 1482805) (lf 123159530176596) (lf 1482805) (lf 1482805)) (node (lf 14698569875) (lf 1146892) (lf 14698569875) (lf 14698569875)) (lf 7852564565)) (node (node (lf 34636831121423) (lf 1008913529518686238) (lf 34636831121423) (lf 34636831121423)) (node (lf 68723570860061) (lf 8855301932278463594524) (lf 68723570860061) (lf 68723570860061)) (node (lf 69825498701915) (lf 8707745989688981749780) (lf 69825498701915) (lf 69825498701915)) (lf 141304358985967))) (node (node (node (lf 1122437) (lf 3260687) (lf 1122437) (lf 1122437)) (node (lf 1026919682631073924) (lf 1144040762276560998) (lf 1026919682631073924) (lf 1026919682631073924)) (node (lf 106115557171377) (lf 9298023806540972556346) (lf 106115557171377) (lf 106115557171377)) (node (lf 893035) (lf 114361826410556) (lf 893035) (lf 893035))) (node (node (lf 1204243) (lf 3391829) (lf 1204243) (lf 1204243)) (node (lf 61026184060943) (lf 98967589650476) (lf 61026184060943) (lf 61026184060943)) (node (lf 1486246157188972610) (lf 8707754990291166740488) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 70926084202605) (lf 129757271130206) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 88520954929289) (lf 13087506460) (lf 88520954929289) (lf 88520954929289)) (node (lf 516119) (lf 138553766936676) (lf 516119) (lf 516119)) (node (lf 1761367) (lf 87970459942926) (lf 1761367) (lf 1761367)) (lf 1693423836756607032)) (node (node (lf 12819095695) (lf 954870335063883822) (lf 12819095695) (lf 12819095695)) (node (lf 139101174472891) (lf 9298239962830412316700) (lf 139101174472891) (lf 139101174472891)) (node (lf 140202699612319) (lf 130851816718356) (lf 140202699612319) (lf 140202699612319)) (lf 70927023841377))) (node (node (node (lf 9597689991) (lf 3457321) (lf 9597689991) (lf 9597689991)) (node (lf 26940786663433) (lf 131951596797976) (lf 26940786663433) (lf 26940786663433)) (node (lf 565315) (lf 9298167925027583557696) (lf 565315) (lf 565315)) (node (lf 13429734148749317144620) (lf 8191291225207982391364) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 83418980732527781374738436) (lf 3457381) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1071961176731410574) (lf 123156980039726) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 6376005711) (lf 81373255860236) (lf 6376005711) (lf 6376005711)) (lf 141303419363505)) (node (node (lf 14698143901) (lf 16107724912) (lf 14698143901) (lf 14698143901)) (node (lf 3825541145) (lf 8264952076524132401176) (lf 3825541145) (lf 3825541145)) (node (lf 14430150809) (lf 8707754993589701623822) (lf 14430150809) (lf 14430150809)) (lf 16980598971)) (node (node (lf 53330676293657) (lf 963877535123947578) (lf 53330676293657) (lf 53330676293657)) (node (lf 7084401006900703232156) (lf 9150422822457658785832) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 15101321425) (lf 108862389141536) (lf 15101321425) (lf 15101321425)) (lf 70926620958785))) (node (node (node (lf 110511187370117) (lf 3408183) (lf 110511187370117) (lf 110511187370117)) (node (lf 3959808045) (lf 126454307012636) (lf 3959808045) (lf 3959808045)) (node (lf 8412670172895966150788) (lf 9372081019704308629600) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 130307497500845) (lf 140750642741316) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 7822230218758660702340) (lf 3309935) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11216124835161333661736) (lf 131953878499386) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 132505178579145) (lf 103363488743436) (lf 132505178579145) (lf 132505178579145)) (lf 1666398940121808978)) (node (node (lf 33537319477261) (lf 1026927927625547800) (lf 33537319477261) (lf 33537319477261)) (node (lf 1414197357364871227) (lf 8855211860285916020764) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 16711753881) (lf 140747018862606) (lf 16711753881) (lf 16711753881)) (lf 139105067180221)) (node (node (lf 864779649745649816) (lf 1035937878545055816) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 8523341855) (lf 7379481350381815316524) (lf 8523341855) (lf 8523341855)) (node (lf 15504007331) (lf 103365904662576) (lf 15504007331) (lf 15504007331)) (lf 141304224686273))))) (node (node (node (node (node (lf 155653) (lf 9482770506747171700960) (lf 155653) (lf 155653)) (node (lf 1008911880453062808) (lf 963886881576763476) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 12819325103) (lf 7084387488397454164012) (lf 12819325103) (lf 12819325103)) (node (lf 1603345246266892386) (lf 8707746005082144538672) (lf 1603345246266892386) (lf 1603345246266892386))) (node (node (lf 7379454317793297612932) (lf 3440955) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 4094042157) (lf 92369580261406) (lf 4094042157) (lf 4094042157)) (node (lf 98531217821735768159698950) (lf 9372081032898448162936) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9298240007368015970476) (lf 8781587036667273412678) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 2080579607) (lf 3391859) (lf 2080579607) (lf 2080579607)) (node (lf 132504104607919) (lf 123158187999296) (lf 132504104607919) (lf 132504104607919)) (node (lf 131955422757064) (lf 8707745985290935238668) (lf 131955422757064) (lf 131955422757064)) (lf 2056403)) (node (node (lf 12684894365) (lf 1144021517937393688) (lf 12684894365) (lf 12684894365)) (node (lf 137451705696443) (lf 7084360458003596869660) (lf 137451705696443) (lf 137451705696443)) (node (lf 1117015867253129368) (lf 96766955749396) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 1153060609606975724))) (node (node (node (lf 1597603) (lf 3293449) (lf 1597603) (lf 1597603)) (node (lf 15369412777) (lf 1080987068958376032) (lf 15369412777) (lf 15369412777)) (node (lf 96718788228421268288241712) (lf 8855274920576303972398) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 131407143526599) (lf 8781650074967428808752) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1215997190170861574) (lf 3211591) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 130304007577741) (lf 105564391079976) (lf 130304007577741) (lf 130304007577741)) (node (lf 110514274869385) (lf 87970057289736) (lf 110514274869385) (lf 110514274869385)) (node (lf 132507192058031) (lf 122059750096976) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 18143619751945) (lf 3416479) (lf 18143619751945) (lf 18143619751945)) (node (lf 12685090997) (lf 139652204838996) (lf 12685090997) (lf 12685090997)) (node (lf 1531270608053633044) (lf 8707863078881247084556) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 16712114389)) (node (node (lf 10805829783) (lf 878300894658461736) (lf 10805829783) (lf 10805829783)) (node (lf 68723839311917) (lf 9150485866255372320796) (lf 68723839311917) (lf 68723839311917)) (node (lf 69825364451415) (lf 114359142055956) (lf 69825364451415) (lf 69825364451415)) (lf 140204578824415))) (node (node (node (lf 1220741) (lf 3408153) (lf 1220741) (lf 1220741)) (node (lf 11342766243) (lf 1144050657881211000) (lf 11342766243) (lf 11342766243)) (node (lf 141300197728417) (lf 9371900854828492554298) (lf 141300197728417) (lf 141300197728417)) (node (lf 15906726115) (lf 122058407919676) (lf 15906726115) (lf 15906726115))) (node (node (lf 14161207443) (lf 3424599) (lf 14161207443) (lf 14161207443)) (node (lf 61026049777679) (lf 117659287601196) (lf 61026049777679) (lf 61026049777679)) (node (lf 1925315) (lf 129751499767816) (lf 1925315) (lf 1925315)) (node (lf 62129856716849) (lf 2097280) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10805780629) (lf 13087653934) (lf 10805780629) (lf 10805780629)) (node (lf 1564839) (lf 138554572243056) (lf 1564839) (lf 1564839)) (node (lf 14430134471) (lf 7305757407988951777294) (lf 14430134471) (lf 14430134471)) (lf 17249018041)) (node (node (lf 8191210140627843072142) (lf 1144021519413788718) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 139100906021021) (lf 8855211861385427648542) (lf 139100906021021) (lf 139100906021021)) (node (lf 1144037465621446814) (lf 8781442900588476366880) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 70927023743073))) (node (node (node (lf 11208351879) (lf 3457325) (lf 11208351879) (lf 11208351879)) (node (lf 1333096278779019272) (lf 92369446043676) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 1859779) (lf 9298276011418640646208) (lf 1859779) (lf 1859779)) (node (lf 132507057873069) (lf 122058944790596) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 99516339626131) (lf 3424615) (lf 99516339626131) (lf 99516339626131)) (node (lf 35737416622125) (lf 109963242962996) (lf 35737416622125) (lf 35737416622125)) (node (lf 5302181903) (lf 8191075021639542636556) (lf 5302181903) (lf 5302181903)) (lf 141303419117745)) (node (node (lf 14698143891) (lf 878288798956634136) (lf 14698143891) (lf 14698143891)) (node (lf 12416622745) (lf 9371657643955939688476) (lf 12416622745) (lf 12416622745)) (node (lf 14430052505) (lf 8781587005880947834894) (lf 14430052505) (lf 14430052505)) (lf 9372081034554964132026)) (node (node (lf 10625756967207516209176) (lf 963877535526600768) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 9298023808193998979228) (lf 8486457129393218813992) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 141302345490593) (lf 8707800039481580060704) (lf 141302345490593) (lf 141302345490593)) (lf 141304359002305)))) (node (node (node (node (lf 548871) (lf 9482770504547611443392) (lf 548871) (lf 548871)) (node (lf 1368227) (lf 1080980471888609364) (lf 1368227) (lf 1368227)) (node (lf 17114325167) (lf 9150449846254446313516) (lf 17114325167) (lf 17114325167)) (node (lf 15369789637) (lf 8781541988576371720240) (lf 15369789637) (lf 15369789637))) (node (node (lf 24740957888517) (lf 3309885) (lf 24740957888517) (lf 24740957888517)) (node (lf 7315365933) (lf 105563719991326) (lf 7315365933) (lf 7315365933)) (node (lf 1035945575462789314) (lf 7305541231908302716936) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 69826572574823) (lf 129755660517446) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10671562903) (lf 3252619) (lf 10671562903) (lf 10671562903)) (node (lf 132504104607913) (lf 139650862661696) (lf 132504104607913) (lf 132504104607913)) (node (lf 6107603027) (lf 9445624755439914237964) (lf 6107603027) (lf 6107603027)) (lf 8389599349)) (node (node (lf 88521223348365) (lf 1144021518205829148) (lf 88521223348365) (lf 88521223348365)) (node (lf 35738222026781) (lf 8412553052910864777244) (lf 35738222026781) (lf 35738222026781)) (node (lf 8255168603) (lf 8781442893991406600212) (lf 8255168603) (lf 8255168603)) (lf 1153060609204256956))) (node (node (node (lf 1409359877) (lf 3244301) (lf 1409359877) (lf 1409359877)) (node (lf 15369347205) (lf 1035953271707844708) (lf 15369347205) (lf 15369347205)) (node (lf 96718788228420168508112928) (lf 9372080992216517935150) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 130857387704486) (lf 7305793462074738245692) (lf 130857387704486) (lf 130857387704486))) (node (node (lf 9961593105864873598982) (lf 3293515) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 130304812884109) (lf 125355600674856) (lf 130304812884109) (lf 130304812884109)) (node (lf 14027399365) (lf 103363220307976) (lf 14027399365) (lf 14027399365)) (node (lf 140203773452463) (lf 140751448047696) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10330428900450345598996) (lf 3359103) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 134702859460757) (lf 125359358771296) (lf 134702859460757) (lf 134702859460757)) (node (lf 14295916693) (lf 140746884644876) (lf 14295916693) (lf 14295916693)) (lf 16980549813)) (node (node (lf 88521357582479) (lf 1080971124227833896) (lf 88521357582479) (lf 88521357582479)) (node (lf 68723570810909) (lf 9371909845535072895004) (lf 68723570810909) (lf 68723570810909)) (node (lf 105785658228184424664186958) (lf 122055723565076) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 1153061709118554302))) (node (node (node (lf 1006706695) (lf 3440927) (lf 1006706695) (lf 1006706695)) (node (lf 11745419427) (lf 94568200896536) (lf 11745419427) (lf 11745419427)) (node (lf 141300197630113) (lf 9298239979323086733370) (lf 141300197630113) (lf 141300197630113)) (node (lf 1126030764565946594) (lf 108864805060676) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 46730922074131) (lf 3318163) (lf 46730922074131) (lf 46730922074131)) (node (lf 131404458762415) (lf 136350985551916) (lf 131404458762415) (lf 131404458762415)) (node (lf 15906513101) (lf 129751499767816) (lf 15906513101) (lf 15906513101)) (node (lf 70926083956785) (lf 129757271130206) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 101715631349897) (lf 13423370312) (lf 101715631349897) (lf 101715631349897)) (node (lf 4362543157) (lf 139654889193596) (lf 4362543157) (lf 4362543157)) (node (lf 122609976631495) (lf 107761669537806) (lf 122609976631495) (lf 122609976631495)) (lf 8389615707)) (node (node (lf 53328528793629) (lf 1008913530995081268) (lf 53328528793629) (lf 53328528793629)) (node (lf 106115557073053) (lf 7379472340983537303592) (lf 106115557073053) (lf 106115557073053)) (node (lf 53332689952801) (lf 7674728328156437577760) (lf 53332689952801) (lf 53332689952801)) (lf 70926889590881))) (node (node (node (lf 1122313) (lf 3326257) (lf 1122313) (lf 1122313)) (node (lf 97318121824393) (lf 102265050841116) (lf 97318121824393) (lf 97318121824393)) (node (lf 11953868501719538221060) (lf 9298276022413756923988) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 132507057823949) (lf 140750642741316) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 99516071190661) (lf 3195245) (lf 99516071190661) (lf 99516071190661)) (node (lf 62126769446959) (lf 139650057355316) (lf 62126769446959) (lf 62126769446959)) (node (lf 1712209) (lf 9445453618654073847820) (lf 1712209) (lf 1712209)) (lf 1153054011731607728)) (node (node (lf 119857371906194) (lf 878304192119652376) (lf 119857371906194) (lf 119857371906194)) (node (lf 16711688377) (lf 8855193845887406506012) (lf 16711688377) (lf 16711688377)) (node (lf 15101239449) (lf 129751902421006) (lf 15101239449) (lf 15101239449)) (lf 14020102025499227619436)) (node (node (lf 106113677910169) (lf 1116999922857476160) (lf 106113677910169) (lf 106113677910169)) (node (lf 4362592287) (lf 9371900844932887904296) (lf 4362592287) (lf 4362592287)) (node (lf 141302345375905) (lf 129753110380576) (lf 141302345375905) (lf 141302345375905)) (lf 141304358904033)))) (node (node (node (node (lf 1204357) (lf 3252619) (lf 1204357) (lf 1204357)) (node (lf 15369314467) (lf 1008923977362178134) (lf 15369314467) (lf 15369314467)) (node (lf 35738356162593) (lf 9150593961442522431532) (lf 35738356162593) (lf 35738356162593)) (node (lf 16443547845) (lf 8781587024572645507120) (lf 16443547845) (lf 16443547845))) (node (node (lf 1206988891270258692) (lf 3522881) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 59926672416781) (lf 125354929586206) (lf 59926672416781) (lf 59926672416781)) (node (lf 1035945575395639430) (lf 7231763262812585050120) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 110621361578709332567834702) (lf 8707863110767084290118) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 14429642899) (lf 3449251) (lf 14429642899) (lf 14429642899)) (node (lf 1080969475564880044) (lf 136352864600136) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 14295916691) (lf 8781587004781436207116) (lf 14295916691) (lf 14295916691)) (lf 8389566565)) (node (node (lf 846764701413179532) (lf 878307491057238046) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 68723570860085) (lf 7822284264148849655836) (lf 68723570860085) (lf 68723570860085)) (node (lf 1794259) (lf 107762072190996) (lf 1794259) (lf 1794259)) (lf 14093889002893577404478))) (node (node (node (lf 4630683653) (lf 3162383) (lf 4630683653) (lf 4630683653)) (node (lf 1026915284316078212) (lf 1144039662764933220) (lf 1026915284316078212) (lf 1026915284316078212)) (node (lf 106115691323553) (lf 8855301945472603127860) (lf 106115691323553) (lf 106115691323553)) (node (lf 1925227) (lf 108864268189756) (lf 1925227) (lf 1925227))) (node (node (lf 11678113926) (lf 3244369) (lf 11678113926) (lf 11678113926)) (node (lf 4228259887) (lf 138549740404776) (lf 4228259887) (lf 4228259887)) (node (lf 936859236700815496) (lf 107761266884616) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1144046262788341934) (lf 130855843250256) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 88520954929301) (lf 3506559) (lf 88520954929301) (lf 88520954929301)) (node (lf 466983) (lf 139653010145376) (lf 466983) (lf 466983)) (node (lf 16443416725) (lf 81373390077966) (lf 16443416725) (lf 16443416725)) (lf 9298276040562678857908)) (node (node (lf 122608365609119) (lf 963877534184423468) (lf 122608365609119) (lf 122608365609119)) (node (lf 106115557187765) (lf 9371954881531346681884) (lf 106115557187765) (lf 106115557187765)) (node (lf 140202833862871) (lf 140747421515796) (lf 140202833862871) (lf 140202833862871)) (lf 2105473))) (node (node (node (lf 1543626759) (lf 3375401) (lf 1543626759) (lf 1543626759)) (node (lf 15503515783) (lf 123155503644696) (lf 15503515783) (lf 15503515783)) (node (lf 9445602264933595480224) (lf 9372080998813587701818) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 62129722662957) (lf 8781541999571487998020) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 46732801155093) (lf 3514795) (lf 46732801155093) (lf 46732801155093)) (node (lf 855780697969049742) (lf 105564793733166) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 15906480269) (lf 7305550241306580729868) (lf 15906480269) (lf 15906480269)) (node (lf 132507192107217) (lf 140753461313646) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 6789122479188201341064) (lf 15302418532) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 4362543145) (lf 7084324427007554584600) (lf 4362543145) (lf 4362543145)) (node (lf 15101255893) (lf 8781532962685419290638) (lf 15101255893) (lf 15101255893)) (lf 17114833147)) (node (node (lf 35736342732825) (lf 1135014320561684532) (lf 35736342732825) (lf 35736342732825)) (node (lf 139100905971885) (lf 8855220874082240544808) (lf 139100905971885) (lf 139100905971885)) (node (lf 1585337444088922144) (lf 8707745996286051516448) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 70926889394241))) (node (node (node (lf 9740205152082650513412) (lf 3506485) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 101716705222793) (lf 117658213859356) (lf 101716705222793) (lf 101716705222793)) (node (lf 7822338331541218279556) (lf 9298240000213807661152) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 132507057627309) (lf 9445732872617296904260) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 6641530511650192507012) (lf 3342701) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 62126769446953) (lf 123157785346106) (lf 62126769446953) (lf 62126769446953)) (node (lf 1513271053890756686) (lf 96766418878476) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 1007715)) (node (node (lf 1286173) (lf 963877532842246168) (lf 1286173) (lf 1286173)) (node (lf 9150449853405299277976) (lf 7379472334386467536924) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 16711950537) (lf 8781650056275731136526) (lf 16711950537) (lf 16711950537)) (lf 14020102025498824900668)) (node (node (lf 123705863938201) (lf 963880284506996808) (lf 123705863938201) (lf 123705863938201)) (node (lf 8523341883) (lf 9372062974519473537064) (lf 8523341883) (lf 8523341883)) (node (lf 15504023779) (lf 129753110380576) (lf 15504023779) (lf 15504023779)) (lf 141304224751841)))) (node (node (node (node (lf 1335431) (lf 3383707) (lf 1335431) (lf 1335431)) (node (lf 12148121769) (lf 1135024766928781398) (lf 12148121769) (lf 12148121769)) (node (lf 70922862567457) (lf 9372026947921477763116) (lf 70922862567457) (lf 70922862567457)) (node (lf 61029808136231) (lf 130853695766576) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 112161729912964) (lf 3227973) (lf 112161729912964) (lf 112161729912964)) (node (lf 11879686285) (lf 139648580960286) (lf 11879686285) (lf 11879686285)) (node (lf 44535120453641) (lf 81372987424776) (lf 44535120453641) (lf 44535120453641)) (node (lf 132507192090855) (lf 140750776959046) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 7895918115861830975622) (lf 3187075) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1387141674337476628) (lf 126458065109076) (lf 1387141674337476628) (lf 1387141674337476628)) (node (lf 8043744303020015894674) (lf 129751768203276) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 7852564533)) (node (node (lf 52229017165839) (lf 1026927928028200990) (lf 52229017165839) (lf 52229017165839)) (node (lf 35738221977645) (lf 9150449837458353291292) (lf 35738221977645) (lf 35738221977645)) (node (lf 53332690034719) (lf 9445615752638705991700) (lf 53332690034719) (lf 53332690034719)) (lf 141304358985951))) (node (node (node (lf 13221568645) (lf 3293455) (lf 13221568645) (lf 13221568645)) (node (lf 1368103) (lf 1117024662070427760) (lf 1368103) (lf 1368103)) (node (lf 106115557171361) (lf 9298059835337991585850) (lf 106115557171361) (lf 106115557171361)) (node (lf 7449960547) (lf 122058407919676) (lf 7449960547) (lf 7449960547))) (node (node (lf 10134659219) (lf 3490133) (lf 10134659219) (lf 10134659219)) (node (lf 3154436111) (lf 102266124582956) (lf 3154436111) (lf 3154436111)) (node (lf 1679555) (lf 114358336749576) (lf 1679555) (lf 1679555)) (node (lf 62129856946257) (lf 130856782774366) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10805780631) (lf 13087522846) (lf 10805780631) (lf 10805780631)) (node (lf 1396149973103722518) (lf 131956831289446) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 1540282755446358038) (lf 7231916388498450808846) (lf 1540282755446358038) (lf 1540282755446358038)) (lf 206716307144760)) (node (node (lf 14966579343) (lf 1008913530592428078) (lf 14966579343) (lf 14966579343)) (node (lf 103916399665309) (lf 9372026939125384740892) (lf 103916399665309) (lf 103916399665309)) (node (lf 140202699579551) (lf 7674638256163890004000) (lf 140202699579551) (lf 140202699579551)) (lf 70927023841345))) (node (node (node (lf 10134560903) (lf 3162411) (lf 10134560903) (lf 10134560903)) (node (lf 31339370061833) (lf 136349643374616) (lf 31339370061833) (lf 31339370061833)) (node (lf 581699) (lf 9371954901322555981888) (lf 581699) (lf 581699)) (node (lf 13429788193594314407980) (lf 114362363281476) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 83418980840616371656237074) (lf 3506533) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 8781505959783715618958) (lf 125356003328046) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 7449747535) (lf 81373255860236) (lf 7449747535) (lf 7449747535)) (lf 132507191877809)) (node (node (lf 12550643859) (lf 16644595832) (lf 12550643859) (lf 12550643859)) (node (lf 8120639529) (lf 7822284261949826400280) (lf 8120639529) (lf 8120639529)) (node (lf 15101255881) (lf 8781541969884674048014) (lf 15101255881) (lf 15101255881)) (lf 17114816747)) (node (node (lf 10625612834976808796184) (lf 1080971125435793466) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 9298023808194401697964) (lf 9297996775047603634216) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 17248821471) (lf 108862389141536) (lf 17248821471) (lf 17248821471)) (lf 70926084087873))) (node (node (node (lf 110512261243017) (lf 3473719) (lf 110512261243017) (lf 110512261243017)) (node (lf 1342130966160048162) (lf 131951865233436) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 1630279) (lf 9372081023002843512934) (lf 1630279) (lf 1630279)) (node (lf 139104127393965) (lf 8781713136357328388164) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 7822230220957683957892) (lf 3342703) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 106114751783085) (lf 136351925076026) (lf 106114751783085) (lf 106114751783085)) (node (lf 132506252353741) (lf 103363488743436) (lf 132506252353741) (lf 132506252353741)) (lf 2056437)) (node (node (lf 33537050976269) (lf 1035935126880305176) (lf 33537050976269) (lf 33537050976269)) (node (lf 12819341499) (lf 9150359765465805717532) (lf 12819341499) (lf 12819341499)) (node (lf 1117015867253227720) (lf 6936696429023057936404) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 141304224719085)) (node (node (lf 1008894837821505688) (lf 1080973874818842696) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 12953575611) (lf 8855220876281263800364) (lf 12953575611) (lf 12953575611)) (node (lf 8634112179769926238370) (lf 7305793455477668479024) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 141304224555201))))) (node (node (node (node (node (lf 286725) (lf 9482770506747171700928) (lf 286725) (lf 286725)) (node (lf 1335331) (lf 1008922877850550356) (lf 1335331) (lf 1335331)) (node (lf 12819325087) (lf 9297996777246626889772) (lf 12819325087) (lf 12819325087)) (node (lf 1603345245797105732) (lf 8781532981377116962864) (lf 1603345245797105732) (lf 1603345245797105732))) (node (node (lf 900812294652502150) (lf 3506491) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 3288702989) (lf 94568603549726) (lf 3288702989) (lf 3288702989)) (node (lf 127008023060679) (lf 5460866824533992112136) (lf 127008023060679) (lf 127008023060679)) (node (lf 9298226494919463764140) (lf 9445669823322025230406) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 5838675991) (lf 3473779) (lf 5838675991) (lf 5838675991)) (node (lf 106114751766697) (lf 131954281152576) (lf 106114751766697) (lf 106114751766697)) (node (lf 131956429430988) (lf 8781532961585907662860) (lf 131956429430988) (lf 131956429430988)) (lf 1859795)) (node (node (lf 10537312397) (lf 954870333855924252) (lf 10537312397) (lf 10537312397)) (node (lf 1548349) (lf 7084387479601361141788) (lf 1548349) (lf 1548349)) (node (lf 1117015867118911640) (lf 8191147083631627206676) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 1153060609606975676))) (node (node (node (lf 873787397950718084) (lf 3326217) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 15369314437) (lf 1117015865977405536) (lf 15369314437) (lf 15369314437)) (node (lf 96718788228421268288241696) (lf 9297996778346138517550) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 127008828350631) (lf 129754184122416) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1216014782356905990) (lf 3227975) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 12684992653) (lf 109962437656616) (lf 12684992653) (lf 12684992653)) (node (lf 14027399367) (lf 96766150443016) (lf 14027399367) (lf 14027399367)) (node (lf 140203907735727) (lf 1704016) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 31337759285257) (lf 3441021) (lf 31337759285257) (lf 31337759285257)) (node (lf 12416622741) (lf 123159664394326) (lf 12416622741) (lf 12416622741)) (node (lf 1531287650685304852) (lf 9445732841830971326476) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 16712114357)) (node (node (lf 10805829775) (lf 900827139132686376) (lf 10805829775) (lf 10805829775)) (node (lf 68723839311901) (lf 9298059818845317169180) (lf 68723839311901) (lf 68723839311901)) (node (lf 52232909938719) (lf 114359142055956) (lf 52232909938719) (lf 52232909938719)) (lf 140204578824383))) (node (node (node (lf 13221666949) (lf 3490073) (lf 13221666949) (lf 13221666949)) (node (lf 11745435815) (lf 1144052856904466556) (lf 11745435815) (lf 11745435815)) (node (lf 106115288670369) (lf 9150620990736868098106) (lf 106115288670369) (lf 106115288670369)) (node (lf 16846266603) (lf 129754989428796) (lf 16846266603) (lf 16846266603))) (node (node (lf 1728659) (lf 3473751) (lf 1728659) (lf 1728659)) (node (lf 97318524477583) (lf 123156845821996) (lf 97318524477583) (lf 97318524477583)) (node (lf 1925339) (lf 130851011411976) (lf 1925339) (lf 1925339)) (node (lf 70926084186193) (lf 130857722298476) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 101715094446217) (lf 13087703092) (lf 101715094446217) (lf 101715094446217)) (node (lf 1564823) (lf 139654083887216) (lf 1564823) (lf 1564823)) (node (lf 14967038151) (lf 103363622961166) (lf 14967038151) (lf 14967038151)) (lf 140754200461496)) (node (node (lf 1318945) (lf 900827139937992756) (lf 1318945) (lf 1318945)) (node (lf 106115557138605) (lf 9150539910550412492830) (lf 106115557138605) (lf 106115557138605)) (node (lf 1144036915530088606) (lf 103364830920736) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 70927023743041))) (node (node (node (lf 13355835527) (lf 3178801) (lf 13355835527) (lf 13355835527)) (node (lf 10920724719606218145800) (lf 94568469331996) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1613893) (lf 9372062987713613070400) (lf 1613893) (lf 1613893)) (node (lf 139104127639781) (lf 1605700) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 86321931657349) (lf 3457383) (lf 86321931657349) (lf 86321931657349)) (node (lf 62125695688749) (lf 123157382692916) (lf 62125695688749) (lf 62125695688749)) (node (lf 7449862223) (lf 87970325725196) (lf 7449862223) (lf 7449862223)) (lf 1153054011731837136)) (node (node (lf 14698373279) (lf 878296495538143256) (lf 14698373279) (lf 14698373279)) (node (lf 16711622837) (lf 6346436651858344083484) (lf 16711622837) (lf 16711622837)) (node (lf 16711868569) (lf 9445669792535699652622) (lf 16711868569) (lf 16711868569)) (lf 2072701)) (node (node (lf 88521357631641) (lf 1008913531800387648) (lf 88521357631641) (lf 88521357631641)) (node (lf 1564735) (lf 8855392010868080934952) (lf 1564735) (lf 1564735)) (node (lf 17248821457) (lf 9445669802431304302624) (lf 17248821457) (lf 17248821457)) (lf 141304358969585)))) (node (node (node (node (lf 548899) (lf 9482761497348356702400) (lf 548899) (lf 548899)) (node (lf 1859747) (lf 1117009268907638868) (lf 1859747) (lf 1859747)) (node (lf 17114325151) (lf 9298023798844391161900) (lf 17114325151) (lf 17114325151)) (node (lf 134706081079493) (lf 114361021104176) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 147336437276676) (lf 3350935) (lf 147336437276676) (lf 147336437276676)) (node (lf 7315234829) (lf 109961766567966) (lf 7315234829) (lf 7315234829)) (node (lf 963880284776317062) (lf 76974940848136) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 62129856897071) (lf 130855172161606) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 10268893319) (lf 3375481) (lf 10268893319) (lf 10268893319)) (node (lf 864788446912544936) (lf 123158724870216) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 6107619411) (lf 114358605185036) (lf 6107619411) (lf 6107619411)) (lf 8121131109)) (node (node (lf 103914654638229) (lf 878297595452440606) (lf 103914654638229) (lf 103914654638229)) (node (lf 68723839311931) (lf 9150422815860589019164) (lf 68723839311931) (lf 68723839311931)) (node (lf 14967070931) (lf 103364025614356) (lf 14967070931) (lf 14967070931)) (lf 2089087))) (node (node (node (lf 4630585349) (lf 3260685) (lf 4630585349) (lf 4630585349)) (node (lf 15369412741) (lf 1080989267981631588) (lf 15369412741) (lf 15369412741)) (node (lf 106115691421873) (lf 7084387492795500675124) (lf 106115691421873) (lf 106115691421873)) (node (lf 127008761233574) (lf 107764756545596) (lf 127008761233574) (lf 127008761233574))) (node (node (lf 96217938911367) (lf 3342667) (lf 96217938911367) (lf 96217938911367)) (node (lf 1062952877965025420) (lf 126455112319016) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 114912455598217) (lf 7305793433487435923464) (lf 114912455598217) (lf 114912455598217)) (node (lf 1144046262788374758) (lf 122059750096976) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 10330428896601853558792) (lf 3383707) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 16443154581) (lf 131956428636256) (lf 16443154581) (lf 16443154581)) (node (lf 117112149942421) (lf 8781713105571002810380) (lf 117112149942421) (lf 117112149942421)) (lf 16443547861)) (node (node (lf 122606352326807) (lf 1135014319756378152) (lf 122606352326807) (lf 122606352326807)) (node (lf 68723570745373) (lf 8855446047466539712540) (lf 68723570745373) (lf 68723570745373)) (node (lf 105785658228184424664121374) (lf 1212436) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 1153061709118423230))) (node (node (node (lf 1543577607) (lf 3211553) (lf 1543577607) (lf 1543577607)) (node (lf 15503515811) (lf 98966247473176) (lf 15503515811) (lf 15503515811)) (node (lf 7121298999747529801888) (lf 9372026955618059157562) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1941613) (lf 8191246189211708604484) (lf 1941613) (lf 1941613))) (node (node (lf 46731190509587) (lf 3375457) (lf 46731190509587) (lf 46731190509587)) (node (lf 131403519221903) (lf 138550008840236) (lf 131403519221903) (lf 131403519221903)) (node (lf 14027432077) (lf 130851011411976) (lf 14027432077) (lf 14027432077)) (node (lf 13577380161132323242032) (lf 130856782774366) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 10805780617) (lf 14228676692) (lf 10805780617) (lf 10805780617)) (node (lf 3825639465) (lf 6198808653873847435288) (lf 3825639465) (lf 3825639465)) (node (lf 118211661586583) (lf 8191237152325639897102) (lf 118211661586583) (lf 118211661586583)) (lf 8389615675)) (node (node (lf 35736342749209) (lf 1026927929504596020) (lf 35736342749209) (lf 35736342749209)) (node (lf 139101174472877) (lf 8855211866882985787432) (lf 139101174472877) (lf 139101174472877)) (node (lf 70925010329633) (lf 107762877497376) (lf 70925010329633) (lf 70925010329633)) (lf 70926889590849))) (node (node (node (lf 40134926082057) (lf 3375413) (lf 40134926082057) (lf 40134926082057)) (node (lf 12416589993) (lf 105563585773596) (lf 12416589993) (lf 12416589993)) (node (lf 11953940559313576148996) (lf 9372062998708729348180) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 132507057823917) (lf 122058944790596) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 117110136316053) (lf 3244397) (lf 117110136316053) (lf 117110136316053)) (node (lf 35737416605737) (lf 105565599039546) (lf 35737416605737) (lf 35737416605737)) (node (lf 62128917192777) (lf 7231916387398939181068) (lf 62128917192777) (lf 62128917192777)) (lf 1153054011597390000)) (node (node (lf 119859250970780) (lf 878307490654584856) (lf 119859250970780) (lf 119859250970780)) (node (lf 12416524441) (lf 6641602571436743295004) (lf 12416524441) (lf 12416524441)) (node (lf 16711852233) (lf 130851414065166) (lf 16711852233) (lf 16711852233)) (lf 114852675792889672658419772)) (node (node (lf 123705863954585) (lf 1135014321366990912) (lf 123705863954585) (lf 123705863954585)) (node (lf 8523358271) (lf 8855446054063609479208) (lf 8523358271) (lf 8523358271)) (node (lf 1153045214564843680) (lf 130852622024736) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 141304358904001)))) (node (node (node (node (lf 1335429) (lf 3318163) (lf 1335429) (lf 1335429)) (node (lf 12148121763) (lf 1026938375871692886) (lf 12148121763) (lf 12148121763)) (node (lf 70922862583857) (lf 9298167914032467279916) (lf 70922862583857) (lf 70922862583857)) (node (lf 1099008066820260036) (lf 122057602613296) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 112711552966797) (lf 3547567) (lf 112711552966797) (lf 112711552966797)) (node (lf 59927477723149) (lf 131951999451166) (lf 59927477723149) (lf 59927477723149)) (node (lf 1646665) (lf 78074452492296) (lf 1646665) (lf 1646665)) (node (lf 110620845065368920025317422) (lf 8781650087062056714310) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10671546503) (lf 3473785) (lf 10671546503) (lf 10671546503)) (node (lf 1080969475564880040) (lf 138551887888456) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 14698602707) (lf 9445669791436188024844) (lf 14698602707) (lf 14698602707)) (lf 8389566549)) (node (node (lf 1302559) (lf 900827138461597726) (lf 1302559) (lf 1302559)) (node (lf 33539064438813) (lf 8265006121918684200988) (lf 33539064438813) (lf 33539064438813)) (node (lf 2056411) (lf 8191237155624174780436) (lf 2056411) (lf 2056411)) (lf 14093889002893577273406))) (node (node (node (lf 9463472261) (lf 3211535) (lf 9463472261) (lf 9463472261)) (node (lf 1026919682362589316) (lf 1080990367493259366) (lf 1026919682362589316) (lf 1026919682362589316)) (node (lf 141300197744817) (lf 9298023803242437673012) (lf 141300197744817) (lf 141300197744817)) (node (lf 7449976939) (lf 108864268189756) (lf 7449976939) (lf 7449976939))) (node (node (lf 11678236815) (lf 3293521) (lf 11678236815) (lf 11678236815)) (node (lf 3288719375) (lf 139649252048936) (lf 3288719375) (lf 3288719375)) (node (lf 876623) (lf 108860778528776) (lf 876623) (lf 876623)) (node (lf 1144045712696983726) (lf 140751448047696) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 84122774184073) (lf 3539327) (lf 84122774184073) (lf 84122774184073)) (node (lf 466967) (lf 131956697071716) (lf 466967) (lf 466967)) (node (lf 134704470204565) (lf 81373390077966) (lf 134704470204565) (lf 134704470204565)) (lf 2039929)) (node (node (lf 10671546511) (lf 878300895061114926) (lf 10671546511) (lf 10671546511)) (node (lf 106115557187757) (lf 9298185919634883772444) (lf 106115557187757) (lf 106115557187757)) (node (lf 140202833862815) (lf 122055723565076) (lf 140202833862815) (lf 140202833862815)) (lf 70927023841401))) (node (node (node (lf 2617368583) (lf 3408169) (lf 2617368583) (lf 2617368583)) (node (lf 8486285992611741450374) (lf 125354526933016) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 9445602264933327044768) (lf 8855446067257749012544) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 68727060930605) (lf 9445624786226239815748) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 46732801187861) (lf 3375461) (lf 46732801187861) (lf 46732801187861)) (node (lf 1071961176731410598) (lf 109962840309806) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1062963875027648652) (lf 78074720927756) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 132507192107185)) (node (node (lf 10671595667) (lf 15436636262) (lf 10671595667) (lf 10671595667)) (node (lf 4362543129) (lf 8855211858086892765208) (lf 4362543129) (lf 4362543129)) (node (lf 14430150857) (lf 108861181181966) (lf 14430150857) (lf 14430150857)) (lf 16980599019)) (node (node (lf 53328528777241) (lf 1144021519816441908) (lf 53328528777241) (lf 53328528777241)) (node (lf 139100905971869) (lf 7822257249148155150376) (lf 139100905971869) (lf 139100905971869)) (node (lf 12987084341976450596896) (lf 8781532972581023940640) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 70926621089889))) (node (node (node (lf 9740205152083657170950) (lf 3522869) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 828759099802173576) (lf 123155772080156) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 8412634141899923931268) (lf 9298276029010826690656) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 139104127590605) (lf 129755526299716) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 7822122132367603810436) (lf 3211631) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11216124826914795126824) (lf 125356808634426) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 1513271053890756680) (lf 7231970430594467725324) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 1007699)) (node (node (lf 18143888187405) (lf 1008889885857701912) (lf 18143888187405) (lf 18143888187405)) (node (lf 1531963) (lf 7822194192156302082076) (lf 1531963) (lf 1531963)) (node (lf 15101141145) (lf 129751902421006) (lf 15101141145) (lf 15101141145)) (lf 141304224768237)) (node (node (lf 123708011454621) (lf 1008916280780783688) (lf 123708011454621) (lf 123708011454621)) (node (lf 4228243487) (lf 9372080988917983051816) (lf 4228243487) (lf 4228243487)) (node (lf 15772459235) (lf 130852622024736) (lf 15772459235) (lf 15772459235)) (lf 141304224751809)))) (node (node (node (node (lf 1597575) (lf 3178761) (lf 1597575) (lf 1597575)) (node (lf 11611218053) (lf 1144031966183538774) (lf 11611218053) (lf 11611218053)) (node (lf 70922862534705) (lf 9298276000423524368428) (lf 70922862534705) (lf 70922862534705)) (node (lf 1612349146651181094) (lf 140749300564016) (lf 1612349146651181094) (lf 1612349146651181094))) (node (node (lf 112161730035853) (lf 3293509) (lf 112161730035853) (lf 112161730035853)) (node (lf 15906250925) (lf 94569274638376) (lf 15906250925) (lf 15906250925)) (node (lf 44535120437257) (lf 81372987424776) (lf 44535120437257) (lf 44535120437257)) (node (lf 140203907735787) (lf 8781713137456840015942) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1253401) (lf 3219847) (lf 1253401) (lf 1253401)) (node (lf 1387172460931514421) (lf 131955623329876) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 1744981) (lf 130851279847436) (lf 1744981) (lf 1744981)) (lf 7852433461)) (node (node (lf 52228882882575) (lf 1080971123556745246) (lf 52228882882575) (lf 52228882882575)) (node (lf 35738221977629) (lf 9298023790048298139676) (lf 35738221977629) (lf 35738221977629)) (node (lf 69825498701911) (lf 108861583835156) (lf 69825498701911) (lf 69825498701911)) (lf 141304358887647))) (node (node (node (lf 10000375941) (lf 3326223) (lf 10000375941) (lf 10000375941)) (node (lf 3154452519) (lf 1135039060579942512) (lf 3154452519) (lf 3154452519)) (node (lf 141300197728441) (lf 8855392020763685584954) (lf 141300197728441) (lf 141300197728441)) (node (lf 8255299691) (lf 1540156) (lf 8255299691) (lf 8255299691))) (node (node (lf 1220755) (lf 3539285) (lf 1220755) (lf 1220755)) (node (lf 4228243471) (lf 105564659515436) (lf 4228243471) (lf 4228243471)) (node (lf 1794253) (lf 114358336749576) (lf 1794253) (lf 1794253)) (node (lf 62129856946225) (lf 140752387571806) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10268893321) (lf 13087604776) (lf 10268893321) (lf 10268893321)) (node (lf 1564857) (lf 136354877866086) (lf 1564857) (lf 1564857)) (node (lf 1540278906820018198) (lf 96766553096206) (lf 1540278906820018198) (lf 1540278906820018198)) (lf 206716776947768)) (node (node (lf 14966841503) (lf 1026927929101942830) (lf 14966841503) (lf 14966841503)) (node (lf 139100906021045) (lf 9298275991627431346204) (lf 139100906021045) (lf 139100906021045)) (node (lf 1144037465621479638) (lf 96767761055776) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 70927023808625))) (node (node (node (lf 11208302727) (lf 3195179) (lf 11208302727) (lf 11208302727)) (node (lf 10920724719606218145800) (lf 138548666662936) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1614019) (lf 9150666030031676768320) (lf 1614019) (lf 1614019)) (node (lf 13429788191944845590572) (lf 8707800059272789360708) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 83418980840616371656237060) (lf 3539301) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1071961176664227982) (lf 131953073193006) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5436465167) (lf 6493974566855176880140) (lf 5436465167) (lf 5436465167)) (lf 141303419347153)) (node (node (lf 14698127507) (lf 16913031292) (lf 14698127507) (lf 14698127507)) (node (lf 8120639513) (lf 9150593950447406153752) (lf 8120639513) (lf 8120639513)) (node (lf 16711950551) (lf 9445624756539425865742) (lf 16711950551) (lf 16711950551)) (lf 17114816731)) (node (node (lf 10625756950164884652056) (lf 1144021520219095098) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 9298023808194401697948) (lf 8265006128515753967656) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 15101321377) (lf 8781541979780278698016) (lf 15101321377) (lf 15101321377)) (lf 141304359002361))) (node (node (node (lf 756688309476966532) (lf 3506487) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1342130966965370924) (lf 136349911810076) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 56630687899719) (lf 9298276037806919712880) (lf 56630687899719) (lf 56630687899719)) (node (lf 9298240007368016167116) (lf 114362497499206) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 7822230220957885309060) (lf 3457393) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 132503030849709) (lf 138550948364346) (lf 132503030849709) (lf 132503030849709)) (node (lf 132506252353737) (lf 7305793435686459179020) (lf 132506252353737) (lf 132506252353737)) (lf 2007267)) (node (node (lf 1279055281669775380) (lf 1080971123154092056) (lf 1279055281669775380) (lf 1279055281669775380)) (node (lf 138001528627387) (lf 9297933718055750565916) (lf 138001528627387) (lf 138001528627387)) (node (lf 1008923978503880856) (lf 87970862596116) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 141304224719037)) (node (node (lf 8265006124671624773784) (lf 1117002671837872200) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 12953575599) (lf 6862999537914772619308) (lf 12953575599) (lf 12953575599)) (node (lf 1876069) (lf 7674728336952530599984) (lf 1876069) (lf 1876069)) (lf 141303956250849))))) (node (node (node (node (node (lf 155655) (lf 9482770506747171569856) (lf 155655) (lf 155655)) (node (lf 319523) (lf 1026937276360065108) (lf 319523) (lf 319523)) (node (lf 17114325179) (lf 8265006130714777223212) (lf 17114325179) (lf 17114325179)) (node (lf 130307497681093) (lf 108863462883376) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 900812294652502148) (lf 3522875) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 7315267629) (lf 95668115193886) (lf 7315267629) (lf 7315267629)) (node (lf 127007083520135) (lf 5903588682303826657288) (lf 127007083520135) (lf 127007083520135)) (node (lf 9298240007367613317292) (lf 122059079008326) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 5838725143) (lf 3506547) (lf 5838725143) (lf 5838725143)) (node (lf 132503030833321) (lf 136352327729216) (lf 132503030833321) (lf 132503030833321)) (node (lf 131956429430984) (lf 108861046964236) (lf 131956429430984) (lf 131956429430984)) (lf 137455329886418)) (node (node (lf 12684861589) (lf 963877533110681628) (lf 12684861589) (lf 12684861589)) (node (lf 35738222026805) (lf 7379535384781250838556) (lf 35738222026805) (lf 35738222026805)) (node (lf 1794139) (lf 96766955749396) (lf 1794139) (lf 1794139)) (lf 1153060609606910140))) (node (node (node (lf 1089541) (lf 3178765) (lf 1089541) (lf 1089541)) (node (lf 12148121733) (lf 1135030264486920288) (lf 12148121733) (lf 12148121733)) (node (lf 96718788228421268288176160) (lf 8855446057362144362542) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 131407143297191) (lf 130853695766576) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1216014783430647814) (lf 3162443) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 15906349229) (lf 116559507521576) (lf 15906349229) (lf 15906349229)) (node (lf 114912455614601) (lf 96766150443016) (lf 114912455614601) (lf 114912455614601)) (node (lf 131407411994799) (lf 129756331606096) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 31338296188937) (lf 3473789) (lf 31338296188937) (lf 31338296188937)) (node (lf 12685058197) (lf 131955757547606) (lf 12685058197) (lf 12685058197)) (node (lf 1531287650685190164) (lf 129751768203276) (lf 1531287650685190164) (lf 1531287650685190164)) (lf 16980549861)) (node (node (lf 12819112095) (lf 954870334661230632) (lf 12819112095) (lf 12819112095)) (node (lf 33538661785629) (lf 9298113862040845713436) (lf 33538661785629) (lf 33538661785629)) (node (lf 69825364451359) (lf 8707800032884510294036) (lf 69825364451359) (lf 69825364451359)) (lf 140203773386943))) (node (node (node (lf 1613957) (lf 3522841) (lf 1613957) (lf 1613957)) (node (lf 11342766215) (lf 85772107743256) (lf 11342766215) (lf 11342766215)) (node (lf 141300197695665) (lf 9298194943326812946490) (lf 141300197695665) (lf 141300197695665)) (node (lf 16040943843) (lf 130854501072956) (lf 16040943843) (lf 16040943843))) (node (node (lf 1220629) (lf 3490135) (lf 1220629) (lf 1220629)) (node (lf 131403519221927) (lf 125355869110316) (lf 131403519221927) (lf 131403519221927)) (node (lf 128657491853506) (lf 140746616209416) (lf 128657491853506) (lf 128657491853506)) (node (lf 70926084186161) (lf 140753327095916) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 10268876937) (lf 13087752250) (lf 10268876937) (lf 10268876937)) (node (lf 1368215) (lf 138555109113976) (lf 1368215) (lf 1368215)) (node (lf 14967038103) (lf 103363622961166) (lf 14967038103) (lf 14967038103)) (lf 2056315)) (node (node (lf 18144022470681) (lf 954870335466537012) (lf 18144022470681) (lf 18144022470681)) (node (lf 106115557138589) (lf 6420241649148895789096) (lf 106115557138589) (lf 106115557138589)) (node (lf 1843297) (lf 8191201133424225517600) (lf 1843297) (lf 1843297)) (lf 70927023611969))) (node (node (node (lf 13355901063) (lf 3211569) (lf 13355901063) (lf 13355901063)) (node (lf 11879653543) (lf 95667980976156) (lf 11879653543) (lf 11879653543)) (node (lf 55531042054213) (lf 9372081002112122585152) (lf 55531042054213) (lf 55531042054213)) (node (lf 130307900350637) (lf 129755526299716) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 99516339658901) (lf 3506535) (lf 99516339658901) (lf 99516339658901)) (node (lf 35737416622121) (lf 131953475846196) (lf 35737416622121) (lf 35737416622121)) (node (lf 6375989263) (lf 8707583855704349605900) (lf 6375989263) (lf 6375989263)) (lf 1153054011731837104)) (node (node (lf 14698373267) (lf 878297595049787416) (lf 14698373267) (lf 14698373267)) (node (lf 12953526441) (lf 6420223628153316507676) (lf 12953526441) (lf 12953526441)) (node (lf 15101239497) (lf 122055320911886) (lf 15101239497) (lf 15101239497)) (lf 68727732019261)) (node (node (lf 106113677910173) (lf 1026927930309902400) (lf 106113677910173) (lf 106113677910173)) (node (lf 4362592315) (lf 9150539916047970631720) (lf 4362592315) (lf 4362592315)) (node (lf 15101206689) (lf 122056528871456) (lf 15101206689) (lf 15101206689)) (lf 141304358969569)))) (node (node (node (node (lf 9518817198302440767492) (lf 3162371) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 11611218083) (lf 1135023667417153620) (lf 11611218083) (lf 11611218083)) (node (lf 9371810785588751483038) (lf 9371810775139363586092) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 16443613413) (lf 114361021104176) (lf 16443613413) (lf 16443613413))) (node (node (lf 147337511018500) (lf 3375425) (lf 147337511018500) (lf 147337511018500)) (node (lf 33538393350157) (lf 117658348077086) (lf 33538393350157) (lf 33538393350157)) (node (lf 1035937878814244998) (lf 76974940848136) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 69826572574767) (lf 140750776959046) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 14429659287) (lf 3408249) (lf 14429659287) (lf 14429659287)) (node (lf 8855301943827497320616) (lf 126457259802696) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 14430150867) (lf 114358605185036) (lf 14430150867) (lf 14430150867)) (lf 8121131093)) (node (node (lf 103914654638221) (lf 878300893987373086) (lf 103914654638221) (lf 103914654638221)) (node (lf 33539064504365) (lf 9297996768450533867548) (lf 33539064504365) (lf 33539064504365)) (node (lf 16846151899) (lf 103364025614356) (lf 16846151899) (lf 16846151899)) (lf 70927023726687))) (node (node (node (lf 1409392645) (lf 3293453) (lf 1409392645) (lf 1409392645)) (node (lf 810742502202294404) (lf 1117018065000661092) (lf 810742502202294404) (lf 810742502202294404)) (node (lf 106115691421857) (lf 9297996781644673400884) (lf 106115691421857) (lf 106115691421857)) (node (lf 130857387475110) (lf 107764756545596) (lf 130857387475110) (lf 130857387475110))) (node (node (lf 95668115988614) (lf 3178833) (lf 95668115988614) (lf 95668115988614)) (node (lf 1433647) (lf 131952670539816) (lf 1433647) (lf 1433647)) (node (lf 13490495625) (lf 107761266884616) (lf 13490495625) (lf 13490495625)) (node (lf 1080995317913796782) (lf 8707863116264642429008) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 10330428900450345598984) (lf 3408255) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1098981675520925844) (lf 136354475212896) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 16443416773) (lf 7231790287708884205582) (lf 16443416773) (lf 16443416773)) (lf 16443547829)) (node (node (lf 105014166282383) (lf 1144021519011135528) (lf 105014166282383) (lf 105014166282383)) (node (lf 95509714830349899919622172) (lf 9150593952646429409308) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 105785658228184424395685918) (lf 129752305074196) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 1153061708313116862))) (node (node (node (lf 2617319431) (lf 3277089) (lf 2617319431) (lf 2617319431)) (node (lf 11745419399) (lf 105563317338136) (lf 11745419399) (lf 11745419399)) (node (lf 9445602264933595545776) (lf 9298276008120105762874) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 62129722712165) (lf 108864805060676) (lf 62129722712165) (lf 62129722712165))) (node (node (lf 29139004497941) (lf 3440993) (lf 29139004497941) (lf 29139004497941)) (node (lf 131403384938639) (lf 139649520484396) (lf 131403384938639) (lf 131403384938639)) (node (lf 15906480325) (lf 140746616209416) (lf 15906480325) (lf 15906480325)) (node (lf 13577380161132323012656) (lf 140752387571806) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 12416458905) (lf 14362894422) (lf 12416458905) (lf 12416458905)) (node (lf 3825639449) (lf 7084252369413516525592) (lf 3825639449) (lf 3825639449)) (node (lf 122609976533143) (lf 107761669537806) (lf 122609976533143) (lf 122609976533143)) (lf 8523833435)) (node (node (lf 53328528793625) (lf 1080971125033140276) (lf 53328528793625) (lf 53328528793625)) (node (lf 139101174472861) (lf 7822203205952626606120) (lf 139101174472861) (lf 139101174472861)) (node (lf 70925010214945) (lf 8191237162221244547104) (lf 70925010214945) (lf 70925010214945)) (lf 70926889525345))) (node (node (node (lf 9740061028098481635332) (lf 3391797) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 11879653513) (lf 109961632350236) (lf 11879653513) (lf 11879653513)) (node (lf 125908377247941) (lf 9372081013107238862932) (lf 125908377247941) (lf 125908377247941)) (node (lf 139104396091597) (lf 8707863109667572662340) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 117110136348821) (lf 3260781) (lf 117110136348821) (lf 117110136348821)) (node (lf 62125695672361) (lf 109963645616186) (lf 62125695672361) (lf 62125695672361)) (node (lf 1513262256791076936) (lf 96766418878476) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 1007733)) (node (node (lf 119859250954386) (lf 900827138058944536) (lf 119859250954386) (lf 119859250954386)) (node (lf 16711622825) (lf 6862963500321660567580) (lf 16711622825) (lf 16711622825)) (node (lf 14295834777) (lf 140747018862606) (lf 14295834777) (lf 14295834777)) (lf 14020102025499227619388)) (node (node (lf 123708011454623) (lf 1144021520621748288) (lf 123708011454623) (lf 123708011454623)) (node (lf 4228341807) (lf 9298167911833444024360) (lf 4228341807) (lf 4228341807)) (node (lf 6913040483) (lf 140748226822176) (lf 6913040483) (lf 6913040483)) (lf 141304358772929)))) (node (node (node (node (lf 1597573) (lf 3514795) (lf 1597573) (lf 1597573)) (node (lf 15369347235) (lf 1080981571400237142) (lf 15369347235) (lf 15369347235)) (node (lf 35738221944865) (lf 9371954890327439704108) (lf 35738221944865) (lf 35738221944865)) (node (lf 1892455) (lf 1441840) (lf 1892455) (lf 1892455))) (node (node (lf 94568470126724) (lf 3178821) (lf 94568470126724) (lf 94568470126724)) (node (lf 11068532865974057410572) (lf 136350046027806) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 44535120453701) (lf 7231790284410349322248) (lf 44535120453701) (lf 44535120453701)) (node (lf 110621361578709332567638062) (lf 129755660517446) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 14429708439) (lf 3506553) (lf 14429708439) (lf 14429708439)) (node (lf 1080969475564863656) (lf 139651399532616) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 14430134419) (lf 122055186694156) (lf 14430134419) (lf 14430134419)) (lf 8389566517)) (node (node (lf 18144022421519) (lf 954870333990141982) (lf 18144022421519) (lf 18144022421519)) (node (lf 68723570860077) (lf 8412580074508629049372) (lf 68723570860077) (lf 68723570860077)) (node (lf 1826911) (lf 107762072190996) (lf 1826911) (lf 1826911)) (lf 14093889002892771967038))) (node (node (node (lf 10000343173) (lf 3244303) (lf 10000343173) (lf 10000343173)) (node (lf 1026919682631024772) (lf 1135033563021803622) (lf 1026919682631024772) (lf 1026919682631024772)) (node (lf 141300197744801) (lf 8855301948771138011194) (lf 141300197744801) (lf 141300197744801)) (node (lf 8255283307) (lf 8781541995173441486908) (lf 8255283307) (lf 8255283307))) (node (node (lf 95668115988614) (lf 3342673) (lf 95668115988614) (lf 95668115988614)) (node (lf 7449485359) (lf 95669054717996) (lf 7449485359) (lf 7449485359)) (node (lf 876635) (lf 108860778528776) (lf 876635) (lf 876635)) (node (lf 1974385) (lf 1818718) (lf 1974385) (lf 1974385))) (node (node (lf 10268893333) (lf 13087473688) (lf 10268893333) (lf 10268893333)) (node (lf 516135) (lf 136354743648356) (lf 516135) (lf 516135)) (node (lf 1098995421161226388) (lf 87970459942926) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 206716776947828)) (node (node (lf 14966579351) (lf 900827139535339566) (lf 14966579351) (lf 14966579351)) (node (lf 106115557187741) (lf 9150666010240467468316) (lf 106115557187741) (lf 106115557187741)) (node (lf 140202699612375) (lf 129752305074196) (lf 140202699612375) (lf 140202699612375)) (lf 70927023841393))) (node (node (node (lf 4764852231) (lf 3424553) (lf 4764852231) (lf 4764852231)) (node (lf 1384489) (lf 126454038577176) (lf 1384489) (lf 1384489)) (node (lf 9445602263833815416992) (lf 9150593972437638709312) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 68726792429613) (lf 114362363281476) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 83417800140907063963435012) (lf 3391845) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1071953480082833550) (lf 116559910174766) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 5436465223) (lf 78074720927756) (lf 5436465223) (lf 5436465223)) (lf 141303419363537)) (node (node (lf 12550660253) (lf 16107044931) (lf 12550660253) (lf 12550660253)) (node (lf 8120705081) (lf 7084360455804573614104) (lf 8120705081) (lf 8120705081)) (node (lf 16711868629) (lf 108861181181966) (lf 16711868629) (lf 16711868629)) (lf 16980599003)) (node (node (lf 53330676293661) (lf 900827140340645946) (lf 53330676293661) (lf 53330676293661)) (node (lf 139100905906333) (lf 8855274917277769089064) (lf 139100905906333) (lf 139100905906333)) (node (lf 1585337444088807456) (lf 9445615759235775758368) (lf 1585337444088807456) (lf 1585337444088807456)) (lf 70926621089857))) (node (node (node (lf 9740205152083657170948) (lf 3359031) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 3154485283) (lf 125354795368476) (lf 3154485283) (lf 3154485283)) (node (lf 8412670170696942895236) (lf 9372063005305799114848) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 139104127590573) (lf 130855037943876) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 7822230220957885309074) (lf 3285391) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 11216124835161333678124) (lf 126456320278586) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 123709085556937) (lf 7305757406889440149516) (lf 123709085556937) (lf 123709085556937)) (lf 811091)) (node (node (lf 33537319477269) (lf 1008913529116033048) (lf 33537319477269) (lf 33537319477269)) (node (lf 4228358203) (lf 8412490002516081475612) (lf 4228358203) (lf 4228358203)) (node (lf 16711950489) (lf 130851414065166) (lf 16711950489) (lf 16711950489)) (lf 141304224768189)) (node (node (lf 123708011454617) (lf 1026930679290298440) (lf 123708011454617) (lf 123708011454617)) (node (lf 8523341871) (lf 7084333445201925619756) (lf 8523341871) (lf 8523341871)) (node (lf 15772475619) (lf 140748226822176) (lf 15772475619) (lf 15772475619)) (lf 141304224686305)))) (node (node (node (node (lf 1335443) (lf 3211529) (lf 1335443) (lf 1335443)) (node (lf 15369347241) (lf 1026943873429831776) (lf 15369347241) (lf 15369347241)) (node (lf 70922862469153) (lf 9372062976718496792620) (lf 70922862469153) (lf 70922862469153)) (node (lf 1612345298024710182) (lf 122057602613296) (lf 1612345298024710182) (lf 1612345298024710182))) (node (node (lf 918828892453707908) (lf 3342661) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 103915728511117) (lf 95668786282536) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912455614661) (lf 7231844327605877866504) (lf 114912455614661) (lf 114912455614661)) (node (lf 132507192090799) (lf 9445795924111591833670) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 13745439023113) (lf 3375485) (lf 13745439023113) (lf 13745439023113)) (node (lf 11363716799950966136852) (lf 136353669906516) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 46734814781461) (lf 140746884644876) (lf 46734814781461) (lf 46734814781461)) (lf 16980582645)) (node (node (lf 52231030431759) (lf 1116999920575774750) (lf 52231030431759) (lf 52231030431759)) (node (lf 68723839311925) (lf 9371810766343270563868) (lf 68723839311925) (lf 68723839311925)) (node (lf 53332690001951) (lf 108861583835156) (lf 53332690001951) (lf 53332690001951)) (lf 141304358887615))) (node (node (node (lf 1155205) (lf 3227925) (lf 1155205) (lf 1155205)) (node (lf 6912548903) (lf 1144046259834699888) (lf 6912548903) (lf 6912548903)) (node (lf 106115557105825) (lf 9150539925943575281722) (lf 106115557105825) (lf 106115557105825)) (node (lf 909419) (lf 129754989428796) (lf 909419) (lf 909419))) (node (node (lf 14161191059) (lf 3359063) (lf 14161191059) (lf 14161191059)) (node (lf 7449600047) (lf 109962706092076) (lf 7449600047) (lf 7449600047)) (node (lf 1925325) (lf 122054918258696) (lf 1925325) (lf 1925325)) (node (lf 70926084202577) (lf 1933420) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 88520954912905) (lf 13087637548) (lf 88520954912905) (lf 88520954912905)) (node (lf 1515687) (lf 138553901154406) (lf 1515687) (lf 1515687)) (node (lf 1540282755446259734) (lf 96766553096206) (lf 1540282755446259734) (lf 1540282755446259734)) (lf 17249018101)) (node (node (lf 122606218043535) (lf 1035935128356700206) (lf 122606218043535) (lf 122606218043535)) (node (lf 103916399599773) (lf 9372062967922403770396) (lf 103916399599773) (lf 103916399599773)) (node (lf 1008928926708973726) (lf 96767761055776) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 70927023808609))) (node (node (node (lf 13355786375) (lf 3244331) (lf 13355786375) (lf 13355786375)) (node (lf 1333096279248805926) (lf 139648178307096) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 1630403) (lf 9298239982621621616704) (lf 1630403) (lf 1630403)) (node (lf 13429788193594314358828) (lf 8781587035567761784900) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 86321931657363) (lf 3359079) (lf 86321931657363) (lf 86321931657363)) (node (lf 1450033) (lf 102266661453876) (lf 1450033) (lf 1450033)) (node (lf 6375989319) (lf 6936696424625011425292) (lf 6375989319) (lf 6375989319)) (lf 141303419347121)) (node (node (lf 14698373277) (lf 17047249022) (lf 14698373277) (lf 14698373277)) (node (lf 12953526453) (lf 7895918118056491204636) (lf 12953526453) (lf 12953526453)) (node (lf 15101255833) (lf 114358739402766) (lf 15101255833) (lf 15101255833)) (lf 17114816699)) (node (node (lf 10625756967207516225564) (lf 900827140743299136) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 9298023808194401632412) (lf 9150449844055423057960) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 141302345490641) (lf 114359947362336) (lf 141302345490641) (lf 141302345490641)) (lf 141304359002353))) (node (node (node (lf 900803497552822404) (lf 3522871) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1342130966965354530) (lf 138548935098396) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 98530627489893313900199942) (lf 9372063014101892137072) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9298240007368016167084) (lf 114362497499206) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1237015) (lf 3482023) (lf 1237015) (lf 1237015)) (node (lf 106114751783081) (lf 139650460008506) (lf 106114751783081) (lf 106114751783081)) (node (lf 1080987069898653896) (lf 107761535320076) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 2007251)) (node (node (lf 10805813397) (lf 1116999920173121560) (lf 10805813397) (lf 10805813397)) (node (lf 16845873339) (lf 7084333436405832597532) (lf 16845873339) (lf 16845873339)) (node (lf 1117015867253227672) (lf 87970862596116) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 141304224653501)) (node (node (lf 1008911880453079196) (lf 1135017070347386952) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 12953575583) (lf 7084360466799689891884) (lf 12953575583) (lf 12953575583)) (node (lf 59930162520133) (lf 107763951239216) (lf 59930162520133) (lf 59930162520133)) (lf 141303956250817))))))
set_option maxRecDepth 524288 in
private def p34877 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5c2854c4d71d49429e00d8232a14b006c11750a382e2428600c80b0a13f1d640b748eb8cb623ac48e904ea13b137c756505d91d62474458407790124174358407580ee000403a509b868a113241fc90b107d4266017803319f9425e48888ce9187244c4615095848a0b52849c3710691412e3ce904aa123016401a808090a32234428508f898e423632486470e0d422e20b81dea1130c941a450878d4a42161568c08a107047407a5081830241fe2c8816ca053178c814507d8f4e170283dc6fd0e021e2283cc6d720ef1e7435850758e3e1e22839c759070541c62318706a0df00d404c5069830241a2836c369089941ae80d8200a0d3026425e816aa0cf17ac7fa5065899a418e0c08098a0c304fc03f505f834a411a82ec2af08220bda82dc6d720b30ab45645057899a415601f8098a0a701640595051837602c2418c88d1061213e47b884ea09f219c17b504d8f3a16442e0504b8bb61702824c0292075411e02c80b0a08b02f4821c59102d54106014808ea07f13d417c903d90d222d281dc4b520413dce3a18f72a07306a42df5037837616fa81ac4a11e7d40ce0148072a063135c744502f83761702816c6d90d6140ae2a285bca0531e742e050278076020a3bbc7770efa1c1a812c05f0946123a811c7430b05408680c808ea03f14c407a501d8a6202f402280f4a03710dc2248348a0333bdc32d50178e7e1c1a80ac7431019404e40686a5100d21a646588689fa700c47e95011805e05d4046500f835606bc1a4500d847e3b5a805c02f01263bdc32c5009919623c2803c4d1013d40160238476a00713142df469d8d3a131a7b7c4071edd400605e80249fff00ec25784769ffb0dbc13a4ffb8e921edc34787929ff3039c7fbc363065d3fd636b85049fe720142b488089fe301c4419c83312362072456c8ad09713fbe44c88b09fdb00c47f5c08f09de3fa6418888d116d3f9e200844e9f3b023c41580731043242c410492b9f3a24aa7f2c8351fc724744754fe18582389a7efc7231f493f7620087ed08a924b6496892a9fb70d1422a4fd983ea114a7ebcfd1011d3f5641a8899923a22627e9c08d08d63f46418888d113d3f3e452890b106d224e449889512513f360a3807e9f97034c18f4881925a22027e4c40905a53f1e7078e09092e38027e2c2490c593ef61fe8fbc9f87041c284853c9f833e0c18f4fbf8b661eb41a285509203033c480831e9f7b091417f82d29f77053403f4f858e223e127dcc4b10a013ede2a285be9f6b12c413a4fb38e4e19a43c14f8586a23e127d8c40b0d4a091416e4faf8e061e127d6c36f1ecd3eae20586ae9f530d0c19e82749f4f0d9c200830b089d3e961b787449e131c3c778873b117f3e7445f487584be0cec78488529033206443a4fa38ea61ea245cc92311713e4e7c9812c9f430f241af8f9f8e560cba7cec92d12193e461ad8f9090b323fc42c4f9b867e0b4a7ccc6710f0d3e5e4488911922624427cac7270f093e4e42289169f2309947c7c73b1f1b216447f89149f170d7c1974f898ce20ab27c3c35b0e223e1639d831d1f0721bc48748178a12205c45d85249f0307747bfc829123a21327bec72b0f093dee40c88929ef301f425948c5918a239647f88e49eef1c847b8833f0e893dd639283650e892406421812a9037206c48086f890833d54420484390de210a7b9c33f067a1eac380862a9ee317cc316486f924621ba7b7c75f0f5921de40d887706753db644888579226215a46fc92d11bd3dae0368c9c9ed304ac19d8f0910813d9e38f874491fb23fc47e4f658ea61c1a210c88f08413d8e20587af058e0d227b0c14d01053d7e08d8348908b205c4224f5d8ebe1c1a7adc14701053d6646f892d10a53d5e14686390cb53d5649688be85b31d4c3d542d785ae0d0c16c4be1841609523c5c1a703460d223c3c78b0df61e1a5efc7290f11115e12685f90c55114e22b833d08a52f765f08bdd0f7e2f7a62ecc5d18fa1eec63f4f5383523d4605e816a9e9f010404c4f4d8e5a18527a5c7ef1e9310043d64f4786da09d27a2c03f1de93d0e01e80989e83111c21a83489e7f15142464f3d8552134c01f809a9e7723b444dc90b11353ce61b382751e6f0d0c2274eeb80823baa247c45f091d3cd602084d101353cce1b3836d04013cc614d809a9e5f0444777462f849218ba796c2511e5717cc3154f2985ea3c9e414891d10cd3c9605880b3010201fc08b840906da3bba791c4cd08be0194012809902aa02c242dc91b10b5204e047882b1026226c236486186be114240ac81510c13c8632084c69e3f1b842824f1d8b1a1c1a78dc6d30c821a0242ec91d10b93c6615c80a69e2f029c77ccef910b93c562c884c69e2718fc15b827a9e23248c48148a192362282787c6bd0cb13c3631c86589e170cec4368f09925a21da783c26f01013c1602b80a69e07132c369850281cb10343a980e49e0312d413d4eff904e3bf648d88329df704e41a44ef9923a20d277bc8f1119620ba77ac4cd01353bce38a876e91a3234c4684ef18a1214ea072c5b50fc21eb206fc0df01ca0092777c24906913bb6109822500493bae26884749dd30fac0e884289dcf1aac772c2510c613b8e124862a9dc3154408785849dbf17bc3014edd86960e6c18e4edb80ce124a76cc34b070e108a76bc5ef0c393b56107821d0049) (ReplayFast.packedGroup 6 0xb3405950eb80960292874c2932081050609981410691430616680b4a09b012c0534f2580ca02da788c0bd01e93b6631c82b504f9248e2e089218ebe101c1c1491d85723c1248dc01f01e5242e31a82b90d2d09ae13582730691242603280b0920f012c4138efd014d2416053800904f5240e01490c091ff016479248138062204a469c4d72099225626b8f1088d71164235446988b211a2236c45908d9120e22d84828903116c240447f88b611fa446c3e71db1221e44a8886908f2254423483d911a20f225cc91d0971003e48e800e918f234c46348bb91a622ea424c8d31091236647f88d890c723fc43148d79246240a465c9231241232649188d69117232c44548a59216229243dc91b10f5203e48d880e9157246c46446f992121be2454c9070df1229e48286f8897322a425c487d915612e243dc8a709710cee43e833a90f321ec19d481190f20cea007c811001d203e407800e9e0b138c78250e7807611d27ffc45d1ffd3fee1fb8ffaa00b11748024fa78fda3e9a249c45f0925122e22f848a9db7117c76d451b88c2146a239c45d08e53b7638d8edc8923117c248448d88be12322fdc4630bf511c622e847088f3117423c447788ba11da23ac45d08e943963f88fac9dd7117477550e380be04fc01b90e1895201fa86fc34902820c9407950dd9132207a86dc27304d61e2a86cc2c517c1435e162834891f3232c47c50d58c720a3480550d38f1e1a5a85ac13f2169434622290c8a19f010c11950cd80ae116c40f8835114601c403980a5014e11fc08283f5047a4302864c05b2191432e21982cb0629432602e8348a16b42d407a50c1a06601c443ac35910e942d600c807ca13b3d6412f50819e761962824c49700624124278504d80524132412c88d104941367889049916220a40464f11893613c2043ce430b9238e2042c0850022021a74ec051206508e619d86f91e2221e2118c239002a08c2749c063059e02ca740c7270f1135be0da8348875f35bc1d78e81213a39fc740c4d709b21b247494d6f875e35bc74084d7209135be0dd8d6f0bb641326b7d081075e3a746b75081875e135c3648e8a90ff0cec44a887ea0eb202483a880aa0933a9c3638eaa9f37007c07c4e9f92623a1648887369d033a1474086cb1d3d3a1636386c91d093a762708eb29adf35bc74084db1d3935be35e86c91d0533ae22e84c908e5324e2c881bb1f3523de40f8829923a20a21d7c3af1c7923c62ec84fe91df1174023847491d7107c72443af9d1233ac1d784df09c635c21d7d0a9075e05cc82b83af19d623ac74484e302e633540bd81a9208a34ca444c9e513de1efc4f543af99d63a242718d6b21523a2427184e111d633ac6bb88f103520a4426690c109c612d485c865b11de23dc4448d6f08320ebc1ba908091e333ac74484e31aea42d474490a911d633ac27188f109c6335a478c2910bc212d485c865b209223c4465882f012600c46498fb90992352a649d079192542d674484e309c242a44758ceb1aee430425e81a9205142162ca8382a0b706940584f9ba14205aa675d0a911d63a2482d8ceb1f36060482b50598eba1eb27cdd05f09be138476690591992137c7cd8d20a0f3132425585009f370a447cd9048a0b31b5c14882df20b1416e47581b101620064008906920b52fbe5f88bef0f7e2fd282dd0a911d60b7c85a82ad20b60a0c564505b8bc206c48424f279e4e0bda475c8eb21523a2426f905b02e6379c0bc90571a2d416e4758e8909be3b2c854905b1d12137c27088eb1be20b7c83c85e5219141e66f882df20f243262298787082e431475e5079899a141436b8ecca0b73a244758ceb05223a2426f88eb20b641e4465882f0122345a82dc2911d12137c27088eb21523aec16f905aa18f016401b807ca1871e7c16886b0a17f0ffc85f81c2a17b0da484dd09b02a541e614884b511e2196c7cdc7691d9d33ae26f8eca91d742a42ec90c3215223ac26690b51d12138c16f90c919d635ac3c382df08a6105c85e4ceb8dae13fc8638ceb07fa3e6c2264ceba18e1b5c3ce90790d66131432385c107fe33aa864d0c31d12138c69c50c78dae1e74404880b0e3e1e242c785610b79430e85485d9218543163b48b08a18742a485a88eb099a14140dd90858b224212860c5df1fe942ee2668504a10f2c2c58187bf160d421605a86a50b8123ae74484e311d635ac47590b51bd6105c14190a903764212675c44d067e18b2475d0b521523a2427182df052233ac20b9087037642ec85490b50bbe1b5c4758504a17f0d0422648eba16a42a436b879d0bbe3a246759087082e0a4416f84b5097e41e435682af0812094485f844d06d6200c3b288eaa17f2024405871f0f121c043165087882e0a4427182df210e42fc2ef90baa17f42fc7fa90bb88a61e1c85c90baa17f12f42e0879d08a61e1c85ecb0921731da46b75087882e0a44842c2df0bb2413422990870b2242142e05087897a170484380b4a10b421c05b801d0d3a4212675d0b521523a242718d370376411c67585df209933ae650829105be114c3c390b9209233ac20c90bb855a303285cc7691bdd42de42781daa16b3a242708ec09227105c17b48e39226238a435c88d10d542ce0ff81fb06d2113a858c011214942be28787069207240c37c50a9a1523a22856c03d030a02f407d50ab8032)) (q (ReplayFast.packedGroup 6 0x18aa94ec06d1f213d2e3a985b31e954a6e012824b06913db67b68428a5331d543ab84c6a52f0fdc3c952958022006c11b529385a206bc05a5291856e09f2947c49709dd4a3622c849d10254a2e388873aa5131d441bc528783ea0f1c228528580ca02ca941c7490f254a0638a8355073e3f2a93fc05f091a157c03f527d8f760fb4212527b87d6109234ec69d0f55439e26490e6a4f30f547fc527781a604aa93ac3eb24e71f341ab87391f2e1092938c6c9112949be26e84f12486029a936c6410d0549ae3a987aca4d3132c27f509d905620a444d909d08d9499e36a86aea4cb48e444a5263881a1ec28c3c51b230d493e0c0924e9e6300fc7985261840e090413d525f8412081c29a509d80a2207c451807100e612041ac909ca4bb2084841525ba20a403292cc85910e147ee8fd8f508a6b097c29a8602a4af01448b1802d08b2207c45188b100e211fc27781210b9607540468fd3105646fc44d871908d9465e0d8820090ab1314340453591922152015c02b232d14b629a852ca4ab16440c28f50a4a749042775251829e04ec1a4524f835207ea926d11b10393d4e0bf8f52a30f1a1c3408755230d492e7d08230a49306c405852479dfe4502922c44b062d3d3e0c28f4ea48720f445b5241904a22da91fc05122c700a48b1523da0e605c291dc611053a11e48998680a473229445952379fd2023a91ac1b10b8148ce017808ea4630a3467d522f85ea02a4916cefd10c948ae273819b015148a60049206a11f117c84752279dfa02a2912cefd2421488e00c8082a44316440e1521f913211aa90ec6410d613f567ea846ca08b06ec82250f581760d2243ed0f510f9431e0a390c6a437095c1885219a1ae485e0df80b0a42b226423652138b1e16348f7521180ae138c0525083805a11ac038851d2105483e31c84b8a3d714c48f5520da08e1024829520b8382411a904c2b90151481e31c828704f5481631c827aa33f05bc8cf816a91ff017c24788ff0919480e02f845f09523cfa78cc4e91e3148061a88738a3ff0b0478251fd868e0b52203c75f080e1eaa8fdc40502dd47e60dd904685470a8c04d51f780d247d6315848aa3e716542c991eea3e31924323912ea3df181c3068706a3db1a5447c883aa3d7128423951e98a3a479e44d846aa3cb06547a84f0f8c6a3c3a8e9c03b08ba133c87384730c0e44cc8e9912ea3c7054409e8348a3c320a480851df859202ba86bc0b121ae02ca8eecfd1012502e600f80b9046a0c6406b51db859e0b441a451d980b243c28ebc1bf03820d2286bc40921ad475601c80591e0d474e2ca84c6a3a3131c0b787610705473e40f882921dd473610c80248df30de444386f8a397082c1a4516382ea458c8cb51c98a920d228e3c2d101694676267919ca38b011c25e85950b2643e423c4d6f837235ba8e1c525115322ec45451c1a312131a84ec23f213a40328dfc5090a76149445c88c0a37b0114267853108e546ee87c90e6a373006c11a51b790ee214c13251b5829204dc1a451b388be3c828d8c1dd235f213c41c4f5b806e3d6a8d6c03900fd46ae09a8348a35301a41a451a789ce066c05251a5880a0e0a2a0c5410a35468e0528eff011946863208f14a33f1014839519d8c2244e28cdc04b00e146667e8808ca32f048c038519589a60aa401f809ea327462c7825191817a03cc1088024a31f06c4823518d829a43c27e8cfd108d9462e41a8829011d462632291878c861c1a8c2c481055e185c3575183850a18fc8209181906222b28bfc285208145f622e84cf098d45ee2a1851aa2f3095c039501f808a407a867c4cf219d45de2a180bf0a3545d600f8232a19f18444774fcfa19e0cba07ec4811f9e3c1207bc0fd002603da8b9d04111ee40ca8b8c065121202cc162900f088a45be0a78202a2db069405b516b8b261c1a8b4c1a52205459e0218233003e03d28b2c40320e5458e47b808ca273190414e9138a287209c77e9142a2c311d423984c70c0e1834288915f8b1e1c1a8aeceff1e09448e01d9122a2b712bc03f51598ef61c1a482c82f104e205477e8904a2af00240535155899e128c30890e6a2a700ec0a69122a2a3450c41a88290121453e023861108f145368978470a297203440591498ea61ec28a3c4070ebe1ec28a2c60311b2229a8a1c2b51e093c06780904ca28313a4160904ca27f239443c513d816201841a4513b8a6211e289cc6d50d0144262749108a26f00e402c826f226b053403e51338c8a44c6321912f8a5214bc3834efb82963bea2a7c54f023544b62a4811aa25712a404051298e521e1206cc11d0a3a0362893c0090145449601f829b012d448e251805f00fd44863ce85bca23f0d2488ec111022a009288dcefd014902ae0558ef904f544663968536a22f1b1c32f5115803201fa889c559091944462a2848a801b0ad40068835014d003642e8639056a12e4006827a9e2f43742364ed9856a3c5c76c510f893211aa886c14d0109442e864807c9e9f13447a7510980963c62883c44b0401441646b88e0a20705fc7a844838a72120a880c2c9070543fe10580248a5b14b438350fd88961b6418a50fb8a3a03d2788c17f1e2143e630586130e0d40a62c89028a1ef3dec37c50df8086437a87ac8f90d2943ce01d805f09460202878c03904de01f2868c43321a143be014808ca1db) (q (ReplayFast.packedGroup 6 0x3a14492541d92221ce2a0dcf55123d50662f38504a82f2204436520188461c4490054158e161ce2449c717063d10961ab870b071a1d3421288930ed9504e388831ca82322041bc540f84de08caa06c74d06f1502e20587aea8131eeca03c7490f2950161e98786a807100c35852019f2e480288dd11b21dd50064968792a7ff1ce49fec76f27f7232c48753bb89d24eea939c70b24e54fe6205926aa7ef1d443ca51cf8052012c8e78072a7eb0ffc2284f01904e3bf441788151e013db61a98f6d04bd4fce1b2832ea30b138c8c253f1855e0c529f7c73101de3e2a9f6c6df0efe1a0a9f5c92d10a545461429150a1432544012509b86d207c484d5069834a428483453e9894a141a7e6c0371f994f9e1b68348a7cb0f2c22953e3815248b417b53e180720c8c138822ea7bf171c2e053dd85ea0d4c17b53db832a4bfa027c04d009d4f662a4862706914f5e0c28f42a7ab4e6491682f4a7a70ad417a53d1807e0a9404d53cf89861ad2948c63f25214f3635186e8a75b014424d93aca797179c28053ada75a22529e4c2f510ce21a442e88b504f612d4278539380ca22d49c988f9096e1a4a9ddd3bb014d4f1e009816ea78b130c01253c3859a4a129e0c053032e02929dfc1470109493692680709c63340c1448e30a77b14dc2c250a78022429a9ddc83b11f21a5a9dcc01b08ae123a9dbc7c70d2d4ed602f848ea76717cc31453b18bce080a9d7c4dd009613c49d6d24100e54eae24d889524823a7277ac0351de94ea67948090a74f0a1468153a58ace02129d1c0c1034605aa9d0c18f012d4e7e193822ea73b061c822539b84d2082c1175399856a029a9cbc26f062d4e5630786090e0d4e4e45a88af11f222ac2d685ab032a14e405b8493055e185c34c539183d224229c7c4d909e54e36221843f0dd5495e26b925690ab12f442a538b807611da43fc3f110fd4e2611f85ef0c3d06660cc90eaa70f0194311848ea70b136c35d84f2a707138c9b648ef899223ba9c0c4db09e14dfe142808ea6fb18d431e9144a30b015c77e88a1230a029a155c4d3055602729bdc41705f14de62668f30a6ef1764280535f896200d493f935ea6eb05e40495373850e1b2431c84f320bb417432c5371805a127423552c3a0a64834961536f806211aa9b6c8a11dfa015c95e80a50a724b629b5d2611dad4da62528500a6cf014424053658526023a81dc29320754d8e2f28506a6c33c2c940535f899a129c280535d8e0a1bf49ae84c90a6d4d7638286fd0be611d429b535b8b22152c96953598362242281ac45f20694d5e0328f3f88be3cfa93bc77f0cfd149e21c826d062d148e29386f10a450cd61a792768263041c778412982620cd4094506f899a41ba8d4c06723514d562688472a6a70d1c13a535186da054a9a7c9190e754d36758934b892e3a5a0f1c1e31efe40429a4c49d00961374413882b1dfa208405380a500e64c3408183f5047a0d647b45347808211e29a2c04b09ba494e9298070a677129499d53439dc215ea9a0c051093201c2027c04f10ed4cfe270847ea67b007c00a80f89f37010c7cd8236a67715142bd4b57864221bc5ab4b838a1214925abc90f25152d3e5c18b4f01a22d5a618c6cb09e92d5e0678c30969f2d5c5a74b5b88be131a419c04b09ba43ac419930c96af2d5c06a8b5a847317bc11c533980ca12325cbc49d19952e4e5c88b9308ce2e5a99bc36908a14cd6464890ea667127427751b9802246e2998c4db0d8613c2997cf83064146960b791a502d54cb602180f92657007c11a41db8246076a994c38915c14c9e27192bca64b291c53480d314e12e0e5a78b8301a62e4a991c4dd09dd4c860bd808ca63f29bc538846714ed4c765868b1908ce2caa98dc70f0e714c662da9317881a1eba98ad0f926214c4e5738b05070e2be2988c04708f13016025924d00e5300e14682891c892ff65fe8c0d18020e1c6024bfd97fa300c1c98bfe97fb0e341cf8bfc9e2f00b478b930ca61f04340848024a61b12740168070a61700c4047530989ba029a983c4dd1fe3012c7f880a6a60b20a445884f0a33300c48cc5303913611b2980c11300494bfe02580a2a5fb1d24941876f119624ba97dc59d1de14be649688cca5ef137405452f589ba13c2979c4c5097a1b4433e52f18e224802977c81912514bb6440891e9faf00c47eb846aa5d7135c27852e9809601ca973c04301e5204e22c8812a5cb3bf478250f5808643d407a52e3904e023a970c551090a161296fc6d709fd4b7631a84db10f54b6e36484f2a237012c88d8826a05b1e7481645af832a14e42d752d9832a16fa327c64f10f54b5e01a807ea593176c96452d5a59e22c22abc55709194b4e062851aa5a3015c24052cf90524b36146808ea597102416a52c98a8a4482893c287056a0bdc433886510ba3bf48939206a58f133428152c5822a042c03f52c380fe020412291e2a58300d41515019a032024a95fc43f06254af602b847ea073164481c52bb8076128c47f52b98bd2110c10152b79fd213ca95ac02900964134052903300e20fd408182e1047a240a959c82f1076023c00080a4a56318e413f52af80a211fa956cfef08d54aae018808c914f216445342a389a60a8a954c4a901064a9e2b2848ca54b08fc13152a39eea08ba343c70d0e6d19fe33f84bf0d0d4a86351929f84a2) (ReplayFast.packedGroup 6 0x54be19292e692270a444894f5990d2136c95285cb1eb1168e2d1847eaa5b1434882936aaa5718d484042f985f254a625492c2aa4f1aec7134ce78d863b4217cccf305f2339c02c95170952480c2478d230c2e1364a2688b511f2471c69686c32a3318fca8c51c780b212a42478627091a152401c91c7010609c47778d6f211154862dd8806a7d7007c117537b89b64a92844c2d11e4921ae0da81b921110be617c88b52a410be617c84a900b2123c30b920300d634844358d2885f30164254848f0c4e21a4804803924061b2422c8639050e3c3432d8ce51a42548430085ff09b222bc43d85890b16471c40d8083123e095c9bd82f9083e1dba851c1bb21453c361438f0ca54b1af431a88f910d2402414382b70cb61a5c34a82f505ee4f74a0493eb25495496032849d092a53b46658ca3194e1b249c75523892e3422a90cce519e6480c364938f1a41547e2e2855f0b81547620f85cd03bd52fe191822ea6e718d445888f5270a4dcc34b53df818205c29b9c78d27bd3d663648287056e21ac9b982f527ba4e247ac92a4a38f05448f18d6f238d23ee05e818501e9229e05e818725cd21f62c894be90d70adc14386350d7a1164272887d0d2a16242c588f511f63f8c42e886b0cb23c4c9ee82f50c0217fc10388a704c54b2e48492cb2509546615b8694aa2f545c24a95191a1e4b0ca8dce7f093232f2a8cc495093a125c65b8d092587016401a92c2aa2f3a9424a951511ff00e447f5515893a330282ed05d271d544e0bc81deaa23106c0ef550f859202d41ff8312a39b08b48e6550d84623e8418b5175802645d2a85c26d064a08c28bcc04922f2429aa84c1791bbd485e0309216aa0f05e4a7b5505864e0634a80550388be12cc4a55501887e0f8aa7fc4bd098a1a0aa7ec34729f7018c86b54f980ca24240d590d6a08b06940b64e3b82e605e40ba8e3b208a3632a7bcdc502f635f2a7ac2c9035e02baa79c4db09b23aeaa78c6bf1d8553be24b8e88822b1b5408a4547806206fe91b84f0826f01840df8547017604dc08d54ed9e7e3322a75ccbf26ae32d2a74c4e1255d3fbe7f7944ca9cf0c9c7cd8231023a095c03a54e5892a32f424c93571cfd035e091802b000e035aa71c26d298148668ec815100b24862a70c11102164b9a86ec49d008608c411b8257003e4b9c07d811d0a3a01d486e9370a9bf172c2e78ebca9bb125c27854db892e4baaa6cc27100f9535e24a93caa9ab17642e054d3817a061c021832701f545ae2ca916aa71f172c9c754d1846e007c0a192e6a99f12f42628684a99b125479f54cb9fd24dfaa64d2b70119531e2a18706a98b06c405a54c3834a2422a60c323046152fe05e8170a97b0fec83954ada976124a89ed00f227904561668641295a43b43588311062602d408a840d06ce3bbaa5dc117069152e61ed815707c5434e27290d2a96f111418b54b58f1e2d12a59c031092e3fbc97554b1896251eaa57c3270461464602191909db30a1c76c54359f4650d2a14c713285110963e684249e2f127478b52a980be4aa293ac70b24e949fe254927e92171af448552bd89c64af27c1c3511f05508e3899422a82b1f24a0a532180664c8299dc5d926754dd60149374a50f0d7c94354ad859a499a2a7c0670a9d50e61ff9438a8270d44a09539b80724e6aa04c3ed28114b4627192d0a7ef0fcc9fb528b86a24a2a944c3f3251115062c68540a3d701148f55029835240a2840d08108d94fbe1e393eea6ab01049aa534789a24d1a93cc72b24f152ae3908fa4a9532d2458587cd1695529e7f784f09f9f3f3c11854a5a1a2080aa51c05f094e3c1a7f7cfef08d9528608581c2a93f178478f549d87fa0b6aa4dc6bd0d2952663b0864aa9271474a4954978f5a1ac2a4ac17f034e50dc1fd81fca92700dc09f8f109f573eac356540f8072503aa48c45f017a4ee4012548f8be63b8aa46c4a91eb54e7e021939ea917125497a548982824b9aa43c4591fa552162688f30a00f010480350e7895a439aa41c0512619520626b849b26cd51fe0c1837b034e05a2a3ec1a90b22060c0b5547b89961b842815061806e4182a3cc13f21e13c1e01c8f06a8ef1b6ca205475a08e4b2c82944838c2e120c2df5473a3c6020a7ddc0591f7551c69d18348a8df017c870546d915e3bf4458885d056a48a49cc4f1f89963c7aa35c103120551a60708024a89b1364a265089a1fe4222a33c04b234d519640d891f0edd41c623090709e47133404d84a500ca4a1479189090a06123c125840905fa1a8c16a54638092420aa30c1852089517e82e8894a8bb461440e545b80ca40d2a2cc4db0d7613c290dc2af2435515e36d8502a8ab1abc359840d0c92514e2da87aca277011489d4f538b223d4a8a7c4cf229d514644b889f11363bf441288b3014e01cc17484f0a89f2174903544d8b9613ba95ec4992579512e0b6944982e202f40c95447894a51162a2857ca887139c05254418bce141aa1fc6db095a1324281543d80b243b2a1dc059258550e60f59336a2cb0f048b24f83a8263e0c9785437817a05a287fc45f00d243fa237c46f0a6d50d63d78f6f08020f7a354c6a9098d50ce3a6876ea8631c6c18f542f8b3e04c2a16c73101da3fdaa15c2410d1a3b5aa14c3a30cae1db2a13c70d284b0d6c39c542387520c72a10c35d2635507e1ad873c9d0b)))) (q (q (ReplayFast.packedGroup 6 0x162c43d404d9c2e01343648ebe80ef24ac3c9404d809a01dc24e8495006211648e3930d2a2e01942478f3f0c2e2e5c9b2882f104e20a447c88b12076549297cc79525f2174aa92cccd1992136c31a92dd2a5e4e1281dc49500ca12342a48f3f091e332431384d909e6171c2e48ccf20364a1435586a32076202a5cbc495261a2e5aa8bc077093a125424b91c7261a32da794cf2926c9471e02680770062545c9b288291162471ca92952ca4e3136c938552da38e01dc9bdc497093a32da8e3c077092a54b402c848f0c2e0134018951726ca20a4458882f11f2209c22c937b240637c426c84f3238e37d431a92dd2a5f1664349537b809a00c4a8b9365105222c49c7952d00ee480c417849d2a5e4dec766552fa38e54b6a778076aa2f01dc24b849d009a00c46658285011e20a44588e9724063b2c9c78df2a997136c2a35237a46e4baa81dc5430a9201942b087430e7e123c846862721860d2203bc0771c2d1a9e26b909c80ef013475f803126ca20a445893311d821b240189365105222c427a829309e240ec3b285c709b24bac41788691d12019494282af05ee1f4c75b854509261a8c35586a700ee3b0aa27c54509261aac2de53c986be0d229d0c031299613c247fc4a911fd43ee0a390faa6fb173c27a536ba9964baa152c03f05494b2e032848f250a0944965530d80723eea948c009240949f6299832d01f149c631a8694809b01348348d18a4c315bc1015069a0d2004482d52298bd241aa152c2a52741470e03291c2a40f1eb435a51c38a8a06c42ee85c309261aac05b463b8c764df216cc7e305b1052e01c814b29b1445e1fe844ea20b0ff416a404d809a3a9279dc46d1e7619726f2c4191bc9204635e8810a15b007c9734ce98c6a138443d486b918e04c23a5c80108a5150620087ae8a3f01c403982f9823a095c99642b18a560ac2027c769222d013617c9517009e013470b44139de223149b543af8c4e124a026c04d1bd10ac605f8540809b330475f804d05624cc476042b18d9200b431c8287210217fc30088b1116a22cc43488f910423b0426d841280eb08342fd404d9d7e3304364804d24e2513427a85c70b9e3a2475b8ce91d85013603a88b111324dc428e88b510d20ac4026803f0d9238f46d68913055e3c9405e886b21590ac636488b11fc6441431c802d113211b42ff93710e3211641d7804d09721d2c28591c280eb0a944598821005a22c444c846d0bfa4dc428e94e71b5a013636488b11fc64414143802d113211b42ff93710e3222cc410885d024600ac28f80750012013412d920725620ac43a688d6a20b18e4143865aa1ef105c4084f5984ae08d2674c5450b224482648c51d265914362869104991715142494c878a1222a45c148658c6a196a411c7a30ec5204615b828305ed168e07d84b5803e08da065c0cb101d013e0278cf281af239448a404f809e035c674951705f2321c69384590d92136c99888af11623f8c42e88b510d223e444c9371005a11b438c85ff0c6a0a1c15b929110f6196c17b93dd0d2e1d341c6850b21ee49f206bc04f1a4e545c06b802d1a52136c99888b1116a22cc44c886911f220849b8846d0e3217fc209c63511324dc442e8fe30d92116414382b7240e09f4a8c84b90cb64f7417b926100121d341f3850b261a235c090881081af013c69382f92a2e324499888af114222d445884db0d92168c7ac404f99ca0be469386c92a2e322c1578c8f005a48a427884f5096a173c14380d72a86010c3008823009d035e36484f50b9e13c425a802d050e550c3008823009e035c004920710be216c44d886526e2244c28e94d319f5035e36482872a8617f4016930d00e6076412b82f72a66219c102944e809f0a1c364952f0012481c9e4885f10b6096c41f886512260bdc20981d719b6035c18e804f10d9208e143881f10463f8c42e88690cb609f448982f728661d342099411a822247a914c8b111662174410952d008648a4a97c02b19b554b601688b1113211b42fe86c9116a21a4459882110ba0a1c90382f50012081412b802b2a66336a645c2f91a4e545c94280b300921a2464586891a121b2426b952e99171b2422c8c8b09ae537431c8287116222bc43d8fe310ba2284786865b08fe120430085ff0e9654b2a97c02d112a4eb445888af1166096444c88a1104211ac2369367255e00ac38c8ed7170622ec47350318e32339e76f8ed711be23522d1c459056e168a17cc2f91d4905160a2952e85f3545c17c903119cd47f61a291fcaa8718e4786908111d20014aa0c85b240d54fe15b8adcaa7b1c1430a553b90ba4812a9bc0c1004948367c68738a063385c829806b20621b2427888b1115e228445a82af08b2168c7444ce79a32545c673520b8d862562673cce7208d40f681e82f499cf37cc9068e250dd200d46738b11241654dc13882691add54e60c88096aa6f2c4402c807d0aea2cb42e58ecaa417339c02c80352416485c03582b300fa54dc55785750af208ec5968b410b9e0d6c1318f8d0e7948369068e93006a0164a9b82711add54de8f1807c856709c4134834885630ac41598810aa6b061c0b75533846608d419382aca54b231c77845a391f221a442e8fe30c72481ca9984b900124a942d18696aa6718e41438f0d240e0bd49ee8009040e098c240885311be4daaa98c10b0691) (ReplayFast.packedGroup 6 0x42042fe90a720b53fde1468ea51edb1aeca6546b987da3db20d8d0db03621254a3b80ab20be02ac8f380ab03621ae4aa68c19a9863a6235cc6b90c6a02ac164828d0362125486d87b30062179c28382fd06063fdc3d78c190bfa19644798831034a554c04953db896247520d8c0ab21b61ecc0d882cd1d264a4c36d9285298a4bfc25f86af0d6218b49d8c7010f594bfe36d9418836306c476051e982fe56320d8c28d015606c48f3c1a5016906c6018952b0bfa1ae405590db0f66193416481b10f5e306417e82991c7a1e1c3b48c810f1e3ada60cc6b920b61ecc853929506020bfc7ba8c0918361f0460c41b185920b140d8919784da44f286dcea50156436c24a91d5231b127424b94c3196d436e14686c50156436c1669285298a3cec2a384d71d21436e86d86c501563cec7fb8ecca1b71b14a6550cb8ed2561280cc29929c53fde92485dd298a018c1649251227a11148cb41b1a49206c42f094c5242e004400d8063214e0b2411a834905f60d8c1004f3b89b2151a476cccf09323a6a055c0ab092a560c47685e70a0e1b6c1468ec11ad255f466048ed91da3a92723cf75046923b6055849d092a560c660485f85320c3a00ac01b002a01fa372c72f1fed124602f849084ff1c0c3c140ab81560a3413f82df006223b437286890db635a46d68e3d02f6024c2f393e90a0e3a24258909d19811b9647680ab051a09fc86d82df00621b9442f8ed32aae333c13784b12219217e6d6885f0d723b0242fc0311e76217c7234f3b806218d480c8e3c91db02ac146827f21b600c44768ec30062562475248ed9af234d46b08d472b32217e31c90188dcb35e469a8d772b16351a055c299051a436c32680311ad21b940558173012620ac44d846d0bfa217c660889d84de429c8c6485f9e76473c36d8257220d02ae3728d69053210fc14690db0c9a00c442f826f29464e5c18686db055e3a247608ec309c6015c31a952b0bfa503c85382051e0e02acacd955e90bf00c4146843f053235a44768cc08dcb35a414690db05be00c4372885f2a2a3a9242fc299087e09bc18682c70596227442f4f3b8126209c77e8299087e556c8e78abf023a095c883830d2b364f6a476d041104e20ac77e882125fd1b9614c843f05be1934372939728d632f4aab8eb2913b3bec00d90f090bf00e4137955c84ff436c1468d691d8609fc79d817f0062217c02188ed198209bca3c90b50032017402d851d08d622748048f570d6e432c86f485f84fe0b7c018885f1da6555c667813f04de0214ab884b11d69217e42f8f3b8ed238f242fc17f0062562442f8f3b199a51e486893b09e77010c476c0312ab63f5c08e93f090bf010c018958510be23b413791e92169217eac288f310624104660427f806210fc14c818d064e54041ec876506ea010c31c8f3b0bfa08dc00f820501f609fc28e91e710bd56863268c02ab3f0a0401892f5116222bc45988991dfa208423692b50bfa503c655559d82f638f26d2c17b1b494bfe025919b2066047412b81f925fe0c32926c04b24994ec66668eb3027e4ec2acdc4fd0dc956663628d78ab2f0ef40b75595803e005407d5593903e20d495a52a5a54a239aac8c17b1b65563e3b48b42ab1b02f486f509d80624272ac5c6b90c6a4062ac4c6c52afd40663b4817b2031561e19291a8ab0b1ae4432548988065222a95c6b92a554276271909caab7410447b919aaaaf555c8205559853252ba9f8c51d1e21441e21f955aa1b755649f8814d092a02142f490db220d560e137910caab355649f884b12ad15566aac86b71ad20a3401895819d4a55fe26e81beaabb4f84aae5559a7e2112c1379397062a0a046b48ea5055e00c4ab353f19ad24fc4aac86e3197a1b8c36c828d1d6655f69239040aaaf13a4025882710563bf441080a5014e555c03855599ad24fc4aac557b901a20243a1879f2af346a49ecc48d27b2123aabad575040555661469558aaef46a479f5559aab21254ab48ea4aab3112c75285eb198200c4820804b104e20ac77e882100e201cc08e82572ab155d608581feaad31b8cab453f1851a35a49f8803105be51ac24e9571199955ce1cf8ab8aae30b04ab3546b811e20ac41088271dfa1374aa4946b19994fc614693f0aa2b00c4047882b1042209c77e84dd198251ae025904d014a01c415d82bd28d54fc636c844b2a2a00c4047882909ba4fc4660556f89d255b61608905920a023aab5d16b02e155a62f58506aacf13748abc08f105e209c40a8efd22ae4812956d2ad09e1559683989211011558e0a1891aaac30cfc16e555f832a07faaaecefb2215556e14c83168c9f137432792f49fab012c01884dd24de41343298fd4a43f147490f555984020c5497fc195055e4bfaaabc10307ea0b0e16189028d4f00c4353555589be42729f8c04b103e20d4819904d04ae4fc29edc2af27b60802aa9c17303fd554625d8504aa9f05242998584914f0c9c453554d89323332aa5c03108da4dbc648c5fd1921552635d84db037d551e04985fd1fa1518e00c9462aa8b110c0c181fcaa870feca99c3b920e554be24c8e9c8197032c03848db8bde1c6440bc603102e236aa96c059208e06ac949814d2a4b00e4159807ca38f00c42fe91c71b49545e41788f92a31471e0ba80b8a077118c1068024972f173420f81e0809b0134752463d8c7a)) (q (ReplayFast.packedGroup 6 0x1adc91b464f851a22a416f803904de0a6485c8d69102617f48538233040a193c76d8031011e209c4508efd105e205440986011fae01ac31c920505860aec73f84a917964aa47c88c108c9f22a41378299051a42e46b488130062023c41488b1104e1164a26957f2b12137432793230d6e161c2e390c108820c3c1579566a1833b3c901936d1d35403e14c803108ca403caac81732a8d42e614c88a904de0a3405588130bfa429c85c8edb1bc142e6055828d115200e413788130bfa00c4047882f102a0a641198205240a0abc85c957f2b121adc7fb8df6a17302ac69c509d830e3d42800c0312add3f5622083169edb12a48ea4edb89623c1a6fac4b1277d33a6258937691db0b2c1a448a981463302209cf050d1a4b42161c4e300ae4b4499391ff2782469c20941b182f232a20ccc16f018a1c1a09bc5d90a0d028e09b82df00620a344098fd7011e17f430085ff105e209c41588151042028c0cc82c3036240cc038825722e2458c0908d9f115236e486086db059a3a4c8768db5016a0c54008801b00c2070489b42c38062023c417881501564a141578de9240a00248b18dac833304dc0518031051a023c4158821105e20547eb851d102617f40d890330a3e066412b83251d821b6c1668e9321da02d418a806107fe0d220d8c009009202cc1579204833300c40478fd7102618042ff88271056208406381b1033201c409088a91d1106c6018808f105620847eb851d102617f44178815250a0abc948928505920b1422f804300ca43b448480710a3e047419290f521ae52ec0718edb08ae00920ccc031011e20ac4108fd70a3a204c2fe8043018e209c41788150bfe180405582df0332376c028851f064a06c46fa90c1059a3a4c6f891d7016906c6018805100e22284454810529d1066622f8065250a0abc90282052001028e018828d011e20ac41088271dfa04dc16f80a322e206c4161804b2ab6458c0908d9f03324272161cd35247e355a0d8c031011e209c77e8fd70a3a35a4025955b234e458c08e8db50bb2511a0ccc04b09d2066416180a6814700c4146808f105620844138efd105e20547eb851d102617f409b82df018e42e47ea81b10dc623b48c68d69009642748d3851f1d220cb431c82b10f3a423435882af014609f40ca837510f923b6018808f105620844138efd102617fc3008fd7228222840188f6d1aad06c6018808f1faa20ac4108fd70a3a204c2fe81b1105e222c16f90cb11da012c84e851f1c6a3a6c18c8ce891db351c6bc8d5702f2014447683190a3d463674c909d1aed3f5605582df006234e47ea8ddaa17300c4146808f105620847eb851d102617f44138efd105e222c09b9171094a42e42f280430062023c415889b1042209c77e8fd70a3a204c2fe8d690096469c28f918d1d6d42e625281b12172012c8d3851f06323dd499d8ecf19d2390a85cc64d0f0e351c85c8b14a31b151479f857d01ce518a865c6890062023c41588211fae147440985fd036220bc80492471aee351c8658d78a2e302ac6f45137a79208d286dc5fd159254343288acc9edb014445494e9020a01c2674c17911d922a6450845909c233a4a7490db0a162e0c31e88a88d4f129427f420780625564193939f0bfa007c23692e7113e0474412919a826f04dc75241b18532539a09bccc1051a04dc0d882df1eda00c404786a7040e44dc7928e88a26f00c40478829116251340dd8eb69f3b4a1471a42078062023c16f8f6d0d4e02ac9428dda83630a3401881b1221a35a20d8c0ab05be545469c4137851a00c40478829116220ac44d882f102a4a342fe8f6d01560abc0d88207058a0b341648df50c7209eca2680091d9a458c7ce8db904ae04da103c08f10562084417881505be34e431c827d04f6002410391631f3a01c469a82570242556448183771a8d443604788291162209c77e84dd2ab643ac0e79322a01f010c1939559273e007c1068f4d01f504de80781370691436e45091bf29d143060189554a01f0c940a4954a9fef11041874fd5aaae427279dc7b51f05071e26e88b1115e22cc4148efd104243bc87581c723353066220831291db1da420d83b084e71b149be426b8216054a0d8c03109ba3f54483808e83571e3484387c10f8e2cba055c0ab1832125413981b100b253d405781ab04d644320d8c0ab04e64a1460c849503624deca8d956911d909ce0558c19092a3cec16482c5221a09cc89e4f3b81560b2416682c5183212540d88f3b2ad2530c4764f3b892a19348c694e52a362424032848f035618ac1a492510dfa1c04222826d0f623ad42f4874322e2201c1b983d50f1130660559137183133360c181f8983302ac60c82cd1d264a4c94294c5199a1b6c97f84bf0d5e1ac43168701227a1eb413690fc999b02ac60c90c103560b349498e93199a43f41368348999b02ac60c82cd2182531474981b1051a333435b90db062a09b48074ccd9d6a3cec7674c198156479c0558c19058a0b2466691970dc617ac28284bd2ad2112c16491072aca428c8a58579034a0802666cff703623b4a60cc28d1fee02ac16f8eb30062333404786a718313fde7fb91e70155436e222900ea1030d5c39c4ff7851a06c405582c505923fdc8408ec3089617ac28284bd21b65594851914b0e8644f286dc2990a4e44f2840c0ab006218d435b82fd0602) (q (ReplayFast.packedGroup 6 0x1bfc7d751e78f1e2cca8ecc17502f236325e5d1d91796414a7eac2a11fa9475605e80f898330a8436f8c18a39f05c40b5818307053f5636f8fd4a30f172c6da513782e205ac1db83bf062d371e6e38e38a1f70e7c5be50f1a56e023a080c32702013b6e53d8a6d0f8a2a02080c043020138fe025802a992b48840b745a3846245d4acb43bd89d24932133c26d04ce0d22092ce3f02f237aa080c46d08d617f428e85a2819b45d484140cb82023b6c8e78d69019a0b0c04482df024a37a46d680cb02ea330489b8ea509622afc53782a10325049616182df1b5a032c6608125029a42d4744805f21e103366b491cf1db604040664277876e05c2092d1871d4903360928dad1d4a0334a588cc0819b0b0c16f804b019a458c2738de9293e3ada092c2c308b20b7c26e8dad019a33041448e3d024a37a40ba901123323f4c41388291dfa228445890fb25ea325427741259b5a0b7c16184dd019a3304140843f272d03360188459009604941de846b019a03448cd82771fe1473e76d80310d6e1b846b4958102023b6c3708d690d6e473c752803125ea22c445788291dfa02348ea91e59bd2475e0ba8daca3ab00c4414808d02e622642358dad2642034471e843f029a07e452881950952484474451cf9ad23a9426e92f5115e22cc77e8821256a33026f8c5c91be1129e02f84a70919471e9018e96a32f135c947518da536093c1a440cb806211640478fd710564c0c38c808f105620840658826824b00c422c8124a1db0c3c19f90ec83c705d40f140cbaab6012c06592e890d705ec71f4125a3323f4c046882b1042209c38c804b239e466c065c125019509de40f8277001d0ef644c9592824b049492f414181a211aa080c141020235a41de94b110d5461e2f384b10a0d21ae4358ea5226f00c40478829116242d487dcde91d12513486d50f59f4a1612435d4931fad0ef66b481010282031c4358cc10dc2132c018955b2082012c413882b1fae3bf44508821077a43d487d86a71d1143ee2ec8de9234e3ada87ac5e71e3d21ae66080c7028235a47b48ea4877b00c497483590096138c95e936724223c14082823f07ea0ef419d91a710d543b619e82dc877b0d64025904d014a08f41de50dd817a05fc0b750c1997e1724663478b8f1605aa6e3ce490b9e17246e34eb1831a10fc1014df58bba51126b9c1b706912fe61509276901f23b4357430789b635ca080c141058600c40808037101e051c8608eb1096237d403f804900be3a5c27183071be6023c5288abf104e0c1477e8b01039a0292183c5e70a0e1b6c18383011da20b045fc50c1858642d4a378e96a16b00c4047882b113611b441488b1104e228477e8fd72afe325499150019dfa228464a4f018c7e4002407c2c31ae904060a082c30062116416f8d751996556c820804b104e20ac7eb882111364ba423683590e32497c4078f0102020aec15e89029ed34104018910d26910ef608183f51ed1050614481411c79081e273924c82833b6c0a094b10282116476d86e11ad2081c7e9851d29a5081e140803102e6010c10383bca07702f40bf80f28c9f21548c34141828235a43278e3d1d4a061c137903b233217f4aac503b806240ec44b889b1dfa22cca2693231d6e072c90892031d1140ee05e803721f611aa76dc2c31d7d351e839867e877b02f4236846b0bfa147442a867f02de0ef407d4c05828e229a327cd69028200c422c864f1c72372460281731fa64664046882710523bf445088b121c64c8c97a8e35192b104c8074c0584de04fc01b807d294a04fc01b93a52169193e0c3826f006e0a04193939f003e051c0794141828235a475282810c9e3014660464f89ba00c40468827105620a477e882111624bd435b864f1981301626e8031038e4ccc1ecc1cb03aa49320a0c281058600c41ec8e391c8a32ac6e48d4709ba564c4148899011a11b40b985fd192a1adc42a814104ae4794602414188da17f40218edb0466082c0a04c9580621374ac98829011a05cc44c804300964bd4acf88b3003e49720a0c14108660c5a1ecc28100620c9c1ec8d391bc2328c26e959310522264046846d02e617f486e43d9864e0a04161818d2a0a10fc1ec903b21821d6464a8d6121ba19a49ca8317062602fc1339488a18306341938031218217f42368207913e20946608031040e095c97450c18086534281dc2810062332c7588d7521ba13742fe92152b2522a697a86b70c9f4ba490d904c858722a481d93db218222a481d864f006245c4a518e3d02f2024c41788271056205444d846d08d635a474488a11dfa0b0a86cc26f1be9431e0cd9210a077193c45480ab00624304876943d00b243d471c8de102f2024c415883f113611b401c826f23aa4764863811d238e40ec25481510c5243648f18d6f23bd43d645490ed287a43040189171011e552441488b1289a486476650ed9d4a45c486088a90062023c4098fd72a92209c4148efd114222c4a2690db1ad24c8c8078e88a1b7480c75b50d784de432e02f948ca183193cad050b9837a41f2807d2d1264e484478282411dae2314a1742c38c720b0a7b6c4010d613b6e236846b0bfa14748b34bcb858a0b248f148ed858e23b2327cbcb1152193c8ea84b11d492f2e32688a90532193c146826f201e3db4a1e80311026552486d8bcb1d31304625885029797) (ReplayFast.packedGroup 6 0x36143800cab171d6c2635589a7d21a842de52df8bca4b7a7bfcf7f25553c462c881bb2095011602281430a623c42807cefd1142403aac2c4a91f9956062cf8e4281fb015c3ce86b10d5a0abc30b80fc8bc3178485d557f9d264a4c89e516f889245ba938c6bb24e1526e31a84e529354d5e2529356a16b125c85a52378062125c91b557da2264e2aab8cf3d245917ee10686230bf5490627892412335062e0c59124aadf32b4026556d8942433a929c4d70936494aab4cfab05a5559e3568fab20b15596258955f8dba1794934555d89324612a82c0452a09556e26493caa41313a49045559895a140285bd0b71071555e146956ca2b700ec8ad511580264452aaacac9159a1944563555388ce2b02aa6c6a52a97102c3d55549802600640405547a87a0b52a9dd52318ba54d6a919534aa5754ec62e95232a5554ee3de87c50f6e318aa9cc40905b554d63e88c82aa471f5c3e09522aa571ef43da8c5eaa471f346405519881252eaa8ac7b918ad54363da87bf18b154162559504a79712ac9e555058a6233aa8f0d1e11069325e2ca8c96a9db15442bf54eb9052539e01492cca1fb0b3487e515785260ad48ab516188ba00448b054e5a89241faa71c86905ed532e41a88a31162532aa68c01100d23cac23a54cb88264bd2a62c18919253d0e0c88f42a9634fdc495928aa94b51b42785227904e0ad4913549f883e449aa4cc4a50a05524e3698504a9231b0c26d84f2a91b00a4049548980b202da2fcc24d0bf218b29a7c10310fe4d3aa3bc31f02fa2124439546f869e034c190525b8bde496a5ddcbbb176e1efc5d6546ba8d651bc62b87c518ed51be3e187db18c951ae3eb87d50f7a316aa31c043064e08da086c10b021a02c2a23c7b5161151160d58b328bf7190c2fd45578ada155aa21d53b106950f6059840901614fc66f491d71a314f6e2d884c6a21b00e4119836105664324a9b41c78052126c0e3828122194efe0259442a74b12f4a0c5385955e2a8c1758a9ea4cb4994a40538188020fec3b1537d80ca123a9bac6172a314c8e99886c3116206fc42e92d5800a3c4a933c4dd20990aae5e580ca831f063c155523f850a3c02831c03509a6418a916cbcb009948965798ae507262cc2587cb0f0d162c5a7b4c49d1ed1477e01a809aa30f2d047c28ae68057126c015510195c22bb41c98b08915348b448943d9892e032a0e3c4dd0052126c0e388a909de0f6487750a381a62ba280ec2c10c7e0a244824fd385123c027a7d225104d22a601484dd104e20ac4148efd104222c44544e9d893a032a6dbc06520a1363e49888c30a7932c6166864124cd2e762c890a2970b2e741c98b84991312f40b8491b8e2e50ca481caf315ca0e1c58144d594d629a41c38a6c81471384744890300ca028c81a864d0d12135464449039d4a028c68c868912062f2c48d8d8f116220a46584d8f8d764e3c664491b995a00a448d85cb1cd932269ce81bb10fa32247928701220132c69668031195d32b624e82c2992f02f41bf95349913117c2c881bb10fa526426349038942019402294908147028c2708e888147240c75280a309c22f2c64d8bcb191a128435d8bcb202220a4458938f29d5240e03280a3206a240c7528cd90052461c48dd2d52709240e0518ea51a32019435d9011105222c49c790351d6d17de2fb862a814713845e58ea50d76028c4818c89192e32b48088065105222c49c79459299a32c2481cbcb193a2f2c65b86bb1796019464782c32022125441494ed11624e3a051c0a31b2e028c2708e4f01463a9435d84db1a02404441488b109e24e3c24a93571cd9028e7528bcb093a028c68c462f9ade477c1a4451f9e82452a270cde9053f0a7c92f42bf8c5e4ecc22b8232853f363c15f8f4f053d0afe0288d8f09c23a9424d829f1a3200a428f84cf2276183415f8e3d0542240c45888b310522084877807102e6047480e4903a64613c4a268ec30d6e3adc3bf82b123121a0a15fc49b05be0afa28fc49b00523afca2c86bb2a9222cc4698281052a20840b9851f1c790a7e14f8e648c371844267913a8c3314c4a69451f80520c9c02180511d3a01c412b811d06ef246c9cf42bf8c7e0144270802905124dd4417882710562054450882126ce01c430d812112060afc1bb827c853f363c30c851f007a0a7a28fc6191b1e3a9414c8d190932014492b8899064e00b4236846b020217f428e81730a3e23dc95546199b1e18640c291248c33186468c8db7102f0a2471e46198932363c06384e108b62f2c71c8d0f014654247e992ab2332209c38c88a126ce53a430c88169b6f00b424c808f1052495a015c051112a49040154447888e20326c7cde9247e521414d91251e7a3a9423d8bcb26fa326c24d84b31b6e2afc14581891b1d4df691f8f3d1d4a2f2c6608051093600ac41088b328b23afa91fd23f1d494db62c5853aa06f164481b5349916222cc4148899104243bc9b880d1290548fe91f8d189097244442553339166225291fcbcb1bd2330424d923f1b594c8e2e786bf09e94c862e786bf09e54c0e24d923ea5ff1aec015924127014ade24d8e5aa56b126491f528f817a54d2946c4cd27ad497e5e58cc0a4bb0d6c12f4fbb807612bc7dd52218b9e13ca14fc29f2a71486e24b8e98a433548c6875215a5823462435c86b1b5d33360d28ccc9f5f))))) (q (q (q (ReplayFast.packedGroup 6 0x3e3c8924f9d82da07ac0a94f8f86c657225dac435038e50b45da80e101ce50dc0b7943903d6575c26084bd0b2616545e585630aea3e3c7ce931509653e7637185049f1f01947ce8492976b3f3c0c983631f9e10d40a9807b285a0cbc3978725176a071caee82df05f63e3a7e7c363065e1cbc39286fb1f422ed421a81c703ee10cc0f581f10896099c83f87ad174e158c1848b5f17763af25dac1c706c605cc5da93111f9e0cbca0793f10e5e10cc1338ba6a62305cc89252b7841608ca5dac1c7086a125417d8309256e07dc21981eb089605cca16816d286e41fc25e84c520b2141405a91250d6208a414e9311176a343468e8d171a3e346c36294b4976b032c5da8e2ca56f05cc7e7912527e13f3e0b995ca9f3b2eac7a044359f3a071c21a830906060d8caec8ff9065e0c2c16f942d1f9e3e3c43587f9256d3e3e5318a7114ce29f411e925d06b61c3c7c74fcf8ffe3dd27cecfcf0bfa0d8caec832f01c2071c21a83031ff21adca1695bd1c72051c7ce55bd8dc64adaaabc4e90c6a555a7ced12519f632acaea8e2f093a52cc7ce95bc9f9f0d8caec832f038e10d41848ff906163f3c1058f41256d576621a872f2bb2039cae5c0e1038e0d8cae594fba79250dc0f594fb2bad57661858309038e0d8caec95dda81e2e9e8ba8168872f2994535839714fd2e265ba8b89072e2e9a435c86b15fa0e54566486b875a0e6455d41318b5204c221ac4350e5e071c1b1832d2bb221ac0fb95dc90d710d439587250e5e0cb41b181c72bb24494a1690050df6577c21981eb0896099caf09175053a41fc3d695e310d65794732486b90d6349aaf2c0ab1a31578e5dd8ec2abc30d8c0e384350e5e0cb4aef81eb2bb205a2aefd5d92bbb054c5e5826f2a92575c0b455d983e2054c1378f07214e0a6c0c9443586c60cbc0a1843495232ccc59285a9152110d621a95d8abb738b43b48e6697772eec5d887cf0f6e2eca5d8cbbd0faa2ec2aecc1c706c60cbc7fc92b7a87250da5d4d37b17524adc727443586c63d0421a832f01c23fe40e394fb17152e1e5d28b87072e2dcaaebc3ff171557568e2816eaba71174ae8c6690c29573e20093c8a81f50e40f58f410416503a906c7cb1d7909761ad920d04b957361fe82512791572e1ff9436ab9307c4ae1c0e702a551a60a1832e9ea3039c0c94d93851633d264ac7b91c912e362e18b5f16f62e341cb8e42976b05ec6c94b8b992a05a25bbcbb517160e5c5bb4bab849a2eaa64fc0cb1a9d2eae129946897534dec6594b638362327a0e3c3fb06c62ea499b844d17562d8c0b2907312420e0c37d834902c20cbc07590ff1ea2007486480632b86176c0e388030aca16f20e3c6e3224a3a9468c8cc11bd235a40e38e889f1b49743858f8cab8f3a9468c8e8907b23992ad0c6bb1d81472e3488ce69ea33d441b183fb07060d245d4844d17562d8c0b086fb065e03ac87f82670ec21c04490933723960954ad083090db24ecc7e755a18d6218a27c6cf8d0e6d3d461b183fb07060d2437d832f1752113413387610e0241cc8e582fb049e0c0c7e7946908ba12ec784c6830c292eae7848ff8975307ac0f88b63ab8e0fec7a884c12b412d861fd838296bf2d7c5b08ba90b522eca5b0c5a10b3e2eaa5afcb6116be16745b142c580c602c2057c063058a02baae3c36307f60cbc784c6fb0705388603180ae9a470d6c7844cf199e20a3c14a8e2099e333c41488d22ab8b158c2478550a81f0d8c19781530e5e503aae1c3fb239607ac0e18161089a018c5e580250086054aa34c0eb28d156de12395b6ab8305342578084a1c3017c0a690e0a5af053402f84a925ad56fe35282d4ab4312f4ad052d99dfa21ec052858725b1081e0cd8206a34f3bfc8d3518b8062462c8d355bd819633ea7e8c02d1fa24102658c6411d260b346588f71016a1ac4072867ca8db1374a3692daab77066c90453e780b23a4c03f8081287a04349f355b980f60db41808274ab6f090c01255b58e7a29f2ad9c70d0e7156c634787bd07ee1ce44958796ab5f1d6c3d45161a06a12848b080690bee4442ad6c6d324d156ae1bf8762ab53091416d55a78956140aad2c3cf0f0d568e49592f0ab430e0c05e859523a1470622e92132381567e2668ce89e9b521c8cc904910523d344589196ab37164443e909d12455666320917cab2f0ffc22755198b223edaa49c4c909564dda929c05124a5400626594929e9b40044134c01810a020402e91e297ff30045ff83ad074e30d25ffcc01181a0eac5ff4c0187420e941ce8c008e0b1cb429b87051e99212e11e82e104bd1dce12295188ee31dc437787728343041c0d0884b0e71548e1b08348a2930ffc0f781c28857102c8a4442788560cc42134c2d87520e5c616548f8e223f067e092f0985f0e241d1839b185d448ea358c5daa4e3174a918c608923017c251803b224602042ac948f0921564ea269243234d56368d39243271d556601d84a300be020aaa7c1751b1945be2f4916eaa571324aac55278f1a54aaa86c7c12a19246e1c9891a853f071414f551b8e82553a93ec04324f9541e3649526a6f74deca8d45278532149aa37c3852a0d10961f38424921713a448545fb8c1217eaa2bc4cd28ad47ee05e91fa8e3b1c74a374bf98dbe2fe2a0ac35b2829433627190cca72713949c9523b899e48ea05cc0130171) (ReplayFast.packedGroup 6 0x250c174893c833b0d8c21a8095068611345c681c7154a067457e81c715f629840e3833115410fc63a485a107f24be2198c363086a02541a1844d03ee071c57981c7086a0d8c04a8343089e11340e281eb15121c543d981f10c962434487891711be232c46885d70ba6168454d8363086a02541a1844f0f6608ec0e38aff0fda2be436482e90d861dac56886f32b9a187457b419d954a0d8c21a80950686298422787b3033a1c541cc874d166a249448f891111020de4198843506c602541a1844d03d62a5a1bcc3f106f10cc698d833106f106761b18435012a0d0c22681f716620d8c21a8095068611340f58a9914c20fc4559843506c602541a1844d0286071c21a8363012a0d0c22681eb03e20714227823b065e1c2439787b302d205b40098019097a02c404c8b39168e509c644835b121a21dc0ce8b2919a92a6ea1b816902da2a6c00984bd01312a96a168b2114c20d8c21a80950686113c3d9844d03e207ac0e3942d154a2f1461f83f107321d341bc8887286e24a4197870916692a965308363086a02541a1844f0f6611340f581c7285a1c2c5788aa4974f50744924b778b420fe4a034af18f661c2ca12890f11962bc459ac39928652a965e08bd507e20e643a69411286529861b18435012a0d0c22681f1285a29c41b18435012a0d0c22681f103ee2ddc3b28ba7089e1ecc0f581c5038e2a9459a87ed14ea33c453e8737122e23442eb8a7b14c213b42cf8a6f0ac629ca678c765154a1ecc0e28a7d19131cdc84b85d2966b2cd453a4b5f96be165c1b185510286483259aca7d0eca2a9459a4b77974e10d404a81c706c60d0c22681eb089e07c40fb942d14fe1f8c53a8b8716ed2e9e1b18435012a0d0c2268b8d8e4a51a25c3ca710e1e29f259acb87166a29aa04fc09f19122eba5bbca6b170e29f459aca8115af1efc5c64ad594fe2a043da8a7c954f0b845314aa58e1e1c545de464b86b64c6a04fc7cb0f722efa04ad3c907fe573c0e38095097e13140b6817103e23fe47c780130df61bf43978f5115ae45d415495490c9615d42b1907d15b502569e483ff281e573c21a81c7013e12f40b6817103e249e47fc80e70e5e02540c940b79806349c679829119f5025600c80b703e2134c04a8ebf09a613342298aa515aa2a445534ad5900255541488e16954b13342298df91c721b24552880116862cd432b9554954b13342698a911a89027e9e483ff2b9e071ca16809f03e23fe47c786ff0e4a00e45528f5115ae2b542b185c315b72a3c75b4ad580722dda553ce171ad23adc6f48ebf2baa3a92552c435281e027c7c781f11ff21cbca168fff007215d47a88ad515ae39945558aa708ce2a9256bc21b01352b5612b90911cca385c56a82b51ad12b5656d8ad508ce2b5a5bbc57b2a9202040b8805f0b223b8204fc43516ee027c3a5c1f70e95027e9e483ff1a66573c04f8b8794ea29842d08a80834337342e58e56813f06840e393c907fe05b40b4801906c650dc197872f0e4a1bf4a1680c50b2a4c540098fa120fe34cc21a8e43170e571404f8ba7177633c4979862a99e34c7c53e8a7514fe1f2c7394bbb81320ab25c6c737171324ac9fb409f8436027c3428cf0970f0d8c1978725285a15ea0d0d40f038e4f241ff816d06c650dc197872f0e4a1bf43848fa11a66573c21a8563170e1934342821b0342114c0a992f3095218c453b8a671502298c53c823d239506861ff83e5038a07dc5af8a7d14ea29cc5308a7f14c61f2c1ad81a0970f071c9e483ff02d2158c1b19437065e1c940098fa11a66573c21a8b89170e054a5c4c363286e0cbc3978169002601ec04c82ad174d2e1e1ff81f7086e026453a8a7f055a2e325bbd40f038e4f241ff816d02d2006405b8363286e0cbc3978725285a03142ca931500263e8483f8d332b9e10d4358867d22da07dc21b8bbb013239241568b77171239ac2338b870ac62d7c678ccf114c945b622988030aea157c2f2848d1d7e3a247528d691bd23adc02b95072b1934ce9e483ff281e10d40e3836302e645b40fb845310021feca1b816902da41fc1978019097a131439785e5016e19f46a295cb1a6637a2a37c4d30cf945b60b993c907fe071ca1b843522da114c9e483ff281e573c0e38fa128dd34ce0bb8da31a6636bcaea8d829a8b37e46e28e431a8a391471c95d58b9651b2ae5cde702ee36aaa37c17320fe0d8c0a9803902e651bc04c95c9897a05b2a37c363065e1c9440186fd0dfe05cc0b48019016656f4368862b2b8a2a3c721946f1a2d45b60b993c907fe503cae78435038e50b41b1843702860cbc397816902da471483f8013003212f48b68099153657242808563151e390c68b817b1b555726ae58da31b5634ccae48db2ab975754594817b2b95575668b8d1f19fe343454785c90ac64c72ae5ce491c8638e4ae4c5c9056a2b62adec2ad10d637e46c68e4319f23514722802f09ce455aa1ccdf902f6360a594cd3302f6351254dcdf91b0605ec6774a91897a1702547ca9116522a6c2ce8a8e810f021c7244b298b3e1684594540f87fa4f22988c0b105a5093e1fe824f2791483637f832e9f9f07acaeb4b8d8b862d7c9068b8c99131ed45d943af80d20eba5dcce79055634aa5dac7cb17712ec63e48bb0886b10d40e38bb51f9e01ec8928ff901ce1cbc14d8f31281e45d46444fcf976a)) (q (ReplayFast.packedGroup 6 0x1a2c17786550d99071e21a83f3012e1fbc40080950f6603b41d983c9038e312c6278c5305de0d6c325890d122a237c42c88fd04c23094ae68c47047e1a2c31082650d9e126c2ba8c3a84c30bbc11e925c838f10d41f980970fde02543d980ed0792071c44082611906192c48a88590d1e09e4615468f81da02541e487ef19062004640809705de573463d823f24b9098604a83852511071e21a83f3012e200404a84310f6607dc07683c906c6214c486864b18fa0bbc0e3815300d64f2411d8260838f03b404a83c91482025c1b180eb01c2071c13c8c28886b0fcc3f780950f6615ac07683b307920e1421a8c4118de31ac347890d283d10d61f987ef10021ecc2b580ed012a0ecc1c28435187e30f4621870b282a1d249fe443587e6025c3f788010f6615ac0768095070a10d46348c6d0caa1dc448f868f91024a2221ac0950f660e141ad870b174e50ca1f9c8830fde20043d9856b01da02541d983c9070a10d45f38beb17ca2f545f483f30e164bf4345868f17c657345e74883844601e221ac097012a03b41d983c9070a1fbc40087b3086a2f6c5ec8bd70caa1c5439b86f7a7f61dc221ac43517e62fd4387874d1d0a3bca21ad2890ea2220c443891112523bcc5f8870f0e6d025e04a87b303ee15ac0768079078a0f1c1d983c9070a2a24111809727e22dec5ba8b7d16de2d9438786f72849078e6c18cef03c636f204bc095078a01e411683c7012d071e1fe824f253503b604a83b3078e03b407080eb086903b603c8579012a0d8c07681c702a52a6e1778e16885b10043f48454838f08b41118c0108623dd2076cad1012901e603c857100f203b404a83c5078e0ecc1b181c7087e10b40a98bcb04de45d45c5468780722a6a0e3c1c7158e1a1c1428b8c958f02541e383c515ee33bc5948687812a0f145658ac707922b3403c83b3070a1a1a594c1c7163f0a1c68d4af7807e025a343c56b0d0d2b6e3e58ac4958712f41ff84010b8901e65448078886b0d8c1bcd437251e3f3c6b784c1086901e61bc8095078a0f1c1b1807902a62b0468c4079812a10fc57b837900f20a941438cee80f302541bc8079078a0f1c1d98adb163e33fc23b8ac308e12c7e55f9553158d2bde1bc81c7012a0f141e383b31a362b6e04b809d1587004c56d4ac1806a025a542cef51a311bde9fd94328c0b0a3475f452187fe0ff4a44437986f207dc5428079012a0f141e383b307920e141b185210c0a2f0453b460586c602541c283c907660f1403c8a8506f214840e3860516262c7c5a384670cae1bda302c70d06c602541c283c907660f1403c8a8506f2148456082930cae194c57b8b2116862b0c302830b0e760d6c5594ac3a00a37fa560c07906f207dc04a81c7078e1bdc59a931e8a4307dc5658abf158e2b34560870d08ce2f143da87c9159e2b242af8fdd15860c2c2848a9d0a420d6c45c890f0e750de65428095078a0ecc1e4838506f22b2c5638acd0d0f2b143e58b2927f61a1a1bcc079038e0de414686f7a00a399a302c915121e236445c86050dee14821bcca8500f2071c04a83c707924c7498f8af706f207ac5e0c28d166b071c04a8deb02ea0c9c6d74379878e0ecc1c283790cae50dc0b6907f1b5e12f475c81750a0237ac753843f088617241428e1c86f32cdc57a8a930f961c2c3a6837925da2cd2542c09506c62a14544815315a3110c7ba4a89864e0252542c079012a0f145448f7508620aca03cc579012a2a1421f8079078a0f1c04b8ad11ffe12c42548bcb2b8d2b4604a843f06c6054c07083c7085a0ecca7d4a85812a2a14568842f27912b4604a83b3078a0f1c5428363064e054c03d917515a24f22542ca8517812f165668acb16521c4c7424bc180f202541e28363064e4adc03d8152950b02541e485751c2e158c0e383c507660e140f582a5150a3afc1498d18950b2b0c5668abb15962b045628a850e9a1f2c779941b285d01e61b180eb00f2054a5d5c4dd24812e361468e1896bf2b345658acf150a2b143da83f096532b3455d8acb0e1650ca126c0950656038407583b307924f241268aff278a1d8c8388baa95ff13040124af796422ce42338b1495e30ffc8a48bcb08a92b6e25e816e95a30ffc0b44aa59ba205d46cb4a9b84d24ada0e3c09507920f141d983c7299e071c54bc3ff02d9071e0e393c8951300e4853808094c3132c7dc41c7812a0f241e283c707660d8c0e3832714c110d6031843494c3533c7ce457b8f9629f20e3c095078a071c01c92b6886b0d0c21a45138976130c3424435a53602ca0e3c221012a0f241e2867f06860d8c1858435038e1cc4076826902a615bc867857b033a144c29b41c784d2071a2bdc57b0cfd071e04a83c9078a19fc1a1824706160d8c21a8249038e07ac2218a61229e158c24984b309961a1426184c50c8a400c34e8ada94c302541e483c50cfe0d0c0e381eb06160f1c1b18435076657242bdc6850a0219049c64547893a151a21ac1f7100211520e3c09506c60c9c0a9419d897656da04ac1c7086a0d8c04a8343089a07dc0f581f1033a09147108a610286088c134821b0442025c544832f0e4a1bfca168249048e113c0b6907f238a57142bd849309664e943f68b5f1d6d2a260b6907f299e56f2530c09506c610d41a18a61089906761b18435012a0d0c226819d14c3050c7d0433192b2) (q (ReplayFast.packedGroup 6 0xde2480c711120122fe3e588be90ff040c43f4d4586be0f142274d338f921944a108915121e236446586030de61daa678c133012933b6128834899631ab412886b09913133c30886809907133c23945f98bf218b4231802499030fa411e8353236d31fe88482b909d247b263ec293056a455c31c8005000209ec77c939898f7303c6e84c73a0a60914a3a4c0f829a179c2588085181e3ccc63b8c732192456c258814d010a303c63984b1029a179c88a850718e2303c10081fb010a3ccc18590c920c2060c8e7844f0e061bec3ff93bc981f12c40a68085181e00e49624c79807633aa63bc03921c1303e0d382b29817302c6074c738bce31c41a18345040248a42008c7318ee1bfc28790f498ef17042a84c738afa3f7c2c14c71897a1402637c0cb0dc21254a204c6d848a2e2a635c03126c931a61028f589037162440d4c5b864e56546154c5589ba43c2629cc7118e61f3462a4c518952188c9da4c4f8d42201a626c4d90b92312e9b28fe925b5312605080ca988f0b949834c4598ee31e43e68c5a98870d0419e81c298830d8cae1491b8f96246a60fc36d06de160a60ec6650cea131a605cc1d181a1ed46054c1d8f821eec60e4c0f9842303c3e68c1e987f484cacc4c3d8b264e52611cc230d0530ee37d861498570a9ca314c2986a2523a612c7750ef641c2611c7790f0241c2600c6c909ba52925fac2410d223b5a378c10f2b891bbe5fa890d0e721bbc3788d8f0f252fd64968f550f261bd429e4bf387d249ca5f8c4c908e12fbe2fd91770e0d2fae2ec8f1e97d3173c6e246f78c6a137414682c1120a001400086f724092efe1498f0f11d223cc77e88311e3200049b24bb380961374016849d28a12ebe3f487aa973f145c2494b9b8956433a5cacbaf17362e7c3df8b94975f2ecc5df87c7175d2ece3e087d917652f9e53d82f114d92f5e0188bd697cb132c78d42db867a0b6a5f1c0690c4e123a5eec4af25852f6e9988ce729012f66a8b937e97af46149714bd580be12a47834bcf8dc2132c78f82cd250a32c25e2c05128ba01ca5e0c28525aa4dfa5dec7790e0d2ee62ac8492976f1b4483b4bb581660184188950f04cd2ec65318a7b05e629b21f8c3eb1e162df20e7c1cf0f720fc218fc3ab01aa0c7a45fc35d0e164ffa0e4c357039249ea0e9c1d324e504c63878131117e1ce25d5c36b0e892e9e2009058971b102488f4b8b881254c25bec717073e0c72421c71d10860cd25bdc58f0b792dd61ea8f7c825f041409749338b520fe40989407118e24ca5b7c7e30792113a494c72527e5046608c930090834c3c04a4525860a4f92096c1050a12034c29e88410259091e1238ed4863f1c5418f8873103222ec49485250dea1dba5afc49926cd2cd624a80ca965303a40a94afd8c6a13a44564af1a30a209a09bc4b1026d2b6e258945695a33bfc9df4ac78f3a41d2560c5db20552a9e2b6856710191a3e025868e9513549ca9d8c6694cf07bc0584907920e4102492cbdd17de1eec3e687d318ed247e252937c910700a4441808e91fb410477b8f0e91ef13349e84887857213a49ea488391ee54ba431cf0d1fca4e62429c95f0ee31f044ad46f79df24c22367c26f2b811b36157868f9dfa4c22329c4dd22ad192e01481be8b6f2ba41c38afc8a4316ec20681170f5a1c0c2a843f5893a00b402584dd0ca613c49378bab275e22bc11e83591dfa212c052885306f30fd4081887684bb18348e040ed80963c5a075c5b720b1025612e8095078e0ecc1b1807902a603ac0708378812f2cbc59887b5166501e604a82a5012a07ac04b80ed00f20f241e283b3078e10fc21784430a42192c3478cef02d205b40628595050e4e5468d468f850a05a40b680c5051a16549ca8e188c972b3456d8aca8a4307147148d1f20fe05b482c828516bd09963e5873c84bb053404a83c707920c9c03c852104ba0e141d980ed04ca088c2b787b327e229c45318a7f170e29f4535943327f6192a290c0790a4208b411180808c430a1c1468cec8a43025412e8431078e0ecc00c80591715099604a83c5078e2b0212ec095078e0f1457b825d064e4fc212ec363012a220c1e383b304ba15bc13295491f9e05a221aca67154e29921f9c46108ba14da14bc297175e2ec45d64297852e2ef43e78bb684bb02541e283c71582097214bc7d5176909761b1809500f208b4441809701da0f1c12e83fd03c611546008495095e2ee453e8a750faa29ea12ec095110601ac04b80ed078a0f1c1e4825c84cb2f2c290845484bb299c5318a7f170e29f453a8a6505c208f43e5825c84c3078c7ee86b50dcd09363b19070812f220c04b81f7012a0f1c1d983631512054c2ba824c84a71ed455a424d849a1644aa4816e849b2bc4aa48168838f24340e341e387fa0c0c22a41c786b61cea04bc097012a1ecc1c283f3086a071c38a824d2866249448f89271222220443181e30fde20040768095070a094c9448c7e84a71ecca1241e385de19541938097012a11040fb85c7070a104408e82970112078a126c435038e1c541f980970fde200404a843108821ecc0fb85c701da0f1c1d9838508220d8c08e82612b9a4f2411d8253049a054c035826504ba078c62491950caa3862132c2ef05c2308a130c71504c2314462694250caa1bda130c7150e923bcc4928927122223f4a128c451892) (ReplayFast.packedGroup 6 0xc741f88569133626749fe8573132a14824cecec30fa25054261845f0aba4c64a2987470aee15cc4ce8f77132a1aba4cec689133a27ec4d289f113ee27cc35087150a12496c4fc499d936e119c4de89a912f2267450a49b79372269c4b88a03133b0b9c03681051901266ea0a94ab0ae61484a2986fb1f4914865008a3308ce28421f8cec30fa65054231845f236e26ec29083e914260fc4a558f751f4a3f1450f89cb0e4628841a58a050482119c4fa857912ee04149b043f19d86144caa7431d9c3a3b0c3e9831d2a9e26ec4cc83f10a27144c50f8995ab6e4a8a289c5fd0046108600b8e4687e30fa476187d3282a118c22f94ab1eea3e947e28a1f13961c8c510834b140a090423389f50af226744bb431d9c3a1044a0a846308be10842b995bd05020e8c95185130ad20c747ba8fc50aee266c32b8e4507b60fc4233934d142217647b743f1936e26544fc89c512de09041a5810307e1266e50389bd133628ac4e6897907d209041a5899da502040c785431d884256f41408e1d2546144c1d185730822505425d8017003a117c2bb8f750ad2020c4ce86571c8a0f6c18e846726f628449bb8f6e863b0e8c4d289b7138a0d4c18e499d940e266c4bc89cd039a210a210ce1d1d861f44231846127fa27044ce856907d2282cae28a2d29561c844d585771eba0d4c11e82e712fa276c0e6838d1f3a1082ae2cec30fa2505423395c38ae627eaadece1d0ae6252c2b49415127e253423389532b6f19b4a9d49979336119c4cb437986aa118c22f8f9d06f208f44aa8fc5127956661df8920a8a71034a29555588ce287aa47ca2d08ce282a70ed48f1d85271e70e89c7019e25c24f7d1b713de27b43dc89e4aaa71c7ca28554faa9e28f43ed8a26aa9f1f443e98a22aa931caca284889aa922222522c4c1004205bca87816a948329043e687c1148954ee231845d2a75506e0118017283608daaa4d54914521f0451255498fb21f1c521553b8e4218529d3c71f0ea61e0a310c621274e380a98ac023002e1c9c98a486187922182a9bc4c31edb0ff47b6551f830a061c22893f507f65122a8bc30908a5210e0818842aa1f16d47b755038796130401083b502dd51a625d95510ae6140a718c46308be51a26c9ce31051a364aa7dc46308ba008c00b8615065208ba976d13525d9299e00e8a66a9bb1ca429b4ee588c6117c3518ee4a94b08fc7c851b7a36e29143e38a26a36f1f4c3dd8a289483290c3dd8a409a7746dc16082b71a754a8ea5592a2a91f1f344ad548183de05aaa3ad5ab272951a635086289e6f0cfc79b545d88c6117c5158fc513513eae261846308be3eaaa28c75320e12df61a58b7ca867130c84b836703c61ad2a13cdfb050a33f2a0fc4b30aea01f2951c023002e4a8aa0ec57900f9506ea55822ea82b117473254119cae173c6e65381898613041b5938108a14fee9fd8958947728ec5128a270f92288a51dca3b147a1f545204a3b8f9e1f2c51d540f93ea27fc3e789faa7ff050c07c53fda7fa1f143e88a44a7fb28fc3dd8a3ca7f7256c3e4895ca7e7095c9cf53d5850a00c415a9192a78b138c63e53bd86ce212a9d2c023002e007401090a0a71b1304a8f531f8d8606fa209cefd1142104a98ec05723153fc60148ff08c630924318468b92aa1a2c4af53158e5608d2987c4bb002e026c04c82a327c94c162588080a60321fc48c52fd929225741cf8944a5f71b0ca6e52f9892e138c018846b1fae4ab444b82e525c93d3624b84e31e9a4aaa611c4c309760a8461152f788ba117c976cba92a054b8e3618ed2a5ab0a4c962ceff20814b0e393861484bb133c12e4227842a089c0124f93820a0d747c987389fb70d047ed528f915e3bf487dc2c125ed2e3ea368cee970b2e141c3839f171d2db65b690fb16e14a263cc8762a34b484c8d2527b8042467a845c4df00ae066c05291af2115409e26586dd204d0dde0218327054e06341bb525980be12a48d652418f4a4872909c0c5272948360d193dea04f17ac2824c3d80723302332c0170cca19d4263875718793f7e8138fdf02f205dc66c51ed8bce37a28e5c011238b150c24651c18b1e4e528dbce05056a354a64fcc9f1a7d469e5648a9d05d22ada7d5c3430c5a3eaa61fcc3f099e11d222bc4571e5608d28bbc3430f3e18aa794c6bd0526221c15c80011e5145b68d39010a2af19c43f8878698db0db463643398b3a24b47aa940706724bea8a4c70b223f1d243b750f587fe079c22650f181a6224a84bc36706163f72848c7b50e923bca83bc6570e26509c48a890f11b2232c30186f328514186179825f066e10a2817c4110d6e0bcc9c25027a9ee3382801c7590f113f961428d829fbf3f7caa78cf89fbf53dc66f4fcf80b654da7e0c591205d043e1b483fd17160d2408785c49f730ffc1fe80b49f3b040c1f5887690970ff417f8454863b1c5c18e925910953e5e1e38f8a9f1f1fd45d54335820a0cd27a8c7f71f313a0633b8e809e3717a47ba4f1786ce0c142274f0783e241b277cc367060a113277bc35f078a11325abc12316ad3a161ab84291f2e56ca739c4af204d2216982809090931c443df8fc082fb50340be8849110938868d484928a7f1c8c5d5433b8676231c29f469dab161a72480c34f1201224e1a788929c3b035406889689b1f16c45d34baf975e1bec5d543798482)))) (q (q (ReplayFast.packedGroup 6 0x1c7c7c74873895a31e2425c7ef1b1d0b6620082d881eb1d9407a463d8052433229fc6bb26e503f627180fc88df011c91d4421895e474a1f8c4d720910d36326956e866b1adca9a431d89b64c82051c1c501450986272863c84ab486c759424d8e5a11ba0f1c46308be3f120e3c95d01eb3b0c07a81c70046005c00e802112b61f2c85041c7838e15d418e895f0472078c21081c7212e13f422e8017003a117c7bc41c7838e078e76180f527f5071e07a823908420c74a0a84c308c6117c0e383670616425c7e2884b08aa290c51c89c307fe0fec19a870b048226844ee81e30a421cc44ea8351269e09320f1c30b06ce183c13041c781ea08e42108979127a252c7188401282a008c00e834d06d2157c0f18fdd04aa0b7c1a4810b12b61c2c2b5897107e23d540e343f19f2212644a7893b1f8625321a6ce3112b61c2c1ad834d047a0fc47ee845306be24dc94e873b05c2243c4378385128a24fc44983cb019e24e21f8c2df253a24da1a6c70b069a0b7c1818967137e08fc94e434d9fba114c1af8385069a3e1c4da434d9fba0cfc20095be849b15ac4c140f5a82a09342b480f5025b26542b9833a81eb09342b4823906d6108418e941501ea4e04228840120e21c842b9852081eb09342b9824d0ad208e418e941508be0fc407a8b170a4228444ea94ab1eee15742bb89af147228744c1834d02590fc62108239049a0dac2169415184615a4a9d833b92a6252c233894c849b08e429f8ec3049a0ceca07842104720dac18e899d085a1004228802307e20a64a55939f28361c84260846308c200847ae8f9702dd0fc6a0a8ec3291e1f3caaa8a04867715e42b68ec3049a0cec7ba89cb0f9e273a19dc319084208e41b58ec3063a09344ce840108a20e1400b802101f20cec50283f112ed0cee38b87cf141625f487880d310e622ec2b08b83142d093611c8421063a3b0c26080170042093419d8319130a28a458b85790ada260c2b08a1101f2034c2de8d7d0b9a36aa4c2c36b1fba425c4a5840108ba005c00e845f0af201f45d584b30df61b6c3d5433b84720dac2108995063a266c19d89a5063a26124cdd097130b3dd44ea433b9eea268a126c23906d610844ca8495130a093484b899a849b265411c8421063a505426184c10a422754391833b0499269612b899b8472108401180171fba0c2411949858472108418e8985063212544ca94150046005c3918521212e08d24c2cbab047125c611e823f137d108611c8971084125e618e895e92e307d44b8442192f20c74260846108be10841a2840107fe0fec19a842f145227744d085c10e4a15444ea8a1d07265602210c42112f20dac227950312f226141e3941a930b25e421089851eea0f824c2c51328351086761831d130a26742198979175e25e422f89850986266c17d86af1eee008c1828420933b28fc3e78a28933725e47ba941a932f1264745498592f2008c00b899506120c2c119498183d607c4260802102d508e611c894892f308e44a48ec312b61f2c0118017003a00848508ec30f9621b40b9897189820084a40496f8482250a436d3a503ea24e2289c3fb06be0ecc227431d863a257476187b512b50cee1af83fb0766114219ac4c309820fec126431d8f1a3b0c19d831d066a15a428980f510da274ca0a845f0aba15cc2bb8a1b13fe2604233834f146252ac7bb89ad025a28da07ac56901e921b676187b7063a0cd42b48513282a117c4e7855d0ae615dc50b89fb12fa523c1a794ab1eee26ac51a812d80da11f40964513941e1edc5054335866a1edc3dc8a22866b28f43e18a26863b1e34260801700420cd418e85790ae615b44c08561144e3dd45078a1b0b7a274c07c859d01a636aa18ec995066a0c744ff4335932a0cec3c68ec30f720cd450f856901ea15dc4ca89cd0ae615a400b802101f215a4503897901a627dc22f855d142a144ca2e847d1b3d144e00b801d04ae020c7b543359d861ee400b8021066a15e42b9856d12ee3dd450289cb01f20fc60698dac866b3b0c3dc833b066a0fc4289853f1409144e19d878d0ad203d42bb85690aba280c00b802101f22654231802308be144c4d3830b1f8a282423e8d9f046e271c4c281f527c9144e01180171eb10fc64fa856913e10cd676187b906765054233833513e903d626184c1002e00842bb872520e21d8c1fd83b3250e03d44944335a82a119c38985771eea15744b789c513e6034c19a88bd17050cd61a7941508ce2064423942321e20cd44d88385038a545a19dc78d0472505476189ed13de1edc2b489e913c226542b989e708ce277a11cd4151d86104411c878d0f7627bc52093fd0ae615a44ca89ff141e119c51842398472257218ecf7514625054011801708ce283c3918fa5046908e676187d31c3a0c7411c91b72a9e553437d8fa50a2508e618e8e1d282a15a41f8886d0ae63b94290855d08161a94aa693190f5e1bec3a3875f0b2e15dc7d28239132e0fac4cd89a7141225c419d8a029337119c4d48a2b12f2285419dc353047e041423e833a847326944f889f712de27cc4eb89f906a608fc38a81050a120f9c11c486d87e23b0c3e89415291e570a1f8cec30fa2118c230845f29561c847bb8577132a4ff450589ab12fa28d42ae8f5d0e2a0d4c11f8a1713b604141f3838d10ee21b47e58f75139d0c7670e8ec3282a) (ReplayFast.packedGroup 6 0x252405b895905d60c2426181e30d5e25543468e1a816f257407a812f0bca02da135c34126a5073e21882ac816f12ec0978501096202dc135812f01ea1b7418480f50f66118c22f8fc512aa252449b83670ffe1fb413a85db12b6257c122835d0e721d241f48942816f09ac05b84bb025e140407a83090982008c00b801d004212c47d485d70fca15847fe85bd068e091405981c312be24dc85081cf1275175e07a8411025e1b742ed846308be3f142eb89450446086c32b45d781ea1ecc1a58b7d10de243c422426b816e12ec097850101ea1b74184836d0af201ec2ed8f47068e054c06385d70ade03d43d98023002e007401090a1129a09ac4ad8357263509ae486890f1eaa22e413545d781ea1ecc4ad85d5128a02544a445d586a24cbc97840b7897604bc28080f50dae1b742758309016e0db42bc88fb00f6176c7d485630ade050c4c088070baa0e144a4895b038a175c93a8bf303ca26322eac1c5098200842ea81e502de40e48a345d781ea1ecc1ab8739122e23442eb8bf3074a24e22ebc0f50f66175c4dd45d5898216fc8a387b10df60cbc34885d513c6286437a89c88d23264c4c6899f131e2fca2eac0f50f66041c3b9859f0baa1a444678a0d13c22444840477393ca28944e586f5873e49d2348c0f50f663bc446088c310de233c2ea89e516fa272a29dc46108be045c2a843e99256220205bc309025e03d41f48367088614ec3f684bb0a021b7422f801708c2419437a8691055a02dc4d946f5898206a42e046918aa20d1c7da453b81ea04bc36e83e90ffe176c21b86d70612425429d45db88c61174384870b0e261854517453b81ea04bc1f487ed08c6117c7e284eb038a1ffc29d85db130616744bb45db8bb603d43d985a9121a245c49688d10d22288451489bb0e922202348c0f50f66175a2edca430b3a289229dc01d016603d41f487ed0ffe0d9c0e2812f09d61ecc231845f1f8a0c244ad853b12f6260c3c889768a77041429d85a986ba1ce229dc90d122e24b47aa88d10a76175437a8a21145222044dd43e9840206a4184812f01ea1b5c0e283e9100e08042ed894f0dba118c22e914724c61bec30a85a90d2223343b9870b0e2628ba466c35d06aa27aa3b9c1c50d2203d43d98773108b1ce44ad4773820a08042ed81c508ba118448b88450256031c29b857e8d2325b44bf896b12ce0e345f945a9848a26aa23ec7170e1627421f4c0f50986130423184610fca0fa43b1901687d308040ab8202825f03d43d98023002e007401083e90f1a04bc23e85a9038a17a4403856d0ac242844a6894f0b3a0ce446685d28b5311f44f3812f07d21e3407a84c10046005c00e80210b52201c85089d70ac2253c2de859d1bcd16a61f4812f12920fb423e89e7126e117422f84b300d603d43d98309098612ec3fe855b0ace256c4a7894d0e1650847c9890d01a624b44a292830436088c34486850dd111f61f4846308be3f143c684c308ba005c00e845f12aa252c97b807f08fa31b435a89430d22095473b447d92aa1e34230801d08be24ec9c686f1129e11f42d48e90825f0fa43a480f50f66118c22f8fc50046005c00e80210ffe200409792f700fe25544ad90a10e161cdc486892d12fa220449d8c6d128504be07a88010ffe0d9c1f487490f66118c22f8fc5061211740118017003a008425989e700d625544ad90a1126e0d74132890d122e24b4422897d110224ec4a183ff0ee6253c2ce812f27ee07140ea8947089a0edc49c47918e1603d43d98e9f0e9203d43d9897d12c622044b389cd0ee61a244b9859d0f212206348929687d303d44e989db01ea0c244ef895f0fca1fac7d889d713ce252407a87b308ba008c00b801d0042117c4a5895b2142250c1ab870b03a2075c1f48fc70e7224ec49c8417121a22040ab940d128d279e22e845f13cd275e0118017003a00844eb49e780f612ca4efc9db12be03d43f28fb112b625244a18bf307460e7c49f821b1289276e184801d016609144d5895e93af252485081d9126d274e3f6895e939f551c16b49cd848a54e22edc23908c2117c08b85510bb6548232bc2390f6625744aa895b12a6252449f870b06ae195c2f78739266a180a4e3c4bb08be1254281937a938b130c25d846308ba1c8410f8f089363117422f89b08bd717acaa849c187523e0a184c30912ba03d44df89c1138726bc97b49c184de0c224dfc6e3137b09bc97b430992ba03d4184895b136e4bdc3719468936f005c00e89b68613257418480f5127a0b7c39a870b1372203440285e513224bdc0358f90937324f416f846308be1b64371862925ee255403594a4861303d44dc830912b526e600b801d0ffe51a497b89b7a83a0202184c0f50f6624f416f870b284a243448a892d10b226dc18482fb12b2250c11e8ffb1f22257c03587ef2aa24bda4dbc93d0046005c22f925d046608ec11f8f7112a92646231845f047a08fc4a18ee712a909ae2b78563129a253ca178b831276031c135498f93220e4c4c749b5924220124d8c4b3135f1794aa849ad8932495a4d5c40b2b7d26a6016934086731ee419c49a7979631ca4d2c70f1705268e2008b6e933b0a849f6499b80be12321a6c4eb069926561d18c2c866b1f1419a4985806211b24bec7b916ed25c61eb8f50885b0dac21648fb848a56e201ec03d11f522ee3fd95a49127)) (q (ReplayFast.packedGroup 6 0x251c1fe9532825f08e42eb40f58a3a02dc231845d0046005c00e8021127a03d416c843112be04bc4ac868b027a1ecc3fd87f52142256c3878737121a237c496815112a61c9c612861482a310c44aa80b705b2257c00e8bf51dae250c19b82ff07fa56a43cb8239016104f605b8ec30f7a3eb44ad412f816e0b644af830b0ff243940978ec3282a256c19d87bf12a213f437540f5927a02dc231845f027a3f143fc90e528663b0c4ad815101ea51420a8c95f279e1efc7de8a6712a104f649e85d12a6e04f41b380b70986118c00e845f0fc649ac22a92491f7a0fa209ec4c308c6117c18582ff07d104be33486e681eb02dc39587270046005c7d383cd046d02de05b893d016e03d400b801d010201f42b7894d016e03d400b801d00fa02042ba8579038e04bc403895d0f6601ac38a81c906b61ce448a88591322098a097c0b7002e007407a807d0102158c09e8151029a15e42ba895d038e1ecc09783090fda025423e81d303920d6c39c890d121e232c199831f13920ce44ea4333942628a4499899907fe11341c29090863f0c7c48d833313b2261c1fd83b71e0d0cce7aa942f067226844ee81571315074e05b8017003a03d403e80810ade25320e4c0b7002e007407a807d010215e44ad40f5838e0f2c07a812f016e0c240118017003a00843d9893d12ba0fdc4a18ee512aa07243fe87e50ffe54ec850895f1292254c38981d31262238c806868906660e941c685db12710cce0e9892f1196447a0e9c97d0a7650220e4c12f01ea02dc49e895d07ee250c3d983cb0046005c00e802112b60d6c3858739121e245c48c88cb11a23dec1da8949066624e41d281c9127610240e990a12026201c0eb876f0ba61d1c2cb87b083a70e943d9870b0e72243c46587eb12be0fb484881d3129a15ac49b4333816e24f407a83cb025e25741fb8943076a25243d9895b0e160d6c39c890d125a0c2400e833312a21fac4af874907da1e4c344859d071a176e4a3815701620b5a2cec9510fd6257c3d9859c866702dc49e80f5079604bc4ae83f712860ed44a482ed127e1ecc4ad870b06b61ce448788cb0612171c80988070bb656642e3894912b6251c3a683e71de649cc19991fd129a07144eb833f1651176e1c2838d1242251a1dac7b312b6257438580b7127a0d6c39c890d125a04bc1848023002e007401087ed1002257c850897d127608e49fb8947076a24fc2ce83ad070a0ea449c90f506be25122cec70b06b61ce448788cb22910ed625d801707690fde3d98023002e007401082e712921fb440087ff12be42844ad83f706b61c2c39c890d125a25f4a03853b847224ea1dac3b502ae2eea1e5c12f038e1b7497b40f5825e02dc184846308ba117c49e895d01ea4bdc36b862912aa08fc1e58e091c02329c24c894b09fa252407a87b31f1a256c3f2857912be275c35c43cb816e24f44aa823f12ba03d43d9812f0ffe3e344ad42398b2e167429d894e825f0f2c97b812f047202dc00b801d010201f44db8650879704bc4d78238825f04bc1e583b3004213041e3816e879704bc1af83090bb617e42f583ca8bf33f9c4bc45db825e0d7c1848453089a0d1404a85f8879702dc09792f7002e007403e813901290cc601891dc825f02dc0978023002e08d2097c95d01ea04bc31880b703c6005c00e89c300fa0da42ed8309079611341fe833087970f2c32a4631816e005c00e89c300fa176c25d8099028e4fc449c45db88ba005c00e845f0bd64bb2097c5fd025e02dc18484bb08ba005c22f85db0caa0a0432b80990d1a380431889af1f8e204a346c30919e5195e2ed80b70caa05cc14085fd061212ec22e93d119e6380400b801d0062024c415889b130a125404089c68cab130c25d868329f518c67618a3b148a25e22edc12f061218c476189790bb6291451d4631861237e42fc863112ba25141d589388ca315d44064631861237e422f92fd1e0e0d0ca9b8e271ee23c1c20086308bf302dc25d8017003a01f44d8850325ed176e76182391fb228ea2ebc5a1127517462618017003a008422f8cb10bf21ab20f1c93d12b20bcc4a4412f92ba02dc07a89af136e4bda05bc0b712ba04bc2e8812f12ba02dc0f145d1843e1742199c01d139d078e4ac8655127d04be4ae80f50f6602dc09789c5043e088c4ad893f13822512097c95d0bb604bc0f180f50f66118c23089371292254c4aa83550e263b7c46e88c911b22064487892716fa56cc4a2895b0e4a086c383893f0e8e50a2097c4c3016e12ec33e85d7025e0914184845d066652740268e031cf6482c72e433392ba02dc4a981e30e261a2407a84c30046005c00e80210d5a25543f487ef1dbe256c8508ce711920ccc48782648c631a2c4ac45db803a02dc0978c6d0162091418482d31f560b5a2ebc95d01ea02dc4d745d192a619444ac407780ee4bc2097c0b7098604bc358843112ba257c4a1895912aa1edc7fd893111c62444a158953138a256c9788223128904be05b830912ba03d409787ef0fd203d43d9801d0046005c010894312b242844ad870b0bb610c42eb89550b2e1a341208737121a243c48b88df1196234430e86f30ba2541c3b545d181ea1ecc2e845db8986118c22f83e88baf1c2c07a87b3228e251c21889550e6e243446f942b12a609e410f893e8863118c22f863087d33f14357412f9286) (q (ReplayFast.packedGroup 6 0x55c8b2890d17be24ec2e089431eaa2534a178379129e24dc2b18ee082a3041c097813d016e12ec00b80990136073c3ef895f01ae25241eb915712b61ecc338802300420074850872b24f20c243c48937129a1d1c11c9420827b008c0108017003a428425d809b013202dcaa8813d128a49e410d807d25ed04f606b894912b21f6c76180b7002e12ec04d809907ae071c09e871f02a1071e05b80170976026c04c83d705f60e1c16c8e3882a3035c4a480b708c611846fc8707070e1d644a3412f89763cc4083c0b7020e054438f81c91d861fc4aa889bd025d04c61148952825f118405b81510e3e0724761846305be1fc4aa88777184a1f744af80d712922564383874707da1d644a38131128a0d940118021002e0074850812f0f2a24d47bd893110ae24f418a83531dd210a412f893b13ae08ec5c541518046008400b801d2142035c4a482df016e118c22e895b0fb23b0c09e89450e56514440586df0c2a254c4df870d137104f606b894912b60d5c3ec92f112323dec774888d1276251c0ab893903ae0e742134131870e223471c8e45111e1aeca00410781ae25240a88ec30262554408380b7027a0f5c0e38df91c72256416cc6c9184a39120e3c0b7020e04f40a88ec30262071c0e282d9184a0bec05b83d7128e1d640ab90031d0224ec38f895307d63a144ad42fb816e251c4ac916505d6250a16cc1511d8602dc1c382d9184a04c405b8107027a0f5c3c4875312b2054405b8107027a0e1c0e381c50046005c00e80212142257c097894527ee49e410d8931126a24dc49e88571ef60d54830413d82a23b0c09880b708c611841828777184a04f4395900305f504f609881511d8602dc6128023002e04f4a9d8236827b035c76180b70046005c40594510e4e08da098c1511d86071c08380b708c6117c3f887df03a60c2c7e2831f01ae02dc2608461003a0ccc0ab82010b8204f4378895b12be24ec4a68131129d0cce0118017003a0084850895b12be251c09794b112890c7e06b80b724f2080411181570046005c00e80212142256c4af8947025e254c3868ad686170c2c05b846308ba008c00b831f0e565744119431f8616008c00b822e82630d5c098430b816e041c1eb8f88861303bc1f9423987da2434496812f0f29054606b8239129205444a84239816e1c7c0e441cf87ae3e620e3c239038e07260e48950838f02dc23184611d861ddc11c80b708c611840e387590e0d071e76181c7016e073c3f8895a839f073c0e982fb060b24fc178895885f737e449f8389128d073e76180b7184a0ab20e3c239016e071c76181cf0472071c76182fb016e0c1449f8239038e3b0c06b8735016e51447c4880a860b0c1466e8df9184a0a546e04305850a337c61282911be5071e39a81c685f702dc08380d713ae04f493c895112921ecc1ab81d1129a251498d893b121e055c4378947070e504a11cc0b70e3e08e44ad89511d86035c3ec89488473041c11c82d9816e098e3958944847302dc3be81930e3e256c06387b30e1217520e9c0d71291071e06b80b728a22222083c1070046008400b801d2142071c0e48ec3016e073e23184610eed072606b8949016e1f1c09541c781ae252405b877d0e3e3b0c0a8c7d912b5041e05b84c124f5035e08380d7016e118c230894d0e521c1c2608021213d04aea28895e820f02dc00b801d00420f3c09581cf0392054445d8107261e071c943933708a203e41b3807d0ace51ec97b415182a225420e4c151039202da0e7c151025602dc1e7845303931fec4a841c7879e13041fd83ff289105460e981c702a204ac05b81c927de1ca41f981cf0fea08e44ad80c7126e25144a3893f06ba0e3c4244239816e0f3ca5e41cf8e520fcc2608ec32a3e1efc1b5895a838f02dc06b81c682a302dc06b8151038f253409ec0e90279054605b812b079e08e40e981511d861f0c4ac4151816e0f3c095823903a6035c3fa815105f6253449b8959025e256c4a193ef06ba56c4388894482a302dc1e7812b0472071c13181d308c611840e78ef7262a1c1c3ac815084c70f3c29283051df2073e61281ce84731fe4a8b41d3816e0f3c06b895f0fc61d4c894894c838f12ec9eb81c682a325643e18945025e251c5c481508393035c4a641c781ae02dc4a6813d8e520fca095c13d03ce07c40e280b7079e05cc06b894d10da24dc49d895927de1ca41f98103128a031c1a7812b108e24640a887b30f8644a43a9895e82a302dc76192f10fea256a09ec1e703ea02dc1e7817301ae13043fc894d10da24ec89493ef0eb21d4c4a28f99128e257c2e0893f0b420e3c7214107816e1fec1e781f511764c3c0c940f59eaa3bc2072c46308be174431440d781ea02dc2318023002e118400e8021027a3b0c0a8875305b2039485080d712b21f54383871f12b5035e34480b70ea6118c23086a10e0e2554393871f0e56254c4ad8945201a035c94540e5816e0544072893b1e96253c0838401027a49ac2cb875301ea118c23087070e3e348c4ad4151827a3b0c05b895f038e25643de8150838f02dc231845d038e1c9cae841c78a3a04f40e38951282a03d412b845d002e007422f833b09fa507a096c12d2829071e76180b70f7e0546449895a827b03d405b8023002e007401087f90fc61fec3fa895912be42844ad835b0e1e04bcad88ad71286) (ReplayFast.packedGroup 6 0xde6016849b09ae4eb411f837889c30afc27094851d82385c35d84d11bd23adc9c788b527a221a487b8e3c89c3138415fcf3d1d7d00ae68c802b09a20afc270c64d09d63b043868e6480570afc3268de909d61384015871717ba330238bd1f9196500ae798950700561c5ca838ec11c2e36b431a8f43227638f42fe829128bd1c5e275864d1cca1386798804c857f138415f84d309a239d215fce65007e3afc154914f0c220afc29491330a5e01d48af84ba89c313acab8859709d6330476080f509c21b0c70b40038a3a000a38ac5cf0b96349232dc65b1b011c3e0268d7481eb00b407a93ac8483090477888c50c391c36270804c88371a44714841b1bf11c2e3dd8b448deb014424d84d7005a465c0959253116222bc091889911424dc423688db08fd1bce0c48e448d730b2c8f1450d817a47ec28642078246081a354c91d057222a234ec01324451a4620b88ea8d1b0ba45fb468b9e3a12ea32dc6cb1b3500d601a93e68caf1b0c7604655864e4e7c298814726791946257879d20962a442c7858d2375089e257803b044d0bde9db82f68c630a647fb43ab875640b2113c531028e3ffc0429115044603e200bc017044d18a600b8fce8bf3005c60e45eb802e1a72123c017048d176e00b911c8baf005c5c645d5802e210208cc0170231174e00b8f208ba3005c8d045c1802e4f6a2cec017221914fe00b91cc8a77005c3544525802e4a62290c0172535143600b91d0898f005c78a44c3802e4642260c0171dd912ee00b84c681bf005c06f449f802e3b52012c0170049120629f82af291111f62dc823888c71b240df446180724e7c00d814700f909de2c882772085117e061939488bb484c0b8445191322612218c855233d10ae3658419160910a624b82aa884f0acc88543f38d860fca1fbc49707ed0fa626e83e88847125c1fb86390516015c26b845b29b649bc45888af05763f8c90788a10cb2196c96893270bfe180476b87670a190fde8ff924328b10fce15c926e87d717f478643e9923a490c97d43cb89ae126c22d889524ca529c95693ad116222bc45985ef0c02403490788a110422384473850b255e26a446b88c7020a4db21dac29b059a2ed21d5c4c520950e9e26b849b294e4ab4a6d9265275a17bc38c88b3047e208429a835913510e9624d802926d50e461308c8686f3529c81892ac86bb09645ed40f589ae126ca6d94a7255a499445788b30e3217bc11f88a11042180c67394e91352235408280f486ab0a1498f43538eea456215ec5850666160a052c04b09ba22bc4598efd1042029c05292e923360af415d810310e90d3e355842a867705fca1b43398e623e2a19bc595211d0cce39690ae81bb1eec3e08b4681b718d435e8c7e8007037400180da863f490cadd430b82ea172ca644309a86e440c2ca8b60860b0eac1d38acc85f70e4c1c88a7e85b32be453d839115cd098e3808c3a84bf005c205918c8473005c82c958b0f59078e3a190c883a7132425592de8393313c40641c78992127c24694d1091505461e88928827b0e7c03b413181f615bc079412f80522f12096c179052a0242095c4d7232e48e42404107848a1aba06ace170d7a3b0205bce171d821af475f409ba7e2466468c4099868a53b203bc71716fa4bbc3b640238062464a010c0570526462a00ece39092e38d200bc077004200740118017129a02dc394945103a600844298ec2804715a409640178a3a505400b801d004615dc04c833a8047005c00e80230aba026c04c851d03a60084a0a8ec312a6148423387c113f9026e010801d016e118422f87531f7d02660e980211d861dc405b87270255008e00b851d00ee008400e812d0b01005e0e9801d0ae6156c2ba801706aa0d5c4bf4017816e005c011872712a5008e0e9807700423b0c05b846308ba008c3e095d1145d008e05b9451013228ca00bc71903a601dc00e80b70136005c06a80d312c225fc4b8873b12ca243c4378edc802f026c06385fd00ee007405b8023002e041c4e8897f01a226244b883d51f3e0d84119410783a6008476187c1025e008476181d30f82041a097c0b712d255244c14107804202dc068895f127225143a98b74813702dc04d895b020e098ca28410780423b0c0e987c112bd035e1e98f988137256c38c81d300ee007405b873b121e21bc45c8edd28620e744d2898712e226ca04cc077016e118cae9407780423b0c06b80b71292256403b87d72aa6256a03bc0211d86035c4a489590f8a257a010c01d016e118c23087b30fee1f840e980210c2e041c1ab80770e56026c4ac895f0d160fb404c84230e0e1d1c3ac8793128e24c41c48911127e56cc0984099912224440e98099020d026e03b81d3016e00743fb80d7013501de00e80b70fc2257c08380210c2e074c00e80b70fc21fdc3d983ed025e0c1417d875112b225143458076825f041c3d9812f128a568c0e983ed020e0d5c0108617003a02dc3f087f70f66256434589470f264bc490086f3121a0e6c46f893f0c3a45944b7412f83a60fb408387b3128a0d5c1c39200820f007405b87f312b5039639587068137078c10d830481330d5c3d9873c8043007405b87e10fee03944aa401d816e005c25d8107013602641eb80d70982008c230801d0042117c4a490a1025e04f43389157039e256c3d987df02a2251419992f10eb2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc4240817b08c60d3469e417b89020e641f584eb057600ac07a86b706f20d746fc8d3d02f605e46c18de922d22154140829f20810d76015828506b90e66015849709ae211401592ab053233041cc83f089030a6466043eb853200ac1f584811bfe1cf4657448187d6193401584d709d6125c018804d08c634f21f5ce6509d60aec15383eb01ea1adc1bc867f0efe0e4670b86cb1d850de60288497005617f44c2889f106220948208a9b206503d6028802b0062125c26b845b09e24ab4a599265115e4d2438c83790bde228407a8391267d0fae1538497053200ac26b8ca5050a210491b8813198a0fac2fe877c8853050c45343f186ba0a7a1f5cca50d96331a1ccc02b255620ac41083f1092e014481982ef053d0a662148227053105f61cc817c853310a41f5826f0ffa0a648eb802a85330fac137802b09ae0a6424086cf1bd204fca3c8085092a19540488885104e1adc77e8f05055e434418a46cf88520a64240802b05560fac26b86550122209c4148efd11623c1490890c7055e06543fa86bb0c6a1b3a3fac7670fe91b3e048882f2012221432c84950bfa14c49c546558caa0aac3268c030055195614c84290caa0faa14cc42905321b3c1f542999bd2120414c82ab0c9a00ac6018091104e20a477e88b11e0a484486382af032a1bdc26b82ab0ece0fac3facec10ca33adc1d58ec2853337a4240802b05560a3404888271dfa48440ca8f05055e135c41488b10ece1bdc1f5829904de36b401786510d6e3fdc7614651805610a43288c548fe7457480844818ff20faa214c42907d70fac113848087d71fcc1f588491c011fce1f582ab0c9a13ac34ece01009a34fa0c6c327031a4b9a1f5c4810fe604fc1f5817300560aac3648293246e1a7473247f389020fac01582ab0d920a4c91b8de90ed705e43a8c173028e1a746028e2c87d7120401582ab0d920a4c91b829301221b2441790091cca14c41f58ffe8d3b12bc298901f0fe63ffc111869c8903120470b437d86fa1d8a240c02b05561dac26b848118fa1d42240c48123ca00aa240ce170fea1202328c0570b8e0aac26b8de92b1a1d9c7608eb70ca23b0a240c76b0556135c01587510526024441488b10d9237a43b3938f1d8635a475b8f11037616442408ec08ed7214c70082ab0056135c63e876a90a71dac424c2ab00560a3485a476b855600e43b58495092e50ec6a7476b8056135c4228e010ed6365a422c64d09d600c40268463193d1dbe294847285573afc1558495219e2112155c4210ede0aac732476f88421dbc422c4971cc91dbe3b78e1685570aac015476f8ede00ac26b8841850a4c8a400d18909750d561aa8e168fff05d46d7465584de0a6432a47fdab8237a23b7c76f1d7e1084214c02b085239923fccbcb1ad11fde77f937e8feb454401547f38a62051c07b476f8ede108475f452d992e14b4a6947f1ab3a36b23f6d54701651fae0c68c2b064e04fc85647e595520bb45814771a7aa38923b7c76f1cca00ac85a82851c2d1dbe3b8876f1bd11dc627582bb1d82399401584d7092e35a470b87e5050a1b2c7f68ec30b961dc23f2c02b0062135c975923707e252cc95688b102e605d40bc85fd0a3a20a47f28c5b26fe37e23efc2a70ef91e5e8678567229d1e5689787a316f5190e009932a80eb190c03a4793a3de11c23c8c5fd13091df636892768a6b05348ad441389362074410841326650a7e24b84d7104e20ac450882111364d9ca97948326de261411f83590bde1c6429a408f811e20a445888271142135c27585191ad2126c2789367053e3faca2686b70c2e3b042e78eb7059a1acc3ce8ec28ee70a8495f448389061aba1aed30b105222c44158821104e228424b8fd710261c6426b803108c60d74a9747719e223ada3b7d05f1ad11db6414885d17811dae01784628ecf1b1491047519f7635a239ec4d7093600a423147398d8a172462a47378c822eda015c02b1a311cd63ba912e8e5b22c445988291042410417790328e4f00a424d84d7275622540df88af05c24b92231c29308c50fde41d82b529c50aee1fb8d6a80571c9c15d808908f600ac0c091951d7d1c9e044847b092e00ac393861d1cc90aee044847b0e5a022423d802b20d20aea396d125030200aa064c1812249003e064800e8e4f126c6604725903a26a2354c4e1158d187679a84af2b82087c7754519a4be35a2211d0a722690f2e28c8afe876b161c25d42bb9c2e30046b44191914e3502095c2a7295d03f605e956b12423d74a698511213900d6206921c805700ac68c82bf09ae37a401a805701fa04ac24a8eeb0bfa1c943648862825737a415f803501fa521415d40fd80ae1a2473284972b263adc1da91251e6212fc09586b70d8a03f4761412b892e04ac2118dad032238f21dace65092e0aee6008e16825700cc02b959309ae49bc27892ad294e0aec457900f0bfe3bf4450812b0c3a4f049529326806b0afc1da83cb092a126c66080351ad10f2e26884d708b63cc470b86c909e222c47f1920f1e1a161c2fe84bb23e24d1a1dac2bf0c9a1a242758d691cca55c40268cc1076a00b435b83ca89c3163c32484ba87ef0134733402b8056138468c8de907ee35a476086bb09a24f4471e86a90e4b521470b43f79ad239941fb8ec089c30afc68c402b8056138468c471783122bda386c02d1fdd) (ReplayFast.packedGroup 6 0x11a614e8a65113e29a41d4838f14fe41cc53541a1a1ae06821a8c6d505960d420efc53d09b213bc45888b71132214423481df1b9914f629e87fb03bd21362088c2f17f91fee426889908d2398a29ecce32332373a0d0c7fb008602f487f80350daa0a742fd889f01da05cc29e829d113e010c36a919d0bf6068424a91b501f249f42958707199221842d488818b963282430c6d50bda154c3ba8799091a3fcc0338f408ff7010c05e90ff006a1b5414e919d0bf6227c076817308c6068429ec32d064a3fe407791a906920d3429f82110cfe135c18b811710c2224c3fd857e88c7127473241a1808614f48da80f908c614742b385a90342172ca438ce088c714f402180f924fa14742b3856d0a561c1c2d484631102521c68b45a995ca2b141d4838f166241cc579453d957e2b8c1d4838f162a41cc57740ed817a010c14e88bb01f603cc0988559091a006c0338267045d00d69e1829d0daa03b4655805f04de14f40c9803524b21b941b19175117100d601c826f053a17ec9cd8231045e183c00f916b02d6310c25480348a7b03b486b8caa86a34874200830e81db390c461919d07d622540768fdf032629bc53a85ed0ab6159c2b985750f6629cc5388a7d170e291c28485a9020b04144868f550a7903b614e93c3113e467444a8e4311861b542fd80bd06a205cc46284d701da231eac3853e913f1b54165921d08020c4a076c0bd112a230c26c84d70bfa13bc44f88b1023a20a48778cf501da3342462c17309b2065427788b1115e20a477e90ef277e3342461c5cb1b8900d636a88c1059600d2460d4bb235212321a8c0bd0086031c72188bb01f603cc2b58571026229bc5868ae31626172c388835128ed22ee05e832d064a45ac8fd919f235214fc33f48b98a7e3e7c33f48a9a9be37ba44fc4d9112a13bc7f48043017a03cc0b990ef19f1225624e8e2e90af1064365885691231e04342488f9b5a048c6f4488d9242500c1c1488980ca4df42ad8492910b06cc3d385c29103537ca088dd690eb1034935486da2d646ca42ccab915760e1c55e4481833605e424048578b9240fa2d9c5b30bd9214e59687c9165d21262dd849286a7150c2a48352908b133c0978595229920968e18d208b5714e42d548178bda2aa23fed0350942004461f47f59796385a3bec4a909191cf625493b48e6b017cac2472d8b222a4449094e48e4f00dc1a646f5856a066c9f146cf875e0d221a9cbe30da217a480d83532af51a2e3658bac8caf0fac744465583060f8a213c0bd028a00e40fd94950346109a30dc1832a01176e2ed83488b9f432406180248b830a9ca6045a38cf613862928f7c89af19fc42a923c89370f640b844978b224874490944a89031734a8844638eea1e64401445184d64d42209d14326fd0636153818d003e518a1fbc1b320f90fd625e867c87e3138434543eb801e3a921f4c0d126dd0f66490921c874f133c09743a587ee4e621ccc7030df614da1bccc0b05da318ca8a8c6486bb17042f64299853244a48a743558ea61f843c2434d817a009215dc7e124d50a7e0c98a63043629a2119d5690d5d04be8f984ba822b17947fa40f59c72106c6f28dba819b010c8ea408f89a6477a015cd110efa3452007c02b0902003c07a81152081003e047800f00561204014849b09ae568408a81be811f0334007802b090200a4028849b09ae04548b981bf011e095c3628de91d8643f46b44115822a003a066c02b0902003c39e8e16801f3afc09782331d7e03343088dad001e1adc2378e16846700ac240829f0936135c6d6823310823b42119c0cd0c22195c007c02b090200a4028849b019a011c26b845b2756234c27881bf04ae22c4459828104662084102800e853f0a7c0668ebf233a385a14fc02b090200a424d80cd09ae0a7c71e828f208206fc41386b70d9622849b386171d7e18448a784cf0c8201d476187350cf90a7e066829f0d6e0a6475f429f80560e9424042998c820a9c64441d58b8e4b62097c61b01990456146802a801f003c03840f58056014424d84d7104e20ac4148efd104222c4782903309e20ba431e40cd822a075473280cd07d203d2066c02b014203341ec849b1c3242d431e83f508a103d624d805700561c9c5d992f90e5a42d44c2919705de403c40e952e819b126c050802b019600ac32680f51e9a05cc24d805706f2033409780c700860a6470d8f692996104c14088992a5e420c12b917485334f54015412f819a00ac32680f50052126c26b812f06aa386a097c02b1e9a00a424d83e925f242d46d880d1188d0336015864d01ea0de435b8f4d02e6126c02b86410532031c0218f69050204bc8c28257103a225c0664299853e3d3414c9438853f190435b849b216a0bbc09742998c821adc7a6817309360a9c42a867f025e095c2d141d5822a028414c802b195e0f64015829902f74f5465241159cca05ec015849705863afc0bd849700561204065829d05be125c01582c3053e05cc01883a70d6e13ac14c847b03aa37a408a84b3157e0aec8cb85c71d820a24a788e3d0896491460c81ff18da080a15dc02b0062125c4589349113236b4080881683ab0b7c24b802b05860a7c0b99303135a22649b789850a3a17f40ea9197289a173c71d8c5b17f236ca0eac8b310421bd40ea9482853f00ac14f92aa82f7399401584d7092e)) (q (ReplayFast.packedGroup 6 0x6494a80690ce6125c8d940e9806a0c6c7d4804301761b4422985fb0c8203d405e849f21fe3d1c7fe80cd07ca17b407485a924fa03f4ab5907309861cb64548eb4898706aca5440e98bda371c0748ac487cb153c39684c6838750dc1c186fb04d103d601a831b04d63ea402180bb0da2114c32083e5038602f426390ff093e19bc7a382d31f36130c2a781570a5603d46fc8e4917d210765818ad905c62b121f2d2850d4631b49be84930aaa033218dc043006a02ec3688453018e190411882350ce619c400f820b2366236c1f288df02be131c29585ed1b8e37e47248b0315e62b94598841d0636505ca0648df867a237a46dd1b30bf6125e8da927d22d502ee39a80ba871f125c1c79328892f2b7c1cd8aec81d3236c6fc40bb817619042fd849701d20cb407183f491d72c1458387bd16150fd6204956b07022232074c035092e19042048fa9067a02ec02191b9046a007c1fa88e327fe03a446c820087eb010c01a84971f5208d400f91b9017617ec1fa80f911d624462bc92a687eb190420489110d62100cab594490e520fd2488c6410f3e24843d2944922520fd2475c035092e19042048fa90bf6010c11a801f12221ac41fe84032ad621f4399877b11d524463cf892108021e9c475cea50bda38f448188a90ea7537c6f84497817617ec3a98497064a038c8d488ea86ab0d54486ccb111f74c44358435593460d5410048ed802e19fa475c32d2ad6005c6a348e7867e082c083823491b70a1467c4753806a02ec3a9849691773a4c89e4753864a46a407780e3065a010c0ac90ff002e35bc33f82d317de1d4c90e468f996216ee16986b08b6f1aac09a850f0925125e05d817f092d14ae88085b7071a0e7c56f4497808602ec01a80bd21fe14ac4848497236a03e224bc0bd008643fc2fd82d3243a125c49080fd28921ca497990588a5702f402190ff236a00d405e804321fe03342958ffd2372155a295c0bb006a02f402190ff0a560b4c90e864104660334347826b03861e8c2da879d0b76236c24f8737890e160a347c03505a60564320917d02e608c434793e50e6e42fa347c51d06e6230424a82148a57190405d80bd008643fc0668159236645f40ab80350bf601945ce85571ade033428e80bd02e649f429587070d1e127c1b3867f026a1dd42f680f51176085207ace3901ea2af4570838f15d922ee27785a909da22a43a6c1ab16891a3e320823106e619ec94493e4842b3464a438e6481770854320840901760cb42fd8269817a233a083c26b020e09d210ac0bb0bf60c948d48043069a085445d40bb8e9a02ea0a2c4671cb502ee1a5814504d209c41a4805f017505160218235003e082c079814523550d2e1a580430d1d238e21b911708024872470d56304691d3619e8343006a1cd446f407794d229ac53f8a6d170a1d3403b4409881a102435848df808609d48dc8235003e56540798131222523662a988718ace123238dcf170892406c083ceef020d04d63948f64817702ec2a4813529c2046a1a5c043006a02f407990ff1e8d0c8653d8a6914ee29b438d834b064221c443788d9121e3b7c53c86271ffa29f43eb95b48d1f08d400f820b0d1d00d601a8ea491bb369468648db8cfe44a47cd48d79cae234e8cc8d0c919f45ac0b548cd8a564e5244fc223062d22568d4849527b121868e4848c8a7b19d42928f9489df2254655449b97422e443eb8ba2837b1ab424285c4821f0a7444f40358c821b5414e85fb006a17442c8810f1ea640a40d481bd0c1e19d424d80190182484ca6689291f161e8c19a86ad0ec61714724815b090a233c26bd5911a3d126e0d4859102d655ac490888d15220e040fa8469858e0c5a0dec6d510c2233424d410f806a16442e88641021e064c26b8675234a1e8c3b181bd02c215142e241bd821e064c26b86d509de00d40de86410daa043c0c9859109ae46943d18cb102d606dc1a482c70ba219d47ef829d062e3d041b586d508d229ec53f8a7d0f92392226bc29d0daa10c429e80c0821f00d40de86d5008602f487f84d7118e1b5401a81bd017a010c87f84d7058e0a74117801b021d21364268bfd132a30d41c78c38821f02f42c883170622043c99b80f9289e153e2b38f3e821f16443ce8f41021e06dc2a748c9817a010c87f88bb0d1f46d407944d7817a0a74a8584d6837b1b5416581bd092d135e6b984d683431a3c41340eda33239aa01ac03501da068446688c891a334ac6678e9d1cf1233e5d28b7307462e4219ad5271512317419a87c918c9233614e86d5067a0d447cf82230cfd232636a84ef09351fee243858489370a7433f88551f421fec18b41a1806a1b542fd80c110c2183c8b5849b006a218406081a1058f09b48d484c083431b5401a80c103420a7416348c391861724462ce6b2332347a461cd172332398a163c317062211140f381f1058e46a445cd12d0691218606086d5053a19fc42a82310ff6126e16581a709351fee13390732419030636a829d0026007c06080c5045e08dc9ca826d04ce23b492041a1806a190436a829d0bf610c4307916b234a4e8c0b78921070232c41a48267296d03b636a829d0bf602f40bf80ed08620b2c0d3860f01fa487201ac6d50342064c01a84ef0a7b0a7433f84311f3e09b48ba44ef853a183c1118f8b062d10c6218867e806b06840c98fdf006a) (q (ReplayFast.packedGroup 6 0x46cc0af8e171d8638f498983598d963a921a9c641081206a40d2926b04cb32c47e486b0843b00d403b8e171d8638f42158ea48333122439b414582ae14ac71e40e591b6189c24688c10aba0dca03dc4531fbe064c5d88a6d083636fa03bc0e500ee02ec36891550072066403d805f091a05347ef81930ab229bc93f8a7714f629d453884ed02890666072810980be00e489540e580ee1b4401a864101ca0db47d4810681cb00d405d86d100ee0394320819903d610dc2248909235204243f1868e82131b44072843703d6426c979821d11da042403c421d8cfe19044934199806a02ec368807701ca19042fd819903e6079410e877b24f245ac118867b16b5087636892f3101a2024494879f0f32190c8e741998da217ec0cc803501761b4403b80e50bd22034aba84b50aca0eba072cfdf032642f42288bb11c2d01de92c80770eea1dec32086d1006a17ec10e80e51f520d641a98173072608040ac81a516b645f433d8707020e0cfc1b7836104664a54132438f871e21621c9cfa90c821b443f093910d1d0d663f18449196209d21a9c21d0bd2080a190d3250641039610e80770eea1dec36880bb006a190407285e906a6079c7d087e3086e46e44864353817605cc32080350bf608040ac81a516b645f433d8231214e1c1c4948f9f067e08cc132d1c5092a12142bf823b8a3a0852072c21d00ee1b4401a86410476080c0fd87e319621ac40728fc8847717a410ec0770176064c36885fb033101de92c8076820b30dc619839318bd01de368867f0c824bcc05d803500ee041411d821b043a09ac7d4826511ce3ff42dd42658c821c6c101423b820a00d405d80770da24bcc2fd864d0a120d4c38981e7086e11248d4823b1252158432183af1ebd08ee34488030b7624843cc823b075e189c2aa85430e0e1c243f4826519ce1fc459d426595ea295459c8b3716562a4c1ac930104c91fc66738b1b167e295c6998b3c8fd32aac6738aac8e2719043688201101a10240d185610e861b3a1a9c0bb0a12041401a80770da24bcc5f185bb125246e424680bb006a01dc2fd83528b77203440181e712424f7c80d4509820a00d405d80770da2190433e84cf040607ec21b8449117613d424a85090ac21fa41d785ba8a1307f453f8a77148e29ec53e82150e2634ca27acbe31181041601a80bb0bd201de368867f0c820fac3268fdf0326291c53d807714c60d640828a7509ea29bc28489290ada4c946d6450994ea29fc3d9880d100629f4ada879f1242243c77b8a6b1196246c53444f580da13b465e40778f66086c10e8fa91df2239c03b8ffd136904163d9835909ea29bc2b3855b0ae629c453995b50a12041227ac06d198112d6404880d0f3e424a24dc01309690a662fd82990e56168c8ba956a853319042fd82310c8619ecab581710ba21bfc394871f2ace15fc2a492e083fb1fc468c40e7806a3ea48398f3904d63eb412b80bb250a41140d282af059e21543ab81fd2a460a0414c91290b8e039c24a849b104a3a9468c8091105222c41c884f481cf039c42b84ef11ba1fc4732849d191d215e24d882589ae23743f88e1710ae209224dce391bf2392449586cb2079039e24d84ef0d163a940738419194e127470044ef89de38e224dc49b1d850666320877b0eea45ac4468198925738e46188df881cb19042fd892b20e6069482281690b261d5c072864292631904339801702ba2d6a497c5fb0c8208c4399867322d62d6a496d0ff02e2248444686b107020b4a1ecc16b02de43fc7e483d8925710248444927a74605ac38d8642922f245c5cc8b6b05ce2e0248bc91705d60ba45b4491796ce0bcc5bf48e198a6238463a87d718b1245621a8ea491c31f443e787c918ad1fee3ed87c318cd1a2e752865b9cf2127466744259c7237e4043868a81cf2d3c5cc8b930cb502ee073814301ce05fc05d434b8ff61ad2196caa1084a2a8a077cafb168e0e3458340dda9520374a238b0681771cd401a80bb0da2039c1a5832501de07ecacb820281df0d2c192803501de0cb40348275214d0cb646d862704ea23648b340ef81760d2c19685fb01dd237e021834c84a72acc1298ab091b7124c2ad848e9173305460987cd180d2126350873c9047103411c434b8e6a0d2a40bce29050639221a5c0e702fe0d2a2d4c58f1045125e27784f5116220a40488cfa886b172475b40eb8d4203ac24943e58d422122074c52b01d10d2e01a804301ce0d2c7d488e084d32c4c3da8b16813f027c53f41c38a6603da07ec043017a43fc8f440f5988a543463a87bb18ad03a62618e4881cf1cd405d80350bf603a4196832501ce01a413a90a701df19cc43640e781d20cb42fd80e701ea09a407180ef22d655ac1c08bee81eb039c05d80e9065a17ec320840d080a03d40ac80ef16b619bc3b18bee81eb02f48b5816e81cf03a402180e704220d32073c0bb01d20c9402185fb01ea070c07180e721fe22e207ac6d11eea0c9401a804301ea038c07780e721fe52ec1a4857f036e17b207ac32501ea1b442fd80fd064a0cb42298043017a45ac87f8017233e05bc1698349124206dc2f684c31c5210d418d88a92a12343218dc5ed102e2c0c1768ac481fb38e47248be9064a0cb42298043017a45ac87f816f069224840db85ed288903d69428e930d4652b2074c035017617ec18d8fa901d2) (ReplayFast.packedGroup 6 0x215411b801f0862064ca9683531259025e00b803900ee02ec01a809504e203ac04b815fa1c2064a075c45311c63c5a04bc20f04e2095c01c85fb0c8218a41598297081205b483f84bd22d619f438f809701ce43847ef835d053e29b453583870849025e72484d709a90256084801780ee025401a80970cde14947be91b30ce2005c79c80eb02be0aea0b2ca6d14fa1f0454040eb817601dc01a80171e72025404b86710cde14947be81eb1f5246cc94a80eb02161904263816505f607e48598f470abe0eba17dcfdf0bda2e520b2c16505770e3c71e41eb9c92135c5368a690736299204bc0170c8200d405d8fa9020e0cfc04a8077012e064c1a9890903d63cca073c8eb01ce1f5c3e28b4884430bc41cd8ae683d70b4c90e85dd0575067646e8e3881cf2d043e08b44812f005c32080351f52041c1b08095012e12f433d849b233d025e00b8641006a02ec7d4810706c20db419f809500ee3ce43268525098e44a411c83210d623f7c07382d2812b025401a8077002e042c79c8641012e07ac0af892102b62d6c06e8673048e0d84110819d04e9091e724821d902e07b655e9573159907ae05d80970326025401a8077002e042c7d48f3904d607aca6781ed02e2004c00f823706c2548c7778e2117c6156c2b1820083db055471e852b06c2084411091a9004907ae32086730436131c295823901ba392204bc095006a01dc00b810b1e7202ec07480dd1242025a074ce4909ae03a45368a7f04360e7c534409782163ea479c809702da41fc25e94cf0472086c0f2c0dd027714ac724410b9ffa0ebc2b08be281d3392426b80e594da29fc1d18a64812f3ea41358641012e533c0b78013003e08dc1b09523065e3cbc1d782450df6151490340979f523ce4339821b236614ac0b1847d1c92091c7fe80dc812b190433e84cf002e00d405d8fa9020e0d841b6836f067e01dc79c864d00f614ac49083830d620cd438186fb05a6135c29b80650162055c190407b9c7237e472486cb00cf2d0c5a087cd1609005e01a80bb00ee01ec10e80670276005c84d81eb0e9642cc1a283fb012a190c0b44017817601dc03380e9006a01ec10e801703ca0394a67917502e2248404b40e9925215942bc91b90919039605d801700f619cc8d9815f0c82131c01a828100ce01dc10e81f302e61adc072942d229e0ce40778ec301d21f643e58b0881d32bcc581838d166103968dc80e9125e1a845dc401780ce00d405d807700f6087400b94cf046245d4494839302d605bc0f681a91242130c26b810a802f01ec0338035017601dc10e801703fe15dc2af857509161a8404bc0dd1d85005e03d8673236600d403380bb00ee08740d3816502c611f404b83632352005a04bc035017601dc03d821d00ce07b48dc891105f5019e03d80bb01ca019c338924a80cf039401a80bb00ee01ec10e86b70c820cb40b981e71fb2025c140867300ce46cc263892917561c8c0af914f06b60ce60438496812f533c11891750a2605c2033c035017601dc03d80e5065a3f6432086732366131c0af8ba7012e24c419c8067049e0d2a04bc077012e0d6e91289151d850cb60728035017601dc03d821d065a07ec244884b0b2a2d840b48643125207f453f8a7d15021ed4761432d806a02ec03b807b043a0ffc0f7844f06be0dac11891b90ce646cc0b280eb05f706a411e809709ae237421a9224812f39240438096847b29d45358a6905f6021a072c0bb00ee01ec072813b09c208f4a67823122ea05c4494892101ba01dc761423d806a02ec03b807b043a039427082010b8e04ec0b981c50d6e17ec32682810ce646cc0af916b0f2e1c2424b852b125203bc1968ec301ba1a941ad8e170e76106448c8aed1516293c569823d10fd0cb61968ab2892f125c71c44e180ee01ec05d813b006a087432081e902ae05640d48b5b0ce608c4494810b01de3b0c1c08e17051e34621c0cabd0f9a2b32085cdf91c92021c3f288b881cb01dc03d813b006a02ec03b807b043a080c0fc80e51252042ca679175072605bca878380872729b45318a7714fe29f453287cd20ed042e01a80bb00ee01ec10e8673021606a40d391b320b20e0606e829989ae3922072c035017601dc03d821d040607e42fd8231237219cc0d391b301ca45ac2b385730e65042e14085c70d6e29b453f810b1c7255b424b421d88a63f7c0c98a6d0836372409d8a7f073e29a44948a7d0f9a37da09dc6710cde1384118410b8c820e341d18a6b14ca05943398b5a80f701dc05d803500f60874085909b03d607dc1b488e32165042e10e803500ee042c09d9279072504ee320867d097a00d410e80bb00ee01ec08581e503e604ec0a79519052e05c432189291d8624544704297911a1d7c1c08cb10691042e10e8035017601dc03d810b03fe15dc0fe8bb114da29ec53e87d71c51042e10e8035017601dc03d86410216053c228421d806a02ec03b807b043a0a5c0f38fd909da550c14c44ed9e6e190433e867f097a13b46a2835f11c513b632191b902e222343af83fb11f50a5e10e80bb00ee0a5c7d08893046219ec0fe8a4714d229f49458525121e44a4437871d14e10a5e10e8035017601dc320867d097a0a5c244c16b02da144c321429780f610240f7844f06d63b0c0fe829688a31024224c34909ea158c1d7442ba2ea05c21c9c2310cf6)))) (q (q (ReplayFast.packedGroup 6 0x2a3458a8b01162629440e6927482bf133c0af416795922c141718adc82bf3a942318cc0823720140f540e389a600d40998017054e19fc3078641099e12f42fd80e50236059c7b681ed01c610f43cc8895272a150c28d851d27e2085205fc0bf155e0b8456e40e3885a17f41c285ed08aa3dbc1f0817302be310c94280bb0d564df424a80e2847b234ca0841ed8c82059c7b684d30236005c15380e5006a19fc30785fd099e12f465881ed087a0d2412380ef0a92159c11e4247887a0d248d482a701ca19fc40185570a9208f628d947483db17b45d581e70d164fc446241678266005c15380e50cfe190425e83e307b60dec0ab837f12124e543478f6f02ce46a40f68543046f21c428d41ed83da45ea0b3d0150fce0dcc2a1856b0a35046e00b82a701ca134c33f860f0bfa1904267820f085e10ec221874502363dbc1f0817303ea2254462816700ed046e65886ad069246a4077848524a2068c08d41e783ce01da107c017054e19520f5c335042106665818b2d0f8a2cca099c017054e19fc099810f01820b1a099c017054e19fc2fe8035099e134c1a880e50266147488c850f075e186c18b8411087211048d480ef069212542b7811b032a4fc40cc41e783be2d143dc8b4283bf1f543e18b488333235c07181de8267005c15380e506a219fc30786410bf604cc0cc8317087211045d585ed03ce057c46741e783ce0ebca98857e83cf045c242880e8333441c00b416791863a920afc3b72ad504ce5f18017054e0d4429380efa352218201ac4bd006a005a071c0e328224664469871519c1038e45488d31cc102fe17782e5153d02ee5978f8515c901de4298b30806b0c9c02188a7017a061c84e94d323f643fc09894e10ab213d486f93391885005e79e8035002e01dc01c80e3053e02fc63b86690cda1b4422992590dca02ea05fc077006a19040778f6d00be31dc05f40ef80ee00e414f8c7701c601dc00b8fdf03264964372805f007212a4040821f14da29945348a7d07363e12041d1e300be00e4041848d0426046415940e38e6a01da05fc039089a41b4a6c40bb8da221240f5409590d60e5a03bc01700ee19ac30785fb10d901de00b860f006a17ec320809500ee02fc7b680bb03263e2c07481e701ca24240b3956a817700d404a80bf0c823db47838077002e038caa1815f0175038e04a80770c8200d405f80e901c63db400b88c7012a01dc3208035017e010c07480e321fe53fc7b68f07002e08bc07c801b119a3db40bf84530f321ac43b181572621038e07180e4817f01dc04a8641002e183c01a85fb017e45ac2fc8133041e24a40cc815b24261d8c3cc80ef046e205c11e87c90fae2c2211ecb0515f20e345a1423787023b0a0ccc035002e083c05f853f00ca183c197833d067e1b9449485fb0c8202548b5819302ce0662108ceab0cb623120ccc0650c8205c411981e90331083e0998017006a17ec320860f012a45ac2fc8077109a055c0ad890907ea059e490868e826717ec00b860f006a02fc04a916b0bf201dc03d816710121e640f69213026507b6553957a82cf17a40c9413390121e648bd9394817f025405f80e3064a190400b860f0bf614fc1fa91a8817f005c30785fb03da01dc05f884d29fe00d40218133012902fe03b94ff006a025400b861109de01ec05f94ff008604ce32080bd02ae242449640bf82e6190400b861102ce085428e80bf008643fc07c81f3026612d20b3c04302e6190400b8611289210240aa90ff042a14748da80cc82c3230c47088c48177010c33a8525017a233407c4097960a1c2c5a14095802e183c2fd81ed00ee025c00b860f012a3e2c320803501d202ec075c0eb060a2ba41d68ab881d729a453283a914fd02ee6fc81fd0175039600993ea8177299453d82ef14c5025600b860f0bf607b404b801701761b941168929006a01dca7f80eb02ce03947ef81f9012a05841ec40eb812e005c05d8929006a01dc0758167a9fe01ec4028799234902ee01a809700ee005c30785fb03da02ec6fc81fd02cd07b633a886c82cf2f9c532409780ee025c00b415f864a19047b6844d19e255fc8d4860f02be268c132835482bf19047b694ff064a19048d4844f0a7e02fe05f9289272903ae075815f07420e54576415f95760e2c55e40eb94d629941c48a6c81d33ea41b3810681772ffc0f68a6d073629a203dce391bf2392403d86cb29562c1456482ed155d025e30785fb22d647ec46440958c82183c2fd916b034a41142fc93a302d6248414b8013003e025449482231f160cd44028e290532205c5b28b7905e62dc204ac22f06de0d9c19a88050532205c5b68e4880ef005c30785fb0cf221b200bc017007201dc05d8035012e0254075815f0212084402f820f1f3e533c494859d109203a42898a96812b02ec04b8017007201dc01a8095053e057c0b341eb81ba091a0b3c03902ce19bc424823d007207ac2e890e105f5059e01c8237003e1a1c11894cf02cd0a7e02f84a900fe15944cd416784e2059c3c5845282cf212407440958176005c01c815f00ee005c04b80bb0ce646cc338805f007202540b3849e847b438422940e981ba03a20b3d20321c249fc7ef81670479025e00b805f0176025c1078f9f01d619fa107c03904e20d8c03e40eb80be00e410d912a812f005c01c8077017600d432080970cfe) (ReplayFast.packedGroup 6 0x41f204dc3670b8100ae03b8017006a12f4153802b0cde026c85c810a81370c8c94a8c8b0d4252e4548402b802e0a9c03b8035097a17ec320867f0f021de4383854b075e16fc2048d73006a12f400b808b09a601dc153867f0f0217ec3bc87070a9616f41d787df0182133c1c2864d0b820c8c7a392950afe123428e85b7092a026c714802b0722059a015c02b1cc2044c7eb40bb802e01dc01a84bd01760fdc061810ba35215142df83e50b79030e15385c106463ccc94a83e5205503067ba810b046102ee00b80770fbe022c2698035099e12f415383850bf619fc3c0877901fe1c1c2a583af0b7e22140d683490b820c8c21d8f47252a080c2bf848d02e6147424a809b1a56521c73c409b81362cb45a087d91609026e05d87db0faa2c1a03bc0170116134c01a84cf097a0a9c32085fd0c1e19ac33a80c1021e3db40748111075e44842de8bab0f464e5415880c3092a40dc16980bf1c5201dc04d94108223151401a410f8cea19ac00b8035097a0a9c3208545075e16fc20494b90646086411685da81873cfcabb8c1f0022006ca5f40c1806a022c06087a3272a152c81c40c18cd612f43208cb115221ac491a8fc8811700d42fd8641011644e430783f0811700d408886d5002e0a9c2fd84bd011619fc80c87810ef21c1c2a583af021e46a41a4854f0186146a045c0350222005c087808b087246a4abb85450aea0ebc1a480c10f4616d49ca80c32259030621c86410daa0ebc1a484bd036e06f2045c6d5054e0c5c04582230181044601a85d1002e00d408784bd0daa0a9c2fd81110cfe40643c087790e0e152c1d78d730b7d044600b8035021e190436a82a70bf6183c088843903561e8c38392130a960b1c71086ab062106ae6588d73152105f64688eaa8223043c25e86d5054e0c5c04582250426099c08881190b7d00ce01680330062321201ac035002e0a9c2fd86412366164c2ca916b272a22420afd087035651143ec8b48826717346ef40e394fe29d43e98a6c81171b54153810f08d100d600b82a70c8200d43bc86750cde1dfc04583c91e9208c465886b106ce0bfc13a408b802e0a9c01a86750efe19bc25e8641011649ac7b78409021e3ea4215408b8c8200d433780170cea1de43c084bd054e17ec658808b0e0e038c2a1810704d63ea4a919295091a159c24d851a820f12f48ba90a7046d038e0458017054e00d43c086750efe03fc33780e301ce38a43968b2d16060bc456240ff9eea3e9411840e3802e00d43c086410ef217ec04587070cea12f415380e303da08c48ba90a707aa150c24692610a35038e00b80350f02190433787790bf6134c045870719621dfc33a84cf0b823eb47a3820302e6150c60f857f092a08ea045c641006a19bc3588cb1002e1dfc33a87790f0212f42fd83eb0d1240641658f6723520d2438380ff0a9a030c246851b0ace15bc89681a301ce1cb45818b2f16662c941ab83ed0ddd00d601a84cf09a612f400b82a7070a17ec07186b70da21b54335813306520c8c7ba815f07660f1c11e86a50d4210047ee8f4903e638848d48895038a1c0c3a382570a6e1bc446d904502fa3b0c123808b14962b2c45f8acc8117058408385c9041e022c68b42478af629fa0becad914ea2cc458c8af314a60fbc068817c847b190407186d5002e04cc0af83b3078e0c8c33584bd054e07b48ba816e82bf038c36881331eea005c19183290cd61b5426982a70bf6057c35286a11ede0f7c0f98fa91c42060c12385b30479091e3968161086a041c1c08aca847b2b6410acac504f22bca0f9d0a717c2124c2a4854306921e94383415f81c61b440998017064619ac36a84bd054e19040f69175214e057c2f688db0c4e1a8c0f9947f28e107ce1dd81f303d244b4207834882bf038c00b82a70c821b54099832303da1b447ba823d1c52057c00b82a702660c8c0c1821507bd08f660580f5124a05841bc82ed2a1a1f2c633421583fe080caba8405089104ce071866b0daa1b4400b82a70c8208c47d4813306ce11540f68f6f03060f82107d0c10b924ebc6b3413381c6005c15386d107c6083c09985ec841f190407186d50cd6005c15382310da20f6c7b781ed067e042c7d49295041e130ca5c8e2926221cb420e41ed9f5209ac13a8eef048a1ad2099c183002d044e142802a820f0a1468640e3806a12f400b82a70c8219fc30780e306460864116810707660f1c7b685d5235200940998113042a11545d581ed046707bc0b640bf817e469a0f6cec3122a01da0b0ce150b923832089c441087e2eac2f68f490e0609342bf811325c2203a099c64119621d8c22f8348820f005c153867f01c608b410c8223064617f432084cf09a612f40838133042a3dbc7ba81ed07be05cc0b0889508121e9422e41618bda0584462823d11c108563cc879f272a46a401280c30a2e1b3a0f6c641002e0a9c25e84d3099e19fc2fe80e30646088c10c822d020e04cc7b781eb83060f7a0e6d385234e0b841778adc826732c435885d70266073440488050ae61574077848d080642aa0e6c5ed1eea448c714815f9d5622a418d41338266202478d880482673dd408d817307be100ca384107802e0a9c33f889f01c7005c153867f0bfa190426784d3070a04cc07180e91f52041c1f183db067e0dbc1b6817302361d7c0ab8909242608cc260848702be)) (q (ReplayFast.packedGroup 6 0xac0c78017053a3ea43d7864d1ffa042c124806911b6021a015c035053a005c16b80790056041c0338e291d6a3b4c6bc86c305722b72083c29d002e19347ba91b902c2042c04387af0f520cf437d8744810f3dd404381068217042c86741079eea1a2c0838579040205141014087810e06620b0c55d0ae61232043c1ed010e0582015c02b031f019c7614167866239e2015c0350452183c30885fd053a01e400b864d0e8a0dc41a0833d0f5e03f4015868b02370a64462402b805605140fe8eda8057071410085690ae600ac08384ef00f60d641c88e0e80f72c141cf8ae6806b046c33f860f00f201ec01a8fa50446019c10e40358cfe01e408d807b0c1e182400b818f00ce00d42038166831f046c00b8e2905ae02fa0b3c745044a0cfc16d411b8cfe183c304861100f2005c9cb811b04da3e941118119068a059c19a8f630625059e33f85fd1c921a2c5ff88c4823719fc30794ff00f2005c187940b02360cf42018745066a392442690dd065d046e00b867f061e502c9cb860f0c22083c10a409b892615842474079813610bc153811b031e01e40b382b3007219fc109862883cf07d40f34167813610ec153811b031e01e421780770072442a04dc2a70236063c03c867f0c1e005c04d8fa504460f6c20383350c9a059a04dc2a70236063c03c867f0c1e193404d833d0e8a019c0b3409b854e046c0c78079002e19343d7809b066a059e74782ab1d55026e153818f00f200e433f860f0e8a4f8400d913480f319fc00b93b30c1e18445d484b302ce2c54588807916022eac2a0809b161e003c75940798fa201e20c7c2a70cfe005c0c7860f0c2210fc0f5821104461952108c7af087e4e5c1088215866a05f2108c43f10be083eab087448237063c153867f0c1e182400b820f2312084416b811b087610bc8d48215046d046e108811a842b3b8c5cf84c08423083c153867f0c1e46243048017087e07ac08c861b10be08b4191929f05ba46a4249851721fd083e00b82a70cfe0854108842f05ae10ec8d485410c1e1824a7f82371dc613042498517041d08de00b8541054e19fc3078bab29fe02fc71481e703de07d40b5816d0a260392108c21502370a9c33f860f0c12184400b811b06860cf4315874505ae084439e8fa8842317f41129147286a0f6c0b9822d0182019c108411b854e19fc30786090c2217f400b87af05ae08947718fa504460f8c0b9873d0235089605f8e29066a05843a28199067e15742b991f4842b0a9c21f821503d710fc33f81eb061e088c1bd83da83d710fc20181ea842b0a9c33f860f0c1253fc00b8119042a217a08cc21304da3b8c13382250232388210ac7af05ba4a7c19f8e210a86083ead5870683bf083c0ef8b410f7e2d12107cb33165e1ef459641f3893a1c32093c17f0611043e38881268027004c08741098c1e04220f6c7cf0ff507a68ec94f680eb182403a41bd8ffa4582093c12716ad06de1748ad283574c4c9968569035506b64948643262605bc0b881e90357240c3ed87c31615059e07a84b3157d04f615385a2827300e47ba8f6723720dc403e4105820a4e52099c5dd2469041601c82710426173c1594087810e10640828c5f1ede1ee4630412b982e301c3dd8c14822700e4211410588320412088c75d0e0e14542888580821f145c041410b8ada453a083cb1515c62c5c58087490f7604f207ac495219e2ea2074c2691629005e1f580171d11026e58a8b1316221f2474d40838232154201acf7517562132015ca9915d229744218b20802f00ac90180e9002e00d43ef802b054e17b405d8083013603d413793bd08aa2b641fd821481eb0a9c118812b22ea3e841d983c7299e05ba041c02b0952005c01a87df01d202ec2f6802b010609bc02f810b054e17ec9da848d020e19fc07a86a3083a38a2085c02b00720a7a084c3290f021cca083c7810ef2531a07ac67f0d4203d2074cc770055030e01c80c180be12a47b040358bf6183c01a886c81771cb43a981331d45022e02f84a917c651ca041c109005501e61788e2880ef04e403c939b1df500d60158017006a017c33a84bd0c8212a45f180ef091a150c9ca87a506f900d6015833d067e12a4041402b802e0a9c2fd8641006a01dc05d801700ee1f7c04580350056026c06084550a8a2b0a015c01701160a9c03b802b006a17ec32080c301d2041c3378545075e09d411883290e0e0dfc2d441078cfe1e045de40e9854e152c1d78275020d030e25e801700ee00ac01a82a706464a54061866f0a8a236c35094b90b89030e03b8017054e0c8c94a802b006a17ec33f87810ef21c1c2a5848d0ace4d6a03bc03500ee00ac04580350c8212f433580c31eda03a42ee84550fde2b02074c641002e022c0748f6d005600d4153832301ca09dc2da81bb0d1d030e3358675097a183c01a80c30a8a4b2400b808b0c8200d408783af04ea0a9c3a280671c52042c0e6410f88121e9c2e2410b875e0d2471092170d561a3a061c03501861e7425e8ac08187022c00b8675054e0c8c1ed866b0c2200ac01a80c306fe4e52061d35b0ad2159c033868b1d560e44588406780ce030c3e887d7168d030e58387c91611030601585dd006902ee34287810ef21c1c2c68b5a805700d401585d080ef19045ad858d238100ae0458035002e12f403b87df017600ac04d845507fe) (q (ReplayFast.packedGroup 6 0x16845e1407b80f634620ccc5cb19c101ee75b8ea500f60a4c26c819911024b6c62588b1005e20a40488ca1193618640d8419989b200a462581298b9637a203dcec31d6e3a9403d810b801e3a2203dc10b094207143648465162235a403d80c7028614c452c9005163a148c45e8819108e1c740948ae700da088c557407b808e128436485e9165a06644ab84d9198234646d68e3d03fa012c1499041005e29ec8d1882f104e06542cd859f20124b74593807b1d8215242ac8be320d501ee5649005163a17f4114865f15ce01ec06981f114b1066625085e90886060c95c81ff22de55d40d381992af211cc2b8914a833312fc22891a9254e452a085c047094201949be81af097a042c0cc8531200a3cb4059410ba6fa4ce408581ac835f1284023847508e6184c08841ad8a9217a49428251203606b43a18ffd1252476c22b41ad901a0d3c405410ba67215249be85e9034a4a14aa2810b029e33b20d5c50f1335066625085e923d614c40a18be3097e1614861874301dd063e14293d282fb1ddcabd416d803e35820b0cbfb05ce3022085c1a706f6042a09fc13f1a190446032933926fa155c2a985590be6044415e414b8076128c23b90f3043e2b220a2c05722d904fe63e8d5e803f139c63e4013803e004a09ecd710273137463e41118a4a154c401875b022212ea093c2930d7a18d415c84e9177e3ca478c890b123a48249ee8695047e4e2402983f9227d046e41e8afc82331e245ef861308f1044e15b82850eda413a083c02d093a529a05fd5af0f521d7425d40af80ca1e3c26c85c9115e02fc9c988ab055e185c79285af092500d624081791efd00ae01a8ead005600d405790691a4102be00b802b006a398c0d280af1c8653cc75d86bf020e38541478547208e32fa083cbcb197e0a242a340af802e00ac01a8e63015e041c70a40af834a10fc3b980af199a0b24928410780621b2c142937f105e20a443488f911623b3426d863f056e0bdca4841058eda23d201ac0351d4902fe03286bf0b9213943c788b5115e4e4c47c88ab0c2e434c24984b70b5500d608280990d7e172401587b3002e00d43d795af1f46502c06181af1e4a02fc0078cb4817f3c94272802d093a003ca5385fd28de19fc14080bf1a0d041601587b3002e00d43d7940b035e3c94081c00f1c9503ae25492ca806b00d404c40c38f5e502c0d79488817f12747f64099802e3b0203cc28f00f101f616b8adc80f33c9c985407795a24102015c7b3005500d635f94b480673a7468c402b9e7a00ac03b80330072108487080c2805700cc01a802b017e005c7d181032a8601f43f58079028a3df203ec02b0cee00d4019810508c214f203cc13f007240ea01ac033005601f401a8271017e00e403b80170842053487080790206550c7d08099020e113c1ff811305020b64075411390aa05b2083c033005602fc1c29186813307d41e78faf089e537404c4035822604f401a407d80fa0416081802b0cea00cc29e8525085e041203ec017005619dc01980bf00723e8c0818fa1045e006c03e81f703bd040e0158033017e005c7d180e6817f02fc7d68138817f00e433b94ab1ece3dd405f40ffa8d61d3203cc0791cb63acc6b08d0f247e383a019c077005600cc07f82a70cee005c16b8fa3020e040c073871f1f5a3d9c7ba878501ca053c3ac81ab1bf103fe0198077002e0b5c0158fa3020e03fc081c8932a86077c0fa81ef286d03fe0738fad1ece3dd40e6833d023237e4839838e806701dc00b802b00660a9c33b82d71f46041c07f88931f42550c0818ea481ff039c38f8fad0f0a03943ac8757035a37e2019c033229e44cc644403380ee005c0158fa3006617f442a80ff020e039c0ef95430235041e16b8e29020e3ad207fc71f01fd00ce16b8fa31d4a00cc4498fa12a86049c081c1c503be01e40fa81ef03ee0b645a08ae714f62a5452c8103120100ce16b8033024f041c714403385ae3e8c07380791f5a3d9c56e8aaf039a053c69d94f314b200cca53806d194d042e0c1816c80ef00ac03b914f053a32243aa913080ef042c14e802b024e01dc44e817c80ef0a74332817d0866111403b4127853a4e5c0be410b853a005c0158fa30216550c449814b10aa049a0a5c02b0216224c21f9543002e3e8c7ca81458eae049e0ef811b83ea08ca085c01700563e8c14e810b01cd04660a1837682173eb48768f66820f3b24971953e81373a0c04d8e5e81d738e40078e2b19ee38dc7808d4281cb4e14072902f036d039658282e715b9030e7148e9b001e34546b293d51cc102fe852814a8137344c9ea8d6280ef09bc03b910a812b003c74d402b8056195a03cc6cb0d7e389a01ac039237244d2015cf3d18ee005c03c802b006a0254140829d0a82104404d8e291d9e3ad47698d79199e1364361804b0749026e0ef81e715aa07bc09381fc812b19fc304802b00f2005c04a8f390866046204ac01700f200ac01a854101363cdca4e80bf1c5237e40f380950a2603aa04dc02b088a10cc8d4867f0c1e01e404d822d04320d347c5409b8056111421991a90cfe182430885fd002e01e401a854101ca0c4494f8e2111b6123c2a484950a42010c0ef811a806b3dd45d586fd0c1e19fc14e80351e6e3ce431591b9013500ae63b802a810f421425d403581863e9425486fd1dc64ed2015c03500f2) (ReplayFast.packedGroup 6 0x128481a85450bba444400880691e5618ac23a8701097a3edc2de81b30f5655dc9289022835304fc77e90cf115e522a0c8c4cf037904ce2c88b9d124204ca097d189025d063e00b81ae826b1d9425080470c720a349668905105e0abc804865d0bfa401423a8529097e1ac43578623026905f62508be30bba151488888850c4649443ca8df482db005c693414da22201a4795413f80960b04984412785361c5a04dc0171ce901760f8909c80b71644a72402b824e355200ac0c300764384061802b013612bc0a685e9007614d400a805d00b648a40d481a703c60732061c0c31c2d04a60948d48827b13640b64139856e35da061c0c325ae195a061c0c311fe195a061c0c319fe352c09c80551cd104e675280c31a96137467f801718fa39d2094c0551ca5030e0618d18824f3a2c9b288271dfa20bc47c8869024e3a2a061c0c31ad248fc76040c39d4a005c6b480310ca63afa04dc6ed002e1baa029c13d105d00ae01580c322aa026a015c09b0186014c901802a8137026c1088e0f0137030c21080c3002e014c015918f01361b2c00782d715ba0ad415b8d5a8137030c029802b231e35840618f3d00a600ac6878f3d231e015404d40c38186454c09c8129035d04e675381298186187409480c3007604e487082108273383c094c129018600ec7dd90e1001e08640db4129818600ec8708fbb027d030e0948e251d4a014c09480c30f660a943c380530d8a0a94ac78df8825304e47528129018504e60618053054a3a9496b813880fb34ec03e4139801e1b2c3d9878716861da471940c3818638940618dff018633cc752869d0062014c00786c51c12480c70f85c9051a3152061c0c31d4a014c36580390272340c0078e51240612a40608e6f261a095c26c85c91aa213cc45a813d90d2063a09cc0c31a4e030c9168ea500a604f438792030d960a1409c413d801e1b2c6ac84dd26964e8209cc03118aa172476540c3818604f468040c3829a3a94007813d035a0e1402986cb0272030c90184a9261a3534626802f032234ba061c7b31a92463ca968e4d018652d4729413982723a9209ec13d245a3a9402981c3240634842e4817c838704f49168ea52432003c6008cd2827b3a949168053006231340e192030279070e0078218835b3a940d6803921c2040a0d6c1ad052248c20d6c053245a3a9468c86cb1ad200c40078c551d12480c21a419f8f0e325c3c14095a9ba1ca413f405380a6067c75292d70129014e02985e30386067e7528053035a067c210918f2406003c00b8ea11c52342c72a923f1ab9067e752800f033e0874029419f80a606b40cf84af099e00ec23a86071906178c0a6912f0f361dd440188090e8610dc864915a833f014c9018ea5036e3a9400781ad002e014c8c7819f03fa07fc6aa84dd001e088c84c814d0bc606fc0d49545051e38ca111c00f1b42463c698923f1b2107fe3618e9883fb014c752800f035a005c8c781ff00aa355a0d6c2231d4a014c0fe805324063a940078d091d4a003c0299203231e42a40d6422380a63a94007821da406382210cc1391aa907fe12a8e5283fb003c8e34127824e3a320e1c14d249d026e00b809a8307060c0ff413f9d4e383473e8d5f09c604fa0cfcf5300a5067619581c280a7083c831805282db137418340eb8d8639da02ac2b909d218fc142876d120a20d40b64053841e1084029819d1a5612a41078e29002e4b2c00b8e791da648fc6bc40539a32385c10785e9002e0864107819d1d4a005c075819d041e399400b90e31d823adc018847b0d86136c0fe808d299220bc413886911f23bf471e8d691e32482414782b900aa014c0cf85a127ba1a6434b88790be2239430f419d841e067432682ab1d1106761078eb50bd2005c0ce82198886060c3bf8809228e0a9c1ef419d8432395c00b905f033a343c7078e7f2556209c77e8d5f123a3aa210cc17f0bd2053421342159e9e0242109c05f0ef908460078e08841f002c70b41f7892a185c9be41f5852648ca0f3c5cb03cd07c68fd94a1114d07be62190f483db218c47480092a8107ae88492432921002e0058ebe83cf0c7ca48416d80023c62094d2d7035d008e17480228017002c7328ea51d6e01340b68d69025251b20b6c04d1d4a05b40f58cc103ce35a20f5c00f25ae3a220e6c585039a160a08dc459023644220efd07b25850736287808282db3a940858d19039a05b475b84d9009a31f46b441cd801633fc0e6816d1d6e002c26c88ff18fa352a0e6c16d1d6e073402681df191a33540f3c49d1801077e36484d90526151c66041cd801639920b6c00b1d6e396c026816d1a1d06c60bf81fa835f003c74b414b879e05a203dc5cb1bd5002e75f8ea50216002c7528eb700f613642508eeb0bfa1b241438f0d11d2216c6b48863056a4a4203dc00b09a206bc761400b9a323a940078293001601ec3648eb709b2052c6f485cb271e312c458802f1052024409684650ea236720a5c2931d4a01ec364805f094646b4889814a80173adc752807b001606c40dbc00f1a0d002e0d8800b257605f6a368cd4801700ec06082710d92136468f82872576335401d80c104ae05f468e8635110e0ae400582f5245e219c2cd84b88363454c7dd800f09b206b663e8d5482fb12bc2e3805f18a21234abc8543086e1e7c0be957b20ea0ab43aa8c1b0812))))) (q (q (q (ReplayFast.packedGroup 6 0x12549be933900ca03fc364810517c6516c2a48eb71eae3c3426c8c4d0eca17f46258ec3200a171c80d85570391041603e8033026a010401482df0c9a13ac374945b041e313475b40418082346207fc10502220104019813500fa03fc458882921d2300466b4111820a043e0208033026a01f43648d19052600a40df84d928b63ada082c041006604d403e86c90c9a13ac08281078082041c0148d18820f35a40208033026a01f43298d18820b125416f806512124a1499c937d287a094408b94bb279a0abc16f8105155e548c7a38ffd06ce2b9c52c8b41160a3e14087839d04424ea4672410580da29641b4837106c62c145a08ae71f0a0e74989815714f50106020810a81ff00cc09a807d0d9213c426e8d68808300cc732813d008103d626893d08083042c0198e6501ea13ac03e864d006604d416f86e9008213442508475029a083c7608033026a3adc6b485c903d503d6275807d0c9a00cc09a82df1cca0194374804109a2516c250847308ea083c99c937d0aae14bc2a981111e5a3cac05f8f25067e41a49e893f501fd028e0368a4680fb003c03e8cb7001e01f474b8f3d09d6005c007807d1d3203d48678495006604d4007807d0146342207ac07d006604d400784eb19fa005c72984db0d860b7c07a94270c9501f603e8cc081930414064407d9d7e55b403e40eb856a04e2057c82922fd01f603e80331ce901f679e8033026a0b7c057807d1a0618846a882b50342410203ec033026a02bc275801701d60b7c361807d1a760b5c68084db12820a148c18ab70b0e198c33984ba81d70b7c69d8d531a0a012c98480290fed02be01980af1ce9032626d86c301922102057c03309d6005c73b80af006604d408384db092a4df40758d00820f00cc09a84db10823402075c61700522f62057c4eb002e00cc0758134806733040198107093a02bc6008ebe820f00cc05784eb05be01346b4400b85be13ac35b86cb0015040636184db07e600049564079882e01e2057c0af1981032624a937526f902be0578033005a1274326845909b61b0c9988107255a22c445a88f90e3218fc064850b0971032615b80a4815f13ac04c40a58c7612e434b86950e9e17bc8a240a389b6210203dc19b251e4e3a019c0331c2d00f635f8e9a8067028c019803d026a003c7449069014a12744848195224a3cf40b98eb91bd601eca2688b710a207740c281231b5d02960078db71d11028e01e817d006600f409a80a3014a049ca79849d224a0a6c0c280af1c823aec6f68db10516172c0918abf158a15d452540afa24a0a6c01f802d093a18d435d9459020e22c445985fd10ba20848bc80b301620abc0aa8025040a38f4145827a814b00f40518033026a127400794610376414448480491bd23a3497f8d9c814700cc834803d814600cc09a8d69093a012c01e80c9015e137400784eb002e00b424e80a51bd63a2c6d78123268a49342e3813e814b012c26e802d093a11646f480a51b5a223c71f8639268a15140ea881c814b13740078d9d02460294983924d04e60abc0ca81a8807b012c24e803d031602ba01ec4dd005a127492a8195106643ac08e8835243e00f2057cde92b263ada051c13500660afc24e8d692b42012c0e6926e806704d40198d19195a06b2019c033014604d468c8ebf1d82003c744814f005a12746db829d1bd206bc0de85fd116220a444c92ab202205cc0e1810117f236ac0578db2838705e40b98e3b03d202bc05e8e490dbe10c20ded44d1d6d06be0f98eb6829f3b040078e8909b61274032935929f24a14a7a8445055e053c0d794f109e222c445a882911f24aac0b982031112185c31f8694835f0cfc1a085e90e86078a019c033026904fe0ca9518814704d40518cad036d028e09a813f014632b469440a3995a13ac05194c319c904fe09a8cad1a5204d4656849d28b222bc77e813e826b385c09a8cc0814f510c05341ad89d6005c75f413d8082134425081af035a3baa09ac135290a399209ac13d026a05f600793c31d1104d67328d19027a04d40be41a987563a3a0becd6909d6005c30284eb002e3afc26e9041104e3bf4875819524ce0abc41488b11bd2519c3b38650826b042c6b484eb002e3afc14684dd094205f40148eb70e723b0c36c844b0bd204d4abd413d9cca042c09e81a928b63464a618ebf099e53cc03284eb09424df499c85490a8606f48be8587108a04bc31284710c5e155c2a98559067a078c05d81c31d81078e36f851e838746f49f8888f0c7e43bc4ba918083533b0468c8029250a0abc966882f105223e4458927103ee516209ec13d035106461469020827b04f40e181911d7d070e6b48d190dee3b0209ec13d035306dc0078e8d1aaa06a437b8e8a8353003c6aa8e8d08de1adc0d4413d827a35a468c828d03c504f60e1813d1d7e07c4a788ec083e312842678bf9133a181c322912f23de472c64141e3a082209c77e9267039b0b0476041c39d7e35a40d48ec0827b04f4ab68e451d8a346c6b58029203901ee03d8eb88333066468b413f9a5204fc66b417f8806021a099d47d026502be18e86bf015d03de0bf8143067607ec0fc85e90a2640ec07b801111b106f6267864522661e4a0d6d0f90c260cda0bec17d035904be267860d025d021e1c18761010d0536250814d206906ce7ef819314fd06be250876e835b) (ReplayFast.packedGroup 6 0x209c77e8ecb245637a2029ce17240631f42738eb6803f02ec045801d00a6041c08b9203003e0412029c053002a480c0968127024a04d480884e70336489a029c03900be12a4040825724060264107805318d5084e34d84c68183444463895888177022c08580bb191e330c06081dd899a03fe2f393688183129426692df018215142ec88f122221adc35085c3194a32846638195293d030625284cd25be32946508cc7197e066c20f81f881774d7c68c408b8116528c660408b84460074901805f04de00e425492a918a2084c060808b17c64ed48d685490abe047407f807d021e032403d80bb051a05d40ee42238446528c9bc8c8e84472f5400e420f8d6e1b1c107422189c6116c43d86332309064631c819083e307c46ff421d803e39b2057c02d009601cc057881e8433007c66442119b7a4f546ec4205838617e2101c6db217504ee19a813a8153139c0b68efd115602a42d682af0f1a48720ffc641002e0e9c87341fda4223a320fdc6d70bbe1aa20fcc6c7224d07de43382f483e72a5454182f3151507c69e28e4a83db3a449e28d2083d70a1c1d241e9883e1b1c37a41198a4a04620f3cd03287e34b20f1c6d70f3a177c40441dd83363e0404841d580023622053ce19000313a41609557051a001400080a6839705d406441c99fa6002a0e1c5930b2a4e5442a41bfa1f223ba0dec591124621f20dbd1b121d501760c3805c8233011c08c41af8e060cda0d6c33f29f904e609c926c8357164c96941a9979e005a0d0cbe5002d066609c85d2831f56b400b418b827217420c2d001002d05f6781801682db1b4c00b414f8a4a1e0a0a6c4bd09fd04fe1608906827b040c055810e8273132c00b400b801638e209ac00b1d5d04b60058de2824f002c6d341258016384208bc00b1bf904460058e12821f002c753410b80163a92083c00b1cb904160058e588207002c72d41018016372a07ac00b1b5103260058da28187002c72f40a580163aa204cc00b1c1d01f60058eac80f7002c6f0403d80163a0a019c00b1cf900760058cba8037002c687400f9abe002e27580f5002e3b0400e803d00160324085400b803a002c018803d001e13ac01982df002a1b0c26d801b1a72355c39a92031a6a0c2c6b8400b807a007400d800b1a9e032403d403d80661fd400d803300d6146469f401d8066346400e9529021500766b4801b813200f4019801b03ce436c00e801b29de01f200dc01b1c2d01f631f86c30572116426e80f50c9a4cc408083f3116222d400084b911f2529c28587190149007600d803d001600cc700807b2406079c736401b820603d414e803304de0284275807d0196125406190cb1eb6006c9cf8fd30039030e03e80a10206032c07a8033258200f40e293f12556209c77e94ef240643ec0cd8eb6807b37a407a800b09d600cc061829d04de041400780392b06438424a9135007a4bd402490d1115e1b3418641058dbe491204cc4eb013203d2081c033242a03d607a8ebe81ff1b647a09177101503d601984eb00fa48b46b480ff024e03d475b85cb28da385a07fc4eb0066044407ac03317aa042a03ec00b1cc901ee081800b89d601ec00b8127020a002c01980f500fa041c07f8015022e042c25193871d724e3c4588829202236bc142852d024a024207ac0ff01ea13ac03d80171ad5041e01981072576043a093c0332406042a08bc03309d601f4088c0151bd103fe019810b257600cc085805f094603d48d681110d92041c14981170c72480c07f8d66822f00cc275807d002a03d469b41078066042c03d810701ea3352088c07d01ea34fa087c033036e2f740078d5701eb13ac03d80170066043c08880f52406002a07ac033021e01ec08390f304ae049c08b811101ea13ac00b80330e6a0ad414287ff2751041e812862300be128c083848c824f01ec27580f502d9045e03e84eb0066005403d80f5002e37aa088c07b00fa13ac07a80171c31043e07a84eb031e01ea07ac4dd01ea31f4082c07d1c2d03d608280f509d600cc03e80150216480c0cc8b8e820b01ec0858033204a188c02f84a3091a0414083c4d11dd64d5430981ab066e0cca082c10b09d600cc03e80150076480c39a927f0332064c7ef8a74817331f46de407d80fa06b403d407d80fa02e4083803300f60444137810b09462f8caac81051bd217f431c828d021e1adc3628ec30d7218c2087c10f0cb1044601991530215043e26e88f3201220c445a92b30122072c27940b980662f2c6b4807b021600cc02f84a3020e0224275801709ba300c8a991ad023a38f46f4812d02f220bc415882d1052205441f884f11621d9c76180b903ba172c86d40b98c7237a413784a300be123401d819503363adc2a5805b06ea4ac413e8005040a0abc3938025205a36b405c86132119041ea428d1881ff04142fe905c80f7003c74480ff00f501f63fc803280f701f403d8ebe81ff4554019407da2a600ca03dc07d01fe00cc083807b1d7634746b68ded2b424e3cac688b100024b3a03dc033020e01f407f84a300be46b408285fd00f6043c37b8d36821f1aec31a810f051a4172087c6f71acd01ee35d8d1719c201ec66a410789463bac2489354820b017c251957c81ff4aec019407da40600ca020c2b503da3c32019ccc1006639940858107021e01f40198135008243a441790090052)) (q (ReplayFast.packedGroup 6 0xd400b813d004500ce07b81a7034603f2011c01d00a6008c0548102804700d40298033003a008c6578077094a05f46ff810725aa399a03bc101020a026ca3394eb1069014e011801d006a042c25280a900a601dc0be8ecb1986139c70c8285056a241a03bc01d021602a4019ceb71bd200d4019800d003a042c05080a90db61294273819b223605e471e80af2931014e01a80531bd2012c146918b1d6d014e011807700a600d203bc03522e2042c01a86db001a00cc0508eb7033601dc14a80c11c7902be25f84bd017a061c84e8109188613d2019ccc10047007439a800c803b008c7278035004600740b68e7500664f1436d8e008067040c011ce89003a042c01a86db02590076732801d1d1100860bc911a803b007401a8021092a05f2010c641024d00767328117006a00340a68021003a008c3b88e9680473a242f38089004631ac4138efd114202ec908803304424c9c2d281ec8067065424a84ff097a440a011cca7093253ac31e4021806a008400ec03509662ea45888033021e007404c80af0526008a0a6c117029a05ee6078014829b00d408b814d00433a2475f828d00424c2c05d88268043385c75b80211bd1053608b8035006608640874117806a028408b814d1c9e045c0bd818f0bce141425f8507092a00340a18eb1014200d40a6819719662bc4820418f827a00d20bdc035022e303c09e414d8156032c24a94412699045e01a811702f60534081818f104e02ec727418f9cce062ea738cae82f700d40a68e890142032c24c8cc0829b045c09b810a822f00d4006817b03160534725818f032e045c4138efd242239b40cd8dd0832f02246c9418f831e00320a6c0a10196063c0cb81c3051a05320e1c9971971065e24c8ccb1946332465582952639063e05080c0829b4c2c4138efd1d2205346ed418b81422ea4065810282f7003486c810a829b519c65a4117a0822d8c048410986f610240b440c1817a010c0c38327114e534c02e81310ad60532054c5d9018100d668c800d251a042a006ce65001a062c01a8dac80830a740e14035806a02a40068017099605b408485e7031e1a9c24a8e8902da19048c28041104e225c1f492aa8213012c0be849503b902a6006801702da02a408b8d18815300340548641002e132c25d816d03cd02a6672800d002e00d4091804102fa00b424a84a5040e3a1a020c16d0c82010201ac0350316003201ac0a9001a00d40848017099605b43208c0f0bce063c35384951932049e5eb91850502225c3c881a08213003400b816d181e045c64240358152049c64d800d002e5594258818f02f6190426584bb1b5635f46d98d9d006a129c6288d8d0aa61574084916a82f700343208017099612ec0b68dab1afa4c7414081c2824f02a409380a91939049e006816d002e12c49638cda815302a4006812702da005c2658c0f0bce1a9c78f817b1969049e054800d002e05b46078117191902a60068017015217640c240a9801a005c0cb81270426063c6f4800d2022209c75b85c7002e132c320819b076a02a2093c197001a015c00b8127096207aa093c01728f611ec108805722da049a109c4b1094a32d2101c4b11981079e15481c2832f003400b817d09623cf46464117899a506205dc1e7022e131405d400d801a3992083ce6328ce3732006c00d1d7d007e75c8e191bd607c4763400d9b5a041c00f800d021617640cb84a50a8a3cfc5f188852352494460f8df50b061c141b291b8832f02ac74493c51c2d007e085801f020e00342ec80c10096065c0eed1631bd1065e24c8e88820f042c006801f032e041c0ee8d18820f17640258d190406178435b86d71c2e3a2476188f709c6041c71e4197801a042c0cb801e818312942a280c0832f065c25291110bb2346426682130d4d065e2cb86891d12065c6f44219a78a02620cbc49909c600b40918e3f249a207c40e819711323bf4450846d08d63c1495e8b5f0bfe0902006cdad001a3ada020d55d0e49003600f804b09ce00348b6917118fa385a006c10b003e346402084cd0096086483385e70a0a1adc70b800d1d8508660168e171bd2081c0f88495041f4b7c7614041899a00b436d9457092a141410391ec801b139c1438ed9001a0e94020858b0b12106420a86010bfe1be20f8c1230336519c8d78b9683d732848b68cc8803f007c66041e78bb24e0c24a8116820f10640f5401f820e007c73a40bb892a461200fc01f020e079c10c81f1020612c468084cd2b3e140c96f86b71c963bd414084e31cc639ac05d8dfe83cf007c08381030d121b6c1078d991ca212c4607813700ae515c6e98e6f22da079a107c01f020e040c107821998f6040a107c20f0db604dc72781c5154a015c10c8d9503360a3410a4219a2da39b2107cadb19fd041e6d6801f020e3a2209ac6d726c50496743808b1d1d041e083801f02160494096d3d51c2d045e2ec88f1097a12fc08b4127a7aa3852092c12522e2303c6f941259d12015c8b686db026e3ada083c10b003e34640838125181e37a2092c4cd0962567c28085c71d1241bc0b984cd1c2e3adc9e8908b1c79045e02b84e31dfa22849088f05032a0abc241410795b6346205dc41f0de9022e0cd951c803f007c66040538432329a00fc0bb0116007c73a8dff2406087200fc01f0176022c0298e19181e480c01882b526fe) (q (ReplayFast.packedGroup 6 0x89c08140058042303c002808b181e541402a8046800b165c000808d002e541473482b92b7620d4414885d0c7e0a1413d80050ed6024a010c0452a0a37fa000c09b00023afc010802b2a0a0232015c02b00d2385a022c0071b0d00ae0228021014231bc01086e1008a132c660804b013613a4050805d00fa462c0cd8281223605cc01591d9017a01ba015c02b011b001c6d6402b9982026c274805d00fa066c88d817300420284015407d8042028403e808b030e00aa045c0071afd01f6022809b000e01f47e98d7a80fb01140108cc10136491c05e86e1099600a40509041011a0a040b9806f80fa2cd4037407d898a1432037c4cb0d021a0c8cf85952abe3e5202ec04500de1164660809b09d2001c050863f228220d425c858700ba36d2037c04501363f4c72140459982026c274813f198200a404d80450042001c050817300de365c015c0bd00860c9c21488a729a604c4015406f851238b2034c05501350086010807c808b491c04640218136001c0648021008a040c0e4800708520322010c00701923304014804b013613a4050807b28ce066c41a883710522084010800b192e4104140805d29a6229c2c98533023a1c1c037820d27e5014e000809a805701742b58c70803b36e4003c01d014e007402980170216001c063802b0a8a17640458069097a16f420684a51e7e00448888545012255dc9ae8f73267501a62528f3f00d244442fb84c681171764a8c402b8116005c766804b22da00aa00ec0171d8202ac003810b003a129c2af8a60803b001c9018689003a000473a802b2022209c77e80070216528c057923f1c2902ae92c8006814f022c6604091a3ee1232045c08b005500760858007094a13240e3801d0aa6140200ec0070216129400e404f802e3772023c00d1ba900be2558046800f001c015c04f1bd1001e04d810b012213240158007014e00bc3708ce90002330a053c08b013500be26484ab11e1001e0538e870336042c04884ab013613a40ba802f202245b488d882b0092001c65a883f10e600ec06c807e814f026c0a280a700023ae2053c0911736042a048c0a71cc9022e160808a8057029c05080170056024401580a702ea45446ff402b8216524c01580b900ae02ac8b68e148057005c085802f0142381c5cd802a8173005c0ba8e1b22a23a32055c2b90fe5029e0539011104e3bf47828465001a0732053c0a708ca003474580011d19029e0559011104e3bf48ff80b9014e4044415882102163a1c70385d90dc249a409b84951c7e32d205cc0ab2022209c77e80af858248aa055d011104e3bf4232800d0156066c0fe40ab814e40444138efd08ca00340858ecd015e02ac7058fe11e0902be232800d256a3a62055c6e1026e3312053c2b5247e40444138efd1e0a11940068e98811713a48f0904c81130004087404f8216013c045809a809f026c03b9141011201dc41a8829014e385c035804f1d7e02ac0c540a78112029c02780011d7d029e86780a6808f011c0df852919d502a626593768137005c7604091825237ea045c077050a012c9628f188113022c03b849509d2024404482b9002e02840658fe0812312ac732408b8956005c24a808b189239da045c4a50956005c73b8017092a01dc71380a11d32138c0758089805e41347f88835105222640a092aa80ef042c6078cc080a7005c662404f8dc2510201ad249003204ca019c091003e20ba011c3bf1739007e15b86bd201221a440a8f0f05ea3c4c2fe8c68802f003400b955b0215005e00b800d2926042a00bc01701120034085950527e200cc6f384e70066003408580170046074ca8284ab006a32840be80b9003d00d60118017001a00cc0ff80b91bd500ce75b8023002e003408581d32a0a12ac01a803302fa007c6614033801a12ac264803310e500d60cd84e7001a074c146911b01220854416884f006a013c663808b1949013e26488730a5214bc628916b211d00d60928e06804737a408580171d6e003426484ab0db613fca1f950509ce066c88d8c9b22da012402b8cb5091a154c00ec04719d5005e6f4800d0216541400b801d001a132468b95cb27a2390a00ec01702e6003408581d32a0a12ac00e803520de4d5477585290046014c097801f803e36ba011c00d02e6401c14084ab1dd617f4837819b03a654140119467106a20e47f1884f00ee106c0278db302ee3922027c5cd03c2048c6c1804f1b1901de00684c927a1008e1408022806b066c00681d32a0a336468f8cef03e2107c64681ff03f2346a00ec017001a042c25594572a0a4fc200bc00d021612ac2648017003a345c9aa80338a5214bc84684bb0b2a06fa00ec00d03a6541425584c9003a515c9aa8eeb0a524f4420d8033006a014e0978cc28067066ca338033107236cc42781da806b19343c38453198e43146544033a8ce20e4427819b09ce173404581b70246360a011c4e7198e07a4652401d8336139c66c8d1f191a173409181b6802f003408581d3095650fc0ff80171d7a345c75c8e15258e41bc77a801d0d224f940e790c51c85005e006810b10e614bc29490e703a612ac00b952b1dea15ac10f8084802f0034a1f84c9002e06bc0df401d831241ba00bc19b1a3e33bc683951d235e4842006c023003a003400b85e7028652542529579068203f200bc01700460034019801c802f) (ReplayFast.packedGroup 6 0x4a149dc830306020d34078837281230d248da8371012102a604780ab003601043c380a70f5e3b0c71e8eb71d821da405440a394de028c53140a98f1e2d2a046c00b0db64f0c04640698016006c03d808f035a1b8c2f280690151006e00581bb00962e742ec8fc1016a1d7c166801b2a9502ae0208ebe811b002c28284bf011e06b416686b1011a02d431681bb276102962e691e680d3002c371807b011e06b41668f410149006e00585e50dc601ec01a81bb173a41446498fc100d202d40ad83c30022006c12f40a986923d043a1914a814f002c0d686db27860b3405a94550c5a1c043239496814b099c18a409f801600cc8a3875d02e1024e00583bf00b902467ef8193013d01ee0058061036a02c2037cd6f00150126265859500dd0106005829d1e3e51ec2ad8567035601240da86e10996023c0d6804104ce12ec18b864527924e54118404980162fac04784cb01620064024805d02d205c42628595001605cc058801105460064a3d84951e3e1b8426585e70ace12ac2f285750ae6064c07c8b75250e1a0c33e807b050217f40b38d2a8093002c04786e10162018404980a501220a8400c947b092a0124a7f867f02d617f40b984ab01d9012600580a5011e132c37080b100c2024ca3d8f1f0ab62f2c660809100520a840248019092a1e0404d831704ae159c255864f0bfa01cc40f8899130a39aa052c00b099606a404786e10162018404980bf003202d405282a129fe19fc89b94ab05fe0cd2052c00b099606a404786e10162018404980bf28f63c7c00c809b014315cc073409b8772052a049c2671fa9024600580b100220a8c68c408f80160b240dc80b4811b002c16686db0d5d022e52c8a4f05e62922025c04b001502269ab800a810f220c17c89a880fb0a4c47e407b84720cd201ec0b1016635bc167803c80f306940c1407583821e84a6a406f8c8a12ea034c1bb1f82248402d405f96064f9453a405d810e06e420180b480af179483c4055850a0adc02a4035806a002a02ac76d03ed014e38f8782809f18b4359404d898a416c0d28019016a05c420191ce809713340dd8b9d298a05fc05a40318f56070401840478992569a022c12b181a1f1c610403d815a1fb40aa824b004900e620582388067498c3d88031881602d2015d0690015007e394814e803b1bfca9e401b8e86111a00ac287003d001e3638190800b2ac41768aca8007006400880f28003000c70b80010a31000e66080070c9a0014005801d245a040c5ee801b056e0b7c00e864d001648b408184af002a01ec02c80390d7a18d43b6886705ea095c7ad8e730192072c08e900b03ea00cc2fe882b063211dc41f8002803b002c01c868900b2269c98240079982001475f810b0016016400382df0d12414c4d3943d23fa0b54829825104960164a1e84cb208e00e479e952500ea009400e82a702c612ec3338663046a1754070905f02aa3f7c5d8401d80722b2411786870cc21cbc00bd16b0975001e16f8689000e02dc35b810b001f132c282400b800235a2003c6c1000e043c2f28ec6800f042c35b84cb182100160008281198200140078ef5050a3352002c005050a0a040038ef5163d001e14082df009a043c08182931e6a006a002c2850502023c542801a8003042c00082df006200ac00b80d5007a00740258ec11e323adc31a80db000e046c41b85d90c2e1e342c388a5000a16f40058e88803b0074660403d821600c475b94931cc90076085801d0062567c75b40018002346408593791c2d00c6085801d251a00c400e810b099a41540c08de88063042c00e93791c2e00f401586bd2b760ae441d8869122600c471e403d8216007447b80171c36066c0e2810b003a36b42cb8e4102ee105c01e8cc520de005c05082d7056a2a1c0f78ad2807b066c09190b728cd00c600e88f7021500ae15f801d80023462006c58f0eb612ea005c5392579001e02582b927750016252911080030014000808d0562001c014810b0bb2002c265809b09d21644263959b0152065424a911b077a05cc08e850d033a4622003c005000e3274006810b0016001400080a1015212540658005013648fc653400d821654140028cb28017014c75f4005802e00140528005000e03240a388a7001602247e9842102050016002800721b236b2002c00d00be12a47e68004801b0074002c00d00090086062916b10010036232800d000e36e491f8d86803b007401584cb096230140bd8005006248fc232800d050a4f5471b8465001a4f5415a804f00f2008435b88f11d2900c60158c0502f600140188465001a37e401e8e0b1b86138c02b828902f200848d18e23032a011201ec03d1bf101162ec81bc807b3f4c002402b980a0014232800d001600ac7e98110805700c4232800d247e104c01e401d80560a3470c801d247e0012015c01d1e020012010d30b104e3bf4232800d263a48ac15a8e0a803b0074002803108ca003474c84131c4d007639a800508ca00340038021247e1194006801c804307546c54005800e0014010802b008e541487388730a5201146c2825d03a9011e700804580aa0082015c103000e089c0644021802e001c01080f5044e030a010c017000e008401584cb002e00146748e708057005c002802b1ce2381473d9203278a394a015c017000e0086a828db8800b001400380c9000a)))) (q (q (ReplayFast.packedGroup 6 0x1ce23f8637190d001e0198dd3000e375a038c38500560dac1e283cd14b6293479d8a5c80af0914049405580c6016494a90a706c2024a015c11b0185007608d80568013071403b800900560152004c0091d7d00060008ec08013002400e8d18801301dc05d90e9105e23e401a8eb70012126474485e701ea04dc9f482af0c2e1a8c030d49b1d81002600482af005b029c059400980ee02ec14988130bfa43a44158821105e20540169205001201cc0388257023a179c08880a7237202cc030820080ab346405d80d900aa03dc265864d005a179c07f81851d323b34142937f09be3f5c7e88883104e1c6412c88a119ce4d9a02ac0f701d6015207bc4cb29ad03ae26586b72831015631f90270c9a00b422c828526fe1db402a8113056e3f5c7e8882f104e207c12d82590e3217f440a827d04f60f9c004820900e2180c08e88d501d63b3c43b8419023e390c0c68db481d71394130881b2305036e12b811d1921036601a8de8814b020468c409d809e024a040c01d0215010602083ff0259007601584cd20ae006c02c80b50102080c05880ef022a4b1c0ac801c8133027408782870131027605d8287014a0a0405d84cd013a0a0c37940a5814a0a14052828d01b1034602c80b5040630f404f80b08103016405a8203187a04f41228080814b349c14380a4803b12ec00e869f01b5033e14280c7000201ac5678ab514be0344067806d16462bac58b87310ada0cbc1e980dc81c303d4351813681ab01ec07783488183237c453820b236902ae5aa8b5305e62d4202dc0ab00b502fe19f833d01a902d602c80ae813f0204636807e80d701ac0a9409380d602d203fc07f198102060408cc0810b02146604091828e330201bc0371981016602c8cc0811b19dc10240238046064a020c3430081016e01a805a801b003405f40838fba4e9a030c061049d01fe02c807e81030164040405f8802015e1b380c280631264a7488a3105231ac68c84cd003500360068030808b16c42da853b016500fe0a180a7036100f638c805109be4d9c23f887b0bde162c643403ba62e502c05940338182005c04c402f82da04e200ec1990279006e9eb8de91e8a415c9e8809300f6012c035801d005e011400d81510066046c0924033806604ac52781231b59006e035807b005e3d1482b809327a2006c0938ef9009e03ac01e401ba0ae3d1479e93d1007600fc03481150035011603d806b02a631040978371007900be01f80f727a23cf42928bdf0f0e1e242f281150e7e1bfc395855100d215fc02780e0803b3d1482b93d1012601ec025803f01ee3cf40358017042e08a4382801d010600ec0178153025e0dc40ef803d807a00ce2f281150066201a01ec03903c900ee85d92c70bca15cc01c80f30f0e04ea017c21f0126005c017861525861c8400d85e50afd00be04985f520f612ec00d815902ba179408a810d0166027c28081330a5600bc721403380661d6c2ca84ba805f179440387430ac2002c547806300dd006e0b9803901e604ac04884fd00be2c2c2958c951611005e00b801b1a3213240228611070a046404681c51e6a08a402e852b00ae031200dc4c900364f4471e401b9a32005e26480450c22182c309803b198217f475f80bb00fa00bc7608649002d002e005801b007901e603c800a806700cc005405d80ba002a018c0310015017e00d805e827b006c3f6800a826f247c005404d809a002a03ac0750015008e011800a8267006c882412f803642f2096d089001504ae00d841a816f006c05b412980363f6a093c01b1f51049600d8ef682373ee40054117803610b2088d05b00150436162800a821355fc00541079e22002a082c10d0015040ea1e800a82034e7400540fd9c76002a07bcf23001503d6942800a81e7006c9f240f1a526002a077ce93001503b6649800a81d7006c7fe40e180363d1a06dc01b0dcd018e031800a80c3018400540d98036389206ac01b05a9032e168800a815b02b400540c980361132062c01b08a5030e00d84548183006c70040998036026205dc01b1c2d02e600d82ac816b006c13a405980b2002a059c0b5001502c6058800a815f02cc00540ab8376002a054c1c10015029e0d2800a814b006c67940918036106c047ca4f160201b4551403b895a00ea046c4c9279637a2032c00b00360192034c00b003608d48dc820b0fd9019695b90a70fd9013e0058063048a02ca020c3fd080201047b6404780360cfc1a184548073002c41180390169011625588ee8077002c01d8059099221cc280856b00fd0106323804e8037042c034800b011a019400d93790156023c5e58cc1014e1ebc02080470d6e54142f38ec31a323b0475b8de91b5a4fc43c7812321aa297c2fe856b17e10106005937901562f2c66080411d12011424c8e648083002c032801b011e02340538041035a247c0778f2b2031023600d93790156023c83c808d1d861ebc7328d191d823adc052917080830104032c4ab092a4de405580459a320b0c7324041801602ac020808f00361e1c054808d0a0e3b0c71e87af00ca069405a83030089019600580ab26f2023c03d801b00821e1c0548ec31c7a1da404687af0a0e06b404881b30692546c0328f751756011405980b50006055c29540458ed20bf4145804480cb002c03d81ad011e0d24283801b0b061614287855100ca) (ReplayFast.packedGroup 6 0xa0408587b3008a3dd4118400780060a0408580050f660264265802f0c1e00d40098007002202bc09e80bf001a0444023400d8f661d1400640138f66042c0018099099600d40028281005e013c7d2813d00b202741b380dc800f042c00280030502026401784cb0f66001c09e90b11eea004c1af8133005a00aa009c7b3021600d4006c00501b9001e08580030132132c304860f00c6082c0108024800b000c140810b0132003403180ef009e0014105801300c900163d9800d067e3d9c00280470216013c1a380030132132c01a800705023d1461e8043017601ac073815f09fa030c6724013899614943329395079617e2006c10b0006026426585250f660a040058fb30119002e0d080550279001e0018285017500163d9810b0006179c00280a700be01e2002c2810f0e132ca0c85250cd23df494a81108007042c00185e7007e001a001c00502161ecc00184cb006a002c006867100950036009800b8f66000c00282a70189000e0068007000a1ecc00580f30236031402391b500060302005c00d0016001c00287b300261e1c1eb8043017a04c2009c0070016003400c856d0af20332006c00b000a1ecc7ba8013001a501400cc10b0f66019c06e84f9006900363d98005001a004e1e280c4801b042c00984cb0f663dd4002801907a6019c06e816d0019006608584cb00ba042c26587b300b6012401c8f7d01b9004e08584cb000e006c007400b8102042c00380050f66002c0118013003a15dc04180190a0d0076003810b00161ecc0118013017a007c2818507099615a400e80bb000a1ecca02821b0129007e003800b0f66008c00980050032020c2b48f75019a001a00ec04301f1006638f8671033d004e3d9810b0016008c003800f000a00742ec803318e2004c0228019003e159405485be803f011400b91b501de1eac1318327008601a200cc0bb011e107c06c400b8216001c00287b30016006400ec0390076132c04d87ad192e02e200cc0070f66042c00580330202004e05c80048017042c00380050f66002c009815f01ce073c06b867109f602f400f804301f5004e1e680c48017042c003800f000a1ecc07480dd02360314023801d236a002c129400f840600da003c0190026001400780f70216005c3d98007004e00e401d8f6f01361eb406887030df61c041cc805300ce13e407084fb2685014e26584bd002e03cc094802b003a0f141b48053094a13dca764053814601dc30a8642804f001c0098005010203dc3d980dd01e64fc456a400b80da01c452f40078026001400780f702161ecc011805300de0244041807f0aee15cc2b483d1000e040c02c80bb008a023c20f8d7d012e1eec59090a314b9001e085808100f60f4400b87b30692018c0278085011e002c05d841f004e08ac67282a71afa025c3dd8b3916422c542338006812f2bac52f80d31645024602987b300320242037c05300321ecc03780918076026c06a406f82160344002800f01ee01ec0b980530f66008c0098091009e086c037834907ba100c059409181761ecc07b80230026020c2b98577001e02040b980530032023c20f8ce501223dd41ee4091817601ec1bd80d51afa379c6f6878f019d014e3d980f70046004c04880830ae60dbc1b8808501761ecc0118052812b032c04b409186ca1d041b8836f067a1ecc08580f700460064009801700721eb426587010c2a03448dc80bb015e024427b805380a6023a048c0bb01d6014e20f8de880470dac0154019800a02040114013800a003c1eb80ed001e00141e083d7079a020407b87b30122028400993f11db5004e3d9810b012212f4265809f002e025427d84f902be01140298701002604141b8806a8027028c2be80770032004c05792a1026d027e0858059016a080c05893c7013d028629287b3000a03dc00783cd0122012c338805307ae059404093f08097042c0508504801f03dc002810b0f660314025800f1f321e1c2ec84cb0122028605085028097042c3d980ff01c61334025803881c703fc3d980f7018a00140858fdf0326038c01c84cb0171038e08585d901c503fe3d980f7018a02047ef819300fd03de085800901e3005c73240eb8f662c0c0418b0900761a943e78b04812f025c55982f31611032e04b87d10f6e2c2a061c41f011d003e7cc800f0f0d026e20680cb016502469fc88750165020e0418b0b16121ee4581408381062d2c3e98b3281071eec3e38b3080ff2a0453687bb14fd01de0b9816e806f024401b807e80bf02c400c809a808b0dbc04e80d0800b042c02f8acf000a2af43e287bb0f8e1f045648acd158a2b2c872857709fa0112002c05f159e001408587b3005600741b4836b008a2b2c3de87bf159213f4562405f82161ecc02f8035806a00e202fc00502161ecc03b8ac909f2020c55e805f00560da40224083821601dc56484fb158a132c3ec87d3010501de08584cb00ee2af43eb87d101072b2c0418acc80ef001408587b3022e017c0158369159601143ea84f7158901165258a9d157e01b40424035801a01143d385050bd61a942dc80b28067132c00680450309001608580170f6600d4004803300ee2b3c7b7803b007203c408484cb24d62b34aed843b07b62af41b083650f9a001203bc78d00ee179c085402381da00d40114077958a2b3c3df87c70f722b2c55e88931599)) (q (ReplayFast.packedGroup 5 0x98445686930b12169c2cc80070005002e05d8011014a00340028e89002e01f400e8ec0800b003c00280bb002219340048499002a02040068d191d6e43a414992b51fae20bc41588131b5a1c644458821001626a418c8327064a048407e8e3d002646fc00c84bd00461d9400f8ec10192009a00ac0091bd10016040800f0932004400484df017601446f48d1921d20a4c95a8fd7104e20ac40987191142226c2ff80730009004675f800d002a0042013c1e302150046008810a8013002408540258406042a011c0310215008609b810a803f01d4085401d826a042a00dc0890215000e0019464800f001ca894019800e0ec2007c00f1cc9005e252810a802b179408540139bd2042c06880131a32042c001820f0006042c007948d1056226c4138495094a005400b8e79020e39b200bd48d1056226c410936f130a14742fe800302163b0c7448eb70dae4ad46d6808703f60c9402080c8802b003c4508e651d124dbc4c292b500a2001426f87190bfe01ca009cd191c7a042c00380d1291a20bc43480bb10223b02007c0170215001e003810a80174c2c415889b104200a424c89a91106443c06d8fd0800f000c76180070dba3afc0058013001e001c36b80bb082e0294874882f008638f476083270029001e00980bb003a0bcc17885e50822001c3a1880d0292002c20b80c70042007c0eb8a5b00362d3400c80aa80370d8400d8a4c803f008400981490016105c063801f16ba0d8400d8b588043002c20b8013018e076400f8361165e006c572401d8026001c0a4800b0bca29640ec8b2c800f004c00780070126018c12188de8037000c61440078036004c05d84110bca002c010880b000e102c00f81d703b2007401280ad0046022a012c00b03a210440f9402381be092c8da401d88222ec2003c00b0176105c2f28411000d00661eb8e3c800f00740eb89171c7a0f5c00382ed0031008605d800b0bca1044010401b8026003c05d801b00ae10442f2880d0016008600f81d926c615e4045401f95520bcc596401d803a0bcc1758bd0803b309c1738bec803702d404e841101ca02ea00cc2e305e22f4a009c00d0bca002c00680d1010202ec07881c500224fc475f8d191b5a4aac95a882f1d1223e409b84a501ea022430b8135055e018475b401189961b74282400d80063b0a005c0f71bd1001e003816105e61a32003cbcd178e0bac5e4400588b222840148499256a00f48874003800a000c140810b000e002c04c84cb0d0a1914026400b801a002c00880af000a000c140810b0f660264265802f006a02fc01580dc8017001c0028003050202640178065009e002a006c0070006) (q (ReplayFast.packedGroup 1 0x3c05d80a521d20a4c744800d105e209c4168831002e008400d900911f2213c30b8eb7001618042ff801d001237a422c864d016e3b04432863509ca) (ReplayFast.packedGroup 0 0x140018000800b001400e800c800b0094001c011000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34877 : (runProg 6 (evenMask 217) (s34877,get4 s34877 0) p34877).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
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
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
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
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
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
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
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
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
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
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 41, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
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
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6659 := (m.poolC false [45, 51] [58] 0 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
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
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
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
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h38 h46 h52 h72 h77 h82 h85 h103 h108 h110 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u13 := (R u77 Z618 77)
  have u18 := (R u82 Z883 82)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6657 u46 46) u52 52) u110 110) u116 116)
  have u89 := (R (R (R (R Z6658 u46 46) u52 52) u110 110) u116 116)
  have u59 := (R (R (R (R Z6659 u46 46) u52 52) u110 110) u116 116)
  have u123 := (R (R (R (R Z6660 u46 46) u52 52) u110 110) u116 116)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u69 := (R u101 (R u77 (R u65 Z238 65) 77) 101)
  have good : Claims4 f s34877 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3310,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z828 u72 72),Z4588,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u91 Z1586 91),Z5441,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2558,(R (R Z7648 u52 52) u116 116),Z2558,Z2558⟩⟩,⟨⟨(R Z190 u72 72),Z3589,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1095,(R (R Z4767 u8 8) u72 72),Z1095,Z1095⟩,⟨Z1788,Z5871,Z1788,Z1788⟩,⟨Z2802,Z7773,Z2802,Z2802⟩⟩,⟨⟨(R u27 Z515 27),Z3833,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨Z1234,(R (R Z4849 u8 8) u72 72),Z1234,Z1234⟩,⟨(R (R Z2059 u72 72) u103 103),(R (R Z6997 u52 52) u116 116),(R (R Z2059 u72 72) u103 103),(R (R Z2059 u72 72) u103 103)⟩,(R u121 Z2939 121)⟩,⟨⟨(R u77 Z699 77),Z4116,(R u77 Z699 77),(R u77 Z699 77)⟩,⟨(R u77 Z1489 77),Z5111,(R u77 Z1489 77),(R u77 Z1489 77)⟩,⟨(R u108 Z2273 108),Z7228,(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3202⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3353,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u82 Z923 82),Z4656,(R u82 Z923 82),(R u82 Z923 82)⟩,⟨Z1627,Z5508,Z1627,Z1627⟩,⟨(R (R Z2619 u52 52) u59 59),Z7679,(R (R Z2619 u52 52) u59 59),(R (R Z2619 u52 52) u59 59)⟩⟩,⟨⟨Z300,Z3642,Z300,Z300⟩,⟨Z1136,(R (R Z4787 u8 8) u72 72),Z1136,Z1136⟩,⟨(R u108 Z1846 108),(R (R Z6787 u46 46) u110 110),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2837,Z7796,Z2837,Z2837⟩⟩,⟨⟨Z570,Z3874,Z570,Z570⟩,⟨(R (R Z1331 u18 18) u25 25),(R (R Z4874 u8 8) u72 72),(R (R Z1331 u18 18) u25 25),(R (R Z1331 u18 18) u25 25)⟩,⟨(R (R Z2138 u44 44) u46 46),(R (R Z7027 u52 52) u116 116),(R (R Z2138 u44 44) u46 46),(R (R Z2138 u44 44) u46 46)⟩,(R u121 Z2974 121)⟩,⟨⟨(R Z747 u13 13),Z4252,(R Z747 u13 13),(R Z747 u13 13)⟩,⟨Z1514,Z5153,Z1514,Z1514⟩,⟨Z2392,Z7263,Z2392,Z2392⟩,Z3247⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3432,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u27 Z954 27),Z4724,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1647,Z5678,Z1647,Z1647⟩,⟨(R u101 Z2729 101),(R (R Z7721 u46 46) u110 110),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u77 (R u65 Z443 65) 77),Z3718,(R u77 (R u65 Z443 65) 77),(R u77 (R u65 Z443 65) 77)⟩,⟨(R u21 Z1164 21),(R (R Z4804 u8 8) u72 72),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u101 Z1898 101),(R (R (R (R Z6870 u46 46) u52 52) u110 110) u116 116),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2868,(R (R (R (R Z7838 u46 46) u52 52) u110 110) u116 116),Z2868,Z2868⟩⟩,⟨⟨Z603,(R (R Z3995 u8 8) u72 72),Z603,Z603⟩,⟨(R u91 Z1381 91),(R (R Z4898 u8 8) u72 72),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2197 108),Z7118,(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R u108 Z3094 108)⟩,⟨⟨Z770,Z4408,Z770,Z770⟩,⟨Z1535,Z5199,Z1535,Z1535⟩,⟨(R Z2432 u103 103),Z7431,(R Z2432 u103 103),(R Z2432 u103 103)⟩,Z3271⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3524,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z1012 u18 18) u52 52),(R (R Z4751 u8 8) u72 72),(R (R Z1012 u18 18) u52 52),(R (R Z1012 u18 18) u52 52)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5749,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2780,Z7747,Z2780,Z2780⟩⟩,⟨⟨Z488,Z3786,Z488,Z488⟩,⟨Z1202,(R (R Z4827 u8 8) u72 72),Z1202,Z1202⟩,⟨(R u37 Z1970 37),(R (R Z6940 u46 46) u110 110),(R u37 Z1970 37),(R u37 Z1970 37)⟩,Z2901⟩,⟨⟨(R u77 Z656 77),Z4052,(R u77 Z656 77),(R u77 Z656 77)⟩,⟨(R u91 Z1422 91),Z5066,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2257 108),(R (R Z7148 u52 52) u116 116),(R u108 Z2257 108),(R u108 Z2257 108)⟩,(R u121 Z3149 121)⟩,⟨⟨(R Z802 u8 8),Z4520,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1551,Z5372,Z1551,Z1551⟩,⟨Z2470,(R (R Z7464 u52 52) u116 116),Z2470,Z2470⟩,Z3293⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3314,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u21 (R u1 Z849 1) 21),Z4604,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u91 Z1596 91),Z5460,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u82 Z2574 82),(R (R Z7656 u52 52) u116 116),(R u82 Z2574 82),(R u82 Z2574 82)⟩⟩,⟨⟨Z247,Z3602,Z247,Z247⟩,⟨(R u21 Z1103 21),(R (R Z4772 u8 8) u72 72),(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨Z1811,Z6721,Z1811,Z1811⟩,⟨Z2806,(R (R (R (R Z7783 u46 46) u52 52) u110 110) u116 116),Z2806,Z2806⟩⟩,⟨⟨(R u91 Z541 91),Z3841,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1242,(R (R Z4857 u8 8) u72 72),Z1242,Z1242⟩,⟨(R u57 Z2067 57),(R (R Z7005 u52 52) u116 116),(R u57 Z2067 57),(R u57 Z2067 57)⟩,Z2946⟩,⟨⟨(R u77 Z705 77),Z4180,(R u77 Z705 77),(R u77 Z705 77)⟩,⟨Z1502,Z5129,Z1502,Z1502⟩,⟨(R u37 Z2287 37),Z7235,(R u37 Z2287 37),(R u37 Z2287 37)⟩,(R Z3209 u110 110)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3373,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u82 Z927 82),Z4672,(R u82 Z927 82),(R u82 Z927 82)⟩,⟨Z1631,Z5584,Z1631,Z1631⟩,⟨(R (R Z2641 u116 116) u123 123),(R (R Z7684 u52 52) u116 116),(R (R Z2641 u116 116) u123 123),(R (R Z2641 u116 116) u123 123)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3663,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u82 Z1140 82),(R (R Z4792 u8 8) u72 72),(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨(R u108 Z1853 108),(R (R Z6833 u46 46) u110 110),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2847,(R (R Z7806 u46 46) u110 110),Z2847,Z2847⟩⟩,⟨⟨(R Z587 u44 44),Z3879,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u82 Z1351 82),(R (R Z4882 u8 8) u72 72),(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨(R u108 Z2145 108),(R (R Z7032 u52 52) u116 116),(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R u121 Z2978 121)⟩,⟨⟨(R u77 Z754 77),Z4292,(R u77 Z754 77),(R u77 Z754 77)⟩,⟨Z1518,Z5165,Z1518,Z1518⟩,⟨Z2401,Z7270,Z2401,Z2401⟩,(R Z3258 u123 123)⟩⟩,⟨⟨⟨Z88,Z3456,Z88,Z88⟩,⟨(R u91 Z971 91),(R (R Z4735 u8 8) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1651,Z5702,Z1651,Z1651⟩,⟨(R u101 Z2740 101),(R (R Z7729 u52 52) u116 116),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z460,Z3750,Z460,Z460⟩,⟨Z1182,(R (R Z4809 u8 8) u72 72),Z1182,Z1182⟩,⟨(R u101 Z1932 101),(R (R Z6874 u52 52) u116 116),(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨Z2875,(R (R Z7842 u46 46) u110 110),Z2875,Z2875⟩⟩,⟨⟨(R u108 Z607 108),(R (R Z4008 u8 8) u72 72),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R Z4902 u8 8) u72 72),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨(R u108 Z2205 108),Z7128,(R u108 Z2205 108),(R u108 Z2205 108)⟩,(R u57 Z3106 57)⟩,⟨⟨Z780,Z4440,Z780,Z780⟩,⟨Z1539,Z5316,Z1539,Z1539⟩,⟨Z2443,(R (R Z7440 u52 52) u116 116),Z2443,Z2443⟩,Z3275⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3550,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u82 Z1018 82),(R (R Z4755 u8 8) u72 72),(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R Z1733 u38 38),Z5811,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2790,(R (R Z7757 u46 46) u110 110),Z2790,Z2790⟩⟩,⟨⟨Z498,Z3810,Z498,Z498⟩,⟨Z1208,(R (R Z4836 u8 8) u72 72),Z1208,Z1208⟩,⟨(R u37 Z1974 37),Z6944,(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R Z2908 u116 116)⟩,⟨⟨(R u77 (R Z665 u69 69) 77),Z4072,(R u77 (R Z665 u69 69) 77),(R u77 (R Z665 u69 69) 77)⟩,⟨(R u91 Z1426 91),Z5077,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 Z2261 108),(R (R (R (R Z7159 u46 46) u52 52) u110 110) u116 116),(R u108 Z2261 108),(R u108 Z2261 108)⟩,Z3173⟩,⟨⟨Z807,Z4540,Z807,Z807⟩,⟨(R u27 Z1558 27),Z5388,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u108 Z2480 108),(R (R (R (R Z7475 u46 46) u52 52) u110 110) u116 116),(R u108 Z2480 108),(R u108 Z2480 108)⟩,Z3297⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3319,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u82 Z911 82),Z4620,(R u82 Z911 82),(R u82 Z911 82)⟩,⟨Z1606,Z5470,Z1606,Z1606⟩,⟨(R u82 Z2586 82),Z7664,(R u82 Z2586 82),(R u82 Z2586 82)⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3616,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z1110,(R (R Z4777 u8 8) u72 72),Z1110,Z1110⟩,⟨Z1815,Z6729,Z1815,Z1815⟩,⟨Z2824,(R (R Z7787 u52 52) u116 116),Z2824,Z2824⟩⟩,⟨⟨(R u91 Z550 91),Z3860,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R Z1250 u72 72),(R (R Z4864 u8 8) u72 72),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u121 Z2096 121),Z7013,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u57 Z2950 57)⟩,⟨⟨Z714,Z4208,Z714,Z714⟩,⟨Z1506,Z5138,Z1506,Z1506⟩,⟨(R u101 (R u77 Z2317 77) 101),Z7248,(R u101 (R u77 Z2317 77) 101),(R u101 (R u77 Z2317 77) 101)⟩,(R Z3232 u59 59)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3380,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u82 Z931 82),Z4688,(R u82 Z931 82),(R u82 Z931 82)⟩,⟨Z1636,Z5599,Z1636,Z1636⟩,⟨(R Z2646 u123 123),Z7694,(R Z2646 u123 123),(R Z2646 u123 123)⟩⟩,⟨⟨(R (R (R Z348 u69 69) u72 72) u103 103),Z3690,(R (R (R Z348 u69 69) u72 72) u103 103),(R (R (R Z348 u69 69) u72 72) u103 103)⟩,⟨(R u21 Z1149 21),(R (R Z4796 u8 8) u72 72),(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u108 Z1862 108),Z6843,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R Z2856 u103 103),(R (R Z7812 u52 52) u116 116),(R Z2856 u103 103),(R Z2856 u103 103)⟩⟩,⟨⟨(R Z591 u44 44),Z3883,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u27 Z1363 27),(R (R Z4887 u8 8) u72 72),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2158 108),Z7044,(R u108 Z2158 108),(R u108 Z2158 108)⟩,(R u121 Z2982 121)⟩,⟨⟨Z759,Z4332,Z759,Z759⟩,⟨Z1526,Z5176,Z1526,Z1526⟩,⟨Z2411,(R (R Z7281 u46 46) u110 110),Z2411,Z2411⟩,(R Z3263 u123 123)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3475,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u91 Z980 91),(R (R Z4741 u8 8) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1655,Z5706,Z1655,Z1655⟩,⟨Z2764,Z7738,Z2764,Z2764⟩⟩,⟨⟨Z472,Z3762,Z472,Z472⟩,⟨Z1194,(R (R Z4814 u8 8) u72 72),Z1194,Z1194⟩,⟨(R u101 Z1938 101),Z6890,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2887,(R (R Z7849 u52 52) u116 116),Z2887,Z2887⟩⟩,⟨⟨(R u108 Z611 108),(R (R Z4024 u8 8) u72 72),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u27 Z1398 27),Z4937,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2222 u123 123),Z7134,(R Z2222 u123 123),(R Z2222 u123 123)⟩,(R u57 Z3118 57)⟩,⟨⟨Z787,Z4460,Z787,Z787⟩,⟨Z1543,Z5333,Z1543,Z1543⟩,⟨(R (R Z2456 u44 44) u46 46),(R (R Z7449 u52 52) u116 116),(R (R Z2456 u44 44) u46 46),(R (R Z2456 u44 44) u46 46)⟩,Z3279⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3568,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u82 Z1029 82),(R (R Z4759 u8 8) u72 72),(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨Z1759,Z5847,Z1759,Z1759⟩,⟨Z2794,Z7761,Z2794,Z2794⟩⟩,⟨⟨Z505,Z3816,Z505,Z505⟩,⟨Z1216,(R (R Z4840 u8 8) u72 72),Z1216,Z1216⟩,⟨(R (R Z2034 u8 8) u38 38),Z6977,(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,(R u57 Z2917 57)⟩,⟨⟨(R u77 (R Z670 u69 69) 77),Z4088,(R u77 (R Z670 u69 69) 77),(R u77 (R Z670 u69 69) 77)⟩,⟨(R u91 Z1430 91),Z5091,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u108 Z2265 108),(R (R Z7163 u52 52) u116 116),(R u108 Z2265 108),(R u108 Z2265 108)⟩,(R Z3182 u46 46)⟩,⟨⟨Z815,Z4556,Z815,Z815⟩,⟨(R u27 Z1565 27),Z5415,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u57 Z2499 57),(R (R Z7479 u52 52) u116 116),(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3301⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3339,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u82 Z918 82),Z4640,(R u82 Z918 82),(R u82 Z918 82)⟩,⟨Z1621,Z5503,Z1621,Z1621⟩,⟨Z2606,(R (R Z7675 u46 46) u110 110),Z2606,Z2606⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),Z3633,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R u82 Z1132 82),(R (R Z4782 u8 8) u72 72),(R u82 Z1132 82),(R u82 Z1132 82)⟩,⟨Z1822,Z6755,Z1822,Z1822⟩,⟨Z2831,(R (R Z7792 u52 52) u116 116),Z2831,Z2831⟩⟩,⟨⟨(R u91 Z558 91),Z3864,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1307,(R (R Z4869 u8 8) u72 72),Z1307,Z1307⟩,⟨(R u121 Z2109 121),(R (R (R (R Z7023 u46 46) u52 52) u110 110) u116 116),(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u57 Z2954 57)⟩,⟨⟨Z732,Z4228,Z732,Z732⟩,⟨Z1510,Z5144,Z1510,Z1510⟩,⟨Z2385,Z7254,Z2385,Z2385⟩,Z3239⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3386,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u82 Z935 82),Z4708,(R u82 Z935 82),(R u82 Z935 82)⟩,⟨Z1643,Z5661,Z1643,Z1643⟩,⟨(R u37 (R u21 Z2710 21) 37),(R (R Z7708 u52 52) u116 116),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨Z406,Z3708,Z406,Z406⟩,⟨Z1158,(R (R Z4800 u8 8) u72 72),Z1158,Z1158⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z6853,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2861,(R (R Z7834 u46 46) u110 110),Z2861,Z2861⟩⟩,⟨⟨Z596,(R (R Z3980 u8 8) u72 72),Z596,Z596⟩,⟨(R u27 Z1372 27),(R (R Z4892 u8 8) u72 72),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2170,(R (R Z7078 u52 52) u116 116),Z2170,Z2170⟩,(R (R Z3074 u52 52) u59 59)⟩,⟨⟨(R u77 Z764 77),Z4388,(R u77 Z764 77),(R u77 Z764 77)⟩,⟨Z1530,Z5188,Z1530,Z1530⟩,⟨Z2424,(R (R Z7288 u52 52) u116 116),Z2424,Z2424⟩,Z3267⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3512,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z995,(R (R Z4747 u8 8) u72 72),Z995,Z995⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5736,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R Z2776 u38 38),Z7743,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z481,Z3780,Z481,Z481⟩,⟨(R Z1198 u85 85),(R (R Z4819 u8 8) u72 72),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u37 Z1960 37),(R (R Z6911 u46 46) u110 110),(R u37 Z1960 37),(R u37 Z1960 37)⟩,Z2894⟩,⟨⟨(R u77 Z648 77),(R (R Z4036 u8 8) u72 72),(R u77 Z648 77),(R u77 Z648 77)⟩,⟨(R u27 Z1402 27),Z4984,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2253 108),Z7142,(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R u121 Z3138 121)⟩,⟨⟨Z796,Z4484,Z796,Z796⟩,⟨Z1547,Z5360,Z1547,Z1547⟩,⟨(R u108 Z2466 108),(R (R Z7455 u46 46) u110 110),(R u108 Z2466 108),(R u108 Z2466 108)⟩,Z3283⟩⟩,⟨⟨⟨Z182,Z3574,Z182,Z182⟩,⟨(R u21 Z1044 21),(R (R Z4763 u8 8) u72 72),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1763,Z5852,Z1763,Z1763⟩,⟨Z2798,(R (R Z7765 u52 52) u116 116),Z2798,Z2798⟩⟩,⟨⟨Z509,Z3824,Z509,Z509⟩,⟨(R Z1227 u8 8),(R (R Z4845 u8 8) u72 72),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2049,(R (R Z6986 u46 46) u110 110),Z2049,Z2049⟩,(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩,⟨⟨Z685,Z4100,Z685,Z685⟩,⟨(R (R Z1470 u13 13) u25 25),Z5098,(R (R Z1470 u13 13) u25 25),(R (R Z1470 u13 13) u25 25)⟩,⟨(R u108 Z2269 108),(R (R Z7169 u52 52) u116 116),(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3193⟩,⟨⟨(R Z824 u72 72),Z4572,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u27 Z1572 27),Z5421,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u121 Z2529 121),(R (R Z7639 u52 52) u116 116),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3305⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3311,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z829 u72 72),Z4592,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u91 Z1590 91),Z5443,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R (R Z2563 u18 18) u52 52),Z7649,(R (R Z2563 u18 18) u52 52),(R (R Z2563 u18 18) u52 52)⟩⟩,⟨⟨Z191,Z3593,Z191,Z191⟩,⟨(R u21 Z1097 21),(R (R Z4768 u8 8) u72 72),(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨Z1791,Z5872,Z1791,Z1791⟩,⟨Z2803,Z7774,Z2803,Z2803⟩⟩,⟨⟨(R u27 Z518 27),Z3835,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1236,(R (R Z4852 u8 8) u72 72),Z1236,Z1236⟩,⟨(R (R Z2060 u72 72) u103 103),Z6998,(R (R Z2060 u72 72) u103 103),(R (R Z2060 u72 72) u103 103)⟩,(R u121 Z2940 121)⟩,⟨⟨(R u77 Z700 77),Z4120,(R u77 Z700 77),(R u77 Z700 77)⟩,⟨(R (R Z1495 u85 85) u89 89),Z5116,(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,⟨(R u108 Z2274 108),(R (R Z7232 u46 46) u110 110),(R u108 Z2274 108),(R u108 Z2274 108)⟩,(R Z3205 u110 110)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3357,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u82 Z924 82),Z4660,(R u82 Z924 82),(R u82 Z924 82)⟩,⟨Z1628,Z5528,Z1628,Z1628⟩,⟨Z2632,Z7680,Z2632,Z2632⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3644,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨Z1137,(R (R Z4788 u8 8) u72 72),Z1137,Z1137⟩,⟨Z1848,(R (R Z6789 u52 52) u116 116),Z1848,Z1848⟩,⟨Z2839,(R (R Z7803 u46 46) u110 110),Z2839,Z2839⟩⟩,⟨⟨Z576,Z3875,Z576,Z576⟩,⟨(R u82 Z1344 82),(R (R Z4875 u8 8) u72 72),(R u82 Z1344 82),(R u82 Z1344 82)⟩,⟨(R (R Z2139 u44 44) u46 46),Z7028,(R (R Z2139 u44 44) u46 46),(R (R Z2139 u44 44) u46 46)⟩,(R u121 Z2975 121)⟩,⟨⟨(R u77 Z751 77),Z4264,(R u77 Z751 77),(R u77 Z751 77)⟩,⟨Z1515,Z5154,Z1515,Z1515⟩,⟨Z2394,(R (R Z7266 u46 46) u110 110),Z2394,Z2394⟩,Z3251⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3433,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u91 Z964 91),Z4728,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1648,Z5679,Z1648,Z1648⟩,⟨(R u101 Z2732 101),(R (R Z7723 u52 52) u116 116),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u65 Z447 65),Z3719,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1167,(R (R Z4805 u8 8) u72 72),Z1167,Z1167⟩,⟨(R u101 Z1899 101),(R (R Z6871 u46 46) u110 110),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2869,(R (R (R (R Z7839 u46 46) u52 52) u110 110) u116 116),Z2869,Z2869⟩⟩,⟨⟨(R u108 Z604 108),(R (R Z3996 u8 8) u72 72),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u91 Z1387 91),(R (R Z4899 u8 8) u72 72),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2198 108),Z7119,(R u108 Z2198 108),(R u108 Z2198 108)⟩,(R u108 Z3097 108)⟩,⟨⟨Z775,Z4420,Z775,Z775⟩,⟨Z1536,Z5218,Z1536,Z1536⟩,⟨(R Z2433 u103 103),Z7432,(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3272⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3531,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1013 u18 18) u52 52),(R (R Z4752 u8 8) u72 72),(R (R Z1013 u18 18) u52 52),(R (R Z1013 u18 18) u52 52)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5750,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2783,(R (R Z7754 u46 46) u110 110),Z2783,Z2783⟩⟩,⟨⟨Z491,Z3787,Z491,Z491⟩,⟨Z1203,(R (R Z4828 u8 8) u72 72),Z1203,Z1203⟩,⟨(R u37 Z1971 37),Z6941,(R u37 Z1971 37),(R u37 Z1971 37)⟩,Z2905⟩,⟨⟨(R u77 Z657 77),Z4056,(R u77 Z657 77),(R u77 Z657 77)⟩,⟨(R u91 Z1423 91),Z5072,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2258 108),Z7150,(R u108 Z2258 108),(R u108 Z2258 108)⟩,Z3155⟩,⟨⟨(R Z803 u8 8),Z4524,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1552,Z5385,Z1552,Z1552⟩,⟨Z2471,Z7465,Z2471,Z2471⟩,Z3294⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3315,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u82 (R u65 Z859 65) 82),Z4608,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨(R u91 Z1597 91),Z5461,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u82 Z2577 82),Z7658,(R u82 Z2577 82),(R u82 Z2577 82)⟩⟩,⟨⟨Z264,Z3603,Z264,Z264⟩,⟨(R u21 Z1104 21),(R (R Z4773 u8 8) u72 72),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R Z1812 u103 103),Z6722,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2811,(R (R Z7784 u46 46) u110 110),Z2811,Z2811⟩⟩,⟨⟨(R u91 Z544 91),Z3854,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1245,(R (R Z4858 u8 8) u72 72),Z1245,Z1245⟩,⟨(R u57 Z2070 57),Z7008,(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R u57 Z2947 57)⟩,⟨⟨Z708,Z4188,Z708,Z708⟩,⟨Z1503,Z5132,Z1503,Z1503⟩,⟨(R u37 Z2290 37),Z7236,(R u37 Z2290 37),(R u37 Z2290 37)⟩,(R Z3210 u110 110)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3375,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u82 Z928 82),Z4676,(R u82 Z928 82),(R u82 Z928 82)⟩,⟨Z1632,Z5586,Z1632,Z1632⟩,⟨(R (R Z2642 u116 116) u123 123),Z7688,(R (R Z2642 u116 116) u123 123),(R (R Z2642 u116 116) u123 123)⟩⟩,⟨⟨(R Z326 u5 5),Z3668,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1141,(R (R Z4793 u8 8) u72 72),Z1141,Z1141⟩,⟨(R u108 Z1855 108),(R (R Z6835 u52 52) u116 116),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2850,(R (R Z7807 u46 46) u110 110),Z2850,Z2850⟩⟩,⟨⟨(R Z588 u44 44),Z3880,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1352,(R (R Z4883 u8 8) u72 72),Z1352,Z1352⟩,⟨(R u108 Z2147 108),(R (R Z7033 u52 52) u116 116),(R u108 Z2147 108),(R u108 Z2147 108)⟩,(R u121 Z2979 121)⟩,⟨⟨Z755,Z4300,Z755,Z755⟩,⟨Z1519,Z5171,Z1519,Z1519⟩,⟨Z2403,(R (R Z7278 u46 46) u110 110),Z2403,Z2403⟩,(R Z3259 u123 123)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3463,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u91 Z973 91),(R (R Z4736 u8 8) u72 72),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1652,Z5703,Z1652,Z1652⟩,⟨(R Z2748 u85 85),(R (R Z7735 u46 46) u110 110),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨Z463,Z3756,Z463,Z463⟩,⟨Z1183,(R (R Z4810 u8 8) u72 72),Z1183,Z1183⟩,⟨(R u101 Z1934 101),(R (R Z6878 u52 52) u116 116),(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨Z2879,(R (R Z7843 u52 52) u116 116),Z2879,Z2879⟩⟩,⟨⟨Z608,(R (R Z4012 u8 8) u72 72),Z608,Z608⟩,⟨(R u27 Z1395 27),(R (R Z4903 u8 8) u72 72),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2207,(R (R Z7131 u46 46) u110 110),Z2207,Z2207⟩,(R u57 Z3111 57)⟩,⟨⟨Z781,Z4444,Z781,Z781⟩,⟨Z1540,Z5317,Z1540,Z1540⟩,⟨Z2444,Z7445,Z2444,Z2444⟩,Z3276⟩⟩,⟨⟨⟨Z141,Z3551,Z141,Z141⟩,⟨Z1021,(R (R Z4756 u8 8) u72 72),Z1021,Z1021⟩,⟨(R Z1734 u38 38),Z5814,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2791,(R (R Z7758 u46 46) u110 110),Z2791,Z2791⟩⟩,⟨⟨Z499,Z3811,Z499,Z499⟩,⟨Z1210,(R (R Z4837 u8 8) u72 72),Z1210,Z1210⟩,⟨Z2011,Z6945,Z2011,Z2011⟩,(R Z2910 u116 116)⟩,⟨⟨(R u77 (R Z666 u69 69) 77),Z4076,(R u77 (R Z666 u69 69) 77),(R u77 (R Z666 u69 69) 77)⟩,⟨(R u91 Z1427 91),Z5084,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u108 Z2262 108),(R (R Z7160 u46 46) u110 110),(R u108 Z2262 108),(R u108 Z2262 108)⟩,(R Z3179 u46 46)⟩,⟨⟨Z809,Z4544,Z809,Z809⟩,⟨(R u27 Z1559 27),Z5389,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2481,(R (R Z7476 u46 46) u110 110),Z2481,Z2481⟩,Z3298⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3322,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u82 Z913 82),Z4624,(R u82 Z913 82),(R u82 Z913 82)⟩,⟨Z1614,Z5491,Z1614,Z1614⟩,⟨(R u82 Z2587 82),Z7665,(R u82 Z2587 82),(R u82 Z2587 82)⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z3619,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨Z1111,(R (R Z4778 u8 8) u72 72),Z1111,Z1111⟩,⟨(R Z1817 u103 103),Z6738,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2827,Z7788,Z2827,Z2827⟩⟩,⟨⟨(R u91 Z554 91),Z3861,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R Z1251 u72 72),(R (R Z4865 u8 8) u72 72),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u121 Z2100 121),Z7014,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u57 Z2951 57)⟩,⟨⟨(R Z723 u110 110),Z4212,(R Z723 u110 110),(R Z723 u110 110)⟩,⟨Z1507,Z5139,Z1507,Z1507⟩,⟨(R u101 (R u77 Z2320 77) 101),(R (R Z7251 u46 46) u110 110),(R u101 (R u77 Z2320 77) 101),(R u101 (R u77 Z2320 77) 101)⟩,(R Z3233 u59 59)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3382,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u82 Z932 82),Z4692,(R u82 Z932 82),(R u82 Z932 82)⟩,⟨Z1640,Z5604,Z1640,Z1640⟩,⟨Z2700,(R (R Z7699 u46 46) u110 110),Z2700,Z2700⟩⟩,⟨⟨(R (R (R Z349 u69 69) u72 72) u103 103),Z3691,(R (R (R Z349 u69 69) u72 72) u103 103),(R (R (R Z349 u69 69) u72 72) u103 103)⟩,⟨(R u21 Z1150 21),(R (R Z4797 u8 8) u72 72),(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R Z1867 u116 116),(R (R Z6844 u52 52) u116 116),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R Z2857 u103 103),(R (R Z7813 u52 52) u116 116),(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨Z592,Z3885,Z592,Z592⟩,⟨(R u27 Z1364 27),(R (R Z4888 u8 8) u72 72),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u108 Z2159 108),(R (R Z7047 u46 46) u110 110),(R u108 Z2159 108),(R u108 Z2159 108)⟩,Z2998⟩,⟨⟨Z760,Z4340,Z760,Z760⟩,⟨Z1527,Z5177,Z1527,Z1527⟩,⟨Z2414,(R (R Z7282 u46 46) u110 110),Z2414,Z2414⟩,Z3264⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3508,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u91 Z982 91),(R (R Z4744 u8 8) u72 72),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1656,Z5707,Z1656,Z1656⟩,⟨Z2766,Z7739,Z2766,Z2766⟩⟩,⟨⟨Z475,Z3763,Z475,Z475⟩,⟨(R Z1195 u85 85),(R (R Z4815 u8 8) u72 72),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u101 Z1941 101),Z6892,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2888,(R (R Z7851 u52 52) u116 116),Z2888,Z2888⟩⟩,⟨⟨Z612,(R (R Z4028 u8 8) u72 72),Z612,Z612⟩,⟨(R u27 Z1399 27),Z4955,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2250 108),Z7135,(R u108 Z2250 108),(R u108 Z2250 108)⟩,(R u121 Z3132 121)⟩,⟨⟨Z789,Z4464,Z789,Z789⟩,⟨Z1544,Z5336,Z1544,Z1544⟩,⟨(R (R Z2458 u44 44) u46 46),Z7450,(R (R Z2458 u44 44) u46 46),(R (R Z2458 u44 44) u46 46)⟩,Z3280⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3569,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1032,(R (R Z4760 u8 8) u72 72),Z1032,Z1032⟩,⟨Z1760,Z5848,Z1760,Z1760⟩,⟨Z2795,Z7762,Z2795,Z2795⟩⟩,⟨⟨Z506,Z3817,Z506,Z506⟩,⟨Z1219,(R (R Z4842 u8 8) u72 72),Z1219,Z1219⟩,⟨(R (R Z2035 u8 8) u38 38),(R (R Z6978 u52 52) u116 116),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,(R u57 Z2923 57)⟩,⟨⟨Z671,Z4092,Z671,Z671⟩,⟨Z1446,Z5092,Z1446,Z1446⟩,⟨(R u108 Z2266 108),Z7165,(R u108 Z2266 108),(R u108 Z2266 108)⟩,(R Z3184 u46 46)⟩,⟨⟨Z816,Z4560,Z816,Z816⟩,⟨(R u27 Z1566 27),Z5416,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u121 Z2516 121),(R (R Z7483 u52 52) u116 116),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3302⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3341,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u82 Z920 82),Z4644,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨Z1622,Z5505,Z1622,Z1622⟩,⟨Z2613,(R (R Z7676 u46 46) u110 110),Z2613,Z2613⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),Z3635,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u82 Z1133 82),(R (R Z4783 u8 8) u72 72),(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨Z1825,(R (R Z6758 u46 46) u110 110),Z1825,Z1825⟩,⟨Z2833,(R (R Z7793 u52 52) u116 116),Z2833,Z2833⟩⟩,⟨⟨Z560,Z3866,Z560,Z560⟩,⟨(R (R Z1328 u18 18) u25 25),(R (R Z4871 u8 8) u72 72),(R (R Z1328 u18 18) u25 25),(R (R Z1328 u18 18) u25 25)⟩,⟨Z2112,(R (R Z7024 u46 46) u110 110),Z2112,Z2112⟩,(R u57 Z2955 57)⟩,⟨⟨Z733,Z4232,Z733,Z733⟩,⟨Z1511,Z5145,Z1511,Z1511⟩,⟨Z2386,Z7256,Z2386,Z2386⟩,Z3240⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3388,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z936,Z4712,Z936,Z936⟩,⟨Z1644,Z5670,Z1644,Z1644⟩,⟨(R u37 Z2712 37),(R (R Z7718 u46 46) u110 110),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R u65 Z434 65),Z3713,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u21 Z1160 21),(R (R Z4801 u8 8) u72 72),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u101 Z1890 101),(R (R Z6857 u46 46) u110 110),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2862,(R (R Z7835 u46 46) u110 110),Z2862,Z2862⟩⟩,⟨⟨(R u108 Z598 108),(R (R Z3984 u8 8) u72 72),(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R Z4894 u8 8) u72 72),(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨(R (R Z2193 u44 44) u59 59),Z7108,(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,(R (R (R Z3076 u44 44) u52 52) u59 59)⟩,⟨⟨(R u77 Z765 77),Z4396,(R u77 Z765 77),(R u77 Z765 77)⟩,⟨Z1532,Z5189,Z1532,Z1532⟩,⟨Z2427,Z7426,Z2427,Z2427⟩,Z3268⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3517,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1006,(R (R Z4748 u8 8) u72 72),Z1006,Z1006⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5737,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R Z2777 u38 38),(R (R Z7744 u52 52) u116 116),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z482,Z3782,Z482,Z482⟩,⟨Z1199,(R (R Z4820 u8 8) u72 72),Z1199,Z1199⟩,⟨(R u37 Z1961 37),(R (R Z6913 u52 52) u116 116),(R u37 Z1961 37),(R u37 Z1961 37)⟩,Z2895⟩,⟨⟨(R u77 Z650 77),(R (R Z4040 u8 8) u72 72),(R u77 Z650 77),(R u77 Z650 77)⟩,⟨(R u27 Z1403 27),Z5003,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2254 108),Z7143,(R u108 Z2254 108),(R u108 Z2254 108)⟩,(R u121 Z3142 121)⟩,⟨⟨(R Z798 u8 8),Z4500,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1548,Z5361,Z1548,Z1548⟩,⟨(R u108 Z2467 108),(R (R Z7457 u52 52) u116 116),(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3284⟩⟩,⟨⟨⟨Z187,Z3577,Z187,Z187⟩,⟨(R u21 (R Z1065 u5 5) 21),(R (R Z4764 u8 8) u72 72),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨Z1765,Z5868,Z1765,Z1765⟩,⟨Z2799,Z7766,Z2799,Z2799⟩⟩,⟨⟨Z510,Z3825,Z510,Z510⟩,⟨Z1229,(R (R Z4846 u8 8) u72 72),Z1229,Z1229⟩,⟨Z2051,(R (R Z6988 u52 52) u116 116),Z2051,Z2051⟩,(R u121 Z2931 121)⟩,⟨⟨Z688,Z4104,Z688,Z688⟩,⟨(R u77 Z1476 77),Z5099,(R u77 Z1476 77),(R u77 Z1476 77)⟩,⟨(R u108 Z2270 108),Z7191,(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3195⟩,⟨⟨(R Z825 u72 72),Z4576,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u91 Z1580 91),Z5427,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2537,Z7643,Z2537,Z2537⟩,Z3306⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3312,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z830,Z4596,Z830,Z830⟩,⟨(R u91 Z1591 91),Z5452,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R (R Z2565 u18 18) u52 52),Z7650,(R (R Z2565 u18 18) u52 52),(R (R Z2565 u18 18) u52 52)⟩⟩,⟨⟨(R Z192 u72 72),Z3595,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u21 Z1098 21),(R (R Z4769 u8 8) u72 72),(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨Z1799,Z6714,Z1799,Z1799⟩,⟨Z2804,Z7775,Z2804,Z2804⟩⟩,⟨⟨(R u27 Z522 27),Z3839,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1238,(R (R Z4855 u8 8) u72 72),Z1238,Z1238⟩,⟨(R (R Z2061 u72 72) u103 103),Z6999,(R (R Z2061 u72 72) u103 103),(R (R Z2061 u72 72) u103 103)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u77 Z702 77),Z4156,(R u77 Z702 77),(R u77 Z702 77)⟩,⟨Z1500,Z5127,Z1500,Z1500⟩,⟨(R u108 Z2275 108),Z7233,(R u108 Z2275 108),(R u108 Z2275 108)⟩,(R Z3207 u110 110)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3359,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u82 Z925 82),Z4664,(R u82 Z925 82),(R u82 Z925 82)⟩,⟨Z1629,Z5530,Z1629,Z1629⟩,⟨Z2636,(R (R Z7682 u52 52) u116 116),Z2636,Z2636⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3645,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u82 Z1138 82),(R (R Z4789 u8 8) u72 72),(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨(R u108 Z1849 108),(R (R Z6823 u46 46) u110 110),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2841,(R (R (R (R Z7804 u46 46) u52 52) u110 110) u116 116),Z2841,Z2841⟩⟩,⟨⟨Z579,Z3876,Z579,Z579⟩,⟨(R u82 Z1347 82),(R (R Z4876 u8 8) u72 72),(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨(R (R Z2140 u44 44) u46 46),Z7030,(R (R Z2140 u44 44) u46 46),(R (R Z2140 u44 44) u46 46)⟩,(R u121 Z2976 121)⟩,⟨⟨(R u77 Z752 77),Z4276,(R u77 Z752 77),(R u77 Z752 77)⟩,⟨Z1516,Z5155,Z1516,Z1516⟩,⟨Z2395,(R (R Z7268 u52 52) u116 116),Z2395,Z2395⟩,Z3252⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3437,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u91 Z967 91),Z4732,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1649,Z5699,Z1649,Z1649⟩,⟨(R u101 Z2734 101),(R (R Z7727 u52 52) u116 116),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u77 (R u65 Z450 65) 77),Z3721,(R u77 (R u65 Z450 65) 77),(R u77 (R u65 Z450 65) 77)⟩,⟨Z1180,(R (R Z4806 u8 8) u72 72),Z1180,Z1180⟩,⟨(R u101 Z1901 101),(R (R Z6872 u46 46) u110 110),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2873,(R (R Z7840 u46 46) u110 110),Z2873,Z2873⟩⟩,⟨⟨Z605,(R (R Z4000 u8 8) u72 72),Z605,Z605⟩,⟨(R u91 Z1388 91),(R (R Z4900 u8 8) u72 72),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2201 108),(R (R Z7122 u46 46) u110 110),(R u108 Z2201 108),(R u108 Z2201 108)⟩,(R (R Z3100 u116 116) u123 123)⟩,⟨⟨Z777,Z4432,Z777,Z777⟩,⟨Z1537,Z5282,Z1537,Z1537⟩,⟨(R Z2434 u103 103),(R (R Z7438 u46 46) u110 110),(R Z2434 u103 103),(R Z2434 u103 103)⟩,Z3273⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3545,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1014 u52 52),(R (R Z4753 u8 8) u72 72),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1712,Z5751,Z1712,Z1712⟩,⟨Z2784,(R (R (R (R Z7755 u46 46) u52 52) u110 110) u116 116),Z2784,Z2784⟩⟩,⟨⟨Z496,Z3789,Z496,Z496⟩,⟨Z1205,(R (R Z4831 u8 8) u72 72),Z1205,Z1205⟩,⟨(R u37 Z1972 37),(R (R Z6942 u52 52) u116 116),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R Z2906 u116 116)⟩,⟨⟨(R u77 Z660 77),Z4064,(R u77 Z660 77),(R u77 Z660 77)⟩,⟨(R u91 Z1424 91),Z5073,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u108 Z2259 108),Z7151,(R u108 Z2259 108),(R u108 Z2259 108)⟩,Z3158⟩,⟨⟨Z804,Z4528,Z804,Z804⟩,⟨Z1553,Z5386,Z1553,Z1553⟩,⟨(R u108 Z2478 108),Z7467,(R u108 Z2478 108),(R u108 Z2478 108)⟩,Z3295⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3316,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u82 (R u65 Z866 65) 82),Z4612,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨(R u91 Z1598 91),Z5462,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2584,(R (R Z7661 u46 46) u110 110),Z2584,Z2584⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3613,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u21 Z1105 21),(R (R Z4774 u8 8) u72 72),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R Z1813 u103 103),(R (R Z6725 u46 46) u110 110),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2813,(R (R Z7785 u46 46) u110 110),Z2813,Z2813⟩⟩,⟨⟨(R u91 Z546 91),Z3858,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R Z1248 u72 72),(R (R Z4861 u8 8) u72 72),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u57 Z2076 57),(R (R Z7010 u46 46) u110 110),(R u57 Z2076 57),(R u57 Z2076 57)⟩,(R u57 Z2948 57)⟩,⟨⟨Z709,Z4200,Z709,Z709⟩,⟨Z1504,Z5135,Z1504,Z1504⟩,⟨(R u101 Z2313 101),(R (R Z7242 u46 46) u110 110),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3211⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3376,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u82 Z929 82),Z4680,(R u82 Z929 82),(R u82 Z929 82)⟩,⟨Z1634,Z5587,Z1634,Z1634⟩,⟨(R (R Z2644 u116 116) u123 123),(R (R Z7691 u46 46) u110 110),(R (R Z2644 u116 116) u123 123),(R (R Z2644 u116 116) u123 123)⟩⟩,⟨⟨Z343,Z3670,Z343,Z343⟩,⟨(R Z1145 u85 85),(R (R Z4794 u8 8) u72 72),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1857,Z6839,Z1857,Z1857⟩,⟨(R Z2853 u103 103),(R (R Z7808 u52 52) u116 116),(R Z2853 u103 103),(R Z2853 u103 103)⟩⟩,⟨⟨(R Z589 u44 44),Z3881,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u82 Z1353 82),(R (R Z4885 u8 8) u72 72),(R u82 Z1353 82),(R u82 Z1353 82)⟩,⟨Z2152,Z7034,Z2152,Z2152⟩,(R u121 Z2980 121)⟩,⟨⟨Z757,Z4308,Z757,Z757⟩,⟨Z1520,Z5174,Z1520,Z1520⟩,⟨Z2406,(R (R (R (R Z7279 u46 46) u52 52) u110 110) u116 116),Z2406,Z2406⟩,(R Z3260 u123 123)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3470,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u91 Z977 91),(R (R Z4738 u8 8) u72 72),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1653,Z5704,Z1653,Z1653⟩,⟨Z2753,Z7736,Z2753,Z2753⟩⟩,⟨⟨Z466,Z3758,Z466,Z466⟩,⟨Z1184,(R (R Z4811 u8 8) u72 72),Z1184,Z1184⟩,⟨(R u101 Z1935 101),(R (R Z6879 u52 52) u116 116),(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨(R Z2881 u52 52),(R (R Z7844 u52 52) u116 116),(R Z2881 u52 52),(R Z2881 u52 52)⟩⟩,⟨⟨(R u108 Z609 108),(R (R Z4016 u8 8) u72 72),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u27 Z1396 27),Z4905,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2211,Z7132,Z2211,Z2211⟩,(R u57 Z3112 57)⟩,⟨⟨Z783,Z4448,Z783,Z783⟩,⟨Z1541,Z5323,Z1541,Z1541⟩,⟨Z2445,(R (R Z7447 u46 46) u110 110),Z2445,Z2445⟩,Z3277⟩⟩,⟨⟨⟨Z161,Z3563,Z161,Z161⟩,⟨(R u82 Z1026 82),(R (R Z4757 u8 8) u72 72),(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨(R Z1735 u38 38),Z5815,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2792,(R (R Z7759 u52 52) u116 116),Z2792,Z2792⟩⟩,⟨⟨Z501,Z3813,Z501,Z501⟩,⟨Z1212,(R (R Z4838 u8 8) u72 72),Z1212,Z1212⟩,⟨Z2028,Z6972,Z2028,Z2028⟩,(R Z2911 u116 116)⟩,⟨⟨(R u77 (R Z668 u69 69) 77),Z4080,(R u77 (R Z668 u69 69) 77),(R u77 (R Z668 u69 69) 77)⟩,⟨(R u91 Z1428 91),Z5089,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u108 Z2263 108),(R (R Z7161 u46 46) u110 110),(R u108 Z2263 108),(R u108 Z2263 108)⟩,Z3180⟩,⟨⟨Z810,Z4548,Z810,Z810⟩,⟨(R u27 Z1560 27),Z5399,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2485 u110 110),(R (R Z7477 u46 46) u110 110),(R Z2485 u110 110),(R Z2485 u110 110)⟩,Z3299⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3326,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u82 Z914 82),Z4628,(R u82 Z914 82),(R u82 Z914 82)⟩,⟨Z1615,Z5492,Z1615,Z1615⟩,⟨(R Z2588 u116 116),(R (R Z7673 u46 46) u110 110),(R Z2588 u116 116),(R Z2588 u116 116)⟩⟩,⟨⟨Z293,Z3620,Z293,Z293⟩,⟨Z1115,(R (R Z4780 u8 8) u72 72),Z1115,Z1115⟩,⟨Z1818,(R (R Z6744 u52 52) u116 116),Z1818,Z1818⟩,⟨Z2829,Z7789,Z2829,Z2829⟩⟩,⟨⟨(R u91 Z555 91),Z3862,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R Z1252 u72 72),(R (R Z4866 u8 8) u72 72),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u121 Z2102 121),Z7015,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u57 Z2952 57)⟩,⟨⟨Z724,Z4216,Z724,Z724⟩,⟨Z1508,Z5141,Z1508,Z1508⟩,⟨(R u101 (R u77 Z2322 77) 101),Z7252,(R u101 (R u77 Z2322 77) 101),(R u101 (R u77 Z2322 77) 101)⟩,(R Z3234 u59 59)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3384,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u82 Z933 82),Z4696,(R u82 Z933 82),(R u82 Z933 82)⟩,⟨Z1641,Z5606,Z1641,Z1641⟩,⟨(R u37 Z2703 37),(R (R Z7701 u52 52) u116 116),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R (R (R Z350 u69 69) u72 72) u103 103),Z3694,(R (R (R Z350 u69 69) u72 72) u103 103),(R (R (R Z350 u69 69) u72 72) u103 103)⟩,⟨(R u21 Z1151 21),(R (R Z4798 u8 8) u72 72),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u37 Z1880 37),(R (R Z6850 u46 46) u110 110),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R Z2858 u103 103),(R (R Z7814 u52 52) u116 116),(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨Z593,Z3886,Z593,Z593⟩,⟨(R u27 Z1365 27),(R (R Z4890 u8 8) u72 72),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2163,(R (R Z7049 u52 52) u116 116),Z2163,Z2163⟩,Z3052⟩,⟨⟨(R u77 Z761 77),Z4372,(R u77 Z761 77),(R u77 Z761 77)⟩,⟨Z1528,Z5181,Z1528,Z1528⟩,⟨Z2418,(R (R Z7283 u52 52) u116 116),Z2418,Z2418⟩,Z3265⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3509,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z985,(R (R Z4745 u8 8) u72 72),Z985,Z985⟩,⟨Z1657,Z5734,Z1657,Z1657⟩,⟨Z2768,Z7740,Z2768,Z2768⟩⟩,⟨⟨Z478,Z3775,Z478,Z478⟩,⟨(R Z1196 u85 85),(R (R Z4816 u8 8) u72 72),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R Z1957 u110 110),(R (R Z6895 u46 46) u110 110),(R Z1957 u110 110),(R Z1957 u110 110)⟩,Z2889⟩,⟨⟨(R u77 Z645 77),(R (R Z4032 u8 8) u72 72),(R u77 Z645 77),(R u77 Z645 77)⟩,⟨(R u27 Z1400 27),Z4962,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2251 108),(R (R Z7139 u46 46) u110 110),(R u108 Z2251 108),(R u108 Z2251 108)⟩,(R u121 Z3136 121)⟩,⟨⟨Z790,Z4468,Z790,Z790⟩,⟨Z1545,Z5354,Z1545,Z1545⟩,⟨(R Z2460 u44 44),Z7451,(R Z2460 u44 44),(R Z2460 u44 44)⟩,Z3281⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3570,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R Z1040 u116 116),(R (R Z4761 u8 8) u72 72),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1761,Z5850,Z1761,Z1761⟩,⟨Z2796,(R (R Z7763 u52 52) u116 116),Z2796,Z2796⟩⟩,⟨⟨Z507,Z3820,Z507,Z507⟩,⟨(R Z1224 u8 8),(R (R Z4843 u8 8) u72 72),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R (R Z2037 u8 8) u38 38),Z6982,(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,(R u57 Z2924 57)⟩,⟨⟨Z682,Z4095,Z682,Z682⟩,⟨Z1447,Z5093,Z1447,Z1447⟩,⟨(R u108 Z2267 108),(R (R Z7167 u52 52) u116 116),(R u108 Z2267 108),(R u108 Z2267 108)⟩,Z3186⟩,⟨⟨Z819,Z4564,Z819,Z819⟩,⟨(R u27 Z1570 27),Z5417,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u121 Z2519 121),(R (R Z7484 u52 52) u116 116),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3303⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3351,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u82 Z921 82),Z4648,(R u82 Z921 82),(R u82 Z921 82)⟩,⟨Z1624,Z5506,Z1624,Z1624⟩,⟨(R (R Z2616 u52 52) u59 59),(R (R Z7677 u46 46) u110 110),(R (R Z2616 u52 52) u59 59),(R (R Z2616 u52 52) u59 59)⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),Z3639,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R u82 Z1134 82),(R (R Z4784 u8 8) u72 72),(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨Z1831,(R (R Z6760 u52 52) u116 116),Z1831,Z1831⟩,⟨Z2834,Z7794,Z2834,Z2834⟩⟩,⟨⟨Z565,Z3868,Z565,Z565⟩,⟨(R (R Z1329 u18 18) u25 25),(R (R Z4872 u8 8) u72 72),(R (R Z1329 u18 18) u25 25),(R (R Z1329 u18 18) u25 25)⟩,⟨Z2117,(R (R Z7025 u46 46) u110 110),Z2117,Z2117⟩,(R u57 Z2956 57)⟩,⟨⟨Z742,Z4240,Z742,Z742⟩,⟨Z1512,Z5146,Z1512,Z1512⟩,⟨Z2388,(R (R Z7259 u46 46) u110 110),Z2388,Z2388⟩,Z3245⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3390,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u27 Z941 27),Z4716,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1645,Z5676,Z1645,Z1645⟩,⟨(R u37 Z2714 37),(R (R (R (R Z7719 u46 46) u52 52) u110 110) u116 116),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u77 (R u65 Z437 65) 77),Z3715,(R u77 (R u65 Z437 65) 77),(R u77 (R u65 Z437 65) 77)⟩,⟨(R u21 Z1162 21),(R (R Z4802 u8 8) u72 72),(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u101 Z1891 101),(R (R Z6859 u52 52) u116 116),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2863,(R (R Z7836 u46 46) u110 110),Z2863,Z2863⟩⟩,⟨⟨(R u108 Z600 108),(R (R Z3988 u8 8) u72 72),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u91 Z1379 91),(R (R Z4895 u8 8) u72 72),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R (R Z2194 u44 44) u59 59),(R (R Z7112 u46 46) u110 110),(R (R Z2194 u44 44) u59 59),(R (R Z2194 u44 44) u59 59)⟩,(R (R (R Z3077 u44 44) u52 52) u59 59)⟩,⟨⟨(R u77 Z766 77),Z4400,(R u77 Z766 77),(R u77 Z766 77)⟩,⟨Z1533,Z5190,Z1533,Z1533⟩,⟨(R Z2429 u103 103),(R (R Z7428 u46 46) u110 110),(R Z2429 u103 103),(R Z2429 u103 103)⟩,Z3269⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3519,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1010 u18 18),(R (R Z4749 u8 8) u72 72),(R Z1010 u18 18),(R Z1010 u18 18)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5747,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R Z2778 u38 38),Z7745,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z485,Z3783,Z485,Z485⟩,⟨(R Z1200 u85 85),(R (R Z4822 u8 8) u72 72),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u37 Z1962 37),Z6934,(R u37 Z1962 37),(R u37 Z1962 37)⟩,Z2899⟩,⟨⟨(R u77 Z651 77),(R (R Z4044 u8 8) u72 72),(R u77 Z651 77),(R u77 Z651 77)⟩,⟨(R u27 Z1404 27),Z5039,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2255 108),Z7144,(R u108 Z2255 108),(R u108 Z2255 108)⟩,(R u121 Z3143 121)⟩,⟨⟨(R Z799 u8 8),Z4512,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1549,Z5366,Z1549,Z1549⟩,⟨(R u108 Z2468 108),Z7459,(R u108 Z2468 108),(R u108 Z2468 108)⟩,Z3291⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3578,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u21 (R Z1066 u5 5) 21),(R (R Z4765 u8 8) u72 72),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨Z1773,Z5869,Z1773,Z1773⟩,⟨Z2800,(R (R Z7770 u46 46) u110 110),Z2800,Z2800⟩⟩,⟨⟨Z511,Z3829,Z511,Z511⟩,⟨Z1231,(R (R Z4847 u8 8) u72 72),Z1231,Z1231⟩,⟨Z2054,Z6992,Z2054,Z2054⟩,(R u121 Z2932 121)⟩,⟨⟨(R (R Z694 u13 13) u46 46),Z4108,(R (R Z694 u13 13) u46 46),(R (R Z694 u13 13) u46 46)⟩,⟨Z1477,Z5100,Z1477,Z1477⟩,⟨(R u108 Z2271 108),(R (R Z7196 u46 46) u110 110),(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3197⟩,⟨⟨Z826,Z4580,Z826,Z826⟩,⟨(R u91 Z1584 91),Z5431,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2541,Z7644,Z2541,Z2541⟩,Z3307⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3313,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u21 (R u1 Z842 1) 21),Z4600,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u91 Z1592 91),Z5457,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2573,(R (R Z7654 u46 46) u110 110),Z2573,Z2573⟩⟩,⟨⟨(R Z193 u72 72),Z3596,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u21 Z1099 21),(R (R Z4770 u8 8) u72 72),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z1801,Z6716,Z1801,Z1801⟩,⟨Z2805,(R (R Z7782 u46 46) u110 110),Z2805,Z2805⟩⟩,⟨⟨(R u27 Z531 27),Z3840,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1240,(R (R Z4856 u8 8) u72 72),Z1240,Z1240⟩,⟨(R (R Z2062 u72 72) u103 103),(R (R Z7003 u46 46) u110 110),(R (R Z2062 u72 72) u103 103),(R (R Z2062 u72 72) u103 103)⟩,(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩,⟨⟨(R u77 Z703 77),Z4160,(R u77 Z703 77),(R u77 Z703 77)⟩,⟨Z1501,Z5128,Z1501,Z1501⟩,⟨Z2276,(R (R Z7234 u52 52) u116 116),Z2276,Z2276⟩,(R Z3208 u110 110)⟩⟩,⟨⟨⟨Z35,Z3372,Z35,Z35⟩,⟨(R u82 Z926 82),Z4668,(R u82 Z926 82),(R u82 Z926 82)⟩,⟨Z1630,Z5568,Z1630,Z1630⟩,⟨Z2639,(R (R Z7683 u52 52) u116 116),Z2639,Z2639⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3661,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u82 Z1139 82),(R (R Z4790 u8 8) u72 72),(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨Z1851,(R (R Z6825 u52 52) u116 116),Z1851,Z1851⟩,⟨Z2845,(R (R Z7805 u46 46) u110 110),Z2845,Z2845⟩⟩,⟨⟨Z582,Z3877,Z582,Z582⟩,⟨(R u82 Z1350 82),(R (R Z4879 u8 8) u72 72),(R u82 Z1350 82),(R u82 Z1350 82)⟩,⟨(R (R Z2143 u44 44) u46 46),(R (R Z7031 u52 52) u116 116),(R (R Z2143 u44 44) u46 46),(R (R Z2143 u44 44) u46 46)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u77 Z753 77),Z4280,(R u77 Z753 77),(R u77 Z753 77)⟩,⟨Z1517,Z5163,Z1517,Z1517⟩,⟨Z2398,Z7269,Z2398,Z2398⟩,Z3257⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3439,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u91 Z970 91),(R (R Z4733 u8 8) u72 72),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1650,Z5700,Z1650,Z1650⟩,⟨(R u101 Z2738 101),(R (R Z7728 u52 52) u116 116),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z459,Z3722,Z459,Z459⟩,⟨Z1181,(R (R Z4807 u8 8) u72 72),Z1181,Z1181⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u103 103),(R (R Z6873 u46 46) u110 110),(R (R u101 (R Z1904 u69 69) 101) u103 103),(R (R u101 (R Z1904 u69 69) 101) u103 103)⟩,⟨Z2874,(R (R Z7841 u46 46) u110 110),Z2874,Z2874⟩⟩,⟨⟨(R u108 Z606 108),(R (R Z4004 u8 8) u72 72),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u91 Z1390 91),(R (R Z4901 u8 8) u72 72),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2203 108),(R (R Z7124 u52 52) u116 116),(R u108 Z2203 108),(R u108 Z2203 108)⟩,Z3105⟩,⟨⟨Z778,Z4436,Z778,Z778⟩,⟨Z1538,Z5313,Z1538,Z1538⟩,⟨Z2435,Z7439,Z2435,Z2435⟩,Z3274⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3546,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u82 Z1016 82),(R (R Z4754 u8 8) u72 72),(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨Z1726,Z5752,Z1726,Z1726⟩,⟨Z2786,(R (R Z7756 u46 46) u110 110),Z2786,Z2786⟩⟩,⟨⟨Z497,Z3791,Z497,Z497⟩,⟨Z1206,(R (R Z4834 u8 8) u72 72),Z1206,Z1206⟩,⟨(R u37 Z1973 37),Z6943,(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R Z2907 u116 116)⟩,⟨⟨(R u77 Z663 77),Z4068,(R u77 Z663 77),(R u77 Z663 77)⟩,⟨(R u91 Z1425 91),Z5074,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2260 108),(R (R Z7158 u46 46) u110 110),(R u108 Z2260 108),(R u108 Z2260 108)⟩,Z3167⟩,⟨⟨Z806,Z4532,Z806,Z806⟩,⟨(R u27 Z1554 27),Z5387,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u108 Z2479 108),(R (R Z7474 u46 46) u110 110),(R u108 Z2479 108),(R u108 Z2479 108)⟩,Z3296⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3317,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u82 Z910 82),Z4616,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1603,Z5463,Z1603,Z1603⟩,⟨(R u82 Z2585 82),(R (R Z7663 u52 52) u116 116),(R u82 Z2585 82),(R u82 Z2585 82)⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3614,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z1109,(R (R Z4776 u8 8) u72 72),Z1109,Z1109⟩,⟨(R Z1814 u103 103),(R (R Z6727 u52 52) u116 116),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2815,(R (R Z7786 u46 46) u110 110),Z2815,Z2815⟩⟩,⟨⟨(R u91 Z548 91),Z3859,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1249,(R (R Z4863 u8 8) u72 72),Z1249,Z1249⟩,⟨(R u121 Z2093 121),(R (R Z7012 u52 52) u116 116),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u57 Z2949 57)⟩,⟨⟨Z711,Z4204,Z711,Z711⟩,⟨Z1505,Z5136,Z1505,Z1505⟩,⟨(R u101 Z2316 101),(R (R Z7244 u52 52) u116 116),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3219⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3378,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u82 Z930 82),Z4684,(R u82 Z930 82),(R u82 Z930 82)⟩,⟨Z1635,Z5596,Z1635,Z1635⟩,⟨(R (R Z2645 u116 116) u123 123),(R (R Z7693 u52 52) u116 116),(R (R Z2645 u116 116) u123 123),(R (R Z2645 u116 116) u123 123)⟩⟩,⟨⟨(R (R Z347 u69 69) u72 72),Z3689,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨Z1148,(R (R Z4795 u8 8) u72 72),Z1148,Z1148⟩,⟨(R u108 Z1859 108),(R (R Z6842 u46 46) u110 110),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R Z2855 u103 103),Z7809,(R Z2855 u103 103),(R Z2855 u103 103)⟩⟩,⟨⟨(R Z590 u44 44),Z3882,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R Z1356 u89 89),(R (R Z4886 u8 8) u72 72),(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨(R u108 Z2157 108),Z7043,(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u121 Z2981 121)⟩,⟨⟨Z758,Z4312,Z758,Z758⟩,⟨Z1524,Z5175,Z1524,Z1524⟩,⟨Z2407,(R (R Z7280 u46 46) u110 110),Z2407,Z2407⟩,(R Z3262 u123 123)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3472,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u91 Z979 91),(R (R Z4740 u8 8) u72 72),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1654,Z5705,Z1654,Z1654⟩,⟨Z2754,(R (R Z7737 u52 52) u116 116),Z2754,Z2754⟩⟩,⟨⟨Z471,Z3760,Z471,Z471⟩,⟨Z1193,(R (R Z4812 u8 8) u72 72),Z1193,Z1193⟩,⟨(R u101 Z1937 101),(R (R Z6880 u52 52) u116 116),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R Z2884 u52 52),(R (R Z7845 u52 52) u116 116),(R Z2884 u52 52),(R Z2884 u52 52)⟩⟩,⟨⟨(R u108 Z610 108),(R (R Z4020 u8 8) u72 72),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u27 Z1397 27),Z4910,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2214,(R (R Z7133 u52 52) u116 116),Z2214,Z2214⟩,(R u57 Z3117 57)⟩,⟨⟨Z784,Z4456,Z784,Z784⟩,⟨Z1542,Z5331,Z1542,Z1542⟩,⟨Z2455,Z7448,Z2455,Z2455⟩,Z3278⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3564,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u82 Z1027 82),(R (R Z4758 u8 8) u72 72),(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨Z1755,Z5816,Z1755,Z1755⟩,⟨Z2793,Z7760,Z2793,Z2793⟩⟩,⟨⟨Z504,Z3814,Z504,Z504⟩,⟨Z1214,(R (R Z4839 u8 8) u72 72),Z1214,Z1214⟩,⟨(R (R Z2033 u8 8) u38 38),(R (R Z6976 u46 46) u110 110),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,(R u57 Z2915 57)⟩,⟨⟨(R u77 (R Z669 u69 69) 77),Z4084,(R u77 (R Z669 u69 69) 77),(R u77 (R Z669 u69 69) 77)⟩,⟨(R u91 Z1429 91),Z5090,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u108 Z2264 108),(R (R Z7162 u46 46) u110 110),(R u108 Z2264 108),(R u108 Z2264 108)⟩,(R Z3181 u46 46)⟩,⟨⟨Z813,Z4552,Z813,Z813⟩,⟨(R u27 Z1564 27),Z5401,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u57 Z2490 57),(R (R Z7478 u46 46) u110 110),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3300⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3337,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u82 Z916 82),Z4636,(R u82 Z916 82),(R u82 Z916 82)⟩,⟨Z1620,Z5493,Z1620,Z1620⟩,⟨Z2594,(R (R (R (R Z7674 u46 46) u52 52) u110 110) u116 116),Z2594,Z2594⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z3632,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R Z1121 u18 18),(R (R Z4781 u8 8) u72 72),(R Z1121 u18 18),(R Z1121 u18 18)⟩,⟨Z1819,Z6754,Z1819,Z1819⟩,⟨Z2830,(R (R Z7791 u52 52) u116 116),Z2830,Z2830⟩⟩,⟨⟨(R u91 Z557 91),Z3863,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1253 u72 72),(R (R Z4867 u8 8) u72 72),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u121 Z2106 121),(R (R Z7022 u46 46) u110 110),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u57 Z2953 57)⟩,⟨⟨Z729,Z4220,Z729,Z729⟩,⟨Z1509,Z5142,Z1509,Z1509⟩,⟨Z2382,(R (R Z7253 u52 52) u116 116),Z2382,Z2382⟩,(R Z3236 u59 59)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3385,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u82 Z934 82),Z4704,(R u82 Z934 82),(R u82 Z934 82)⟩,⟨Z1642,Z5659,Z1642,Z1642⟩,⟨(R u37 Z2708 37),Z7703,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R (R Z352 u69 69) u103 103),Z3696,(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨(R u21 Z1152 21),(R (R Z4799 u8 8) u72 72),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u37 Z1885 37),(R (R Z6852 u52 52) u116 116),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2859,(R (R (R (R Z7833 u46 46) u52 52) u110 110) u116 116),Z2859,Z2859⟩⟩,⟨⟨(R u108 Z595 108),(R (R Z3976 u8 8) u72 72),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u27 Z1371 27),(R (R Z4891 u8 8) u72 72),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R Z2168 u110 110),(R (R Z7076 u46 46) u110 110),(R Z2168 u110 110),(R Z2168 u110 110)⟩,(R (R (R Z3073 u44 44) u52 52) u59 59)⟩,⟨⟨(R u77 Z763 77),Z4384,(R u77 Z763 77),(R u77 Z763 77)⟩,⟨Z1529,Z5187,Z1529,Z1529⟩,⟨Z2420,(R (R Z7287 u52 52) u116 116),Z2420,Z2420⟩,Z3266⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3510,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z989,(R (R Z4746 u8 8) u72 72),Z989,Z989⟩,⟨Z1658,Z5735,Z1658,Z1658⟩,⟨Z2771,(R (R Z7742 u46 46) u110 110),Z2771,Z2771⟩⟩,⟨⟨Z480,Z3776,Z480,Z480⟩,⟨(R Z1197 u85 85),(R (R Z4817 u8 8) u72 72),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u37 Z1959 37),(R (R Z6897 u52 52) u116 116),(R u37 Z1959 37),(R u37 Z1959 37)⟩,Z2893⟩,⟨⟨(R u77 Z647 77),(R (R Z4035 u8 8) u72 72),(R u77 Z647 77),(R u77 Z647 77)⟩,⟨(R u27 Z1401 27),Z4980,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2252 108),(R (R Z7141 u52 52) u116 116),(R u108 Z2252 108),(R u108 Z2252 108)⟩,(R u121 Z3137 121)⟩,⟨⟨Z793,Z4476,Z793,Z793⟩,⟨Z1546,Z5359,Z1546,Z1546⟩,⟨(R (R Z2461 u44 44) u46 46),Z7452,(R (R Z2461 u44 44) u46 46),(R (R Z2461 u44 44) u46 46)⟩,Z3282⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3572,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u21 Z1043 21),(R (R Z4762 u8 8) u72 72),(R u21 Z1043 21),(R u21 Z1043 21)⟩,⟨Z1762,Z5851,Z1762,Z1762⟩,⟨Z2797,(R (R Z7764 u52 52) u116 116),Z2797,Z2797⟩⟩,⟨⟨Z508,Z3823,Z508,Z508⟩,⟨(R Z1225 u8 8),(R (R Z4844 u8 8) u72 72),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2048,Z6983,Z2048,Z2048⟩,(R u57 Z2926 57)⟩,⟨⟨Z683,Z4096,Z683,Z683⟩,⟨(R u21 Z1449 21),Z5096,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R u108 Z2268 108),(R (R Z7168 u52 52) u116 116),(R u108 Z2268 108),(R u108 Z2268 108)⟩,Z3188⟩,⟨⟨Z822,Z4568,Z822,Z822⟩,⟨(R u27 Z1571 27),Z5420,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u121 Z2525 121),(R (R Z7485 u52 52) u116 116),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3304⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3352,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u82 Z922 82),Z4652,(R u82 Z922 82),(R u82 Z922 82)⟩,⟨Z1626,Z5507,Z1626,Z1626⟩,⟨(R (R Z2618 u52 52) u59 59),(R (R Z7678 u52 52) u116 116),(R (R Z2618 u52 52) u59 59),(R (R Z2618 u52 52) u59 59)⟩⟩,⟨⟨(R Z298 u69 69),Z3641,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1135,(R (R Z4785 u8 8) u72 72),Z1135,Z1135⟩,⟨Z1845,Z6783,Z1845,Z1845⟩,⟨Z2836,Z7795,Z2836,Z2836⟩⟩,⟨⟨Z567,Z3873,Z567,Z567⟩,⟨(R Z1330 u25 25),(R (R Z4873 u8 8) u72 72),(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨Z2126,(R (R Z7026 u46 46) u110 110),Z2126,Z2126⟩,(R u121 Z2973 121)⟩,⟨⟨Z744,Z4244,Z744,Z744⟩,⟨Z1513,Z5147,Z1513,Z1513⟩,⟨Z2389,(R (R Z7261 u52 52) u116 116),Z2389,Z2389⟩,Z3246⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3415,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u27 Z945 27),Z4720,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1646,Z5677,Z1646,Z1646⟩,⟨(R u37 (R u21 Z2716 21) 37),(R (R Z7720 u46 46) u110 110),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨(R u65 Z441 65),Z3716,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u21 Z1163 21),(R (R Z4803 u8 8) u72 72),(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u101 Z1892 101),(R (R Z6869 u46 46) u110 110),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2867,(R (R (R (R Z7837 u46 46) u52 52) u110 110) u116 116),Z2867,Z2867⟩⟩,⟨⟨Z602,(R (R Z3992 u8 8) u72 72),Z602,Z602⟩,⟨(R u91 Z1380 91),(R (R Z4896 u8 8) u72 72),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R (R Z2195 u44 44) u59 59),(R (R Z7114 u52 52) u116 116),(R (R Z2195 u44 44) u59 59),(R (R Z2195 u44 44) u59 59)⟩,(R u108 Z3090 108)⟩,⟨⟨Z768,Z4404,Z768,Z768⟩,⟨Z1534,Z5191,Z1534,Z1534⟩,⟨(R Z2430 u103 103),(R (R Z7430 u52 52) u116 116),(R Z2430 u103 103),(R Z2430 u103 103)⟩,Z3270⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3521,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1011 u18 18) u52 52),(R (R Z4750 u8 8) u72 72),(R (R Z1011 u18 18) u52 52),(R (R Z1011 u18 18) u52 52)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5748,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R Z2779 u38 38),Z7746,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z486,Z3784,Z486,Z486⟩,⟨Z1201,(R (R Z4826 u8 8) u72 72),Z1201,Z1201⟩,⟨(R u37 Z1969 37),Z6935,(R u37 Z1969 37),(R u37 Z1969 37)⟩,Z2900⟩,⟨⟨(R u77 Z654 77),(R (R Z4048 u8 8) u72 72),(R u77 Z654 77),(R u77 Z654 77)⟩,⟨(R u91 Z1421 91),Z5065,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2256 108),(R (R Z7146 u46 46) u110 110),(R u108 Z2256 108),(R u108 Z2256 108)⟩,(R u121 Z3144 121)⟩,⟨⟨(R Z801 u8 8),Z4516,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1550,Z5370,Z1550,Z1550⟩,⟨Z2469,(R (R Z7462 u46 46) u110 110),Z2469,Z2469⟩,Z3292⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3579,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u21 (R Z1067 u5 5) 21),(R (R Z4766 u8 8) u72 72),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨Z1787,Z5870,Z1787,Z1787⟩,⟨Z2801,(R (R Z7772 u52 52) u116 116),Z2801,Z2801⟩⟩,⟨⟨Z512,Z3830,Z512,Z512⟩,⟨Z1232,(R (R Z4848 u8 8) u72 72),Z1232,Z1232⟩,⟨(R Z2058 u103 103),(R (R Z6995 u46 46) u110 110),(R Z2058 u103 103),(R Z2058 u103 103)⟩,(R u121 Z2933 121)⟩,⟨⟨(R u77 Z698 77),Z4112,(R u77 Z698 77),(R u77 Z698 77)⟩,⟨(R u77 Z1483 77),Z5104,(R u77 Z1483 77),(R u77 Z1483 77)⟩,⟨(R u108 Z2272 108),(R (R Z7198 u52 52) u116 116),(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3199⟩,⟨⟨(R Z827 u72 72),Z4584,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u91 Z1585 91),Z5432,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2547,(R (R Z7646 u46 46) u110 110),Z2547,Z2547⟩,Z3308⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34877 ok34877)
