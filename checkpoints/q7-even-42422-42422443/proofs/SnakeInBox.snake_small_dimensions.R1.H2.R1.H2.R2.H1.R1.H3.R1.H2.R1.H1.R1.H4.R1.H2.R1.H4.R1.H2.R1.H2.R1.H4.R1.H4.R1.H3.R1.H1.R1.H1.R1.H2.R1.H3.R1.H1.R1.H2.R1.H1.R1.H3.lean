import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s34303 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359103) (lf 96764405792816) (lf 57349)) (node (lf 88255274414894044026257412) (lf 7896071256936496496698) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 14027399305) (lf 630578718649188360) (lf 14027399305) (lf 14027399305)) (node (lf 8121131061) (lf 8707854072781503954958) (lf 8121131061) (lf 8121131061))) (node (node (lf 1155085) (lf 123156980039726) (lf 1155085) (lf 1155085)) (node (lf 97318390243469) (lf 806221308240166920) (lf 97318390243469) (lf 97318390243469)) (node (lf 68725718605909) (lf 9127378952) (lf 68725718605909) (lf 68725718605909)) (node (lf 2105473) (lf 8707800032884510294036) (lf 2105473) (lf 2105473))) (node (node (lf 10330428900450345598984) (lf 8412471985918548705304) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 33538661720085) (lf 1062947927880466446) (lf 33538661720085) (lf 33538661720085)) (node (lf 6913040483) (lf 6051252709085342334988) (lf 6913040483) (lf 6913040483)) (node (lf 3375385) (lf 90170691190816) (lf 3375385) (lf 3375385))) (node (node (lf 990879889489035404) (lf 1008916278968844328) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 35738221977645) (lf 13959618640) (lf 35738221977645) (lf 35738221977645)) (node (lf 138554371768492) (lf 666610814203101198) (lf 138554371768492) (lf 138554371768492)) (node (lf 3162443) (lf 1062939679261163556) (lf 3162443) (lf 3162443)))) (node (node (node (lf 872488965) (lf 126454038577176) (lf 1062971565098647612) (lf 872488965)) (node (lf 8412526040113556504708) (lf 8412724209487914467392) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 132506252353737) (lf 8190993954647226564616) (lf 132506252353737) (lf 132506252353737)) (node (lf 974935) (lf 8707556838504631844884) (lf 974935) (lf 974935))) (node (node (lf 95668115988614) (lf 105565599039546) (lf 95668115988614) (lf 95668115988614)) (node (lf 11142112670088899641358) (lf 990866690986631176) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 138553499295900) (lf 936823494653034504) (lf 138553499295900) (lf 138553499295900)) (node (lf 116061638510497148122693696) (lf 8117288053041151606810) (lf 116061638510497148122693696) (lf 116061638510497148122693696))) (node (node (lf 1269787) (lf 8855220867485170778140) (lf 1269787) (lf 1269787)) (node (lf 1515687) (lf 936830091722645524) (lf 1515687) (lf 1515687)) (node (lf 129757741858980) (lf 8191093036038052151308) (lf 129757741858980) (lf 129757741858980)) (node (lf 3359011) (lf 129753110380576) (lf 3359011) (lf 3359011))) (node (node (lf 105014166282395) (lf 9150666016837537234984) (lf 105014166282395) (lf 105014166282395)) (node (lf 8523341883) (lf 1062947930162167856) (lf 8523341883) (lf 8523341883)) (node (lf 70926084202605) (lf 693632415322816526) (lf 70926084202605) (lf 70926084202605)) (node (lf 3490135) (lf 8707863092075386617892) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1105927) (lf 105563719991326) (lf 140746079191110) (lf 1105927)) (node (lf 3288670245) (lf 1117018065336205412) (lf 3288670245) (lf 3288670245)) (node (lf 14832803989) (lf 6051225685288554807304) (lf 14832803989) (lf 14832803989)) (node (lf 17114833147) (lf 7674584206371291693076) (lf 17114833147) (lf 17114833147))) (node (node (lf 83418980732527781374738436) (lf 15302459492) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 62126769446953) (lf 9395658764) (lf 62126769446953) (lf 62126769446953)) (node (lf 53332690051153) (lf 1062924286232985608) (lf 53332690051153) (lf 53332690051153)) (node (lf 9482770504547611443392) (lf 129752707727386) (lf 9482770504547611443392) (lf 9482770504547611443392))) (node (node (lf 33537319477275) (lf 7084306415907579953182) (lf 33537319477275) (lf 33537319477275)) (node (lf 3825639449) (lf 990890334647713818) (lf 3825639449) (lf 3825639449)) (node (lf 7584145449) (lf 8707655913298387664908) (lf 7584145449) (lf 7584145449)) (node (lf 3359031) (lf 999887084515278880) (lf 3359031) (lf 3359031))) (node (node (lf 53328528793629) (lf 1035937877001551916) (lf 53328528793629) (lf 53328528793629)) (node (lf 35738356162593) (lf 129754385449030) (lf 35738356162593) (lf 35738356162593)) (node (lf 8657969201) (lf 8117306060842591354894) (lf 8657969201) (lf 8657969201)) (node (lf 3539297) (lf 14764703804) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1188972292462395396) (lf 131952670539816) (lf 1153043558988365918) (lf 1188972292462395396)) (node (lf 828755251310133384) (lf 9372063005305799114848) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 16711950537) (lf 8191075019440519381000) (lf 16711950537) (lf 16711950537)) (node (lf 1153060609606975724) (lf 8117360107336654782484) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 5838659591) (lf 138553498501216) (lf 5838659591) (lf 5838659591)) (node (lf 864788446912544936) (lf 1112518859728715788) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 123710025212065) (lf 666609715362562060) (lf 123710025212065) (lf 123710025212065)) (node (lf 3244301) (lf 999883785980395546) (lf 3244301) (lf 3244301))) (node (node (lf 51131384569877) (lf 8264925063722461151272) (lf 51131384569877) (lf 51131384569877)) (node (lf 16711622825) (lf 806241101328810020) (lf 16711622825) (lf 16711622825)) (node (lf 59930565189677) (lf 9445669791436188024844) (lf 59930565189677) (lf 59930565189677)) (node (lf 3408193) (lf 96768029491236) (lf 3408193) (lf 3408193))) (node (node (lf 1008894837821505688) (lf 8264979113515059462196) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 141300197695649) (lf 1153035865829670992) (lf 141300197695649) (lf 141300197695649)) (node (lf 2007267) (lf 8191147080333092323342) (lf 2007267) (lf 2007267)) (node (lf 3482023) (lf 122060555403356) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 155655) (lf 3539327) (lf 936845486898937904) (lf 155655)) (node (lf 99517413499043) (lf 9298023806540972556346) (lf 99517413499043) (lf 99517413499043)) (node (lf 1827025) (lf 8190984947447971807240) (lf 1827025) (lf 1827025)) (node (lf 16980582645) (lf 9445732842930482954254) (lf 16980582645) (lf 16980582645))) (node (node (lf 9887652997285959254020) (lf 136351119769646) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 96768634421388) (lf 806225706286743560) (lf 96768634421388) (lf 96768634421388)) (node (lf 68725718556701) (lf 129751499767816) (lf 68725718556701) (lf 68725718556701)) (node (lf 70927023841345) (lf 8707854076080038838292) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 88520954929289) (lf 8855464059666025971736) (lf 88520954929289) (lf 88520954929289)) (node (lf 134702322458773) (lf 78073312428046) (lf 134702322458773) (lf 134702322458773)) (node (lf 15504007331) (lf 720652910891106316) (lf 15504007331) (lf 15504007331)) (node (lf 3522841) (lf 7674584212968361459744) (lf 3522841) (lf 3522841))) (node (node (lf 18144022421519) (lf 1117002670025932840) (lf 18144022421519) (lf 18144022421519)) (node (lf 33538661785629) (lf 14899634270) (lf 33538661785629) (lf 33538661785629)) (node (lf 69826572574823) (lf 8191020979543525720078) (lf 69826572574823) (lf 69826572574823)) (node (lf 3293515) (lf 999889283538534436) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1409392645) (lf 92369446043676) (lf 1062963868517138502) (lf 1409392645)) (node (lf 3154436131) (lf 9298185939426093072448) (lf 3154436131) (lf 3154436131)) (node (lf 14430134419) (lf 5682263782215928414216) (lf 14430134419) (lf 14430134419)) (node (lf 2023639) (lf 6493974571253223391252) (lf 2023639) (lf 2023639))) (node (node (lf 1812127763) (lf 131953878499386) (lf 1812127763) (lf 1812127763)) (node (lf 855780697969049742) (lf 98415418392584) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 53332690001951) (lf 1152996279988043784) (lf 53332690001951) (lf 53332690001951)) (node (lf 141304358969585) (lf 738675005310926874) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 85232590957989897477251082) (lf 8855301932278463594524) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1466535) (lf 990873288056397844) (lf 1466535) (lf 1466535)) (node (lf 6913024071) (lf 96766418878476) (lf 6913024071) (lf 6913024071)) (node (lf 3375405) (lf 7674638256163890004000) (lf 3375405) (lf 3375405))) (node (node (lf 122608365609119) (lf 8412499018511429255212) (lf 122608365609119) (lf 122608365609119)) (node (lf 12953575611) (lf 4698112051) (lf 12953575611) (lf 12953575611)) (node (lf 7584211025) (lf 6493974567954688507918) (lf 7584211025) (lf 7584211025)) (node (lf 3244381) (lf 9445795905419894161444) (lf 3244381) (lf 3244381)))) (node (node (node (lf 2617368583) (lf 125354929586206) (lf 9445723872015111913552) (lf 2617368583)) (node (lf 3288670217) (lf 1117024662405972080) (lf 3288670217) (lf 3288670217)) (node (lf 52232641372183) (lf 693629114103578632) (lf 52232641372183) (lf 52232641372183)) (node (lf 2072701) (lf 738671710131486740) (lf 2072701) (lf 2072701))) (node (node (lf 99516339658901) (lf 16913072252) (lf 99516339658901) (lf 99516339658901)) (node (lf 11216124835161333678120) (lf 806241099718197260) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 53332689952801) (lf 6493893502061884063756) (lf 53332689952801) (lf 53332689952801)) (node (lf 3227907) (lf 792718201510559770) (lf 3227907) (lf 3227907))) (node (node (lf 51129237069845) (lf 8412580075608140677150) (lf 51129237069845) (lf 51129237069845)) (node (lf 8120705081) (lf 1112479278651703328) (lf 8120705081) (lf 8120705081)) (node (lf 8120999977) (lf 1062926485121630220) (lf 8120999977) (lf 8120999977)) (node (lf 3506487) (lf 8707800039481580060704) (lf 3506487) (lf 3506487))) (node (node (lf 10625612834976808796184) (lf 8486529189186280128556) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 70922862567457) (lf 990906273405468723) (lf 70922862567457) (lf 70922862567457)) (node (lf 141303419347121) (lf 96766553096206) (lf 141303419347121) (lf 141303419347121)) (node (lf 3539307) (lf 17180917820) (lf 3539307) (lf 3539307)))) (node (node (node (lf 110512261111943) (lf 98967589650476) (lf 110512261111943) (lf 110512261111943)) (node (lf 33538393350181) (lf 9298240002412830916708) (lf 33538393350181) (lf 33538393350181)) (node (lf 1117015867253227720) (lf 90169080578056) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 1153060609204256988) (lf 81368558567444) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 14429642899) (lf 138553766936676) (lf 14429642899) (lf 14429642899)) (node (lf 1080969475564880040) (lf 1153057303689166860) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 141302345490593) (lf 8707529812508821061644) (lf 141302345490593) (lf 141302345490593)) (node (lf 3162383) (lf 8117504225823265783834) (lf 3162383) (lf 3162383))) (node (node (lf 121506840682651) (lf 9371729708147047514152) (lf 121506840682651) (lf 121506840682651)) (node (lf 137451705688242) (lf 990890335318802468) (lf 137451705688242) (lf 137451705688242)) (node (lf 13429734148749317144620) (lf 9445723834631716569100) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3178821) (lf 120957285662756) (lf 3178821) (lf 3178821))) (node (node (lf 1008911880453062808) (lf 8486367063997741006900) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 1153027620231119008) (lf 1112518865097424988) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 2023651) (lf 990869989521588238) (lf 2023651) (lf 2023651)) (node (lf 3473779) (lf 129757271130206) (lf 3473779) (lf 3473779))))) (node (node (node (node (lf 1106053) (lf 1080987063388209163) (lf 8707863098672456384560) (lf 1106053)) (node (lf 125905692598437) (lf 1135017069743407162) (lf 125905692598437) (lf 125905692598437)) (node (lf 1712209) (lf 5460875831733246869512) (lf 1712209) (lf 1712209)) (node (lf 16980549861) (lf 5903651739295679725588) (lf 16980549861) (lf 16980549861))) (node (node (lf 11544002701) (lf 13423247412) (lf 11544002701) (lf 11544002701)) (node (lf 129753983254668) (lf 806234502379896840) (lf 129753983254668) (lf 129753983254668)) (node (lf 12839492372788973043740) (lf 8117360100739585015816) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 70927023743041) (lf 999880488519450644) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 10805780629) (lf 8264852999531353325596) (lf 10805780629) (lf 10805780629)) (node (lf 9002839869819446395028) (lf 9932529684) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 893029) (lf 8707583855704349605900) (lf 893029) (lf 893029)) (node (lf 3277083) (lf 738678307201253408) (lf 3277083) (lf 3277083))) (node (node (lf 17044242358287) (lf 9298167911833444024360) (lf 17044242358287) (lf 17044242358287)) (node (lf 95507501207548606221221916) (lf 1466478) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 69826438324271) (lf 6051225688587089690638) (lf 69826438324271) (lf 69826438324271)) (node (lf 3244369) (lf 8191291207615796346916) (lf 3244369) (lf 3244369)))) (node (node (node (lf 172037) (lf 116558702215196) (lf 1062970465587003462) (lf 172037)) (node (lf 15503532199) (lf 9298276011418640646208) (lf 15503532199) (lf 15503532199)) (node (lf 7852499029) (lf 6493920521460625080328) (lf 7852499029) (lf 7852499029)) (node (lf 17249018041) (lf 8117288049742616723476) (lf 17249018041) (lf 17249018041))) (node (node (lf 7748434236364146507923) (lf 123158187999296) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 855780697969049742) (lf 639588120886624268) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 69825364451359) (lf 936823496666382344) (lf 69825364451359) (lf 69825364451359)) (node (lf 141304224751841) (lf 8707601877799440515098) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 837756402579759250) (lf 8265096193911231774748) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 2023615) (lf 98416223698964) (lf 2023615) (lf 2023615)) (node (lf 135255434215590) (lf 120955675049996) (lf 135255434215590) (lf 135255434215590)) (node (lf 3359023) (lf 792721502729797664) (lf 3359023) (lf 3359023))) (node (node (lf 7010483411371519295630) (lf 8412526040109193527340) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12819325103) (lf 12013387836) (lf 12819325103) (lf 12819325103)) (node (lf 62129856716849) (lf 8191075022739054264334) (lf 62129856716849) (lf 62129856716849)) (node (lf 3162463) (lf 114361021104176) (lf 3162463) (lf 3162463)))) (node (node (node (lf 9597689991) (lf 138549069316126) (lf 1062963868651585616) (lf 9597689991)) (node (lf 97318121824393) (lf 9298185950421209350228) (lf 97318121824393) (lf 97318121824393)) (node (lf 14430150857) (lf 693629116787933192) (lf 14430150857) (lf 14430150857)) (node (lf 70926889361469) (lf 9932685332) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 7822122132367603810436) (lf 123159664394326) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 132503030849709) (lf 98415686500364) (lf 132503030849709) (lf 132503030849709)) (node (lf 70925010313249) (lf 639588120282644492) (lf 70925010313249) (lf 70925010313249)) (node (lf 3514795) (lf 8707655920994969059354) (lf 3514795) (lf 3514795))) (node (node (lf 18143888187405) (lf 8486511167091189219358) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953526453) (lf 16577200160) (lf 12953526453) (lf 12953526453)) (node (lf 1621361844068073512) (lf 999876089399001100) (lf 1621361844068073512) (lf 1621361844068073512)) (node (lf 3440955) (lf 8707854082677108604960) (lf 3440955) (lf 3440955))) (node (node (lf 10625756967207516225560) (lf 7084387489496965791790) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 96718788228421268288241712) (lf 999913472794427443) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 140753663525040) (lf 120955809267726) (lf 140753663525040) (lf 140753663525040)) (node (lf 3260781) (lf 15838576710) (lf 3260781) (lf 3260781)))) (node (node (node (lf 756688309476966532) (lf 117659287601196) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 59927477755949) (lf 9150666050922397696102) (lf 59927477755949) (lf 59927477755949)) (node (lf 1117015867253129368) (lf 7674584199774221926408) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 69826438225983) (lf 936830091722801172) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1253401) (lf 138553901154406) (lf 1253401) (lf 1253401)) (node (lf 483379) (lf 738668407637180430) (lf 483379) (lf 483379)) (node (lf 141302345474257) (lf 84671790792716) (lf 141302345474257) (lf 141302345474257)) (node (lf 3293455) (lf 9445669799132769419290) (lf 3293455) (lf 3293455))) (node (node (lf 88521223348365) (lf 9297969753449839362088) (lf 88521223348365) (lf 88521223348365)) (node (lf 35738222026797) (lf 12013928496) (lf 35738222026797) (lf 35738222026797)) (node (lf 139104396091621) (lf 1062926485256241164) (lf 139104396091621) (lf 139104396091621)) (node (lf 3293509) (lf 140748495257636) (lf 3293509) (lf 3293509))) (node (node (lf 1017911383462019235) (lf 1026930678283665460) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 21744091220) (lf 135805524623468) (lf 21744091220) (lf 21744091220)) (node (lf 2056403) (lf 999877188910628878) (lf 2056403) (lf 2056403)) (node (lf 3375481) (lf 17180917870) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1335431) (lf 92369177608216) (lf 7382548540) (lf 1335431)) (node (lf 6641602578041397330052) (lf 1026930679088971840) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 184725470445649) (lf 639585917903945736) (lf 184725470445649) (lf 184725470445649)) (node (lf 16443416757) (lf 693635710502256660) (lf 16443416757) (lf 16443416757))) (node (node (lf 1215997189164187654) (lf 126455917625396) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 61026184060967) (lf 74770817638408) (lf 61026184060967) (lf 61026184060967)) (node (lf 139103053717661) (lf 990866690986704904) (lf 139103053717661) (lf 139103053717661)) (node (lf 70926889525313) (lf 6051252716781923729434) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 10805780617) (lf 8412471988117571960860) (lf 10805780617) (lf 10805780617)) (node (lf 974871) (lf 98416223289364) (lf 974871) (lf 974871)) (node (lf 7315693605) (lf 738667308729532428) (lf 7315693605) (lf 7315693605)) (node (lf 3178785) (lf 10737991712) (lf 3178785) (lf 3178785))) (node (node (lf 86440483642843358226989070) (lf 9371972902526925963304) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 4362592303) (lf 96765009772592) (lf 4362592303) (lf 4362592303)) (node (lf 13503584177088541573166) (lf 693632412638461966) (lf 13503584177088541573166) (lf 13503584177088541573166)) (node (lf 3391829) (lf 8191345250811324891172) (lf 3391829) (lf 3391829)))) (node (node (node (lf 11074084997) (lf 138548935098396) (lf 122053173428294) (lf 11074084997)) (node (lf 1384489) (lf 1035951073020133472) (lf 1384489) (lf 1384489)) (node (lf 14832804051) (lf 8117233999950018412552) (lf 14832804051) (lf 14832804051)) (node (lf 8389615723) (lf 9445453623052120358932) (lf 8389615723) (lf 8389615723))) (node (node (lf 29139004497941) (lf 136352327729216) (lf 29139004497941) (lf 29139004497941)) (node (lf 35737416622121) (lf 806232303625043980) (lf 35737416622121) (lf 35737416622121)) (node (lf 12913288357932669026334) (lf 990866692194926600) (lf 12913288357932669026334) (lf 12913288357932669026334)) (node (lf 141304224555201) (lf 10335338522) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 102265185853586) (lf 8855446047466539712540) (lf 102265185853586) (lf 102265185853586)) (node (lf 9076653869361316282518) (lf 84666422288410) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 7584145509) (lf 140746884644876) (lf 7584145509) (lf 7584145509)) (node (lf 3211569) (lf 1062937480237908000) (lf 3211569) (lf 3211569))) (node (node (lf 8191210140627843072142) (lf 8412580083304722071596) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 17114325167) (lf 114357195898950) (lf 17114325167) (lf 17114325167)) (node (lf 70926084186193) (lf 90169483231246) (lf 70926084186193) (lf 70926084186193)) (node (lf 3342687) (lf 11812061232) (lf 3342687) (lf 3342687)))) (node (node (node (lf 11208351879) (lf 102265856147496) (lf 9445732885811436437596) (lf 11208351879)) (node (lf 101716705222793) (lf 9298185957018279116896) (lf 101716705222793) (lf 101716705222793)) (node (lf 15101239497) (lf 6493974564656153624584) (lf 15101239497) (lf 15101239497)) (node (lf 139105067180253) (lf 129752305074196) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 7822230220957885309060) (lf 125359358771296) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 106114751766697) (lf 990890333708189708) (lf 106114751766697) (lf 106114751766697)) (node (lf 12987084341976316379168) (lf 6051198665889813790732) (lf 12987084341976316379168) (lf 12987084341976316379168)) (node (lf 3227913) (lf 1062934181703024666) (lf 3227913) (lf 3227913))) (node (node (lf 51129505521677) (lf 9372026940224896368670) (lf 51129505521677) (lf 51129505521677)) (node (lf 12953526441) (lf 1062947929088426016) (lf 12953526441) (lf 12953526441)) (node (lf 8255299691) (lf 8117504218126684389388) (lf 8255299691) (lf 8255299691)) (node (lf 3309885) (lf 999887085589217312) (lf 3309885) (lf 3309885))) (node (node (lf 123708011454623) (lf 8855446057362144362542) (lf 123708011454623) (lf 123708011454623)) (node (lf 141300197744817) (lf 114356591919155) (lf 141300197744817) (lf 141300197744817)) (node (lf 1153054011597390000) (lf 140747018862606) (lf 1153054011597390000) (lf 1153054011597390000)) (node (lf 3211631) (lf 122059750096976) (lf 3211631) (lf 3211631)))) (node (node (node (lf 900812294652502148) (lf 138550008840236) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 59926403915789) (lf 9372081028500401651824) (lf 59926403915789) (lf 59926403915789)) (node (lf 6376087635) (lf 738665113061720072) (lf 6376087635) (lf 6376087635)) (node (lf 1153061709118619870) (lf 81371243003924) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 31337759285257) (lf 139654083887216) (lf 31337759285257) (lf 31337759285257)) (node (lf 1532083) (lf 9530433550) (lf 1532083) (lf 1532083)) (node (lf 15101206689) (lf 7674539165976971395084) (lf 15101206689) (lf 15101206689)) (node (lf 3227925) (lf 999883787054333978) (lf 3227925) (lf 3227925))) (node (node (lf 720662262378037388) (lf 8265006128515753967656) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 68723570860085) (lf 573491) (lf 68723570860085) (lf 68723570860085)) (node (lf 138554573168868) (lf 5903624714399380570126) (lf 138554573168868) (lf 138554573168868)) (node (lf 3227975) (lf 8191147092427720228900) (lf 3227975) (lf 3227975))) (node (node (lf 55528894308389) (lf 9150611980239078457396) (lf 55528894308389) (lf 55528894308389)) (node (lf 178127595274244) (lf 5460866824533992112136) (lf 178127595274244) (lf 178127595274244)) (node (lf 1728691) (lf 8117504219226196017166) (lf 1728691) (lf 1728691)) (node (lf 3187075) (lf 936845484885590064) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 90117) (lf 3383707) (lf 8117504237917893689392) (lf 90117)) (node (lf 88255274414894044227608580) (lf 8265006138411358617658) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 13960290440) (lf 630578719320277000) (lf 13960290440) (lf 13960290440)) (node (lf 7852564565) (lf 990869990729809934) (lf 7852564565) (lf 7852564565))) (node (node (lf 1206980094170578948) (lf 125356003328046) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 130304007577765) (lf 630578722608611336) (lf 130304007577765) (lf 130304007577765)) (node (lf 51133398294557) (lf 114358336749576) (lf 51133398294557) (lf 51133398294557)) (node (lf 70927023841401) (lf 936830093736149012) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 10330428900450345582600) (lf 9371810764144247308312) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 93091568025198314593337364) (lf 1062927585371848718) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 7181459491) (lf 87970325725196) (lf 7181459491) (lf 7181459491)) (node (lf 3408153) (lf 6493992592248802672672) (lf 3408153) (lf 3408153))) (node (node (lf 1302559) (lf 1026930677478359080) (lf 1302559) (lf 1302559)) (node (lf 68723839311925) (lf 16577593424) (lf 68723839311925) (lf 68723839311925)) (node (lf 62129856929895) (lf 666610814874189838) (lf 62129856929895) (lf 62129856929895)) (node (lf 3195211) (lf 90167335944228) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1409359877) (lf 131951596797976) (lf 129749754937404) (lf 1409359877)) (node (lf 8412526040113757855876) (lf 8855446067257749012544) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 131956429430984) (lf 8707502788712033533960) (lf 131956429430984) (lf 131956429430984)) (node (lf 2040055) (lf 693635713857699860) (lf 2040055) (lf 2040055))) (node (node (lf 1204243) (lf 13423296570) (lf 1204243) (lf 1204243)) (node (lf 11142328850567662002214) (lf 990890333439754248) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 138553297895580) (lf 990866690986786824) (lf 138553297895580) (lf 138553297895580)) (node (lf 116061638510494949099438144) (lf 8707583863400931000346) (lf 116061638510494949099438144) (lf 116061638510494949099438144))) (node (node (lf 50029859676187) (lf 7084360458003596869660) (lf 50029859676187) (lf 50029859676187)) (node (lf 1515671) (lf 936847138716516372) (lf 1515671) (lf 1515671)) (node (lf 134155788370084) (lf 8707601870102859120652) (lf 134155788370084) (lf 134155788370084)) (node (lf 3457315) (lf 10738319392) (lf 3457315) (lf 3457315))) (node (node (lf 122606352326811) (lf 9298275998224501112872) (lf 122606352326811) (lf 122606352326811)) (node (lf 4228243487) (lf 98418102747184) (lf 4228243487) (lf 4228243487)) (node (lf 62129856946257) (lf 9445426598155821203470) (lf 62129856946257) (lf 62129856946257)) (node (lf 3539287) (lf 999889284612472868) (lf 3539287) (lf 3539287)))) (node (node (node (lf 1006706695) (lf 13423067166) (lf 8191345275000580702288) (lf 1006706695)) (node (lf 3825541157) (lf 1144039663100477540) (lf 3825541157) (lf 3825541157)) (node (lf 1098999269653364884) (lf 84671522357256) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16980598971) (lf 8117306064141126238228) (lf 16980598971) (lf 16980598971))) (node (node (lf 83418980840616371656237074) (lf 15436677222) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 91882494649641645491191848) (lf 12013633548) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 70925010329693) (lf 9445795890026731372552) (lf 70925010329693) (lf 70925010329693)) (node (lf 9482761497348356702400) (lf 10335666202) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 51129505521691) (lf 8855211861385427648542) (lf 51129505521691) (lf 51129505521691)) (node (lf 8120639541) (lf 999883785980239898) (lf 8120639541) (lf 8120639541)) (node (lf 8121016361) (lf 792710507613519884) (lf 8121016361) (lf 8121016361)) (node (lf 3408183) (lf 1062937480237989920) (lf 3408183) (lf 3408183))) (node (node (lf 53328528793625) (lf 8265096202707324796972) (lf 53328528793625) (lf 53328528793625)) (node (lf 35738222010417) (lf 129750358917190) (lf 35738222010417) (lf 35738222010417)) (node (lf 7583965233) (lf 8191093037137563779086) (lf 7583965233) (lf 7583965233)) (node (lf 3178857) (lf 14898937916) (lf 3178857) (lf 3178857)))) (node (node (node (lf 9740061028098481635332) (lf 136350717116456) (lf 1153051255569760364) (lf 9740061028098481635332)) (node (lf 828759099802173576) (lf 8855473108646722584676) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 15101141145) (lf 8707583853505326350344) (lf 15101141145) (lf 15101141145)) (node (lf 1153060609606975708) (lf 8191147083631627206676) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 84023517438318590189256710) (lf 139653010145376) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 8855301943827497320616) (lf 98415686828044) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 15101321425) (lf 7674512144379207122956) (lf 15101321425) (lf 15101321425)) (node (lf 3260685) (lf 1062934181703106586) (lf 3260685) (lf 3260685))) (node (node (lf 51131384569869) (lf 8412499016312405999656) (lf 51131384569869) (lf 51131384569869)) (node (lf 1531963) (lf 98417297031204) (lf 1531963) (lf 1531963)) (node (lf 68726792478765) (lf 8191345237617185357836) (lf 68726792478765) (lf 68726792478765)) (node (lf 3440961) (lf 11006345252) (lf 3440961) (lf 3440961))) (node (node (lf 8265006124671624773784) (lf 9297996781644673400884) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 141300197630113) (lf 1153035862407045200) (lf 141300197630113) (lf 141300197630113)) (node (lf 2007251) (lf 8707655914397899292686) (lf 2007251) (lf 2007251)) (node (lf 3359091) (lf 129757136912476) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 286727) (lf 3211649) (lf 8191345257408394657840) (lf 286727)) (node (lf 125906229436579) (lf 9371810782835944980538) (lf 125906229436579) (lf 125906229436579)) (node (lf 1712271) (lf 8707493781512778776584) (lf 1712271) (lf 1712271)) (node (lf 16712114405) (lf 1062927584767868942) (lf 16712114405) (lf 16712114405))) (node (node (lf 94568470126724) (lf 139649654702126) (lf 94568470126724) (lf 94568470126724)) (node (lf 129754184655012) (lf 693629112828510216) (lf 129754184655012) (lf 129754184655012)) (node (lf 12839492374438441861204) (lf 9127706632) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 70927023808625) (lf 990873289264693268) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 10805780631) (lf 9372026936926361485336) (lf 10805780631) (lf 10805780631)) (node (lf 828761849185206420) (lf 1153019920428040206) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 126459139874978) (lf 7674566187574735667212) (lf 126459139874978) (lf 126459139874978)) (node (lf 3162395) (lf 8117306070738196004896) (lf 3162395) (lf 3162395))) (node (node (lf 52229017165847) (lf 8412670153098246389800) (lf 52229017165847) (lf 52229017165847)) (node (lf 68723570810925) (lf 15839158380) (lf 68723570810925) (lf 68723570810925)) (node (lf 62129856897071) (lf 8707529813608332689422) (lf 62129856897071) (lf 62129856897071)) (node (lf 3342667) (lf 1062939679261245476) (lf 3342667) (lf 3342667)))) (node (node (node (lf 2483134469) (lf 94568469331996) (lf 114356591919174) (lf 2483134469)) (node (lf 6912532515) (lf 9150666030031676768320) (lf 6912532515) (lf 6912532515)) (node (lf 1744981) (lf 5903624711100845686792) (lf 1744981) (lf 1744981)) (node (lf 2039929) (lf 720657308266528788) (lf 2039929) (lf 2039929))) (node (node (lf 10134659219) (lf 136351925076026) (lf 10134659219) (lf 10134659219)) (node (lf 104465417232550) (lf 1153019920025387016) (lf 104465417232550) (lf 104465417232550)) (node (lf 69825498701855) (lf 8117504215927661133832) (lf 69825498701855) (lf 69825498701855)) (node (lf 141304358904033) (lf 7674584209669826576410) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 85232590957988797898440714) (lf 9371810766343270563868) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1466519) (lf 990890334245060628) (lf 1466519) (lf 1466519)) (node (lf 7449927751) (lf 9395732492) (lf 7449927751) (lf 7449927751)) (node (lf 3440941) (lf 8117360113933724549152) (lf 3440941) (lf 3440941))) (node (node (lf 87421577519247) (lf 8486285994806401679404) (lf 87421577519247) (lf 87421577519247)) (node (lf 12953575599) (lf 114354578489395) (lf 12953575599) (lf 12953575599)) (node (lf 7584210993) (lf 720654009731645454) (lf 7584210993) (lf 7584210993)) (node (lf 3277149) (lf 1153011673151160356) (lf 3277149) (lf 3277149)))) (node (node (node (lf 4764852231) (lf 126454441230366) (lf 8707863116264642429008) (lf 4764852231)) (node (lf 3825541129) (lf 1135039060915486832) (lf 3825541129) (lf 3825541129)) (node (lf 12618104422856248672278) (lf 7674539163777948139528) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 70926889558109) (lf 9445471637450629873684) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 117108525703317) (lf 17047289982) (lf 117108525703317) (lf 117108525703317)) (node (lf 11216124835161333661736) (lf 98415686418444) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 70925010329633) (lf 639588116927201292) (lf 70925010329633) (lf 70925010329633)) (node (lf 3252619) (lf 7674638252865355120666) (lf 3252619) (lf 3252619))) (node (node (lf 33537051025421) (lf 8855301933377975222302) (lf 33537051025421) (lf 33537051025421)) (node (lf 3825541145) (lf 10737836064) (lf 3825541145) (lf 3825541145)) (node (lf 8121098281) (lf 76973196410892) (lf 8121098281) (lf 8121098281)) (node (lf 3522871) (lf 936836690805915680) (lf 3522871) (lf 3522871))) (node (node (lf 10625756950164884652056) (lf 9150611975841031946284) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 35737953509409) (lf 990906279244038224) (lf 35737953509409) (lf 35737953509409)) (node (lf 132507057660081) (lf 9529950222) (lf 132507057660081) (lf 132507057660081)) (node (lf 3178861) (lf 13959299142) (lf 3178861) (lf 3178861)))) (node (node (node (lf 92919001325701) (lf 102266124582956) (lf 92919001325701) (lf 92919001325701)) (node (lf 26941055082509) (lf 9298276031209849946212) (lf 26941055082509) (lf 26941055082509)) (node (lf 1008923978503880856) (lf 6493992579054663139336) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 2089087) (lf 990873288056471572) (lf 2089087) (lf 2089087))) (node (node (lf 10671546503) (lf 139653278580836) (lf 10671546503) (lf 10671546503)) (node (lf 1080969475564863656) (lf 806225706689396750) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 15101305041) (lf 666609718046916620) (lf 15101305041) (lf 15101305041)) (node (lf 3211535) (lf 8191291202118238208026) (lf 3211535) (lf 3211535))) (node (node (lf 86322065875085) (lf 6862999535715749363752) (lf 86322065875085) (lf 86322065875085)) (node (lf 1126004372998078618) (lf 1062947929356861476) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 13429788193594314407980) (lf 8707863078881247084556) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3195205) (lf 122056797306916) (lf 3195205) (lf 3195205))) (node (node (lf 10699552943005363372067) (lf 8855301945472603127860) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 1153027620231053472) (lf 135804450881628) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 2023635) (lf 78072708038670) (lf 2023635) (lf 2023635)) (node (lf 3506547) (lf 14899069022) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 1204357) (lf 1035953265466703883) (lf 999895881682239536) (lf 1204357)) (node (lf 125906229469349) (lf 9298167921729048674362) (lf 125906229469349) (lf 125906229469349)) (node (lf 184725470445649) (lf 5682236760618164142088) (lf 184725470445649) (lf 184725470445649)) (node (lf 16980549845) (lf 6051225691885624573972) (lf 16980549845) (lf 16980549845))) (node (node (lf 94568470126724) (lf 116560312827956) (lf 94568470126724) (lf 94568470126724)) (node (lf 1062946280693858444) (lf 9127223304) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 12839492374438441811996) (lf 8707655911099364409352) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 70926889590897) (lf 1062930883302752276) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 101715094446217) (lf 8855148809891132719132) (lf 101715094446217) (lf 101715094446217)) (node (lf 1098977826827436180) (lf 12013699092) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 7315693605) (lf 720652913575460876) (lf 7315693605) (lf 7315693605)) (node (lf 3326235) (lf 9445471644047699640352) (lf 3326235) (lf 3326235))) (node (node (lf 34636696870927) (lf 8486529186987256873000) (lf 34636696870927) (lf 34636696870927)) (node (lf 95509714830349899919687708) (lf 974958) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 69826438291503) (lf 84671925010446) (lf 69826438291503) (lf 69826438291503)) (node (lf 3260753) (lf 8707800041680603316260) (lf 3260753) (lf 3260753)))) (node (node (node (lf 303109) (lf 123155772080156) (lf 120953661784134) (lf 303109)) (node (lf 15503515811) (lf 9372062987713613070400) (lf 15503515811) (lf 15503515811)) (node (lf 6241820693) (lf 666607515668217864) (lf 6241820693) (lf 6241820693)) (node (lf 1153058410315284664) (lf 8191075026037589147668) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1220629) (lf 125357211287616) (lf 1220629) (lf 1220629)) (node (lf 104465350049934) (lf 806225706555179020) (lf 104465350049934) (lf 104465350049934)) (node (lf 69825364418591) (lf 9445669789237164769288) (lf 69825364418591) (lf 69825364418591)) (node (lf 141304224751809) (lf 738675008666370074) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 86871888846994) (lf 8265105201110486532124) (lf 86871888846994) (lf 86871888846994)) (node (lf 1368215) (lf 81371847311380) (lf 1368215) (lf 1368215)) (node (lf 135255434215590) (lf 122055186694156) (lf 135255434215590) (lf 135255434215590)) (node (lf 3440943) (lf 87965628334112) (lf 3440943) (lf 3440943))) (node (node (lf 8191075032088930599054) (lf 9297969755648862617644) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12819325087) (lf 16576790588) (lf 12819325087) (lf 12819325087)) (node (lf 8657969261) (lf 8707583856803861233678) (lf 8657969261) (lf 8657969261)) (node (lf 3211615) (lf 120958090969136) (lf 3211615) (lf 3211615)))) (node (node (node (lf 10134560903) (lf 139648580960286) (lf 9445795929609149972560) (lf 10134560903)) (node (lf 101716705222821) (lf 8855473100950141190230) (lf 101716705222821) (lf 101716705222821)) (node (lf 16711868629) (lf 9445426594857286320136) (lf 16711868629) (lf 16711868629)) (node (lf 68726792364093) (lf 114359142055956) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 7822230220957885309074) (lf 126458199326806) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 106114751783081) (lf 76973800472588) (lf 106114751783081) (lf 106114751783081)) (node (lf 70925010214945) (lf 9445372553860781031436) (lf 70925010214945) (lf 70925010214945)) (node (lf 3383707) (lf 792718204194914330) (lf 3383707) (lf 3383707))) (node (node (lf 33537319477269) (lf 8855446048566051340318) (lf 33537319477269) (lf 33537319477269)) (node (lf 12416622761) (lf 87964957171744) (lf 12416622761) (lf 12416622761)) (node (lf 1621361844068057128) (lf 1062926485121712140) (lf 1621361844068057128) (lf 1621361844068057128)) (node (lf 3522875) (lf 990879886334459936) (lf 3522875) (lf 3522875))) (node (node (lf 10625756967207516209176) (lf 1026930677881012270) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 96718788228421268288241696) (lf 1112511167710609488) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 132506990543024) (lf 122055320911886) (lf 132506990543024) (lf 132506990543024)) (node (lf 3309933) (lf 901190) (lf 3309933) (lf 3309933)))) (node (node (node (lf 900803497552822404) (lf 123156845821996) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 59926672416781) (lf 9372026979807314968678) (lf 59926672416781) (lf 59926672416781)) (node (lf 1117015867118911640) (lf 8117306057544056471560) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 115457138711704186634747966) (lf 990873288056553492) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 18143619768341) (lf 139653412798566) (lf 18143619768341) (lf 18143619768341)) (node (lf 417827) (lf 806234502782550030) (lf 417827) (lf 417827)) (node (lf 123709890896033) (lf 6493947545257412608012) (lf 123709890896033) (lf 123709890896033)) (node (lf 3326223) (lf 8707854079378573721626) (lf 3326223) (lf 3326223))) (node (node (lf 121506840682645) (lf 7084387486198430908456) (lf 121506840682645) (lf 121506840682645)) (node (lf 68723839311931) (lf 16577331248) (lf 68723839311931) (lf 68723839311931)) (node (lf 132507057823917) (lf 9445795892225754628108) (lf 132507057823917) (lf 132507057823917)) (node (lf 3342661) (lf 792723698397610020) (lf 3342661) (lf 3342661))) (node (node (lf 1351717) (lf 8412724202890844700724) (lf 1351717) (lf 1351717)) (node (lf 21743960068) (lf 1153051258992459884) (lf 21743960068) (lf 21743960068)) (node (lf 2056371) (lf 1062927584633339918) (lf 2056371) (lf 2056371)) (node (lf 3424633) (lf 96761721356336) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1335443) (lf 105563317338136) (lf 999920069864292412) (lf 1335443)) (node (lf 8412526040113757855906) (lf 1080973874617516096) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 184725470445649) (lf 639585918575034376) (lf 184725470445649) (lf 184725470445649)) (node (lf 991351) (lf 693635711173345300) (lf 991351) (lf 991351))) (node (node (lf 1215997190170861578) (lf 131953475846196) (lf 1215997190170861578) (lf 1215997190170861578)) (node (lf 61027123601455) (lf 74771488727048) (lf 61027123601455) (lf 61027123601455)) (node (lf 138553499295956) (lf 999873890375663624) (lf 138553499295956) (lf 138553499295956)) (node (lf 70926889394241) (lf 87971265249306) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 12416458905) (lf 6641602571436743295004) (lf 12416458905) (lf 12416458905)) (node (lf 93696104730989123072213014) (lf 135799618633748) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 134706081079461) (lf 738667309400621068) (lf 134706081079461) (lf 134706081079461)) (node (lf 3211553) (lf 114359947362336) (lf 3211553) (lf 3211553))) (node (node (lf 86441664369572614550765582) (lf 8855473075661373751336) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 4362592287) (lf 135801497763888) (lf 4362592287) (lf 4362592287)) (node (lf 13503584177088541540398) (lf 7674539167076483022862) (lf 13503584177088541540398) (lf 13503584177088541540398)) (node (lf 3490133) (lf 8707854084876131860516) (lf 3490133) (lf 3490133)))) (node (node (node (lf 10000375941) (lf 95668115193886) (lf 1153043558988234822) (lf 10000375941)) (node (lf 3288670247) (lf 1080987069293920352) (lf 3288670247) (lf 3288670247)) (node (lf 14295916693) (lf 8191020976244990836744) (lf 14295916693) (lf 14295916693)) (node (lf 8389615675) (lf 90169885884436) (lf 8389615675) (lf 8389615675))) (node (node (lf 46731190542357) (lf 138551351017536) (lf 46731190542357) (lf 46731190542357)) (node (lf 62125695688745) (lf 1112477078286237708) (lf 62125695688745) (lf 62125695688745)) (node (lf 12913288357932668993566) (lf 9445723832432693313544) (lf 12913288357932668993566) (lf 12913288357932668993566)) (node (lf 141303956250817) (lf 114359544709146) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 1286173) (lf 9371954881531346681884) (lf 1286173) (lf 1286173)) (node (lf 1515577) (lf 98416625942554) (lf 1515577) (lf 1515577)) (node (lf 8121016421) (lf 792710504929165324) (lf 8121016421) (lf 8121016421)) (node (lf 3309873) (lf 87968312688672) (lf 3309873) (lf 3309873))) (node (node (lf 8191210140077751713934) (lf 9298023798844391161900) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17114325151) (lf 120952453644339) (lf 17114325151) (lf 17114325151)) (node (lf 70926084186161) (lf 6493992582353198022670) (lf 70926084186161) (lf 70926084186161)) (node (lf 3375457) (lf 140749300564016) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1122313) (lf 105564391079976) (lf 1062970465721352284) (lf 1122313)) (node (lf 6789194545579406164104) (lf 9150666047623862812768) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 16711852233) (lf 720650711196762120) (lf 16711852233) (lf 16711852233)) (node (lf 141304224653533) (lf 9933013012) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 2080579607) (lf 126458870415456) (lf 2080579607) (lf 2080579607)) (node (lf 132503030833321) (lf 1112510063635562508) (lf 132503030833321) (lf 132503030833321)) (node (lf 15101321437) (lf 81373255860236) (lf 15101321437) (lf 15101321437)) (node (lf 3326217) (lf 84669777805338) (lf 3326217) (lf 3326217))) (node (node (lf 51131384602653) (lf 8264916056523206393896) (lf 51131384602653) (lf 51131384602653)) (node (lf 12953526425) (lf 1112518861070893088) (lf 12953526425) (lf 12953526425)) (node (lf 13355992209000642732130) (lf 8191291194421656813580) (lf 13355992209000642732130) (lf 13355992209000642732130)) (node (lf 3326269) (lf 9445732852826087604256) (lf 3326269) (lf 3326269))) (node (node (lf 106113677893785) (lf 8855473078959908634670) (lf 106113677893785) (lf 106113677893785)) (node (lf 141300197744801) (lf 114357196144720) (lf 141300197744801) (lf 141300197744801)) (node (lf 111830139851395718072385586) (lf 792711604440793102) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 3244399) (lf 129756331606096) (lf 3244399) (lf 3244399)))) (node (node (node (lf 106507) (lf 139649520484396) (lf 106507) (lf 106507)) (node (lf 59927477723149) (lf 9372081032898448162936) (lf 59927477723149) (lf 59927477723149)) (node (lf 8255168603) (lf 9445471630853560107016) (lf 8255168603) (lf 8255168603)) (node (lf 1153061709118619838) (lf 1153002877057810452) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 10330320810210796666888) (lf 138555109113976) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1466531) (lf 98415820718094) (lf 1466531) (lf 1466531)) (node (lf 17248821409) (lf 8117261023746805940236) (lf 17248821409) (lf 17248821409)) (node (lf 3277077) (lf 9445732849527552720922) (lf 3277077) (lf 3277077))) (node (node (lf 990879889489084564) (lf 8412580081105698816040) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 33539064438813) (lf 1466438) (lf 33539064438813) (lf 33539064438813)) (node (lf 1135039063399366828) (lf 6051198666989325418510) (lf 1135039063399366828) (lf 1135039063399366828)) (node (lf 3260743) (lf 8707655926492527198244) (lf 3260743) (lf 3260743))) (node (node (lf 88253503491431971867082756) (lf 9298185932829023305780) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 179227241136199) (lf 5682227753418909384712) (lf 179227241136199) (lf 179227241136199)) (node (lf 9224480056518695862450) (lf 8191291195521168441358) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 3219847) (lf 990888681219342384) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 155653) (lf 3441023) (lf 8191291214212866113584) (lf 155653)) (node (lf 95119098552483) (lf 8486367067296275890234) (lf 95119098552483) (lf 95119098552483)) (node (lf 876635) (lf 7674476113383164837896) (lf 876635) (lf 876635)) (node (lf 7852564533) (lf 8707863079980758712334) (lf 7852564533) (lf 7852564533))) (node (node (lf 1206988890263601156) (lf 126455514972206) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 130304007577741) (lf 806222407751811080) (lf 130304007577741) (lf 130304007577741)) (node (lf 68725987057749) (lf 120955406614536) (lf 68725987057749) (lf 68725987057749)) (node (lf 70927023841393) (lf 9445669795834234535956) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 84122774184073) (lf 8855401009271242670104) (lf 84122774184073) (lf 84122774184073)) (node (lf 93091568007182266614972436) (lf 1112518859862933518) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 15504023779) (lf 6493974566855176880140) (lf 15504023779) (lf 15504023779)) (node (lf 3424537) (lf 738678303845810208) (lf 3424537) (lf 3424537))) (node (node (lf 18144022454287) (lf 1035937876733116456) (lf 18144022454287) (lf 18144022454287)) (node (lf 68723839311917) (lf 14765416540) (lf 68723839311917) (lf 68723839311917)) (node (lf 69826572574827) (lf 7674512145478718750734) (lf 69826572574827) (lf 69826572574827)) (node (lf 3244363) (lf 936838887815823396) (lf 3244363) (lf 3244363)))) (node (node (node (lf 2483101701) (lf 138548666662936) (lf 990906273405468742) (lf 2483101701)) (node (lf 3154452519) (lf 9298167925027583557696) (lf 3154452519) (lf 3154452519)) (node (lf 5839167571) (lf 639585921259388936) (lf 5839167571) (lf 5839167571)) (node (lf 2089207) (lf 6051252713483388846100) (lf 2089207) (lf 2089207))) (node (node (lf 1543675923) (lf 125356808634426) (lf 1543675923) (lf 1543675923)) (node (lf 97318524477583) (lf 990866692798906376) (lf 97318524477583) (lf 97318524477583)) (node (lf 1826911) (lf 999873890375745544) (lf 1826911) (lf 1826911)) (node (lf 141304359002361) (lf 90170288537626) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 85231410240267290920763402) (lf 900818891990007836) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 2023609) (lf 936830094340128788) (lf 2023609) (lf 2023609)) (node (lf 1099008066820260004) (lf 738667312084975628) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3195173) (lf 140748226822176) (lf 3195173) (lf 3195173))) (node (node (lf 88521357582479) (lf 9372080988917983051816) (lf 88521357582479) (lf 88521357582479)) (node (lf 8523341871) (lf 135801498091568) (lf 8523341871) (lf 8523341871)) (node (lf 62129856946225) (lf 6051252710184853962766) (lf 62129856946225) (lf 62129856946225)) (node (lf 3178845) (lf 9445732855025110859812) (lf 3178845) (lf 3178845)))) (node (node (node (lf 4764803079) (lf 117658348077086) (lf 8707854109065387671632) (lf 4764803079)) (node (lf 2751766537) (lf 1080990367828803686) (lf 2751766537) (lf 2751766537)) (node (lf 1761367) (lf 6493947543058389352456) (lf 1761367) (lf 1761367)) (node (lf 17114816699) (lf 8191093040436098662420) (lf 17114816699) (lf 17114816699))) (node (node (lf 83418980840616371454885892) (lf 16107765872) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 11216124826914795126824) (lf 9396215820) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 53332690051105) (lf 1152996279988371464) (lf 53332690051105) (lf 53332690051105)) (node (lf 3162371) (lf 140747824168986) (lf 3162371) (lf 3162371))) (node (node (lf 15944730714125) (lf 8264925058224903012382) (lf 15944730714125) (lf 15944730714125)) (node (lf 4362543145) (lf 1112518860668239898) (lf 4362543145) (lf 4362543145)) (node (lf 8121098341) (lf 76970512056332) (lf 8121098341) (lf 8121098341)) (node (lf 3424567) (lf 8117504229121800667168) (lf 3424567) (lf 3424567))) (node (node (lf 53328528777241) (lf 8855446056262632734764) (lf 53328528777241) (lf 53328528777241)) (node (lf 35738221944865) (lf 16576790598) (lf 35738221944865) (lf 35738221944865)) (node (lf 70926083956785) (lf 8707601871202370748430) (lf 70926083956785) (lf 70926083956785)) (node (lf 3228009) (lf 15838576700) (lf 3228009) (lf 3228009)))) (node (node (node (lf 1188972293469052934) (lf 138549740404776) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 828759099802157192) (lf 9150621013826612281444) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 16711950489) (lf 720650714552205320) (lf 16711950489) (lf 16711950489)) (node (lf 1153060609606910172) (lf 8707655917696434176020) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 10671562903) (lf 131956697071716) (lf 10671562903) (lf 10671562903)) (node (lf 1080961229026328744) (lf 135799082172428) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 17248821471) (lf 8117234002149041668108) (lf 17248821471) (lf 17248821471)) (node (lf 3293453) (lf 84669777887258) (lf 3293453) (lf 3293453))) (node (node (lf 88521223397525) (lf 8486285992607378423848) (lf 88521223397525) (lf 88521223397525)) (node (lf 11585104751533025091634) (lf 98417297113124) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 68726792429613) (lf 8707854071681992327180) (lf 68726792429613) (lf 68726792429613)) (node (lf 3522881) (lf 11006427172) (lf 3522881) (lf 3522881))) (node (node (lf 1008911880453079196) (lf 900825490670485556) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 869299194036617376) (lf 1153057308252569680) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 2007219) (lf 792711607125147662) (lf 2007219) (lf 2007219)) (node (lf 3391859) (lf 14764851292) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 286739) (lf 3277185) (lf 8707854091473201627184) (lf 286739)) (node (lf 99517413531813) (lf 1026930678686318650) (lf 99517413531813) (lf 99517413531813)) (node (lf 1826959) (lf 630578722004631560) (lf 1826959) (lf 1826959)) (node (lf 16712114389) (lf 9445795893325266255886) (lf 16712114389) (lf 16712114389))) (node (node (lf 10470137988) (lf 102266661453876) (lf 10470137988) (lf 10470137988)) (node (lf 1062946280693858444) (lf 806229004821676040) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 12839366271999406669852) (lf 140746616209416) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 70927023808609) (lf 9445723839029763080212) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 10268893321) (lf 7084261378811794538524) (lf 10268893321) (lf 10268893321)) (node (lf 1098979476296319140) (lf 806229005626982420) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1876069) (lf 8117288045344570212364) (lf 1876069) (lf 1876069)) (node (lf 3195163) (lf 8191093047033168429088) (lf 3195163) (lf 3195163))) (node (node (lf 34636831121423) (lf 8412724196293774934056) (lf 34636831121423) (lf 34636831121423)) (node (lf 68723570810909) (lf 16577822828) (lf 68723570810909) (lf 68723570810909)) (node (lf 69826572574767) (lf 666610817558544398) (lf 69826572574767) (lf 69826572574767)) (node (lf 3178833) (lf 90167336026148) (lf 3178833) (lf 3178833)))) (node (node (node (lf 106501) (lf 98966515908636) (lf 1153035862406725702) (lf 106501)) (node (lf 6912598055) (lf 9298239982621621616704) (lf 6912598055) (lf 6912598055)) (node (lf 6241820755) (lf 6051198663690790535176) (lf 6241820755) (lf 6241820755)) (node (lf 13872528070710259515448) (lf 720657308937617428) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10403094675) (lf 138550948364346) (lf 10403094675) (lf 10403094675)) (node (lf 96768768655502) (lf 639588116323221516) (lf 96768768655502) (lf 96768768655502)) (node (lf 69825364451415) (lf 8191291192222633558024) (lf 69825364451415) (lf 69825364451415)) (node (lf 141304358904001) (lf 8117306067439661121562) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 87421711769747) (lf 1080973872201596956) (lf 87421711769747) (lf 87421711769747)) (node (lf 1564839) (lf 1062947928283119636) (lf 1564839) (lf 1564839)) (node (lf 6912794663) (lf 9395814412) (lf 6912794663) (lf 6912794663)) (node (lf 3457325) (lf 8191147090228696973344) (lf 3457325) (lf 3457325))) (node (node (lf 105014032031887) (lf 6862999537914772619308) (lf 105014032031887) (lf 105014032031887)) (node (lf 12953575583) (lf 120958292295740) (lf 12953575583) (lf 12953575583)) (node (lf 70926084202577) (lf 7674566188674247294990) (lf 70926084202577) (lf 70926084202577)) (node (lf 3293533) (lf 11811651632) (lf 3293533) (lf 3293533)))) (node (node (node (lf 4764917767) (lf 131951999451166) (lf 999913473868283984) (lf 4764917767)) (node (lf 97318121824421) (lf 1144046260170244208) (lf 97318121824421) (lf 97318121824421)) (node (lf 12618104419007622332438) (lf 8191047997842755108872) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 70926889492573) (lf 96766955749396) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 117110136316053) (lf 125358553464916) (lf 117110136316053) (lf 117110136316053)) (node (lf 97318524526761) (lf 135799081762828) (lf 97318524526761) (lf 97318524526761)) (node (lf 70925010313297) (lf 7674485122781442850828) (lf 70925010313297) (lf 70925010313297)) (node (lf 3318163) (lf 8117360110635189665818) (lf 3318163) (lf 3318163))) (node (node (lf 51129237069837) (lf 1080973872335814686) (lf 51129237069837) (lf 51129237069837)) (node (lf 8120639529) (lf 12013797408) (lf 8120639529) (lf 8120639529)) (node (lf 1621361844068073572) (lf 936825693676290060) (lf 1621361844068073572) (lf 1621361844068073572)) (node (lf 3359035) (lf 9445669802431304302624) (lf 3359035) (lf 3359035))) (node (node (lf 87046201075363972919820312) (lf 9371972904725949218860) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 70922862534689) (lf 990906275217506384) (lf 70922862534689) (lf 70922862534689)) (node (lf 141303419117745) (lf 9530032142) (lf 141303419117745) (lf 141303419117745)) (node (lf 3195245) (lf 14764703814) (lf 3195245) (lf 3195245)))) (node (node (node (lf 110512261111941) (lf 105564659515436) (lf 110512261111941) (lf 110512261111941)) (node (lf 59926672416805) (lf 9372063007504822370404) (lf 59926672416805) (lf 59926672416805)) (node (lf 1117015867253227672) (lf 738665109706276872) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 70927023825007) (lf 1062930883168141332) (lf 70927023825007) (lf 70927023825007))) (node (node (lf 14429708439) (lf 131956831289446) (lf 14429708439) (lf 14429708439)) (node (lf 1466419) (lf 693632411363393550) (lf 1466419) (lf 1466419)) (node (lf 17248821469) (lf 9445399575458545303564) (lf 17248821469) (lf 17248821469)) (node (lf 3244303) (lf 8707800036183045177370) (lf 3244303) (lf 3244303))) (node (node (lf 121506572230805) (lf 7084360464600666636328) (lf 121506572230805) (lf 121506572230805)) (node (lf 137451504287898) (lf 98417297440804) (lf 137451504287898) (lf 137451504287898)) (node (lf 13429788191944845590572) (lf 999876090472939532) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3227973) (lf 129753378816036) (lf 3227973) (lf 3227973))) (node (node (lf 11208532131) (lf 9298023803242437673012) (lf 11208532131) (lf 11208532131)) (node (lf 9445602264933327044768) (lf 1062971569863491678) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 2023603) (lf 936826793187917838) (lf 2023603) (lf 2023603)) (node (lf 3539315) (lf 15838593132) (lf 3539315) (lf 3539315))))) (node (node (node (node (lf 1335429) (lf 85772107743256) (lf 1062946276465541168) (lf 1335429)) (node (lf 125906229502117) (lf 8855464078357723643962) (lf 125906229502117) (lf 125906229502117)) (node (lf 22549364817) (lf 6051171642093026263048) (lf 22549364817) (lf 22549364817)) (node (lf 16980549813) (lf 84672327663636) (lf 16980549813) (lf 16980549813))) (node (node (lf 1171471) (lf 123157382692916) (lf 1171471) (lf 1171471)) (node (lf 1433647) (lf 12013600776) (lf 1433647) (lf 1433647)) (node (lf 123709890928797) (lf 792708308590264328) (lf 123709890928797) (lf 123709890928797)) (node (lf 70926889590881) (lf 9445795896623801139220) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 10268876937) (lf 9371657643955939688476) (lf 10268876937) (lf 10268876937)) (node (lf 466967) (lf 806241100255068180) (lf 466967) (lf 466967)) (node (lf 958565) (lf 9445453618654073847820) (lf 958565) (lf 958565)) (node (lf 3408159) (lf 96767761055776) (lf 3408159) (lf 3408159))) (node (node (lf 52228882915343) (lf 8855464068462118993960) (lf 52228882915343) (lf 52228882915343)) (node (lf 95509714830349899516968988) (lf 98418102337584) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 13503584177088541573222) (lf 6493947546356924235790) (lf 13503584177088541573222) (lf 13503584177088541573222)) (node (lf 3293521) (lf 936838889829171236) (lf 3293521) (lf 3293521)))) (node (node (node (lf 9463472261) (lf 125354795368476) (lf 1153042459476590662) (lf 9463472261)) (node (lf 15503581351) (lf 9372081002112122585152) (lf 15503581351) (lf 15503581351)) (node (lf 7852433429) (lf 666607516339306504) (lf 7852433429) (lf 7852433429)) (node (lf 2056315) (lf 8707583860102396117012) (lf 2056315) (lf 2056315))) (node (node (lf 46730922074131) (lf 126456722931776) (lf 46730922074131) (lf 46730922074131)) (node (lf 1450033) (lf 1112470481216372748) (lf 1450033) (lf 1450033)) (node (lf 12913288357932669026390) (lf 8191345235418162102280) (lf 12913288357932669026390) (lf 12913288357932669026390)) (node (lf 141304224686305) (lf 96767358402586) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 102265185861787) (lf 8855401011470265925660) (lf 102265185861787) (lf 102265185861787)) (node (lf 2023591) (lf 10335182874) (lf 2023591) (lf 2023591)) (node (lf 16510673062) (lf 129751768203276) (lf 16510673062) (lf 16510673062)) (node (lf 3457327) (lf 990879885126238240) (lf 3457327) (lf 3457327))) (node (node (lf 8191210140627843104918) (lf 7084387488397454164012) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 17114325179) (lf 114354578571315) (lf 17114325179) (lf 17114325179)) (node (lf 7584194641) (lf 720654013087088654) (lf 7584194641) (lf 7584194641)) (node (lf 3277151) (lf 122057602613296) (lf 3277151) (lf 3277151)))) (node (node (node (lf 11208302727) (lf 95668786282536) (lf 1153035862406971472) (lf 11208302727)) (node (lf 97318121808009) (lf 8855464099248444571744) (lf 97318121808009) (lf 97318121808009)) (node (lf 14430150809) (lf 6051252706886319079432) (lf 14430150809) (lf 14430150809)) (node (lf 114852675792889672658419772) (lf 120956211920916) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 7822230218758660702340) (lf 131955757547606) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 132503030849705) (lf 135799081844748) (lf 132503030849705) (lf 132503030849705)) (node (lf 12987084341976450695200) (lf 5682263784414951669772) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3178761) (lf 84667093450778) (lf 3178761) (lf 3178761))) (node (node (lf 51129505521685) (lf 9371954882630858309662) (lf 51129505521685) (lf 51129505521685)) (node (lf 12416622745) (lf 87965628260384) (lf 12416622745) (lf 12416622745)) (node (lf 7449976939) (lf 76973196492812) (lf 7449976939) (lf 7449976939)) (node (lf 3195197) (lf 9445723845626832846880) (lf 3195197) (lf 3195197))) (node (node (lf 106113677910173) (lf 1035937877135769646) (lf 106113677910173) (lf 106113677910173)) (node (lf 96718788228421268019740704) (lf 1062963873282097232) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1153054011597390000) (lf 129751902421006) (lf 1153054011597390000) (lf 1153054011597390000)) (node (lf 3342701) (lf 17180917830) (lf 3342701) (lf 3342701)))) (node (node (node (lf 900812293645844612) (lf 125355869110316) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 33538124849165) (lf 9298276037806919712880) (lf 33538124849165) (lf 33538124849165)) (node (lf 6376104027) (lf 8191093033839028895752) (lf 6376104027) (lf 6376104027)) (node (lf 115457138711704186634616894) (lf 999880487445512212) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 13745439023113) (lf 136355548954736) (lf 13745439023113) (lf 13745439023113)) (node (lf 417811) (lf 9529876494) (lf 417811) (lf 417811)) (node (lf 141302345474209) (lf 693631312455745548) (lf 141302345474209) (lf 141302345474209)) (node (lf 3178773) (lf 990876587799576602) (lf 3178773) (lf 3178773))) (node (node (lf 121506840682637) (lf 8412553059507934543912) (lf 121506840682637) (lf 121506840682637)) (node (lf 33539064504365) (lf 491571) (lf 33539064504365) (lf 33539064504365)) (node (lf 139104396091565) (lf 1152998479011627020) (lf 139104396091565) (lf 139104396091565)) (node (lf 3162439) (lf 7674638258362913259556) (lf 3162439) (lf 3162439))) (node (node (lf 55528088969251) (lf 9298167918430513791028) (lf 55528088969251) (lf 55528088969251)) (node (lf 21744091140) (lf 140749501890670) (lf 21744091140) (lf 21744091140)) (node (lf 1859795) (lf 78072708120590) (lf 1859795) (lf 1859795)) (node (lf 3449251) (lf 1062946276330930224) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 89070240841860) (lf 123155503644696) (lf 1062970465587003452) (lf 89070240841860)) (node (lf 8412490009117514285188) (lf 1135017070146060352) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 16174948553) (lf 7674485120582419595272) (lf 16174948553) (lf 16174948553)) (node (lf 1040503) (lf 7674539170375017906196) (lf 1040503) (lf 1040503))) (node (node (lf 9961448981879698046982) (lf 136351522422836) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 61026184060943) (lf 98415418064904) (lf 61026184060943) (lf 61026184060943)) (node (lf 123160135106716) (lf 1062924286098374664) (lf 123160135106716) (lf 123160135106716)) (node (lf 70926621089857) (lf 720660606801412122) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 12416393353) (lf 6862963500321660567580) (lf 12416393353) (lf 12416393353)) (node (lf 1515699) (lf 81368558493716) (lf 1515699) (lf 1515699)) (node (lf 134156258156770) (lf 7674584201973245181964) (lf 134156258156770) (lf 134156258156770)) (node (lf 3277089) (lf 120957017227296) (lf 3277089) (lf 3277089))) (node (node (lf 88521357615255) (lf 9150620980841263448104) (lf 88521357615255) (lf 88521357615255)) (node (lf 4228341807) (lf 1112503468981616688) (lf 4228341807) (lf 4228341807)) (node (lf 1974385) (lf 8191048001141289992206) (lf 1974385) (lf 1974385)) (node (lf 3408215) (lf 990882085357715492) (lf 3408215) (lf 3408215)))) (node (node (node (lf 11074117765) (lf 98966650126366) (lf 129749754937414) (lf 11074117765)) (node (lf 2751782921) (lf 1035953272043389028) (lf 2751782921) (lf 2751782921)) (node (lf 121510330785941) (lf 8707529810309797806088) (lf 121510330785941) (lf 121510330785941)) (node (lf 8523833403) (lf 6493992585651732906004) (lf 8523833403) (lf 8523833403))) (node (node (lf 46732801155093) (lf 139650862661696) (lf 46732801155093) (lf 46732801155093)) (node (lf 62126769446959) (lf 806234502648332300) (lf 62126769446959) (lf 62126769446959)) (node (lf 1144037465621446814) (lf 8707863076682223829000) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 9482770506747171700960) (lf 120956614574106) (lf 9482770506747171700960) (lf 9482770506747171700960))) (node (node (lf 18143888236565) (lf 9372026939125384740892) (lf 18143888236565) (lf 18143888236565)) (node (lf 4362543157) (lf 84670381867034) (lf 4362543157) (lf 4362543157)) (node (lf 6913040425) (lf 7674638245168773726220) (lf 6913040425) (lf 6913040425)) (node (lf 3326257) (lf 936836688792567840) (lf 3326257) (lf 3326257))) (node (node (lf 1318945) (lf 9371810775139363586092) (lf 1318945) (lf 1318945)) (node (lf 9371810785588751483038) (lf 122052099489843) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 62129722499121) (lf 738668408241160206) (lf 62129722499121) (lf 62129722499121)) (node (lf 3440993) (lf 573500) (lf 3440993) (lf 3440993)))) (node (node (node (lf 9740061028098481635332) (lf 13423149096) (lf 1153042459476738140) (lf 9740061028098481635332)) (node (lf 828759099802173604) (lf 9298240000213807661152) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 14295834777) (lf 720650711867850760) (lf 14295834777) (lf 14295834777)) (node (lf 139104664527069) (lf 792714902975676436) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 5838675991) (lf 131956428636256) (lf 5838675991) (lf 5838675991)) (node (lf 132504104607917) (lf 1112511163147206668) (lf 132504104607917) (lf 132504104607917)) (node (lf 123710025212113) (lf 6493920523659648335884) (lf 123710025212113) (lf 123710025212113)) (node (lf 3178765) (lf 936833390257684506) (lf 3178765) (lf 3178765))) (node (node (lf 33537050976269) (lf 8412490009113151242280) (lf 33537050976269) (lf 33537050976269)) (node (lf 16711688377) (lf 12013830180) (lf 16711688377) (lf 16711688377)) (node (lf 1941613) (lf 8707800028486463782924) (lf 1941613) (lf 1941613)) (node (lf 3350935) (lf 1062937480372518944) (lf 3350935) (lf 3350935))) (node (node (lf 123708011454621) (lf 7084387492795500675124) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115288670369) (lf 135803645575248) (lf 106115288670369) (lf 106115288670369)) (node (lf 2023669) (lf 7674638246268285353998) (lf 2023669) (lf 2023669)) (node (lf 3285391) (lf 13959544912) (lf 3285391) (lf 3285391)))) (node (node (node (lf 122891) (lf 105564793733166) (lf 122891) (lf 122891)) (node (lf 11068532865974057410596) (lf 135804584968243) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 6376087579) (lf 96766150443016) (lf 6376087579) (lf 6376087579)) (node (lf 1153061708849987774) (lf 8117504222524730900500) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 10330428900450345598996) (lf 139654620758136) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1466515) (lf 78073312100366) (lf 1466515) (lf 1466515)) (node (lf 141302345375905) (lf 8191048000041778364428) (lf 141302345375905) (lf 141302345375905)) (node (lf 3326229) (lf 1062934181837635610) (lf 3326229) (lf 3326229))) (node (node (lf 990879889489084556) (lf 9150449844055423057960) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 68723570860077) (lf 13959299123) (lf 68723570860077) (lf 68723570860077)) (node (lf 131957302001836) (lf 81373390077966) (lf 131957302001836) (lf 131957302001836)) (node (lf 3293511) (lf 792723701753053220) (lf 3293511) (lf 3293511))) (node (node (lf 88255274378863047984037892) (lf 9371972909123995729972) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 179226167271430) (lf 6051162634893771505672) (lf 179226167271430) (lf 179226167271430)) (node (lf 8389599349) (lf 8707800029585975410702) (lf 8389599349) (lf 8389599349)) (node (lf 3416479) (lf 999895880608301104) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 90119) (lf 3506559) (lf 8707800048277673082928) (lf 90119)) (node (lf 99517145063587) (lf 8855301948771138011194) (lf 99517145063587) (lf 99517145063587)) (node (lf 181426532859914) (lf 8117197971152999383048) (lf 181426532859914) (lf 181426532859914)) (node (lf 7852433461) (lf 999877189984567310) (lf 7852433461) (lf 7852433461))) (node (node (lf 1206988891270258698) (lf 131953073193006) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 130303739076749) (lf 666607515064238088) (lf 130303739076749) (lf 130303739076749)) (node (lf 53332555767837) (lf 122054918258696) (lf 53332555767837) (lf 53332555767837)) (node (lf 70927023841377) (lf 8191345242015231868948) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 10268893333) (lf 8855446045267516456984) (lf 10268893333) (lf 10268893333)) (node (lf 101716973625493) (lf 98415821045774) (lf 101716973625493) (lf 101716973625493)) (node (lf 15369789603) (lf 720652910220017676) (lf 15369789603) (lf 15369789603)) (node (lf 3490073) (lf 738678304516898848) (lf 3490073) (lf 3490073))) (node (node (lf 52229017165851) (lf 1080973873006903336) (lf 52229017165851) (lf 52229017165851)) (node (lf 68723839311901) (lf 14898937907) (lf 68723839311901) (lf 68723839311901)) (node (lf 62129856929839) (lf 8117234003248553295886) (lf 62129856929839) (lf 62129856929839)) (node (lf 3260747) (lf 990882084149575716) (lf 3260747) (lf 3260747)))) (node (node (node (lf 73733) (lf 86871887822876) (lf 999913472794427462) (lf 73733)) (node (lf 6912548903) (lf 9371954901322555981888) (lf 6912548903) (lf 6912548903)) (node (lf 14430150867) (lf 9445372551661757775880) (lf 14430150867) (lf 14430150867)) (node (lf 2023655) (lf 87970862596116) (lf 2023655) (lf 2023655))) (node (node (lf 1812111379) (lf 126456320278586) (lf 1812111379) (lf 1812111379)) (node (lf 105015240155279) (lf 1062947927477813256) (lf 105015240155279) (lf 105015240155279)) (node (lf 69825498701911) (lf 1062924286098456584) (lf 69825498701911) (lf 69825498701911)) (node (lf 141304359002305) (lf 6493992588950267789338) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 85232590831888008332066826) (lf 900825489059872796) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1564851) (lf 1112503467102568468) (lf 1564851) (lf 1564851)) (node (lf 134156258156708) (lf 9445471633052583362572) (lf 134156258156708) (lf 134156258156708)) (node (lf 3309861) (lf 792721500045443104) (lf 3309861) (lf 3309861))) (node (node (lf 105014166282383) (lf 900815594528817196) (lf 105014166282383) (lf 105014166282383)) (node (lf 8523341855) (lf 1153019922709741616) (lf 8523341855) (lf 8523341855)) (node (lf 8657969263) (lf 87970459942926) (lf 8657969263) (lf 8657969263)) (node (lf 3195229) (lf 1062939679395774500) (lf 3195229) (lf 3195229)))) (node (node (node (lf 1543626759) (lf 123155906297886) (lf 990906274613526608) (lf 1543626759)) (node (lf 3825606697) (lf 1117019164847833190) (lf 3825606697) (lf 3825606697)) (node (lf 52232641470535) (lf 693629113432489992) (lf 52232641470535) (lf 52232641470535)) (node (lf 139654890217658) (lf 8707601874500905631764) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 83418980840616371656237060) (lf 16644636792) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 11216124835161333678124) (lf 16577036300) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 70925010329681) (lf 78074720927756) (lf 70925010329681) (lf 70925010329681)) (node (lf 3195139) (lf 792718200839471130) (lf 3195139) (lf 3195139))) (node (node (lf 33537051025429) (lf 8265006123018195828766) (lf 33537051025429) (lf 33537051025429)) (node (lf 4362543129) (lf 806234503990509600) (lf 4362543129) (lf 4362543129)) (node (lf 7584129065) (lf 990868890009960460) (lf 7584129065) (lf 7584129065)) (node (lf 3473719) (lf 8191291205416773091360) (lf 3473719) (lf 3473719))) (node (node (lf 53330676293657) (lf 9150593961442522431532) (lf 53330676293657) (lf 53330676293657)) (node (lf 70922862567473) (lf 140749501890630) (lf 70922862567473) (lf 70922862567473)) (node (lf 141303419347153) (lf 738668411596603406) (lf 141303419347153) (lf 141303419347153)) (node (lf 3309929) (lf 901180) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1188972293469052932) (lf 95669054717996) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 1417261) (lf 9150666049822886068324) (lf 1417261) (lf 1417261)) (node (lf 16711753881) (lf 9445453616455050592264) (lf 16711753881) (lf 16711753881)) (node (lf 1139548161054703836) (lf 792714905660030996) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 10671546515) (lf 136354743648356) (lf 10671546515) (lf 10671546515)) (node (lf 1080969475564880044) (lf 1153019920293822476) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 15101321377) (lf 8191020978444014092300) (lf 15101321377) (lf 15101321377)) (node (lf 3326221) (lf 1153006175592693786) (lf 3326221) (lf 3326221))) (node (node (lf 88521223397517) (lf 9150368779262130241576) (lf 88521223397517) (lf 88521223397517)) (node (lf 104466155454618) (lf 936847139790258212) (lf 104466155454618) (lf 104466155454618)) (node (lf 13429788193594314408036) (lf 990868891218182156) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3547567) (lf 114360215797796) (lf 3547567) (lf 3547567))) (node (node (lf 1008911880453079192) (lf 8265006135112823734324) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1153027620231119024) (lf 1062970470351863900) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 2056439) (lf 78070023684110) (lf 2056439) (lf 2056439)) (node (lf 3424627) (lf 140752253354076) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 9518673074317735018500) (lf 3309953) (lf 990888682427482160) (lf 9518673074317735018500)) (node (lf 95119098552453) (lf 1080973874214862906) (lf 95119098552453) (lf 95119098552453)) (node (lf 14899871886) (lf 9445363544462503018504) (lf 14899871886) (lf 14899871886)) (node (lf 16712114357) (lf 1152999578523254798) (lf 16712114357) (lf 16712114357))) (node (node (lf 11543879812) (lf 105565196386356) (lf 11543879812) (lf 11543879812)) (node (lf 129754184654988) (lf 720650710592782344) (lf 129754184654988) (lf 129754184654988)) (node (lf 12839492374438441861148) (lf 792708305905909768) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 70927023808577) (lf 8707863083279293595668) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 88520954912905) (lf 7895918118056491204636) (lf 88520954912905) (lf 88520954912905)) (node (lf 1098979476296319124) (lf 806234503185203220) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 827491) (lf 8191075021639542636556) (lf 827491) (lf 827491)) (node (lf 3244315) (lf 8707601881097975398432) (lf 3244315) (lf 3244315))) (node (node (lf 52229017165839) (lf 8855446054063609479208) (lf 52229017165839) (lf 52229017165839)) (node (lf 68723570745373) (lf 901171) (lf 68723570745373) (lf 68723570745373)) (node (lf 61030076833839) (lf 9445399576558056931342) (lf 61030076833839) (lf 61030076833839)) (node (lf 3211601) (lf 8117504231320823922724) (lf 3211601) (lf 3211601)))) (node (node (node (lf 2483200005) (lf 13423050780) (lf 999920069864292422) (lf 2483200005)) (node (lf 11745435815) (lf 9372026958916594040896) (lf 11745435815) (lf 11745435815)) (node (lf 5704933397) (lf 81372987424776) (lf 5704933397) (lf 5704933397)) (node (lf 17249018101) (lf 7674566191972782178324) (lf 17249018101) (lf 17249018101))) (node (node (lf 14161191059) (lf 13423345728) (lf 14161191059) (lf 14161191059)) (node (lf 104465417232526) (lf 806222408020246540) (lf 104465417232526) (lf 104465417232526)) (node (lf 52232909938719) (lf 8707800026287440527368) (lf 52232909938719) (lf 52232909938719)) (node (lf 141304224751857) (lf 8191093043734633545754) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 102815008792731) (lf 1135017067730141212) (lf 102815008792731) (lf 102815008792731)) (node (lf 1564823) (lf 1112518860265586708) (lf 1564823) (lf 1564823)) (node (lf 16510673122) (lf 114358605185036) (lf 16510673122) (lf 16510673122)) (node (lf 3522861) (lf 8707655924293503942688) (lf 3522861) (lf 3522861))) (node (node (lf 122606218076303) (lf 7084360466799689891884) (lf 122606218076303) (lf 122606218076303)) (node (lf 17114341567) (lf 129754385449020) (lf 17114341567) (lf 17114341567)) (node (lf 70926084202545) (lf 8117288046444081840142) (lf 70926084202545) (lf 70926084202545)) (node (lf 3342685) (lf 11811733552) (lf 3342685) (lf 3342685)))) (node (node (node (lf 4765048839) (lf 136350046027806) (lf 9445732879214366670928) (lf 4765048839)) (node (lf 92919941079177) (lf 8855464092651374805076) (lf 92919941079177) (lf 92919941079177)) (node (lf 1108007568553951382) (lf 8707556831907562078216) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 70926889492541) (lf 9932603412) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 6641530511650192507012) (lf 131955623329876) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 106114751783085) (lf 76970511982604) (lf 106114751783085) (lf 106114751783085)) (node (lf 53332555735073) (lf 8707502790911056789516) (lf 53332555735073) (lf 53332555735073)) (node (lf 3326211) (lf 8191147086930162090010) (lf 3326211) (lf 3326211))) (node (node (lf 51131384569883) (lf 8412724190796216795166) (lf 51131384569883) (lf 51131384569883)) (node (lf 8120639513) (lf 10738393120) (lf 8120639513) (lf 8120639513)) (node (lf 1621357445350457384) (lf 990868890010042380) (lf 1621357445350457384) (lf 1621357445350457384)) (node (lf 3391803) (lf 8191345248612301635616) (lf 3391803) (lf 3391803))) (node (node (lf 10625756967207516225564) (lf 9298239971626505338924) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 70922862469153) (lf 1112510068198965328) (lf 70922862469153) (lf 70922862469153)) (node (lf 140753663525072) (lf 114358739402766) (lf 140753663525072) (lf 140753663525072)) (node (lf 3244397) (lf 14898937926) (lf 3244397) (lf 3244397)))) (node (node (node (lf 110512261243017) (lf 13423181868) (lf 110512261243017) (lf 110512261243017)) (node (lf 33538393350157) (lf 9372081021903331885156) (lf 33538393350157) (lf 33538393350157)) (node (lf 1117010369560772760) (lf 738665110377365512) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 70927023726687) (lf 81371242922004) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 14429642887) (lf 136354877866086) (lf 14429642887) (lf 14429642887)) (node (lf 434227) (lf 806229005224329230) (lf 434227) (lf 434227)) (node (lf 15101304993) (lf 5903651734897633214476) (lf 15101304993) (lf 15101304993)) (node (lf 3260687) (lf 936833392271032346) (lf 3260687) (lf 3260687))) (node (node (lf 121506572230797) (lf 8412526037910170271784) (lf 121506572230797) (lf 121506572230797)) (node (lf 35738222026805) (lf 90167940333604) (lf 35738222026805) (lf 35738222026805)) (node (lf 13429788193594314358828) (lf 9445732841830971326476) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3260741) (lf 11006754852) (lf 3260741) (lf 3260741))) (node (node (lf 15235063971) (lf 9371810779537410097204) (lf 15235063971) (lf 15235063971)) (node (lf 1153027619828400288) (lf 129754385465452) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 2056419) (lf 990869989521670158) (lf 2056419) (lf 2056419)) (node (lf 3252619) (lf 140753327095916) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1204359) (lf 86871619387416) (lf 120952453644348) (lf 1204359)) (node (lf 125906229436549) (lf 1008916280579457088) (lf 125906229436549) (lf 125906229436549)) (node (lf 22549495889) (lf 78074452492296) (lf 22549495889) (lf 22549495889)) (node (lf 16443547829) (lf 6493947549655459119124) (lf 16443547829) (lf 16443547829))) (node (node (lf 1215988393071165446) (lf 125356405981236) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 26941189316623) (lf 806241099449761800) (lf 26941189316623) (lf 26941189316623)) (node (lf 139103322218653) (lf 74771488800776) (lf 139103322218653) (lf 139103322218653)) (node (lf 70926889590849) (lf 1153002877058138132) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 101715631349897) (lf 6641584557038233780252) (lf 101715631349897) (lf 101715631349897)) (node (lf 974905) (lf 81367887405076) (lf 974905) (lf 974905)) (node (lf 827429) (lf 90169349013516) (lf 827429) (lf 827429)) (node (lf 3522847) (lf 10737909792) (lf 3522847) (lf 3522847))) (node (node (lf 52228882882575) (lf 9150611973642008690728) (lf 52228882882575) (lf 52228882882575)) (node (lf 4362592315) (lf 98418102419504) (lf 4362592315) (lf 4362592315)) (node (lf 13503521126143666995246) (lf 693632411967373326) (lf 13503521126143666995246) (lf 13503521126143666995246)) (node (lf 3342673) (lf 9445669804630327558180) (lf 3342673) (lf 3342673)))) (node (node (node (lf 10000343173) (lf 126454307012636) (lf 1062971565098647622) (lf 10000343173)) (node (lf 8486285992611741450374) (lf 1026943873765376096) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12544308438262509879316) (lf 7674512142180183867400) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 8523849851) (lf 720657311621971988) (lf 8523849851) (lf 8523849851))) (node (node (lf 46731190509587) (lf 131954281152576) (lf 46731190509587) (lf 46731190509587)) (node (lf 26941189365801) (lf 806229005090111500) (lf 26941189365801) (lf 26941189365801)) (node (lf 12913153249393756520478) (lf 8707854069482969071624) (lf 12913153249393756520478) (lf 12913153249393756520478)) (node (lf 141304224686273) (lf 10335256602) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 102265051635858) (lf 9371909845535072895004) (lf 102265051635858) (lf 102265051635858)) (node (lf 2023575) (lf 12013748250) (lf 2023575) (lf 2023575)) (node (lf 135255434215590) (lf 9396142092) (lf 135255434215590) (lf 135255434215590)) (node (lf 3178801) (lf 999887084515196960) (lf 3178801) (lf 3178801))) (node (node (lf 8191210140627843104910) (lf 9297996777246626889772) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12819226783) (lf 114361222430790) (lf 12819226783) (lf 12819226783)) (node (lf 7584194609) (lf 9445453619753585475598) (lf 7584194609) (lf 7584194609)) (node (lf 3318163) (lf 129754184122416) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10134610055) (lf 98967321215016) (lf 999920070938050652) (lf 10134610055)) (node (lf 101716168319113) (lf 9150612004428334268512) (lf 101716168319113) (lf 101716168319113)) (node (lf 15101255881) (lf 87970057289736) (lf 15101255881) (lf 15101255881)) (node (lf 141304224768237) (lf 122055723565076) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 7822230220957683957892) (lf 139652339056726) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 132504104607919) (lf 1112503466565697548) (lf 132504104607919) (lf 132504104607919)) (node (lf 12987084341976450596896) (lf 5903624713299868942348) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3211529) (lf 990876586591354906) (lf 3211529) (lf 3211529))) (node (node (lf 33537319477261) (lf 8855473070163815612446) (lf 33537319477261) (lf 33537319477261)) (node (lf 16711622837) (lf 999887084515123232) (lf 16711622837) (lf 16711622837)) (node (lf 7449960547) (lf 1152998479011299340) (lf 7449960547) (lf 7449960547)) (node (lf 3277117) (lf 8707863089876363362336) (lf 3277117) (lf 3277117))) (node (node (lf 106113677910169) (lf 1117002670428586030) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115691323553) (lf 1112518864292118608) (lf 106115691323553) (lf 106115691323553)) (node (lf 140753663295664) (lf 9530359822) (lf 140753663295664) (lf 140753663295664)) (node (lf 3162479) (lf 120960238452816) (lf 3162479) (lf 3162479)))) (node (node (node (lf 900812294652502150) (lf 126455380754476) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 59927477723173) (lf 9372063014101892137072) (lf 59927477723173) (lf 59927477723173)) (node (lf 6241869851) (lf 8707601867903835865096) (lf 6241869851) (lf 6241869851)) (node (lf 141304358756543) (lf 1062930883168223252) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 18143619751945) (lf 138554572243056) (lf 18143619751945) (lf 18143619751945)) (node (lf 1482931) (lf 12013649934) (lf 1482931) (lf 1482931)) (node (lf 17248821457) (lf 693631313126834188) (lf 17248821457) (lf 17248821457)) (node (lf 3195157) (lf 8707863086577828479002) (lf 3195157) (lf 3195157))) (node (node (lf 121506572181645) (lf 9297996775047603634216) (lf 121506572181645) (lf 121506572181645)) (node (lf 33539064504349) (lf 1466428) (lf 33539064504349) (lf 33539064504349)) (node (lf 139104127590573) (lf 5682263785514463297550) (lf 139104127590573) (lf 139104127590573)) (node (lf 3211591) (lf 8117360116132747804708) (lf 3211591) (lf 3211591))) (node (node (lf 29140078370853) (lf 8855464075059188760628) (lf 29140078370853) (lf 29140078370853)) (node (lf 178127595274244) (lf 5239505895649074839560) (lf 178127595274244) (lf 178127595274244)) (node (lf 1859763) (lf 1152999578522927118) (lf 1859763) (lf 1859763)) (node (lf 3506553) (lf 96764405710896) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1089541) (lf 125354526933016) (lf 120953661784124) (lf 1089541)) (node (lf 8412526037914533249156) (lf 9371900858127027437632) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 16175079633) (lf 8117206978352254140424) (lf 16175079633) (lf 16175079633)) (node (lf 974951) (lf 8191048004439824875540) (lf 974951) (lf 974951))) (node (node (lf 11745353871) (lf 138550545711156) (lf 11745353871) (lf 11745353871)) (node (lf 61027123585039) (lf 936847137911209992) (lf 61027123585039) (lf 61027123585039)) (node (lf 1135030266232471708) (lf 74774173155336) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 70926620958785) (lf 7674566195271317061658) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 6789122479188201341064) (lf 9297933718055750565916) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1564857) (lf 81371846983700) (lf 1564857) (lf 1564857)) (node (lf 1099008066820260004) (lf 8117306059743079727116) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3326241) (lf 122056528871456) (lf 3326241) (lf 3326241))) (node (node (lf 88521357615247) (lf 9298194933431208296488) (lf 88521357615247) (lf 88521357615247)) (node (lf 4228341791) (lf 990890336124108848) (lf 4228341791) (lf 4228341791)) (node (lf 7584211053) (lf 8707556835206096961550) (lf 7584211053) (lf 7584211053)) (node (lf 3473751) (lf 9445723847825856102436) (lf 3473751) (lf 3473751)))) (node (node (node (lf 11074183301) (lf 102265185058846) (lf 1153051255569743942) (lf 11074183301)) (node (lf 26940786647049) (lf 1080989268317175908) (lf 26940786647049) (lf 26940786647049)) (node (lf 16443482325) (lf 666607519023661064) (lf 16443482325) (lf 16443482325)) (node (lf 8255266875) (lf 738671707447132180) (lf 8255266875) (lf 8255266875))) (node (node (lf 83417800140907063963435012) (lf 15034024032) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 62125695672361) (lf 1112479277309526028) (lf 62125695672361) (lf 62125695672361)) (node (lf 1843297) (lf 999873891449683976) (lf 1843297) (lf 1843297)) (node (lf 9482770506746634698944) (lf 122056126218266) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 18143888236557) (lf 9372062967922403770396) (lf 18143888236557) (lf 18143888236557)) (node (lf 3825639465) (lf 1112503467505221658) (lf 3825639465) (lf 3825639465)) (node (lf 8121098343) (lf 8117360102938608271372) (lf 8121098343) (lf 8121098343)) (node (lf 3391797) (lf 990879885126320160) (lf 3391797) (lf 3391797))) (node (node (lf 18144022470681) (lf 1026930677746794540) (lf 18144022470681) (lf 18144022470681)) (node (lf 1581121) (lf 122053777408070) (lf 1581121) (lf 1581121)) (node (lf 8657969233) (lf 738668408912248846) (lf 8657969233) (lf 8657969233)) (node (lf 3514795) (lf 13959299132) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1188963496369373188) (lf 125355600674856) (lf 1062971565232980062) (lf 1188963496369373188)) (node (lf 792726454291169416) (lf 9372026976508780085344) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 16711852185) (lf 7674566185375712411656) (lf 16711852185) (lf 16711852185)) (node (lf 9445872513900345131228) (lf 7674638249566820237332) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 5838725143) (lf 136354475212896) (lf 5838725143) (lf 5838725143)) (node (lf 132504104607913) (lf 1062947927746248716) (lf 132504104607913) (lf 132504104607913)) (node (lf 141302345490653) (lf 666609714691473420) (lf 141302345490653) (lf 141302345490653)) (node (lf 3195149) (lf 990876586591436826) (lf 3195149) (lf 3195149))) (node (node (lf 51129237020685) (lf 8486276985408123666472) (lf 51129237020685) (lf 51129237020685)) (node (lf 12416524441) (lf 16577232932) (lf 12416524441) (lf 12416524441)) (node (lf 68727060930667) (lf 936825695689637900) (lf 68727060930667) (lf 68727060930667)) (node (lf 3375425) (lf 1153009474127904800) (lf 3375425) (lf 3375425))) (node (node (lf 864779649745649816) (lf 900822192135553076) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 141300197695665) (lf 1153035862406725683) (lf 141300197695665) (lf 141300197695665)) (node (lf 2056437) (lf 8117360104038119899150) (lf 2056437) (lf 2056437)) (node (lf 3309935) (lf 140751448047696) (lf 3309935) (lf 3309935)))) (node (node (node (lf 221195) (lf 13423198254) (lf 221195) (lf 221195)) (node (lf 11068532865973856010252) (lf 630578718045208584) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1810525) (lf 9127297032) (lf 1810525) (lf 1810525)) (node (lf 1148555360443547838) (lf 8191291198819703324692) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 10330428896601853558792) (lf 8855139800492854706200) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1482805) (lf 1062927584633184270) (lf 1482805) (lf 1482805)) (node (lf 9445746397716005126304) (lf 693631315811188748) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3227927) (lf 9445795899922336022554) (lf 3227927) (lf 3227927))) (node (node (lf 990878240020267148) (lf 9371810772940340330536) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 68723570860061) (lf 13960110160) (lf 68723570860061) (lf 68723570860061)) (node (lf 138554573168812) (lf 6493920524759159963662) (lf 138554573168812) (lf 138554573168812)) (node (lf 3342663) (lf 990882084149493796) (lf 3342663) (lf 3342663))) (node (node (lf 88255274414891845003001860) (lf 9372026952319524274228) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 179227241013254) (lf 76974940848136) (lf 179227241013254) (lf 179227241013254)) (node (lf 8121131093) (lf 936826795201265678) (lf 8121131093) (lf 8121131093)) (node (lf 3539325) (lf 1062946276331012144) (lf 3539325) (lf 3539325)))))))
set_option maxRecDepth 524288 in
private def p34303 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46a621591a8a34f00b48d351ab8042469a36dc75d0db5469e8d38416a3531114078846aa34f1e3c36f808280f309e47b1407780ee004403c51a58ca6123a111c0452271086e1118015043545ee1a980cea19706ac19c4e9f9d3e055c8bd4e9f9a16052c74f474b86361d9c3a549778d7e25dc360470d8ff61c32683c35907c91e9e86587a699eb468c6838cf50286351a8d1d1a3027e056476b51a39e6a053474e51a184e634aa8cfc24900c9467636b86df8ff61b7a8cdc2731f89466601091808a6f0be429b47ab8f561f743b75197878e268a8cac19f228d2696329856a934700841248085213e0b2a4c8c9a313221a344d2519380a200dc03851918c8612828b7c3ad232206e2750c35b22de047a1b5c2f907660daa677ccef02ae05040ad8cfa99df3a840b1814f19dd3a86686814b1d41464619183e4a31f1c740e4518d878a0b1a8c5c11903cd462608881e08e7b1d7439e518782c641123b6c7ef0eda426a8c2c4db21e9460e124805ca303092484047e58fca176a8bfc019043945f600c8218a2f7050467c51798856453a8bbc14102a638728bac00507e945ce0168511213145c624687cda29a1e3a37bc7cd0ff61e3a033c7fb0ded0196033800100c945be19783e4a1fb425c28890fca2db031437cc7ef0df11c2e38587f90ed145ae11782aaa2d31f2c84b436985f20da28b3c70b0ff21c628b2c051006a01d28b1c4ed094145860e987970e3f1d7438f515f8ca240c28aec3c5039d1f4e01680850dca1edc3e99096a2b7029c05f515982e612728abc5e10bde199a4bbc6090ccd190e32183688eab1fec3aa497192ee0dbc4b8515586b60f928a9c4c3091d44c689881e6a2a3043c03947578fba1d5a373c75d0dcd453e01383f28e3b1f7438e514d8ff61e9a309c6130cc1452e0ad848ea29309241655147815a04ca8a2c1750119450e0108084a283106c165913f8e761e5289ec5110a2e3e9a89dc3290bee14c23e3c7c707e944e60108060a26f174c36147118fba1c42852c241214944d6329827b02c615ac8348086a26715ac3d6c30d0f5944c61ed83e1067144be17e82fb003944b6834856aa257092442e50a380420924851473b8f6e1cea894c797082943de01690f6a24f004c049512580f600a40a88082a24706940d3833886cf133c20d430d8f6e1f4a104c2f9061e0c341b3803f041202b400e512185ee03241aa830ea21f0be4887511f80be1ba637487f90da9447608881e8a2371384250478b8f16101a88cc76b0f1d445e0168085222b1054889c6e70eba1e5a888c4ef0941443e1d983668db31fbc36c510d8ff61f32885d0c306054426238846b0d52441e3068632a20b0eb41f2510386460c7c0d8475f8ebe20064018800a20311f40ca812687db0cbc1f650ffa1e202123b5c7fb0ed543f685783f4a1f7049c87cd06d0db943de8798082a1eb110424e50f387e643c6373875d0ee543be3bc87ef0dd91ffe3d887f90f191b4e369875e8ecb1d943b387fea1db04540394533846214ca875c32f023d43a62e290e78b7616bc82850e5823201ca860c6232181438e11782b2a1c317c433150df8c460d8486046338c460d8431950dd8c4618ca188c6150621436e1ad83e886070bbc18150d98c4a190433c47998ffa1e62869d0d301fd1d3617b83510c2a0c3a369c6d30e9a0aba86bc35107cd435630986628ec71d8c3f9c7f50fe5434e36887f686270bdc18950c785f2431a868c2f706a20c3a867c13f1c313846708814b1c5506de22080d6836706cc19781b6a19b1b7c865c7fb0e35197e28e85ef0cbd4326275849c8e0b1fd438250c787520d9a862c6230c1e0d5c31947e38da61f8c2ed473f8e7e1c0a861c7610e7f1ff439f47418da61d0418d507b81fa0c6c83d8700a183182431947078be60ce2368c6d10e0d42fe17b830c86230bdc18850bd9ec23edc13c8d2894ef09ec7d643658c760abe1788364855b0ab419682ae92ff13bc088897d82e607a211bc1ed046d1bee3b786698fba1bea185c2f70615199633485df0cc9149e17c864306d9148630886670bde147a284c2f906cd0f561cc83d5063641ec3af42338c4e08cc284853087df14842f0852687d70fbc18f83ea92f325fc4bc868d12f929d618f832d04c128ae5158a750d1229da85dc1712171032e06590b98076023285bc3df07b20ce23e3c7710a9e1b3636687c6a16b0a1c01e808ea167425c858d09b215f1f3c856c7ef0ed942ae01d8177011942a61ac835f03cd429e140808e8e6b1f8439a4265846214d212fc25f06420992852c02b04d6428e04290a1858a427e36f87fb0e7142762db9096a137144401383f4a1330214365c6e10d961db41fa50978a2215a284ac6e321271f743d550918a3200cc1fa508f804a0914030508d821e033a845c7710e4f1edc393508988661242843c40b0565421614e8098810b01ec0425083806608fc840c04500c1026603e8098a0ff112c2ed879d0ffa1f923bac7f90ee941f62d28568a0f7200c3a05079852a1674172507784aa01d283ac04b0131270629589c0a0e71b74838c7f90dd141be0848338a0db1fe4385506b8e1a1fec37550698fa61edc3724a71884a112a4d0c62704620ce229bc3b50c8a0daa11ac2350a6d26764d08a710a8e26724d0c5390a7a2682833c5391491419619e836f07a1083e102820f0039) (ReplayFast.packedGroup 6 0x43da96dc64d09a2124a96cc33305554b5e3c387a4a5ab1dbc3b986690db64b4e060800900bd4b4621583f28c8b029c94943b58c8a0ed433d52cf877e0ba2966c043006249ac8df9218a5970ecc09b521980624862964c285011d4b1e0c784c525194b0e022802325854b168498406a58749ac960c6d5257f1dd487b52bda21a41f295dd29b250a1bcc3d752b98046010c93586d520e24a1a95bc18510191c3e3bc870ea56b146483e52b38dc210ac85683f2a563136c24d52af8dce022283ec55520f9043608e810d06714ab636f9124a5570d5418752a98d960222953c6fd0f5d4a9600d80a3043e0bfc05f52a3822a4a860289064a53f136c24e529d8072014483b529b898a480294cc16d252f02b409b42018dae1b7c40740d78146003406b82ff04011db63b686e08417082c00e5295848a0192949c187245311f409350cb89da126a3cdc151245249aa3ccc1ad21951e163cd87848897109422584370f321e72948d16703954a3e21587e4a51b4a140e5928b8e3a1bba3fec1150ff94a260b687fca50f061404b5285831e025a941c0ad24ff00dc220927ea50300dc93fc11501a149f60a8926ea4f7012c0c2813f24f3025c8398082a4ef128c09b92758766190a939c245210149c6021805ea4df00b4288926d8d96020a935c0f700bd49a6143803d0125499e1428090a4cb43c48ca5263810619a437152618df21c3a92fc26b010949769269074a4b7065404d5259819e1864068525789ea128292ac52b07f5494e08c9064a4a300b4135924f8a2e4262926c6eb24971b7c0425249819e034430c90bea48f068c0995245814e05143eb52438432087428d830ea483172432d857ea47f14341fa523d8afa160432d85d6a4771b6c03152398472018291bc53d07fd036600d821c81a7036400980d2a46b450c8ce9138a467046c0f4523184ce0212917c021048a47dc8df9138a45b00fc10e801b01a148961d88642a33348948cc5111828a4442915d19924534674041522784d6420c912d19d2285488e0af84330fc948860ca8096a43f10cc06051db8306476a90ec7e900e1486e32d8578a43310cc1f95217877e079a90ac6c30d82190433f5213876a191433f47038f921c0a908c711080d483e286857ca41b0114367877307e5482e1248061237e0fca904c03900a20954903c11900e1481623e878b0e26049a901c4770255480623a848ca0df045c83751ff8ee647f63738082a3f7145c8fa51f98eea1da28fbc51707e947d61fa852b0ed247ce3ba83fea3e31ddc36f8082a3df1dd436a51ed807a0a0404551d78062475a8f5c0a70292049a8f4c0e701d600728f3d071012d479638886ef012d444605381268ac7190c8884561886600c42b1856109221eac8ca51e3802e01ca8f0d1010ed102c6058801ca3bf46fc1fa51dd823201da8edc295014147668da8070a3af15a48579194a3ab0f8c0f251d3808642128e8c3e303bd473e1f181e6a39b151c03051cb82ca451a8e4c52b0b2d471e23a878a901311dc09447538ea620228e2c15f005202228e1c56b080a123a8ddc1650ff9465621983f8821304243f451918fbe165a880c4770e8543ee23b80a7025543de29583fea0cf1f7c3be5065807209540384a7187ae46ea407c02101051f8623e87e0901b010c04b4803808602623fec0ad01a11fee042800101311fe632283b506d11fd614e90748fdf06543eb87ed8012025a3f5c555053a16623f4c25104b20ce23f3c2f923211f9603d90f68fc300a487d47dd84e246823ebc07f2201112e310844a8ceb1884538462d8c3618b2226c6210899187630e86748ce71874339412580fe0492095c07f025504a603f81288f7f14ec833412780fe049a04dc07d01350c161778304813b01f404e409780fa025a3c1c39720c9020e03d8082810f01ec043408980f602223b3c1652329190e17c86428ea71d9c3a9472f8ece1cba38bc7670e2d1c263b387088ebb1fd43c147218fea1c82367c75d0d9d1d6e3ae875a8e271d7438946fd8eba1bf2379c75d0de51d1e3fd8746801f1fec00747258ff61c923d0c7bf0f411e6e3df879a83d71f840f5472d8fc21cb23e4c7fd0fc91d3e3fe874e8d8f200c363473190061cc23dbc7b7101d1d663db87588f8b1f7440640e38fde038a364c7ef0d911ec63f787c48ef31fbc3bc47438ff21d0a362c7f90d891e263fc87d68f0f1fe43d845db8fda176a3c2c7eb0bb51e0e3f385da8f031fa42ed455b8f92156a203c787080d1d263c284068e8f1e0c20347458f12101a3a1c781080d0c6e3a4831a8e471d1c18d47218e8a0c6a37fc743063507ae39181ea8d8f1c840f540e38dfe038a007c6c7001d1b3e367800e8d931b2400746c58d8a003a89dc167011941d603e90748a67189c29942658c4e099233cc6250cf10db617c836c8cff189433f467b8c4a19ea33ec6250cf902c617e80b0861f0bdc18742358c4e08d2297c6270a5d14c631385308a6b189c29a41f185f607c2227c629089d17b62f6913aa1bf1abc86f51c1885612723dac7dd0f6943ee03d8145014e43ec04451bf8ed61b5a11bc2a5046d1f7e3db87dea37b19bc2cc51b3821e46ca8ddc3dd236946e603e86d70dd6017c04b80f1236f060c0f051b580a646d28d5c07b235546d602a8338a367034400b8070a3630fd48578568a35f05d48d6c0350119)) (q (ReplayFast.packedGroup 6 0x13e48c55461a6fe5022a2fc3c50595517623b8143024d516e0ad84c508ea4692a2cc1570111515e01683f2a8ab0a9c152810b2246079aa29c043245d514602283fea89f09cc042544d82764702a23c511288d48ae0ac922aa897091472454498216079aa23c771061a159aa22c4f7084547f624791fd0f5d4e0e87c8082862b0d049c1410381be19d207dc103062a03eaa15c02126a13fd6a158ff4a88705bc24e54418fde1b72a1fc409089d50f60ae81511e7150ee02186dd0dc241c436c94398132025c030941101b60e8c1129437869641eaa1ac14b272150ce0a587eea6a3010c9a8805ea863145c936542f8036005406a542b879250aa21bc425086d1e4e3c98414a4631b7c918542d875a06d419183e8a8570f1c7974ff59e720f3c7fa5115a22a020aa14c13f2721509e2df841aa84b0c0428b824512dd508e2d88416a1d70d6c87583e8a8431b84856941f806647da418c03f01aa006c10f482d86e2223a40ac815105a02f4418541d853a0b12a0dc0a70fad50660ca880ca82f057404149bb84ea02224dbc497117d26ce0ba80908bff17fc31643bb877619f24d6c5170a22371230dc61b069e036c390491f84f626ea48ec2830afd0dfe021934d00c106de17b82fd036d0dde17b891d06ee26cc1bf891a86ef24741bc8377123d247617c82f7136e26b41c6891ca7fb09bc53b8fb6a7f342f49fe93f8a82b32740a58c4e936b26bc4da8d35137709d47b649b5935e09dc13d8d16935f26bc4dd89b306de26da4d7d415136a0de44d7541586e60e0c4d65413804e477ca08c02700bd503e0168084a23f010c88f8098a81b2bcc0218a90a7fb09cc9fe47efa0da41c43f747118e221e4aa05c6df0f1e105a101c2410602080aa04c51107e9501e8788088a80b0fd4a01d08b04055006021804b18054ffe8df9080a4db00b493640e981d200727b9c27b04f23dca9fed3fb1fea09d47bd53fb84de09ac7c053f9a7de35241348d22a7ef010c04e480190021eea1eac2b9044a0f529fac04b01394fce20b803127294fc6124824118ed4fbe1398d1984da09c468c53ed805a43fc1f953eb8096010c64753e9808601829f3c14b010d4f9601f80cea417009c90553e382ba1f929f0d17319914f7e0538a48a7bb029c0a38a48a7b70b1c98b9074942b29a450a837913ed292692d8989a0d61f5a4c1c983131228fc2a48a489313151c2a58a409307261c4c4854513054f662e18416a7af15543a151e78086479c36e53d584e616942b553d38fda049a9e8c6df27254f3e0c181e6a79b00d403953cb82be4e6484a848ca7934cdc9e3c78f278b1dac90c53c388ea1d1a9e0c3e3023207a29dfc6e10dbe42b43c783f3082a10ac25f849ea77b012c1ff53bb81d6039403953b9805a4d4a9dbd09309254ed601a92c8a76719bc25c53b180260232896d12d01114ebe0b48132a75b012c1fe53aba1f603141bc8490a753194c24853a7897e46da8f5c47723d54e963d58490a74706a40f353a187e64e7e3d5848ca73b043c01b83d707ba49248da80ab24394e6e8898418a73300a40af8082a72f01141fe5395a2320fca9c9c14d272300b4041538f80e601d407287e8a71b0c1439f80fea71708bc12e53898e121f02080c0db038604029c3c3a50ce54e160ba849c8ec717fc34787630c59448630a9120a70702f407e4a47825e0daa4c2ca471312261429d8982948f291c2a485431479291e523853d14814e0684d937fa15a1e4420b537d882e4cf404c515388ea454a985c07d032a11f49858096a6f716a420b5379808a4dde87b85a926e54dd62a786cd0ef94dce9968416a6e305649959336a6df0eec33f536d899a4dae2d68412a6d313b499353678276099c04453658c9215fa9a7c167269d4d8e0b78090a6c31d0c3e5856aa14f00f485352cba596451a9afc16909391d8e3b183d0a6bb00ec0bb8092a4d7008c935535b82d6451a9acd35526af444c99b535580424d4e0ac8082a6a34ca420a411b82ea499a085c11b02160ce29a7c1a303c14d368f386d4a69705940d19146a6931b24370534787c60baa9a2d1e70f194d0e2679341830a4cfe99c8414a67b1bcc3cb533b8e861e3299cc78d20e2203299bc4cf08294cd62da9334a5e743dc2aa92f2a66b0094939841726531b6c3cb5319a6320ffa8d5d32923554cce1f181e8a66301143cdc0210f354c9e32d849aa64b14e41ff524b80424c949259326a65f104c996c7790f214cae8898082a64f011436b8777264d4ca602280830dba1b843ba86d9264f0ffc2a08222a64b0084991c41722260212990c4770e8d48160539204a63f008c02284170f221b64935531da24a393a98dc02901094c6629e9080a62f41c439b531589be1282989c18f01354c4628885b723614c3e83892f4a61b1dac1f9530b8de61e2a984c1af228d085630b821483fb0fd43b887730e4e1b6c0fe800b00c1420e0139082a60f19242c0530384da4c0a982c11523254c0e2aa874525694c0684581fca5ff08e417252fd8db6018297dd1f907e9420e841851923bd4be63b583f48e8b0c343a252f7806614641fc52f58096025a979c7790e914bc637592ef8ed6426a976d0c508d946160bb9184842b085485f52eb853a026a974c13724ea04ca971d2e307e54b9e0b7808ca5cb10cc90c92e38f564a6a970c29d25bf41d496ec6ed0ef2) (q (ReplayFast.packedGroup 6 0x2ed601991fa8ac310142b047eb8b4a1faa5d4c07b22692de6018941696af0084a2c4b5384f64f9a53bc27314ed01e613d807883d70bcc0f546c785e61b1a5a1c0312329075e1d681d6963b00dca3a4a9b829243ea547c393082d1b2653881e8824b04945bc4393a2320fd2092cb75024a00b403e82f505e6012c36493490dda04ec0ae80971622060c8a38b3485db05b49414125824a052c5ba412585ea0bc49c886dd20da04940c187ef0dca1d6403e93490086012c58e82ed05de2ea45dd8a9b177a13845478b11021e05cc0f184a1077e19241c94a8f85ea0bc49c886dd20da04940c186e50eb20bbc5479263085603c424d8649242e0e4a58ec2f505e22c745a58185272243e40924b1d827e052c5a94b178a1a1602549c16909412a3e01682f505de45b49c84a878b4a165a53ec3f522324dea176c2ed005a01f417a82f30ed22c7436242ed971e01f41768475176a2c5c54381151526100401b8073005a01f417a82f300821b249a486ed0276025c0c1950085db2a3c58b8a87022a2a4c200803728fe0bb453e8b43015a53dc5ab84f922a2059454581e92922033aa7bcb17150e04545498401006e01f40ac9349008201ca547c07d151e05649a48b1d80962de2547ca871526138c58b8115080200b403e82f505e62a3c36486ed012e060c58e4a8f8082012c5474b1d80fa4d2409d81e116952c5ea7b807d163a012c9a48163162d2ed69dc84c5031e1b7483887870e86026c5d5c59109712a4e54994f716212ce63c384b88fff11d426085870b2251b43ff84b895272a4c03e8bb500964d240b18baa95272a1c08a947f150e00dc5c7802d0b520fcc20b842b0f1e1b7c9c8813b02c603440568b38950f2a1c016807d05ea0bcc54980430d9253dc9a486ed0276058c0ac809703062c5ca80cb4b231313e48c44b8789864eca5aac14d24052a3e8a88b54951705940d086050752078a543cb7d2a0251fca7b8a8f150e2e1c5455501805a01f417a82f300861b149a487690f1a540a547cb7d005a01f417a82f32a021b149a487690f1a05645479503a29e121c20a4b8796fa00b45c395018096010c54d4b87a69601f417a82f30d8a1e34a708b86a8ff05349c990f92405042601b9151021e05940848a7128fd1ff601b87fca9ff00dc08791baa4070bd41789202a6930bd4179802d26924e42a5ec039297953f60d083d703c953ee270849ca9ef00b417a82ef273210cca7b5265805a49949cc54f98b6a5182a7bc15f22db45b4370544da8ae51349c846cf80fa0bd41798043004e105c3678796a9eb03dc05f54f382da451a931c2f505de00a49315411808a504295ac26d256953c62d491f725cb4464209506f82aa4b92084d06f00e6042403a506f80aa014c83787e900ed53be262847527951f9e26e87e6a2a300dc8a854ed821e4192970c04b25c141de01c9076a1e343c48e250e580a24392a75c52b0f8d53a601b91b2a9cf14ac47654e5808646e2a71d1cd082d53862608414a9bf151c10054dd80864a12a6dc475091d53661399172a9af14f4a2854d584924bf484d54d3808649aa93bc177015a49dc9ad4645827a1912983d307091d44a614385808dfb133c013843301ee055489486db0dfa4b4aa68c16b2611533e2d18416a5ff0a5497f54cd8a56230a3c9c48d21261e4aa65c245004a521a99cd339266d53263b48773215a41c436d87910132018415d8416a98f02e40325301a6020fd207ed21901f953162648414896f063c2628475096d530e91f857ca5fb4bf43b954af89f2108a955c4750e854a362aa859f0ad11d4e2da84168ce7063c946463d814e1f5a0ebc1d721b50abe1d0863d055e1d4c3394605815a04c2181c605060533d66778cf4819b186406692aa8ecb0d3c2ff46558c7a0aba2fec3a1295d0f4e1a485fd06e618ec1e987650ca953061a894bf8c2a42faa5ec255043952ee12a8290a70f1634348863d270d0ee61dc867ca97318dc30e54b7a3ce203aa5ac4a30a1a10ac1fc52ada55a1e3aa59c33305650806010804304020182a58c50d24d952be31e84ab0c3952b61d683e886af0d5c18754ab86ae183c85f47578eae1b8a931d263017d1d268568748a953237447284610a7623d2a53c005024d47be220846aa1db00dc876509f8596427c043460b8c1618ca25bd1ef096d529637987b88faf06543eb906b27e94c5e04d9317058d528e1e386510d4152861628345058d527e134918ca93b05bc049525f8056497a054c0a901b6049a85cc16b2171526e134945ea933474c14e9497a62e0b12a42c04529090d561aa830a8b33166404c5495809643da3e6c7cd091d524e2518459094150de40182250086025c010805f01b60e8ca1b549186a246d299dd33b082506260238189012d523e08a8076a69b4d3402f548d8cde232a8bfc01122fd166637887df0b3149ce0129272a917141429751ef8f721bcc04b4063a3de018aa44c0f1097e079aa43c043290b105c9948060a90700d404752c1808a4b04840548180a209641289123014151fe0d081dea8fb116403b547b82de46b2a3cc353061551de0ad915ca8eb02ac08280d4a8e74254043547184aa0baaa37d39b273151b62608418a25b194c2aa912ca6db486488c936ca8d70bc41cf874aa8d3063c1bf5467804e1e3c3c687910ed61dd436c931907e951962e1841aa8c7) (ReplayFast.packedGroup 6 0x179c2ee833506620c9419b812d006a014415581f1235a0284206953a825b0aac01a8051235a028409d840d0306105c04781b50f2e4414a3d812d0e3e199c107916500e203c40e58463099e44dc82c498f958e038e0718fb101c6263cac595711fba563c7b355718ba600d4aca9571011d56567298031006a023c13393112b2715547ee5571aae24c12ac8c333065a07b4a9d5571842255c2ac7c5550b4a0f02ab8c5110b6e2392ab3c0f32ae1044e0899566ab1b00c48c8c52b0a2216942aa83f523621f1c3b882b72321562e0718d2e931f038c7ed422d88ee4f5a071c0e3045a263aac4d4090ee21da485687df0eea1e442ca83fb094e104aac3c55507814b6619792d8ab0b1dc4ac1c30d0add481603f9204845b08b4ac0cf2323e63c62abfc52b1e31539e28888e494b754fc75a47658a32555a1e0c0330a3209b48d842ef85ee0bec10f422d845a103417785b5022a296c1f785110eca0f043c7876b21220fd40188e3c8ecb045401a808f04ce1d9432485d30fee28fa52dc11514b60f043c7876b281200c47264a5b822a00d404782670ba614443b286490fee45941088a3e8fef118c22e849a8ecb15bc3e7830d215a1e541fa94170062398a177c5b505de296a368c5551f710f062099417099e402a177c51100a200d4038808f0422174c472422d8b7a539c116806f0ba62312116c5bd29ce08e4028803500e6016c20b87950e76023c2e9826504ce208c47682c50596071c30f822d07960f041e788dd08b2118422b88cf11ea23543b280dd0fe21fdc3a086d105de03fc44d80b32afb0834a3c557b806253e2aadc4ed11b9539e8b28051006a01c422e8463081a16f420b878f221a539c2e988dd0992133c81791f320ad539e01a808f04ce126c32490238a2215ba4c7c98f01c5296e01a828b011d263e4c78fb70b864dfa4c7ca5b1e4200d4047826700a2028414a85d3081a263c11c826520463ffc80a913f8b52539a811c5c3082e44fc162498f8ba600d49829023202a404473285a9099200c44c783f4a047170caad4a5b9e423f4481190150a5616a42e9840d20221324a0b878d0eea43dc00083f5131e0994476498f806a01448b2807108c6119c4c7854914b5408e2e980350b86105c3cb871f081a556c13288ed20460fbc47292b58a5644f2811c051006a44bc0c18257049e1e642958efd20be132495a9022aab723140288071260a2184231846711ba23d42648e8f0a92556aabcc54911e955de47a854311d955d6a0f8f6caae755b47b6557180e20434ab7c2f705f617942fb851d043d041601b810501560342ab6c5c32ad7105cab0d119283d03ce12b824f0671038eab08d34814b029402680f30892038aab4c0e50671559e18393e4a31b09c48c65561aac234a28f9c52b0b6a105ca7c878d000247caab2c52b1489558ea458a44aac316f420b94f90f1a00043ba8d2d21ee34daaafc187256955762068d32aab700c41fa5559806653e2aabc5552361552601c82572a9155566998d3719e211f49eb52b58282457290fc143004e03dc053921e934b09c44d24c7198e24ad465847a788ee5552249c1d30f4e124a9b0c5550b4a4d823adc75b0fa9035e386872501ae4a4aaaac1430919554e23e9302aaa30f3c26581ceaa9f1e94a2d554d82de128aaa5c15303a555261838218aa8f0c342b6554580fe11f49088644a267516c3299132aa87443439c529b82aa4a6aaa0c0ad02d6034294dc433253554fe03f9502aa7b14641368568aa7706d4096801caa730f3c165553782ae073aa9ac4d12a670f240e75531a83e3d9aa97c15702ba38baa96c051007244ba10bc3ad05cd082e10b820a81b3004c06c552b85ee0bec1105239808248e48bf50cf82ae054486751a38a2e3902677c08119de468aa94c15702c63d12a93c2751ecd54960c092ad02f9425684a8088aa47067c09a5521aa42052c0b18ef4aa433b6c0a6901ea03704ec0ab81512346406c9848e6a9e6b3cd40b1815f1c553cd679a815d1c61547e79d81631ea54e7e219939f243154767b584c71ee1158e0cf8169026604d400b95190ac543ce8798088aa37052c0ae8e14aa2b54547b75519854e069c050470ba4321c2c8f555178a2e3e72a8ac2751f8d464e0879192aa270b54a4050f1a1e24862a88c02d26453d6e26084cd1eb5543e0ac929aaa1b4da4830550b96a22d3408655098b52104aa83c04528cd2686119821d04a62682a82c3932989540e23e8742a9af1b8436c86dd0eea535c1115501808a43daa7bc47708ea3baa094c47d030e04a2a48c2fd05f204da82cc4c909a64162a3fc643026d4efe09d93be8eaf131c20a439181121d5c1c8547584ae01c2a2cd2d10939505e2648418a7cf4ee436f878f06cd4e6e97283f2a71b1e3ca365357a6ae4ee2980d39b01054ab60568138a4c74ab420d52178752190a30bc617217d48362ef85ef0a4547ee3c894e0a35718a4076833896eb145c53e4b4b85ca0b9c1ac8260966b131ca784b11a1b60baa092c125081600b45c78b7d26f61e3c36f808316ea2de40a5815716222cd43b38b4aa32b169c8b6c66f11f1451e0168a8ea26b169ca73512d87ea2bd688c94e0824b049457a510180664c021eac27b2259080e0178202868b0d141ea50fb86824e323b1c3490ec543e6013920c977b01fc88043d38d2e0f4a5ddc0212355)))) (q (q (ReplayFast.packedGroup 6 0x14e41fd5113800653648895231805a451c20b850d0f1e48c410e5131888a11a2889c0031d5700b49ec878f0dbe02141378fc498e3444c9ec47498992445a1e0c13f1e41066e01c90e481c744c489d40038006038cad495af03360f0401e91311d563b2c848851904da3bbc3b8830d20f90f060cd80e32b5244ec0018eba8337038cad495af000606f404a807f25a2007c01a803d007610343a483c126c211dc981819b0e164a5c90c84a90ee21da418687752a7e31c42aa939720550f06277817507814d867c790472b1e400a968c0e32b5256bc0018fbf2b6211dc3298fb11f7e01fc138936087833f742aa85a507823e44a9f849d0ed24b423a4d0051eea1d2480453039c824c0c7415361a6c23f72adac1112b6705c406755b1a28a3f5aad7c0031fb556b6a9f958aab5703d43a555a9800634ba9ffc027213609249ff4ce78f5a15ba001cce700051d962d187648e9301fc23e85550e91569e3b49090ab2f05c40454ce7864a339aac3c40d1ed5339e6738fb6aa57130494bd2190f561b42898c013033e059c0994ce78b8604b47e846d188ee10cc0a4848c84af13ec898400381c6095c0018c7d01c6095c0018fb700a2103408c8035235e44ec03882390da1296e1f788e48f873fec295900e8da316d43688ce714b61f0c7fe4a5ba8da296c3c647c38b6a3b3c809822d0f85339e7fd900f252e1f0e288852b0f86153a001cce71fa2320420691af0b7a3f3c7e6946d0f1e1e343b580031fa5339e673952b2b0d563603f84772b2d561e2de958d007a322cac38c68ab1b16f489d9145081a321c642946d0f1a322c1168c42aaab09c4a9dc6530add54ae01a913b235e10342de953b2a5651b43c7878d0ed64864aaa80038aaa4aac0019408aaab42ec72d552b9d7a3f9403f847d2a564642a9dcfe11fd63afc8c8807f08ee54ae00092f2a8eb083406953ef8ed6424471d531988ba1272673cce71912170c8d78fe328da1e3c3b592192176396289bc45903d1339e2068fe884af095c69447498e92424266fc17301a12b360228acc84af095ca9d8d34959b009c98c4a4f833e4eba12bc25717fd26c63b583f08e2f4b9490c40cd819a448424d4335819a0c3c30a849e822f00e408b947484af26c419a8cdf01c604644d885bd081a54b438b825715b62b3456e84c104e2194c28884130def1bdc2b7425780a200e40388257049e16f4206912301421d9c15583ab03ce12fc209878f0f1a1daca0480032aa91c5e07181192a5a293c028803900e2095c12782392246028438b84bf08261e3c3ca876b0d9a1444a04854f006233842958cea949f18a42ee85e90bd6188c56d8ab50a3a110c23684330a2213ec2ec8a4e866b26c419a8cdf85264fbc4d883ef19ab144443a4ae1a3562b2e3118470866b038c27781191362103401c8acb02e649fc22081b7015602bc19a844f0c4611b2565cae1159600040018031156a2acc670833502d233ac66a847d25e52b2e565827100722b1c66f85e50bee1474147952a99bf014408c803900e2095c127823909de16f489180a103ce0a541df82c3226e1ce2570c40d19ce354401891911ad92b2e6a28acd15960cd40b98d4b2b1a337a4d8cae11a4626c42068d6b1aca1304a0f85c325c926c657080e3023213bc14989b102e6464c4bf844106b2127c6a4d4bf01a526c66918d4904d233a418083ef0482145c4d8947912b92b86071840d1ad62b7c57080510072170c08c95a700e2359412782571aa613048918413014235c413285d30f2a1e3414a852b0fbe1dd44ab859b09660feaad3c03915be2b8402884ef023201c412782572246028438bc1e707560aaa19ac03900a213bc08c81e100e2069c0d280f281c7038c19a8716a2b7050407b830122b51c5e38b8fb0ab4b0fd4ad1d0af0ad95686055801cab3f155495552ef878e3d328b3c649093d45268b3955e8f834bbc36b4717a2923c6a0cdd2190ede424c334876920da10cc0a480a708ee1c2c54d80c1091a1244054839f0c9a066c26b87170f8145266418fdb21361dc439d8fbf04e20f142db9148ab3b1e84081507f886210b483f52d5804e03dc90c843302aa4b52acdd2190df6487aaccc2712b2f194c9b04755875e19f219ac0e30eaa0cd2acad37f21214a5e805953f1d991d563aa8325252d562e3b4909a8eab1d5463e5571a43210cc0aa93b7a76e1dba94bc7551f6d263e4c786d68eab4a5c3aa953b8b7a4e0294bc7551fda4de47e851c38992557a3c2c14103a51d563aa8c56845b01fc11647558eaa1e14aac8c68a2cb1e3c89bc76b2811326e1e7866f0d411e16ab68c76886f10943c28436931f1daca0f4755991216f420b898f0f1e1d540018031226e16f488691650e8e32149e18477238609c464d94d1188d470e2b5865318fd45966198c3f187209c43298b738aaa15aa3aac1f30f1e263c3cb871f0ed61d541f983f50c06321426793c918fe09c41e28b72991b08e4a2f498f8f1e44342de8c8d006231fc13891370ad619246178441131d32363c7876b07e610ac88685bd18fe09c489b856b0c92193c8658c8ca26f155464550fb84e2194c0ad91c296e7194ca3b815b03a60e5406d90fa931f05dc25140b5816a1b1219bc16b252d04b6022812c866b038c69a8bff064b009ca7c412da8ce105a071c0e31706038c4c78b7316a22e342de86230bd2) (ReplayFast.packedGroup 6 0x582e7c792231c8158268928c2e89bb10ac26e5607a0ea162c9de560582b2054461c55bb82ae056464c557189a255c2adccf350111501e79a940689c7138c2115275a9e64a6493a95baa12f4d8484b917280cb56e40325603901a070c20a560182a2396aaffd5ef082d48fe856923eab5f3f742aa95aeabfb1dd436e55f78a1a45faaf7c78f0f1a1e4436f90710db2203c40681bf24e11f4e32783c90729047e072811e8247048c3e992092bdd1f4e091840b0fa5472623392148fa757dc8e487d2abf7058c0a58ee8abe71554288859f236147268e495f2abef322c1928fdcabe709ec7e351c984f6099caf991c92bee3f24afcc3e30b9a0b9aafbc27b2bee31fa8e4c55504f600b414a85110b3e0fd43b887df23923ef2afbc02d0a220fd485687910ed21dd4a6795011f9557ce091840b22e6425caf99172abeb1e4419a55f3824657cc08c92a100f157ce2dc86810aba100c2e788c4ab4b193cad24335898e104a066c019043e033419a469f94b229ac34f8a28abdb1934ad255858ede19a40635583ab061b928f0c2791ec9158600c801500e5101e20390930921048e091917289fb56141fa4123824613f4016827b1f9214442d983f50ee242b418687910ea63efc72785611f8213cc7e395f10c92126caf991cb885604ec3f251b9a3c248622b0c64d02be1582091c12322e5447612a917f29d92ece32495f2976313e488e4123abde13f4133827b0246574a4beca7120c9048e7e4897d2bda0f741eb802d0a220fd485687910ea63efc3b8830d0ed200fc09191b917622ecc64f810f04aa47628dcd5f10c9257d2091c02d0a220fd485687910ea63efc3b8830d0ed61da403d926f1f8e010c83885552be21d0c8dc80970c9a0764279812323963b5a4bec02d0a220fd485687910ea63efc3b986db0ed21dc41868fc92bda41c42ae93f712fa57d464f9471021e09540f495eb00ed57d63ba95f10c9a57cca4a901692fb157432486652be213cc4be8c9ea2fb00fc087825522fa4192af9c4f3094157c62aa859f0acd57be03c9172abcb57947e455ed827649ba9fbc04324e244e4078823903be4fdc170534d80864d32af5c4210b9d15862b08566abd312fc20a55e782e648b2986c42b261a46e2af2c15d02c63a32af1c08918e6058c63655e1822205cc2208d492951577632788f6abb7004ca3f55d782e646caaeac5192b0a4242ad2c5a116e5564e0ae8088a133143484c555784aa47728e2c6230c4a1b0227ed1c509fa1004ae651c5a38a1674aab827b26c23efaaabc02d26461444ac991b0a6331444aab51c5a38a45cc13c93611ecd471627e83e3005a51c413393611f7e14441fa87730dce022409d816302ba471427a8fd6a38b07a40878e528fa715542cf87d2a12f09ec7df44fdabaa4d8427e85cd190600b428883f50ee61b6c3b490710086017c93780f10276010c1f184fb03c6060c04b44fdabaa14441f195e109fa425c8e282672bba09ec63f51c5805a0fd43b986e7228602248e2813b07c613f40f48111185d425e27e8511005a0fd43b886cd061a0f8c84b826704f60bacaee82392bb6327a84bd5cd09fa144401683f50ee61b9c3b8830d07c6450c044813b03d2425c2aa93191971425e28890972b4a167c32495d7197157869b095d50a2200b41fa87730db61da483883e322e6099c641802d0086577e030823905c60a5404c55dd8a2200b41fa87730db61da4838804300be49bc03080f1027608e40f193f705c5575eaeb849eabb715542cf85530ace18ac32486c2ab9b1734ae655d98aaa167c85955d788be1b0aaead5b10ee61b9ca0795d384f6372aae8c5550b4615aaae7c5550b4615a2ae6c4fd0845572e21595c9a72a105aae3c183239d25f6087897c87ab058c1ea53f783060a549fb55c58306078a2b6c5190ad9570e36f876b2899570609f81872aa156fe016849b094210ac09d90f2ab7b3a5c219905cab7705b425144dd89ba126a88cd1192a114dfe2d1937ea9b71314a6d55b984720bfc10d55b78aaa167c84b55b1805a50225cdc59f29d5000e5cd80031f6156be7ec953f1d75548e0b48134a75310cc23a93a8a95313bc220849ea70705cc24f530382d2548a66fc1110882337a3f0cee90fc2410a05ac0b500bd497e12492c0a14304fc9c190a0a2270f3c0e9480185ee0352001c00329b2200223dc55908f61d0a850c13f252520065cd8fda8c3b187440084d49fef4284a274ff3822a11042394f738a721b543ba94509737000c5cd91131ee616d47db4f73a6c2324c0968ffe974b17742f58623088611ba5cdc00324be52a45cd8f7322e52e6ea54925f260604640288003005a00e403882390b6a54b47f98ba5173614ac28887c69fe7046402881170b6a00e4038824f0472448c016851128121f1c3b990ad0dce1e4420984bf03c204ec044827b1fe614ac7fb55a98a2e4402a54cfb724bf000ca6c85c32952000c9818119005a105c3c786df0ed6497c041945707ea3e2c2e98823256a02ec4768e4704ca464aa54c00326060464028802d033600e408b80710ba6170c1278265082e23b4a96878f0dbe1dac04183f502761434a54853b097e23d40f086232245563e3c793d8a607000c8899361260543f62da90fca6c300b4a7c530380f63cbc98191a70b524052981c13b027e05440ac8ed11cca4a0c80652d1888a)) (q (ReplayFast.packedGroup 6 0x7ae24e8613094101e603c81ea887b0b4c0f38ae128a90f0689191ab17490c26b118daf02ae37a2126c43d015e0342113c02d04ea2dd464f40cd8dd61bb4838876b0db21e34a7183f4801f003cb0c8309019a0f0205bc13b016e1b24941824c819b425c0168081010a1b7437086df0eea42b43c783f52c72100443780cd0d9220bc0c094bb291d0336200850d2c5213ac11382db007241dca4780cd00ed0f060079619212e00b404286e1215a0fd41e086dd0eea3f449de8539264641421e0c02d010a1b7c3c7937b1fb50c26b0c800f212e322401680850dc242b41fa86d90dba1dd49f4853d277a425c7e8425384a6052c0b18ef284a73b640a6901c849b0f0476c81571d4508a672c90f11fc507ae48f8fc481eb012c5da40ab83ee154a007c0ab04ce425c016800f2c3207ac07a926d0106143436e86df0eea1e3c72c9223045209548bf87e720ee3f6a114c5171f36089e28b8f0f1f163e4c200962909d622fc2e684091f52132c7d041eb801e099c0f5926d0a1a0464b1d85171f0107ae055962d02ba07aa0f7c04b25bd07ae84b8fc4801f02ac84b802d03de586400781eb01061b74838822718c650546578229250a102465e42298096329a113c02d01061b743ba926d212e010c100853d277a39dc3cd8f4283d702ac0f79619001e03d684b80b7a87a38d40ab8e6c801f425c016800f01061b743ba80b71982525465340b7805a003c04186df0f1e1b8436c86dd0eea49b4287850d03e6099c84b80430402473411c824b047a14f420b821b277a58b49118fdb206200b404186e10db249c407a807b0fca010c36e80b5269241c42158267212e13cc05b816903d63b8c5e187230326025a05bd3f70e9a127a007d097001e30f40ae8c9c801f425c007962f008604ec016962d02ba3efc279930d0939003e0f990971cb204ec84b802d00f60ad40ae800f215a57143c883e3082e16fc7e4400f87ea0fcc2878043016e02ec88f92710dae003c114827d0d8e1ca20ffc253049a0ce20f7c0ab212e52240168d8b184637144d68245283e48bc93687710ee6002c39386db298e07fa055c0ab2bde00fc1339097044e0954184926d0a1a52f48bf821b03de07b4038853101921fb6414853d106d1f9e84b84170a724ef47e843098fce04ec36483c125063b62113d6190166425c184822719110f5e0c287ed28b9089e01680830dc21b6436e877520e2089c3f243098156425c1eb83090d931b240ab81631ea11b2679c815920390f5e631815719390c2684b80ab078204ecaf7961904ce00b41eb86c906121f9e0ab8f208613010c79c8ed9253253cc1d987e7204206e4a34928501ca08e418446c99f7e055c7a443d7808600b4a6f8ea329e6060c1bf934d012e08e40788309a8fa1baa055d5ef007e099c0558255223a45f4b09850d061249b428e813b0bd21b22055d6192bde425c8db80ab07ae322401680830dc21b6436e877520e21f940598227a12e01ec02192712692089c7e843d7a12e0f5c5d88cb702c632725d8c13b007e425c0168043176240740a6811109f23b6498691ba9763425c0b18fe287af461c7df40abac3257bc8db803f02e64e54088844123122ec466f91bb29f60f5c05581baa72b425c7ed51b7807e425c0169415027646dcaf3814d02c63b6408880ad26960344810842b272a5382af3d0971fc5505684b802d24da020c37086df0db21e3c20b854727d232228dbc267007e425c016811108824a24a0a844102e6044406994a90c2a13bc8db95e72c2e1474ae285ef07c619828dbc239236e0dfaaf7d0972c7e3e02864c4412191537e01695ff2bde537c936563f84ea3f127c5cf8b264b105c0259324ac7b145c7cd4f81a12e247c7c05489a12e322484b94531ed91b4690c876f212619a4219870b014e1b440c19489018158ee12a917f20c92c5e58b83f4ac730464b13840100ee0b6c4375637aa4e3efab08c2670af6545432d9633224a1b7c3c796112c6b3f2413a8f70ac673c5c13a8f00924b0c0449256319c9e09d471d42b386420acaa58c57b29621282b17d62f2446057480e562f9cda058c744562da12e3962ae2c0430ed21dcc85690710db61e44ae2562b81760fcab14c40109d6108ab13c4f90802108ab12c63308e556760a5808886370e0c4924227805a4fa41a58043275a514497a90750c42037411383a320f60c6c942959c85670c7c159507b8696010c4018097044a41ea79bcfc909a6131c79b54fb82e653eab11c15902c636aa84ac02d02c64254b10c65122a54e7694c94f30766190c2bc497d821e25f49ce55d7806e575a83dc0db074641eaa58c13b2961587e0b280cea8fb1dacb0b51b3830a5172364c10f006e01c4364810f006e51f48d9561da12e3c82972d2e507e957be01695ef082a07160e081c5269957169388415012e03c425f95c4ac374bfc401507980864fa420b8099047241e2b0cd0971ba958462d68416a76711f40ca93b2a12f425c8b940cd823a033298ec255291d425e84b840b04f6048c0168f170a220fd43b986e7263a048c13d8f171b963ef4016851107ea1dcc373876920e209ec93793b9027e3f04b088eb6ac2f0fd41f9850d085648b2b0ac15102ae3602a97d52f1f7d200617e88008263060c098561385ee0bec10c5077880241dab08d4f32c1f060c97a560d8b9a5112a47c401291d) (q (ReplayFast.packedGroup 6 0x284035909705ca0b841d68079254200e4a9680e5260a173c0f886b7046e1fdc72c956724462fa2188c1b506220954b1b83c100a2028420681b506220954391825904ce00b415a83df0e9214342c0857d21be52fc2ce82df0b921b2427f90d9110222c446f939b112a238c1c083990ec51d26016926d2a0a1c9e0ac901a87bf099c22083df24ea52b4173859d082e1e3c36f8083027e055c75b43c186220954b1981b4862306d4133805101420b9417085c9075a4c1418883c10e4758dc1338ea32c610c460da826705ca014405082e1075a17242ce840d06220f0686d92a086233c6c5e18f0083db1f7c2ca41b580a2103484b802d036a4a8401c825501e20c4498287491e42054404486e10df242b41fa850d254a00740f6872717ae075c5f8431180a202840da92a104aa0a0c17282e10b920eb486d41f1a91626820dac40d212e00b41888239036a07c47ed802d26460f0421ec5a91f4d02de0168081052202dc04486e1215a0fd43a693230a7221da0f8c1f11e3506d6035831100de09640da840d0e4610f23cccba501091c8e01687231f7e055c5d84723806e00b4040932327da021488b859d08561b8425f90ad07ea14342bc94bf01aa034c58e80ad015e05f422783df218211b221ec06b062201bc1288259047206d402880a1005a3c8c78d8799005a10f422087e7011204ec6a49492887b04840168e1087bf11049b44311a60a06d6028840d014201ac84b802d036a08e412c825100de2b844148caf26464fb404291170b3a10ac37084bf099e132426990ad07ea14342bc831107be10f48308b751f4910f69f6842b26d21c8c40a8e8687bf04ec24e901a836b10340da843d15c200b49918085222e167437084c909a60ba485683df07ea145c7d2443d836a0144206843d01422b8401693ed010a4c8c88b842b0dc2167426784c9215a0ba41d683e926d221fea0f8f98836b01ac028840d014221fc191831f023a06d40388013005a2d2409d947f1cd921fe028840d087a028443f82e505c21724a56487f80d6103421e8051081a02840168a45035a21fc6d78575169239b609d94931e6936be01682e90af20fa432d8f35169121fe016850d0ae621fc1fa82e90ee60fa437384ed2b7129160408179148a39b41748daf075a03940da4e6d805a15d4a498e1199de2d226d7c02d05d215e41d683e90cb61acc35c81b519de03b404492b308d92916016850d0aee0fd4a49877319de4aba43fc02d0a1a15dc1fa95bf280d20de708814502ba3a72391c02d010204ec0c080890cb61b8491f8578887b425c3a488371e410f0628b8b752a0a417a0f8cf0f0a2e3d7443f8f4283af16a4991406ba53a075c8ee823904ca01ac16a83c117222dfc2d481f1148a14ac5b243c180a24a740eb951923ba0964128806b05a604642069151078210f40ef84bf09de13ec09d80b181621c1e7b88e3b1ece3dbc9b68f688163507c3b790ad21261e4405884132a12189e2df8ff08163394c7eb8fd908664802035c1d723ba094412c823900a24544a8c929d014206940cf80b100d60f045c88b7f0b522d740f8c02d0a2e53ac5bd40b1a25e4e3c2f485eb03e202c21e0c1a507820ce48d584ef1595075e94e81d70c4e08e413282d51b5e014487687071de6230c46285390b521c8a383d29d2c6e1c1a6d7cf1b1b5e3c4478385a92ac9189e0eb82a7054a4a749828ed900ee00b4736885d1de6189c461853d14fa1c8e93681511c91189e31387229de700b428b8b752c0249b2736cb7f1cd93b6603b81d710df0a9c152950a8e0f075c383802d10de021442e82d10dc22314856854707e939b608686270bba17a4311852313091c1e166886e8b172d6c5ac810c83af014494e90ed0e0e075c132858b04ce58ccb1b88c31cda3a8c724852b1c7d3a8e0a8912524da1b7c286878f0afa3a662ce84169cdb39b4728852b1cb539b60a894309b5f00b428b8f231e3221fe2d494ea8b17075c132825104b208e402890ed081a028494e802d15c232bc43f8085222e4c8c46186e10992162c856941f1f4532be0168f230f3232bc7128c9d8b523272657c02d028a2d263f380888f3316a464e8b49168e1e6474c4c9d8a2e55fc3e34ae19e36394c01681511761075e3838051014201dc570826705ca0b842e481d69787507c8568f252bea3c7a570c05121da103494e802d15c22f0c7298085222e1b8426490ad283e39125e1cae100a201dc07880a103064a74016815101121b8c38e8bc3264607242ce92ce978700b45d8c089174b1b84856953095c31c1c02890ed081a4a740168ae11c5e38dc7128e3329e212fc26084c71c62247c71c4ae18e0e0144876840d253a00b478d87e7011205747828f3b283e42b43c89509097e3cdc79a891f8cb656fa3f3c6e1215a0fd428b8f008e0f0144876840d253a425c1f787e704720994414870711824ad446148298e9220dc7878f5d1e8620a40058bb4906f00b40a880890dc21b7c856878f0e9a105426484170b52417a414d5a91e1d1f9e94e805121da425c03c840d005a1d24790815101121b8485683f50e9a4c8c2a3885c8e9b507c7c947499d0238d43a48e8e8e4f0144206815101121b7c3c78727014204341d682e90b3a4c8c7ed472797da53145ea47238bda0432383d1e11fa11b2626790588d8f1344821461382b239f22a9c5e70e0d) (ReplayFast.packedGroup 6 0x1c1c4e1843319b51c1e26784c11a1d1ade6868ce51ac600c4264950912b6271c3c7854925f1154e03593b505a6154c20683108aa701ac9da82d3081a154c2c5cd0b19c6356c8378d588aa701ac9da8cdb00d64ed4169840d06ee00cc2a98d0f1ac6133ca784553a76a01ac19a443d9a1a551467d43779a2633ac6b3906f1ad90cd6681906f1a610c466808cd91a3e41bc69042d385a602de94e92a108ba118c1418255093a1fdc9b49121043615c405b8b1085a74ed40358d17276a01ac0f5cd2f081a01ac01993b51a0607ac69b4291aac2077a129c4c90a2e00cc88c83f48453002c69b8bb51a5907ae0ec8d3283bf104c0ef941709a635ba0efcd15066a343a0ecc4c929e1075e1aa8076816f014415380a1075a0ba2058c9c912ba150c4e54079a83e145ca01406b8816014405b806b016253b403c802d212e02dc206806b00a202c4a76919304b257840ec8089021e075c0ef825283b31b7ca10878f1f263e847cd843d28d9075e05b80b100a253b48c982592bc2043c01b806b2a32425c1f182d3014206940cf912f243a0c445eb40b180d602dc08c92a100f202c20dac4c129e102c684b80b100d608a2058c0b702324a840358079016e13bc08c92a100d6425c01680b103ae07a2058c0b701020464950806b052213bc0289519212e0f741f185cf01620a940ec8b8d0369076605b806b02324a8484b802d03af04ec04486e1215a55d20dac1e1034a448c2a985e5175e19841bb40b187c60f74028951901420b940d281d504a2154c0f5406d97de2fc419c406b80d601b405b919304720144a76810f036a3f747b395a900162ed47e5406b80da01ac05b919304b2103402894ed021e00b4af080b103b2077c18882672a2a075ca0f83f50a1a2d745af95130af9077e0cf816503bd0c4602894ed081a00b4188952101121b8436f90ad0f1e0fd428b8fab0eae3e8a188d19304720144a76840d06223d8c7b88f6b212a3da2188c02d2b52507c0058773176a2054373959d1f7907668c9825104b2043c01b80512a3210342e484fb0fda471490a912308b62002058d19304b20144a76810f07c60b4c16c82df014215f42bf86b703aa483486a80d280db02dc08c806d016206d69509636816301b405b8119254258c4a8a80b702324a8420681d9033e06d43f681df03ce04ec0b484bf016107660368267016e0464950840d00d60144a8c802d01021d340eb83f507e6143421585a9283e2054a8e8f6b08fa104c3cb87130e0e444427793cf03b215f20ebd0ad0f2216a4a84951d04ea3f0c19a963480db01b405b8119254200b40288fbf03ae39048d18e711d062ed41fa800b0ee656a437382390112481c0b1814b0026162a0ebc0b702324a840168fbf02ba2ec2036c0b7023200b4036819f0fda158c0da81e703be12fc09d80890dc21b7c856878f07e6104ca8485bf2b7906d6028819f0142546416b82cf05a615fc903864300260c42036c0b7023201b4950802d036a507c71d41b58ee61b9c044951b1c9d01b687880b703ae01b42b18fe480db075c87880b702324a8403580512a32103401680810e9a20a404486e1215a0fd4286951709de01b405081e705ae06d2036c0b721e20464950802d1052022437090ad07ea545c27783f3085614343cc81d900d91e6605b84ef023201ac02895190af2197441b809f0f3120de27781d5093920a60ae81451db506d60da857c902b3afc7528b351d891d362e483e30e99075e01681d68fdb046427d91ce80db126c32e85750b9202dc08c806b00a2546404f805100da0b820ecc5c90232103402883dd05ae0b740508581034a07640ea90c1093a11b422785e321c11f9e314846c8f330144174806d84b209440368633225e46ac236474d89f607a490a817f08b64c9a2c5ce7d149e38721e0c3e309ea07a20dac579059e077c0f3849702fd02de05b92a3016e095401c92a1078206d415382a5212e00b42c5874d0f3229f49bd850d0f1e0bbc36f810d224a2cba3cccbd517ae04323a6cbef17e204323a4c66f11c502de1e081b5054a425c05b43df96b22d6c19c40b780f214d405b43c18e9209541ef82670072584c0da930525420f0415382a5021a04742ee830f0436143401683f50ee61b9c892926d02ae2c6a3a4c3df04ce0f040da82a7054a1d3401b8115260a096416a879904ce0204b1b86b70e9214342bd86430fce05f4677928f01a51f9e0568137239603523ccc259022a00dc02884411002141a3b1c02d0ed62c5a3a6c1b5054a01ac29a83df07820204b1b96310e9a06043a481510fca1fb4215825900de0c2c40a474dac6e58c40a8912524da1b7c286878f1d3258421efc3df04aa0a0c01c9613036a4c1495082a7054a043408e85dd005a0c3c84c821a8e4705442f4c15902ae39aa1efc40d078200b43cc802d010a445c37084cf09920f7c856887e87bf00b499193ed222e10ac26484d30b5254321e0c3df078206d413382550072584c95082a7054a2d4408643dfac660f060da82a7054a01ac1ef823904aa096403682d5059a00b478d8f230e4601441e085078afa15fc30885230bd2141cad083388e4732745a346b78c2e52fc2bd43df87be4a8443781b487bf06d498282a700d60f06016809f0fce022409d8e6d0c8604d441b4311813e04e20dac1b506220f0412a807887830c440da826700a2))))) (q (q (q (ReplayFast.packedGroup 6 0x3c6c07b80230fb6018c7b347dba14e1f6a383c70724312256ac283f28fb701ac3ed88951a1630149618ce28f8b0f2432795a50d421f143e848958fb6153c3ed95010eee1b7ca9793908aa7154c37047db8fb64de443fc06b17fd21be267911924311f6e03593790fb64de441bc06b18ad1fb62e487ec9053172490d48138f1e1e4436f876b0db2203c8a780bb28211f6e2d487db082d1fde28685788fdb196c2bd47e98dba1dd4a8041eb830e191423e81ea86ef054c18082770c9e0dda3edc78f0dbe58223e9c4d326d510f628b852b048a10f23d8c58b0a9d1e660d792ac8ecb01ac634475b808a4bca383d1f92a011ade02290f723f2426a2c5c0451769153e0358c82890314ac2cf82450a2610f69ba945080c70114122806321ed0dde3e9875b0add0cd630a83128623584c141956e84b311f40c3813f00f6020c36e86df0f0e540c3c784b90b0a505a114c02b137507663c7937a82f316a49918001082e4cb487b40b7805e054c18080be80d705e4951817900d6077c0ec8f6f02f201ac0ef81d9016e10347f69091215a1e44414840b1fb9077e0b891ac83b308a403581d9016e0fbc0ef840b1ecd08a603581d9016e0fbc0ef817921564c1411c8265081a168c2aa82291e023dac7b28511282e14ac3c788132785094e24083f08453168c7858f871f321444295825283bf1d3420590910ed214642aa817921564c14132840d1fae3f649558fcb0a56204a0ecc40b016e07647b6406b80d634dc2058179016e01ac0ef9193047208a40ef817923260964af080b707de0994206806b0622168c19a8abf157a346ca89852b0a22298a19ac06b0ec90c466918d6b1aca06d601981b483bf02dc0bc806b260a08e40ef82299a3a35742888d4d00662e6a0efc179260a08e403581df0b4608a468d8d01081a14ac2888d2104a7153ca0b87b10f2108a6206806b0451077e05b806b1a461034129417983be429c0ef805120ee077c950817900d6357c18881191a250c460bc806b19d600c405b8d71281242b43c885b5282e09462068d6c83bf09447b7817983be429c1288e3b016e09440bc840d03be46bc071840b062200c47b380350aaa023c13390fc86233e4c7238fa11d6254ac7cd41df82f24824128806b19b2077c2058d1c83bf10340358d21006202dc69185550b46346c295958883571f643ed876b0ef20fd400090f682f3102c12880b702f200d40d590a71f2639040188798835705e412881ab214e55ec71d41ad8a3a086a0d5c17904a2429c05b8f6c82f3094403586b702f23474671929d254200c428883f50ee20c34af88649081a1fdc2c5417984a201ac0bc82a5054e06ac55a8ab303be33620d5c179054e0a9435b883704a201ac028840d006206ac12a8d010fda34820d5c5a300e206aca0495f3215a099c3c88377282e2b7408641ab95762ae4086417980d6336c02886b7106e44bc20680a104a201ac0bc81ad03560c4412a8abf0fd10c46018912f0b46155403a807108c6117408e843d06220cd46878add1ac60ce4383815508665644498443d80ea01c422e846309361924a23940882f300c42aa94090a221dc4856830d0f2257c4a848649097e1c1c21e8179094110f621e8d62906f094400f8039106d1fb62d187ec906f01ac68085a3081a34843f6d165282d1ade05b806b1a69094605b86b70fda10348d780e30816094441b90910ede424c72d8fc71fca3fac7618149275120de8288e9320b6417ca958efc84a31adc3f680e3081a09448488769106e08dcad748378aaa09dc7e1953f1d6d09463f686b704a200d40289207059a023a128c6b70fda038c8d780512a3200d401980b7235a028409d81d5240e0694897825904a2520440a8be90da22d1240acb2f165a0ce23f6c40b0fda3f7440a9091215a1e443f6840d10533c8c7f585b5282d20563f680b71fd91fb6205803303b21d34af982771f7d1e6604782672be5076605b840d1fb600cc79081d91fd11ade03586b71a6d1d9611b82771a551ade20586b68e9b4dfc84846b780d607c469742539a22094c6b5423780661d92114c5a3212242b43c88d03282e34ca05bd3b5045202dc0358119046d08a620582288a0f2b1c561833886ef2af4148c0392c2508de9508d1684534ed40358d2f276a01ac69b81f180662dd20f5c70d0f6612e205bc22904ce4ed403580510816103405b930503d609546928d1d1a0234840f885a9282e172416a87950f1a02843ef878703061ada10bc51729d507c6982825104b2014401b912f0a0e0a9c10b80a0816f4ed403580b704aa07ac68b41df821a4a8205bc1eb03be0a9c152806b276a10341148267016e0c4495080392c261d3205bc1eb00d64ed405b8d1683d701ac9da840b03d5077e03593b508161034114826700a2028417281830b3a172414881f103be347405b858a83e301ac9da840d1a4a02dc1bb41df80d64ed4205840d00a202840c1822904ce0b942ce85c903be1e343c387950fbe0b8414883ad0d6e4a8401c961301ca07c411b874d958e043235bcd1b1a023484693852b099219bc35b42918522342c6af8d4d1ab63584a0f852b0cde132c3b887690fbe1e1c35bc59505a7101425c422980d64ed416992a3260a08e468b82292b51154e85683f885a7102c9da806b05a6154c94e92a104aa0a0c231846708ba10341bb858b0d6e) (ReplayFast.packedGroup 6 0x114a3393d8929b28ec4a684ab14992c6e0a68082963313448894b1582de13bc8a284a129fa576a15ec86110b60af442a4ad9a6e65142564c1310246072a55ac5b5005609e4991450782e6044428341278e1a049a551c03705ee0bf4087961e952f0ca418e82631639224e01b908c8a0f110406941cb96ee2e2c0e58507005a04c444980830dbe1e3c9bd8b909127052c0b18b3715462e12283c507158604c42f285f924ce05c408d844316ba0bdc5bb8b13170a10cc18088928a0f2bbc85a8a8116322b8a0e5cb1b0b862e2c2838b1b0396167454b802715b22c7456485bf174e2ad458e8ac9165e2c54911921b173d2b66194831d04c52ad628683f50ee61b9c55a808483972d04013813115b2044459d85c316c22b240e5941e95b30c74194825b0bee179417b85c30a462c545b0851715b225bc1808b949683170c54b4b3b85ee0bf401d95b283971dcc37381cb01092cd617b82fd007656d2597c2fb05ee00fc10f4ad9848a2b6258dc50716352c7617d82f7007a0a1c10c4b1b96f604b454a4b19a6f22b4255acab517292c46a11933d23a52a26013803115112ad61378b70954705a4a4845078a0e2dc455a85c315465442283c131235e42ec5b88b852b1e1dac2834ae780d6000a457c16723592246451889106de22ba570c24115212b661208a969377151c99141cb96e209ac5ae413182620ad40e589ba8ff71e3c3c686df20e21fea563cb91053a2bda55fc67f0d792aee1208b64956f00b493693bf010920fe17c815902a204fc5d68b1925322cea0e5c131169a2ddc1e282b503960c9c18e83e5107e15d445b85c30261072e0988b4d03960ad4193831d07ca2ddc1e2886c8397072c0988aa3956a2a361378b768a0f486458941cb839600d40988b4d16f6141c57b8051225d141e025850720e21e34a118b908a0f0be417e8506937710440018af7169a04c45bd82f905fa012c5c585bd082e1e348388507812e2b1c28341cb826226ec15a8327063a0f945a68b77078a072a4e3c26916ed26ee85a8a95064a2e2a40cc0f71031214601185c30492521241fc2f905ee200644788a106f222ea283c097030a2cda0e5cb5d056a0ca418e825b152a08fc42d41b18bee179417d82f7050200f428e822082632dc44e38b4d026206c457b41b7a0e64e420d8c00f036206dc28381cb006a200441ec041225d200683880970306200459b482785020a42400c2f905fa04e20e5c50720e2072c0d8880115462aec40648018a0e2004413804b00862a72413d07105f20bf45638096900306c40db8a8d0dfa2afa283c78d039606dc0d88507292205ac99b8be72af62caa283d3371681072e0db81b113762cda0dbc1b105f22b7c55b8b1b036e4a64abd8ab2836f2b7c56c8b1120e2072a0d8c1b703622b7c56c8ae703971e342da836683630c9c19581210362072c09e80b3030a04840bd8826839721440c285f30bca0bec17c82f705fa072c01a883f107a007402080970dd641c43c68ae10cce141c5d641cb83962cac58e8a888397061401d8b2f1546133c0a1847715ce1c643d281cb091a03c42158800965f06144068b2da0e21e343a94b1d830a2034586d0710f1a1bac570d14d00fa133c0a1847706ce123c2afc55f0e8d21460c285f30bca0be417b883f107a2ebc333850786f221420dbc327065604840d88ab50a0e2c4c01d81b68a0f061417b883d214e2d741808b7682632d344e38b7106520c9c18e832b02622b842838af7027e061458e8b2d04ce021c36e907116192cb61488b5d005649ec5bd4b1d827e0614a5b8a9495cf41c483683d695c304c45a68ae715c12c6e0c182f905fa04e455b4b11a5ea2b42570cae11622524459b4b1181660602586d2f516f52b9e4e38b4d02622b8417c82fd166e04e40c18b7b15ee00c497a86eb20e21b7c3b5878d224a0fcc20a842b09a64da45734aef85060a42570c2f915c22c4c94c8b3695d74c3c36e4ae186520c9c18e832b0a0e4d5c5c2413196e22d344e382f905fa0a149da8a9515ee2bac59b89bb170a1bf499c8ae102612bae95c934316264d745c24abb83062aea570c2f905fa05ac5759339158f060c09c4abf899e009c5778b0d266e4d4401d878f01e21dac8bc880095770be417e8139168106de0bb81b68523095414849c7938e2d3255ac329064e0c741958506949f134ca134a4586520c9c18e832b212e141a4e3cb7108222dec0bc8b90938700a488a49bb82de52424d0c36f22161e0a4aec54d0fb7425c6964765800e4f5a2a7c02d01121b9418695b68a9b05e441b937902f23c6a116c22d0f1905e60bc876500764b2485587db00d6153c2d48c890a9a321243fc06b1911153626784130f1e1e348a6822d18fe516c64394d11885089e373808682f305e43ed806b0a9e21fc03d85a92b76469a0bcc7db0eca01ac2a7895d0806153403d81790b52469c0ab822718d915365fe941f006614ac2d4851729e21dc43b484bf0d9a1dd42a69255088218ac898495d8eca00fc03584030a9e1f6c43f817904ce0874a66477dabe656dc00092bf0f95153e3ed854e843b0994a458233043907b60f6877c8fb74de43ed876500764b2435b8fda8fb74de47df8d2f02ae1fa49c847b188fa484409447658fb61ec49bc81f10ec9256e9e1938c9263573c186879526f51ec63ed89310f623902498c06b1906)) (q (ReplayFast.packedGroup 6 0x1c9438f86f302524adc1b98379191207340fd80f1047232bc038434d830e0d321a9c18725261f5c38687b3069b12e42c684f712a50cf679086531e3907e685d8f1700764b247e2808f04ce42e40fc8ed50efa3b6a0fcc33d00764b247e280cb217242ac85390bb07de3f043268fc908123f0c0c384c509ee07e44a7433d80764b242888fc486770c8c19783e8864327d41b78a2483f310240fc4303831e061c6c942f194ea0ba2166c541132d08d611a82cd132a14ec4cd42cd8a92150c53142358a9614fc2a289928463144428b8f0e83f3102c0d940cba17200ec04790ab2592429c15a90bb016607e433285270d02173406582310606199c320823511ea23e435884090816237445481b3109a12aca558fc306de226a11ac2b50cca1a041818667046a0b3417843038c22182419d88ab11ce0cf418142f18bde190417886650d021484299834d0a72229c442832111e50d36452888311d60c863c1875f270d0bc61a982650a42226429c8896846b0efc33285cd056a0ba4178833b0cce17bc19094ab10ae08d42a0889886430c8444e433b8c12185444e42f18cca1a0419e82f10cce184430488ab11ce0c0e3c1836f21860c0a178c6650d0218d417883970f060dbc36942f18bde216411a8541114d08c606583bf215600ec96486650b9a1a0485c8527214e0ad4059833b05d20d3417882310a962162178c0b30a4e0d341df82f10a96215a178c62b0cca1854333864105e10d363328681115208c444d8321a97e0c8418f908684630d24118433b81960d24855803b259219942e686812172149c85382b501660d4c19d88a90462226a19dd0a706a6032c1a490ab00764b2433286812172149c15a80b30a8a14844528897046318044d040cba15600ec96486650b9a023c85380cb05b222dc2908265116614e445a40cba15600ec96486650b9a429c11880cb06760d3419f94bf113a1acc44742318cca216c43086b310c61514290885e819742ac01d92c90cca173406588b705d208c42a588b885e313dc3604231916e199435286b112ee17bc11a85411169032e855803b259219942e686812172149c04790bb0d4e0b3c35c86b30812102c0d980cb11ea213c47e888911be16342558e071df206147ac40cb8196152c44340cb8196152c45440cb844a102485c90bb081606cc178839d0a96237442688f90bfa20143f9861b0bfe208c06588ce83f307e447d88c9083a23dc11888650a8a14fc47488f10a0a14ca118c8c9083a23dc0fc854b11f507e646490a70076023c96490bb03f2219416d88f7046223c41f7853911d108c61b08231080209820fcd4ab113e0fbc474854703f223dc16e842108ce22ec4708825038e1444787425b865a0c7c12d508d808641ae01394d487af0f5c99b5067a5ea4cf420a5059888253ea810c02123e24ef23b6c76d26a9141e09f8506a03b0004a7c4259899200b412c45078fde1b74a14424d88ea4f5caa741058a0e11040b984ef020a093422792eca037491483594189387057c4e143f7aa0247e41fb4fa98ed653927d2c05f2b861b5a7c9c0831ac6469a7c5d42104513e0621994ee887f10fc958410d80ee01d402a810c945714442a949dd96360534a20498f931e4fa21a9c353297d0d961cf836487170e2c1be89dc93c70dc41c2838113c50aa616a8a2b055228ba7add4c5267a4a127a8d285267a505a736c249048231b2735c1871cd936be27d8e6a966f4ff46d742d58cd60b520c5c26b166d05e60de8178814b062c0524f39899e3d6a1e9c39707a53cde2709384907f02b4965460782ae20fa0d8d0b503610c1630383048cab0e8432a4f3582e652a25eac1cb17a93bce01192d29db313ac8f74ec78086482a762d0cd2721018e01280629d4702b40b5818302653a7603e87429d3301dc5eb9249041a033a736c645099204f407b92909cd70f849194e119d8e01ac6cb4daf94ee3f126b1c6dd0dc21dd485693bd0a720fd26a4d0b515cd0f5e3c783d70f19349e2a094509a4b105c99492709a4705c48f64d218aaa1d1483e4d1f879e3f2268ac55527a933be2d5829d214933662e09538995f0ba402a8053216d32762e5800e97fb463c3774bf182a21f92129c5110aaa44343b5874704a657c25f7d4f900024df25f4c64d0ca63f225f3c0310da12f5e00991e2976309cc9fd4a7b82c608a253cc1a302fd28c6a6c8ffa8d3b525483386998b3e14ac2aa85968d170eac1db81e68d0b0aa4515868385521a0a16ac68514560aa416a46858d161a443428a308d071a6453d42a98d3a1a3c15442d58d161a0c51642a98d2e29e20cdc119080213e403b819b06460d842398471084e0aa4206844e855313e4200811900ee108c16a822f17620aa22a9c02d0aa602225e1c02d23fe0fe25d6c5110a2e348a0cdc119080201dc27c842305aa08bc5d88bad03360aa25d8c3ab076e518a5d7d49701312eb616a938a974f055496343bb899619bc42383bb11c52e960b6849c973f1b9c9a94b9b8cb6495a5cac65b22c52dd64bf81730a0e5304a544b6182c24ea25afc3c903a502d601180b496b70a7416343d78e1a41c41eb4b59a0e242124d2c5550b4a26925a8c5a5262d2d260d193ae968f4bd408c95c686cf133c2de83670f1e453488690fa968b16c420c4b418042022259dc18525e90c161a080bd06092cde13a8fac963b) (q (ReplayFast.packedGroup 6 0x2a02148c06900da01ac3c140b1881601b65c880690bee17cc2f28327063a02c434485cb0b9a17b433d90dd00da0a44a41851f107a1a6c28889c9139a272c2c9868f13520b5c4dc406d8d1201a42e58b8b17221674288806d0c9215bc3e58775129e52545bd406d80d21a2418885cb0bca17dc28f85111722173434d82db05ba0c7486e83270be619ec194806d2bd6214a036c69f00da22aa34dc77d178d0c4603482db016200e418840b18d362dfc03485cb01621f3c41ec00f15bd1f3e5c885550b3a42cc03485cb0162003c54046898d362dfa058c69b0bda01a42fb85e506520c743c190dd0f9e07cc29182610d120a1428b80b08d130ca418e87cf03e6098401985e50f06437419385f30cf617b45c880690b9e145c4c280b12be6108416e87d717e6198412286888f9f01a441e87cf110b429c5b5483d8b9642d45b347d7953e172c55347cf972201a42ce85552166429c5484783972201a42e685c9153e57645ea469b972204c40e5869b0f062cd454495f28f071674034869b03962b249c08a808d371a6c5c881cb0aaa157409880690246237a34dc0691722209c0e585112b9e1f2c3e78775215a253ca4a909116c91a5e4d78b7680d3251420580688d1325e44c886890d2e1a6c53042ef8042497a158c1870cde132c4aa406d8fae1e0a034cb7106520c9c15889450be6179418e832b0bda2b1c03482ef00da171c33d90dd11122fd2177c5ed158e0ca419382b1110a2dea034c59d00d217b444582ef158e0ca419382b10aba2e444688035110a20f4ab78aba910b14ac44248d1ab6e1f2c3ea878916b21b9c34c8001010a2b42177c5ed111601a4194832705622bec5638b070a5625944d5824115e60bbc286857316021a6495e87d8911717b40348329064e0ac44a285f30bca0c74468888b16022a142e382490cf64374585893f12d225ac4b384210d1a2582445c06906520c9c158888b049224fc42a488b91a217b41948327056225142f985e5063a2aa4553829d0b8e19ec86e8aab111325ac210888111121a3444548d18b3a234446b89711552144454085550ad21f2c3ea90710dce4214000808492e30924021893b15c62b1c85148d7960e2a142888aaf228641a483e48d18aba01a41948327056217dc2f288d70a3a234246bc59d11ae25c44b9851316da503449d49738aba17942fb851f11ae2b1c4b14971960e2a14579848115f524fe5638b7080d325142f68329064e0ac42f2893f0b8e18cc0348b71158e25ae4ea89a713ae15cc29d89d280d30c74194825d04c600e4034912e927f251418e832904c6100418e832904ba0c9c158893f16e208445638866927f167411c893f17462e843be8b96927f25ac49f95b70efa1f5457d873d283925ae1948327063a0cac03685111181253e3be8afa927f2c0449f8bc085df00e4177489385ee0bf4449494596fe072c2ae85d2927f012c49dc29d175d24de17c82f712da0de44b9493385f20bdc4b882f905ee0dcc1c1896a92231574475483d907a2eba487c13116fd23f6288885e91f700e4ab748eb83962dfa474c28d19a90abe4cb898d13321a3415748e18276524246fc5f70bca147487e803100662acc55e8255165d235e1248ae091a300f417748ad913e0dbc45648bb8dca2274186842b22ce15ba45cc3a301b61d02455ca210d2e295a454c043282522962e5857e913b00b487f83f8913334c47d9826b1ed1220e68c90bc87570eb41d5886290cb2ec485e4637806a024a30ec03922fe01d2309c6131c5d081e31b84ab074e187200ec2070039218e02880a08d2b3eb48d08fc48d0f1a54343893e819303240bd4859898a13047944857898a130478d48538a622612427c535130921167df8161029e3872402c805109e214c2538844909f12a425588d6908f344c2a68d08904b3a7c7df41038966040a402c8e311a212cc42347f38c46189435e4541947615044c047d78d1a1a5453747bf8a8223ba3dcc06b001d1ece3d78a41147a14fc51f47af8f7e230a3c1ca6d14d61a1c52b42cd846a267453382cd14c91d7e1d48368854b0a943af8933096624ea3afc4ab095224da152c911121e129c48a405980b20a94050420b8416185a365c0270402488c36580828da700f404646cb8dc21b6436e9071286d1b0620b932d27591ae696c82568d6301dc5eb917b1d311a9e5cf87ae8c8319348a946358a2e0914880461ba03a3d42300c66f1f9117fe0c7934c8bfb012c9bb458da0e64a122afc02d249a4a122a4d39129ae49b22a2c541082d150e022946729c114cea8394c48a43009c36591428a0b4ba42bf441d830a2c3404b43e9831e4baa1cec769215a41c43ba8791072f4bd49d684a908290d4e2828522867b196c9b491cb09410b3e11782b083f305245f341cd89ea04a632d849e8197102c85c90bb007642ac96480cb03f20cf4094864f0ca607341678409036601fc7f08dd1030e11f41a98c85101a21342af86ea86a707e406581290ca642ac32782cf1fce0d362009444859f17347f341cd83f2032c0948653215642e475e412980764b2485590b9011a04ec06581f92176023c19e90a70c92099c204840b03663b047e88fe31eda3fb47f48dd50ca211dc26281871fde173409493f50dde1ed425c866b09ee1afc1678944825317341a98005001a061c5c68b8b052a0d343d987b90e1a) (ReplayFast.packedGroup 6 0xcc607684f90802046403b8633064f11cc213943e84af13e4196832706620cbc12b8761287e178c21396248ec311ac88384708e9f0ea41d994628e7f18a4565469f8072097217cc5ad1dcd08be11782f8828b05740a28eb6846b10ac11a42178482085a34dc66f03db14ac0f695008d2f09ac991468f86460c7c0dc436186be0d84238468d804e2a3a344c76f21261dc418681610ca612442b3c4050acd07f601381fc8d0b096c683467f847e009418a467b814e11dc21992190ed21dbc836866921264eaa333c4cb276519861d681b88cab28644df83711419183e04b933d266d181e85687910ee61b6c3b4907120f117e6219848d0f5242b49078b428bef45349b2848e8be70a1404945ed88ea3a722f2c001268915de013856f808a349c03045258c9a339c320451f898211d43c944e384e641f43e587d520e21b9c8428001289d137e0b694f3107e06e224ac0ad25d1119e136823f0435108602180272991104e3ba8acc87bf2cb497a43d1931250621dbc249290d049ea0c819508fa029c09386ea874f09bc78b43a1849221521aec7630f1d0cf626f833c86af4f1c9ec43438b560924a4c432b804e477c9f44329a2e2104a18ed10d2a750c5602193e90dd2421210dc5a5293103268bf821b01924192188d0ef2a010c16266942685fb194c8fe42fb86ba437217cc3b72ad10bde182873f06290b5e304857722ae1472166c49509fd040e25983a7020652e43d08806825f183c1ab40ef825e443a074c0ef01d10a4686c857e84f3192445242618c9247f211ac50d113902ae11a80ab11d508d613c823509f20984561840b081217e4195844f16f617cc193867f17120c9c19588050a9223840dd426196e202ac0fb80690bee17941948327063a0cac17b80cb214e148c1308131110a2054a128fc4846b02ac5b880690bee17941948327063a0cac148823515720f7c85382850a4615f211ac2910816102413c802701562dc42fb85e51586429c291823517da2214580824528d10a4613c8b4d16f6181c2a4427983ee2a5211ac06902630a142be40ab83ee2dc40988279214e02ac5488a9d283e1da43ba840b150a525455440ab83ee2dc4098827901962a24853851107ea1dc43668329063a09842fb85e50aba149403482f70a620a44166823508b6119c16b86b70b3e57cc5b280ab13ed0b5e17b8b3116da09144b7898b017a2402148c0690522260a13cca4516e106c62aa878a82632dfc5b88131024606c4561426380864c2a0d8c5f70bca15745b881310362149459a82f716ba2ddc58985190602225a0fbc1f711d62dc4035855d001e2b0c1318b71276a520c1338278852301a42f2831d288a437213ccb7b0efa2e2a0fbc40100d217b42fb85e504f2148c18e81f700d25112131c29103962dfc1318069055d0a46131806905220abe20084e28523243c5b8812315862dc44138035166a45142f285f9088617dc2ae852516262e145ae84330a322332131c26305222dc41578ac3024623aa157c5f316e217949da8035228a199c2fb82790a4a2f5459a82f7055e3efc5918b6717960c0428c865313f50abe5b893b517aa17cc2f28035228a199c2fb82790a4a01a417c82f70a222ddc2da8a14852301a4b13826284f32dc4577825511f5098e5bd8b4d17120cac5b8806b064e06e4098826316fe01a417c82fd2c5204e457191ad019605ea131cb7100d62bdc17b82fd00964a1437586df04c600dc08a80cf02764e42131c13100d24ee48928b2b2c522c8a0fbd0dd0f6506b622d84590d8502c633781ea80db0b543428a3480d301a40588a8d00d902c605881f7035a01b4034827116ed01b60368b70835b01b4034826706520c745b58adf035a520c13141f7816201a4133806d16ba2b0ca418a96816301b403489c716e101b603685cb171602c40348ac304f62dda0d6c5f70bca0bdc0d640b180d2099ca4190a7016207dc5b68a910d6e2d920fbc06d00d2099c85380b10a22172c2f285f70a3e0ca418e948304c2173486e83270be619ec2f682f7130a108413c824503ee2aac4fe89f30d1a27e213cc069016209dc0368267214e14442e585e50bee147c194831d290609842e690dd064e17cc33d85ed056a0be417b899712ea25bc4c98999131a0d0c15786550742164c346874f12c61d8416b83d112f502c603685cb0bca17dc853851f00d2099c194831d290609842e690dd064e17cc33d85ed154e22145f98245130a145c4cb842113321a344c6406d922201b403480b116fe17942fb851f17aa099c2f985f9026226cc2888b350886199c13c827716ed09e65b18b0f16d2194c2198a50816301b45ae806917aa09e4561406d92222f5403482670bee179417d82f716fe1474110801f29f101a614881cb00d202c47df406980d20a4403685cb171501b618883290bee14c42b78069052201b40358b9117aa0a0c20189c08adf01a414881cb00da01ac3eb8b910bee0ca418e8531062219842e5856f04c22dac122852b1266257c4cf82dd126d198614888ea8adf17cc2f285cb0b9a1982188c291039601a45db85cb17810a46036840b0aba01b4034829105a217b40358b910bee17cc2f283270a3a100c206867f0a22290c51e859313a50a462ae806900da01ac5c8859d0be6179417c82f70162173c1488311026226cc1f186670d2d0c462aa90972166)))) (q (q (ReplayFast.packedGroup 6 0x25a64b4895f1e3125c6012869e92d71c0407e456f8f1a1e443ba86d90add25a64b5802712d225c4b0e897492f314e4a284975a9f234424b8c96b1e3204b42d4897512e125de3b48773215a1dd436d87910ac125d62ce8d130b7e541c7af841512e712fc10449719a26547c5dd496f890e0fca4b5c96b12d2429c4b7460da9c21304306496f8b523c424b5c12d1e3125a678a8b1d1e31218612f886092cf13b4104496588f610da4b1c3c7059525861d3932292bf507c8df92728d8b058c8d246058b52532a1ddc4771d350cde2a68f1883b31b7c0ec42f582ca1812179c2f305ea1b12104c65b037352c413395be81d705dc9ae80e5815a00ec19b8133107e06e434780e501d6496410480ce818f12940c783ba8187031c00280c292bb05ac8d6494f8b6246bc78084c9282e1e5c38f955f1ec5251699e83e8927f4cac3e949019202105a49bd57911c924ce28893f08a8b15149de424384861c8248ec249048a3de23e7c1590f9d10ee314843a92231304833490f882a240699683fe91f7009c69245e5882e1794ae448eb8b6e167c80748e9989e32dc63183d7184523860a981411c3d10862109484908f211c6af81791a99237eb058d1c91af0a74468c02d24b9233697b90af2a791f9e31187e68d13486421986888da300c43688eec915709c4790489faa2a34da44acff90a564022445c02d255122266318cb7197a41bc61e48859f620a746e74883912625f2393c1bd0e4d1a4603d91a6871701ac63f4385870a0e2a341c6910d0521d601683f48c1300ecaa043598c120d62368c1490da12196013943a8f6301fc3d848558062225203cc03300f11a0e2ce868290a7008ca7a483d837a2572413c02522b520560ad953482132a8c084420384d2080a403c1951d3520162b9821107dd1f5e1d490d68f9f063c93c47b384e23f223d4c5b126451e8683887752c0d1e2e025855e8f07008488f47618c320c4a3a7c18507bd1086013842107ea16f429e8ad88e830804810853d24d91cfe016807b1f251aee11c80f100e11ac621993f28d5f092418a46898a221a2233dc147006219ea28ec6110a391a7e122898e87db00dc045c16b01150d3e06e834f21a618b2191c32307d908a60ae82288d2b135432ad38901f5191e8568791082918ce945915c8c1b17dc3c745f1aa0233822f1c4c11f85164e2df8fba8b1b10cc9db8b428ac315dc20b4453892e4ba221dc62308d10f969af924518910e6e2d2827312760a740008ff686bf1634892422f86be08ba160c3bf0b3a0b0415e436181b60e6c3a043598d660bea19fc33f28d50cc627d90c4864f00dc35841db83b6455216cc35905b20f9216fd40b010d0a4e8819104851b286c5258373141d095e015827501090886a5284b8841b05b486441a18b8e15f20cdc65b0b922472077c3c502ae427a039c19b023213e4200873f00ee03bc854842300d2095c8da807300724f340f382df041a06844328d34841b0464200807709f203bc854842303ce0b7c12b85c707cd06a6291858083430464200807709f203bc854842303ce0b7c39f806904ae46d4039803903364f341f7828d10ea145c7b6419b823213e4200873f00ee03bc854842300d2095c8da807300724f340f382df0aba0c9c27c811901de1004211807703ce0b7c85480690e7e095c8da8073279a00e42ae83ef11d103be27c8401084601a408c80770e7e0834235836108e21d84215860d0d5e1aec2e395cd03d204ec0d4819b034209741968055279a0c9c0778a2b06610686106819b0802046403b84f906c2108c23887612b9a06a413286af08d61834884818300d2158439f803901e61d3c0d086470526142c2fd84390876108c2ce830f0f160882149c40109f20464211806900ee08341b084710ec257340d4873f01e61d3c0cd86bb03d204ec2e386af08d610ac28682130422520c14989af0aa60cc60cd8d2d0efa352a149c695166e09c4694419b8802046403b84f9041a0d8421184710ec257340d482650b8e1aec357846b0c1a01a42b0873f1f8a066c077850b0e9e0fbc1088213135e2cdc3d441a986661a7c9dd419b89f21004211811900ee08343b082652b9a171c23886bb0d5e11ac306910906c201a439f819b1f8a03bc3a781a90c8e17ec21d830f0526227c50e836f14210a4e14989df06e62792149c3790706282c5018a0513a228042c984a720bd03be0f4807701e646d485f93cd052603bc4da420d81da08342f1943e864f2194441420d81da13e420084230662171cae683270d5e1aec204820d0102113c2fa851d051e2cdc3c1802d1f8a020408c81e9027603b4222844f0be2291c1478b37135e022409786dd21da1dd402083fd1fa1083627c840108460cc42e380ed2b9a0c9c22986af0d7610248658655023207a409d807717ae1e84145820d051e00f406a81670c651ea613387a1a90634d232ac119080201dc5eb840b0f4200dca7f80d5217606eca558213041a1d3c3c186950a2219523d0c11909f207a4200842300d201dc39f87a10342059c079828f27f20fbc3c147a1830613e420084230b3a05fca41878b84ce1e2c3d0877d1d851e8670d8edf0f421e4e28891d68f171e2c3d087931f991e862aa8fd28f272ef48b4478b8f161df43858e5a8f171df47f247838a2226fa319cfe31d822f9c72c4327880213e40768119064d) (q (ReplayFast.packedGroup 6 0xd9c2088103000a2b9c6f18b0315fe122411b805b0b864cdc3cb871f0f2a1cec267803b0166024c7e2826702b60f14a3b945f058e074c06d823b048e22e44d0448988222b9c0b8810f0c6e099c24480df064e10ac22c81e9077e372428fd3d90b861e3c3ca878d2b921dac39d877500020fc491b82ca89131044573851f07de272c6dd89ad0ea61bdc41a878f091226c228fd56d006653e46f14367820600141b381df046e4cdc3c7914d221a1daca0f90a7099e271c7b185b5084314442b34367800a040c0ef8237266e0f5c3c69071046e285c11b804b26ee104457389d106ce3f1a06fc10f28ea53a2002c10303be4ed441b93370f1e1c343b5941f0842104428f8d4924d204ec0b585d90f1a45342948775099e02cc3078a0d08ee267450087a7091e18e428683f5000200149bb890107fa517458480de8c1f49a409d84111a924cdc3c7876b0e1a133c0598a0d14024a4c28691748bb3480c576451f83be4ed441b93370f1a1e3c3b5941f084214a43ba84cf0bb24ddc92a8001009a4b941f9850f1ec210ac0ef93b5106e4cdc3ca873b022a182428f9483260a3d8c1338c8c8a3f188499b878f15e2147c4cf8d908bb34ed40ef8837266e1e3c3b5941f1edd147e99b87970e3e133c6de815b2abe045428f89ab1b2114a69da84110b52170c2948d491bc914a69da8f6088434cdc3c6877501660f5ca4a8f6f141649a2198c16b24d1040e0818331064a3212198c1030a5232dc0c6d37920b5040e08182b5066208dc29484cf266e1e3c3c69507229a44343b58775084216d428894f90ace0fc40009377121e0ff4296818d07170e2c60b418da66e1e34838860f26fa3d6c0c4818d0cea0a8c39a879e884308dc99b95071911040e19882370a52104420180030842133c99b88bf0f1e1e34a83914d221a1dac3ba8a0f0b6a1444a7c88c50ace0fc400085d90d6a0ff460c86810d56232430781031195283e11b8421266e541c2088003141d0cc6294841108060cc42108d2307de2724b1e88c0884310840968b1d0b6a4032210c4110006307c2108cb6866305c4294841108060cc469183ef139220bc7e288c1029e145c7588c772696541ca708fa0866314a42088003066228d40968b1d0b6a378a51ac41114310cc6294804b26ee0cc40968b1d0b6a4052198cc7d02e2104420193d90b861e3c360876b088a322428883f108560444069846b066211ba294c03b0a524b2450dcc85163a3eca294d0bb046e4cdc3c7876b283e541c50d40df8a52037a515c55720fd286e85a8c689433000c60b4a17a5ea060c75a93c926b6393250ac0031af9037e06f907e942328442de8fb29423105c3c6907116764bd47518ebc88433ecc2108c84941f133c61190672792060c474935b187927464e88e0a941b49a46be816b1b25282e72d816b1d85281601395048acf194c2b389c094034534934813b08ee123c324912893fb32149e48c2e93f733fca798cea93eb27d46b8485586022152492c31302a624924fcd33d167527de1f589d7142d27d62a6800293e700cc54749df8b6208fca4d49d7934e3eec1e48fac92bb196c14285c90afd0b661d582d8887f197421f43519d6615346c8430b86a20c2a20ec04b083a4f24752895d1c7527560b580ad25d220e24e9c5191371274626793c920ce0f5c749818326b63bf24e3c4cf2792419c1eb8183138d1aee1e2949b0d76074a4e6cae71ba9272e5738dc4939314441f784031181271e723935b1d612706329914a87f7187c31083fa8bff03dc2ff4785878a1e124dfcc230a9a3302210c0270b7a10824dcd33700660e4a4dac4110a9a3f924d5c42b0c1126a67ce8f7712ea37024d3c3c51a3d268638080fe933f41fc2ac899d80fe4c824cdc0f10c1126666398e4301ee50424cac13b01a108de11b8f189327170ca884973828e3a6a11bd581046d25a679c8f5492c325841339511156e16743fb49618ec61e3c20b84150b3a12fca584237846e25a4208899712c225cc6318ae7001d25ee3bb876b10e925ce4bd806b132604ec4b98995133216a479d815d1c6d266601684112b9210ac94f840e932b25ec035899312e604ec1418255132a16a42df92411ebd265601c9231003649fa4c9c73f0d2216a46da4973861217f4a8f49619e2a00b42e18960846f25cc4c9823712d2340c4cf8c551e0a3894035815d133125ce4c98237133600b44cf8f031e1e38941d393232446445c2ce899512e63c2a0ebd47903ad266e682956d1a01264e4cd899312d2265c4ce899fa83e1dcc373825703e23cea4cecc551e0a01ac6d2873f02960bb474d499b932625a44cb899b03e2145ca8f926c933731547828f0b00d6058c4ccc73f1b49265e11b8d02932b3c0c2e28f12932708dc6818f1524a23c024c8d3a507e1032612a80c8931f03cc8ec4237906e25a48538c57006a4ed404782671e423c8c11b8f00931716c44c5498993124882116c22d299d1bde2de86f6931b196c7dd498b853a4df2246c4330919260621581150c1120de41b89808def144437b93d8930b17dc3754911832a2442404d1e5101126066d38f231e323c544bac7f5267a508a41bc969106e25d24bec1610a3d085e019821692f725a462b497592d2104462b8f151a9255b478041f58b3a04b205ac0250f1e1e343c8876b0db20fd41f9806103ea02d2093c147024d) (ReplayFast.packedGroup 6 0x4de46c647858e6a4ed41ff800516761bb483886d90ef21e34a4a8561187d1c4626486450e22106a39ac3ff0456001420886ab1cca122436ac0310d751aae85a86aa8d772cec37586ed20e21dac3bc878d264a0fd2355c22b1ec218fe0f88fb88c3f36ec0f88de48aef38f40f88e668a0731ac0f88c9487ff02a411b8175235e104420183ff0c3e15dc281461f84563eb41ff8411015246bc20181750aef051c41743ff845602a400283fe8a07046c7e244898006378a1ffce4d0236396206ec24901b908ae1ff85bd082e1e348388489046e08ac98f857707fe16f4244823704564c7c28145778aba08dc15a800508222cec50a422b87fe55ec11583ff0b7a105c3c690710f1e44342ae8489046e0ad400284110aee140c00284111676187c20882710aba2b9cadb8d8c8c3f35246c0457798522cec0018c1084570ffcabd848907fe16f420b878d20e208dc15a80050d562cec11540c987de0ad4201825f01910ffe58e83ff0aee42d4760457787fe1cd401a8489046e187c3c28051235a04ec35d863f099210342bb463f8b8651943ca87970e761c7c31f46bbaada3aa231fc6bb1d49187e970956d1d6515deab68eae87ff0ad405484110aee0ffc30f863f216a000a31fcdd501520a1c2e182b5082200c454786398a1a48f230fc61f07da55b47b7894f2b0d187eab68db887ff15dc002861f08220ffc617461f800a159a2bbc4890aee08da306c1470bb1122605491af0c1a2c74244460faada2c7463b460d882202a48d7840302ea0ad4934825f225602a40ba9269235e0fb20fac1f51f66214464245839c764cd4617455b899e08da06ec241185902a605490a701ba160a1abc61f0259037605480dd046e001420893372792541c1ab83ff000a27f21abc00507ae3852054c0dd046e00142ad80a906ae183c01894f90c1a16a430f8cb9276a01ac700461f808a49ac07b86d528261dd44bc460f9c8607c4745460d8ab603740028a8f025a145c1168c728b070374002817b235a286a054c55b01ba08dc025937701523bd40028b3b030a1bac37683df0ed61b64193941f276a2662054c0a91eee3ab42bbc9f927b1156e06e8237000a4cdc9e4878f2a0e1daca0f8c2d045b00d40bd808c81bb08b406e851faaf607d2116c0dd2af608b4281c0051c290ffe6a48d7c845b03741168638873f55ec00295591c7508ae2ae8411000655646bd40dd84563f8c85a80dc8457037485380dd082242d4001822b1da2367c4ba8efc8457147c0fcc0051cb1037606e81f912be3da20fac0051ca903760fc80dd03ea25dc90c41f5800a385400281f51c8e25c46c5840d0a863a3a0fac005050a499c09d822b03ea0e7c4af8d7a873f103472b41f5850a07d423b860c8457009c3039379283e392206ec1f901ba009c115921908661da43b995c905e71dd436d85768457001458e8e1681bb009c022807f0c1e486421980a702921c2c8dc87690ede1dccae490f920da1dd417986690db6140c54d83ff07fa3bcc31f839f0c3e160c11580dd01f21d2c2ad46b5963a3992307c005163a257c71e41f986ae07e464293b500d60c9c70045d980962622294ce89276a30e20fcc3570a5200c490c84330ed242b4ae490710f221054a7084bf099a07e42ec840d0c1e4ed408c8d9f1dfe583c8e7460f8ed2304c3d08c508bb331349da8ef683f319ec0fc83e31f9114a61ab80050a5230a49da8e208a530014294840d0c1e4ed46c5804b26ee3a4a294c0050c1e4ed40358d8b12223a3a1abc00506ae14a420686b50bb2385c6ca8031243210cc3b495c90f423b4a35acf770152377a2ecc5e3000a3932294c357000a14a47668e170bb23b3a294cfb30a52178e33d8fac8a5300147318e3d2ac253821abc529081a00142f186ab06ae1e7a355d56d1c25178e35a8567252e19ec2f14567aada38ea294c6ab0ace14a43c2d56d1b2114a6294867b2ada36f2294c0050a511aae35587848f3f55b4756478592ea3b0a39ad56d18811aae35586b5aada3da2355c9750d5619ec7e346ab92ea18e60028e5a8c1f001461745d9a78e53822b3d56d1b8114a6ab68d7a8a3f19ec7e24005a1560012247c5b12b91122615a8411143225d464543edaada31a2081c167248d037e01d92c881932304499885c800b1044081800501922b9c6e880c9000a037c853804b26ee0c9c2da95951f390c9e025937720b5037e064800501be08dc5088fe281bf040c00280c906ce05c40878637064e099c06f842b08b207840f48183077e0f7c28f900c86cf02a47b440c9800a040c20880c906ce35246e843679ed24ed4ab68fb28193040c0ef8237276a0014025937701520324934816b201e4f643c6907116763af2064c095135102a602593772ada403a002c10308220014573836701521224691828123da08dc1f684cf266e03243c7850d229a44346ea85b5091d12262088ae7135a122411b84cf266e26e43c78f631396453488685b50acd12262088ae702e212242da95951b71122608a841115ce371458289f3110616fc0f484fb1c1902a61b38411020600145738489046e133c99b878f229a443405485b50a22123e2b38dca8153040c0028367091208dc99b87970e3e1e343ba878f0e1a4534267841115ce378c57f8b030a5204ec0b58d9f1f8a11dc4ce87a72abe1e14054848f0c72382c51592548a53))) (q (ReplayFast.packedGroup 6 0x358c99143518316078e015924e819310442fe937b26f24ddc3c780010dbe020c0f18237224a4d4c09f81f101920d5c2a68351182a0bb46bd40c9a6f61e3c36f93770002078c11b93530b524c8c002889903e24dec3c79377000216a499182670ed617f406441e3a6f61e3c36f93770002020c3c6877524aa16a499193790bfa07c422a81e306ae058c15a86210ed616a403d909707e60fd42128431090e120c28781252676156413e83ed8e5a1e020f1c5a926ee00040f8845507da078c7bb43eda6f20fb420893790b524ddc0009323024a4dec3c7876b07ea143c28a878d0eea49541f98425000a11540de86210dbe020c03d81191132488c2438483267615642ed870901f6207441184fb0bad11569bd878f0dbe020c3b584ef02765162064c41126c20fd431c80c8887f029c0a380c481bb131c06e441d814e18321ffc3ff16ea58c21ffc13b008a00b44098145082a067c25f81e101e23e921efc01325d10d9e6e1806b18e90d5e6e0806b18e507e6838907a83c7488c71e9357046e00b4348812d2b920534635842b29fe3a9a09ac4ef117d037627788dc8193000c6e240a982c65882002c0a90192001401e8281293a07e2002c0c90822078c8d680dd026a0d9c0029267137d00161b381e301ba08dc8d6800506ae4de4a83879f298a1034748436783c6037420880a9235a100c11b8135000a012c9bb8f5b06ce330465f843f18f230fc4928c9e86cf012c9bb8357064f009c34f8e4883c702a40b781f8826b00148d685b52af60c94aca8c2c81bb03240548b1503f1032605481f928f6032405481f902de001406e9269026a038c11b857706ae140a09ac0a903f205bc06e92690192078c30f40dd8822078c0648489000a55ec1ff40c9815207e4a3d80a903f205bc36980a903f205bc20880c9026a08dc12f80dd172a175a06ec4110806170c05481f902de001449689870482092406e815318d904d6054841101c604d420740c9882203220f1c0a903f205bc025832724d20d9c9bb863e826b05bc5cd84e122363cdc0d18659026a0ed43af84bd08aa078a1b3c0a903f205bc193926925c255b47b74327864e3edc19392e11fd90c9e05481f902de0f7c0c181350ff216d4360844500960c9c8d782371eb600141b3957b1cad0d9e26d84bc864f02a40fc816f0da60c9c307836712e2324a193c0a903f205bc1ef8183063b04cc0fac01325cd02a619390a70152107418e8327082207d428f82872905147e0018e0083eb0c7402581f526ee403a0fad2e11fc902a620e80a9063a0c9c00281f5084208dc85a8e8906ae32da210c16723d9107618e851e83eb07d418ec31d083a0c9c0028411015204846a48421046e4cdc9e4878d0eea14a45068d8a8a530014a4a8e5924d204845054421815222bc20e439fa432396218ec31d046e1d4c3c7914d221a4f24210839e863b107405481670c6e099c00287530b6a1444abd878f063a393a20ec327214e10742948327216a283a20ec529064e0014054816724d2160c90c841d12ee324a2c1c6b5187910862da84cf084114a6002957b064a30ba20ec85119110e7e0028e4e864f0c9c1cf8529083a01ac6e8441d8a5210741cf832703f2160c07189b48b07257c60f4529883a0e7c29481f1201d14a6ab6841d9ed20e7e2948711083a0c9c0fc800501c6059c93383ef135a0e7c41a86ab1b15159e0f081e903460f8c7044529883a0c9c0fc80050ace08dc99b878f0ed6160c03585288acf038c0b38d7b24ce00c42198dc52b92168c6e3441d864e10740fc856701c61c4611b9561266d159e20e956d0c3d10760fc8005083a22bc11b93370f1e1dac90c85671c79160e90c8d7a883b07e4002841d01c608dc99b8529a792541c616441d9b762c7460a43678c1e3dea193c0050b0608dc20e874f064e0d9c9da87110a5207c41ab8cb88e9f4cdc3c7876b00964ddca0f93370f1e1dac00292191c9114a6745858b0a511c4602593771f391b5674993b5187d10762c18237000a16d4192841d2b2a55ec721441d93a655ec002841d1859160e02581f9000a059c2c1926726ee0fbc1cf83271d2644f441a86ab82c23f122c1c583163a4de47dc463f8c7e3df22c1c04b03f2160c45793771929160e0fc92e1115e322a115c43312f907e60fc90a7045507e62c181f90b6a0014abd95951c25160e115858303f202a40028ec1023608dc022835726ee388a115c22b03f23ad22c1c5830d564ed40fc8ec08d5707e46214583845607e43558ed083f307e436a874f0e22429c02d80050b6a4c7c2c1474f8e221d3c36a81f9000a1e14035957b1af91e160de8411182e15346454711845607e43a7855d08221c423a7c6d50e9e07e239ac55d08222722388c0031b911b5636a957b03f11b56054823702ea46bc0fc822b000a1b5402593770ea61e4436c8c3f24e639248f68e668dab02a40fc855d0456001420883ff000a46bc0ba91ed185e4fbc36b878f2822105ca6780f10b720f0474b43ff800635fa0fcc3ff0e6a1b540fc806b1baa2cec3768779292a3fb20fcc3ff0daa07e41ab8c8883f307e436ac7850e6a4ed41ff81bd0152104436a854d06ae322a36ac357276a0a1436a8411080630942d4852b03e21c4460a8c21007a08744ae84db184e134c51c47858e6a4ed41ff81bd000a10443c2879f0f43153472d479f9822) (q (ReplayFast.packedGroup 6 0x1a440ab8fc0800f055c7d64005854617f40028cc7000e157406e81bd000a0bda003c411000a03740de827f000e153412885331ad9001e208800501ba06f44fa8005097a001c06e8005082e1e5c38f839704660bb46948cf11a56470c6994397800e03740028411080623142eb84ed117e13240968c088467001c06e83970cb613b411993f30856126a1cbc1bd0822175c1a7c9d7067f0fac45b427f84fe001406e833f23e6334219fc55d037a0bde208832504a2000a13fc005094a001c23f80dd081a333c668937b0b524ddc3c6804d0eea495413f8001151e572428a844a84ff4dec3ca87b70b522ab455884a500624fcc547842b086a10bc28793692562334c324867509a6332c3ce83c90f9219b43504007800e012c00293771a6d09462a684ac800f001c0028d30800f03740039507266d001e0028cc7081a001a119c00519b5001e00280071a65087e12383cb0595001e06e84c9000a001c99b841b0b52359a003c005000e0e5c69b400781ba06f4208800709fe03740de80050822087c06e84c9000a104425e85d711b9001e06e81bd000a1044003821f895a153466342078a2a10c41f84007800a34c43408005097a1e5c38f878d0eea1e5436687df0e761e3c06e84c9019207cc69b8d29158a2b04295937724aa0a6c0008007009e013422393c308f6155c437939b0862176c3f1872f0e961fc4123827e838312a445f40dd800a34dc06e8237040e087c00280c926ee4de40e0421f80d600149bc8c0b081a0e5c60442078bfa10440018005198d037606e82a283830104025925317ed037606e823726f2081c10f81c1000a4b84663421f82320324832804126ed081e00285fd17ed070600285fd199104ae9e2877681bb037409580c9000a4de409681c10b7e066c6ba412b800a04ac9bc82508383001425e812c825700149bc85431acd03762ae81cb046e03240028411043e11fc06e812b081a01ac0e08d6d15ba44fc29585d70d0213d432d88db11e208cc4798051022e00e408c820700e2212c1279122825700142068c0881bb087c11b80c9000a1044095806b038212f417b852b067e175c06e8d74867f001432d8f3519d64fcc215936885ef12942ae8237082223b446185d709ea196c46d88f1046623cc25388d308a2432a119d2130d5a1aa445388b507a623ba095c47f000a10445418a7f181a14ac2d4840326f613bc9bb878f0f2a1e3400080070012013c02680670e1a1dac366877508f629f41f992550c06143c2158425088a176c21b846b08d24d7c078862b18022fec2a8847d028e48a4095833f017d087e002955d0aba072c11b80c9000a10441ce803900d6014408b81c1043e359c56d852b227e175c08c84fb00e2236c127937b22461e3442587750952495210fc0c9046e0704002806b097a014401c81f30822130410f85d711ba23b446284590232118422b88cf00e2208c47a88d50a76112447282f70426226a10fc4c1019207042ae81cb0192014408b806b0072001408c84fb00e2236c127852b15ca448c431868b0555070602881170072522c297823304ca178410f9193061d03260e080c9000a345a14dc29b0ce2166a13fc551069e18b41a482cb03a6056c13f41c192be07021cec00517fd0706064800503822ffa151c0051a6d07061ce81c100964ddc0648005283e145cab582a30a061da44dc85bf097e41c411b8b471ae90e7606480050a0607c425641fb84d207ea151c647283d070600281c101922ffa0e0c0c9000a55ac2d48d67054608dcab585bf0b5212241ff80c9000a00cca0f86bb0ed242b4838879125ea10540c181c3038235d44fd9369085621546a542a3aad616a424485c30b7e06f4a0f8769215a0e7483887750f224bd483a93bd082a0e8c29684d50f761cc4151448981920014244850381920014ab584bd8b52170c6a144ad981a01ac668448980d6331a1ffc0c9000a55640f88d70872f1d4c3c687750f2a1f7c2da852b0aaa4ddc92a8595095a1d921a8c2670bed0bce37587770f1e0e5a13acc9f00d637aa064c2751776008406484890ade10540f1c48728ae1da41798772819303240f18351091216742df8275004215bc20a84bf1f3a08247d5435184ea2eec92581e306a212242da8f9b001e0ffc11b81571f891226096827488ab13ec999435789f64f02094c4ed02510d460f193612ae63dea13ac1e3019231e401683511f3a4dc411b811904ea170c2df8f7d1f5601ac27d83e31b8e07a409d873e84eb078c06483511f3a488c724802d26e208dc34895c9029a10ac13a435183c603249b08fa7005a25847c1865b1f5616fc34895c902ae05740a5842b046e392413ad4ff1d65078e0f18045245d078e0f1802b019209d411b93711fc909d60648c8b04ea0464a0f873f0ed242b409d90710f224bd49d3841484eb09d40f1802b01920d4411b937106ae01ac28b926d2a0a04ec09f960518864c2465a4357805608dc9b88e0286a309d40f180c906a2309465c941f081a42b48fd8cbe86a301ac08c83512ad616fca0f8517215a49b43c8813b029a058c20a94e1097e159c6cb4351a83e1dcc37382571bd109d60f180c906ae09d46f2900f081a507c57a901284eb00ac2e1869683c7078c13a835100562ad4a0f8517215a2a3c3c8859d0b7e105425f845510fe003a22ac2091f910d5e0c5802b010a) (ReplayFast.packedGroup 6 0x27b41ba8a0880db0b5403682a90d061a4c519466da4da35a2109c2830a36084c86882ea8c8f0efc4f189ae8c7f1b244b442038a2e080a29dc5170a7518363068eba8c6f11446e7462d80864fa437480988c3f009c1db460f81ee010c5d341fd8a2e08fc13481fc811700ec045436f90d221ac1b7886c8c1b373c3f78fd8819b009c06645fd831e055c23445f7878e131c8a043b78b860eda0fcc78d03f2521a2f4c80325fe4fa22f0c043004214844dd92348b370584b10451f88ee053c28f459382c639a22c1c0430f9d080e1018b428aef1c6c38c870d20e24f4a297c52f04ad15be34794ac8acf0c042b0c1531245154626984c9207515161e295368a873d947de82691f5d14ee5a187ab09190e4e28b83930ead14b60af852c8a7309bc4c945338b86164a297c6e1215a47da296c4c3033b11d49cf4113815a044c01c81e1151606744c7452988ea058419444bd897a3ad228fc6510f9a0c12281c24104d20c0403c44d58a1a4e7225ec67b1f6512b66ca8ddf0bc635fa24ac7e11cf91226838809c890f10cc6c24469899654ca230c14f19f1115e18986190cba128a101d08b040511460c78806889705140a58e1c889300a4ac942358af208d424d4435833e0bd2212c42f086a1f2220dc3cf09a2073a209c4a927590ffe2618d6087f702eca2b43cba41e49b21d1d2231cbd0d2675d867b1ca50cae1378fbe85e709ac7b342c98b82258a151d26123d50946abb854b0f7d08be7368fac840f3efc4eb92ef1e5106360c68c8283c710cc9d29218833309a47b3418d849209147ba412d808a091401392fd07e90326219899080df063463e400580de0664037812d00de00143b58875008a0324ae184bf0a72243a0ccc6d70eee1e3c2b0406f800a066404a81e3001e01bc9b082a31925078e00281990e7e04ec064806f12c217f464f815d029630fc24a8c42833301bc64585a9000a01bc3488c7f02ba055c0a582371886305c3b38c2e831b09bc63f40c981920634002812d2a0e06641118f730655066600285450a8e25ea0c6c3a30192001439f816300de31fa064c199000a425c0f18251031a066412881e31ba2032414182b5040e04ec09680ab059208dca838415097e16749bd85bf20ba2fac1f1934703ca07a411782e6859300141039507298a1c9a128c3a303c709441a48005040e078c096425184a20b24002816300de3062164c00503320944037814d18864d5c11b8411033e100c02c8535118614ac002816304e90afe0b18fc284a300149c886df0f1e538403782f3184a103465f419984a2066400282bf163a3eb46ef815d02ae052c73082370ece3b3215fc00502c60b2409683491f5a0afc2438223237e515a128c199000a01bc1e58c91193209bc12895108797058c63f4199800a1a440378199177609420ccc199000a4e4436f878f082a12fc36e877524da1f94215869100de10449ab82370222100c968846a833300145dd8199000a1a440378250874701bc6424349aa0e1052164d3ed090e445a128c5c31921081e5dd80048333001491193910dba1b8436c869124da01bc20985c3186101be0379361000901be002806f0f720376208806f04a2174c0648039000a16a49bb80012646099c1e5406f802e01bc06e80c904aa0f4c11b8283056a094400283a30276055c09f800526f617f43c78e11092a1d8a06ec0c900de01ac00b8251000a0e8c9bb85fd008253b4184406f81ba3eb400b806f04a200140168961040e196c0a581571f7608dc2d695cb05ed0376128806f000a16c420889612a22451c32d82670a1a175c2be406f874601bc12885a901ba06647d9406f84a2001401687a90b620e7406e8198802f094403782c90692032403582550072001420882f302a2051411b9207002e2d24207434984a20b2403585fd1af90b26037825107460d2416443cb843a44fa1a4c00502a208dc0ae8fad28461e3c27795c2859309447268005005a1ea41378e4e840f001434889610b6216b44c6406f8746094410380c9007216a400280292646099c10e9377008214ac0a8823727e602ec461920700de2082103c3a304a2001403d85a926ee4dec2fe80010f1e1e343b5877524aa0fec1038d8716521034ae488751d0e180c2878964840f00142f48199800a058c0a6937b0f1a1dd41fd92550f2a1b343ef873b0f1e1dac2d4937700024c8c026804f0bfa14ac03d80c903e60494ae48875040e120c216850f0e8e156483f87c90fc61c54394827d0536066437f87ff048e0b241a4855087470944179c00526ee4dec000932a84a30944002806b001e032412a8005079604ec17983a307a608dc0ab813f000a258424a8eda87470bcc1e580c90506095401c800512c21974b008237240e00648bf82190ae24344a3842f387960ffc09d806b0192095401c80052a420e8c11b94ed269653fc00c842b2462515c1ab85bf0ed6383c179906087ff03241418255007200141ff8237240e0064064825500720014918859d0b7e4d1caf243ff82b2054474543cb80d60ffc1e580050d2225842df865b1c1d0ffe00280c905061cfc03580050192380c34893570b3a16fc11b8e0f07c651c21e9c4412bad0f2e39f8004874705640ab901e873b09bc7e0439782d2078217bd4ff1d690a8e755800484ff058c7d642519f7200144c9823384de3f1a06ec00526ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe167df91770c6e06cc1e68392867f074404d82d504b23efc1e484cb067e0f9c2a68385076a211c133806b005a055c04486e30e3a54dc0e9818329e639c407b8ca0876b096416a809b03a20f9c7df833f108e3efc0ab8681052219bc26584690b4e0ed449e44698522238a1c2cfbf067e15341e484cb104a11a413384791a5e00b41c2808888f3061c76e4469904a3efc19f866f0792132c34084690d0219bc7df83c91d760a440c383cd285a15fc24b892a88d30a44513942d12aa061c75d43e7813607447df8d2f07ce373a1e6c291122a0ed624b857e872718dc0d983930eaa251a1c9c6370366255219fc3c90996357c0ab83e71bfe01ac65893910dc61c74a9b81d30306061c07b8eef29e63a0a12cc1d10996026c16a868109fe3efc1e4833f04b20fac1c98651144a4364513866f1fb90e4e82385af20050cfe0e8809b05aa1a0427f833f050a1a0414884cb0e923f7219fc1d101363efc1e482d50d0213fc265833f0cde169c374433f8996411c6af847502b619442a5429f831e53749458468851b16bc7d841d185aa3c6c04dc09b037e0f3c2e282b505aa1a0419f41bf85aa08da0c4c02d281e4e44133813b296a15ea04dc2d50b7e026c78a86811f7219bc7d683eb13ae28bc33e921321b20a4418f8579042a113205ac0051a75026e2df83b5098e0b5404d806b016a0a149ae809102de08dc0c481bf0cde153461a81eb189106fe263828501220624964801f214e01ac1c98c788313281446e850d092e15ea05ac2d5031216fc04d8d370a9a3514337806b0d020a3204dc5bf076a0b5434081d1276a0a149ae8291016a19bc11b809b07920f345178187031e43ac48581bf127a05bc6bb80f71825026e263866f14be026c60c8d8101ee2934231890a8137131c0c7809b267e2a62105c50d151d02d6142935d276a131c05a84190f1a1e5c838871f04160f2423c8c25053e363223cc18f29ba11a40a98c3e841737aca6e8c9e816b36d471b80b518c907462df83b503120b5434081d11a06082c141916d0cfa484c3aa90d9063e15e430b8d2b089b0f24338420b8d0219bc34141d1898e344c66884191ea2063c3cb804100861c7c6068d4b079211a40e8813b02a605040788ceb13f633fc01b868f273a02b410593e524910f364ac856f145d0a7e07b954a84eb0f248b040b580fa010c99f841508a202d40b791ed1e2109661f589d71445062626382d5076a06242df802d04b209d411b8007127d09d601685fc84b300b404a84c700d609d42a6823704b224fc0ab8151192e39a414f8ed484eb00b4791930102ae04fcb0082751db60a7e26a8a0483130ed416a85bf0d8e122a04dc4c708321e343c39071000a19bc3408f51031e06240248959013612e425d868f295a0a7c23c8621089a28bc3d183cd0e951b1e33784c70d0210643c786df281e099c341c29111f117f679880072601122e01684c71e461064980878d02ae04fc83896011bd63b6ca6e82ed184a327c1f3c5fd02ae3b121dac2d50d0213fc26385bf11b90b5616a8fd905aa0ea60028fce86cf052c407435b86ce3de216ac48b05aa1c9c39685af056a1b1c337840f0d0205a4071876726060ed449e8fbf078e28bc3eb83a907ce27fc1ad8683121602e467146839f7e0574729448b85aa1c9c39685af0d8e19bc340872f1f7e0f1c6978ebb217605d47298147127a1d544944435a1b20c7c34182150af10b5639686c71f7e0f1c39787270b5e0ad4337840f0d021cc40718d5905aa11d4a51865110164534b10848b02760dcc21584350222034c1da87d7145d1cc62d7866f1fae3efc26194a310164534b1083ff21762112397c7270e5a1b1c20785af0cde1a047e588f907720bbc641472d8d8e3ec439486c70e4e19bc207868100d63efc146c403149a484c3aa90d905191ca62d387268d8f1c9c2d6840f0d021b1c86c83b90e52009c3fb8a8e8e53001464046c78d8e1c9a1dcc67d0772069c43147278e123f7238ac68105811c4600290388e1300147e946e994be1d5451146cd855a2482364d1e722851a5e32886968d8f16b48b646bb80f641c43a1858710051a7e82384331d05128e0028428858314cc35d42bd857a128c160869e894722dc15c888683bb126c0ee84a28d833f540028fde8d77169c2e090088b6b16d45f740e9802603a235ac07b26911ab60108fa4886f188421b46ab80fa4f5a354c62120fd0d86019940481df09bc0774347868e0d820d8c07d03611a7e15d887c837747a40dd414f8d26058c0a78cf68d2f058c8fe453f918a231c29f88c28d27351476a814d202d1a4611b8f3c8d0f351480b92231cd109fe69d827f1ff510a62148fbc8d070f1c33844299f5e09bc69640e9885203a4227463f8c7e1a0c34386c71e8d1a1e26584c31e891a0e2698f39098e3d3a33ac4c11add18fe31f8fde88c30d247eb437990f221a41bc886a86e711847df436f86e60dba338ca0713d60de4516454b805a47f218dc92f0636249a1c1c8b30a7a22d21c0c02d21e50dd641c868710650dce1b9837510590dce446838111410c861b9832114250dce1b9838306f2280a1b9c9e106e6279a2a3c9370a96151c4734647900222b41b9838311190ffe1ff8fbe88c311846ac816119c511860b1815d1cf90ffeafd84611ab10e16371871d2a6d0b566ac83ff1ab50aa632389af070a) (ReplayFast.packedGroup 6 0x353468e80e78b56085a069cfbf2a4e0e04445842b0a1a034ca5f8578803b00dc19980e704ba007406744d587fe373c26a8d3d1abe4b846a644d5a7221b7483887ef1d963b743fa8eee84b313ec0b281130c52189456b8bdd179e2e747df85ab02c609645e94113954602b40b2803709f604640898daf249112c65758086892f00147ff448b810a11a67d88413800a3eba1f3c59f07a90f2645d940e83a31f7c0e8439384e64c6a146c47d032a072204bd4330dba2d4a042c003012e37540428097051a170c6448249070b009ca43428d84160e4c0428097051a3fbc11b84c90b86556a146d1af051700147558d5283d713242714097810a025c0f58325143107ae1058393010a16f41e48097051607ac0ba803d0126099c846828d09610a2e001828b0709025e04b8085076b000c147c0051b99025e04b820b072602141e491af0b7a186c792409784160e4c04283c9235e13b428893d929f21e3c3c680010ed641c41f880970856510c228428d9e6a192437b4259927224d4253893c810b3f6c001839304160a3c1da8259183a36b404290ab1b0a03dc14581b30c6e11a440b428ba5ce00f41454085800630740138ccd04e6021437090ad07cd09661478003076a0e4c105848b04b242ac01e92e7036618dc78d8c8308d20a3440b425984b2082c14783b51e36063c20944699f7e3a841e288408827104c3648c82851705bc1458090876b082c1c9828f0769118e2aa88cc876b0ed400191ad02de11a21dac463076911a60d986370b6e2132231c2711f7d0ed600183b51a5d0a3e147800308d2373a209d08d18090f9e84d8c1c851f3f7c1c991af00060a3ca6c8ccc851f16dc1c981eb007213d48d7820b051e04648d7805b037a11fc26c87bd0e0a0f9ca6c8d4d19c6144401883f50ed241c43ba841325e90f9e27a81bd0166337c79a844101f6085423689050d4a129c485439387ce3f8c00183e70416125c26083930a7a118c6118db3082a1bf49ac878f0f2e362c667876b0e3e453c2158fc502b60f14aaf81d31336367a231c4c10a96063c99f85c309aa23749f3888911d2118c22c86091815152e30f8c628a7b0f9c4e683930416125c1f38237031e00142e1935720de0f5c2f28d531cee260477144e3928a2d1226ac5c311890e4e105849709820f9c2e18392892f3f6c1f3c49707ce12ee0028fcc896355ec617449787ce082c0018497046e00146e685bd0c35125e2de84c111ba13ec5f483cc8927100c51f448d8cca23da245c18d04be0fbc47e447996c21eac90c4469a11a320a226c13d149106fe0df83e887cf0f9c7eb43cd8b6e0f321d7c6c3075e1af221ac9c10f5a55521f3c5b71f7e194c1e6c8f722ae1474a7343c98792536416643c9a9b234ba1dacf1b1b9e1e2c7e541eb8b6e07aa1a7c34f0d550eae139940f0dca0c342db85112aaa3efa1d4c4fb02ca07821cdc0051fa10e4e00288dd09f640fa1c4c0210b050e1622881b310990d3e3f584b125d50cfe0028e50859b0014696428f8fba0a3c4e242c182c651cc36240d78282035a146c0f71ca5076e1d581da84b309cc6974215803603a2105c3a91fb107ae2888a5a83b33e241808e7483a316942aa829d09c60e6c29e859683934bac0dfc6f3036102f601682732b06513a04dc0051aa901b60368fd90d020b5404d80bd037e16b41a741bf80da3faa04dc06d05aa026c0e8828526ba06fc7a38e7f1f860f249b18f471f86054c9da8cad01ee413477581d903923d1c0c28dfb0a9a409a0ecc71b00ce209c8538f90837f074404d828500da06fc9b1828526ba4ed47e183c911c21c4426980050fa61e5c38f81d3194a03dc73a41d180da3f6403681d11f8607640ab80051aa1076603681d103b21c420e8c1d1013601b416a8d0f1eb200b42d68fc301be0574719820b2739074603682d503a23f0c7f581d902ae050467e41d99a6600b449f41d19a1e3d6474d8fc30296037e0ec9390813701b416a86810c7e13fc04d93b5050a07ac0e89043195a037c0458e7f02aa10cc07b8fc30792194424940dfa76a32b4a7b8eeb042a037c73f421582861234953921e83a3037c9da81d120ae32fc37e8e9083d70b54340863f00da3d647a38f4f26da38cc0458fc30a3e3a6a04dc06d1fb202f416a868109fe18fc036809b03a316b446e40bd85aa01b478f409b9ada415c01693530dbe1e3c182406d85aa1a0404d81d104b20cfc0368fbf07d6275c0f5816f24d24d8c8558457042a19bc05e8f750ace397a10acf950ace3a0a0f5c68113ae3efc0f58fdd0cde02f47d841eb89961a04148935d042a19bc51785af1d9607ac72f4215899640247778e8322921912036c33f04b20744265809b05aa1a041c4866f070a3efc1f589d7051a02f40368d3c817b1a042d78a2f0cfa484c21a406d9f7e055c133868113ae0fac1c9806d0cfa484c86c831f0af20854160844c80db1a041f5892b02da125c1668e5f00da287c232812f017a240a146c68105220a34517438581360b540e8833f071234bc3378fb1070a3aea05ec0bd13dd0e4e51390d904690e2680483cf0d020fac38a88b6870b132cae0847d030e2ce438c433f84b20744265809b05aa1a047df83c9067e0a149ae8fdd0cde0e142a6809102de39c40f58edc870b0a14148935d1f7e0e140b791ed224e115c099868f295a24ac4de838913dd)) (q (ReplayFast.packedGroup 6 0x366419e94231bde4f443c740c1800a105c3c786df01820a744c587fb000209bc041813b17361a4a060c0051dca03a49c99032809301242098046815f11dc05391eb1536124406080c506ca0d043a8870502010126023828b008e012400294d92af63382024c049008e125c0248047000a4d8469d4049815e011c070804901a50386002903e81a7011c05780051aae02bc02380172696043c252805b1f9209c4a0786df0f1e16f400280b3037a3b9c81a814b083205cc34a88fe815f012400b84e9008e12942e1810f016606f402d88230d2a2372024c0172696011c02480051a8a11fc7e28273000a16f434982de8093011c02480050a72354a024c65308fe0f32023cfb1008e005c02490b503be3efc20682ad235e00d4107817f0a5616ac44289db0a6a099402a920680933f7c02391af002e42ec7eb84e902324d3c7df91af094a06f402d804922ae14740708e810b6e144452a8113121101267df80492052034c738404989d21fcc08c934f1f7e00d40c886bf0d86012433b85370c6204bc15480af04ce1df43684191806a0f6c1f080af01c319ec77680d38b6e1a22057ce81164609c432991d90b6e1444aea89cf14d20844720404989d2079c0c18e830e163bba023cfb1002e011c20680e0808f064400b8047027601247df8b9b0369012602381e3002d011e0c88017008e3f7c2708fbf0cb609bc11a4047802e011c20680ae808f3efc1378017016610340ce840d024a3f7402480470701012681288d71bf1011e01680890dba1dd483886e50e7601ec23b8431085a1d0c20684a50aae156402380d31bd9011e2ac8557053a235c84292eb1772012402381930f9216aca5086fe83c70ffc9a58372836b052c0ae8ef126963a120cec205269606720c8c191200e34f48048ff914ee1df20c8c191002e10340da8d5d199a35346af81d1853a1a720dacfbf04de005c20681b503a237f446b902883a3005c2068fbf04de06d42738119094a06f40e8877d1bd9074613781e30276021c0e886e483c70a742d281e302ba1b320f1c5a500b609740a581e30fea39c476e82ed2049078e14e85a504de1bac378910d0e7634541c382c6836b45cc8284191802e064469e8fbf02c6078a0c8c0171a5e3efc2068b3702c6064422481b51fb9078e80490071f7e078c72f820380520f9a0f1ca77081a37749a58ecb08ee089c0d8419184de10340f1826f081a12940de8bd920a22f6c8158dff1d064d2c04382031dde1b9436e8193032211dc39d9071058241d426b82970f7a1c842db83c3048e0b2a12ec939022623fa102ceef1dba235c6cd4203a05612c46ff41e3810e06d636e90710dca0c344d28dfd0fea40a20cece831ce2235c6c241138caa135a00bc1e30916005c8d6813b03be42d445781131f5a46bc7d9819d097a398c0da8e3c833b399c0ce90128227122c0f18017235e077c10291af03be42d41018fc31f9213ec12e85b10225080e8d7820304bb16c47e682171ed1080e19f8005040508ae23b84751dc1080e1018f64840b08140029032840b0014102419d898206720f1c01703be22bc0f18fbe841f39c481282031f09078e8d7846082ff411c74182031f29044e26088dc803b183436e4017802e007406ec0051fa9005e245801d01ba196c79a80e91a5a157400b40e989f6082206ec55d01d2044c06e8d3a822703a47d6811302fe3ff472e8ffb200216a426084330a51044e092802d00f603a427d8119037a016c059817f1ffa2e647fd900104fe16a4260847512b6241c0f193a081d303a4089817f1aa233846a2822b1a9d044e27d8119037a016c059817f1aa22b546a78d5515a62b3c26084750226170c0a7890710224cec19481e381f6155c2ac8431085a1c0a0bfc55d01b903a62ae802d01ba05fc0f180e9040a16c410784c10a723f0a107d30128de164a102d0391cf208ac80c41e382fe053c638939082ff14e480b40e9a9fe044c215848f17890076245801d1f7635840168be117ca413c81690550b5614ac10b8f970072103c02883b9022e481c11c8265049e1f1c53991230a1a255c2be84b3041e08140748a52803b00747d88fbf1a5e13ec137891e803b13ec08c801d03c605fc7df81e103060b5c12e90031d9619ec72f42d79ab233e433d8ce284bb3efc137849521e2394a0f1c01d1f7e078c8028d5b208639fc13790f084b30ebc55f41e3803a0dcc27d8119015e067c02881e70142096469e90031cbe11d40f190f10c92099c2bf425986e63efc697826f0702222c215850d0af21acc912846d042a04e2057c373015e3efa0ead21901e747e4a4a40af815e34f4070cd5f1a9a4b8466640af815e0e8c80140af84de02bc81292231ce102be9c886dd20e20e0405787f50d3d02be2438df8803b13ec08c8259015e0074802904d1ab6410c77594f71f7e0534016807b204e2f4413780890dba1dd43a185570ab2034e87b92550702038435440af95ae2cfc5e78b9d0fce05342158fbf04de0e0200ec259006e13ec08c8fbf07fe007426a930521ca0144132912f01a6079c0d381a5242a03cca55845b015e48349b7836b0d7e0b5c1b740d387b607548b580a0815f00dc028912f260a13ec08c81e7034e069490a80f3295618bc06a942f015e142c2fd86570af1007601b84fb0232224c0f081e91b5e0f6c8da91d9003a03cc0698d3d1abe) (q (ReplayFast.packedGroup 6 0x4e440b18fbc83273f8c7f28193000a08dc9bd878f0dbe4e440ab901683273f9400280270822100c9bd81f10b5229f446287911f0e14342e486d9050648e481a9519081a19f4a46902e817702ec13f8fe50326375a107c50d04c215ea0c9d3571e462e3c9119357008603342f0826703260a2c2df859d1fe2010c0668803052a1784133802707c6083c171827b04721dac4b782008517009c20b8a8f2b920e1447d878f0a1a10ac11c80f120f61b7c06c8b33272200fc4ca419380860334406818312e24d5c9118f1116de39240c9886502223eac9c8813b23a109fe05d809a81fb22e406d896a817700141278027059a01ec092937b03e216a453e850f0a2a54443c795c90a1a1b7c3b5939101764d640b1842d09061d1c2ac827d0e561c143ae831706322bf407e88fa817737bc09d842b0b525444133838511f608e407880bb1ed248b472a427b80861b5c37595de849f425c0138005049e355212ec0051aaa1d3468d424f8b465182123c27b089108d601d9596844f20f469b420f841e1052108c5a91c15083e3c886d90f1a41c401085e8840b16a42df8e0e836b06d472d41f985660b820f7c5a9265e52520f1c02107a906466c481911b85077e05383d11e3d076e53a90e2836b181471d41a38c0a3db20cec0052079064e01084cd0b7e0c14a1589c303f105ee14292c9012200ec0bd4191a6f603dc3c886d925290626a80932d2a1105fe28883ef109103169db83f880a3014416c81db00e102d62d289a5053a1f5439e918c808f194c28c92f7008e1dc42029546808f4e9497b401d82b613140c7863307d1005e00b801d008e03148d780b4818b011c00e817f115e077c062417f808e007400b80b4822f075c4f84017808e00747d6802d002e167420b95c90f1e10ac36f8b79010639340a582f6808f3ec400ec117008e00748d782cc822f011c00e91af1a5d0416375842b1361011e0168047000a00748d780170b3a10a49914047803a011c00180170bae13d432d8fbf04de56fa023c047003a005c2eb85d30cb6264c133823306ba4dea05fc26f2335011e0238dce812f0c040ae80be803b007425d8017012e00742ce81df0d620cfa080c0051a9d0386266867481bb41cc9754097803a00141668429132501a628c8360803b007485d91ad02ce3f5c1a48fbe803b005c00e86810bad007608c801700d2167404b8051003a358456b8d5f1a9a085c68e8039022e481c12780dc803b025c028801d0072481c127832b01c103ee2ee85eb08861f9a070c051022e005c2eb811900d2038407d90f1179e037207dc051022e005c2eb811900d22c9c06e40e180a2045c27d8119002e01a43b383ff070210ac3f380dda2461ae4431401d803a005c2eb84fb012e005c179859d281e1b8485680dd01f6038407d90f111be085c73840e1a81e1b9439d86dd081a01ec2ce91930ece08e413293ed01c20b1207dd025042e3e3a070d4f70e86163c46d8877090a15d447840dda83e3e5204bcd2f0656373c7e588d71fb90076697801d29b2411200ec3ab1fb5005e04b8413003a005c16a80971ff21034804888503de3772069c3510dd5025e00e801705aa025c20685c5000a0ab444381131b99025e00e801705aa011c2068dce808f3f749708fca803b011c04b91af01ba403400b801d1f8a19443408665099a14cc28f830514ba292c768878f08b21daca7f80d281bb007400b8047012e46bc3408665002e16e4aee8fac808f005c0238097235e00742e286810cca3f14002915f11ed011e04b91af002e007400285c50d02199402388f70c9e405a04bc01d012e125c00e8097016a4d8400e4097812e0e6c00e4097a9b20b3400ecfb11fb6007400b85bb235e1a047df86652bb9021e337893c803b00745738dce803b3f6c06e80170b763efc138864f003a338c0188096803b005c2dd80dd1f7e09c4327801d0896021c372830d2045007600b85bb1f7e193c00e8681091a139c08c81a3072d037600e80170b763efc327905901ba005a00ecfdb01f6038400e40978a2213f200ecfbf012e007467c8d5b083a353200ecfbf012e02541c9844b0039025e73f8ce3012e3872070c01701c23f5c2dd8d2f02d213bc1398511079103ee07080170d02040482285bb01c2005c34081011ab200b48128bc9179a02cc08c81bd00b609cca2788d110461b9436e829701f61cec838870125ea0d1c45c834b0595040601b81190209038600b90e71fb6005c326847f01bb1a0424640478b7a2fa447b4017802e037402340c1853a3f92024c0051bdd005e00b84e9009246bc023840d02324d3c06090b503be0ab40bf84ad0b8603840808e03042e3702080c101042e36446bd867b1b7904060808da082ff031400285c3110e044e14e8fd28203363433d8dea8183005c2068047009246bc85d80c109d204649a7800501c336646f78d830cf6379a060c017009246bc85d804709d204649a780c1018b001406240d3a4323992062cffb1d92178c72e40c1808e005c02490bb023213a401a840d0b86030414e898b110e010434582cf240d0306002903d2af639e2024c04701ba011c00280c10092005c69d900126f60cf43c786df04fe4e42060c047059a011c02480c10b86001419f80312646105c137878f0d0e1b7c3b5865b0311030600b934b008e012420680c50b860302062c0051bea) (ReplayFast.packedGroup 6 0xad40fb80fb14e2462c53c81e8821f043c34591d88323084438484130822000c00281911b9908ae0b784a08423084485382cc8423024412e8035011e099c38485111261081619794b283fb02449da82cc83c319bc0efc5d3091506ee838834e835309240d441b5853a3fb20d4c023062904de15a824910c102460028c81004e02441db8136834705bc18e40d182d233da00dc4ef02e625fc220811116ea00fc06881e12512006c1d681ba826f04dc0488411056a0ed20c9c5b113160004ae440dda852061406e4191853a16d20c4c3eb0ac104de0028c810e12062404881370322068c11b90b50325068e00282cd034640640ba9269000a068c0fe8f8c834705d49348005056a009c2d895c908563cdc0e685431f7a3d947e78fd5047e17da0c8c091031206440028fd3046e00142d894230d1a1e3c28681a324d20a1c09d8fcd279206a475c808b1ca106a62ad8210834708dc0c9d4230f2a1cec0028fbd13be3d920c8c709012206240c88005162237320c8c0052176038c0c89033203239e433d8ee48323001401385b12b923f342198e5083130014696813781221c2400282b5004e1ea40408428826705bc8f68285224e04cc974813707660da42ef85ef0351053e28c837681fb09dcaea40e983b60b9a066c00529f23ffa05dc4ef093d02462098027082202ec06680e901fa0a1408d8091046e0014920840d0aa210543c7876b07ea14342c08403136d04d60b792e707be128207ec0e9214e03f2097c0051ec903f600287351fa103a606680bb004e03f420680e9000a04bc2a884150f1e1b7c3b583f308560b349c89429224a055c73492751da904be00285c912ce3544502850d105103a62068411046e04bc00280e90806053c8209039098e04d20a7c0e90b52105ca88878f04ce1b7c3b193910cb243642b1836d1196228c1bd86011f8504be04d8411081a08dc201812f1a6634b40a78188825f172432d84f507c61b0c35f9213032604bc0c8419389ea05cc9c1845f0781064600288911a89053e2638d3881fb0e6c00287da819b02ec06680fd029e064c142935d036a064401e91ed293a04ec6be80f703462814a6284c91cd614343cb8d970fda1c7c5af8da28347381c7e1819b040a38220c8c1b5050a4d740138191298a1e3c3c880670ed61b641f9842b034603dc735926b0012077c0b7849d224e114c58b41df9b2202dc6cb41a3834636320c8c1911c0d06d608d8da6832706d40a7c0fd019a02ec021814f050a4d740c98f5b1cae010c7ad8285004e03dc95c93511152134c28687ed04563bea0c9c28526ba046c0c9803d23da527409d8e9b03be389a0c9c28526ba046c713822b02363a6c4b88f0d024e3d8a0a7c04301fa033405d814f1eb6064c140832512e23e820c9c0431eb64d740c9803d293a08f495c83251ded08f60218f5b064a3a3a0c9c0431eb6009c11e80f729a64ae49a886d7097e1dac1f9842b28863bdc0c98eae847b010c7ad8e8f032639120a7c0cd017608f4140824b09de05d4013814f28b108f605d80cd01fa009c9ae89b3047a093c01e91ed293a04ec74d80a707a253e47ab424f817603344d9824b864a25c4787423d804e53e471a422b82de5274009813325d2060c25084bf267d081626982750fa506760f88dbe81fb0a3c05d80cd01fa00140ce828526ba081426d82371cf24ae41158ee4840b0a149ae80fd09b608dc1159241040908ae0b7912725d21282102c005040a03dc95c82f911f508160028e1b1cf6134c9a0419d800a0c947e840fd823605d479b84e10122446c21582670c92453c3b8876b061a03f46eb95d11ba903f601394e4819b0334208840e81d317240744069848a09dc1808068819b02ec01382cd001e0cf4066820501fa06746da8e0f09a6293c931939b0f1e363421586df24ea50a46d0419da6f61e3c26d95c281fb1384ae1878f26f6375a066c4110086033440680fd09b61ab411b8403038622fa07ec00f067a1384ae1878f26f6189c20b40bb864a001405d823d01fa08dc9e4839b259200ec72840fd817603f4192823d081a038c002822b07360a1485d926702763f3c0028027098244b49cf850d033a386a11ec005206240cc85a81f11f0d064e28c909111521da485690710f22580a0a7c027215a1dac3c895e929c903f60a780bb01fa064c6eb419d882a08443c74193800a064c11e819d2792360a0cec027033a35e211ec1b5050a064c0138005007642e42f9813b1b4e133c99b878f0ed60fd42868d990423453423b9306836b0c946ea4193804e42ec0c990b5033a068e0f88d7a8327009c0c984332b92168c1084193a9f2362a07ec0bb029e064c00280fd034608dc9e48e788347001485c823707ae3b9207ec0bb029e064c00280fd03464f2472841a3804e389c0cec4330b52572207ec005033a42e407e83d71d7103f602185a9019a0e1447d86cf169e203404c824b047a03f20cec04300fa1da485690710f22203404c9337082e060c2c3935b07761d0a0c9c027064a064c0ce8285216a42ec3039219064d064e192802703260a0485a8d230c0e0e7a0c9c325004e068c14290bb0c0e48640da414f81760c947f190b5029e380c0f88dc0829f25c47b440bb8176093c1668193029e4d6411b414f84c2488c002840d1cf240e4a70878f0dbe4e443b3814e84c300149bd878f0dbe)))) (q (q (ReplayFast.packedGroup 6 0x4b6a299d4d9201d0e1e3278653070d14be00b836e8a5316cc292451f9d9239749228ffc86a718441a9451da5ea40ca285c185031e3be227ec7ad25b513d6204901289d338b407a8e2489cb3c9c07a8f0289c73c1c716823d1e650a4e1e2829289c333bc7b241bb8f1206ea26ed0ab04f513665ab83de89af540477144d5aa0240c220cc1510831134eafe9352899f2674375928687430a741d044cd84de2d02264c02129c9131eafe94948983146497b82772b4502162ce90e9010912f62aa8a86815f0524057413780b604da063c681018d03960b580e4808f09dc02344ad899612b2042c2b5010912ee252806c895b16bc64d44a381d23eda24fc04b008630d224bd0d909351256156888089234b5c9d9448fa1de0084b0d92c0891b474c16f4487a0ea1a42231c8d7190111860c194f308a1114e09183b4812f00ac04b43138626185430c954c852706f40c2883b052621f21f8c5ab0aaa09c485943a5804e1aba121c5ab04e24634aa195b681231444886876b012257c2112c1bd13ed00062aa9311213a00045ac87ca81230fc432484dc809b145c019852b0aaa167c02480910d322ed43e385950e660e94112804d0485112e13b9318889322acad244438b4a118a218c29d1a510ffe87791d2800b00141ff4373800a0dca0ccc00503310636002818c840f001410342f3800a0bca216c005112910a60028884883b00148bb4419800a184a20bc00510491056002884488270014a974411800a54a2202c00520a10f860028bce87bf00147df43db800a357a1ebc0051ab90f560028f4a87a700145ef43d1800a2f8a1e6c00518090f260028d0a8787001467c43bb800a35821dcc00517c90ede0029028876b00147ed43b3800a412a1d7c00520a50eb60028f488757001474043a3800a40221cfc00520050e6e0028d58872f00148224387800a41221c2c0051ab50dee0028f4686df0014656436b800a2c921b4c0051ca50d960028e7e86c30014741435d800a39f21a8c005186d0d3e0028ce2869700147424349800a38ba1a3c00516410d060028e5e867f0014826433d800a411a195c00520a90ca60029004864b0014794431d800a3d3218cc0051e890c5e0028b82862b001470e4307800a3aea182c0051ddd0be60028eea85ef001477442eb800a312a171c0051db90b7e0028c8285b300145be42d7800a3f5a16ac0051f950b3e0028f1a859b00146e742cb800a2e02162c00520550b0600290268567001473842a9800a3282150c0051f090a5e0028d4c851f0014812428b800a3fe213fc005205909ee0028caa849f00146594237800a317a109c0051f2107f60028f7483f300147cb41ef800a3c220f5c0051ecd072e0028f8e83570014720419d800a34720c9c0051f2904be0028d3c821f00146ff4105800a36b2080c0051bf503a628880e881f709541e940e9a1361dc41868bb32be1038607482ea81bf001469740d9a16a16ac10b8f00819b46bc8a2803d18ed026e1278d328123012434c859f0a5615542ca83a5176a012c02782a0809314440d540058e1204040168091000a01ac2d4808109464c8a002c5a90202026c2088091000a0ad400b802d132629f413383a70a1a4f9c07d8dd0800b16a4080800501c2033404d823727ce0122066c0910072026c0668411002e046412a828300e207c4020917f0a1a21d43b490ad0eea1e4487b95091bde13346fb4005820200b407085a90136024408282372646001453e82671bb6143412a80df01b204ec93f9614820b024401c80cd0822005c08c8255050601c41e9801924860f740fc41018122104408082cd1a9204ba080c09b051d0386002819d013700147e9809b01c2040401680050b5229f49ab93230a1a099c07d8fcc82030384002937b0f1a41c40c98101021e4bac0c181851f9a3ae4437935b1ca104060c980e10b52026c00280950822041414e81eb055a221c2eb81011aa2139426788808327043c0c9842b053a16a404d809508220334156888726d2175a087c09b0825041604d8d2881f70334208923c8137041407d802d019a026c141809104aa03842d48a7d26ae037cae4850d027610ac08781152459043e07d80e102a23952082c0cd01360a0c07d802d01220954070800514fa037c286813b02a2055c06c927f1cd103ee0fe80cc81c308dc070802d019a1044048801701360a0c12a8039240e16a4afb8a8e81c3024420880e1002e265a070c09b019a42d4048803904aa0a0c11b920703e2006410c810501c20c1c08780fb097e07bc696410f95aa2ba426681ee81f703342ae81cb012229c408782e081c3026c06690b501220a0c12a81f10072481c082847f042603ec07042138b521c5c0f78ce0820b033404d90b51a62026c066809104aa0a0c01c920722fe146c28680190432010427783d321a2084c170918b0ae20a540c1849b020a02720f8c5c9268d026e04d812f03e200142e190008137026c016812f000a3e3429790188137024406693b5025e026a0f8c12f000a55ac7c6412f83e204ba087c091019a15740e58037021d09d6180843e84c31bec21f425d830a49e2066c005019a3f420c8c4e72745033606694d9032103360c8802d212e03320e4c4511d3611f40e4424f8cde34e2075ce6301d63b3a125c45102fd08f613b843302c2011a108c6411f9103ee27380910232) (ReplayFast.packedGroup 6 0x94493e8bf1085610cc15281dd00dd0a960c7955125ea410481e936920650a562e3921a84a3449436e907107d21fd4037821988123f3a10ac8d70d21080e08c82d480df1c9c03791250dba1dd4a4a82d48383131423a818f0bda2eac98941458dda1b648c14113880a0a7483a83b680df0b3c00ad22300de0b5c277801526be10ac9f183de802b0054037814501331d0416a406f802a026403781c127321b748388803002a026403781c127321b8436c80292302044a0e0c02901820924316406f8812080c7f584f900de080c04c80150052070481988bf042a057480f4215a96e020c25485dd0db9070600a820300de0944ae6821909f2057c9cc94b70dba1b8c3ba9093042a41040e09396842b19041524203842a0a5400a93990dc6424c36f840909f201bc0148fb505723eb41018fb70b8e15047d742b99f76166c7d64295a7321b8c849815f081213e403795cd0846167414a8555175208461088fc2852b01bc10c95cd002a4e6436e86e321261dd420482951fde0a962cd8fc4852b540481b4215813201bc10a82191fc613e400a809900de108c2ce95cd081215547f38fe10d363f32128c0990395085604c8fb28397488c7d941b7a446403a04cc1cb013206dc100c4091f6906de04c81b703bb10247f541cb80de02540e5409980de025404c81cb8432003a04cc09909f2072c9af842b27c63eb204cc1cb036e02620e5c0152036072c0db8ec28397005480d806f0396086475a41cb80de005480d81cb028a4e4436e877509ae00540a293910dba1dd483686e7296e01bc80d81cb094a02cc09181b1095e4eb428f41cb9da608640918efc8133129427c801500522a4c0b4935f0c9210ac0e58fed0cb6196433c809902ba080436e9071101a060c9d78215054902667e4901901320fca0e5c4f902d2129400a83930dba41c440681832a464ebc9098215054a05747e341b783520052043c5550b3e1a6a037c06f002a0254007808709e606dc7dc81cb24de1d047ff41cb8276128a0dbc2b90029021e04a800f2446021c299905a810f025400792230352403435b8a3080df0054043922300de0a740db8fb328a6172c0e582511f99072e1418f68836f021c00a806f053a0a5427c8043036e172cae186d7227208e40e582e908b60d640ee41b7836e1d047d74251891e5252100c15d0999072e2a3948b04a1021e27c80870b9600540218029244601bca2982950396570c36b94e5227204ec11c874105ca0a0c7c641cba066407c0ae8740810f00540439001036e1d02043c08704664662043d01904920574100406f8052200c3c186eb0dbe1dacb159390802b0254037800f039600542fb808702ba0b8421594570ed21dd4a4a8c9685c3021c0ae813b09f2488c00a849d1931021e03785cb09f210249118029010e10ac17086dd0ed202241b9c87504ce483a170c0150bee41b43ba9495194a0f94651408780de172c2049223002a17dca2b83810ed2099c8368775292a3294651924524823124654829102d2169c04342198b9652ba0e5c01505bd04ae09590f6836f05747d6406f80de005463e406f8bee0054231806f002b00542e140f381e656c208cc1b70fe9005600a85f6813b1dd4a4a40718cf60f7a00ac095001e005403980b301020dcc1ef8119005202547c58071050600e412a9065003201048bf92430a1a0f741fa82e10ed20a54838809d081e060c273918a80e3072c0ea82a0802b01cc1ef815d1f1604642fd821900320054038421980e6025400783df02ba3e2c2fd84ef023200a405985fd050600e483294bd04320104286851b21a20fd48c582e10ed2060c14a84888bfb0f7c0ae8f8b03d517ee12a81ea8bef322c03987268bd726943d689c08bd310142a683b6844f0f2411383d6866f0cdc1ea417986f60cfc0bc82c08bcb09bc5ab414382aa050a2f1c3d5134a0eb22f0c3690cf60c1a110c18f044253722eec775272d1506375880d0eee1b5c8409397277a08e4254854089bf061426f414382860c5226fd2f50dd61c3493d813f294d12c62008115006e11042758ff31db2431410a80d4820f4a2408384de81a70564025818f08ea4a1406984b08bb33fec7938c8f07123ff22e2c1590e81170e03980168b7f0fac103886c8b7b04ec2158bc2821305940888883021244dca7f45b9a83e07aa2dac6110cbd07160c7890d038a251a2d8d4dd0dda1b64013804300b6423ca3493f11ef5035ea6e86eb019600ec013844102ee4d74133828103d6146406b83068b5b426c6b2422f84be02540d985ad13ae06144868941028208ba2d6c095036631346228c5308a2132c1e789468443131411043fb87f61d022d4c0270bfd12ce97a86ed0ef24ef215dc249048a3994723800f214e33a215cc2491d8e0804215935f0289026601380430ee21da43b987b720e21dd436d880d01324eb49f484a909660aec15c86a08a6b14d41f945a39c52165e97894dc8b27009c2ff8f2a8b0f010c3cd458382ea1b4a15bc0270086510c115842b0c920fcc3b887690ee60c3483886db01324fa415b90228af71f04a6940af815e4a5a25bc4b7258e46a495d455f94ee157a2b8c0731e3115be0398f208acf025400745258a2214922b0c0731e39156e0398cd68aa3005c167454b836605fa2a1c0a7027a176229ec18f2aa114e60a989728a6f16743c945358f56)) (q (ReplayFast.packedGroup 6 0x1004719931d21da3c340208bb51e8102c60a5807301623c620dbd285294a0afa0a5c04b007200540a580b104a201cc71c931d176a3c4a0a5c14b032e06dc058c02d016106de01c80730802005404a84e9001e0954141861c832f10041c9948e8297130c2d3852b291623b420f88da82334b5c15f40dd805a097201cc0150072037408c81971cb6005446b826b1c75046606e801502960464726414b81ba005473c411981ba00e400a8cef1c75037601c80dd0296012c08c414b85420b14677828a8233041c08c92510325046617988d6820f0e8c5da81fc81df404c0c78f3081bb00e42e181190072037402584e1020d0376a4782390072170c08c81070b5624ec06e80ef074d0466040889f036d033e06785bd01a900e601c8015032e394400a92e11cb500e601c85c30296077406e826f281e235c36e8f1920e20fa410c40dd853a3c5c7de80dd0232234475b815905da0e720eec233036f3f4c791878b03b9052e01c81079f5a170c0168f151f5e055c0259279031e080201cc5c307be00e41338469020e055c10a83d4820f080c39340398072087404a82ad01e621dc433842d053a1c9a079c26f08d1017ea47840109d611047f9842321be126a003c347064a017c0a580f300860d04003855f1d35001e1a0834701e606dc02f8555020e001c12b820d1f6617b4ac54341864a0d1c02f800704ae052c08380f31e5a3b3c106876d20150c9602f812304ae052c75a810704ae001c1a2805f04ae03cc0db812300420f9c7d6405f80be095c1a38fb6800f017c192800702460d02003c25701e600541a38e631c52063c00394b6868f017c2b34325802a396217ace450b1639d202fc25700be3ed4083805f064a0d04106825705ea3eca1a2c20d1f650bd612b8fad08ea0d04192834502ca095c08380f3036e01f40b19391296e1b74371818320e24aac35d909305ea200c2c8962124263eec2e3893c868b0c940838341041a095c07985d9068a402c2e28f2c868b3c541c4818f0f8612ca1a0c257032d01860108043002a1b5c375943880bf0c94092810701e6008402181b7002a172c1a081bd09f20d1436b86eb0eee1324030805f21ee059458f907a8683041c19280f306820d1c1c494dd031e1baca5b86df0ed6055c1ac820d1f810d6639184eb28990d1e00a8e2706820c9408380f3036e01f410683470dba1b9c838877510063c748e3858f28a23c621a3c0ad0b9600848a1808304ce04ec28243419e3e03cc0218341050648bc7b543419f86055c08385cb07950c96083814b01e606dc192834706823afa1a3c5cb024a00840218015037a0d1436b86eb0eee018402f90f7167a41ea1a2c6df0ed60dcc8a1434181023a6c22894b70276433c8648cf4864b095c0a58eb484af06dc12b80f282970c94079810728321bac36f802113ba4e4409d814b1f8200548648e4e864b03cc7e1814b064a1b7437090710eea1b6495b80f30042010c0db80150d6a018402f9495177e41ea192c3671f85095e01086ae832f00547264107820e0c1c10580f328321bac36f943507bd041e10580f3012a065c19282e508821184083880d007e1bac36f83df296e095c0ab81ee864b00541b4816925323cd441f8642832f0b5c079838907be0b3c079838902c6008404186e3212602a40cb83d307a21b2a0cbc01501e60e240db8163296e060c01080830dba41c48e986e3212602a41928803032e11d41a0816506d10d061f1802101061b8436c86e70dba52dc0c18043002a4744078811100ba0dac1a3834503621aec1d585c912510c961a083251f7604441d442e5802a0da215fc475170d070605484c3092103ce16f8c81036e070404a80f3001e0ae69708c928383012c0db92dd190e0704025928518ad07060db87f50382012c0db8095176a43dc3bb86df0ed621d42868c7d0b9600b400d857d04ce0a0caf141c1802a30ba0dbc1c11fca1c9c7f581b7041a025400d8ec30a0e3c8a0e0cc8b0382010c01087cf171e2e4c36581631f8d070615f8c8b0e8240e20dbc0151cb502c69a981c10db901be26580b0802b00540db8f2300de0ae4a8087770ed600a43bf86db07f649c2037c1b700de005462b42e1a182117c24d406f836e0b94170806f036e00541ac8f1880df06dc00a8f1900de10041af839384ca53321afc06f0802025403b835f193a260a1afc465193a108a170c2b9036e0b8400a82e506b33c541d388d685cb005479142e18a1a06dc0378015012a0b8493282a51ea50b862b3806f0b9658a412882b90a1a06dc00a92651eaa522c89a42b9802a06dc78c4251880258320e0c78720e207020e5c53d25164a120dbc1b704a23ebc12881b7224a1b74037877500960d7c02590f709e906de0db91250dba1dd403780950396012c998835f21ee102464e9629197d072e03784091f9e072c89286dd20e201bca6e835f008241dc64041cb80de06dc04a81cb054b3274b1441cb8396449437086d902a2534c936851718dd072e037840900960d7c9988c86836f02540db800f04a2072a0dbc1b7224a1b743ba9495054a094489286e10db201bc911902f1ff6172c15794d319450a9689286e321261b74838818f25364bd47e641b7a24a1b8c84986dd20e206dc0c7929b0a3906de128806f054a161c0db85cb055e488c65c42a5a446415a128c151224a1b7483886e30e3a) (q (ReplayFast.packedGroup 6 0x1c40578041080246b409d840909ee00547e980471fd502be00a804100e2322c20491ad02763f4c0258ff103963faa023c04b096d00560ee80c903aa07c402380151fa2010c02090bb2a021dfc37991d3025639948538bb51c8d005602381d5008200542aa807d036e426c329876925563f0a023c1d503e2010485d8015015e080c7e38041214e44f41f790bb1cb6429c0b0804702ce20d2101d013202a3eb423c8e6683e307540208071217611fc04a90b503b6097c15681f11f7202be0208ec7086602ba0f8c04307423ebc0958e4c83ab010485d8c8b1902075461741dba16a0a142e5857d114a1844906866303e2076cafc4201a10639e20f7cc590d6e3c9a064c1dd1e4603240f7807d04a61ddca4a8f27211a31720f7cf230192010403880cb214e13a40ea84e281933c841008f23008201c40f78f270196429c9338409050a13a4783813b1e82145c23a8279019107be0f782011e2a3c8c03880410196429c2748043025508060f783a51e4507be62b81dd80e201cc79181dd03de15bc03841ef83de01049da807129060a1c03980d909c907be2b8807083bb1444038807308123c8c2aa80412906099c03e928d0f964aac78f4041808202660038d2c8083018404c807d008107060038d34836f42c404541b1a6163a6a04cc007013234d20c8c0071a65026600380991a66042620480708133042400380991a5105c633780188133026408485c300c2044e00383a517fd02660038099098a340a04cc061012a0424156810901320424003843108ea01c468184a5000e01f41f4818f0dd61bbc3a387b50972026c2c285c709ee2762084c0071a6e001c696804b0212340c03884091a66063c0898bff04a206dc69c411386225372084c00700e2172c0398bff280234b40139495176a1ddc68b876b0506530a038c0710071034e3d695ec80e3034c0c8807081a7034c084807124ce059c1ef8171022600cc1b4843306020c1c0ca82a3087d05c685d807081a7034c1da411381a607ac85a83b481a70f7c038801501a61c9c2aa807d022605c43298365035611d406741718ca6034c3938555021201c403e823502e204441338455041611d495580cf0f9657b40fc40d38e4e042403885551a4610841ef8653082a01f406984770e860da43d2908881a701c408483df0842348c393807d062a03ec00a82f880e301c439380d306d1044e11e821301f711d42aa80fa80e30f7c038872700fa044c0ad83ad0aaa06c40f786530982120c06741b1822604ec8f681088227044c16740cf8e8a033a089c1b10ca627543938113060d06c603883b4832f012434c408b8a2257c2038c03b0212157414293b50be60f7c045813b05be010c167830700e211dc0c2820b0aee202426281cf06e20c1c16784770aba1c9c03e8095030a4adc2bb86f3102a1b042e480710366082c4a182210b0a471a0c8c0150415052e14e91d325d6496c175801708a1044e23b8555099e06c40048713236504262348109059e044c2ae872707be0074038820a82270f7c084846902961f2c838811320e21c9c14e80b5090d052e39389a50bc6007403883b2821304241da8469002e0f7c06e81990e4e0d0c16f410987be11a400b8727134a040e3e59071091903ee9628b6080e30ed403880dd03d61c9c01c82d501f6162c16f40fb85aa0f7c1678095276a11a42148269078a16ac9ed40dda16a00e2069c1d505a901c6003840901be0056204801500e20c1a067c2770ad901c685d807108120da2038c40900e102be02190bb20d625c474990b51c91027690c876f212619a43b4906d006210cc33d80ae808f10cc33d81611dfa011c7594099800e34a2030c0071a6d0106a4a82530eed00e600380de8033010c14e8598802b059c9d88102800f006400384090032001c00a82e5008209ec26d844122b20aa45d28237009600e417540418086006400382e50082136c2209059174a018417180390d2101861728019000e0104220929f02761d02020c2d7002b00541b4801905be010416781590131010603080190082001a030c02116361b748368b550086053493c81850dbe0b2c0304041a6960c1a01cc13f01b900ae2048726803300ac39380190056033c0f540198082005401c802b013a006406980fb2aae0f7c0b1830702120594a7f85e70c4618941ab845921aa0dd41dc40fb86ba0bdc1f0810881a7027401582d701a600ac16a40d381a6131c9dc40d380560b3a00cc03904aa027401582b503ee00541b4831705ae045423b82d509be0b3ca76845307be0064029805514e20a0c0f8954906721b040c881c10415033e07a82d4813b033c0208039005602c4176808107be105c9c88f8b0dba027415040cf8082045401c802b01620bb4040809504aa419420b800f24da0a0cafb40b181f62dd2020c2e5005700e404a82a50082005472d80411fa600e404a800f0072100498e80b1008201cc2e582af084612fc0158f1101a63e8a015cf23005650849a940b1808200e41288401002a02547458037263a0454a478f9d17ae099428b800f019e172c862853e808301047e680410072005404a82510802065c746800f0b4e172c4624041881200e400a80b1029601049dc86dd0eea0054a4a8e748083005401c80b10296100401c90ed00824c749dc86dd0eea077487b8f8883bb2ed47e7414b80e6) (ReplayFast.packedGroup 6 0x318a03ac04109d60334211960d003a07cc1f79483006a015616d807500ee015408e82e1109d03967e281f320c63a5421e85170602045c66140cd800e03346b8801d01ca35042d582171aa5039606680071aa603340038d71002a3594020801d03e603942c58c0a81cb13ac204840100e609446b58d1107de2eb46b984cb146d033605a8007019a34da06ec5a70879033602080470b9658a404c801d000e162c5ff40b5802a001c698406187d20a7403040418072007402083b480e3005416b4041802a0b5c1ef8727008211a405a90ab235e01c40208269019a0b7c11f94990b5e1b02066c4ef0cb604a498a8a930856036437580cc81b3019c1b48307005e09d2066d1d302960dba05ac2cf00e201040f981bd07be02d48558313019a0e8c1b08b95078a0c040c440cd812a06f41568429172a0fac103887c816b010405a83de80e301c41ef816f008202d604a82ad0e4e10a42348293060d01c60ba82ce8083046c167828526ba0da493393b502de0f7c03886eb00ce0102038c2df256e0c1a020c2df104e0c1a00ec041003a03741da4041803a010485a8070815f00547f240719fa2010485380711f8a026c2c1809b2906099c20084eb084616747db80af078a3c82057c1b527b5026e00a8fe280e30104853801500e2416c65b900d07fe1352038c041214e160c038809501364054797852b004e12cc96092c3030a063c15d918501d5026e01382490d5e0dfc7ae818f0812417a038c2b9198101862d78060808301040e040618dde1ed437887df0cde132c0c782d32379010600a80071a620104023c0071a52018497080988083010400385cb2c522ffa020c06100b6001c0898d290336172c14184091a5a14ac69c85a701360a44539948b0af9007600e840903d500760f5801d000e345a00ec015003a01047bd8f9b1f4e011c78783a50199011e00e80411f4e3e8400a8f9b1ef60fa4375870d008e31dca3d805f1d6219147234047803a01042d88fa08083005404a80411eee3e647ce829d008e31cc0398f0b1efe0ab40c783c5107645bc43e4047802a3e741d28f7680833dbc7b08041008e0e946344047a35e3c1c06c8f02808313ac04a81bd008251ec20081b30846171c4eb83eb1ed6063c4204041808231d41d28f78808306f42758041008e08ac106865b21b238f472589a707d619bc2658a26808f01c402383a5188101c68558e3c808f0fa437787b50cce011c1d28c2c808f05dc22081291ee101062758031008217fc6374041831e16a497a8c6b0dd61bc438687b70c8a310411586490cb612b463d401d9eda005404a93b5003a01040ed8f0a8083007408d8f00803b007493393b5002a010463a8f9902de4ae47574041837a007493392c9003e172c14293b5002a02540c785ff18f231cc275924102de229463d8291036604c41a984cb01690076933813b050a4ed406580151c8a390c61692410236392c7b1829f1c4900560388041002a007406590a7015e011c0728e47276a102414292670b9630b4722813b29ba11d4262898481cb011c057804100e2007400a92cd0812429c07293b51ed903960aa90a718ea31dc23a84c5050a172c2fc404780e2102402340c3985a1adc71f4047808e1554057804100e2007485380cb002a01f40618e4525561e94a2d8f628187030c0578041003a429c023807d01f63d8a061c041003a429c7b580af80e2102407280af018601c4020801d0196011c747802f0866145c1fc87690eea525481b40e5815e01c4020801d0196042472b80c9847a3f0a057c475019201c4020801d0186032c023807d1cb202bc72740c9802a055407740c380e2010400e8285114a01c4020801d002a06f423f8095002502d64a989550b122542009d2c90026172c1428409276a429c070921702f6030c5a583330169030e2048205016b198409c401d8186011c97080b5003a01c408480e50b8e03241a68ca481cb042402380c3053a005400e8095037a40ec1e783eb019f0ab443e40c9808e0e9406140b5821202d400e8fe8812700ec0b580e5012502d60848015008e030c05a801d1f85030e0848fb5003b00540c784c5008e01c404a80c3053a4bac00e86ef0f6a0afc7e484f70929030e00a8047008201f47d7804b1f5a09347db90b5176a3d82057c5550ca6033a023c0471f72010403890a7019602bc20480c3187e3a4436a8e49290646b4128851904ce072a061c0710082005405784090186583406440ef88ea131429d40c9886600c40aa906f197e41849da853520bd030e200906f197d02be0388409015e011c00a80410c1e404c06190a71f45030e00a860f0192008c02180f700ba1b5c7e1806702aa0c0421980c2815f04ac05780ee819308e4023801500e203240b08c950812523c809906f1ccd0586064804100e2032c0b08c3f0daa520c20491ad04a214441338e91039704ec2948e9682c301c4204801520de3faa095c04100e2429c065832681df00540238071202611d4262822129ba19ac37586ef229a1c747d6815b28b62054a6d81cf202a3eec32483bf09ee171c35f40c98192011c7dc40c980e2005402080cb214e4b34a2540af802a063c02381bd008201c474880cb01dd011e0238249021202bc02380150082009c846897106fe51a482f8fa30662142a057c0af02123faa057c015008e183c72d40479916))))) (q (q (q (ReplayFast.packedGroup 6 0x506c0a38d4a810f01d406380c30cde00742d08555000e021c0248c02810f031c061801d000e021c0db864f1a89033600e80070d6e3422061c007181e008c06140c7ac5216742758073000e34dc018801d000e1554061866f018e3424024c52b00921652063c031018e030e00e80071aae012c04dd0f70a224bea03ac0cf01ba026c03a90a70b0604ac733407586d2026c06e8075023a396c061807301ea38b2061c11d01c225c4619407581ba129400e818f019a01d40618e4880eb129403a80dd06d2063c06681bd003a157404a851909d60fbc46c8849038e1a3c08f881e819b06f404a947b036600742ae817e8137129400e855d056a026c0668361010a15540f08018819b037409881391c6e160c0668e4882730e9404d4131813601d41e283a51cdd026e03a809b06c230fc0398e37078a39ba04dc2b500ea026c1a885c306920f141ef409b81ba026c0de91af0b060334616409b81ba007404d8c2b28f6072204dc0dd031e129404a809b080251ec0d98842813701d41e28c3280eb037406783691cb601d48538583013604ae00e85a31862520c133877d1cb9026e03a8583025501d671d801d013601d472d855509d603ec24f930b026a385207dd48305ba58a203ac4a5003a157404a80fb1cce09b406681bd031e01d461f947b0a9503ee07d80f51cb903ee00e826d01f504ae01e80fb003a099c138949d1cde38ac70c812788fa06fa04dce4f0136033a08bc27101f700742d28b5b03761cda067c00719b5026e04d80cf01f6045c08ec01d023a389472491af0185047685385831c51045e04d818f037a03ec06784a5003a025408b8e49108206cca3d80c2822f429c72640fb86d2007413880cf01f6045c2c184f302ea39240f281830081045e00e8e370b4a0a749ed8e2c81f70074138818f0082396a046c16f0119033e00a8e43002a3a2c8538e61053a0254067409b803a005404d80fb1c623a2c1ae80731872120473940cd803a033471b8073040230fa066c0cd003a119c2758117185605d48e08442822f033400e807d235e51ecaa98e9a81f7033400e81f3094a157404a8e5b01c246bca3d8519036611441f7894881c3007413b80250efa30d2012c277004a57ca066c01d000e0d3c2ad8ceb17f21204670409b803a09dc003809b1cb6033466e80e117f253743768779000e17c2070c007002a33941a784eb03e600742ae825119da0fbc28984cb1441033606680dd802a3952066c01d0a3209dc72d8555031e06f40f984a50aba025406683ef0b3e252485981b328f630d2066c01d04ee1df204dc18f000e0104675818f0082005474581bd094a025403a8c3f28f602360d9884080eb00740c782010083007414e8b50803b026c02084eb01ba06f404d80750082033400e81f3012a03ec070801d03e6010403a809b022603740de83eb0119044e32d85c7081251142bc9369241a116c12c408d819a026c046816f00ea03740de8041012a045c4eb8113081206ca08bc65b0b8e51140d693688227210400e81f3019a026c07d825f011a05bc06e818510b609041228c4481f70074066804100ea03740de9483276a100421185c70225023602080cd00ea026c09a808d003e499c8d680dd037a00740f9809504be03ec32d89d707d6102411781b3038a247442d40fb8942026a070c4eb21560a1493385cb248222942be80e10cba126417d90eb0a4611b42fa833b287d037604d801d022e033407d807501ba315c78c843d074a169c78a895d1e490376066809b00ea025400e81f3022e03ec08d8175055a097c5cd811d1f7631f406e8fae823b0e840738c80822f03ec04d8041019a13ac8558c8b1f8e04d472d84091d86049c7f540fb813603348d78f230136010406691af00ea4ed400e84eb0802108c2ce8f19042e3c5204dc041002a03ec2b0809a81f706f403a80cd0082007407d85cb0b8e026ca41811387d615cc4eb85171165026e04d8109802a321207dc09b002a32140de8075019a010400a8095276a0d3415689d707d621f40608fb28137026c07d94dd0dda1b6400e8043211d03ee0578041003a0054204858b205d026e00a809b1fc903ae00a8f528137005402d809b1e3a01d40668041002a02540ed8fb2813719fc00e4075802a3f8c0208075019a026c0758fff19261024039947b215640447978ed10a863992075c09b008203ac07d8073191103ee066804101f633047ae840928f642ac82f8efd0a863a4a07dc0cd00820a7407d8c63235a1024a3d90ab02763d5c74d863d1c6903ee14e804109d600743fa86f10e76322420084231f8a1674a4f40eb81360334020903d194e0a748d6840928f642ac09d90371dc64f7c73b409b9fa20074012804109d6033403a809b202a03ac80880ef1cca17fc79793850856145c1fb40ef82ee4322075c4090081026e02080eb0812026a075c01d01cb009492f409b803a08fc01280cd20be0dfc0c1819503463bf203ac041081200547f18041019a01d47e280cb162a3fa47f68e591fa23b04a4a81470e1e506a03acfe90136010406680cb003a01d420080e5009603ac5da8cc081d7010406680cb1e42007401280950bfe0aeca3440e5803a3d0c73b8ca7006617fa03ac04109d6583403a8f43207a031c81f4075819a010427584230b3a583400e81f307de032c07280750a2e28dc2658f5d087a) (ReplayFast.packedGroup 6 0x42ac01e401f807a007c00c801d0196011c0bb820d235a3254622855527d64c2a023c03d0032032c01d801f003a0054807812b011d00f600f801d002a001c01e80471a7e359c60382511ad2167c33780491a9d011e00c803d003a001c1068047181a2fec2aa94012615011e02f8018807b007c00c801d002a001c1ed839b079a04bc2aa82ed01620f0c1e4847d1d3a1f2c1ef84170f6256dc1be808a803f006400e8007003e00f405a820d008e30341468bfa808f001c69b8073010d00f600f82b50032007400a800707b60e6c1e682ed0b860f0c09383c8803f006400a801f09ba0ad400c80150b8600f40c78461063100f600c803d05da01c201ec03d003201840bb804680c3007400a833d024e0bda023c095094a0ad42e181b3003a157404283df022e0c140a085d3122500f615a8550803f006485d801f08a2025425281b3056a007400a803d008e23ac65c85112906523c42688051091011e00f803d003205dc8d68c8a807b0064077829d003242ec00e8015007a065c79f403d803a00540df811708fa3b5a00fd0b9003300f40668047008203342528095003201cc20081b308a2210a00cc047019a00f400c801d00d201848a289b30b0605d400f826704be01d403e80e91da501f600e855d07de092410d885f0a323aca03ac01d2be63142030c0691d36018403a8c51022e311a03ac0750046010c07b814529b90186034801900c201d2034c047007a006403a801d08fa01a403e808d192a31642aa9544811b01d4023803d003211f4034807d032a00740468555053a030c07a8c5a811b01a4645407d9366160c133808d00fa31e42818c9e80fb007403e85111a41023600e8c950efa323a034c19500bb033c406404d808641ac00e4019819a00f400c84f1008e173421190a700ea00742ae804d00ba3a6c118803107ea1da4836953f283615540a38f3a80bb05d41e0845d2709013602380cd003a1574853801907de09442e68075006214442ff83f511ca1da483686450b3e314200cc03d019a011c252801d0aba02540268019214e01040d9824a808313ac09a401980ea0074026805d0aaa010400c806908a203d47d6406980ba006401e8041003a0134023947b03dd0066020801d00ba1554026803d008e157403e85a5053a01a433791bd00321f648868747089211f474d947b18b501a6020801d00ba155402680751f9201a422880f480d3017400e85a5019a00f402084eb009a011ca3d82b718cd01862d48c4480830174026803d019a0fac275804080bb01740268f2280bb01341f589d7007a033402e84eb099622c202ec18f009a00f40238075094a02547e48153011a047c8d68cc48083129400e89d700823eec7d6866f0c9e132c51390d9144901060c7801d008201843d94041934e0102026c04d008e00f42c1805d1edd0136026803d008e03348a2801f02ea13cc00e8fa921210176066804d008e00f40ba80e90039013601e80471366099c8a2801f009a57cc00e404da35e322a01ec069009a033403a8015007a02bc060805d003a005423384811ff5030600e801501d6403c039908d197100f6034804d008e01d400a803d01c203ac807913b203e3bd406093dc81c301a402680cd00ea005407081a91f65038600e801501c23cac0e88f3e81c300540398c84815f00547bb8f9d1e1601cc0d48c7280d3011c03a801d002a429c05780691f3a1adc7c340698046007400a80e100d2407a070c01d002a12042cf844b202d02be066804d002a01762b08108809b011c06680af214e0174070811d056a007400a825119722a84552804d1945047600a825118e5017602380af214e01d400a811d0086008c07b94dd0dda1b6402e81310ce6132c1228f9e826300540a98fc0823b01d402380af023a429c00e80151f3a417480f85b3029d047608e948304ce00547f3801d099619bc2d087c5002a3f0208ec047015e429c03a801d002a32ec63985a10a260ddc64c40af815e06f40238075003a005408e85931922520c095c2670efa3fea08ec12b015e063c03a85a9023904ae05783e90dd6443400e8555008e520c133909c823f063c07b8bfd29b9047600a801d1922326413883c50081033603880cd059e1c9c03a8047023a00742aa9545023d045e00e83c5022d047ea3d8306823b0b7c06680e1059d03d674d8539240903862d4807481bb129400e83a301ba155433785a103da0a2a066c0cd00ea0f7c183801d032a051c90280d18aaa1c9a066c4a5003a157406880f50b861754234848b01c213bc5498649003a15742528085019a0f7a070c01d0aba1294042801501c103d6063804681c30cf413d855502e1037600e855d03bd034625280470d0200742ae80c703bd033600e82710e4e00745b981bb0f95031e00a8b1505ad011e02380388137012c018809a810f0a7400e8007010e1a746844087803a169414e800707d21bc439d87df231a12f42958d44808f021c02340c3814e1132043c007010e005469840498aaa0122043c075000e021c12880c3018e2ffc00e85552b5a007400380e90d6e0342063c08700ea030c00382512802031c0669285019f1bac3b5909b0039031e043800704a22ffa061c00704a20074606802309d617fc68995cd21361da483680c3078204ec0b4941b19fd021e00380871a6d030e00380230bfe344c22e935f19fe)) (q (ReplayFast.packedGroup 6 0xc04019829728221b5c1ed80670e4a153405b812f001a08fc0fd404380820274021836901ba10341b48d4900d641bc19482c101ce084a021c36908fe010c0da939101bd06d637090ad2431027604e836881bb4b5416f409d81ba1034837833e80570c1c23f802b036a0b7c11681b7013a0d3a0dbc2df251e00f20dad59b06d1000600095d2836300041ad41ad800258520d4c0010715068e0008308832f00044d6419580024f820c8c0011605063e0008afe831300046114187800230920c2c0011be506060008de282ff00046d9417d8002363a0bdc0011b1505c60008d8882c300046bb4155800235e20a7c0011afd052e0008d80828b00046fa4143800237aa0a0c0011b2d04f60008d92827300046d0413180023652095c0011b3904a60008dca824f000457c411f8002360a08ec0011835045e0008dba821f00046dc410d80023052084c0011af504160008db6820700046d441018002367a07ec001198d03ee0008d8c81eb000470340ef80023792075c0011c1d03a60008dd681c300046da40dd8002043a06bc0011bcd033e0008daa819b000408240c780023722061c0011b4d03060008dcc816b00046be40b1800237c2057c0011bc102b60008db0814700046e9409b8002040204cc0011c0902560008dda812700046fb40918002382a047c0011bb102360008c16810f00046e3408580023712038c0011b7d01a60008e0c80c300046ea405f8002309a01ec05f008201ac00b803d00d204ec1ef8061002a06040be8115006e02b406a82ff00e209bc167802d27220f1437183910e3a0d8c3cc820b06c613142a281832a4901f61a7816d07850186020806b15ce01f403093690d810186340806080fb103402040758dc242b42dc407180be037a034c05f01be01a40208ae706d201c4911801480e301040358129253e0184360406980824a0405187fd00be01ac00b82cf01be0c1c01690a1081a082a01ec03d008101862eb806c80bf012c0f5804100d611a4393805d81ce0b52025cd490081011e1e484c50709010e20c8155069d010600082cc807b01ac23440398f420aca015c14305ee04f41ae401f84e6153a00ec5ab0033005420580190b3a169c7dd84f10845006620480191f76007433580011bc2170c00f8d95036600042e18da909e200ac6f185552a8a017c6bf402b8b8e253200fc0010b8636a4a3d820d1992585400f8de30cb6171c14a857f0a1a099c445401d803200747dd401f94ee153a00ec0011bb614ac0248de30b8e558c14a401980023784340866f0b8613ac6d484cb003206cc6ca818700de25546bf8441092d006600085c31b5213ac106801921b219f490986790eaa0c7c2ef8fad061e0c8200cc3eb13ae289a00ac2d70816001e6e88001802a0074000802b000e00641ed81d1052d006600080071a6e006400e803d0002026200cc00100320642000c041003e0004015801d007246bc0ba911b0c92010c13883de8087007401585a50aaa040c2b54039803e0f7c01c82ce80831024000c0191fd600647e1802b003a09c40158001003900e6015829d04860072015c0410056006401c8015065213ac0218e6302ee43d2021c041003200ac00f801d01363ff2020c02b0072005400c801d009610ac220804309d6429c0208fc300c201a44d980471876313402e8c7480d3018400a804b003a00e402190a7008213ac220801f04ce01a4023817501d101a6030802b003e006400e877d1949018600e855d002a00e40218055a14e0fbc275803529061004128804d80aa58a2021c01500961104215802b0072007c00c801d06ca144401883f90ee20c34adb826713660dec021948306dd012e0158015007202540268035235e07dc04792e70366012c275840104a258a407d843b092e0b4416d849b021a149c1de404d8056005400c804d09d6082a025c02b0032082a023c01d0aba0fbc01580190a223f0c04a81b3008e012c1aa884911b2070c40f404d80720054015801f003200742ae849d270a126c0bb86491f86429c28883ef066a011c0258c750b3e03f2025c02b003e006444b82f525860762023c02b003e006400e8c610d6e3d02015c015003a0134023804b0056007a02ec301005e098497b404d88d200e48538047009600e400a9185003e017402681ab006247d2026c04d008d0176288801c809b0f7c00e8277003e1df400e404788120b52021c57b003900f6025802a807300e400c8007081234ca015d0f701221dda00fc01900563faa00ac019002a3f8420480708033007c026803d003e0064252801d002a001c04a80431ace006c2cb8d128087007400f80430aaa4c2c023801d007a007c2ae8015000e017468694dd0dd61dac2d6405d80ba007400f8019041a165c74d405d807a00e2023c0470032044400e855500ba00f400f84a5002a001c04a801b19f6351c0b2859f036e144422a90b30c9e0e3c3364047808e007202ec03d003e010c00c801d002a001c0978d3f1a8608342aa930b19e500f600c90bb007a118402e801e807b006401e80cb2176007c02184a5003a005404a900f0aaa4c2c0498ecc807b005401e839f00c20bdc063801f002a00742cb831880c3005419e8195051e14ac25940478aaa098c00f403d803e037439383df003a155400c803b228a110493b801f0086007406b81b0803f007c00a82d70032) (q (ReplayFast.packedGroup 6 0x29e9c8919d233d027e127805d002e0c7204dc4f10411022e1f58a2c80bf03a4016925f0119011e03d815927221b9c8e3403d830a00940a2403b807600f4205804700be022c0478073018203a4046801301fa00b4a80858b0eee043c3b5828307ea14340d0408b8816030420580e900e6102c04680c700260bbc07e405f897e00ec019803d0816011c04d805f013e03f4030807b008e00f4205802d0116051407793ff014d022e288809b08ea4f5c3e58769011612141fc40a780e6061a04fc40b010f018401280e880bf017c048812301fa42ec85380fb010e08f40a1405f88ea027c049806900e6009402f80fd00f61d6a04fc09f014e02b600780fc814f42ec012817b1f8a19ec080409f87c61734ae6800f01fa059c0f494fd2391026e01e840b00ff00cc0514047807a102c01980a3007a102c26280c2807b00cc01e80470136131406640478066011c01e803b013a077a01ec041007a005c16f80470066037c10583b50e4e0b5485d80e30aaa01141b48307133a05243bb920509520ff201ec01705be011c019807b04160ed423a87270eb60b5200bc03d002d011e03f846900fe011c00b82df013e037c39382ef05a9011e01980a7008e00bc16740a7806601fc05680a710ae0cfc1bd82ef00b902b642c8328814f0b042628690813f42ec008409d82f2131419b407f808200ec25f872700df0b5436085c90a9a0f8c8e2803d05be011415a80ab00de0da408881e7034e069404f82e903fe2ed40f5406f807a1c1c16f403b8066130c01d840b014500ee2618033041500d6297803d06dd00ce206804c805f00ac01a87270066009c92f82d48057004401d92c908d1004685a802b059e07ac03880350022178416b401186d200d40388307028e1c9c1808013228a05d420689b3235e046c008820b05be11a411f802f0d8207343b0825f122d00be13380a7028e00bc180806d078e16bc2ba806f087e036437a873920da0b0c8ed922880df10ac05d402b806a01c403f8469050a06f401582d7083a004c920840d06d20c1c04e819303f201bc109409d814e00cc41386f520da4a4c105407f806a066401983c5056a01c40de802b05ae01fc04e957d06160d5442d881b047e03dc0d5409d806a01c40de802b05ae0ad41e2819900fe004c04e865b0aea103403686c0813b00d41e2803300e206f401582d7013a0ad40cc807f00b6191c1b68509076217bc196825b057a14c442d8573070502760de803300b60ad4750868500660ad402d8369031a206203fc5bf10da196c18590c706f101c685c801301c601fc099816f00e207d497440718026038c01a90ab02de49a422b954d04562e5422c820707d60c6c4f2838d1439010e03883370a9a010c147407f85ae010c1674035806a0f7a038c33d013a0f5201ac40b002703a40208035276a0a1400989b303b5004e0208035019602d401a80130266010420482852482030c09e80a300de023a009c041006a0a1400988a4809b10240204035806a031c01382492582030201ec06b008100d601a9483011900d60638041006a0a1c039810f011a03940604035808200d40618401007a00540208287009a171c2b9857507d6275c094808f0ca2043c28b8a28809b010402690b90812028c02084090366031c01a812906060f141a683eb011e16bc4a5404d850e043c0208035050e075c02685c70699013606383eb13ae04a406080b5048214ac180896d04ca27a201ec041006a42ac143840109d6075c08983eb018601340878129060202d201ac287021e04a40638241050e0104061808d078a097c42d85ab07d6171c09b4025804a00d406383f1025100d601a808c804b00d401e807104ee00943be811c804b00f40128071807a00d40d4848101ad00f68538035021a1adc0384035807a032401a8041081201cca418267235a155403f816b02aa05c40a7814b0b4a44ca03fc0c9006a010420480732906099c0698475015a040c0678e9b00fe5662069c0af1f86563409540ad819200d423a84c5015a17ac098807f049902b6a4182670efa035a01ec0412906099c0648555007a14dc1a6403d819201042048073235a04eca418267007a02b40698104807b0324219948304ce46b409d803d011d03262888041002a46b40b78177080200d400c84092906099c064817102c211f403f8d208193010401a8401003a520c1338555006246c2026c9d7111d00d60208401290600d42ae82812c1a0fbc064801509d60132064c041080258342cf855d29060a040cb80cb056a102403991ad0276099c02d85550ad21f4484980ad0422516c0d880c902e103760398040816f292c2da8a3e815b02b4320810480cf09cc063405d80660f7a025c6a72a1d00f627e95ec80670b7c01981eb007a012c020806b00a100f6025803d0856037c0ab838080a303cc06f403380660144220803d05bd014616f8041037a07cc01e876100d601748d68035290601441b48301111e0f14234405d80ba055c0a9834e80bb00cc01e805d093201040358ae703e610ac14485810a1a2f0c06f405d808207cc0358289008201ac0338ae703e600f43b0842b12360c041a786390aa500ce00a82df008200f4019815b0856017420692e3067d0176020806b00ba11a204bc15702b60e6a033c18b04d204ba006c0f7001a08a43cd86e100121be404b400d81ee) (ReplayFast.packedGroup 6 0xad400380ab033e0f8c27d81e5003201648e281e702ca042c15382e704ce0a0c1eb839721e20eaa016c013000e00b200cc001056a02ac0cf83e309f6016400c91c5289100b684b80de80531c9c2a682d4804b000419e854d051d007e0008013000e1674035808d003e0d7419e839b051e1fa4123401f8002001c035808d003e11d419f81e30709007e00380df000201ac046802100760bf200ec0070769006e2f480008033000403582a707b20bc2009c00101c6001c85c8042801f19443268fc48017194408c9152800f102c000c0070026157400580fd001e001c00980190aba0104000807f080211fc2e88fbb0a2219342d980b68033002c07e8041000201fc0398273003600642a781590209006e00580fd003203aa005c00100fe002c02080cb004a10248d6948301d603bc07a813b04ce0392009c041000201fc039800708fe002c00d80fd0026032c0488069030217443328fc51fea16ac328808a80370104000807f0802002c08a80070036007400f8267018e172c98e807721da00ec2be857f00a600b4286860b0c92184401485230bea50fc237842b0189007e0638041000201fc200800b022a00dc00385cb00ee2f5c132801f00530104039800108fe068a00fc02d0016022437090ad07e610ac06a90c50f5e222a00ec00f0301006e00d802d024a0104000807f00e6001c061800102b2022437286e30e761c7400e83cf011d0076047800102b201fc02d800b0166170466c841b1632087c163823b01b603fc38081271171006e1378128803316cc28880010c9a02f2003c0070002010427b807f0802108c2e38060800f010400580070196425c07e4007800e03f4012800b2176157400090b9027203bc23b85110b6e00ec00f400780ce45ca000c00700160004019801a8003001c00c8001003a00c40268028806301042e6809b001d00a600e80e90032003c00c804100520234005820d01b254043bb86df00623a6ca1a80ce8063043c9c8401d81d2002c020820d088213ac026803103024da424b801c80630134074801900161104018817f074e16ac9b480cf005204148cb808c8063002c220803126d20182018c019009a00a40058441008213ac24b820d03660fac4eb88b1117a2104255805f016100a602084b100150006003800122e60062000c001003100760d98131020602bc1588fba8033002c85580fc80170134005800700fe028c0208019003a03ec0bd8073004a15540aa804701f9007603f804100e60074219815f005204347c080e080533e040bf4019814602d403f804100e6004c07e80290866006200fc0e1012203bc21a8142803311d4025815500764f2a005c0410016006400985cb01fa00b400f84f3018203643bb803d011a540407440198016003c00e400b8032012402780550206053c0c08031010a03f48d781750b06023408b851907de097c84d82450c6a01e43b98919001602e491d4085809201540c08019009e02040ca40558032012402a94d9009e01040bf80d30199018e2d5807b228614844d190a30dba1b8428a850f27da0e6414c847b0db210bc8cf85db01f256aa02ac0490039013e133804f00aa03f44d988ab019d0156027827300c1013e1338103030226cc03380fc8093031c01e80490026017c07e4049802603f4024826f01ad012601e808d002603f48a186e50e76010412485210a1a0a5404982c901ad00f606e801f8186006600c801f029e00f4046802701d2497c08f403d823e0104200814f09d601340b8803d02f6004c07e80fb084604040d68122807b053c07d802501fa00b48c8401f808200640268171003e0944b14817d0b3a172c07d866f02f6012408f401f811a006408f801f002603f40d68548803f006408f800f01fa429c0cb812d021100660538019003e02b402a8040803f029c00c808d01ee03a400780fd214e00940428063007900660538019011a03a402780fd02a24cc40c2801f0129013e0188025030a497c0c04019814e013400c801d810e03f200cc15127221b8485695b100320104200847f0132063c0c88185012200740a893910dc2029403d86dd08f61dd437287df0e7614ac87b829b009e49b43f2850f084a02fc10f86fe80330104200847f0031029e020847f0236029c200812b0033010400c80ee82570104053840109d6108c02680a30082004c07e8151014e1004080804d09d6048c07584cb0449048e020859d002603f49c886e30e3a1b943db8401011e06f426583cf0cde074c35180f10c5611c42398427089e0cbc191867d144d029e00980fd02a2023499880f7014e025208dc01301fa01042e5962901b24cc4046410f827e055c0a040d98b96013405884eb002603f40a2809b0372024c86c919481831b7c3b5887528ae1434215857d26ce127203fc07f011a03a408d80fd018201ecacf958a8183023408d80fd01d20364087812914f61b743ba80c081b3010403081230b8e046c07e808d01d204a4095828301b2031a060d501018104ae0b183ca8247023c03f811b01fa0234261847500421a5c094411d89a6540208dc0e900260094030411388ea1a5a086c4750aaa01ec01691c72b3e101c3738769011215941fc41018b8e026a079c66f137903962dd8524811b0b7c205808c81b30bbc06040d3a3320612066c0730311032617782a0817707f40ce82ef0325)))) (q (q (ReplayFast.packedGroup 5 0xe60b98001007211040e64039802e023400080270007005c0468033003a01b4001925f0655002600b808d008a00e485d8009244e039c1ed4009801202ea01dc00900a100e60048106806f00242e1402d8012081a015c009085900a600482aa800700247dd40018002002400140258142000200fc0570001007600485d6803700241d1401980120e7a00ac00907d5003e0048468801707f4004c00108161c9c16a800100d602342c58015000207ac2ae800f006601ac046800b004201ec004820b05aa1c9c18382d90596540423e87770ef61b7c8a687470f6a15642ab801905ae0534044801b0d8213ec037401b80160ad433784c30152454c25a827d0c96111c1f64019800201ac046872705aa54043bb876b001e00cc105800b004213bc0cd84030d820fcc337842b092e232a007c007001d00561da90970015004e215800d82760e02005c0010816037c853800b006600241da820b060e07ac00695a6801f00a4000400d81a254fa005c2b50056037a004c007001e037c000800b000e00242b1803300260da416b86c10a5a082a004c001001601ac0468021001e001c1ef8413066e006c01c808324da4cc400680f70f361b8428682a100121b6437c828300ca214a005c001001605b40038019033e0f7c0358403066e055c417400b803a0064000800707be003c0cf801503061c9c00f800b05ad007e0008007035e082a00ec00700261b0200cc013000e1b0400094f3003a1034000800700260064035808d00420f7c012811302f100763b3800080330004206863e802b104404b83c8801f0004003800f0502038c00e851100e20fbc009806b0b9e005400c8492803b001c03883b4801f0004071800700e2004c9b1801d02d6007c1d683af072e0eac0079570803f000400e816b0276001c071801326c60f7c288838705ae1b04167836909a2163200ec001000e038c038801326c619941ef91ed081a0fbc1da84ff0c7e0e1c2888a58803316cc2d38404802b000400980070656153413f40138002004c2768135002a067c0b491d4802b000400a8007044e005400c401ba12e006a00ac001002613b415a8007024201ac046802b0b9249049b4865b24362e541ef8a9304ce0a0c215850d0276154c03e83c9001a0672009c001000e01ac04680150b92004c019819f07c613ec0f2813b02ca0f7c00f8397080a0edc38383aa8027000400a85c90026001c1138019a12e007200ac001081a001c00980df003200b4000800700d6023400a803100ea4d52018c007059d00b60038019004a0004035808d000e0064013802d003a0a0c0bc8337013a11d40ac820f24d90066000802d0026) (q (ReplayFast.packedGroup 4 0xf7c137842b0aa61484014803a8017027c00d83d307a2002c195403f800e196c0018011007e027c1dd832b007a09fa01fc4bb008200fc021c05d006a00cc1bd4041800600440198384807f12ec019833f007a0b02000c007000100de02e83c8805300dc046400b80c6002a012c0290049005e00b92c0800b0014007403d85de002a01dc003082500d601980348073000c1b4402f80060d92015c003069d006e001834a8033000c00840178492002e003800e800b0e9c1e4400385aa003c0018001059e00bc00182cf00ba009c002925f07b5001600182cf00ba001400592270192064a005c00500060b3c02e800b0b16006a002c003059e017400b80050bca0f7a002c01700060494167805d000a11fc01f8021010202cc37286dd0dc21d643ba86d9215a088ca0883f310ea08e4078842b0a1a180c944883107be105c17f83c504de0e541c8939728a218ec2808436802f006c00182cf00ba00fc02d8403005654044618777043a1b7c13384d8800b001400182cf00ba0084915800985de0cf2002c003059e01740108019023a006a001c017011a00040138003022200e485d8017011a009c004803f008a13ec1ef803d23760014201846b088a00ec1fe87770dbe022406f403d802e0234013804508560fcc3b4877528a2005c046920b0055) (ReplayFast.packedGroup 3 0x12641ef887110e621ec41584a702ba00ba012c0250015007e0058007003e00969b4801c802b003c013801b07be09bc00585750052017404f8043005a005407983d4803f00cc21c844f003e0cbc19980ed0049009e00380188037006c0148007006d006e0138007002f0f6c00b82968017002c0038003002200fc27693270856486c286857f04ce227406f400b801606f4003800f07be0f1400a88b70e5216ac195400b800e006c286800b0006003c00883df059e00cc01a838504de148200dc03f0af1002e00584eb0016129403684ed09de0c72005c0070006004406f800f07be09bc25d803f0af214340059327001e))) (q (ReplayFast.packedGroup 2 0x2c00284eb09da0072002c033000e00940068005172a128486c8014800b009c00d8007005201740028012801b001c00780270036003413783de801b001c013801b004a10ac00f800d1729007e013801b000e0094215801f094204ec5a086e1215a00841f9401f8016001c013801b003e0094019857521b2) (q (ReplayFast.packedGroup 1 0xac0118016800b0014005800700ba00340078009051d003600392230071002e003800d0016037a006c03100520b5401e87268017006400040058002) (ReplayFast.packedGroup 0 0x3800100060044005805d000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34303 : (runProg 6 (evenMask 217) (s34303,get4 s34303 0) p34303).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1366 := (m.upC 26 0 [27, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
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
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4673 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5934 := (m.poolC false [46] [24, 58] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 20] [24] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 20] [24] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 20] [58] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6117 := (m.poolC false [6, 20] [24] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 20] [58] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [58] 0 0 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6163 := (m.poolC false [6, 54] [58] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6181 := (m.poolC false [9, 20] [24] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 29] [58] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [58] 0 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6227 := (m.poolC false [9, 54] [58] 0 0 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6259 := (m.poolC false [12, 34] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6297 := (m.poolC false [15, 20] [24] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 20] [58] 0 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 20] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 54] [58] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6413 := (m.poolC false [20, 34] [24] 0 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6429 := (m.poolC false [20, 46] [24] 0 0 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6443 := (m.poolC false [20, 54] [58] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 46] [58] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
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
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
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
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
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
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h34 h36 h38 h52 h72 h85 h94 h98 h99 h103 h108 h119
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u102 := (R u103 (R u101 Z1889 101) 103)
  have u97 := (R u103 (R u101 Z1894 101) 103)
  have u109 := (R u103 (R u101 Z1895 101) 103)
  have u117 := (R u103 (R u101 Z1896 101) 103)
  have u69 := (R u103 (R u101 Z1897 101) 103)
  have u39 := (R u103 Z1958 103)
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s34303 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3880,(R (R Z7658 u99 99) u119 119),(R u1 Z3 1)⟩,⟨Z908,Z5655,Z908,Z908⟩,⟨(R u108 Z1862 108),(R Z6720 u94 94),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u57 Z2950 57),Z7160,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z247,(R (R Z4819 u8 8) u72 72),Z247,Z247⟩,⟨Z1133,Z5954,Z1133,Z1133⟩,⟨Z2335,(R (R (R Z6809 u21 21) u85 85) u99 99),Z2335,Z2335⟩,⟨Z3264,Z7269,Z3264,Z3264⟩⟩,⟨⟨(R Z590 u44 44),Z4946,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1324,Z6158,Z1324,Z1324⟩,⟨(R u57 Z2490 57),Z6932,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3432,(R (R Z7398 u21 21) u85 85),Z3432,Z3432⟩⟩,⟨⟨(R Z723 u94 94),(R Z5375 u36 36),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1511,(R (R Z6419 u21 21) u85 85),Z1511,Z1511⟩,⟨(R (R Z2804 u102 102) u117 117),(R Z7042 u94 94),(R (R Z2804 u102 102) u117 117),(R (R Z2804 u102 102) u117 117)⟩,⟨Z3661,(R Z7519 u94 94),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4746 u8 8) u72 72),(R Z7724 u94 94),(R u1 Z36 1)⟩,⟨Z934,Z5732,Z934,Z934⟩,⟨Z2054,Z6743,Z2054,Z2054⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7185,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R (R Z347 u69 69) u72 72),(R (R Z4838 u8 8) u72 72),(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨(R Z1169 u21 21),Z6005,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R (R Z2379 u102 102) u109 109),(R Z6848 u99 99),(R (R Z2379 u102 102) u109 109),(R (R Z2379 u102 102) u109 109)⟩,⟨Z3288,Z7301,Z3288,Z3288⟩⟩,⟨⟨Z618,Z5111,Z618,Z618⟩,⟨(R u91 Z1380 91),Z6201,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R (R Z2590 u98 98) u116 116),Z6954,(R (R Z2590 u98 98) u116 116),(R (R Z2590 u98 98) u116 116)⟩,⟨Z3477,(R (R Z7420 u21 21) u85 85),Z3477,Z3477⟩⟩,⟨⟨Z753,Z5412,Z753,Z753⟩,⟨(R u27 Z1566 27),Z6482,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2861,(R Z7066 u119 119),Z2861,Z2861⟩,⟨Z3722,Z7558,Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4773 u8 8) u72 72),(R (R Z7796 u99 99) u119 119),Z88⟩,⟨(R u52 Z1002 52),(R Z5776 u36 36),(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R u108 Z2156 108),Z6765,(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u121 Z3132 121),Z7207,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z481,(R (R (R Z4862 u8 8) u36 36) u72 72),Z481,Z481⟩,⟨Z1219,(R (R Z6049 u21 21) u85 85),Z1219,Z1219⟩,⟨Z2437,(R Z6881 u119 119),Z2437,Z2437⟩,⟨Z3315,(R (R Z7329 u21 21) u85 85),Z3315,Z3315⟩⟩,⟨⟨Z674,Z5197,Z674,Z674⟩,⟨(R u27 Z1397 27),Z6270,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u52 Z2654 52),Z6979,(R u52 Z2654 52),(R u52 Z2654 52)⟩,⟨Z3572,(R Z7456 u99 99),Z3572,Z3572⟩⟩,⟨⟨Z781,(R Z5468 u36 36),Z781,Z781⟩,⟨Z1614,(R Z6590 u99 99),Z1614,Z1614⟩,⟨(R u52 Z2877 52),Z7089,(R u52 Z2877 52),(R u52 Z2877 52)⟩,⟨Z3764,(R (R (R Z7582 u21 21) u85 85) u94 94),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R (R Z4795 u8 8) u72 72),(R Z7848 u119 119),(R (R Z164 u8 8) u36 36)⟩,⟨(R Z1039 u116 116),Z5851,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u108 Z2266 108),Z6788,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R Z3206 u94 94),Z7232,(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨(R u27 Z532 27),(R (R Z4887 u8 8) u72 72),(R u27 Z532 27),(R u27 Z532 27)⟩,⟨(R Z1248 u72 72),Z6092,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2465,(R Z6908 u99 99),Z2465,Z2465⟩,⟨Z3375,(R Z7365 u99 99),Z3375,Z3375⟩⟩,⟨⟨Z690,Z5333,Z690,Z690⟩,⟨(R u91 Z1429 91),Z6354,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2760,Z7015,Z2760,Z2760⟩,⟨Z3615,(R (R Z7489 u21 21) u85 85),Z3615,Z3615⟩⟩,⟨⟨(R Z825 u72 72),Z5591,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1651,Z6626,Z1651,Z1651⟩,⟨(R u121 Z2932 121),Z7113,(R u121 Z2932 121),(R u121 Z2932 121)⟩,⟨Z3830,(R (R Z7618 u21 21) u85 85),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3886,(R Z7665 u119 119),(R u1 Z9 1)⟩,⟨Z914,Z5661,Z914,Z914⟩,⟨(R u103 (R u101 Z1986 101) 103),Z6726,(R u103 (R u101 Z1986 101) 103),(R u103 (R u101 Z1986 101) 103)⟩,⟨(R u121 Z2973 121),Z7166,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z272 u38 38),(R (R Z4823 u8 8) u72 72),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R (R Z1142 u85 85) u94 94),Z5962,(R (R Z1142 u85 85) u94 94),(R (R Z1142 u85 85) u94 94)⟩,⟨Z2348,(R (R Z6815 u21 21) u85 85),Z2348,Z2348⟩,⟨Z3268,Z7280,Z3268,Z3268⟩⟩,⟨⟨Z596,Z5043,Z596,Z596⟩,⟨Z1353,(R Z6163 u119 119),Z1353,Z1353⟩,⟨(R u121 Z2529 121),(R Z6937 u99 99),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3439,Z7403,Z3439,Z3439⟩⟩,⟨⟨Z729,(R Z5379 u36 36),Z729,Z729⟩,⟨Z1517,(R (R Z6430 u21 21) u85 85),Z1517,Z1517⟩,⟨Z2811,Z7048,Z2811,Z2811⟩,⟨Z3668,(R Z7534 u99 99),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4752 u8 8) u72 72),(R Z7773 u99 99),(R u1 Z40 1)⟩,⟨(R u27 Z947 27),Z5741,(R u27 Z947 27),(R u27 Z947 27)⟩,⟨(R u121 Z2106 121),Z6748,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7190,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u1 Z417 1),(R (R Z4845 u8 8) u72 72),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R Z1195 u85 85),(R Z6022 u119 119),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2389,(R Z6855 u99 99),Z2389,Z2389⟩,⟨Z3295,(R Z7309 u94 94),Z3295,Z3295⟩⟩,⟨⟨Z642,Z5144,Z642,Z642⟩,⟨(R u91 Z1384 91),Z6209,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u52 Z2597 52),(R (R Z6959 u21 21) u85 85),(R u52 Z2597 52),(R u52 Z2597 52)⟩,⟨Z3527,Z7426,Z3527,Z3527⟩⟩,⟨⟨Z760,Z5425,Z760,Z760⟩,⟨(R u91 Z1580 91),(R (R Z6497 u94 94) u99 99),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u52 Z2865 52),Z7070,(R u52 Z2865 52),(R u52 Z2865 52)⟩,⟨Z3745,Z7565,Z3745,Z3745⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4778 u8 8) u72 72),Z7807,(R u1 Z100 1)⟩,⟨(R u52 Z1008 52),(R Z5783 u36 36),(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨Z2188,(R Z6770 u99 99),Z2188,Z2188⟩,⟨Z3158,(R Z7213 u119 119),Z3158,Z3158⟩⟩,⟨⟨Z497,(R (R (R Z4866 u8 8) u36 36) u72 72),Z497,Z497⟩,⟨(R Z1226 u8 8),Z6054,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z2444,Z6889,Z2444,Z2444⟩,⟨Z3321,(R Z7334 u99 99),Z3321,Z3321⟩⟩,⟨⟨Z678,Z5262,Z678,Z678⟩,⟨(R u27 Z1401 27),Z6296,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u52 Z2662 52),(R Z6989 u94 94),(R u52 Z2662 52),(R u52 Z2662 52)⟩,⟨Z3578,Z7465,Z3578,Z3578⟩⟩,⟨⟨(R Z798 u8 8),Z5494,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1622,Z6605,Z1622,Z1622⟩,⟨Z2900,(R (R Z7095 u21 21) u85 85),Z2900,Z2900⟩,⟨Z3809,(R (R (R Z7587 u21 21) u85 85) u94 94),Z3809,Z3809⟩⟩⟩,⟨⟨⟨Z177,(R (R Z4800 u8 8) u72 72),Z177,Z177⟩,⟨Z1106,Z5858,Z1106,Z1106⟩,⟨(R u108 Z2270 108),(R (R Z6793 u21 21) u85 85),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R Z3210 u94 94),(R (R Z7239 u94 94) u99 99),(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩,⟨⟨(R u91 Z554 91),(R (R Z4892 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R Z1252 u72 72),Z6100,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2471,Z6914,Z2471,Z2471⟩,⟨Z3382,Z7371,Z3382,Z3382⟩⟩,⟨⟨Z701,Z5339,Z701,Z701⟩,⟨(R (R Z1495 u85 85) u94 94),Z6378,(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨(R Z2776 u38 38),Z7026,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3632,(R (R Z7495 u21 21) u85 85),Z3632,Z3632⟩⟩,⟨⟨(R Z829 u72 72),Z5603,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R Z1655 u94 94),Z6664,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u121 Z2936 121),(R Z7122 u94 94),(R u121 Z2936 121),(R u121 Z2936 121)⟩,⟨Z3839,(R (R Z7624 u21 21) u85 85),Z3839,Z3839⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4657,Z7679,(R u65 Z19 65)⟩,⟨Z922,(R Z5670 u36 36),Z922,Z922⟩,⟨Z2011,Z6731,Z2011,Z2011⟩,⟨(R u121 Z2977 121),Z7173,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z4828 u8 8) u36 36) u72 72),(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨(R (R Z1146 u85 85) u94 94),Z5974,(R (R Z1146 u85 85) u94 94),(R (R Z1146 u85 85) u94 94)⟩,⟨(R Z2354 u38 38),Z6823,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3273,(R Z7285 u119 119),Z3273,Z3273⟩⟩,⟨⟨(R u108 Z604 108),Z5066,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1357,(R (R Z6181 u21 21) u85 85),Z1357,Z1357⟩,⟨(R u52 (R u34 Z2553 34) 52),Z6943,(R u52 (R u34 Z2553 34) 52),(R u52 (R u34 Z2553 34) 52)⟩,⟨Z3446,(R Z7409 u119 119),Z3446,Z3446⟩⟩,⟨⟨Z735,Z5401,Z735,Z735⟩,⟨Z1521,(R (R (R Z6442 u21 21) u85 85) u119 119),Z1521,Z1521⟩,⟨Z2821,Z7054,Z2821,Z2821⟩,⟨Z3691,Z7541,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),(R (R Z4759 u8 8) u72 72),(R Z7784 u99 99),(R u34 (R u1 Z44 1) 34)⟩,⟨(R u91 Z971 91),Z5750,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u34 Z2134 34),Z6752,(R u34 Z2134 34),(R u34 Z2134 34)⟩,⟨(R u108 Z3097 108),Z7196,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨Z455,(R (R Z4852 u8 8) u72 72),Z455,Z455⟩,⟨(R Z1199 u119 119),Z6031,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z2398,(R Z6861 u119 119),Z2398,Z2398⟩,⟨Z3302,Z7317,Z3302,Z3302⟩⟩,⟨⟨(R Z665 u69 69),Z5158,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1389 91),(R Z6226 u119 119),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R (R Z2642 u116 116) u119 119),(R (R Z6965 u21 21) u85 85),(R (R Z2642 u116 116) u119 119),(R (R Z2642 u116 116) u119 119)⟩,⟨Z3536,(R Z7432 u119 119),Z3536,Z3536⟩⟩,⟨⟨Z771,Z5437,Z771,Z771⟩,⟨(R u91 Z1590 91),(R (R Z6526 u94 94) u119 119),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2869,Z7077,Z2869,Z2869⟩,⟨Z3750,(R (R Z7570 u21 21) u85 85),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4782 u8 8) u72 72),(R Z7815 u119 119),(R u65 Z115 65)⟩,⟨Z1021,Z5805,Z1021,Z1021⟩,⟨(R u108 Z2251 108),(R Z6777 u119 119),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨Z3174,(R (R (R Z7218 u21 21) u85 85) u99 99),Z3174,Z3174⟩⟩,⟨⟨Z507,(R (R Z4876 u8 8) u72 72),Z507,Z507⟩,⟨Z1231,(R Z6066 u99 99),Z1231,Z1231⟩,⟨Z2451,(R Z6899 u119 119),Z2451,Z2451⟩,⟨Z3337,Z7340,Z3337,Z3337⟩⟩,⟨⟨Z682,Z5293,Z682,Z682⟩,⟨(R u91 Z1421 91),(R (R Z6300 u21 21) u85 85),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u52 (R Z2672 u36 36) 52),(R Z7004 u99 99),(R u52 (R Z2672 u36 36) 52),(R u52 (R Z2672 u36 36) 52)⟩,⟨Z3593,Z7476,Z3593,Z3593⟩⟩,⟨⟨(R Z802 u8 8),Z5521,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1628,Z6609,Z1628,Z1628⟩,⟨(R (R Z2907 u116 116) u119 119),(R (R Z7101 u21 21) u85 85),(R (R Z2907 u116 116) u119 119),(R (R Z2907 u116 116) u119 119)⟩,⟨Z3814,(R (R (R Z7602 u21 21) u85 85) u99 99),Z3814,Z3814⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R Z4805 u8 8) u72 72),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1110,Z5863,Z1110,Z1110⟩,⟨(R u108 Z2274 108),Z6798,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3231,(R Z7257 u99 99),Z3231,Z3231⟩⟩,⟨⟨Z565,(R (R Z4896 u8 8) u72 72),Z565,Z565⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6113,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2475,(R (R Z6919 u21 21) u85 85),Z2475,Z2475⟩,⟨Z3388,Z7376,Z3388,Z3388⟩⟩,⟨⟨Z708,Z5350,Z708,Z708⟩,⟨Z1502,(R (R Z6402 u21 21) u85 85),Z1502,Z1502⟩,⟨Z2790,(R Z7034 u119 119),Z2790,Z2790⟩,⟨Z3639,(R (R Z7500 u21 21) u85 85),Z3639,Z3639⟩⟩,⟨⟨(R Z878 u85 85),(R Z5611 u36 36),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),(R Z6704 u119 119),(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38)⟩,⟨(R u121 Z2940 121),(R Z7140 u99 99),(R u121 Z2940 121),(R u121 Z2940 121)⟩,⟨Z3858,(R (R (R Z7632 u21 21) u85 85) u119 119),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4735 u8 8) u72 72),(R (R (R Z7703 u94 94) u99 99) u119 119),(R u65 Z26 65)⟩,⟨Z930,(R Z5711 u36 36),Z930,Z930⟩,⟨(R (R (R Z2035 u8 8) u38 38) u39 39),(R Z6737 u94 94),(R (R (R Z2035 u8 8) u38 38) u39 39),(R (R (R Z2035 u8 8) u38 38) u39 39)⟩,⟨(R u121 Z2982 121),(R Z7177 u94 94),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R (R Z4833 u8 8) u72 72),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1155,(R Z5985 u94 94),Z1155,Z1155⟩,⟨Z2374,(R Z6833 u94 94),Z2374,Z2374⟩,⟨Z3279,Z7293,Z3279,Z3279⟩⟩,⟨⟨(R u108 Z609 108),Z5082,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u27 Z1376 27),(R Z6190 u94 94),(R u27 Z1376 27),(R u27 Z1376 27)⟩,⟨(R u34 Z2560 34),(R Z6948 u94 94),(R u34 Z2560 34),(R u34 Z2560 34)⟩,⟨Z3469,(R (R (R Z7414 u21 21) u85 85) u99 99),Z3469,Z3469⟩⟩,⟨⟨Z745,Z5407,Z745,Z745⟩,⟨(R u27 Z1558 27),(R Z6459 u99 99),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2830 u39 39),(R Z7059 u99 99),(R Z2830 u39 39),(R Z2830 u39 39)⟩,⟨Z3708,Z7552,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4766 u8 8) u72 72),(R (R Z7789 u99 99) u119 119),(R u65 Z64 65)⟩,⟨Z989,(R Z5769 u36 36),Z989,Z989⟩,⟨(R u108 Z2144 108),Z6758,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u57 Z3110 57),Z7201,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z471,(R (R Z4856 u8 8) u72 72),Z471,Z471⟩,⟨Z1206,Z6042,Z1206,Z1206⟩,⟨(R Z2406 u39 39),(R Z6872 u119 119),(R Z2406 u39 39),(R Z2406 u39 39)⟩,⟨Z3306,(R (R (R Z7323 u21 21) u85 85) u99 99),Z3306,Z3306⟩⟩,⟨⟨(R (R Z670 u69 69) u109 109),Z5174,(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,⟨(R u91 Z1393 91),(R Z6249 u94 94),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u52 Z2648 52),(R (R Z6970 u21 21) u85 85),(R u52 Z2648 52),(R u52 Z2648 52)⟩,⟨Z3546,(R Z7441 u94 94),Z3546,Z3546⟩⟩,⟨⟨Z775,Z5458,Z775,Z775⟩,⟨(R u91 Z1597 91),(R Z6571 u99 99),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2873,(R (R Z7082 u21 21) u85 85),Z2873,Z2873⟩,⟨Z3757,(R (R (R Z7576 u21 21) u85 85) u119 119),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4787 u8 8) u72 72),Z7836,(R u65 Z126 65)⟩,⟨Z1032,Z5841,Z1032,Z1032⟩,⟨(R u108 Z2260 108),Z6781,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨Z3192,(R (R Z7224 u21 21) u85 85),Z3192,Z3192⟩⟩,⟨⟨Z511,(R (R Z4883 u8 8) u72 72),Z511,Z511⟩,⟨Z1238,Z6078,Z1238,Z1238⟩,⟨(R Z2461 u44 44),Z6903,(R Z2461 u44 44),(R Z2461 u44 44)⟩,⟨Z3353,(R Z7350 u94 94),Z3353,Z3353⟩⟩,⟨⟨Z686,Z5309,Z686,Z686⟩,⟨(R u91 Z1425 91),Z6338,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u37 Z2714 37),Z7010,(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3603,(R Z7481 u119 119),Z3603,Z3603⟩⟩,⟨⟨Z813,Z5568,Z813,Z813⟩,⟨Z1641,(R Z6621 u119 119),Z1641,Z1641⟩,⟨(R Z2911 u116 116),(R (R Z7106 u21 21) u85 85),(R Z2911 u116 116),(R Z2911 u116 116)⟩,⟨Z3820,(R (R Z7607 u21 21) u85 85),Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R Z193 u72 72),(R (R Z4811 u8 8) u72 72),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1114,Z5871,Z1114,Z1114⟩,⟨(R u37 Z2287 37),(R Z6804 u119 119),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R Z3258 u119 119),(R (R Z7263 u99 99) u119 119),(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨Z579,(R (R Z4900 u8 8) u72 72),Z579,Z579⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z6119 u21 21) u85 85),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2479 108),Z6924,(R u108 Z2479 108),(R u108 Z2479 108)⟩,⟨Z3415,(R Z7390 u119 119),Z3415,Z3415⟩⟩,⟨⟨(R Z718 u94 94),Z5366,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1507,(R (R (R Z6413 u21 21) u85 85) u99 99),Z1507,Z1507⟩,⟨(R (R Z2800 u102 102) u117 117),Z7038,(R (R Z2800 u102 102) u117 117),(R (R Z2800 u102 102) u117 117)⟩,⟨Z3645,Z7507,Z3645,Z3645⟩⟩,⟨⟨Z898,Z5640,Z898,Z898⟩,⟨(R (R u34 (R Z1737 u33 33) 34) u38 38),Z6714,(R (R u34 (R Z1737 u33 33) 34) u38 38),(R (R u34 (R Z1737 u33 33) 34) u38 38)⟩,⟨(R u121 Z2944 121),Z7146,(R u121 Z2944 121),(R u121 Z2944 121)⟩,⟨Z3866,(R Z7652 u99 99),Z3866,Z3866⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3881,Z7661,(R u1 Z4 1)⟩,⟨Z909,Z5656,Z909,Z909⟩,⟨(R (R (R Z1867 u98 98) u99 99) u116 116),(R Z6722 u99 99),(R (R (R Z1867 u98 98) u99 99) u116 116),(R (R (R Z1867 u98 98) u99 99) u116 116)⟩,⟨(R u57 Z2954 57),(R Z7161 u119 119),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R (R Z4820 u8 8) u72 72),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1134,Z5955,Z1134,Z1134⟩,⟨Z2336,(R (R Z6810 u21 21) u85 85),Z2336,Z2336⟩,⟨Z3265,(R Z7270 u119 119),Z3265,Z3265⟩⟩,⟨⟨(R Z591 u44 44),Z5011,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1330,Z6159,Z1330,Z1330⟩,⟨(R u57 Z2506 57),(R (R Z6933 u21 21) u85 85),(R u57 Z2506 57),(R u57 Z2506 57)⟩,⟨Z3433,Z7399,Z3433,Z3433⟩⟩,⟨⟨Z724,(R Z5376 u36 36),Z724,Z724⟩,⟨Z1513,(R (R Z6420 u21 21) u85 85),Z1513,Z1513⟩,⟨Z2807,(R Z7044 u99 99),Z2807,Z2807⟩,⟨Z3663,(R (R Z7520 u94 94) u119 119),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4747 u8 8) u72 72),(R (R Z7730 u94 94) u119 119),(R u1 Z37 1)⟩,⟨Z935,Z5734,Z935,Z935⟩,⟨(R (R Z2063 u72 72) u102 102),Z6745,(R (R Z2063 u72 72) u102 102),(R (R Z2063 u72 72) u102 102)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7186 u119 119),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z406,(R (R (R Z4839 u8 8) u36 36) u72 72),Z406,Z406⟩,⟨(R Z1170 u21 21),Z6006,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R (R Z2380 u102 102) u109 109),(R Z6850 u99 99),(R (R Z2380 u102 102) u109 109),(R (R Z2380 u102 102) u109 109)⟩,⟨Z3289,Z7304,Z3289,Z3289⟩⟩,⟨⟨Z622,Z5116,Z622,Z622⟩,⟨(R u91 Z1381 91),Z6202,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R Z2591 u98 98) u116 116),Z6956,(R (R Z2591 u98 98) u116 116),(R (R Z2591 u98 98) u116 116)⟩,⟨Z3483,(R (R (R Z7421 u21 21) u85 85) u119 119),Z3483,Z3483⟩⟩,⟨⟨Z754,Z5415,Z754,Z754⟩,⟨(R u27 Z1570 27),(R Z6486 u119 119),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2862,Z7067,Z2862,Z2862⟩,⟨Z3724,(R Z7559 u119 119),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z4774 u8 8) u36 36) u72 72),Z7803,(R u1 Z89 1)⟩,⟨(R u52 Z1004 52),(R Z5778 u36 36),(R u52 Z1004 52),(R u52 Z1004 52)⟩,⟨(R Z2168 u98 98),(R (R Z6766 u21 21) u85 85),(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u121 Z3138 121),Z7209,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z482,(R (R (R Z4863 u8 8) u36 36) u72 72),Z482,Z482⟩,⟨Z1223,(R (R Z6050 u21 21) u85 85),Z1223,Z1223⟩,⟨Z2438,Z6882,Z2438,Z2438⟩,⟨Z3316,(R (R (R Z7330 u21 21) u85 85) u119 119),Z3316,Z3316⟩⟩,⟨⟨Z675,Z5218,Z675,Z675⟩,⟨(R u27 Z1398 27),Z6273,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u52 Z2656 52),(R Z6980 u119 119),(R u52 Z2656 52),(R u52 Z2656 52)⟩,⟨Z3574,(R Z7458 u99 99),Z3574,Z3574⟩⟩,⟨⟨Z784,Z5474,Z784,Z784⟩,⟨Z1617,(R Z6591 u99 99),Z1617,Z1617⟩,⟨(R u52 Z2878 52),Z7090,(R u52 Z2878 52),(R u52 Z2878 52)⟩,⟨Z3793,(R (R (R Z7583 u21 21) u85 85) u94 94),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z4796 u8 8) u72 72),(R Z7852 u119 119),(R Z165 u36 36)⟩,⟨(R Z1040 u116 116),Z5853,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u108 Z2267 108),Z6790,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R Z3207 u94 94),Z7233,(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨Z534,(R (R Z4888 u8 8) u72 72),Z534,Z534⟩,⟨Z1249,(R Z6094 u119 119),Z1249,Z1249⟩,⟨(R u108 Z2466 108),Z6909,(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨Z3376,(R Z7367 u99 99),Z3376,Z3376⟩⟩,⟨⟨Z691,Z5334,Z691,Z691⟩,⟨Z1447,(R Z6358 u94 94),Z1447,Z1447⟩,⟨Z2762,Z7022,Z2762,Z2762⟩,⟨Z3616,(R (R (R Z7490 u21 21) u85 85) u94 94),Z3616,Z3616⟩⟩,⟨⟨Z826,Z5596,Z826,Z826⟩,⟨Z1652,Z6627,Z1652,Z1652⟩,⟨(R u121 Z2933 121),Z7115,(R u121 Z2933 121),(R u121 Z2933 121)⟩,⟨Z3833,(R (R Z7620 u21 21) u85 85),Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3888,Z7673,(R u1 Z10 1)⟩,⟨Z918,Z5662,Z918,Z918⟩,⟨(R u103 (R u101 Z1988 101) 103),Z6728,(R u103 (R u101 Z1988 101) 103),(R u103 (R u101 Z1988 101) 103)⟩,⟨(R u121 Z2974 121),(R Z7170 u119 119),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z4825 u8 8) u72 72),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R (R Z1143 u85 85) u94 94),Z5965,(R (R Z1143 u85 85) u94 94),(R (R Z1143 u85 85) u94 94)⟩,⟨(R Z2350 u38 38),(R (R (R Z6816 u21 21) u85 85) u119 119),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3269,(R Z7281 u119 119),Z3269,Z3269⟩⟩,⟨⟨(R u108 Z598 108),Z5053,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R Z1354 u94 94),Z6166,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R (R Z2537 u97 97) u117 117),Z6938,(R (R Z2537 u97 97) u117 117),(R (R Z2537 u97 97) u117 117)⟩,⟨Z3441,Z7405,Z3441,Z3441⟩⟩,⟨⟨Z731,Z5384,Z731,Z731⟩,⟨Z1518,(R (R Z6438 u21 21) u85 85),Z1518,Z1518⟩,⟨Z2813,Z7050,Z2813,Z2813⟩,⟨Z3670,(R Z7536 u99 99),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4753 u8 8) u72 72),(R (R Z7774 u99 99) u119 119),(R u1 Z41 1)⟩,⟨(R u27 Z951 27),Z5747,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨Z2117,Z6749,Z2117,Z2117⟩,⟨Z3052,(R Z7191 u94 94),Z3052,Z3052⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4846 u8 8) u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1196 u85 85) u119 119),Z6026,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨Z2392,Z6857,Z2392,Z2392⟩,⟨Z3298,Z7312,Z3298,Z3298⟩⟩,⟨⟨Z643,Z5147,Z643,Z643⟩,⟨(R u91 Z1385 91),Z6210,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u52 Z2600 52),(R (R (R Z6960 u21 21) u85 85) u94 94),(R u52 Z2600 52),(R u52 Z2600 52)⟩,⟨Z3530,Z7428,Z3530,Z3530⟩⟩,⟨⟨Z761,Z5426,Z761,Z761⟩,⟨(R u91 Z1584 91),(R Z6501 u94 94),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u52 Z2866 52),(R Z7071 u94 94),(R u52 Z2866 52),(R u52 Z2866 52)⟩,⟨Z3746,(R Z7566 u119 119),Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4779 u8 8) u72 72),Z7809,(R u1 Z101 1)⟩,⟨(R u52 Z1009 52),(R Z5784 u36 36),(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨(R Z2193 u44 44),Z6771,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨Z3170,Z7214,Z3170,Z3170⟩⟩,⟨⟨Z498,(R (R (R Z4867 u8 8) u36 36) u72 72),Z498,Z498⟩,⟨(R Z1227 u8 8),(R Z6058 u94 94),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2445,(R Z6890 u94 94),Z2445,Z2445⟩,⟨Z3322,Z7335,Z3322,Z3322⟩⟩,⟨⟨Z679,Z5264,Z679,Z679⟩,⟨(R u27 Z1402 27),(R (R Z6297 u21 21) u85 85),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u52 Z2665 52),(R (R Z6990 u94 94) u119 119),(R u52 Z2665 52),(R u52 Z2665 52)⟩,⟨Z3579,(R Z7466 u119 119),Z3579,Z3579⟩⟩,⟨⟨(R Z799 u8 8),Z5496,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1623,Z6606,Z1623,Z1623⟩,⟨Z2901,(R (R (R Z7096 u21 21) u85 85) u94 94),Z2901,Z2901⟩,⟨Z3810,(R (R (R Z7597 u21 21) u85 85) u99 99),Z3810,Z3810⟩⟩⟩,⟨⟨⟨Z181,(R (R Z4801 u8 8) u72 72),Z181,Z181⟩,⟨Z1107,Z5860,Z1107,Z1107⟩,⟨(R u108 Z2271 108),Z6794,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3211,(R Z7242 u94 94),Z3211,Z3211⟩⟩,⟨⟨(R u91 Z555 91),(R (R Z4893 u8 8) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R Z1253 u72 72),Z6102,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u108 Z2472 108),(R Z6915 u119 119),(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨Z3384,Z7372,Z3384,Z3384⟩⟩,⟨⟨Z702,Z5340,Z702,Z702⟩,⟨(R Z1496 u94 94),Z6390,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2777 u38 38),Z7028,(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3633,(R (R Z7496 u21 21) u85 85),Z3633,Z3633⟩⟩,⟨⟨(R Z852 u21 21),Z5604,(R Z852 u21 21),(R Z852 u21 21)⟩,⟨(R Z1656 u94 94),(R Z6668 u119 119),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u121 Z2937 121),(R (R Z7126 u94 94) u119 119),(R u121 Z2937 121),(R u121 Z2937 121)⟩,⟨Z3840,(R (R (R Z7625 u21 21) u85 85) u119 119),Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4673,(R Z7680 u119 119),(R u65 Z21 65)⟩,⟨Z924,Z5691,Z924,Z924⟩,⟨(R (R (R Z2032 u36 36) u38 38) u39 39),Z6732,(R (R (R Z2032 u36 36) u38 38) u39 39),(R (R (R Z2032 u36 36) u38 38) u39 39)⟩,⟨(R u121 Z2978 121),Z7174,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),(R (R Z4829 u8 8) u72 72),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R Z1147 u94 94),(R (R Z5977 u21 21) u85 85),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R Z2355 u38 38),Z6826,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3275,(R Z7290 u119 119),Z3275,Z3275⟩⟩,⟨⟨Z605,Z5069,Z605,Z605⟩,⟨(R Z1358 u94 94),(R (R Z6182 u21 21) u85 85),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u52 Z2554 52),(R Z6944 u119 119),(R u52 Z2554 52),(R u52 Z2554 52)⟩,⟨Z3449,Z7410,Z3449,Z3449⟩⟩,⟨⟨Z738,Z5403,Z738,Z738⟩,⟨Z1523,(R (R (R Z6443 u21 21) u85 85) u119 119),Z1523,Z1523⟩,⟨Z2824,(R (R Z7055 u21 21) u85 85),Z2824,Z2824⟩,⟨Z3692,Z7543,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),(R (R Z4761 u8 8) u72 72),(R (R Z7785 u99 99) u119 119),(R u34 (R u1 Z45 1) 34)⟩,⟨(R u91 Z977 91),Z5751,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u34 Z2135 34),(R Z6753 u94 94),(R u34 Z2135 34),(R u34 Z2135 34)⟩,⟨(R Z3100 u116 116),Z7197,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z459,(R (R Z4853 u8 8) u72 72),Z459,Z459⟩,⟨(R (R Z1200 u85 85) u119 119),Z6034,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨Z2401,Z6862,Z2401,Z2401⟩,⟨Z3303,(R Z7318 u119 119),Z3303,Z3303⟩⟩,⟨⟨(R (R Z666 u69 69) u109 109),Z5165,(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,⟨(R u91 Z1390 91),(R Z6227 u119 119),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R (R Z2644 u99 99) u116 116),(R (R Z6966 u21 21) u85 85),(R (R Z2644 u99 99) u116 116),(R (R Z2644 u99 99) u116 116)⟩,⟨Z3539,(R (R Z7435 u94 94) u99 99),Z3539,Z3539⟩⟩,⟨⟨Z772,Z5441,Z772,Z772⟩,⟨(R u91 Z1591 91),(R (R Z6528 u94 94) u119 119),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u52 Z2870 52),Z7079,(R u52 Z2870 52),(R u52 Z2870 52)⟩,⟨Z3752,(R (R Z7572 u21 21) u85 85),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4783 u8 8) u72 72),Z7816,(R u65 Z116 65)⟩,⟨Z1026,Z5828,Z1026,Z1026⟩,⟨(R u108 Z2252 108),Z6778,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨Z3178,(R (R Z7219 u21 21) u85 85),Z3178,Z3178⟩⟩,⟨⟨Z508,(R (R Z4878 u8 8) u72 72),Z508,Z508⟩,⟨Z1232,(R Z6067 u99 99),Z1232,Z1232⟩,⟨Z2455,Z6900,Z2455,Z2455⟩,⟨Z3341,(R Z7341 u119 119),Z3341,Z3341⟩⟩,⟨⟨Z683,Z5294,Z683,Z683⟩,⟨(R u91 Z1422 91),(R Z6305 u94 94),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u52 (R Z2673 u36 36) 52),(R Z7006 u99 99),(R u52 (R Z2673 u36 36) 52),(R u52 (R Z2673 u36 36) 52)⟩,⟨Z3596,(R Z7477 u119 119),Z3596,Z3596⟩⟩,⟨⟨(R Z803 u8 8),(R Z5545 u36 36),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1629,Z6612,Z1629,Z1629⟩,⟨(R (R Z2908 u116 116) u119 119),(R (R Z7102 u21 21) u85 85),(R (R Z2908 u116 116) u119 119),(R (R Z2908 u116 116) u119 119)⟩,⟨Z3816,(R (R (R (R Z7603 u21 21) u85 85) u99 99) u119 119),Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z4806 u8 8) u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1111,Z5865,Z1111,Z1111⟩,⟨(R u108 Z2275 108),Z6800,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3233,(R Z7259 u99 99),Z3233,Z3233⟩⟩,⟨⟨Z566,(R (R Z4897 u8 8) u72 72),Z566,Z566⟩,⟨(R u57 (R u27 Z1269 27) 57),Z6114,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2476,Z6920,Z2476,Z2476⟩,⟨Z3390,Z7385,Z3390,Z3390⟩⟩,⟨⟨Z710,Z5352,Z710,Z710⟩,⟨Z1504,(R (R Z6404 u21 21) u85 85),Z1504,Z1504⟩,⟨Z2792,Z7035,Z2792,Z2792⟩,⟨Z3641,(R Z7501 u94 94),Z3641,Z3641⟩⟩,⟨⟨Z883,Z5632,Z883,Z883⟩,⟨(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38),Z6706,(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38)⟩,⟨(R u121 Z2941 121),(R Z7142 u99 99),(R u121 Z2941 121),(R u121 Z2941 121)⟩,⟨Z3860,(R (R Z7634 u94 94) u99 99),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4740 u8 8) u72 72),(R Z7718 u94 94),(R u65 Z31 65)⟩,⟨Z931,(R Z5713 u36 36),Z931,Z931⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),(R Z6739 u99 99),(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7179 u99 99),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R (R Z324 u8 8) u39 39),(R (R Z4834 u8 8) u72 72),(R (R Z324 u8 8) u39 39),(R (R Z324 u8 8) u39 39)⟩,⟨Z1157,(R Z5993 u99 99),Z1157,Z1157⟩,⟨(R (R Z2376 u102 102) u109 109),(R Z6834 u94 94),(R (R Z2376 u102 102) u109 109),(R (R Z2376 u102 102) u109 109)⟩,⟨Z3280,(R (R Z7294 u21 21) u85 85),Z3280,Z3280⟩⟩,⟨⟨(R u108 Z610 108),Z5089,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u27 Z1377 27),(R Z6192 u94 94),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2585,(R Z6950 u99 99),Z2585,Z2585⟩,⟨Z3470,(R (R Z7415 u21 21) u85 85),Z3470,Z3470⟩⟩,⟨⟨Z749,Z5408,Z749,Z749⟩,⟨(R u27 Z1559 27),(R Z6460 u99 99),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R Z2831 u39 39),Z7060,(R Z2831 u39 39),(R Z2831 u39 39)⟩,⟨Z3713,Z7554,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4770 u8 8) u72 72),(R Z7790 u99 99),(R u65 Z66 65)⟩,⟨(R u52 Z996 52),(R Z5770 u36 36),(R u52 Z996 52),(R u52 Z996 52)⟩,⟨(R u108 Z2147 108),Z6759,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u57 Z3112 57),(R (R Z7202 u21 21) u85 85),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z472,(R (R Z4857 u8 8) u72 72),Z472,Z472⟩,⟨Z1208,Z6044,Z1208,Z1208⟩,⟨(R Z2407 u39 39),Z6873,(R Z2407 u39 39),(R Z2407 u39 39)⟩,⟨Z3308,(R (R Z7324 u21 21) u85 85),Z3308,Z3308⟩⟩,⟨⟨Z671,Z5177,Z671,Z671⟩,⟨Z1394,(R Z6250 u94 94),Z1394,Z1394⟩,⟨(R u52 Z2649 52),(R Z6973 u99 99),(R u52 Z2649 52),(R u52 Z2649 52)⟩,⟨Z3550,(R (R Z7442 u94 94) u119 119),Z3550,Z3550⟩⟩,⟨⟨Z776,Z5462,Z776,Z776⟩,⟨(R u91 Z1598 91),(R Z6577 u99 99),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2874,Z7083,Z2874,Z2874⟩,⟨Z3758,(R (R Z7577 u21 21) u85 85),Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4788 u8 8) u72 72),(R Z7840 u119 119),Z141⟩,⟨Z1036,Z5847,Z1036,Z1036⟩,⟨(R u108 Z2263 108),(R Z6782 u94 94),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨Z3198,(R (R (R Z7225 u21 21) u85 85) u119 119),Z3198,Z3198⟩⟩,⟨⟨(R u27 Z518 27),(R (R Z4884 u8 8) u72 72),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1240,Z6080,Z1240,Z1240⟩,⟨(R u108 Z2462 108),(R (R Z6904 u21 21) u85 85),(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3359,(R (R Z7351 u94 94) u119 119),Z3359,Z3359⟩⟩,⟨⟨Z687,Z5320,Z687,Z687⟩,⟨(R u91 Z1426 91),Z6340,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2722 u21 21),Z7011,(R Z2722 u21 21),(R Z2722 u21 21)⟩,⟨Z3604,Z7482,Z3604,Z3604⟩⟩,⟨⟨Z815,Z5577,Z815,Z815⟩,⟨Z1642,(R Z6623 u119 119),Z1642,Z1642⟩,⟨(R u57 Z2929 57),(R Z7109 u99 99),(R u57 Z2929 57),(R u57 Z2929 57)⟩,⟨Z3821,(R (R Z7609 u21 21) u85 85),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R (R Z4812 u8 8) u72 72),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1115,Z5872,Z1115,Z1115⟩,⟨(R u37 Z2290 37),Z6805,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R Z3259 u119 119),(R Z7264 u99 99),(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨(R Z587 u44 44),(R (R Z4901 u8 8) u72 72),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z6134 u99 99),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2480 108),Z6926,(R u108 Z2480 108),(R u108 Z2480 108)⟩,⟨Z3417,Z7391,Z3417,Z3417⟩⟩,⟨⟨(R Z720 u94 94),Z5367,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1508,(R (R (R Z6414 u21 21) u85 85) u99 99),Z1508,Z1508⟩,⟨(R Z2801 u117 117),Z7039,(R Z2801 u117 117),(R Z2801 u117 117)⟩,⟨Z3647,Z7509,Z3647,Z3647⟩⟩,⟨⟨Z904,Z5641,Z904,Z904⟩,⟨(R (R (R Z1786 u33 33) u36 36) u39 39),Z6715,(R (R (R Z1786 u33 33) u36 36) u39 39),(R (R (R Z1786 u33 33) u36 36) u39 39)⟩,⟨(R u121 Z2945 121),Z7147,(R u121 Z2945 121),(R u121 Z2945 121)⟩,⟨Z3868,(R Z7654 u99 99),Z3868,Z3868⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3883,Z7662,(R u1 Z5 1)⟩,⟨Z910,Z5658,Z910,Z910⟩,⟨(R u37 Z1885 37),Z6723,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u57 Z2955 57),Z7164,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R (R Z4821 u8 8) u72 72),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1137,Z5958,Z1137,Z1137⟩,⟨Z2341,(R (R Z6812 u21 21) u85 85),Z2341,Z2341⟩,⟨Z3266,Z7271,Z3266,Z3266⟩⟩,⟨⟨Z593,Z5032,Z593,Z593⟩,⟨Z1331,Z6160,Z1331,Z1331⟩,⟨(R u121 Z2516 121),Z6934,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3434,(R Z7400 u94 94),Z3434,Z3434⟩⟩,⟨⟨Z726,(R Z5377 u36 36),Z726,Z726⟩,⟨Z1515,(R (R Z6426 u21 21) u85 85),Z1515,Z1515⟩,⟨Z2808,Z7045,Z2808,Z2808⟩,⟨Z3665,(R Z7531 u99 99),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4749 u8 8) u72 72),(R Z7770 u99 99),(R u1 Z38 1)⟩,⟨(R u27 Z941 27),Z5736,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u57 Z2067 57),(R Z6746 u119 119),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7188,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4843 u8 8) u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1180,Z6007,Z1180,Z1180⟩,⟨Z2382,(R Z6851 u99 99),Z2382,Z2382⟩,⟨Z3291,(R (R Z7307 u21 21) u85 85),Z3291,Z3291⟩⟩,⟨⟨Z639,(R Z5117 u36 36),Z639,Z639⟩,⟨(R u91 Z1382 91),Z6203,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2592 u98 98),(R Z6957 u119 119),(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3489,(R (R Z7422 u21 21) u85 85),Z3489,Z3489⟩⟩,⟨⟨Z755,Z5417,Z755,Z755⟩,⟨(R u27 Z1571 27),(R Z6488 u119 119),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2863,Z7068,Z2863,Z2863⟩,⟨Z3742,Z7560,Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4776 u8 8) u72 72),Z7805,(R u1 Z92 1)⟩,⟨(R u52 Z1005 52),(R Z5779 u36 36),(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨Z2170,Z6767,Z2170,Z2170⟩,⟨(R u121 Z3144 121),Z7210,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z484,(R (R (R Z4864 u8 8) u36 36) u72 72),Z484,Z484⟩,⟨(R Z1224 u8 8),(R (R Z6051 u21 21) u85 85),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2439,(R Z6883 u119 119),Z2439,Z2439⟩,⟨Z3317,(R (R Z7331 u21 21) u85 85),Z3317,Z3317⟩⟩,⟨⟨Z676,Z5228,Z676,Z676⟩,⟨(R u27 Z1399 27),Z6284,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u52 Z2658 52),(R (R Z6983 u94 94) u99 99),(R u52 Z2658 52),(R u52 Z2658 52)⟩,⟨Z3575,Z7462,Z3575,Z3575⟩⟩,⟨⟨Z790,Z5490,Z790,Z790⟩,⟨Z1620,(R (R Z6596 u99 99) u119 119),Z1620,Z1620⟩,⟨Z2879,Z7092,Z2879,Z2879⟩,⟨Z3795,(R (R (R Z7585 u21 21) u85 85) u94 94),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),(R (R Z4797 u8 8) u72 72),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R Z1041 u116 116),Z5854,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u108 Z2268 108),(R Z6791 u119 119),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R Z3208 u94 94),Z7235,(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨(R u91 Z544 91),(R (R Z4890 u8 8) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1250 u72 72),(R Z6096 u119 119),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u108 Z2467 108),Z6911,(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3378,(R (R Z7368 u99 99) u119 119),Z3378,Z3378⟩⟩,⟨⟨Z698,Z5335,Z698,Z698⟩,⟨(R Z1469 u21 21),(R Z6366 u99 99),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2771,Z7024,Z2771,Z2771⟩,⟨Z3619,(R (R (R Z7492 u21 21) u85 85) u99 99),Z3619,Z3619⟩⟩,⟨⟨(R Z827 u72 72),(R Z5598 u36 36),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R Z1653 u94 94),Z6628,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u121 Z2934 121),(R Z7116 u119 119),(R u121 Z2934 121),(R u121 Z2934 121)⟩,⟨Z3835,(R (R (R Z7621 u21 21) u85 85) u119 119),Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3890,Z7675,(R u1 Z15 1)⟩,⟨Z920,(R Z5666 u36 36),Z920,Z920⟩,⟨(R u103 (R u101 Z1999 101) 103),(R Z6729 u119 119),(R u103 (R u101 Z1999 101) 103),(R u103 (R u101 Z1999 101) 103)⟩,⟨(R u121 Z2975 121),Z7171,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),(R (R Z4826 u8 8) u72 72),(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨(R Z1144 u85 85),Z5966,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R Z2351 u38 38),(R (R Z6817 u21 21) u85 85),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3270,Z7282,Z3270,Z3270⟩⟩,⟨⟨(R u108 Z600 108),Z5062,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R Z1355 u94 94),Z6170,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2541,Z6940,Z2541,Z2541⟩,⟨Z3443,Z7406,Z3443,Z3443⟩⟩,⟨⟨Z732,Z5397,Z732,Z732⟩,⟨Z1519,(R (R Z6440 u21 21) u85 85),Z1519,Z1519⟩,⟨Z2815,(R Z7051 u119 119),Z2815,Z2815⟩,⟨Z3689,(R (R Z7537 u99 99) u119 119),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),(R (R Z4755 u8 8) u72 72),(R Z7775 u99 99),(R u34 (R u1 Z42 1) 34)⟩,⟨(R u27 Z954 27),Z5748,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u34 Z2122 34),Z6750,(R u34 Z2122 34),(R u34 Z2122 34)⟩,⟨(R Z3075 u44 44),(R Z7193 u99 99),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4847 u8 8) u72 72),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1197 u85 85) u119 119),Z6029,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨Z2394,Z6858,Z2394,Z2394⟩,⟨Z3299,Z7314,Z3299,Z3299⟩⟩,⟨⟨Z645,(R Z5153 u36 36),Z645,Z645⟩,⟨(R u91 Z1387 91),Z6222,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u52 Z2604 52),(R (R (R Z6962 u21 21) u85 85) u99 99),(R u52 Z2604 52),(R u52 Z2604 52)⟩,⟨Z3531,Z7429,Z3531,Z3531⟩⟩,⟨⟨Z764,Z5431,Z764,Z764⟩,⟨(R u91 Z1585 91),(R Z6510 u94 94),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2867,Z7074,Z2867,Z2867⟩,⟨Z3747,(R (R (R Z7567 u21 21) u85 85) u94 94),Z3747,Z3747⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4780 u8 8) u72 72),(R Z7810 u119 119),(R u1 Z103 1)⟩,⟨Z1016,(R Z5785 u36 36),Z1016,Z1016⟩,⟨(R Z2194 u44 44),Z6774,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨Z3172,(R (R Z7215 u21 21) u85 85),Z3172,Z3172⟩⟩,⟨⟨Z501,(R (R Z4870 u8 8) u72 72),Z501,Z501⟩,⟨Z1228,(R Z6060 u94 94),Z1228,Z1228⟩,⟨Z2449,Z6893,Z2449,Z2449⟩,⟨Z3326,Z7337,Z3326,Z3326⟩⟩,⟨⟨Z680,(R Z5273 u36 36),Z680,Z680⟩,⟨(R u27 Z1403 27),(R (R Z6298 u21 21) u85 85),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u52 (R Z2668 u36 36) 52),(R Z7001 u99 99),(R u52 (R Z2668 u36 36) 52),(R u52 (R Z2668 u36 36) 52)⟩,⟨Z3589,Z7467,Z3589,Z3589⟩⟩,⟨⟨Z800,Z5498,Z800,Z800⟩,⟨Z1625,Z6607,Z1625,Z1625⟩,⟨Z2905,(R (R (R Z7098 u21 21) u85 85) u99 99),Z2905,Z2905⟩,⟨Z3811,(R (R (R Z7599 u21 21) u85 85) u99 99),Z3811,Z3811⟩⟩⟩,⟨⟨⟨Z183,(R (R Z4802 u8 8) u72 72),Z183,Z183⟩,⟨Z1108,Z5861,Z1108,Z1108⟩,⟨(R u108 Z2272 108),(R Z6795 u94 94),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3213,(R Z7245 u94 94),Z3213,Z3213⟩⟩,⟨⟨(R u91 Z557 91),(R (R Z4894 u8 8) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1254,Z6105,Z1254,Z1254⟩,⟨(R u108 Z2473 108),Z6916,(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3385,Z7374,Z3385,Z3385⟩⟩,⟨⟨Z704,Z5341,Z704,Z704⟩,⟨(R (R Z1498 u85 85) u94 94),(R Z6394 u119 119),(R (R Z1498 u85 85) u94 94),(R (R Z1498 u85 85) u94 94)⟩,⟨(R Z2778 u38 38),(R Z7029 u119 119),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3635,(R (R Z7498 u21 21) u85 85),Z3635,Z3635⟩⟩,⟨⟨(R u65 Z859 65),Z5606,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1657,Z6678,Z1657,Z1657⟩,⟨(R u121 Z2938 121),(R Z7137 u99 99),(R u121 Z2938 121),(R u121 Z2938 121)⟩,⟨Z3841,(R (R (R Z7630 u21 21) u85 85) u119 119),Z3841,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4733 u8 8) u72 72),(R Z7685 u119 119),(R u65 Z22 65)⟩,⟨Z927,Z5694,Z927,Z927⟩,⟨(R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39),Z6734,(R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39)⟩,⟨(R u121 Z2979 121),(R (R Z7175 u21 21) u85 85),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z300,(R (R Z4831 u8 8) u72 72),Z300,Z300⟩,⟨Z1148,(R (R Z5978 u21 21) u85 85),Z1148,Z1148⟩,⟨Z2368,(R Z6827 u119 119),Z2368,Z2368⟩,⟨Z3276,Z7291,Z3276,Z3276⟩⟩,⟨⟨(R u108 Z606 108),Z5072,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u27 Z1365 27),Z6186,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u52 (R u34 Z2555 34) 52),Z6945,(R u52 (R u34 Z2555 34) 52),(R u52 (R u34 Z2555 34) 52)⟩,⟨Z3462,(R (R Z7411 u21 21) u85 85),Z3462,Z3462⟩⟩,⟨⟨Z739,Z5404,Z739,Z739⟩,⟨Z1526,(R Z6450 u94 94),Z1526,Z1526⟩,⟨(R Z2827 u39 39),Z7056,(R Z2827 u39 39),(R Z2827 u39 39)⟩,⟨Z3694,(R Z7544 u119 119),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4762 u8 8) u72 72),(R Z7786 u99 99),(R u65 Z62 65)⟩,⟨(R u91 Z980 91),Z5752,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u34 Z2137 34),(R Z6755 u99 99),(R u34 Z2137 34),(R u34 Z2137 34)⟩,⟨Z3105,Z7199,Z3105,Z3105⟩⟩,⟨⟨Z463,(R (R Z4854 u8 8) u72 72),Z463,Z463⟩,⟨Z1201,Z6036,Z1201,Z1201⟩,⟨(R Z2403 u39 39),Z6869,(R Z2403 u39 39),(R Z2403 u39 39)⟩,⟨Z3304,(R (R Z7320 u21 21) u85 85),Z3304,Z3304⟩⟩,⟨⟨(R (R Z668 u69 69) u109 109),Z5168,(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,⟨(R u91 Z1391 91),(R (R Z6241 u21 21) u85 85),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R (R (R Z2645 u99 99) u116 116) u119 119),(R (R Z6968 u21 21) u85 85),(R (R (R Z2645 u99 99) u116 116) u119 119),(R (R (R Z2645 u99 99) u116 116) u119 119)⟩,⟨Z3540,(R Z7438 u94 94),Z3540,Z3540⟩⟩,⟨⟨Z773,Z5443,Z773,Z773⟩,⟨(R u91 Z1592 91),(R Z6569 u99 99),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u52 Z2871 52),(R Z7080 u119 119),(R u52 Z2871 52),(R u52 Z2871 52)⟩,⟨Z3754,(R (R Z7573 u21 21) u85 85),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4785 u8 8) u72 72),(R Z7817 u119 119),(R u65 Z117 65)⟩,⟨Z1027,Z5839,Z1027,Z1027⟩,⟨(R u108 Z2253 108),Z6779,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨Z3180,(R (R Z7221 u21 21) u85 85),Z3180,Z3180⟩⟩,⟨⟨Z509,(R (R Z4879 u8 8) u72 72),Z509,Z509⟩,⟨Z1234,(R Z6068 u99 99),Z1234,Z1234⟩,⟨(R Z2458 u44 44),Z6901,(R Z2458 u44 44),(R Z2458 u44 44)⟩,⟨Z3351,(R (R Z7344 u94 94) u99 99),Z3351,Z3351⟩⟩,⟨⟨Z684,Z5297,Z684,Z684⟩,⟨(R u91 Z1423 91),(R Z6313 u99 99),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u37 Z2703 37),(R (R Z7007 u99 99) u119 119),(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3599,Z7478,Z3599,Z3599⟩⟩,⟨⟨Z806,(R Z5546 u36 36),Z806,Z806⟩,⟨Z1631,Z6618,Z1631,Z1631⟩,⟨(R Z2909 u119 119),(R (R Z7104 u21 21) u85 85),(R Z2909 u119 119),(R Z2909 u119 119)⟩,⟨Z3817,(R (R (R Z7604 u21 21) u85 85) u99 99),Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R Z4807 u8 8) u72 72),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1112,Z5869,Z1112,Z1112⟩,⟨(R u37 Z2278 37),Z6801,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3234,(R Z7260 u99 99),Z3234,Z3234⟩⟩,⟨⟨Z567,(R (R Z4898 u8 8) u72 72),Z567,Z567⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z6117 u21 21) u85 85),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2477,(R Z6921 u94 94),Z2477,Z2477⟩,⟨Z3412,(R Z7386 u119 119),Z3412,Z3412⟩⟩,⟨⟨Z712,Z5357,Z712,Z712⟩,⟨Z1505,(R (R (R Z6405 u21 21) u85 85) u94 94),Z1505,Z1505⟩,⟨Z2794,(R Z7036 u119 119),Z2794,Z2794⟩,⟨Z3642,Z7504,Z3642,Z3642⟩⟩,⟨⟨Z887,Z5636,Z887,Z887⟩,⟨(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38),(R Z6710 u119 119),(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38)⟩,⟨(R u121 Z2942 121),(R (R Z7143 u99 99) u119 119),(R u121 Z2942 121),(R u121 Z2942 121)⟩,⟨Z3861,(R Z7640 u94 94),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R (R Z4744 u8 8) u72 72),(R Z7720 u94 94),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z932,(R Z5715 u36 36),Z932,Z932⟩,⟨(R u103 Z2043 103),Z6740,(R u103 Z2043 103),(R u103 Z2043 103)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7180,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R Z326 u39 39),(R (R Z4835 u8 8) u72 72),(R Z326 u39 39),(R Z326 u39 39)⟩,⟨Z1158,(R Z5994 u99 99),Z1158,Z1158⟩,⟨(R (R Z2377 u102 102) u109 109),(R Z6836 u94 94),(R (R Z2377 u102 102) u109 109),(R (R Z2377 u102 102) u109 109)⟩,⟨Z3282,(R Z7296 u94 94),Z3282,Z3282⟩⟩,⟨⟨(R u108 Z611 108),Z5090,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u91 Z1378 91),(R Z6197 u99 99),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R (R Z2588 u98 98) u116 116),Z6951,(R (R Z2588 u98 98) u116 116),(R (R Z2588 u98 98) u116 116)⟩,⟨Z3472,(R (R Z7417 u21 21) u85 85),Z3472,Z3472⟩⟩,⟨⟨Z751,Z5409,Z751,Z751⟩,⟨(R u27 Z1564 27),Z6464,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2859,Z7063,Z2859,Z2859⟩,⟨Z3718,(R Z7555 u119 119),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4771 u8 8) u72 72),(R (R Z7794 u99 99) u119 119),(R u65 Z67 65)⟩,⟨(R u52 Z999 52),(R Z5774 u36 36),(R u52 Z999 52),(R u52 Z999 52)⟩,⟨Z2150,Z6761,Z2150,Z2150⟩,⟨(R u57 Z3118 57),Z7203,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z475,(R (R Z4858 u8 8) u72 72),Z475,Z475⟩,⟨Z1210,Z6046,Z1210,Z1210⟩,⟨(R Z2431 u109 109),Z6875,(R Z2431 u109 109),(R Z2431 u109 109)⟩,⟨Z3311,(R (R Z7326 u21 21) u85 85),Z3311,Z3311⟩⟩,⟨⟨Z672,Z5189,Z672,Z672⟩,⟨(R u27 Z1395 27),(R Z6259 u99 99),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u52 Z2651 52),Z6974,(R u52 Z2651 52),(R u52 Z2651 52)⟩,⟨Z3551,(R Z7453 u99 99),Z3551,Z3551⟩⟩,⟨⟨Z777,Z5463,Z777,Z777⟩,⟨Z1603,(R Z6581 u99 99),Z1603,Z1603⟩,⟨Z2875,(R Z7084 u94 94),Z2875,Z2875⟩,⟨Z3760,(R (R (R (R Z7579 u21 21) u85 85) u94 94) u99 99),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R (R Z4789 u8 8) u36 36) u72 72),(R Z7842 u119 119),(R Z162 u8 8)⟩,⟨(R Z1037 u116 116),Z5848,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u108 Z2264 108),(R Z6784 u99 99),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨Z3201,(R Z7229 u99 99),Z3201,Z3201⟩⟩,⟨⟨(R u27 Z522 27),(R (R Z4885 u8 8) u72 72),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1242,Z6084,Z1242,Z1242⟩,⟨Z2463,Z6905,Z2463,Z2463⟩,⟨Z3372,(R Z7362 u99 99),Z3372,Z3372⟩⟩,⟨⟨Z688,Z5321,Z688,Z688⟩,⟨(R u91 Z1427 91),(R (R Z6350 u21 21) u85 85),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2753,Z7013,Z2753,Z2753⟩,⟨Z3613,(R Z7486 u119 119),Z3613,Z3613⟩⟩,⟨⟨Z819,Z5587,Z819,Z819⟩,⟨Z1649,(R Z6624 u119 119),Z1649,Z1649⟩,⟨(R u121 Z2930 121),Z7110,(R u121 Z2930 121),(R u121 Z2930 121)⟩,⟨Z3823,(R (R (R Z7610 u21 21) u85 85) u119 119),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R (R Z4815 u8 8) u72 72),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R Z1117 u21 21),Z5934,(R Z1117 u21 21),(R Z1117 u21 21)⟩,⟨(R u37 Z2291 37),(R (R Z6806 u21 21) u85 85),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R Z3262 u119 119),Z7266,(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4902 u8 8) u72 72),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z6135 u99 99),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2481,Z6927,Z2481,Z2481⟩,⟨Z3420,(R Z7395 u119 119),Z3420,Z3420⟩⟩,⟨⟨(R Z721 u94 94),Z5370,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1509,(R (R Z6417 u21 21) u85 85),Z1509,Z1509⟩,⟨(R (R Z2802 u102 102) u117 117),(R (R Z7040 u21 21) u85 85),(R (R Z2802 u102 102) u117 117),(R (R Z2802 u102 102) u117 117)⟩,⟨Z3649,(R Z7510 u119 119),Z3649,Z3649⟩⟩,⟨⟨Z906,Z5642,Z906,Z906⟩,⟨(R (R (R Z1787 u33 33) u36 36) u39 39),Z6717,(R (R (R Z1787 u33 33) u36 36) u39 39),(R (R (R Z1787 u33 33) u36 36) u39 39)⟩,⟨(R u57 Z2947 57),Z7149,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z3875,(R Z7655 u99 99),Z3875,Z3875⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3885,Z7664,(R u1 Z8 1)⟩,⟨Z911,Z5659,Z911,Z911⟩,⟨(R (R (R u37 (R Z1888 u33 33) 37) u38 38) u39 39),Z6725,(R (R (R u37 (R Z1888 u33 33) 37) u38 38) u39 39),(R (R (R u37 (R Z1888 u33 33) 37) u38 38) u39 39)⟩,⟨(R u57 Z2956 57),(R Z7165 u119 119),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),(R (R Z4822 u8 8) u72 72),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1140,Z5961,Z1140,Z1140⟩,⟨Z2342,(R (R Z6813 u21 21) u85 85),Z2342,Z2342⟩,⟨Z3267,Z7278,Z3267,Z3267⟩⟩,⟨⟨(R u108 Z595 108),Z5038,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1347,(R Z6162 u119 119),Z1347,Z1347⟩,⟨(R u121 Z2523 121),(R Z6935 u94 94),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3437,(R Z7402 u99 99),Z3437,Z3437⟩⟩,⟨⟨Z728,(R Z5378 u36 36),Z728,Z728⟩,⟨Z1516,(R (R Z6429 u21 21) u85 85),Z1516,Z1516⟩,⟨Z2810,Z7047,Z2810,Z2810⟩,⟨Z3666,(R Z7533 u99 99),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),(R (R Z4751 u8 8) u72 72),(R Z7771 u99 99),(R u34 (R u1 Z39 1) 34)⟩,⟨(R u27 Z945 27),Z5737,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u121 Z2093 121),Z6747,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7189 u21 21) u85 85),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4844 u8 8) u72 72),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1182,Z6018,Z1182,Z1182⟩,⟨Z2388,(R Z6853 u99 99),Z2388,Z2388⟩,⟨Z3294,Z7308,Z3294,Z3294⟩⟩,⟨⟨Z640,(R Z5138 u36 36),Z640,Z640⟩,⟨(R u91 Z1383 91),Z6204,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R (R Z2593 u98 98) u116 116),Z6958,(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩,⟨Z3495,(R Z7425 u99 99),Z3495,Z3495⟩⟩,⟨⟨Z758,(R Z5421 u36 36),Z758,Z758⟩,⟨(R u27 Z1572 27),Z6490,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u52 Z2864 52),(R (R Z7069 u21 21) u85 85),(R u52 Z2864 52),(R u52 Z2864 52)⟩,⟨Z3743,(R Z7564 u119 119),Z3743,Z3743⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4777 u8 8) u72 72),(R Z7806 u119 119),(R u1 Z99 1)⟩,⟨(R u52 Z1007 52),(R Z5780 u36 36),(R u52 Z1007 52),(R u52 Z1007 52)⟩,⟨Z2181,(R Z6768 u94 94),Z2181,Z2181⟩,⟨(R (R Z3155 u109 109) u117 117),Z7212,(R (R Z3155 u109 109) u117 117),(R (R Z3155 u109 109) u117 117)⟩⟩,⟨⟨Z485,(R (R (R Z4865 u8 8) u36 36) u72 72),Z485,Z485⟩,⟨(R Z1225 u8 8),(R (R Z6052 u21 21) u85 85),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2443,(R (R Z6888 u21 21) u85 85),Z2443,Z2443⟩,⟨Z3319,(R Z7332 u94 94),Z3319,Z3319⟩⟩,⟨⟨Z677,Z5261,Z677,Z677⟩,⟨(R u27 Z1400 27),Z6294,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u52 Z2660 52),(R Z6986 u94 94),(R u52 Z2660 52),(R u52 Z2660 52)⟩,⟨Z3577,Z7463,Z3577,Z3577⟩⟩,⟨⟨Z796,Z5491,Z796,Z796⟩,⟨Z1621,(R Z6598 u99 99),Z1621,Z1621⟩,⟨Z2899,(R Z7093 u119 119),Z2899,Z2899⟩,⟨Z3799,(R (R (R (R Z7586 u21 21) u85 85) u94 94) u119 119),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R (R Z4799 u8 8) u72 72),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1095,Z5857,Z1095,Z1095⟩,⟨(R u108 Z2269 108),Z6792,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R Z3209 u94 94),(R Z7236 u119 119),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R u91 Z550 91),(R (R Z4891 u8 8) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R Z1251 u72 72),Z6098,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u108 Z2468 108),Z6912,(R u108 Z2468 108),(R u108 Z2468 108)⟩,⟨Z3380,(R Z7369 u99 99),Z3380,Z3380⟩⟩,⟨⟨Z699,Z5337,Z699,Z699⟩,⟨(R (R Z1494 u85 85) u94 94),Z6370,(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨(R Z2774 u38 38),(R Z7025 u119 119),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3620,(R (R Z7493 u21 21) u85 85),Z3620,Z3620⟩⟩,⟨⟨(R Z828 u72 72),Z5601,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R Z1654 u94 94),Z6662,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u121 Z2935 121),(R (R Z7119 u94 94) u99 99),(R u121 Z2935 121),(R u121 Z2935 121)⟩,⟨Z3837,(R (R Z7622 u21 21) u85 85),Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3891,(R Z7676 u119 119),(R (R u1 Z18 1) u33 33)⟩,⟨Z921,(R Z5668 u36 36),Z921,Z921⟩,⟨(R (R u103 (R Z2009 u99 99) 103) u119 119),Z6730,(R (R u103 (R Z2009 u99 99) 103) u119 119),(R (R u103 (R Z2009 u99 99) 103) u119 119)⟩,⟨(R u121 Z2976 121),(R Z7172 u119 119),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),(R (R Z4827 u8 8) u72 72),(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R (R Z1145 u85 85) u94 94),Z5969,(R (R Z1145 u85 85) u94 94),(R (R Z1145 u85 85) u94 94)⟩,⟨(R Z2353 u38 38),(R Z6820 u99 99),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3271,Z7284,Z3271,Z3271⟩⟩,⟨⟨Z602,Z5065,Z602,Z602⟩,⟨(R Z1356 u94 94),Z6178,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u52 (R u34 Z2544 34) 52),Z6941,(R u52 (R u34 Z2544 34) 52),(R u52 (R u34 Z2544 34) 52)⟩,⟨Z3445,Z7408,Z3445,Z3445⟩⟩,⟨⟨Z733,Z5399,Z733,Z733⟩,⟨Z1520,(R (R (R Z6441 u21 21) u85 85) u119 119),Z1520,Z1520⟩,⟨Z2819,Z7052,Z2819,Z2819⟩,⟨Z3690,Z7540,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4758 u8 8) u36 36) u72 72),(R Z7782 u99 99),(R u1 Z43 1)⟩,⟨(R u91 Z967 91),Z5749,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u34 Z2126 34),(R (R Z6751 u21 21) u85 85),(R u34 Z2126 34),(R u34 Z2126 34)⟩,⟨(R u108 Z3090 108),Z7194,(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R Z4849 u8 8) u36 36) u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1198 u85 85) u119 119),Z6030,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨Z2395,Z6860,Z2395,Z2395⟩,⟨Z3301,Z7315,Z3301,Z3301⟩⟩,⟨⟨Z647,(R Z5155 u36 36),Z647,Z647⟩,⟨(R u91 Z1388 91),Z6224,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R (R (R Z2641 u99 99) u116 116) u119 119),(R (R Z6963 u21 21) u85 85),(R (R (R Z2641 u99 99) u116 116) u119 119),(R (R (R Z2641 u99 99) u116 116) u119 119)⟩,⟨Z3534,Z7431,Z3534,Z3534⟩⟩,⟨⟨Z765,Z5432,Z765,Z765⟩,⟨(R u91 Z1586 91),(R Z6522 u94 94),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2868,Z7076,Z2868,Z2868⟩,⟨Z3749,(R (R (R Z7569 u21 21) u85 85) u99 99),Z3749,Z3749⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4781 u8 8) u72 72),Z7811,(R u1 Z104 1)⟩,⟨Z1018,Z5803,Z1018,Z1018⟩,⟨(R Z2222 u99 99),Z6776,(R Z2222 u99 99),(R Z2222 u99 99)⟩,⟨Z3173,(R (R (R Z7216 u21 21) u85 85) u94 94),Z3173,Z3173⟩⟩,⟨⟨Z506,(R (R Z4872 u8 8) u72 72),Z506,Z506⟩,⟨Z1229,(R Z6065 u99 99),Z1229,Z1229⟩,⟨Z2450,Z6898,Z2450,Z2450⟩,⟨Z3327,Z7338,Z3327,Z3327⟩⟩,⟨⟨Z681,Z5292,Z681,Z681⟩,⟨(R u27 Z1404 27),(R (R Z6299 u21 21) u85 85),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u52 (R Z2670 u36 36) 52),(R Z7003 u99 99),(R u52 (R Z2670 u36 36) 52),(R u52 (R Z2670 u36 36) 52)⟩,⟨Z3591,Z7474,Z3591,Z3591⟩⟩,⟨⟨(R Z801 u8 8),Z5504,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1626,Z6608,Z1626,Z1626⟩,⟨(R (R Z2906 u116 116) u119 119),(R (R Z7099 u21 21) u85 85),(R (R Z2906 u116 116) u119 119),(R (R Z2906 u116 116) u119 119)⟩,⟨Z3813,(R (R (R Z7600 u21 21) u85 85) u99 99),Z3813,Z3813⟩⟩⟩,⟨⟨⟨Z187,(R (R (R Z4803 u8 8) u36 36) u72 72),Z187,Z187⟩,⟨Z1109,Z5862,Z1109,Z1109⟩,⟨(R u108 Z2273 108),(R Z6797 u99 99),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3219,(R (R Z7246 u94 94) u119 119),Z3219,Z3219⟩⟩,⟨⟨(R u91 Z558 91),(R (R Z4895 u8 8) u72 72),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6106,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2474 108),Z6917,(R u108 Z2474 108),(R u108 Z2474 108)⟩,⟨Z3386,(R Z7375 u119 119),Z3386,Z3386⟩⟩,⟨⟨Z706,Z5346,Z706,Z706⟩,⟨Z1501,(R Z6395 u119 119),Z1501,Z1501⟩,⟨(R Z2779 u38 38),Z7030,(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3637,(R (R (R Z7499 u21 21) u85 85) u119 119),Z3637,Z3637⟩⟩,⟨⟨(R u65 Z866 65),Z5607,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R Z1658 u94 94),(R Z6702 u119 119),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u121 Z2939 121),(R Z7139 u99 99),(R u121 Z2939 121),(R u121 Z2939 121)⟩,⟨Z3854,(R (R Z7631 u21 21) u85 85),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4734 u8 8) u72 72),(R (R Z7699 u94 94) u99 99),(R u65 Z25 65)⟩,⟨Z929,(R Z5710 u36 36),Z929,Z929⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u39 39),(R (R Z6735 u21 21) u85 85),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u39 39),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u39 39)⟩,⟨(R u121 Z2981 121),Z7176,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),(R (R Z4832 u8 8) u72 72),(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨Z1154,Z5982,Z1154,Z1154⟩,⟨Z2371,(R (R Z6830 u94 94) u99 99),Z2371,Z2371⟩,⟨Z3277,(R Z7292 u119 119),Z3277,Z3277⟩⟩,⟨⟨Z608,Z5075,Z608,Z608⟩,⟨(R u27 Z1366 27),(R Z6189 u94 94),(R u27 Z1366 27),(R u27 Z1366 27)⟩,⟨(R u52 (R u34 Z2557 34) 52),(R (R Z6946 u21 21) u85 85),(R u52 (R u34 Z2557 34) 52),(R u52 (R u34 Z2557 34) 52)⟩,⟨Z3467,(R (R (R Z7412 u21 21) u85 85) u94 94),Z3467,Z3467⟩⟩,⟨⟨Z742,Z5405,Z742,Z742⟩,⟨(R u27 Z1554 27),(R Z6458 u99 99),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2829 u39 39),(R Z7057 u94 94),(R Z2829 u39 39),(R Z2829 u39 39)⟩,⟨Z3696,Z7545,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4763 u8 8) u72 72),(R Z7788 u99 99),(R u65 Z63 65)⟩,⟨Z985,(R Z5768 u36 36),Z985,Z985⟩,⟨(R Z2140 u44 44),Z6756,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u57 Z3106 57),(R Z7200 u119 119),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z466,(R (R Z4855 u8 8) u72 72),Z466,Z466⟩,⟨Z1202,Z6038,Z1202,Z1202⟩,⟨(R Z2404 u39 39),Z6871,(R Z2404 u39 39),(R Z2404 u39 39)⟩,⟨Z3305,(R (R (R Z7321 u21 21) u85 85) u94 94),Z3305,Z3305⟩⟩,⟨⟨(R (R Z669 u69 69) u109 109),Z5171,(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,⟨(R u91 Z1392 91),(R (R Z6242 u21 21) u85 85),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R (R Z2646 u99 99) u119 119),(R (R (R Z6969 u21 21) u85 85) u119 119),(R (R Z2646 u99 99) u119 119),(R (R Z2646 u99 99) u119 119)⟩,⟨Z3545,(R Z7439 u94 94),Z3545,Z3545⟩⟩,⟨⟨Z774,Z5452,Z774,Z774⟩,⟨(R u91 Z1596 91),(R Z6570 u99 99),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u52 Z2872 52),Z7081,(R u52 Z2872 52),(R u52 Z2872 52)⟩,⟨Z3756,(R (R Z7575 u21 21) u85 85),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4786 u8 8) u72 72),(R Z7835 u119 119),(R u65 Z125 65)⟩,⟨Z1029,Z5840,Z1029,Z1029⟩,⟨(R u108 Z2254 108),(R (R Z6780 u21 21) u85 85),(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨Z3186,(R (R Z7222 u21 21) u85 85),Z3186,Z3186⟩⟩,⟨⟨Z510,(R (R Z4882 u8 8) u72 72),Z510,Z510⟩,⟨Z1236,Z6072,Z1236,Z1236⟩,⟨(R Z2460 u44 44),Z6902,(R Z2460 u44 44),(R Z2460 u44 44)⟩,⟨Z3352,(R Z7347 u94 94),Z3352,Z3352⟩⟩,⟨⟨Z685,Z5303,Z685,Z685⟩,⟨(R u91 Z1424 91),Z6329,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u37 Z2712 37),(R Z7008 u99 99),(R u37 Z2712 37),(R u37 Z2712 37)⟩,⟨Z3602,Z7480,Z3602,Z3602⟩⟩,⟨⟨Z809,(R Z5548 u36 36),Z809,Z809⟩,⟨Z1640,Z6620,Z1640,Z1640⟩,⟨(R (R Z2910 u116 116) u119 119),(R (R (R Z7105 u21 21) u85 85) u119 119),(R (R Z2910 u116 116) u119 119),(R (R Z2910 u116 116) u119 119)⟩,⟨Z3818,(R (R Z7606 u21 21) u85 85),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R Z192 u72 72),(R (R Z4808 u8 8) u72 72),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1113,Z5870,Z1113,Z1113⟩,⟨(R u37 Z2285 37),Z6803,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3247,(R Z7262 u99 99),Z3247,Z3247⟩⟩,⟨⟨Z576,(R (R Z4899 u8 8) u72 72),Z576,Z576⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z6118 u21 21) u85 85),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2478 108),(R Z6923 u99 99),(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨Z3413,Z7389,Z3413,Z3413⟩⟩,⟨⟨Z715,Z5361,Z715,Z715⟩,⟨Z1506,(R (R (R Z6406 u21 21) u85 85) u94 94),Z1506,Z1506⟩,⟨Z2797,Z7037,Z2797,Z2797⟩,⟨Z3644,Z7506,Z3644,Z3644⟩⟩,⟨⟨Z894,Z5639,Z894,Z894⟩,⟨(R (R u34 (R Z1736 u33 33) 34) u36 36),Z6713,(R (R u34 (R Z1736 u33 33) 34) u36 36),(R (R u34 (R Z1736 u33 33) 34) u36 36)⟩,⟨(R u121 Z2943 121),(R Z7144 u99 99),(R u121 Z2943 121),(R u121 Z2943 121)⟩,⟨Z3863,(R (R Z7641 u94 94) u119 119),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4745 u8 8) u72 72),(R (R Z7721 u94 94) u119 119),Z35⟩,⟨Z933,Z5724,Z933,Z933⟩,⟨(R u103 Z2045 103),Z6742,(R u103 Z2045 103),(R u103 Z2045 103)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7183,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u103 Z346 103),(R (R Z4836 u8 8) u72 72),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1168,Z5998,Z1168,Z1168⟩,⟨(R Z2378 u109 109),(R (R Z6837 u94 94) u119 119),(R Z2378 u109 109),(R Z2378 u109 109)⟩,⟨Z3283,Z7299,Z3283,Z3283⟩⟩,⟨⟨Z612,Z5100,Z612,Z612⟩,⟨(R u91 Z1379 91),(R Z6199 u99 99),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2589 u116 116),Z6953,(R Z2589 u116 116),(R Z2589 u116 116)⟩,⟨Z3475,(R (R Z7418 u21 21) u85 85),Z3475,Z3475⟩⟩,⟨⟨Z752,Z5410,Z752,Z752⟩,⟨(R u27 Z1565 27),Z6470,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u52 Z2860 52),Z7065,(R u52 Z2860 52),(R u52 Z2860 52)⟩,⟨Z3721,Z7556,Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4772 u8 8) u72 72),(R Z7795 u99 99),(R u65 Z69 65)⟩,⟨Z1001,(R Z5775 u36 36),Z1001,Z1001⟩,⟨(R u108 Z2155 108),(R Z6762 u119 119),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u57 Z3123 57),(R Z7206 u99 99),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨Z480,(R (R (R Z4861 u8 8) u36 36) u72 72),Z480,Z480⟩,⟨Z1214,Z6048,Z1214,Z1214⟩,⟨Z2435,(R Z6876 u119 119),Z2435,Z2435⟩,⟨Z3314,(R (R Z7327 u21 21) u85 85),Z3314,Z3314⟩⟩,⟨⟨Z673,Z5191,Z673,Z673⟩,⟨(R u27 Z1396 27),Z6264,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u52 Z2652 52),Z6976,(R u52 Z2652 52),(R u52 Z2652 52)⟩,⟨Z3564,(R Z7455 u99 99),Z3564,Z3564⟩⟩,⟨⟨Z778,(R Z5467 u36 36),Z778,Z778⟩,⟨Z1606,(R Z6583 u99 99),Z1606,Z1606⟩,⟨(R u52 Z2876 52),(R Z7086 u99 99),(R u52 Z2876 52),(R u52 Z2876 52)⟩,⟨Z3763,(R (R (R Z7580 u21 21) u85 85) u94 94),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R (R Z4793 u8 8) u72 72),(R Z7846 u119 119),(R (R Z163 u8 8) u36 36)⟩,⟨(R Z1038 u116 116),Z5849,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u108 Z2265 108),Z6785,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨Z3205,Z7230,Z3205,Z3205⟩⟩,⟨⟨(R u27 Z531 27),(R (R Z4886 u8 8) u72 72),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1245,Z6090,Z1245,Z1245⟩,⟨Z2464,(R Z6906 u94 94),Z2464,Z2464⟩,⟨Z3373,(R Z7364 u99 99),Z3373,Z3373⟩⟩,⟨⟨Z689,Z5322,Z689,Z689⟩,⟨(R u91 Z1428 91),(R (R Z6352 u21 21) u85 85),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2755,(R Z7014 u119 119),Z2755,Z2755⟩,⟨Z3614,(R Z7488 u119 119),Z3614,Z3614⟩⟩,⟨⟨(R Z824 u72 72),(R Z5588 u36 36),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1650,Z6625,Z1650,Z1650⟩,⟨(R u121 Z2931 121),Z7112,(R u121 Z2931 121),(R u121 Z2931 121)⟩,⟨Z3824,(R (R Z7611 u21 21) u85 85),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R (R (R Z4816 u8 8) u36 36) u72 72),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R Z1120 u21 21),Z5953,(R Z1120 u21 21),(R Z1120 u21 21)⟩,⟨Z2329,(R (R (R Z6807 u21 21) u85 85) u94 94),Z2329,Z2329⟩,⟨(R Z3263 u119 119),Z7267,(R Z3263 u119 119),(R Z3263 u119 119)⟩⟩,⟨⟨(R Z589 u44 44),Z4917,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1307,Z6157,Z1307,Z1307⟩,⟨Z2485,(R Z6930 u119 119),Z2485,Z2485⟩,⟨Z3425,Z7396,Z3425,Z3425⟩⟩,⟨⟨(R Z722 u94 94),Z5372,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1510,(R (R Z6418 u21 21) u85 85),Z1510,Z1510⟩,⟨(R (R Z2803 u102 102) u117 117),Z7041,(R (R Z2803 u102 102) u117 117),(R (R Z2803 u102 102) u117 117)⟩,⟨Z3651,(R Z7516 u94 94),Z3651,Z3651⟩⟩,⟨⟨Z907,Z5649,Z907,Z907⟩,⟨(R (R (R Z1788 u33 33) u36 36) u39 39),(R (R Z6718 u21 21) u85 85),(R (R (R Z1788 u33 33) u36 36) u39 39),(R (R (R Z1788 u33 33) u36 36) u39 39)⟩,⟨(R u57 Z2949 57),(R Z7150 u119 119),(R u57 Z2949 57),(R u57 Z2949 57)⟩,⟨Z3879,(R Z7657 u99 99),Z3879,Z3879⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34303 ok34303)
