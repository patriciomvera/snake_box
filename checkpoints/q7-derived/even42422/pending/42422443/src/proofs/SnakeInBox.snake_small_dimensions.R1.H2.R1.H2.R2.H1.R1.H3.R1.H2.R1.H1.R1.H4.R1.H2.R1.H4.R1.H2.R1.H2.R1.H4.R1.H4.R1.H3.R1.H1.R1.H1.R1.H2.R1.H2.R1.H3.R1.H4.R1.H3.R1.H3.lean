import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1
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
private def s39929 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178761) (lf 8781650066171335786528) (lf 57349)) (node (lf 35736342732825) (lf 1026927929101942830) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115624272032) (lf 8855446047466539712540) (lf 106115624272032) (lf 106115624272032)) (node (lf 7181475939) (lf 891820490371940420) (lf 7181475939) (lf 7181475939))) (node (node (lf 92919001325703) (lf 3506487) (lf 92919001325703) (lf 92919001325703)) (node (lf 11342766215) (lf 1117015865977405536) (lf 11342766215) (lf 11342766215)) (node (lf 876623) (lf 9371846803936382615596) (lf 876623) (lf 876623)) (node (lf 1117024664420122824) (lf 8191047997842755108872) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 14161240211) (lf 3285391) (lf 14161240211) (lf 14161240211)) (node (lf 7583670313) (lf 1080959577745129518) (lf 7583670313) (lf 7583670313)) (node (lf 14430150867) (lf 9371954905720602493000) (lf 14430150867) (lf 14430150867)) (node (lf 16175194321) (lf 720654014295048206) (lf 16175194321) (lf 16175194321))) (node (node (lf 10805780617) (lf 711654507528044572) (lf 10805780617) (lf 10805780617)) (node (lf 12953526425) (lf 9297996766251510611992) (lf 12953526425) (lf 12953526425)) (node (lf 16846151899) (lf 1071955127135223822) (lf 16846151899) (lf 16846151899)) (node (lf 8523833435) (lf 1062963871201493012) (lf 8523833435) (lf 8523833435)))) (node (node (node (lf 1335443) (lf 3277077) (lf 8191291207615796346916) (lf 1335443)) (node (lf 123708011454623) (lf 1135014320561684532) (lf 123708011454623) (lf 123708011454623)) (node (lf 125908377247941) (lf 7895990176750040891422) (lf 125908377247941) (lf 125908377247941)) (node (lf 130307497681093) (lf 129755661099078) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 11611119761) (lf 3227975) (lf 11611119761) (lf 11611119761)) (node (lf 11342766245) (lf 1144050657881211000) (lf 11342766245) (lf 11342766245)) (node (lf 14027432133) (lf 8855337970971087274030) (lf 14027432133) (lf 14027432133)) (node (lf 16846282987) (lf 8781388844198808289288) (lf 16846282987) (lf 16846282987))) (node (node (lf 99516071190675) (lf 3506553) (lf 99516071190675) (lf 99516071190675)) (node (lf 1466531) (lf 1144024266179592264) (lf 1466531) (lf 1466531)) (node (lf 16443416725) (lf 9372063005305799114848) (lf 16443416725) (lf 16443416725)) (node (lf 2056419) (lf 8781541969884674048014) (lf 2056419) (lf 2056419))) (node (node (lf 2214830107) (lf 1144021518205829148) (lf 2214830107) (lf 2214830107)) (node (lf 12550840493) (lf 8264898035527627112476) (lf 12550840493) (lf 12550840493)) (node (lf 1567320846489042972) (lf 936830094340128788) (lf 1567320846489042972) (lf 1567320846489042972)) (node (lf 16980549869) (lf 720660611364814874) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 1613957) (lf 3440927) (lf 1062963874422718532) (lf 1613957)) (node (lf 303139) (lf 1035935129564659776) (lf 303139) (lf 303139)) (node (lf 8486466157489772093634) (lf 8486511167091189219358) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 61029808136231) (lf 135804585246814) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 96216999387271) (lf 3227987) (lf 96216999387271) (lf 96216999387271)) (node (lf 1342130966965354530) (lf 963856091828633628) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 7449731087) (lf 9297996781644673400884) (lf 7449731087) (lf 7449731087)) (node (lf 62129856929839) (lf 936823497874341896) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 5838725143) (lf 107213659177000) (lf 5838725143) (lf 5838725143)) (node (lf 93696104730989123072213014) (lf 1144050654458658936) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14430150857) (lf 882780298319126536) (lf 14430150857) (lf 14430150857)) (node (lf 7852564533) (lf 7674539170375017906196) (lf 7852564533) (lf 7852564533))) (node (node (lf 18144022454287) (lf 878300894658461736) (lf 18144022454287) (lf 18144022454287)) (node (lf 1135012671697354924) (lf 9297942725255005323292) (lf 1135012671697354924) (lf 1135012671697354924)) (node (lf 123710025195679) (lf 1112503467505221658) (lf 123710025195679) (lf 123710025195679)) (node (lf 1148553160883421374) (lf 8191291202118238208026) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 10134610055) (lf 3244331) (lf 129755660681286) (lf 10134610055)) (node (lf 125905692598437) (lf 1026937276360065108) (lf 125905692598437) (lf 125905692598437)) (node (lf 114912455614601) (lf 9298167911833444024360) (lf 114912455614601) (lf 114912455614601)) (node (lf 15504023721) (lf 639585922467348488) (lf 15504023721) (lf 15504023721))) (node (node (lf 114909770817679) (lf 3277151) (lf 114909770817679) (lf 114909770817679)) (node (lf 3154436111) (lf 864783497096069160) (lf 3154436111) (lf 3154436111)) (node (lf 1513271053890756680) (lf 9298276008120105762874) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 140203907735759) (lf 666610818766503950) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10330428900450345598996) (lf 878287699444989976) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1515577) (lf 8264852997332330070040) (lf 1515577) (lf 1515577)) (node (lf 15101141145) (lf 806229005224329230) (lf 15101141145) (lf 15101141145)) (node (lf 974935) (lf 8191093040436098662420) (lf 974935) (lf 974935))) (node (node (lf 122606218076311) (lf 878307491996762156) (lf 122606218076311) (lf 122606218076311)) (node (lf 12953575583) (lf 7822284264148849655836) (lf 12953575583) (lf 12953575583)) (node (lf 6510338129) (lf 129754385874976) (lf 6510338129) (lf 6510338129)) (node (lf 70926889525313) (lf 7305793446681575456800) (lf 70926889525313) (lf 70926889525313))))) (node (node (node (node (lf 548871) (lf 3293449) (lf 1071944680835235872) (lf 548871)) (node (lf 10625756950164884652056) (lf 1116999921649516590) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 680003) (lf 9298185919634883772444) (lf 680003) (lf 680003)) (node (lf 15369789603) (lf 999906881429028932) (lf 15369789603) (lf 15369789603))) (node (node (lf 110511187370117) (lf 3440955) (lf 110511187370117) (lf 110511187370117)) (node (lf 11745419399) (lf 1080989267981631588) (lf 11745419399) (lf 11745419399)) (node (lf 1486246157188972610) (lf 9371909854331165917228) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 1117024664419893416) (lf 7231844327605877866504) (lf 1117024664419893416) (lf 1117024664419893416))) (node (node (lf 46730922074131) (lf 3359091) (lf 46730922074131) (lf 46730922074131)) (node (lf 11216124835161132335144) (lf 1008908580776837178) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 14430134419) (lf 9372081006510169096264) (lf 14430134419) (lf 14430134419)) (node (lf 958563) (lf 1062939681542668302) (lf 958563) (lf 958563))) (node (node (lf 1269787) (lf 878300893853155356) (lf 1269787) (lf 1269787)) (node (lf 9150449853405299277976) (lf 8855446045267516456984) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1126021967331868826) (lf 806229005626982420) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 16980599019) (lf 8781650059574266019860) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 1409359877) (lf 3424537) (lf 1062971568856743972) (lf 1409359877)) (node (lf 123705863938193) (lf 954870335869190202) (lf 123705863938193) (lf 123705863938193)) (node (lf 8412670170696942895236) (lf 8264952079822667284510) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906676933) (lf 108863664685126) (lf 15906676933) (lf 15906676933))) (node (node (lf 94568470151300) (lf 3162443) (lf 94568470151300) (lf 94568470151300)) (node (lf 11342749833) (lf 774702708455473176) (lf 11342749833) (lf 11342749833)) (node (lf 1679557) (lf 9298113871936450363438) (lf 1679557) (lf 1679557)) (node (lf 132507057823917) (lf 8191237149027105013768) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 117110136316053) (lf 3375485) (lf 117110136316053) (lf 117110136316053)) (node (lf 11363716797751741530132) (lf 1080981567977685078) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 47834326425623) (lf 9372081028500401651824) (lf 47834326425623) (lf 47834326425623)) (node (lf 1859763) (lf 8781587005880947834894) (lf 1859763) (lf 1859763))) (node (node (lf 88521223397525) (lf 878304192522305566) (lf 88521223397525) (lf 88521223397525)) (node (lf 16980074653) (lf 6420241642551826022428) (lf 16980074653) (lf 16980074653)) (node (lf 69825498701915) (lf 129754385776660) (lf 69825498701915) (lf 69825498701915)) (node (lf 70927023726655) (lf 1062939682347974682) (lf 70927023726655) (lf 70927023726655)))) (node (node (node (lf 1105927) (lf 3244321) (lf 8781650085962545086532) (lf 1105927)) (node (lf 1017911383462019235) (lf 1144021520621748288) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 8486466157489704943750) (lf 8264925063722461151272) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13208400242012120989734) (lf 130853897240686) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 96217938911367) (lf 3408215) (lf 96217938911367) (lf 96217938911367)) (node (lf 1417381) (lf 1134992877669023772) (lf 1417381) (lf 1417381)) (node (lf 14027448463) (lf 8855446060660679245876) (lf 14027448463) (lf 14027448463)) (node (lf 61030076833839) (lf 1071986462813962248) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 14429659287) (lf 107214464483380) (lf 14429659287) (lf 14429659287)) (node (lf 1515671) (lf 6420169582758764707864) (lf 1515671) (lf 1515671)) (node (lf 16711950551) (lf 891811141637423112) (lf 16711950551) (lf 16711950551)) (node (lf 16712114389) (lf 693635715065659412) (lf 16712114389) (lf 16712114389))) (node (node (lf 52229017165839) (lf 954870334661230632) (lf 52229017165839) (lf 52229017165839)) (node (lf 1135012671294636188) (lf 8412526031313100505116) (lf 1135012671294636188) (lf 1135012671294636188)) (node (lf 140202833862815) (lf 1112519960179884058) (lf 140202833862815) (lf 140202833862815)) (node (lf 70927023841377) (lf 1062971568185655322) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 13356032135) (lf 3211569) (lf 999913475076243536) (lf 13356032135)) (node (lf 8412526040113757855906) (lf 1135023667417153620) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 14027399365) (lf 7084333445201925619756) (lf 14027399365) (lf 14027399365)) (node (lf 16711999657) (lf 7231790284410349322248) (lf 16711999657) (lf 16711999657))) (node (node (lf 114909770817673) (lf 3514795) (lf 114909770817673) (lf 114909770817673)) (node (lf 104465350049934) (lf 1008898685172187176) (lf 104465350049934) (lf 104465350049934)) (node (lf 132505178546321) (lf 9150593972437638709312) (lf 132505178546321) (lf 132505178546321)) (node (lf 9372026984762366017710) (lf 7305604285601620901902) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 84122774184073) (lf 878297595049787416) (lf 84122774184073) (lf 84122774184073)) (node (lf 8120639541) (lf 6420241640352802766872) (lf 8120639541) (lf 8120639541)) (node (lf 1008923978503880856) (lf 806234502782550030) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 2023639) (lf 7305793440084505690132) (lf 2023639) (lf 2023639))) (node (node (lf 122608365592719) (lf 1026927928967725100) (lf 122608365592719) (lf 122608365592719)) (node (lf 17114325179) (lf 9298059818845317169180) (lf 17114325179) (lf 17114325179)) (node (lf 53332689952801) (lf 98417029152800) (lf 53332689952801) (lf 53332689952801)) (node (lf 70926620958785) (lf 8781532972581023940640) (lf 70926620958785) (lf 70926620958785))))) (node (node (node (node (lf 9518817198302440767492) (lf 3244303) (lf 1062957275205369892) (lf 9518817198302440767492)) (node (lf 88521357631641) (lf 878307492533633076) (lf 88521357631641) (lf 88521357631641)) (node (lf 1859779) (lf 9298239962830412316700) (lf 1859779) (lf 1859779)) (node (lf 1876069) (lf 135805525327940) (lf 1876069) (lf 1876069))) (node (node (lf 6198790635083801870468) (lf 3178821) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 22542605918217) (lf 1080990367493259366) (lf 22542605918217) (lf 22542605918217)) (node (lf 1925325) (lf 9372026947921477763116) (lf 1925325) (lf 1925325)) (node (lf 8255299691) (lf 1062937482116726792) (lf 8255299691) (lf 8255299691))) (node (node (lf 29138736029701) (lf 3506547) (lf 29138736029701) (lf 29138736029701)) (node (lf 1369155863667114024) (lf 1080969473349779520) (lf 1369155863667114024) (lf 1369155863667114024)) (node (lf 7852433477) (lf 8855446079352376918102) (lf 7852433477) (lf 7852433477)) (node (lf 111830139851395718072385586) (lf 7674728318260832927758) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 120407194837147) (lf 954870333855924252) (lf 120407194837147) (lf 120407194837147)) (node (lf 11585104751532957909018) (lf 7895918118056491204636) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 8389353501) (lf 738671710735466516) (lf 8389353501) (lf 8389353501)) (node (lf 17114816731) (lf 1071938083765469204) (lf 17114816731) (lf 17114816731)))) (node (node (node (lf 4630683653) (lf 3195163) (lf 129753378979876) (lf 4630683653)) (node (lf 123708011454617) (lf 1116999922454822970) (lf 123708011454617) (lf 123708011454617)) (node (lf 56630687899719) (lf 8412553054010376405022) (lf 56630687899719) (lf 56630687899719)) (node (lf 15369543845) (lf 129756331696208) (lf 15369543845) (lf 15369543845))) (node (node (lf 112161730035844) (lf 3293515) (lf 112161730035844) (lf 112161730035844)) (node (lf 3959791651) (lf 954846693550620696) (lf 3959791651) (lf 3959791651)) (node (lf 6376005711) (lf 9298185929530488422446) (lf 6376005711) (lf 6376005711)) (node (lf 9298240007368016167116) (lf 7674737322161552801800) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 7822230220957885309074) (lf 3539325) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12148056213) (lf 1035951069262037088) (lf 12148056213) (lf 12148056213)) (node (lf 12618104419007622332438) (lf 806222407751811080) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8389599349) (lf 999877191192526862) (lf 8389599349) (lf 8389599349))) (node (node (lf 10537361557) (lf 1008913529518686238) (lf 10537361557) (lf 10537361557)) (node (lf 12953428125) (lf 6641611578635998052380) (lf 12953428125) (lf 12953428125)) (node (lf 69825498701855) (lf 98416223846420) (lf 69825498701855) (lf 69825498701855)) (node (lf 115457138711704186634616894) (lf 1062957274534281242) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 4764803079) (lf 3195173) (lf 1071964472044535876) (lf 4764803079)) (node (lf 29140078370853) (lf 1026930679290298440) (lf 29140078370853) (lf 29140078370853)) (node (lf 44535120453641) (lf 7084360464600666636328) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040911015) (lf 5903597689503081414664) (lf 16040911015) (lf 16040911015))) (node (node (lf 927837190414786694) (lf 3539287) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 1433647) (lf 864777999537930270) (lf 1433647) (lf 1433647)) (node (lf 16040845519) (lf 9371846811632964010042) (lf 16040845519) (lf 16040845519)) (node (lf 110621361578709332567638062) (lf 5903624714399380570126) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 14429708439) (lf 116561319952468) (lf 14429708439) (lf 14429708439)) (node (lf 1466519) (lf 7379400274593406222360) (lf 1466519) (lf 1466519)) (node (lf 16711868569) (lf 999897532694511624) (lf 16711868569) (lf 16711868569)) (node (lf 16980549813) (lf 7674566191972782178324) (lf 16980549813) (lf 16980549813))) (node (node (lf 88521357615247) (lf 1035935127954047016) (lf 88521357615247) (lf 88521357615247)) (node (lf 8523358271) (lf 7379535384781250838556) (lf 8523358271) (lf 8523358271)) (node (lf 140202699514015) (lf 1112496870838009888) (lf 140202699514015) (lf 140202699514015)) (node (lf 70927023808577) (lf 129752707891226) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 40134926082057) (lf 3424565) (lf 1071986468585324638) (lf 40134926082057)) (node (lf 8412526040113757855876) (lf 1080981571400237142) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 13490495625) (lf 8412499018511429255212) (lf 13490495625) (lf 13490495625)) (node (lf 16175112361) (lf 1062930885046861832) (lf 16175112361) (lf 16175112361))) (node (node (lf 5570207763) (lf 3539301) (lf 5570207763) (lf 5570207763)) (node (lf 1071961176664227982) (lf 954857688666898476) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8855378520966094717072) (lf 9298239982621621616704) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 9372022478413690945710) (lf 8781343811501069385742) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10268893321) (lf 900827138058944536) (lf 10268893321) (lf 10268893321)) (node (lf 3825541145) (lf 9297942723055982067736) (lf 3825541145) (lf 3825541145)) (node (lf 1117015867118911640) (lf 1112497969141694478) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 1693419988264583224) (lf 8781532965983954173972) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 8191210140627843104910) (lf 1144021519279570988) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1581121) (lf 8855392004271011168284) (lf 1581121) (lf 1581121)) (node (lf 8657838113) (lf 936838887815667748) (lf 8657838113) (lf 8657838113)) (node (lf 3227907) (lf 1062958374448578592) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1597573) (lf 3522835) (lf 8191246171619522560036) (lf 1597573)) (node (lf 106113677910169) (lf 1026927929504596020) (lf 106113677910169) (lf 106113677910169)) (node (lf 11953940565910847266882) (lf 6420241643651337650206) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 1603345245797105700) (lf 936857586157355078) (lf 1603345245797105700) (lf 1603345245797105700))) (node (node (lf 7379454317793767399558) (lf 3293509) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 31338833158153) (lf 1117024662070427760) (lf 31338833158153) (lf 31338833158153)) (node (lf 1794243) (lf 9150422825756193669166) (lf 1794243) (lf 1794243)) (node (lf 16040960235) (lf 7305649318299359805448) (lf 16040960235) (lf 16040960235))) (node (node (lf 83418980732527781374738436) (lf 3408249) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 417827) (lf 963880281084444744) (lf 417827) (lf 417827)) (node (lf 14295916693) (lf 9150666047623862812768) (lf 14295916693) (lf 14295916693)) (node (lf 2007251) (lf 882783600880680974) (lf 2007251) (lf 2007251))) (node (node (lf 981886983818403986) (lf 1035935127148740636) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12953542837) (lf 6420223628153316507676) (lf 12953542837) (lf 12953542837)) (node (lf 8389304349) (lf 891811142442729492) (lf 8389304349) (lf 8389304349)) (node (lf 2072701) (lf 7674566195271317061658) (lf 2072701) (lf 2072701)))) (node (node (node (lf 11074084997) (lf 3326235) (lf 1062958376864497732) (lf 11074084997)) (node (lf 8265006124671624773784) (lf 954870336271843392) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 98530627489893313900199942) (lf 8265006123018195828766) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 134705543946405) (lf 114361222824016) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 1216014783430647814) (lf 3244369) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 7181131811) (lf 774704907478728732) (lf 7181131811) (lf 7181131811)) (node (lf 7449731143) (lf 7896044232040197341236) (lf 7449731143) (lf 7449731143)) (node (lf 9298226494919463764140) (lf 891787501600555016) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1677910035) (lf 3506559) (lf 1677910035) (lf 1677910035)) (node (lf 9002839869819446395028) (lf 1144037460319125600) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14967038151) (lf 806229004821676040) (lf 14967038151) (lf 14967038151)) (node (lf 8389566565) (lf 5903651739295679725588) (lf 8389566565) (lf 8389566565))) (node (node (lf 1319069) (lf 1135014319085289502) (lf 1319069) (lf 1319069)) (node (lf 16980025517) (lf 8264925057125391384604) (lf 16980025517) (lf 16980025517)) (node (lf 105784551419033653416149022) (lf 806234503587856410) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 140203773386943) (lf 8191246166121964421146) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 9597689991) (lf 3375401) (lf 936857582734803014) (lf 9597689991)) (node (lf 88253503491431971867082756) (lf 1135017070347386952) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13490512069) (lf 9371846801737359360040) (lf 13490512069) (lf 13490512069)) (node (lf 9076870067985174806694) (lf 7674485120582419595272) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10805715087) (lf 3277149) (lf 10805715087) (lf 10805715087)) (node (lf 909359) (lf 1134993977180651550) (lf 909359) (lf 909359)) (node (lf 12396716473473078771784) (lf 8486529196882861523002) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 140203907735787) (lf 7674512145478718750734) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 18143619751945) (lf 131954482741360) (lf 18143619751945) (lf 18143619751945)) (node (lf 1368215) (lf 8486204919017992585240) (lf 1368215) (lf 1368215)) (node (lf 16711852233) (lf 135805524836360) (lf 16711852233) (lf 16711852233)) (node (lf 9298276040562678857908) (lf 720657312829931540) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 105014166282383) (lf 1144021519011135528) (lf 105014166282383) (lf 105014166282383)) (node (lf 4228243487) (lf 8412553052910864777244) (lf 4228243487) (lf 4228243487)) (node (lf 9371954918371161129118) (lf 1112497970349654048) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 70926889590897) (lf 8191093047033168429088) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 9740205152083657170950) (lf 3359031) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 6912598055) (lf 1026943873429831776) (lf 6912598055) (lf 6912598055)) (node (lf 14027399305) (lf 9371729710346070769708) (lf 14027399305) (lf 14027399305)) (node (lf 16712081609) (lf 6051225685288554807304) (lf 16712081609) (lf 16712081609))) (node (node (lf 10134659219) (lf 3457383) (lf 10134659219) (lf 10134659219)) (node (lf 4362461225) (lf 954858788178526254) (lf 4362461225) (lf 4362461225)) (node (lf 5839167571) (lf 9372081002112122585152) (lf 5839167571) (lf 5839167571)) (node (lf 7584211025) (lf 7674566188674247294990) (lf 7584211025) (lf 7584211025))) (node (node (lf 101715094446217) (lf 1080971123154092056) (lf 101715094446217) (lf 101715094446217)) (node (lf 12416622761) (lf 7822257240352062128152) (lf 12416622761) (lf 12416622761)) (node (lf 1007707) (lf 129751901954062) (lf 1007707) (lf 1007707)) (node (lf 2056315) (lf 1062958373643272212) (lf 2056315) (lf 2056315))) (node (node (lf 35736342749213) (lf 900827139535339566) (lf 35736342749213) (lf 35736342749213)) (node (lf 4362543137) (lf 8486466129995403804700) (lf 4362543137) (lf 4362543137)) (node (lf 123710025113761) (lf 129753378906148) (lf 123710025113761) (lf 123710025113761)) (node (lf 3416479) (lf 1062963872006799392) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 155653) (lf 3211529) (lf 999887086797176864) (lf 155653)) (node (lf 53328528777241) (lf 1035935128356700206) (lf 53328528777241) (lf 53328528777241)) (node (lf 1597507) (lf 9298167905236374257692) (lf 1597507) (lf 1597507)) (node (lf 7181492323) (lf 1112497972765573188) (lf 7181492323) (lf 7181492323))) (node (node (lf 84122371432581) (lf 3522871) (lf 84122371432581) (lf 84122371432581)) (node (lf 15503532199) (lf 1135030264486920288) (lf 15503532199) (lf 15503532199)) (node (lf 745539) (lf 8265096202707324796972) (lf 745539) (lf 745539)) (node (lf 1117024664420122792) (lf 1062934183581794312) (lf 1117024664420122792) (lf 1117024664420122792))) (node (node (lf 7748434236364146507923) (lf 3309935) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7583834157) (lf 1135002773273673774) (lf 7583834157) (lf 7583834157)) (node (lf 14698586323) (lf 9371972920119112007752) (lf 14698586323) (lf 14698586323)) (node (lf 16175177937) (lf 7231862345302922264590) (lf 16175177937) (lf 16175177937))) (node (node (lf 12416458905) (lf 878288799225069596) (lf 12416458905) (lf 12416458905)) (node (lf 16711688377) (lf 7822284261949826400280) (lf 16711688377) (lf 16711688377)) (node (lf 14967070875) (lf 1112519959374577678) (lf 14967070875) (lf 14967070875)) (node (lf 8523833403) (lf 8781587009179482718228) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 1597587) (lf 3326229) (lf 1062963872275234852) (lf 1597587)) (node (lf 88521223381137) (lf 1144021519816441908) (lf 88521223381137) (lf 88521223381137)) (node (lf 8412670172896167502018) (lf 8264925058224903012382) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 130307497681061) (lf 129755660607558) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 13758603409) (lf 3293511) (lf 13758603409) (lf 13758603409)) (node (lf 11342766217) (lf 1144052856904466556) (lf 11342766217) (lf 11342766217)) (node (lf 15906513101) (lf 9371846805035894243374) (lf 15906513101) (lf 15906513101)) (node (lf 1126030764565946594) (lf 738665114269679624) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 99516339658901) (lf 3539321) (lf 99516339658901) (lf 99516339658901)) (node (lf 1466515) (lf 1008922874427998292) (lf 1466515) (lf 1466515)) (node (lf 1098995421161226388) (lf 9372081019704308629600) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2056403) (lf 891790800135438350) (lf 2056403) (lf 2056403))) (node (node (lf 1946378261) (lf 878294296917508126) (lf 1946378261) (lf 1946378261)) (node (lf 12550840477) (lf 8412471988117571960860) (lf 12550840477) (lf 12550840477)) (node (lf 1567320846086340636) (lf 1112503467102568468) (lf 1567320846086340636) (lf 1567320846086340636)) (node (lf 139105000128748) (lf 7305649328194964455450) (lf 139105000128748) (lf 139105000128748)))) (node (node (node (lf 11074183301) (lf 3490079) (lf 8781587035567761784900) (lf 11074183301)) (node (lf 11208532131) (lf 1080971125838446656) (lf 11208532131) (lf 11208532131)) (node (lf 7896134315035445444742) (lf 8855446048566051340318) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 13208400242012121219142) (lf 130857722863726) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 113809185431687) (lf 3375445) (lf 113809185431687) (lf 113809185431687)) (node (lf 1342130966965370914) (lf 1008892088102420508) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 14027448519) (lf 7822284277342989189172) (lf 14027448519) (lf 14027448519)) (node (lf 69826572574823) (lf 1062971566977695752) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10268893331) (lf 107213927612460) (lf 10268893331) (lf 10268893331)) (node (lf 1515699) (lf 1144052853481914492) (lf 1515699) (lf 1515699)) (node (lf 16711868629) (lf 882803942382665736) (lf 16711868629) (lf 16711868629)) (node (lf 7852433461) (lf 8191048004439824875540) (lf 7852433461) (lf 7852433461))) (node (node (lf 52229017165851) (lf 878304193193394216) (lf 52229017165851) (lf 52229017165851)) (node (lf 1135012671697354908) (lf 9371729701549977747484) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 140202833862871) (lf 1112511164086730778) (lf 140202833862871) (lf 140202833862871)) (node (lf 9408965512754617893054) (lf 1062963871604146202) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 11208351879) (lf 3309867) (lf 1071965571556163654) (lf 11208351879)) (node (lf 125906229469349) (lf 1035944475614822484) (lf 125906229469349) (lf 125906229469349)) (node (lf 1646791) (lf 9371954888128416448552) (lf 1646791) (lf 1646791)) (node (lf 16712081639) (lf 5682263782215928414216) (lf 16712081639) (lf 16712081639))) (node (node (lf 10805715081) (lf 3293535) (lf 10805715081) (lf 10805715081)) (node (lf 7449468943) (lf 900812294115098664) (lf 7449468943) (lf 7449468943)) (node (lf 132505178579089) (lf 8265042170506912530496) (lf 132505178579089) (lf 132505178579089)) (node (lf 140203907735727) (lf 5903651735997144842254) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10330428896601853558792) (lf 878294296514854936) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4362543157) (lf 9297870665461944008728) (lf 4362543157) (lf 4362543157)) (node (lf 16711950489) (lf 806232303759261710) (lf 16711950489) (lf 16711950489)) (node (lf 2040055) (lf 1062939681945321492) (lf 2040055) (lf 2040055))) (node (node (lf 105014032031887) (lf 900827139401121836) (lf 105014032031887) (lf 105014032031887)) (node (lf 17114341567) (lf 8265006121918684200988) (lf 17114341567) (lf 17114341567)) (node (lf 8657838175) (lf 129753110470688) (lf 8657838175) (lf 8657838175)) (node (lf 70926889394241) (lf 7674728328156437577760) (lf 70926889394241) (lf 70926889394241))))) (node (node (node (node (lf 286739) (lf 3326217) (lf 7305793448880598712356) (lf 286739)) (node (lf 10625756967207516225564) (lf 1135014320159031342) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1614019) (lf 9150620974244193681436) (lf 1614019) (lf 1614019)) (node (lf 15504007331) (lf 129755525972019) (lf 15504007331) (lf 15504007331))) (node (node (lf 92919001391241) (lf 3506491) (lf 92919001391241) (lf 92919001391241)) (node (lf 15503581351) (lf 1117018065000661092) (lf 15503581351) (lf 15503581351)) (node (lf 1695949) (lf 8855446056262632734764) (lf 1695949) (lf 1695949)) (node (lf 1117024664285675688) (lf 7305631303900850290696) (lf 1117024664285675688) (lf 1117024664285675688))) (node (node (lf 46732801122323) (lf 3391859) (lf 46732801122323) (lf 46732801122323)) (node (lf 1369155862459154472) (lf 1116994971833925690) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 8043744303020015894674) (lf 8412724220483030745172) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 958547) (lf 8781388847497343172622) (lf 958547) (lf 958547))) (node (node (lf 32437673631771) (lf 878304192388087836) (lf 32437673631771) (lf 32437673631771)) (node (lf 1531963) (lf 6420178592157042720796) (lf 1531963) (lf 1531963)) (node (lf 6510305365) (lf 806232304161914900) (lf 6510305365) (lf 6510305365)) (node (lf 16980599003) (lf 999880489727410196) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 2483101701) (lf 3490073) (lf 8781650068370359042084) (lf 2483101701)) (node (lf 123708011454621) (lf 1008913531397734458) (lf 123708011454621) (lf 123708011454621)) (node (lf 8412670172895966150788) (lf 9297969747952281223198) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906676901) (lf 135802974634054) (lf 15906676901) (lf 15906676901))) (node (node (lf 112160656195716) (lf 3195211) (lf 112160656195716) (lf 112160656195716)) (node (lf 12416524425) (lf 783709907710230552) (lf 12416524425) (lf 12416524425)) (node (lf 1941709) (lf 8855446057362144362542) (lf 1941709) (lf 1941709)) (node (lf 139104396091565) (lf 1062957273326321672) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 117110136348821) (lf 3391869) (lf 117110136348821) (lf 117110136348821)) (node (lf 93091568007182266614972436) (lf 1117010364996714582) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 52232641372183) (lf 9372081032898448162936) (lf 52232641372183) (lf 52232641372183)) (node (lf 1728691) (lf 936826796409225230) (lf 1728691) (lf 1728691))) (node (node (lf 10805813403) (lf 878307491057238046) (lf 10805813403) (lf 10805813403)) (node (lf 12953493677) (lf 7822194192156302082076) (lf 12953493677) (lf 12953493677)) (node (lf 53332690034719) (lf 129752305164308) (lf 53332690034719) (lf 53332690034719)) (node (lf 70927023595583) (lf 738675009874329626) (lf 70927023595583) (lf 70927023595583)))) (node (node (node (lf 1006706695) (lf 3277089) (lf 999906878006476868) (lf 1006706695)) (node (lf 1351717) (lf 954873085252239432) (lf 1351717) (lf 1351717)) (node (lf 1646665) (lf 9297942731852075089960) (lf 1646665) (lf 1646665)) (node (lf 16040911075) (lf 135805658988654) (lf 16040911075) (lf 16040911075))) (node (node (lf 113811198697607) (lf 3424599) (lf 113811198697607) (lf 113811198697607)) (node (lf 15906218149) (lf 783713206245113886) (lf 15906218149) (lf 15906218149)) (node (lf 14966972615) (lf 9298167918430513791028) (lf 14966972615) (lf 14966972615)) (node (lf 69826438291503) (lf 129751499931656) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10671546515) (lf 107214867136570) (lf 10671546515) (lf 10671546515)) (node (lf 2023609) (lf 6641530511643681980440) (lf 2023609) (lf 2023609)) (node (lf 15101255833) (lf 1112497968739041288) (lf 15101255833) (lf 15101255833)) (node (lf 16712114357) (lf 6051252713483388846100) (lf 16712114357) (lf 16712114357))) (node (node (lf 52228882915343) (lf 963877533915988008) (lf 52228882915343) (lf 52228882915343)) (node (lf 1564735) (lf 8486313007608072929308) (lf 1564735) (lf 1564735)) (node (lf 140202699612375) (lf 806234503990509600) (lf 140202699612375) (lf 140202699612375)) (node (lf 70927023841345) (lf 8781650062872800903194) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 7305658333200028598407) (lf 3309873) (lf 1071986467645800528) (lf 7305658333200028598407)) (node (lf 8412490009117514285188) (lf 1144030866671910996) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14027399365) (lf 7379481350381815316524) (lf 14027399365) (lf 14027399365)) (node (lf 15503794345) (lf 7305577260705321746440) (lf 15503794345) (lf 15503794345))) (node (node (lf 936836693155233928) (lf 3375461) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 130854635823270) (lf 1080956279210246184) (lf 130854635823270) (lf 130854635823270)) (node (lf 132506252353681) (lf 9298167925027583557696) (lf 132506252353681) (lf 132506252353681)) (node (lf 8855513644349823500462) (lf 7674539167076483022862) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10268893333) (lf 878300893584719896) (lf 10268893333) (lf 10268893333)) (node (lf 4362543145) (lf 6862963498122637312024) (lf 4362543145) (lf 4362543145)) (node (lf 1117015867253227672) (lf 738668412200583182) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 2039929) (lf 7674728321559367811092) (lf 2039929) (lf 2039929))) (node (node (lf 7010483411371519295630) (lf 1080971124496269356) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12819226783) (lf 9371846795140289593372) (lf 12819226783) (lf 12819226783)) (node (lf 70925010329633) (lf 882803944261713956) (lf 70925010329633) (lf 70925010329633)) (node (lf 70926084087873) (lf 882793496485330976) (lf 70926084087873) (lf 70926084087873))))) (node (node (node (node (lf 1106053) (lf 3260687) (lf 8781532974780047196196) (lf 1106053)) (node (lf 88521357631633) (lf 900827139937992756) (lf 88521357631633) (lf 88521357631633)) (node (lf 1613893) (lf 9372026939125384740892) (lf 1613893) (lf 1613893)) (node (lf 55531981545509) (lf 1071964475467087940) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 7379382255801213173892) (lf 3195205) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 2751782921) (lf 1117019164512288870) (lf 2751782921) (lf 2751782921)) (node (lf 1695939) (lf 7822230230848925761582) (lf 1695939) (lf 1695939)) (node (lf 909419) (lf 8781370829800298774536) (lf 909419) (lf 909419))) (node (node (lf 46732801155093) (lf 3539315) (lf 46732801155093) (lf 46732801155093)) (node (lf 1466419) (lf 1116998270368809024) (lf 1466419) (lf 1466419)) (node (lf 5704818709) (lf 9150621006130030886998) (lf 5704818709) (lf 5704818709)) (node (lf 2023669) (lf 8191237152325639897102) (lf 2023669) (lf 2023669))) (node (node (lf 837756402579759250) (lf 963877533110681628) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12819325083) (lf 8264852999531353325596) (lf 12819325083) (lf 12819325083)) (node (lf 8389402709) (lf 1112479277846396948) (lf 8389402709) (lf 8389402709)) (node (lf 17114816699) (lf 6051252716781923729434) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 4630814725) (lf 3244315) (lf 1071946879858491428) (lf 4630814725)) (node (lf 123708011454609) (lf 1135014320964337722) (lf 123708011454609) (lf 123708011454609)) (node (lf 47833655336967) (lf 8486340030305348829214) (lf 47833655336967) (lf 47833655336967)) (node (lf 134706081079493) (lf 135805525426256) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 1171471) (lf 3342667) (lf 1171471) (lf 1171471)) (node (lf 7181131821) (lf 1080947483117223960) (lf 7181131821) (lf 7181131821)) (node (lf 7449747535) (lf 9372026949020989390894) (lf 7449747535) (lf 7449747535)) (node (lf 9298240007368016167084) (lf 8191246156226359771144) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 7822230218758660702340) (lf 3359103) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16443154597) (lf 1080987065535823968) (lf 16443154597) (lf 16443154597)) (node (lf 12618104422856248573974) (lf 806225706286743560) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8121131109) (lf 1071986463216615438) (lf 8121131109) (lf 8121131109))) (node (node (lf 1286299) (lf 1026927928028200990) (lf 1286299) (lf 1286299)) (node (lf 16980123821) (lf 6862972507520915324956) (lf 16980123821) (lf 16980123821)) (node (lf 69825364451359) (lf 135799619190804) (lf 69825364451359) (lf 69825364451359)) (node (lf 115457101795695841518534718) (lf 8781532969282489057306) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1543626759) (lf 3227941) (lf 8191291226307494019142) (lf 1543626759)) (node (lf 55528357437477) (lf 1035937878545055816) (lf 55528357437477) (lf 55528357437477)) (node (lf 44535120437257) (lf 8412553059507934543912) (lf 44535120437257) (lf 44535120437257)) (node (lf 15503777959) (lf 6051171642093026263048) (lf 15503777959) (lf 15503777959))) (node (node (lf 927837191354318991) (lf 3178845) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 385063) (lf 963857191340261406) (lf 385063) (lf 385063)) (node (lf 14966972559) (lf 9150548933142830039098) (lf 14966972559) (lf 14966972559)) (node (lf 110621361578709332299202606) (lf 6051198666989325418510) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 7895918115861830975622) (lf 123158389719136) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564839) (lf 7895909108658213191704) (lf 1564839) (lf 1564839)) (node (lf 15101239497) (lf 129751499300872) (lf 15101239497) (lf 15101239497)) (node (lf 16443547861) (lf 8191075026037589147668) (lf 16443547861) (lf 16443547861))) (node (node (lf 105014166282395) (lf 1080971124227833896) (lf 105014166282395) (lf 105014166282395)) (node (lf 4228341807) (lf 7822257242551085383708) (lf 4228341807) (lf 4228341807)) (node (lf 9371954918371161194702) (lf 891800691847618592) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 70927023743073) (lf 7231862355198526914592) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 9740061028098481635332) (lf 3473717) (lf 129757271294046) (lf 9740061028098481635332)) (node (lf 1368103) (lf 1117010368419266646) (lf 1368103) (lf 1368103)) (node (lf 13490495625) (lf 8855220876281263800364) (lf 13490495625) (lf 13490495625)) (node (lf 16711983305) (lf 8781316786604770230280) (lf 16711983305) (lf 16711983305))) (node (node (lf 1812127763) (lf 3359079) (lf 1812127763) (lf 1812127763)) (node (lf 1071961176664227982) (lf 1026915282704957484) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8855446076609906966672) (lf 9372026958916594040896) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1974385) (lf 693632416530776078) (lf 1974385) (lf 1974385))) (node (node (lf 88520954912905) (lf 954870333587488792) (lf 88520954912905) (lf 88520954912905)) (node (lf 8120639529) (lf 6862999526919656341528) (lf 8120639529) (lf 8120639529)) (node (lf 1794139) (lf 936847138313863182) (lf 1794139) (lf 1794139)) (node (lf 1693423836756623416) (lf 882786899415564308) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 8191210140627843072142) (lf 878300895061114926) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 4362592289) (lf 9150539909450900865052) (lf 4362592289) (lf 4362592289)) (node (lf 70925010214945) (lf 936847139790258212) (lf 70925010214945) (lf 70925010214945)) (node (lf 3260675) (lf 8781541979780278698016) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1204359) (lf 3178773) (lf 1062958374717014052) (lf 1204359)) (node (lf 123705863954585) (lf 1035935128759353396) (lf 123705863954585) (lf 123705863954585)) (node (lf 11953868501719538221060) (lf 7895981169550786134046) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15906676963) (lf 936857582130823238) (lf 15906676963) (lf 15906676963))) (node (node (lf 7379454317793767399556) (lf 3342661) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 3825541129) (lf 1135039060579942512) (lf 3825541129) (lf 3825541129)) (node (lf 1925315) (lf 8265006131814288850990) (lf 1925315) (lf 1925315)) (node (lf 15906726115) (lf 7674584199774221926408) (lf 15906726115) (lf 15906726115))) (node (node (lf 83418980840616371656237074) (lf 3424633) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 417811) (lf 1008916277358231624) (lf 417811) (lf 417811)) (node (lf 117112149942421) (lf 9298240000213807661152) (lf 117112149942421) (lf 117112149942421)) (node (lf 2007219) (lf 7674737325460087685134) (lf 2007219) (lf 2007219))) (node (node (lf 981886983952621714) (lf 1080971123422527516) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12953542829) (lf 6641584557038233780252) (lf 12953542829) (lf 12953542829)) (node (lf 1567320846489043028) (lf 891794098066341908) (lf 1567320846489043028) (lf 1567320846489043028)) (node (lf 8658067573) (lf 8191075029336124031002) (lf 8658067573) (lf 8658067573)))) (node (node (node (lf 13221568645) (lf 3375389) (lf 8781541999571487998020) (lf 13221568645)) (node (lf 8265006124671624741008) (lf 963877535526600768) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 98531217785703672605851654) (lf 9371846796239801221150) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9003074083391570215076) (lf 135803645722704) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1216014783430770703) (lf 3260753) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1342104577880981538) (lf 783712106733486108) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 5302181903) (lf 8264979113515059462196) (lf 5302181903) (lf 5302181903)) (node (lf 9298240007367613317292) (lf 8191291192222633558024) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 2080579607) (lf 107212585435160) (lf 2080579607) (lf 2080579607)) (node (lf 466983) (lf 1080990364070707302) (lf 466983) (lf 466983)) (node (lf 14430036119) (lf 806232303356608520) (lf 14430036119) (lf 14430036119)) (node (lf 8389566549) (lf 6051225691885624573972) (lf 8389566549) (lf 8389566549))) (node (node (lf 1286293) (lf 1144021518340046878) (lf 1286293) (lf 1286293)) (node (lf 16980025501) (lf 8412499009715336232988) (lf 16980025501) (lf 16980025501)) (node (lf 105785658228184424664121374) (lf 882803943590625306) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 1148555360443678942) (lf 1062958374045925402) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 10134560903) (lf 3457321) (lf 1062971571138445382) (lf 10134560903)) (node (lf 88255274378863047984037892) (lf 1144024269602144328) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 110514274869385) (lf 8265096200508301541416) (lf 110514274869385) (lf 110514274869385)) (node (lf 16175128805) (lf 8190993954647226564616) (lf 16175128805) (lf 16175128805))) (node (node (lf 14026940559) (lf 3342685) (lf 14026940559) (lf 14026940559)) (node (lf 3154436111) (lf 1144001176435408926) (lf 3154436111) (lf 3154436111)) (node (lf 1513262256791076936) (lf 9298185936127558189114) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 140203907735783) (lf 8191020979543525720078) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 31337759285257) (lf 136352529252472) (lf 31337759285257) (lf 31337759285257)) (node (lf 2023591) (lf 9150287705672744402968) (lf 2023591) (lf 2023591)) (node (lf 14295834777) (lf 1071955126732570632) (lf 14295834777) (lf 14295834777)) (node (lf 991351) (lf 7231862348601457147924) (lf 991351) (lf 991351))) (node (node (lf 122606352326799) (lf 783720897659125804) (lf 122606352326799) (lf 122606352326799)) (node (lf 8523341855) (lf 8486340029205837201436) (lf 8523341855) (lf 8523341855)) (node (lf 9371954918370892693662) (lf 936847139521822752) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 70926889590881) (lf 1062939682750627872) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 9740205152083657170948) (lf 3408183) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 88859811084653856798556166) (lf 1035951072684589152) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1646729) (lf 8855247897879028072492) (lf 1646729) (lf 1646729)) (node (lf 16712081577) (lf 7231817306008113594376) (lf 16712081577) (lf 16712081577))) (node (node (lf 10403094675) (lf 3506535) (lf 10403094675) (lf 10403094675)) (node (lf 7583686697) (lf 963865987433283630) (lf 7583686697) (lf 7583686697)) (node (lf 6107603027) (lf 9371900862525073948744) (lf 6107603027) (lf 6107603027)) (node (lf 8657969233) (lf 8191075022739054264334) (lf 8657969233) (lf 8657969233))) (node (node (lf 10268876937) (lf 1116999920173121560) (lf 10268876937) (lf 10268876937)) (node (lf 12416622745) (lf 8264979098121896673304) (lf 12416622745) (lf 12416622745)) (node (lf 745499) (lf 129754385727502) (lf 745499) (lf 745499)) (node (lf 8523849851) (lf 8781541973183208931348) (lf 8523849851) (lf 8523849851))) (node (node (lf 53328528793629) (lf 954870335063883822) (lf 53328528793629) (lf 53328528793629)) (node (lf 8657575969) (lf 9298122869240100470812) (lf 8657575969) (lf 8657575969)) (node (lf 15101206689) (lf 135805525065764) (lf 15101206689) (lf 15101206689)) (node (lf 3514795) (lf 8781587015776552484896) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 155655) (lf 3227913) (lf 1071986464424575008) (lf 155655)) (node (lf 53330676293657) (lf 1080959575597277230) (lf 53330676293657) (lf 53330676293657)) (node (lf 565315) (lf 9371954881531346681884) (lf 565315) (lf 565315)) (node (lf 15504023779) (lf 936856486645727300) (lf 15504023779) (lf 15504023779))) (node (node (lf 110510650499205) (lf 3359035) (lf 110510650499205) (lf 110510650499205)) (node (lf 11745419427) (lf 1144037463741677664) (lf 11745419427) (lf 11745419427)) (node (lf 876611) (lf 9298113870836938735660) (lf 876611) (lf 876611)) (node (lf 1080990369708572840) (lf 8781343808202534502408) (lf 1080990369708572840) (lf 1080990369708572840))) (node (node (lf 1220629) (lf 3342703) (lf 1220629) (lf 1220629)) (node (lf 7583834153) (lf 954862086713409588) (lf 7583834153) (lf 7583834153)) (node (lf 14295916691) (lf 9371981927318366765128) (lf 14295916691) (lf 14295916691)) (node (lf 132507124990160) (lf 7674584203072756809742) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 12416393353) (lf 878294296783290396) (lf 12416393353) (lf 12416393353)) (node (lf 12416524441) (lf 9371846792941266337816) (lf 12416524441) (lf 12416524441)) (node (lf 14698569883) (lf 98415821193230) (lf 14698569883) (lf 14698569883)) (node (lf 8255266875) (lf 936830094944108564) (lf 8255266875) (lf 8255266875)))) (node (node (node (lf 1597603) (lf 3375385) (lf 8781587017975575740452) (lf 1597603)) (node (lf 106113677893785) (lf 878307492936286266) (lf 106113677893785) (lf 106113677893785)) (node (lf 7822338331541218279556) (lf 8855220868584682405918) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 125909316706469) (lf 135805525344326) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 13758734481) (lf 3342663) (lf 13758734481) (lf 13758734481)) (node (lf 101716168319113) (lf 702645114417414168) (lf 101716168319113) (lf 101716168319113)) (node (lf 1712333) (lf 8265096203806836424750) (lf 1712333) (lf 1712333)) (node (lf 132507057873125) (lf 7305793433487435923464) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 117108525703317) (lf 3187075) (lf 117108525703317) (lf 117108525703317)) (node (lf 1482805) (lf 1135023663994601556) (lf 1482805) (lf 1482805)) (node (lf 1761367) (lf 9298276037806919712880) (lf 1761367) (lf 1761367)) (node (lf 2056371) (lf 8191291195521168441358) (lf 2056371) (lf 2056371))) (node (node (lf 2214830101) (lf 878296495940796446) (lf 2214830101) (lf 2214830101)) (node (lf 12550774941) (lf 8486258964412544385052) (lf 12550774941) (lf 12550774941)) (node (lf 1567320846488993820) (lf 999897533499818004) (lf 1567320846488993820) (lf 1567320846488993820)) (node (lf 2089087) (lf 7674584209669826576410) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13221666949) (lf 3178785) (lf 936856483223175236) (lf 13221666949)) (node (lf 15235063971) (lf 1116999922857476160) (lf 15235063971) (lf 15235063971)) (node (lf 8486430125394151096454) (lf 6420241649148895789096) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13208400242012121219110) (lf 135805659873390) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 96217938927759) (lf 3490133) (lf 96217938927759) (lf 96217938927759)) (node (lf 1417261) (lf 1035913685866692636) (lf 1417261) (lf 1417261)) (node (lf 14966989007) (lf 9371846808334429126708) (lf 14966989007) (lf 14966989007)) (node (lf 62129856897071) (lf 8781650052977196253192) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 10671562903) (lf 95667175841838) (lf 10671562903) (lf 10671562903)) (node (lf 1564857) (lf 5829873772398985314328) (lf 1564857) (lf 1564857)) (node (lf 14430150809) (lf 1112496869227397128) (lf 14430150809) (lf 14430150809)) (node (lf 16980582645) (lf 1062934184387100692) (lf 16980582645) (lf 16980582645))) (node (node (lf 18144022421519) (lf 878307491728326696) (lf 18144022421519) (lf 18144022421519)) (node (lf 1135012671697289372) (lf 6862999529118679597084) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 123710025162911) (lf 129754385825818) (lf 123710025162911) (lf 123710025162911)) (node (lf 70927023841401) (lf 8781587012478017601562) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 13355835527) (lf 3326251) (lf 1062971571809534032) (lf 13355835527)) (node (lf 125906229436549) (lf 1080980471888609364) (lf 125906229436549) (lf 125906229436549)) (node (lf 13490512009) (lf 9372026945722454507560) (lf 13490512009) (lf 13490512009)) (node (lf 16175128777) (lf 5903624711100845686792) (lf 16175128777) (lf 16175128777))) (node (node (lf 14026940553) (lf 3318163) (lf 14026940553) (lf 14026940553)) (node (lf 131403384938639) (lf 954855489643642920) (lf 131403384938639) (lf 131403384938639)) (node (lf 132506252353737) (lf 8855392024062220468288) (lf 132506252353737) (lf 132506252353737)) (node (lf 140203773452463) (lf 6051225688587089690638) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10330428900450345598984) (lf 774702703288090648) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 3825639465) (lf 6346436649659320827928) (lf 3825639465) (lf 3825639465)) (node (lf 16711753881) (lf 1112477078420455438) (lf 16711753881) (lf 16711753881)) (node (lf 2089207) (lf 8781388850795878055956) (lf 2089207) (lf 2089207))) (node (node (lf 122606218076303) (lf 954870334929666092) (lf 122606218076303) (lf 122606218076303)) (node (lf 12819325103) (lf 7822320292945868685340) (lf 12819325103) (lf 12819325103)) (node (lf 6510338081) (lf 135805525032992) (lf 6510338081) (lf 6510338081)) (node (lf 70926621089889) (lf 8191237162221244547104) (lf 70926621089889) (lf 70926621089889))))) (node (node (node (node (lf 548883) (lf 3162383) (lf 7674728330355460833316) (lf 548883)) (node (lf 10625756967207516225560) (lf 1144021519413788718) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 1630403) (lf 9298194926834138529820) (lf 1630403) (lf 1630403)) (node (lf 15772442787) (lf 129755526881348) (lf 15772442787) (lf 15772442787))) (node (node (lf 110511187435657) (lf 3350935) (lf 110511187435657) (lf 110511187435657)) (node (lf 15503515783) (lf 1135032463510175844) (lf 15503515783) (lf 15503515783)) (node (lf 1679555) (lf 9298167914032467279916) (lf 1679555) (lf 1679555)) (node (lf 1925227) (lf 7674566185375712411656) (lf 1925227) (lf 1925227))) (node (node (lf 29139004497941) (lf 3424627) (lf 29139004497941) (lf 29139004497941)) (node (lf 1369155863667130412) (lf 1135009370343440442) (lf 1369155863667130412) (lf 1369155863667130412)) (node (lf 1744981) (lf 8855446078252865290324) (lf 1744981) (lf 1744981)) (node (lf 1007699) (lf 738668412804562958) (lf 1007699) (lf 1007699))) (node (node (lf 10404368998033204142098) (lf 878307490923020316) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 4228341787) (lf 6641539521041959993372) (lf 4228341787) (lf 4228341787)) (node (lf 8389402715) (lf 738671706172063764) (lf 8389402715) (lf 8389402715)) (node (lf 16980598971) (lf 1071986463619268628) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 4630585349) (lf 3522841) (lf 999889285820432420) (lf 4630585349)) (node (lf 106113677861009) (lf 1026927929907249210) (lf 106113677861009) (lf 106113677861009)) (node (lf 1630279) (lf 7379535385880762466334) (lf 1630279) (lf 1630279)) (node (lf 16443547845) (lf 129756331376691) (lf 16443547845) (lf 16443547845))) (node (node (lf 112161729937540) (lf 3244363) (lf 112161729937540) (lf 112161729937540)) (node (lf 828755251310133384) (lf 864774701003046936) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1695823) (lf 9298167915131978907694) (lf 1695823) (lf 1695823)) (node (lf 132507057627309) (lf 8781532959386884407304) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 6641530511650192507012) (lf 3416479) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12416622741) (lf 1135024763506229334) (lf 12416622741) (lf 12416622741)) (node (lf 12618104422856248672326) (lf 114361222750288) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 9224480056518695862450) (lf 1062971567380348942) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10805813403) (lf 954870333990141982) (lf 10805813403) (lf 10805813403)) (node (lf 12953493661) (lf 8264916049926136627228) (lf 12953493661) (lf 12953493661)) (node (lf 69825498701911) (lf 135805524934676) (lf 69825498701911) (lf 69825498701911)) (node (lf 69827243663455) (lf 7674728324857902694426) (lf 69827243663455) (lf 69827243663455)))) (node (node (node (lf 1543577607) (lf 3326241) (lf 1071986466840494148) (lf 1543577607)) (node (lf 29139809902627) (lf 963880284506996808) (lf 29139809902627) (lf 29139809902627)) (node (lf 44535120453701) (lf 9371729708147047514152) (lf 44535120453701) (lf 44535120453701)) (node (lf 15504007367) (lf 5460875831733246869512) (lf 15504007367) (lf 15504007367))) (node (node (lf 783713206245908614) (lf 3473751) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 15906218149) (lf 810734804009386014) (lf 15906218149) (lf 15906218149)) (node (lf 16040714439) (lf 8412616119798322495546) (lf 16040714439) (lf 16040714439)) (node (lf 110621361578709332567834702) (lf 1071931486695702536) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 14429642899) (lf 107215269789760) (lf 14429642899) (lf 14429642899)) (node (lf 1564851) (lf 6862891440528599253016) (lf 1564851) (lf 1564851)) (node (lf 16711868617) (lf 936847137911209992) (lf 16711868617) (lf 16711868617)) (node (lf 16980549861) (lf 7231844334202947633172) (lf 16980549861) (lf 16980549861))) (node (node (lf 86441664369572614550798358) (lf 1008913530189774888) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 4362592315) (lf 9150395794262824747036) (lf 4362592315) (lf 4362592315)) (node (lf 140202699612319) (lf 1112479278651703328) (lf 140202699612319) (lf 140202699612319)) (node (lf 70927023808625) (lf 999883788262293530) (lf 70927023808625) (lf 70927023808625)))) (node (node (node (lf 1122313) (lf 3375413) (lf 129756331769936) (lf 1122313)) (node (lf 8412526037914533249156) (lf 1008923977362178134) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 114912455598217) (lf 7822203208151649861676) (lf 114912455598217) (lf 114912455598217)) (node (lf 16712081637) (lf 7674512142180183867400) (lf 16712081637) (lf 16712081637))) (node (node (lf 1204243) (lf 3391845) (lf 1204243) (lf 1204243)) (node (lf 130853629116558) (lf 1144006673993547816) (lf 130853629116558) (lf 130853629116558)) (node (lf 8855446076609906966728) (lf 9371954901322555981888) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 9372026984762365821102) (lf 8191048001141289992206) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 88520954929289) (lf 878304192119652376) (lf 88520954929289) (lf 88520954929289)) (node (lf 4362543129) (lf 8264925054926368129048) (lf 4362543129) (lf 4362543129)) (node (lf 1117010369560772760) (lf 882803942785318926) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 1693423836756623476) (lf 8191237155624174780436) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 8191075032088930599054) (lf 1116999921515298860) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 17114325167) (lf 8265096193911231774748) (lf 17114325167) (lf 17114325167)) (node (lf 8657838161) (lf 1112496871106445348) (lf 8657838161) (lf 8657838161)) (node (lf 3162371) (lf 7674737335355692335136) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1204357) (lf 3293455) (lf 882795695508586532) (lf 1204357)) (node (lf 123705863954589) (lf 954870335466537012) (lf 123705863954589) (lf 123705863954589)) (node (lf 55531042054213) (lf 9298275991627431346204) (lf 55531042054213) (lf 55531042054213)) (node (lf 64328208785445) (lf 1112519962998456388) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 7379454313395251101828) (lf 3227973) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 3825541157) (lf 1135033563021803622) (lf 3825541157) (lf 3825541157)) (node (lf 1794255) (lf 8412526041208705155118) (lf 1794255) (lf 1794255)) (node (lf 876643) (lf 720650715760164872) (lf 876643) (lf 876643))) (node (node (lf 46732801187861) (lf 3252619) (lf 46732801187861) (lf 46732801187861)) (node (lf 434227) (lf 1135012668878323776) (lf 434227) (lf 434227)) (node (lf 12544308434414017740820) (lf 8855464099248444571744) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2056437) (lf 1062957273728974862) (lf 2056437) (lf 2056437))) (node (node (lf 981871590655615122) (lf 1008913529384468508) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 16845856923) (lf 8486213928416270598172) (lf 16845856923) (lf 16845856923)) (node (lf 6510256157) (lf 882803943187972116) (lf 6510256157) (lf 6510256157)) (node (lf 16846250171) (lf 7231844337501482516506) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1122437) (lf 3277083) (lf 7674737355146901635140) (lf 1122437)) (node (lf 7084274890716363292816) (lf 1144021520219095098) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 56630687883271) (lf 9150422816960100646942) (lf 56630687883271) (lf 56630687883271)) (node (lf 134706081079461) (lf 1071971072536854608) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 1215997190170861574) (lf 3178833) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 3959808035) (lf 711654512695427100) (lf 3959808035) (lf 3959808035)) (node (lf 5436465167) (lf 7379535397975390371892) (lf 5436465167) (lf 5436465167)) (node (lf 8855504637150434525356) (lf 1062958372837965832) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 7822230220957683957892) (lf 3383707) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16443154581) (lf 1117015862554853472) (lf 16443154581) (lf 16443154581)) (node (lf 14967038163) (lf 666607519627640840) (lf 14967038163) (lf 14967038163)) (node (lf 8121131093) (lf 129751902584846) (lf 8121131093) (lf 8121131093))) (node (node (lf 10805813397) (lf 1080971123556745246) (lf 10805813397) (lf 10805813397)) (node (lf 16980123805) (lf 7822203199355556839452) (lf 16980123805) (lf 16980123805)) (node (lf 69825364418591) (lf 806232304564568090) (lf 69825364418591) (lf 69825364418591)) (node (lf 140204578824415) (lf 882790197950447642) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 4764852231) (lf 3309861) (lf 1062963874556936262) (lf 4764852231)) (node (lf 55528894308389) (lf 1080973874818842696) (lf 55528894308389) (lf 55528894308389)) (node (lf 1477220814650114056) (lf 8486340035802906968104) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 131407143526599) (lf 7231763262812585050120) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 927837191354310790) (lf 3195229) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 516143) (lf 1008893187614048286) (lf 516143) (lf 516143)) (node (lf 16040714383) (lf 8855446063959214129210) (lf 16040714383) (lf 16040714383)) (node (lf 110621361574202983892762670) (lf 7231790287708884205582) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1253401) (lf 125357412974692) (lf 1253401) (lf 1253401)) (node (lf 1564823) (lf 8264843990133075312664) (lf 1564823) (lf 1564823)) (node (lf 16711950549) (lf 129754385678344) (lf 16711950549) (lf 16711950549)) (node (lf 16443547829) (lf 1062937482922033172) (lf 16443547829) (lf 16443547829))) (node (node (lf 122606352326811) (lf 1116999921246863400) (lf 122606352326811) (lf 122606352326811)) (node (lf 4228341791) (lf 7896044218846057807900) (lf 4228341791) (lf 4228341791)) (node (lf 8265145767599913156766) (lf 891811143248035872) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 70927023743041) (lf 7305649331493499338784) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 9740205143286557491204) (lf 3506485) (lf 1071978765695696990) (lf 9740205143286557491204)) (node (lf 3154452519) (lf 1135024766928781398) (lf 3154452519) (lf 3154452519)) (node (lf 1712329) (lf 9150368781461153497132) (lf 1712329) (lf 1712329)) (node (lf 16711983273) (lf 666607520231620616) (lf 16711983273) (lf 16711983273))) (node (node (lf 5570256915) (lf 3408231) (lf 5570256915) (lf 5570256915)) (node (lf 3154485289) (lf 864786795630952494) (lf 3154485289) (lf 3154485289)) (node (lf 8855446076609906933904) (lf 9298276011418640646208) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 70926084202577) (lf 7231844330904412749838) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 101715631349909) (lf 1008913529116033048) (lf 101715631349909) (lf 101715631349909)) (node (lf 8120639513) (lf 7084360455804573614104) (lf 8120639513) (lf 8120639513)) (node (lf 778331) (lf 1112503466699915278) (lf 778331) (lf 778331)) (node (lf 2040053) (lf 7674737328758622568468) (lf 2040053) (lf 2040053))) (node (node (lf 1318945) (lf 878304193596047406) (lf 1318945) (lf 1318945)) (node (lf 8657575999) (lf 9298113862040845713436) (lf 8657575999) (lf 8657575999)) (node (lf 15101321425) (lf 129753378349092) (lf 15101321425) (lf 15101321425)) (node (lf 3318163) (lf 891800695740088352) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335431) (lf 3195157) (lf 8781541981979301953572) (lf 1335431)) (node (lf 106113677910161) (lf 1080971125033140276) (lf 106113677910161) (lf 106113677910161)) (node (lf 11953940559313576148996) (lf 8264916051025648255006) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15369789637) (lf 1112503470458011718) (lf 15369789637) (lf 15369789637))) (node (node (lf 10537279621) (lf 3162439) (lf 10537279621) (lf 10537279621)) (node (lf 10920724715757726105608) (lf 1144046259834699888) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1925339) (lf 8855301942174068244526) (lf 1925339) (lf 1925339)) (node (lf 16846266603) (lf 8191093033839028895752) (lf 16846266603) (lf 16846266603))) (node (node (lf 83418980840616371454885892) (lf 3449251) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1482931) (lf 1080973871396290632) (lf 1482931) (lf 1482931)) (node (lf 16443416773) (lf 9372026976508780085344) (lf 16443416773) (lf 16443416773)) (node (lf 2056439) (lf 8191246159524894654478) (lf 2056439) (lf 2056439))) (node (node (lf 1286173) (lf 1116999920441557020) (lf 1286173) (lf 1286173)) (node (lf 12953542813) (lf 6862945485923151052828) (lf 12953542813) (lf 12953542813)) (node (lf 1567305452923551772) (lf 936830091722645524) (lf 1567305452923551772) (lf 1567305452923551772)) (node (lf 1711438235534573684) (lf 1062937483324686362) (lf 1711438235534573684) (lf 1711438235534573684)))) (node (node (node (lf 1220741) (lf 3359007) (lf 891820486949388356) (lf 1220741)) (node (lf 8265006124671490523280) (lf 1008913531800387648) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 98531217821735768159698950) (lf 8265105202209998159902) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1892455) (lf 129757271711838) (lf 1892455) (lf 1892455))) (node (node (lf 9961593105864873598982) (lf 3293521) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 1342130966160048162) (lf 837755302262030364) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 7449862223) (lf 8486340042399976734772) (lf 7449862223) (lf 7449862223)) (node (lf 1957999) (lf 1062963870396186632) (lf 1957999) (lf 1957999))) (node (node (lf 5838675991) (lf 107212853870620) (lf 5838675991) (lf 5838675991)) (node (lf 466967) (lf 1117024658647875696) (lf 466967) (lf 466967)) (node (lf 9076798001593970114710) (lf 1112477078017802248) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389566517) (lf 7231817312605183361044) (lf 8389566517) (lf 8389566517))) (node (node (lf 1302559) (lf 878296496611885096) (lf 1302559) (lf 1302559)) (node (lf 16979959965) (lf 8486285986010308657180) (lf 16979959965) (lf 16979959965)) (node (lf 105785658228184424395685918) (lf 891811142845382682) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 1148555360443678910) (lf 8781541976481743814682) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 11208302727) (lf 3162411) (lf 8781650087062056714310) (lf 11208302727)) (node (lf 88255274414894044026257412) (lf 963886881576763476) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 14027399367) (lf 9298113868637915480104) (lf 14027399367) (lf 14027399367)) (node (lf 16711999717) (lf 1062927586511929352) (lf 16711999717) (lf 16711999717))) (node (node (lf 88520417992841) (lf 3162463) (lf 88520417992841) (lf 88520417992841)) (node (lf 7449600047) (lf 774711504548495400) (lf 7449600047) (lf 7449600047)) (node (lf 1513271052884099144) (lf 9150620990736868098106) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 132507192058063) (lf 1062930885449515022) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 31338296188937) (lf 138551552508028) (lf 31338296188937) (lf 31338296188937)) (node (lf 2023575) (lf 9297861658262689251352) (lf 2023575) (lf 2023575)) (node (lf 16711852185) (lf 98415418540040) (lf 16711852185) (lf 16711852185)) (node (lf 1040503) (lf 7305649324896429572116) (lf 1040503) (lf 1040503))) (node (node (lf 122608365609119) (lf 878297596391964716) (lf 122608365609119) (lf 122608365609119)) (node (lf 12953575611) (lf 9150422815860589019164) (lf 12953575611) (lf 12953575611)) (node (lf 9371950412022486253726) (lf 1112503467907874848) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 70926889590849) (lf 8781388857392947822624) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 84122371432583) (lf 3424567) (lf 84122371432583) (lf 84122371432583)) (node (lf 11342766243) (lf 1080987063388209219) (lf 11342766243) (lf 11342766243)) (node (lf 647235) (lf 8265006130714777223212) (lf 647235) (lf 647235)) (node (lf 16174882985) (lf 7305604282303086018568) (lf 16174882985) (lf 16174882985))) (node (node (lf 14161191059) (lf 3539303) (lf 14161191059) (lf 14161191059)) (node (lf 7583834159) (lf 1008901983707070510) (lf 7583834159) (lf 7583834159)) (node (lf 5704933395) (lf 8486511190180933402696) (lf 5704933395) (lf 5704933395)) (node (lf 16175194349) (lf 1062937482519379982) (lf 16175194349) (lf 16175194349))) (node (node (lf 12416393365) (lf 1135014318682636312) (lf 12416393365) (lf 12416393365)) (node (lf 16711622837) (lf 8412553050711841521688) (lf 16711622837) (lf 16711622837)) (node (lf 6376087579) (lf 129751902511118) (lf 6376087579) (lf 6376087579)) (node (lf 8389615723) (lf 891794098670321684) (lf 8389615723) (lf 8389615723))) (node (node (lf 35736342749209) (lf 963877534318641198) (lf 35736342749209) (lf 35736342749209)) (node (lf 12953575585) (lf 9371909845535072895004) (lf 12953575585) (lf 12953575585)) (node (lf 123709957996704) (lf 1071955128611618852) (lf 123709957996704) (lf 123709957996704)) (node (lf 3547567) (lf 936836692013875232) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 286727) (lf 3260681) (lf 129753110544416) (lf 286727)) (node (lf 10625612834976808796184) (lf 1080971124630487086) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 581699) (lf 8486529180390187106332) (lf 581699) (lf 581699)) (node (lf 15772459235) (lf 1112503470323793988) (lf 15772459235) (lf 15772459235))) (node (node (lf 92919001325701) (lf 3391803) (lf 92919001325701) (lf 92919001325701)) (node (lf 15503515811) (lf 1035953271707844708) (lf 15503515811) (lf 15503515811)) (node (lf 876635) (lf 8265105209906579554348) (lf 876635) (lf 876635)) (node (lf 1117019166727536808) (lf 6051252706886319079432) (lf 1117019166727536808) (lf 1117019166727536808))) (node (node (lf 29138736029715) (lf 3482023) (lf 29138736029715) (lf 29138736029715)) (node (lf 1369129474180087848) (lf 954865385248292922) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 14698602707) (lf 9372026963314640552008) (lf 14698602707) (lf 14698602707)) (node (lf 1007733) (lf 8191093037137563779086) (lf 1007733) (lf 1007733))) (node (node (lf 6789122479188201341064) (lf 878297595318222876) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 16711622825) (lf 9298122867041077215256) (lf 16711622825) (lf 16711622825)) (node (lf 16846119067) (lf 135799216537614) (lf 16846119067) (lf 16846119067)) (node (lf 17114833147) (lf 1062971567783002132) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 873787397950718084) (lf 3408153) (lf 936838891037130788) (lf 873787397950718084)) (node (lf 106113677893777) (lf 900827140340645946) (lf 106113677893777) (lf 106113677893777)) (node (lf 8412634141899923931268) (lf 6862999530218191224862) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443613413) (lf 1071965574978715718) (lf 16443613413) (lf 16443613413))) (node (node (lf 13758734493) (lf 3490121) (lf 13758734493) (lf 13758734493)) (node (lf 12416524453) (lf 756688309945958424) (lf 12416524453) (lf 12416524453)) (node (lf 15906480325) (lf 8412670156396781273134) (lf 15906480325) (lf 15906480325)) (node (lf 139104396091621) (lf 7674728314962298044424) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 99516071190661) (lf 3219847) (lf 99516071190661) (lf 99516071190661)) (node (lf 11363716797751741530148) (lf 1008923973939626070) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 52232641470535) (lf 9372063014101892137072) (lf 52232641470535) (lf 52232641470535)) (node (lf 1859795) (lf 1062963870798839822) (lf 1859795) (lf 1859795))) (node (node (lf 1279039888305635348) (lf 878297595452440606) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 16980074669) (lf 9297915703657241051164) (lf 16980074669) (lf 16980074669)) (node (lf 1826911) (lf 129752304607252) (lf 1826911) (lf 1826911)) (node (lf 70927023726687) (lf 8191093043734633545754) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 13221798021) (lf 3211553) (lf 1062971571004227652) (lf 13221798021)) (node (lf 15235080355) (lf 1135014321366990912) (lf 15235080355) (lf 15235080355)) (node (lf 8486466154191170060422) (lf 8264916056523206393896) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13208400238163494748198) (lf 15839158400) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 113810124972175) (lf 3359063) (lf 113810124972175) (lf 113810124972175)) (node (lf 368677) (lf 1116978479159509020) (lf 368677) (lf 368677)) (node (lf 16040730831) (lf 9298122882434240004148) (lf 16040730831) (lf 16040730831)) (node (lf 69826572574767) (lf 999873892657643528) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10268893319) (lf 107214061830190) (lf 10268893319) (lf 10268893319)) (node (lf 1515687) (lf 6198808653873847435288) (lf 1515687) (lf 1515687)) (node (lf 15101255881) (lf 891787497708085256) (lf 15101255881) (lf 15101255881)) (node (lf 16712114405) (lf 8781343814799604269076) (lf 16712114405) (lf 16712114405))) (node (node (lf 34636831121423) (lf 900827139132686376) (lf 34636831121423) (lf 34636831121423)) (node (lf 1135009372759752860) (lf 7084360458003596869660) (lf 1135009372759752860) (lf 1135009372759752860)) (node (lf 140202833862863) (lf 135805524983834) (lf 140202833862863) (lf 140202833862863)) (node (lf 70927023841393) (lf 936833393478991898) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 13355901063) (lf 3178801) (lf 8781650092559614853200) (lf 13355901063)) (node (lf 6641602578041397330052) (lf 1117009268907638868) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 13490512009) (lf 6641611587432091074604) (lf 13490512009) (lf 13490512009)) (node (lf 16175128745) (lf 6051198663690790535176) (lf 16175128745) (lf 16175128745))) (node (node (lf 14027071633) (lf 3342687) (lf 14027071633) (lf 14027071633)) (node (lf 131404458745999) (lf 963862688898400296) (lf 131404458745999) (lf 131404458745999)) (node (lf 123709085524113) (lf 8855446067257749012544) (lf 123709085524113) (lf 123709085524113)) (node (lf 9372026984762366017742) (lf 7231817309306648477710) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 88520954929301) (lf 878296495538143256) (lf 88520954929301) (lf 88520954929301)) (node (lf 3825639449) (lf 6862945483724127797272) (lf 3825639449) (lf 3825639449)) (node (lf 1117015867253227720) (lf 738668407637180430) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 2023655) (lf 738671711339446292) (lf 2023655) (lf 2023655))) (node (node (lf 122606218043535) (lf 1008913530458210348) (lf 122606218043535) (lf 122606218043535)) (node (lf 12819325087) (lf 8265042150715703230492) (lf 12819325087) (lf 12819325087)) (node (lf 70925010329681) (lf 1071955128343183392) (lf 70925010329681) (lf 70925010329681)) (node (lf 70926621089857) (lf 1062957274936934432) (lf 70926621089857) (lf 70926621089857))))) (node (node (node (node (lf 548899) (lf 3211535) (lf 8191237164420267802660) (lf 548899)) (node (lf 10625756967207516209176) (lf 878304193998700596) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 1728707) (lf 9150666010240467468316) (lf 1728707) (lf 1728707)) (node (lf 8634112179769926238370) (lf 129755526389828) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 110512261177481) (lf 3547567) (lf 110512261177481) (lf 110512261177481)) (node (lf 1384489) (lf 1144039662764933220) (lf 1384489) (lf 1384489)) (node (lf 1794253) (lf 9371954890327439704108) (lf 1794253) (lf 1794253)) (node (lf 7449960547) (lf 8191075019440519381000) (lf 7449960547) (lf 7449960547))) (node (node (lf 46731190542357) (lf 3473779) (lf 46731190542357) (lf 46731190542357)) (node (lf 1369155863667130408) (lf 954868683783176256) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 5704933445) (lf 9298185950421209350228) (lf 5704933445) (lf 5704933445)) (node (lf 811091) (lf 7305793436785970806798) (lf 811091) (lf 811091))) (node (node (lf 10404369013426366930962) (lf 900827138327379996) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 8254873627) (lf 6862900449926877265948) (lf 8254873627) (lf 8254873627)) (node (lf 8389353557) (lf 806234503185203220) (lf 8389353557) (lf 8389353557)) (node (lf 17114816747) (lf 129752305238036) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 2483200005) (lf 3162395) (lf 1071986464693010468) (lf 2483200005)) (node (lf 123705863905425) (lf 1080971125435793466) (lf 123705863905425) (lf 123705863905425)) (node (lf 47834058006599) (lf 8264979101420431556638) (lf 47834058006599) (lf 47834058006599)) (node (lf 16443547813) (lf 129756332187728) (lf 16443547813) (lf 16443547813))) (node (node (lf 112161730035856) (lf 3260747) (lf 112161730035856) (lf 112161730035856)) (node (lf 3959808045) (lf 900803498022076440) (lf 3959808045) (lf 3959808045)) (node (lf 5436465223) (lf 8486529190285791756334) (lf 5436465223) (lf 5436465223)) (node (lf 139104127590573) (lf 882780302345797640) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 7822122132367603810436) (lf 3441021) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 101716973625493) (lf 1144031962760986710) (lf 101716973625493) (lf 101716973625493)) (node (lf 12618104422856248672278) (lf 15839158391) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2007157) (lf 8781650056275731136526) (lf 2007157) (lf 2007157))) (node (node (lf 10537361557) (lf 963877533244899358) (lf 10537361557) (lf 10537361557)) (node (lf 16980123829) (lf 9297933718055750565916) (lf 16980123829) (lf 16980123829)) (node (lf 53332690001951) (lf 1112519959777230868) (lf 53332690001951) (lf 53332690001951)) (node (lf 69826438225983) (lf 8191237158922709663770) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 2617319431) (lf 3178789) (lf 129755526463556) (lf 2617319431)) (node (lf 55528088969251) (lf 1008916280780783688) (lf 55528088969251) (lf 55528088969251)) (node (lf 40136939708425) (lf 6862999535715749363752) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911047) (lf 5682236760618164142088) (lf 16040911047) (lf 16040911047))) (node (node (lf 927828394321764486) (lf 3490135) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 1941677) (lf 837756401773658142) (lf 1941677) (lf 1941677)) (node (lf 13893165199) (lf 8486403096093294919738) (lf 13893165199) (lf 13893165199)) (node (lf 110620845065368920025317422) (lf 5682263785514463297550) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10671546503) (lf 109964250185800) (lf 10671546503) (lf 10671546503)) (node (lf 1466535) (lf 7084252369413516525592) (lf 1466535) (lf 1466535)) (node (lf 14430052505) (lf 1112503466297262088) (lf 14430052505) (lf 14430052505)) (node (lf 16980549845) (lf 7305631310497920057364) (lf 16980549845) (lf 16980549845))) (node (node (lf 86441664369572614550765582) (lf 1026927928699289640) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 4362592287) (lf 9297969746852769595420) (lf 4362592287) (lf 4362592287)) (node (lf 140202699579551) (lf 882803943993278496) (lf 140202699579551) (lf 140202699579551)) (node (lf 70927023808609) (lf 1071986464021921818) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 40133852209157) (lf 3391797) (lf 1071971069114302544) (lf 40133852209157)) (node (lf 8412526040113556504708) (lf 1026938375871692886) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1646789) (lf 8264925065921484406828) (lf 1646789) (lf 1646789)) (node (lf 16175112393) (lf 8191020976244990836744) (lf 16175112393) (lf 16175112393))) (node (node (lf 1812111379) (lf 3457381) (lf 1812111379) (lf 1812111379)) (node (lf 130854635823246) (lf 810742500590780460) (lf 130854635823246) (lf 130854635823246)) (node (lf 8265082710607389065360) (lf 9150666030031676768320) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 9372026984762097385646) (lf 1062934183984447502) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 10805780631) (lf 878307490654584856) (lf 10805780631) (lf 10805780631)) (node (lf 8120705081) (lf 8855220865286147522584) (lf 8120705081) (lf 8120705081)) (node (lf 1117015867253129368) (lf 891811142040076302) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 13872528070710259515448) (lf 1062957274131628052) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 8191210140627843104918) (lf 1135014320024813612) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 17114325151) (lf 8412670146501176623132) (lf 17114325151) (lf 17114325151)) (node (lf 6510223393) (lf 891811143516471332) (lf 6510223393) (lf 6510223393)) (node (lf 3195139) (lf 8191246169420499304480) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1335429) (lf 3326223) (lf 7674737337554715590692) (lf 1335429)) (node (lf 88521357598865) (lf 1008913530995081268) (lf 88521357598865) (lf 88521357598865)) (node (lf 55531042021381) (lf 6862945487022662680606) (lf 55531042021381) (lf 55531042021381)) (node (lf 1603345245797105732) (lf 135802840416324) (lf 1603345245797105732) (lf 1603345245797105732))) (node (node (lf 7379454317793297612932) (lf 3260741) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 2751766537) (lf 1144040762276560998) (lf 2751766537) (lf 2751766537)) (node (lf 1925327) (lf 8412553062806469427246) (lf 1925327) (lf 1925327)) (node (lf 1007723) (lf 7231862342004387381256) (lf 1007723) (lf 1007723))) (node (node (lf 83417800140907063963435012) (lf 3375481) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 483379) (lf 1144019868133081152) (lf 483379) (lf 483379)) (node (lf 14295916741) (lf 9298185957018279116896) (lf 14295916741) (lf 14295916741)) (node (lf 2007267) (lf 8781532962685419290638) (lf 2007267) (lf 2007267))) (node (node (lf 981886983952629915) (lf 1026927927893983260) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1126004372998078618) (lf 9371657643955939688476) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 8389402653) (lf 891794094777851924) (lf 8389402653) (lf 8389402653)) (node (lf 9372081034554964132026) (lf 7305631313796454940698) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 10000343173) (lf 3293467) (lf 8191246189211708604484) (lf 10000343173)) (node (lf 8264866511433774596240) (lf 900827140743299136) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 98531217821735768226848834) (lf 9297996769550045495326) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 130307497435301) (lf 1112519963803762768) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1216014782356905990) (lf 3211601) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 7181131823) (lf 756690508969213980) (lf 7181131823) (lf 7181131823)) (node (lf 6375989319) (lf 7822257255745224917044) (lf 6375989319) (lf 6375989319)) (node (lf 9298240007368015970476) (lf 8781541966586139164680) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 7822230220957885309060) (lf 3441023) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 134702322458773) (lf 1135030261064368224) (lf 134702322458773) (lf 134702322458773)) (node (lf 14430134471) (lf 1112470480947937288) (lf 14430134471) (lf 14430134471)) (node (lf 8121131061) (lf 1071934785230585870) (lf 8121131061) (lf 8121131061))) (node (node (lf 10805813397) (lf 1116999920575774750) (lf 10805813397) (lf 10805813397)) (node (lf 12148121757) (lf 7895990175650529263644) (lf 12148121757) (lf 12148121757)) (node (lf 105785658228184424664186958) (lf 1112477079225761818) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 140204578824383) (lf 7674737332057157451802) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 4765048839) (lf 3227943) (lf 8781587036667273412678) (lf 4765048839)) (node (lf 55528894341157) (lf 1117002671837872200) (lf 55528894341157) (lf 55528894341157)) (node (lf 13490512069) (lf 8265006128515753967656) (lf 13490512069) (lf 13490512069)) (node (lf 131407143297191) (lf 7305550239107557474312) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 9731956873) (lf 3244381) (lf 9731956873) (lf 9731956873)) (node (lf 385039) (lf 1116979578671136798) (lf 385039) (lf 385039)) (node (lf 1712209) (lf 9150593969139103825978) (lf 1712209) (lf 1712209)) (node (lf 132507192090855) (lf 7305577264003856629774) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 18143619768329) (lf 126456924602470) (lf 18143619768329) (lf 18143619768329)) (node (lf 2023615) (lf 8412417942723020161048) (lf 2023615) (lf 2023615)) (node (lf 15101239449) (lf 129751499857928) (lf 15101239449) (lf 15101239449)) (node (lf 16443416757) (lf 8781370836397368541204) (lf 16443416757) (lf 16443416757))) (node (node (lf 88521357582479) (lf 1135014319756378152) (lf 88521357582479) (lf 88521357582479)) (node (lf 8523341883) (lf 8264979100320919928860) (lf 8523341883) (lf 8523341883)) (node (lf 9371954918371161194654) (lf 891800695136108576) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 70927023611969) (lf 7674584212968361459744) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 9740205152082650513412) (lf 3522869) (lf 130857722445934) (lf 9740205152082650513412)) (node (lf 6912548903) (lf 1144031966183538774) (lf 6912548903) (lf 6912548903)) (node (lf 14027399305) (lf 9297942734051098345516) (lf 14027399305) (lf 14027399305)) (node (lf 15369576617) (lf 5903651732698609958920) (lf 15369576617) (lf 15369576617))) (node (node (lf 82814444134824463330082835) (lf 3424615) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 4362461229) (lf 900815592649981998) (lf 4362461229) (lf 4362461229)) (node (lf 8855446076609772716176) (lf 9372062987713613070400) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 8657969263) (lf 7305631307199385174030) (lf 8657969263) (lf 8657969263))) (node (node (lf 10805780629) (lf 1026927927625547800) (lf 10805780629) (lf 10805780629)) (node (lf 12953526453) (lf 9150395792063801491480) (lf 12953526453) (lf 12953526453)) (node (lf 745555) (lf 999897533097164814) (lf 745555) (lf 745555)) (node (lf 2039993) (lf 8191246162823429537812) (lf 2039993) (lf 2039993))) (node (node (lf 18144022470681) (lf 878307492130979886) (lf 18144022470681) (lf 18144022470681)) (node (lf 70922862583841) (lf 8265105201110486532124) (lf 70922862583841) (lf 70922862583841)) (node (lf 15101321377) (lf 129754385907748) (lf 15101321377) (lf 15101321377)) (node (lf 3326211) (lf 8191291205416773091360) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1597575) (lf 3227925) (lf 891802894763343908) (lf 1597575)) (node (lf 123705863954577) (lf 1116999922052169780) (lf 123705863954577) (lf 123705863954577)) (node (lf 11953940565910645915652) (lf 9371720695450234617886) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15369789605) (lf 129755660206131) (lf 15369789605) (lf 15369789605))) (node (node (lf 11611021445) (lf 3211591) (lf 11611021445) (lf 11611021445)) (node (lf 92919941079177) (lf 1135043458626453624) (lf 92919941079177) (lf 92919941079177)) (node (lf 1053962173398220994) (lf 8265042160611307880494) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 16040943843) (lf 1062939681140015112) (lf 16040943843) (lf 16040943843))) (node (node (lf 83418980840616371656237060) (lf 3473785) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1532083) (lf 1117002668415320136) (lf 1532083) (lf 1532083)) (node (lf 14295802005) (lf 9298276029010826690656) (lf 14295802005) (lf 14295802005)) (node (lf 2023635) (lf 1062958373240619022) (lf 2023635) (lf 2023635))) (node (node (lf 18143888236565) (lf 1135014318951071772) (lf 18143888236565) (lf 18143888236565)) (node (lf 16980123835) (lf 7822176177757792567324) (lf 16980123835) (lf 16980123835)) (node (lf 12839492374438240485404) (lf 936847138716516372) (lf 12839492374438240485404) (lf 12839492374438240485404)) (node (lf 16980599021) (lf 8781370839695903424538) (lf 16980599021) (lf 16980599021)))) (node (node (node (lf 1351813) (lf 3408159) (lf 8191291225207982391364) (lf 1351813)) (node (lf 1335331) (lf 1026927930309902400) (lf 1335331) (lf 1335331)) (node (lf 127008023044231) (lf 9298122870339612098590) (lf 127008023044231) (lf 127008023044231)) (node (lf 61029808365639) (lf 135805525540958) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 87420906365063) (lf 3342673) (lf 87420906365063) (lf 87420906365063)) (node (lf 1342130966965370924) (lf 954848892573876252) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 6375989263) (lf 9150422829054728552500) (lf 6375989263) (lf 6375989263)) (node (lf 69826572574827) (lf 8781587002582412951560) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 5838659603) (lf 107212988088350) (lf 5838659603) (lf 5838659603)) (node (lf 319511) (lf 1135043455203901560) (lf 319511) (lf 319511)) (node (lf 15101255893) (lf 806234502379896840) (lf 15101255893) (lf 15101255893)) (node (lf 7852564565) (lf 7305604288900155785236) (lf 7852564565) (lf 7852564565))) (node (node (lf 18144022454295) (lf 878297596123529256) (lf 18144022454295) (lf 18144022454295)) (node (lf 864793395117523100) (lf 9150368772665060474908) (lf 864793395117523100) (lf 864793395117523100)) (node (lf 140202833862875) (lf 936847139119169562) (lf 140202833862875) (lf 140202833862875)) (node (lf 1148555360443547838) (lf 891797397205205018) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 13355786375) (lf 3195179) (lf 1071986466974711878) (lf 13355786375)) (node (lf 125906229436579) (lf 1008922877850550356) (lf 125906229436579) (lf 125906229436579)) (node (lf 14027399367) (lf 8855446054063609479208) (lf 14027399367) (lf 14027399367)) (node (lf 15504023753) (lf 8781289765007005958152) (lf 15504023753) (lf 15504023753))) (node (node (lf 114908697059465) (lf 3211615) (lf 114908697059465) (lf 114908697059465)) (node (lf 7449468943) (lf 783718703803252776) (lf 7449468943) (lf 7449468943)) (node (lf 1513271053890756686) (lf 9298194943326812946490) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 132507192058031) (lf 8781316789903305113614) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 84626873552489231146975240) (lf 139651064135806) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 9076653869361316282518) (lf 6862900447727854010392) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 16711950537) (lf 806225706689396750) (lf 16711950537) (lf 16711950537)) (node (lf 974951) (lf 7674584206371291693076) (lf 974951) (lf 974951))) (node (node (lf 87421577519247) (lf 878300894926897196) (lf 87421577519247) (lf 87421577519247)) (node (lf 12953575599) (lf 9297996768450533867548) (lf 12953575599) (lf 12953575599)) (node (lf 1843297) (lf 129753109913632) (lf 1843297) (lf 1843297)) (node (lf 70926889525345) (lf 738678308409212960) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 110510650499207) (lf 3473719) (lf 110510650499207) (lf 110510650499207)) (node (lf 11745435815) (lf 1080987068958376032) (lf 11745435815) (lf 11745435815)) (node (lf 745551) (lf 8265042159511796252716) (lf 745551) (lf 745551)) (node (lf 16711753897) (lf 7674539163777948139528) (lf 16711753897) (lf 16711753897))) (node (node (lf 10403111059) (lf 3211631) (lf 10403111059) (lf 10403111059)) (node (lf 4362444841) (lf 1035923581471342638) (lf 4362444841) (lf 4362444841)) (node (lf 102157552558725185994768402) (lf 8855446071655795523656) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 132507192107217) (lf 8781370833098833657870) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 101715631349897) (lf 1144021517937393688) (lf 101715631349897) (lf 101715631349897)) (node (lf 12953526441) (lf 9150422813661565763608) (lf 12953526441) (lf 12953526441)) (node (lf 14967070931) (lf 135805524885518) (lf 14967070931) (lf 14967070931)) (node (lf 8389615675) (lf 8191291198819703324692) (lf 8389615675) (lf 8389615675))) (node (node (lf 53328528793625) (lf 1008913530592428078) (lf 53328528793625) (lf 53328528793625)) (node (lf 12953526433) (lf 8412724189696705167388) (lf 12953526433) (lf 12953526433)) (node (lf 6913040483) (lf 98417297588260) (lf 6913040483) (lf 6913040483)) (node (lf 3383707) (lf 1062971568588308512) (lf 3383707) (lf 3383707)))))))
set_option maxRecDepth 524288 in
private def p39929 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9c2909c6fb20c1484620584a1084948262c181e52411483e2fa84eca41b102c0238426a41728f452487cf148911f6018847f08fa144c2d1841b11b323644808896a413065400d80cea40f1e443df520580b200dc0485203937a2784900c2f913b947fe06986e30bb147f61a382eaa3f720bc08c8925103547e60c0823a91ef247447b51f78a021cb2485c90b0e2147d601e81af01f604d28f9c01b033547c600e826aa3df0c9409a484391d2210a8f6c901100d47ae00f849ea3d316748f3d1a7116d467e0f2919e903b0464401807b924e207203cc07b000201e240fc915103d4796077818ea3c720bc4928890a3c3036c89248cb923a232a8efc27f05d5477602c80df019d476e0ac91b723b3081c8ebc82f124a21128d4c0592351475602c803501ae0252426c88d1099474e24f91d18d421a7c39651cf881600ec2388426a39b472c82b84bd20a5472e25984b120b9472616b80b4a38f008c24f51c582aa04ba8e1c583032d47063dc85d8a37f260c10e898ca37b104439651bb82b201ca8dcc1ab0156123c0ca51b788fe45628dac173012546ce06d90dea363160c0cd51af82aa01d28d6c155025946ae480884a90bb21744928866a353035c06851a7924e23528d2c05901ae033a8d1c40b095201043188426a343016406e80cea33f03ec8cec5830329466e2708311233321ac45e51978ed21d942ee5195891e122c8c9c7690eca174a8bfc4b1095245fa41ac9011069464601d8096a31f017c22d8444a31b0ba4378518b85160baa8c4c51f025d461e246918586460c840135183852e09628c0c64f08b211128bfd181095e12d42ef848f091617b42f78f19207a45fc7f551818bda412a435c8e510d545fe29c81db0ba945f645f88db09b611fc2ce517b802a45e625580b0a2ef0aac0bc809683af075c0ec835ea2eb09dc83c51738bde13822edc4a90161175e2ed84950bad45c624b849d0ba945be37086d9093d440e3b283e922051efe3b287be885300ec2388428a2db05dc11c480d901a249440048b3916612228b5c893116d449623a84ee900b24544024933a24a24ca8b4c67b0add459e2a585dca2cb0f8c1c18400a2470f7c8914391862e062c1c85163862e0e428b0c349068a07aa8afc935126545762be81cb0319456e1aa8400a2b303bc0c65157901e224e4938892a2ab1c042765153875e04b28a8c4070976015421d80b7229f228448a881090e32474438514d82260ca2442c93511091dce3ad8772a2970fac1745149828242aa437c5dd0bf91fe63fc886f0651451e30d872ca28b050427c8530a2873d2c1945141877a1ad289fc7650b861efc1aa853ca27b4434194513b88ea13b289cc6fb0dee41aa89bc1810125445e18a911690ef0c5c1ea818b10ed445e39b911690ef1d6c1ba813b10ed44d629c85d4a2670f8420051178eb60da488b42f384fe0bca898c3ed0dd544be17486eaa1571d6c39a90910ee2231e89288c690b30d048558858a1ab1d4419c4877839a0d0486a88408ffb1ff443b4329862a0ca2896c7650f0e1eea895c381222144a60d18f94a24f447c0b1482b89d617f23fdc75b10561fec4908770a24b24d448b51218eb6448242dc90710b5448e200834705d121e618f8793072d1ffe1a088790ffe448648b87709237247448d511fa1de248288ec6e305d9446e42d8907123d44661b9875b062a1cdc12891178ee20c9c7a5d105123107c61288f4a83db07b41aa81f0a22b249c42351138e421e8a888c3e3080120a648e8828a21f233447cc90711f144368838160a21720940b049098ffe24243885109a1c62092883c827220b24b443751038f261efa880c7ff10f20d02479c93511e543fe0b090fd868242ac41250fb8d6a1e8a87cc231216543de3aa8338a1eb11ec0c08096a1e711346a450f184ce18ea877c7fb1055422e18f908aa1db0c7c3b287930e590ce618e8338a1d71e1c3d150e982f6025a845c7932115439e2188ea4a1cb23cc49a8824a1c724d446342ef8f0e1ef2176c2ed06a60bba693c1191a4b225c410c901104131461b7836918a133be6778d250f96349a870c3e30f7d437e01f9092a1bb06d486dc03d0155436629c8442a1af0b34255803f0159225648a88948a671d8429950878082421a86ac91d10f911162068444a1a7010425480aca1a30dfc1c2823aa11b033c0688095012605441f583852119433e492885c90c7240446c47f58fea218a866c699093d432e0b9812ca193226442ac8e510a9431e2bf872ca18b1bfc34c86b490bf249c42f50c385be02e2860d09b109d425684a885ea17f160c24f50bd898e1c0427850bb8e061ad285cc033052e113c85bc05100ed42d634982d9057942ce1c08400a16314bc38888c9215f24b4485489d924a2272856c34110da42ae49a8878a153009400e864f0889429e0ac8208a14b015405c50a389461bfc850c4c709e1427e1f78787211d427605c84810579426e492880c82db05b41af5099924a20ba84bc831212b249c4075093894a02b2429c91510a513de26480d089eb13d424584f6a12313e4297508f8eca17243df508d8ece0a0c1af508b87d20e5a844c4d501a9421e2548426a10b1d94372908385161962840c53d029215c283fc5ff0c3141f61b1907b862a095c1934d138ebe1d8468950798bfe19123b6c75b0ed92dde1b1836d16ed) (ReplayFast.packedGroup 6 0x4bf600e826ca5f7474485f52f98dda196c37852f782ba220c46852f5a12a02ea968c40d25a14bce97392f184124bbe8d58812a5db0c942868134a1d300dc87452eb80d20d7a973c4bf25cd46de0e091b7016d4ba60778118a5cf072405b45358a6a142a972c2e301754b8e34c90bea5c3012c03a52df82b201d296ed2892582203a86cc4cd21b1427616b824121394b6e01a80e301554b6632982ea871f0e341c790aea5af09041638259020e1fc296ac64f0d094b4e25582cd007e02c2968c69922694a8e25392a2a59f12fc0e580baa59b04b43ab812ea343037426a82e503ae4682965c69d0d361cb2964c43b05a218f437552c78f32166a91cc693048248e2962c87f11bd4b0e20584a7093d4b06349887ea57f0a3c03b52bd9002426c8615189808a462231bc4a70c6d48a634c84cd0dfa48a295dd289101a01ca95cc0fd0a154ade010826aa187130486146378c6e48328a7d081100104de21d914f214904c609b801502614ad62c2872ca56717fc13b86450e7e23d44588618a563010c1358021025d4abe349887aa55b426c94452ab89aa4692954c40b084e109424f86210c66140c2c0872ca54f144c08c526d807649b2952c47101254a8e31491dca543144c20d529f8c5211bc480529d8f321ac2215c459084d011e023863708554a6e2258426a5330fa43c987c2a28f189c8a35297883a1bcc943529587da1ef2949c463121522a630c88ed11514a46245928f892e1ad2946c8f910ad4a2e067806106bd4a2626091fea50f184435a47f7880a014422787f71136106a942c6990dfa1ad2941d2230835063e076818ea5031a7434d927f8a2e1474396527d8aea16720b6c17f02d949ee21c841b24f3227444852778c5609aa93ac03b0a3e4952939c84312721ec2938c44b08894986930926aa4df00f409a51c980964722936c45b00be024a935c0ef034606320a7c35f0297052c0a78026a4d3426c05b5267906a204c05b5265901e02da05ec0bd212a0af2931c7530a4549868f19232a4bf006c049525d84820af292dc3250a1a47d292cc64f0881495e448857b10f542fe26890bea4ab11c4212525380be009a928c5450885493e29c8440a49b1fdc459524b891602aa924c44f0835491e8778164a48b004c067523fa47e0af2921c8d30b3949061768abaa47f2194459523d89520104055461f848a187a91dc8dd11e948e617182bca46f149421e52358aea22ca8e6c1a92399189631286390e5948ce289841ea46311bc211522580864892917c8e50d9d47962bd91e4a45b11cc04c522b81f60652914c64f0dd5482602580b68c3f187c325860ea3ff012c86151db899e019406a51cd81f604ba8e5c2d7017547061548096a3030b7c8525177839645748bac005016d45162318444a1b3193c222509180ca223a846c4cf00ca033a840d09b20f30b5c8524935a13624b6025892b85ae02e2493c4d523fd249602c908c923b067c8ed49158ed2420204dc4af013521de0fb8876922700dc8bb491189a24702487c761228924363af91749217132c86c49078ebe41e2323c75f0c8d19263af86488c871d7c32146458ebe191220dc4050835107e202841e8833101420c441d880a1072296c7610a5914be3b0852e91df1d84848476f8eb61dba3b8c75b0ee114c63b085308f631d743d847b38eba1eca21ec407087910de20384368877101c21d4327862a0c9a195c315065510e62038438915722ac8e648e989a64822455c4af2395223e266918081ef223c07b482d911e20b2446c91d1155206648e88188fef22343fb4865911a219241cc88d1071208e4468822902f223440b487f924e21fa3f7c9270fdd21464938850919f23a446748c591d22312453c8e9114d23b648388ee91bb24b448548c1925a24aa458c92d11d9221e4968886907b24d441e44ff922a13fa13dc91504f51fc648a87f091432454450487b924a21ea3f6c9250fd922be49288dc8e23244c38848ad92221c42455c90d0e2122a6487871089ff230427f4489915e1222440c8ad091121fe455848890fb22c4244487b915212221a0c8810681215e43f8340903321f41a047f390f60d0213dc85704f503de40c80f680231fcc00847ef8fde00423fbc7f700211fc63f880108fdb1fb400850a5897642928eec03b084d10a6205842885df1d9417750e18eca4382628c37318a1112620684488883103422047bb8eca1eea5bbc36f16ed0e5e18f83968f871d943e147bd8eca1ef2285c40f0a15109620584248f831d943e041038646040a841c767210519663b38658a0fb1d0483e4447881a111a221c40d0885183e208860e8847102c211442b881610aa213c40b084d09261908248a1531334854453d8ed214f2172c4d505c9421e26491dc9a271d6c68949018816421a470c90111c1489e02f8173006e1194049522586be05d4197812ca447224c4015135899a127a481c4cb226923964728902a4431874316872ca43f1e9c368521d80b601741af480b911a202a04dc45109b9026604c8013013542be1a08711215e21ea138c2a706bd09a6138801704d10b9603182e501a1486e281858883bf077c1af51cda39a12dc25c9066905f20bc49288450415486623d8092a3db0aac1af48838682223c4414831924e20c2425d1ed1095485e01f826ca22b008409948d5a22a235290ac0390552)) (q (ReplayFast.packedGroup 6 0x1294a3b52eb80ce4baaa47c4a9084952360458385030d522e26184c50a7952264918770a90f17cc2f59064a90b012c25a8183830601d2a41d3ab09bd245648a8566a90301442278074a22b010c88a826e978f4f041954b759176136a5a7cbc7169e043c5ba4cc38df613825bac10d19852d3e5ba8b4ea26b103489a4b8382b2083a5bacb75022a2e0aa3fc277215f17fc857547d80ca133c2215259899a4962a16c4bb285951ee25a84dea8f31dc44588918a38f471c0cc5477806a02aaa3ac45309b551ce26284eea8e312cc37c84dca8df00841364be18976502a5e3cb4f178e044c5f0546d896a136aa35c1cb241151a63a787a2a8cf17241f787c0a8cb1d6c1ba813b103149a6025926900ed518e32786eb05d251860329144a8a704a4a294143828e050c013545f88a600b403a545d896a02e2937c31d064649baa2dc02d005637aaa2cc8b509b945de84c909b097e45daa2bc8351175515642a8258a8a71d5c19c54518ffa1c42a27c4b50175513626e80312669512e39b935ca8931ff44985447910a24a2a22c4af09b9510e24e849528831d9c3b286e6a87f00aca1ec04b00ed50ee021812ca87303e40965437a44642e2a1ac30d27324292a19d2cf212e4572a18cd7b214a3882a17d21d012d50b625b8f2ca85706f429285bca85306f42ea5427a2ea0632a12c03501c6024aa11d3ff089a508699f88b6a83f15ec2d0541d8aea12c443f541b80aa10eaa0cc3eb05d5505e25280db01554cce0cf9332a82b129427854138126025413f8184a823218c2d2540f899213baa06c7a70b75502e02a8438924b00ec22d8924a4d715ec935540991b2168aa03c83911b5501620d940391b21672a00c4ab21b54ffe22693a282f305e49fec32d02594fee0288438a66b45ac20d481b82b2067c07781191036426c84c9334a49700d492591a8a7f313548d453f788ca025c2a88442a7eb0cac8838162a7e709dc14e46bb8e661db2359c6b309221aea3c5c5c321c11c2e09e836702c2209441390e3220a14bc3858328850b009c8c2828506bd1e263c4878b093d4fc6009801d04dd4fbe17381d901a54fb622684daa7d71cdc3b853e980ca133c06853e780be110c2a58092a7cb0fb437182eea7c71cd40b0911f0edd4f8636d87c0a7bf12848ee53dd82764f6e0898160a7b312d426e93d7a75602e29eac6990d6d4f4e3c387bea7a31c0c9e7c4a309d948be0e5857d245e02da9e6c5e109b14f2e9ce809aa79317b437a84d8a78f1a343cc86b68a17142c96548f791ee232c387c6450e1e14ba9e2c49722e2174c1f787bca78720149bb523ba47624329bac0510aea4dd29e0c85b10e50f9e1f3922aa77f162c20d53bd893a1ad296fc02925bd4eee2c193b9835e48aa0c1d3a109b505be0c1816f06bd49a6934880089131224431859aa76f06a40ea922aa76b18a494253b389a6076c06753b185a2034a9d7d26911694eb62f781c1096a4e9c26d53ab902e22fa9d4c57b10f622d29d3c8b521364822932c0ef24c94e960e080b6a74717bc26d53a1901622fa9cfc24104b54e7645088b8a73715ec43f5399a136219a9cbc4bf039202ea8e9c40d23a5194e329835ea72b217c85a53938b0607ca9c8c89308354e3e34c86eca4b7200c428889304b2496c20d522f902e22ca8abc02d0976113c9049157083921f6917887ca43305ec90c538d8c224e2e3cc86b8a713147c09953878c222402864d0c904b54e1625c92c0a707202c03b41e783ce033a9c0c00500e54dfe418885f26c60632981c03d09524c0a9bec581093d4dee02a84bb016d4de629d8442a6ef00b420d937700e94dd62bc8577005a113c21c8075027a4dd29bbc50d23894dd620d841d087210ec28885ff21614dce23d8098a54711cc9515371807a4c0e2379302a663147c998536fa34a0fac8d4536d89a607a48d2536b8b72149422151d3899a474a9b4c2c721694d9e2328924a6bf4d7c20d4925899e017c222892508854d9602f840d08ca242a995c05f26554d8e00582bca6c3144c950935f91b249f29aec3690edd4d6e950908111214d661ac82eaa6af004c949535584821fba9a9c89711362084405934fa69e04629a2c03100a24d129a8c46321b14d3e0028074a69b0194949c40d25254d2e286841aa69303bc98353478f260fa43de5343809600c49a143e787ce06629a2c44f26874b7c9a0c803267f224c950c03125412cc658d8b2708622cc299ec8c10f39212e4258208817b0b8c05e52f38392179497946218b0e161431046338d3e49fa310c6210c661cb299dd27d25ce4ce640b88daa66f1b3c4728814a66b012c8db53338052012c96f8803100220c484d91b6a663115c2125265880e01540e087ef24c94cbe41a8010a65b01cc192828f04cd182e143860b04914cae23390d8a65315cc43d532782aa025a8f6c2a323d906160c2817106bd4aa694092a8a64b15ec98385e5264742649215321897a21ea98fc50b0e594c7641188daa637105451f5319847e42d298bc3ef0de14c560f381e906bd4c4e286927d8bca49f2623c2f9188d4c4607d8198a61f134c24f530d884a109c30e927ea617201485c530984be009a983c1c30afa0632982c6930579078e030806306bd077e0f181dea607147c21253019106234429788ef0aee167297fc57b038206348eb8208a4cf15ec0e092670319) (q (ReplayFast.packedGroup 6 0x41042f780a3101200fc05895091096411c0e181b31f61212e49380db01b21bcc7f3814911722014404803f014602c4820934d2072014422892df299d052682091730136533422594f88147249c06c8fe701b6410403686f30916123c05180a50bde212c8cf8bad2a0e3dbc014815902920bfca89951700ca40e20a4cfe70bde2d543798be3041e0e048d58187222222ec0a485d32a37533482355179ede00a43798ba12a2640e4333867d0889541e5c98bad1fce48ac7d881c3208e1764a83950d8dc61c12a83cbb905ea0b6417b8ba1209a2f8c488837f0801467e0d281a11ede48ac7d8484b924e03647f380db208217bc05280a310121bcc0de80c5017e467c8bf809b0896212c81c519f916e22fc8d3884d214e3dbc1e481a1175a2ee417b820a87933ec48cf85750791429e0d290a6879300fc19880fb23ea04b428681550b3608343cc83f10791249ea4f84a5091e202401f82c9015206e40d981bb1fce3ec47b79507037a070c4939046aa0f129482085ef2a12475c9354927924e1c12a4fc809276300fc16480ac91c71c04826480987f2404401582970de6527c7f3880901b641042f79513207210342678065088a110c292884b117a22d443588af1216238c8238575096216e40e181bd1f620354168830f03f2199c0d98ba091c7133c03284430a4a111420690410bde1bcc485854b208e15d425885b9038606f47d880d505a20c3c0fc81fd0cce06cc5a3484b881a4104a66890b208d2026a4f8fe707f2404401582972a1a410426484a509de177c471903900a22024009803d019e3dbc0de8159034a212c03948098bbe13247f394172126541c404880710d646aca8593b12a11541e0288fe700560a5ca83807291c7177c03293e9211a111422182d1037a1b7c29285c5209a411c25e85750b72238c473886b109a542ca8480aeaa1b527c7f383f9202200ac14b86f30bde544c81c84cf00ca4fa422284430dbe4134259866709be2ba4a86854b007a2a9c0ac8f6eaa2701442289512a93f0fe4808802b052e1bcc06c949f208e15d4a8b90410bc212c4a6688b5117222bc4029519207201442288076aa33133c032908d088606f429285b8aa2f03641fc84c9094a54462fd84eea9e70d64156549f81b2404414b806d293e4ecc0ed903900c65444a7955158bf213baa88c451208253d62529472a9e72b8c156838506fe06e411a43f9a02200ac14b86f308960fe423a90412a223c54a7a94f3208e17bc7f3949f276640e40249513a9c6026aa88c02b052e543e37994e4a9eb0364a7a8fe687f319f4808844b00560a5c3798e0f1c160fe4274904109c222e4402807700963c5406c8fe709030b1c02643f9889600ac14b86f315d2139482084e11172201403b804b00a23c5481c93e905a21202026c02b052e138445b88bd117221444358805062201dc03c83f907e6001c026804f02b2096412d87f30ff31d043fc4481852e1202a86c8bf109a22f443588691d564fa484682d1037a542ca8480a8aa171bcc16282c906160a5c8085509833a0824a83c159299f06ec7b7486981ae01942678e0d1c224fa484683eb08ca110c222853b05160d7c0c282ab013112061638241061621a4435885f117a0af424084dc8d9b019445e94cf11ca121c36655058996493aa77d4ef0171540e02f8094aa03149422454ffa3ce1682a7ec49b004d53ee01a8059012953e681c949b208d53de02981c5016d53d62f9904ea9e7179c82754f187c6134c3e051f1802647c2a77c81511ca1b42a76c6cf120b219448254eb8986118623094e980be1112a73c8e7102e02daa51c4c32945539625a804b09ba538e9d08076a9c306cc0dd8fb11ede070407794b4a9bf016427b54dd806a424aa6dc5e3209d53662f6904ea9af07041058847108a20c484d80bb016a11fc002818ca9ab06e405454d38662099aa68c06521b1467e7d890470c6b06c48cf46238c6a188c39653d7809612d416b93d709bd533e26788bd116a239445785bb0b6e06f429280d508920b4431e86d2a99b1784a65c4b109bd45fe26e917f09c1532625984b120914ef624793bca79312cc950916b2791531e18b83d51105531613b86478bfe191aa61c1c924d1530686b822925a5471e2c38395238d52b625d94aca97f1c0c25184f0a3f303a42fd91f8a41b128490654bd89661372a5dc691115152e631584ab059a4a12964c0552136227496480b8a96f0c941c58799078d529e25582cf015d51ce2fa9472a7cf11dc01a80e509864f9ca5354b58af606840c65255806a12a492a53b1837a4ec2a59c02d08a6106aa58c05901ae52be8d49413a6de504a9b5c575115e426c2f292e7039201249b554ad913a426c02a940b016e1494a1454a388ba13baa4ac0510875462ea4a8f8323163dec25d8edf01b6528aa55c41b294b23642cd54a3a94a12b4a4a8f8323163dec25b8f890bea449238bc7170a45462ea518f89097e3b7ca4a8f8301b6462aa54c62b0d65462ea518f89097e3b7c84684ad00ca03441f594951f0611748c58444a94f129423080e509dd528ea518f8ca94b52542528f82a94752547c184ad0bea11749e854a181b2527e0ed908ca93b103422b890aa9370194a4cc40d121552562578f7b096a3b7c03284d709624a4ca4a549788b24832a4acf7f09663e229edc36727b5524e0a088eea923) (ReplayFast.packedGroup 6 0x4ba925c059006a02ac925848b282555e6a9a9457269155de02d948b0add55d68618007216955ce265849ea9230394a485571a70a22daab7c195092a033aab6c475297d55ae2ba84bd10f955a60908026aa9712c4aa555678a72118c92c556580ca4d42a9ac4b12a69558e02592e6aac311d4278555f8aea16828dec40f237945562639154a3c313248f05349833e4d22aaec1af01f64dda9c5c5a10d1a4e2a9a7c2cd0d7145f62f78453005a144c0ac81a522fa202c411934eaab711bc8d1555982b24ba60cf92e8aaaf014496f555580560a5ca89555388d22402aa8d24d1001553e039800704b55536032949caa97178426d520d88d618c49065549880e15d425b887aaa8f11a421253b78b064edaaa2c7a50dcd550e02084a708d6550a956d2ad1169550e3148426aa8316742588b7590c62dd2954d2a908494dae25f936aaa7f05645a34047894e011aa9ec03b08b610929d3c4b5274e4e8aa9dc8911136225484d880b117202e403b82fb09b94326864841caa2b0a5c163804b00565452a9cc8252a6f4a840b055358bd2136aa99c04b299d502e227940aa99f072425f85e50aea533a927c5f5249e196c27655318a7215a2a97c4b5274554b625f80b6aa5700f4058551580ee4276400909b1006217c84e5383a706226aa7dc4c509e54d762fd84f4918f1314a8a46ef827a4d7446385328dd31bbc24b86e89e9753ec7a5944aa48b24742649244aa5303ec0c955278e820ca2a92c74120f5547e39c951eaa4716bca49552184f21b14483551f8efe1e72a8ec5fb09e5545e2ae812caa1704f40b05509910a21b2a83c73d065153ee39b8326a9f30fb43e054f58ef61ec2a77c1a129ad23064608918a5eb130497a9238a9cf1304a7754e1a7564b3a3c1c7830f6153761bc875504c60ce2964c45f21b14aae87e8164a49b12ec96451f98f7e1b9a159c2b1056649328dcc009017111864a9802682ff07440d591b90156006c24580ce814705fc0518eab08c23c5406f84c9255511868fc8fe7209e0fec0bf80a31d561bcc05982d7006a039425280ab21260ec41628af5061a0bb436f8867098e426c83c84612071536e07294dca3f3028c75591f9208e05fc074847729e947e6a6d817f01463aaca70904d209e17ec2d380e90f4e2ce43e083e307de47e2a70c70102fd533ea7385b891cf205c473547b870a0d7a955ce0d1c2200d495584e529614aae0bf80a31d56129423b940e90d302ec9cc830c82ff41040bf80a31d5612d42578f1510d240e20bfd2ab1fce1c140518eab1c1a384401a80e3209e51ec78a8059234205fca2c547ba082028c7558705265640e437985ed09be51ae84088b4a5574104a3d870501463aac37980b5117a22d4435909b2556472c78a80d727f20b44185828f28d54aae38290410de602d40de80a31d564aac78a81c9208e22d484d936520f240e2a3dc7052082028c75586f3058a51ec78a886909aa40e4257803501ae469405481bd293e06ec0d98fe71ede3ec49359457016951ee16b947aa93f00d407194d4a8f7410425a870501463aac379932b2072413c85285ed290551ae23d94faa8b3024c33e8090a7af090485a4b838be20fec5c151ad81e604ec0c643c980ca009a053c0e1281d028e0518f150096029c82084b50792219c84d892a87f306bc86d43c981463c540539041096a0fe403680eb1fce012c37991ad202200fc16b80b92a16426c45a83c8a35b028c78a82d7052e1bcc471c2c706150f2605685ef0791029e0538fb1094a238c808890b807e0b240d980b091c7238c14b83f91fce028c78a86f325120b7c40a886b16aa0c3a1fcc0a71f62028c78a86f30356242c25280e7123a02bc01f82c520220a5c1fc904d031f4a2416f818e87f30fe426395109217242c820904701463c5437985e127ad242e82080a71f6206ac0ea8583032a006c01191ad089611444859038a393467c49551ad81463c5425a804b1256028c78a84b50de6467e84d9458924f12fca35484b85ae20d6495818fa7320c2a0a4c03f1095029e0a48fe701463c54053904f031e068c7b7803d123a41042f68834923b129407380aa906b028c78a86f3124d063e82781491fce028c78a80a70de6063c0e59047106a2474493d3d72081247607385f9158520d62f69041094a039ca3980ab007e0fe20c7c1491fce028c78a86f32392203c0c788310bda49ac8208f6f1013129407390dc831f203c84d8831116a49ac7b783c921ba039c0c743c9894a063ea3d90408293028c78a81a1209e17c41fd82d729ad02d62f784de814f012c0ce81b903763f9c7b781c129c200a40ac80ef106620d493388051026247403982f90169028e37980a30bbe063c1e48fe7124e3ec440484a5014e0522493c1b3031d20261e48fe7031e028c2ef86f3293e036c0508149833a06ec7b7857b029200a40ac80ef116e22fc8d3807b106221342d0811723ca083c3cc832507160fc41e043c98372063e0c78fe701b2202401f82c90151063e05185df0de6202401f9417029222dc45f91a710622134493818f214e3dbc1e48331034252d410480ed2359063e01f80b1091e177c0de919f031e3dbc0ac820f16ab0fec827418fa4560cc47d8857b0b4216743cc850d078e04d41c5818e924f0b24404484b859202c2051c80905921bcc49380db01b23f9c0a488bf109a)))) (q (q (ReplayFast.packedGroup 6 0x58a645b8405095e21fc449841b0a1a561c2bd96279ce256e47415461899e5182b12c4cf28320a2c8a2562391e644823d6c28f04d50b760169471116e224c20e841b0e7e22e440288b5113a22f447286f909665624a4a93fb0c7e190430c815d02ae13e447588f1110652ec871890905ba1b443d6852eac431b442ff84fb0f0222a290cc73f20ff41fc48388f311d520ce4198e33106612b4aed8e251bca035c02c84af2b0e48646d6561f81ae016490c55798f4a1bc2962c57d258a16e29b6c3b704d9492e84c94b4a38300e423d91c0906755e401a80d71c5e0164b0d847b23aa024c925936d1065587626a9618a6b30d549ac561b88f60aa48ea56178af648fa9b6c0d709a64db40f391ecac1f0b24b07560d8062144cada5579895a55e46f080d708f652bc26a90050df2586aabcc4ad2c2e035c02c847b2432583424584d528ee06ccb0d86f920e23f3cabc8f8cac371c1458e561988f652bab0bc4d308f65832b0ac4b3095e417ab09d199061558462f0859cac1f06ec054560d806a035c02c94af129e4612acdc6fb2b35582ea389609916e217c9b4c24126d1581e31e8d4aac0b0d4c0f742a5854a0a7c1af56038e7a4fd2b00c3f3061d0b5616982d50fe557fe1c582c2abf711ec87455e183620662abec8cf11dd05a617f82f71891054e23d957c81f305a407c81529a9f18f445e88e51a95194e32984449a971a4caf044ad895a57ecaed8d4b1a9e113c70e4d4b88a611346a555db899e576aafdc4ad1c661da43b3844b00b2111c2268e24a54f0684016815901de4a9a8acc19f22b157d63fa8855273e0bec92e556b8af657ea256c4ad1c5e114c2268d551c4201642068035230912b6ab584ad2bea553a46ac20f11aa1692afec2d90da1553e82a844f1d7905f6402954e817f06bc07d803f05920cc40a480a9025a123c0be93b9017e57daafdc1a10b3957e63089232abef03ec01f848d091e009c9dc824303bd57d6256844b00b2035c01a91d5249652bc04982a909a620ce0aa819d01ae016490c81b31ff241948118f811f8600cc07793491066207c95341e985ce07a484455f387f617ac10552438aea17940d28513248512b6ab58453089a12b475a55f18592534a138c2a104e1579607f819a895b112c2568b4189a652ba256c44d08a655ac75a956b01ae112ca5784d5095a492c02c9219036611347f8905b20be3de47dd85e90df22d049a4556b80ca579494984cf08960194222863d29a255aa8fdc1592692067c07791faaad74194202956b227241b2ab5d06b0d260b64ab545b9838615f42dc55ef87f63272af3c1a52bcd57b63d38cf2abd703ec0d7812eabd303ec0d8943aabcf144c93e55e5abca114c267844b00ca111431e94d11d223b2494986f90d263b0c25994cb117a2394af05419a11a50649f455e58896133ca5755e3a83a22daaf0c2d90d9d52be02c80d7006a52baa94c1af2a51577e1fd8310a613099498452b7802a4ada95fc049257e47c2080d5c10332040496541e780c2079a8f9c1e523e64222aeec48f093a1adaaedc7670ed2019422454038a26500c95055d98af615d474051e3a542478c93555d7896612bc75b55d58bc217b4763520582e64812ae9cfdd0dea3f7aae8c5ed1d29573e25984af1fe557362f085ed2005572e2f09000a60b090498254578916515aae4c4b927f5571e7368e7f26923aea88ac331222a09a40aa828f00f14c862ba8693264157162bd85751f81570e2d085a508fe105426d55c186460c7c0cc518b8966462aadfc44d09b951162269444ab7b1bec3ce40a78bf6029aaddc5f50bb156e607d81b100860cc409a55a781be569a95ac587256956de02c80dd2369532e2f494caab6b106c8b5d16b09c156ce24795b1893a1ae2ad7c8b7299956b626981db01a556ae00c802504cd56a624584970d714a2e0eb928aa43f12f490f55a7899211e4a5f54c3883a45acaa550c980664322927c45d249d4fd61b393f4a45f12fc917526589764992986c46f261946de0cf91b68fef00b43fb52678342499a930c03124c14bfe0d092fea13b0b1c84e46ef8e6e1bba97ac2e325e9502e25f94c2a7ff12bc9ff53f780be4fda9f1c37527c54f761b393dca64b068499251838056460a922c4bb28153d2e1b48f4a81c30384922481b8e661dc227fc029103505e601b817881ef0c6c07b4409881213fa919c03124655606255958082ff03640bf541b8976506a3c1c3d70f054fae1b493eaa7df13549f745358afe14d2998c045266147960d191e4a91f134c0f483ed01a9514e020948ea46312a4918469f86f6514a30fc69f0c3d515e24b86b696870c5c18c869305812d06a2b84de962f2d0458b87dd16855696acf84dcab471fb44008076ab43112ca38559fa2d61072acec14503e5566e1fd830cab330aa404c55978aea16e2acac6c70b75564e3f88810a81b178ca065219806e4862ac8c17d27f944c689886e6a9a7010ca69558f8bda137aac6c5ef0b39176e02085da822f056408b51dd88b647729efc46d27bd562e25491cea3070c6418a9182ab130144a2f5587a8424e8aac2c4af08a252529b0c1a526c1074e0d6839303a6064aac1c1d50b0606b40ca5581859e02b2abfc1bb28ed537e34c86eaa36b00dc8da508781be421ca0c94dea46f18f491b85d4aafb061404b513780b2037489b557b8036) (q (ReplayFast.packedGroup 6 0x5b404c4df990fe23fa41bc90d21ca54da419c8d1105a54da16ac051005a0b5403b4807899e451216ad3fb0876562409e82d48a6b1a3ca5d44ad89624f32085c1b707fe0cb411e8553026101363b1856e800f12b4419804d1ff23af46fc8006817f0e040c34007a0ca02fc811810b1f0200f414b802d0376001c7e180fb058e090492d8241058e0a5c016840500f242e40aa9055025a5594192906b04b24c8442740078376179401e802d038606849af850d000e200c4038831235652d429a8208800f06ec14b807900ee05540038005026252d41928837058e515229ac0ed2389042e14b815900f2200c400885110be224c14b802d080a0b1c12090b504b241acab2905500a21fb4085841a817f4d847c08e331c5e00b405f853524463f0c44880050386492a8ecc1c323b24d22911c02d0a6a488c03b8075051e05548c1c1bb066257c48b9c021287537e675e8ff925663e0431a8fc3230641ac8b9902326a6226c40590b91bf14d4e2bd8e311c5a169c0168405083a106c309934d20aa42e425c8803100221ec418889d0d225724858813f028252d28b9d2b31f0218d48b98fc2a163144428790b0a3df233c2975183a5663e0431a8fc32306408c8f7889b101642e4ab39054a3df0a5c016840508361434ab2905500a242e4401803d0376214416382410fde096407691eea56700b40ac92a10a2606949a951839a4a3e048b9c57b034200b429a88971136218c40591150a1a16742f8906ca22b0cc40dd803f026204d40aa802100f20a3caf84535883a14d420d4d25a54234949534df9a69a41526fac3e30f81120628c8480809b20cc256804c925f1784af184d8911b4a8428981a52822225a2dec4af28ea0c4602884af005a22dc45a88b91126227440294b3083a5254959807680af4a4c800404d809a015c1888fdb0b7a51c4802888d2aca3fc2446cfdb052e00b416e95128b7b22e440290b91fe200b414b8077009222d42029351252640149908ffe8623013402b83110b7a0b7427045bd8bda401a29ac50d0c22589a240c0fd0a690c4601688b71172224c40294b3083a4a84164850d0c2244547aa42dd8df6401a026c057125e013216ac8ef221e2432026c04d28e254d416a842d2b7201349a682d5a2e61bec9ff9060809f042c12c404d805a22dc45e88b51172224c43588af100a52cc16e8065009e0a5c03c807702aa0564003804d0df20b54428850d058e096419281bb02610b569a88f8c809b10b442f8851269a0a5c1639183216a0c44adc81fd040a12c4026875d0ec216f2027c065116e224ca59802d083a1cfc202850f269a40a402786f926a240ba027cdf91bea22e440288b5117a21ac45b9321283a4afc34a869700f201dc38888dd02ba055c02782d511050b7645c880505ba42e42f792131c46387c24042dd805a22dc449841d29661cfc45c8805116a22746fa8df920360b7444655b9848e41c295fc2972aca40ba6d5c2970526406c83f84af2929369e7b190b91ef124be02b892f1b4e51c4a9a907127fe583a6d3c02d116e224c20e86112966143445c880504960b2488a92bf22fa3e346d38dab05ba3de494995b8ac1f4d3482f56018df6355e37c9076925f015c4978d570df64ffcade4d578df65802497d17322fa22dc44994b3005a1074308850d049624bcb13889329661cfc2028d56ac0322dc44994b3005a107439f88b9100a22d444e86bd04962234aded56520c10b5616a9600ab7322dc44994b3005a107439f86110a1a092c20296271aaf369c6d58f870a1e50746a9c6950d2e22a2497d17d116e224ca59802d083a1cfc28688b9100a22d444e86110d7a092cb13888d2ace3de2446c4af00a2525403b8419852641fa123d56520b5015e6ac80571d21077e01f960e837f1784747405780ae10140df8ec928e222dc44992a12c5a3b220dfc1bf03bd083603285390891077e0ef841909b9077ea9a81de837f3a7c0198405116e22f445f889310d6213420e841b0c22184c30a850d2542143c738885f10a2469c0df95b9283a077e2578ec32ace3ad20dfcd571aa6121c346869711ba2234413892f058e39c42f78d5503be3a0c0d081bf2b7a16820efc1bb058e090401e80fb23ea04bc192832d066a055412c820d091e16142c380b10e5a0e84325860f2a52091c0ef420d81f606649dc838b037a0aec17c820c837f06842d0879d07f60c44105820f052a06fc0b15629ac5209b2b13c03f0592589ab14c0210269015e20280571d9251c445b9629006258b673884b30d2656e2b14d471116e224c20e841b0c221434b144057aaca015ab14c03f05924a84738962783760cc4afbc135004209ba20bc1090fd9015e75a8437116a227445b8893106212bc20280570002000c01884391ce256e434a8697082d56e643f941d0ae615ec7618e8303ca4ee202bc6bd2c521a5434b8056886f12bcadf84198df63b2a20bc417083213e42868d571aa6589cadc81411d0614440e190b0882f00c47388487116e469c30884171aaa00fc16481bb066202c413493f10bde0a9c2ce95f703423a0a02bc8b5113a22dc44984af0496107420d873f2c5e015cb16907f086d58b645b8893083a106c39f8d571aa6092cb165627ab0e52d4b13562f916e224c20e841b0e7e22d444e84af1aae354c12584392c5b13e4454562b91da1862988c1af2621) (ReplayFast.packedGroup 6 0x592e01d84712c9553b634994ed2609592e0c28092ac93277c12a89e8ac8f1e942e956459b5a36a41af41e789a6079ab21c83111be16ea721ce431c8a0d7ab20c7690ad558fe12a9116abef0cc402195f6ac7b012c96f563ba7260662b1cc3b7026545d60e09175296958de22e9498abef107420d86110a1a57da9f6c4af27d958d62f68e74ac674d948304c7f8bfa31faaa7c4c32a9d54c62319530ac6311d426285f527a158be2fe8b1aac5b20b40b055318bee54c26b8cd6f1ae21cb2b13c5df27a158962598f2eac2b559c79941a981f606a4096560f838252d2a69c17b24f1008619894d3004205ec096516ba2d61072b06c1c926f557a6a0d8be126f6429413c8907221e548aaf1c05f2bf546be19191aeab7b11dc27855b98ece1d8c34455ad863a0c84133557189a60794067556f88ee51caaafc45f098613c21bcc31d06f1553e22f84ecaa3305140c35503aa0641642278ec0aa0711342298eb8aa03162424f54d59c32113c6a654bb83aa240a86ac3c521aa0efaa2ac8b72b1d504600e80170125501e02f8446a7fb07742ea53e98e461e8a9f1c7a729cd495e92b92a0a79b17b459e53c98eca1ba29afc5750b3545ce1989172a6bb008400b8134a2e745cca69535388ea4d7296ac46325a90af642f82bca5b31e9496c5335a66a13729a5c4672a054b6631e86d4a57f144c7395279866257a2930c5e52abd47ce2c191f2a4b705ec8e04417882e01d2925c3fb041d488e2088245004d46be18e81329b571134830468387f641821bcc37706bd0cb6258907085cf1ddc2b741d98af649820e8c03f26bd05fe03284cf088a03269f4828b2831001e0bf80070192112c1bc80d903b24f34aa7417f83b20324003844b06f25594aa7410b83a205fa066c177019706d409640c9800e03640ec80c9002600d40e88ebd1f86032c0de80cf09aa042c83540cb83b2001c06481d11f8600f48f18f80819307647198e2f000e03640bf8fc30192423482a80cd05ce41ac1968ebd0216018c06586831f0205dc0da8ab3046a0f7c945468389720cbe2bd840526a5042e06c908d20aa4ecc067906509164374085432da38a001a173c17f1f8603347198e2f01b2135417382e502de4a2c0eb85df167a0cbc7c041d7837208da066c0d9211a4154ad680cd01a6419402c848b09aa3af486e906b02173e0459e91e3254216bc34140c983b2001c0bf8fc30af6036420281bd03b6478c8328f81036a02a416280c920d612f40ef83892045032600380d903b205fc7e181bd23c63e040da81771c6638bc17281d71b5603248d78ebd03be408c120832d021604c409690d90a1a03b43fb9054a35f05dc08591369b57036486e848b036a05dc068801b27f91b9699088908d0749e4ae442478dc61b9434141d9800e091c0ec8013006a00f40e8845301b24ecc2268e831d6a39c4761908d037a1784403c5bd280e49aa0ecc4531b56112c89b844d01b23ad4032908d27d2201c0ec92d89b57114c226844b24960de601a9136848f001c1238378967b4a8446c85bc862314940de9596848f091cb008b3d01b2091c01e801327660c446d541d18026005406c81d1035655ba6d5cf8720e2369ea109470967b091c06c8b3d2c020c4625884dd116a22bc2f0831100ca369a188c4b109ba22d420293210622417a6d3c4cf211a4fa4a0c81bd05165404acb4b3d848e00b4202817f167a580406c81db294217dc9d995ad2c2a012403182eb09ba0f7c45c823b100a46ba59ed0711f9212cca38869327510cbe0da8ab2848f036426a832f002600fc01e93b301a20b4412386fb20e6552c45b88b91126201495095651b4d091e35e8311167a091c2f0960d058e3d8a59ec02d062256e425884dd116e22f445a889310d62274a59841d06161cfc95f8daa9567033c00d812d06ee08d22dec57b0a26068c2ce432f8d7a0cbc37d8ab320e61784aa588b9100a56f485c85bc956703640ed85f72766012459e95bd095e2aca59ec02d1002224403a92a102aa08dc0da8f8e956703640ed84d5113a4fec29285d5091e238e0dc80aa865f135435e802d01b20c4491182470962178425695b52c1a22f445a88b90a1a21ac45788051566034419782d1052e238a559c01b0092019403a8f7902aa06d4097432f8a1a15d40bf84d501b2033c0de925b2b2e2acc197901a9567149426a80cf037a16ec06882e527de07d4aed9519089205bc36f8b33156608842af813d16222cf43e893e2865f036417293ef1c4a3de40b781d7036a0cbc098522381b20b949f784d503b652842fb8e211c4a488a188c02d2a26026c14b831086f3001c1bc934b27914f36032962527d14f2620291c51d6a3b24a5086f91d8612b499088b4a6970de49a5535f859253529a5d1c52497559475a4379880a492c8e283791d921be42ba957109590e2616c8693048248fa1bcd1c51ab2355406c84d527de0b940b7928b0eee0de445b954a86f303649f784d51aaa3564172928b11264a8473881b507120a9c1bc8e9f026200cc9a5438987fe0cb41c4525b9b8a461c8f190dd1b51492e25780d9080a471476181db0bee4ecc009924b1d9205fc741857b24b605dc7389353a5424abe9578890a4b708dc0da8ecb279239c2925c0d90bee076c6ac8d5509aa4fbc1729223a51605bc1ff823aa38b00d423d9136a28b1a4c43e50e5a3da))) (q (ReplayFast.packedGroup 6 0x10ae314842a98cf07540cd4b6b894e4ed20d6c1ad03252da612082c70df20a5c85a8b6585b2217642e830a954f1bec714410782b22a9a043c2d9020d02060438081004d2bce8cc959a95df42143444add852e4e7a4b2c4a70c521ac23f8d399060d041e16b8d80818317bc01895870a2611fca02407f859618ac90a4011818201fc0088dcb115a3782008c4d70022030403f81072cfe00d43f884ab11020b3c05881bb12ca38046b68dbb1b2a12bc02a966a92cb59fc4b284b5115a37bca118d8e92cb1ca4392871b0e5635c4b398d5e915b00d4190831d059a18ac13747f189ae0044060807f020e59fc7108e0d1af612bc83c909b116a56fc37d8e46820f00d402c80d7230e560400393b11bd501fe0608035020e04fc00880c1020e1fc4b3f807f1baa358c2579079213622d4adf86fb1bd101fe00880c1020e1fc4163807e913311ec57b407f869e0d3417484ab018259fc01a87290e4a1c6c39583512b02220416781eb016206ec03f8d711ac2357c22685ef167901fe16b89dd183201fc0e08c6b089a36f23f8c2c7069e0d341a88dcf09fa35b417482d72362220416781eb183113f601a813f81ae5602083c0c12cfe004470682c70482135c18984050066001c6f08d2f1c4235ec02a844d20f20b5c40788112136217c44987ef114222d492e841b083a13f45f095350d2e1a5439f88ad027e55f2060c107059e35544b28107059e37dc0088965020e0b3c0608343069e0ab41a882970fe2373c44c8187037649bc2ab85ef15d1226618e8323154e05646ca803d037604b23f8c29709ae0d3c1a6800705d25a246bd410781820d0c1a78965055a0044394871b0e560c740838d3f1a860b1c56e8aef04aa2bcc31d9581007a34cc291851315e1041e0608343069e25941568011020e37ac2298df72b022d9401e81b316d5041e14b82c715b9030e357863a8183030416784d700221fc2060c4d701d6259400883210646041c2558b6922f235a4013804900ca030406196791132319c0088965020e12ac190832322f235a4013804900ca2264a2d967906860d3c156829700ee200c402885111720b1c62283210646041c8bc8d69004e019400884ab273e0b6430892851c26379c9ff8e26913359e41a1834f055a34fc6a18d4904820b1c44c90c9188a184416c92851ab5226669f82c7048212bc44c86f30dfa56fc6fe9395116d22661638241095e00cc18e8899083a184412a92852cd231ea44cc89911221fd444e90b50876356c31e94de9ad30d0c1a78965055a004418e840d2cf235a469f82c7137a278cb24866f13d6362637d8d5c9ad335a40d981bb058e2dae6e58b6b1bd535a64de829718cf372c6f581b303762dae6dc8d251b1d2da604e8b65869a0d0c18f831d08020efa083c011020d259601f831d06420b24137862b002225940ef96811bc1041e26b810692cb135c3f8c0eb020f001c706401186420c740208011059218c41374011808212a4b42834f069a0d44008810700b20ba444081eb12ca1fc46e58d8f1ad236e416b819f03822e2c0508aca92cb0c7419181bb2afe01f409647f1ad0a041c02c88812cfe004416787f1069e0d341a183512c8a38846bd92651b8922060d993928fe300441678de0820f00441678df70fe2004416781071bc11fc60dd9686820f0d0c1a782ad00220b3c1a88187020e355414b8da9034a54fa083c3510686061c1a782ad00220b3c05083b11aaa0a5c5708aa707f605646d84011ad1e135cb4280490952434c2ed965d033a06cc0dd810701d6019406083510686061c12080111a7637546da8d8b00520a5c203845101de568a008c5ef12ca00446998d99052e00ac257845129c64e8a008c5ef048200bc0ac8d391a9215ec0778407095e00443f687f110c622d44408d550b4202d434687990de61ada4b2c343069e0ab418f8b6b16ca25945b482b7052e5a2c17d8d39095e4ea426f41078bb606ec0d9819d21a65a14024840b069e0d341a8967f00b201fc03e81eb05d2514c2868107048237546b18db51b16101c83c80ef005e564a083c5ef020e36246af81c105ae3062083c241063a00bc8db8d611b7a0b5c203907916d2319c40781070fdd46de39487250e361cac2bd80ef0b3a234c84d90990fda46dc2038d70ad1f0b14163965d8bb606ec0d9819d2d0a372c6dc8d8f0bde15ecb47965d0b395a3e02488d311ae426c84c8805236e35a402c80651a7e37bcb46c45125bd37f66ad82971bf95a2e6a482971bdd5a2616b8adead0f147c9375685881601048c256838a3e514ab40c34f069a0d0c1a896451c1a45f46aa567f806a494a932c241005e49929c9c34d06a20c7c191819327265702b3ec6f3016946c618f8323037a07040e48dbb23623822b3dc0b7213622d4a975679a1e6350c2288e00a1e7114c87956778f321682b3ad2931aa14e2618e8323271159ce2579422ace314f4b26c5fd0ad1494e1908323081a494a042c0592c9901fe03f8085230959be003966d859e45e2b35c0ef24cd59a637c8d5aaccf211410455e181f60e54af048c39212230c28a56658eaa1cb2b31c5e520d159860d98e7aacbf1434a29565d8a1a11bca29565b8bb214fc2ee565983ca0352b2bc863117602d2b21c1c3269215f4b2156558be61bd426f5653827e42c2b28c7790e59593e2c181e503295936205803b2309) (q (ReplayFast.packedGroup 6 0x116c02f8096a6cf1294a314cf18f4a33c2963c7d1258d0f261e49366a3f700a48fd55cd8bde57329c2c407270917e607385f8ab83036c0034d8f81c6363a1f3c0fb07cd379e3a18de6924b021449240f980b603e2902c0dd2409376e0088dda9c5f0334717438f862e0e3a366c4bd0d9956f63c7849eab37519ca7c80d2ab3303a40c094eb0132199c27a5589852e212aac3c41b083a55fe288907eaafb06ac48e5387a0f243049c353d781de068ca1951cd8986493a5b2cb6527ad436e16395f48a3f12bc86d9180808b01140bb851f239955ce84d889d2bd14ebe07d81af0b0606f40ca51cb8392472a6d8c4b500964ebca3a41378dda1b9c168863d026d17e62fc8db0aae3581c6c4555181c6060423d9598aa7f11cc8d1552d800e035c86b50c9916e432445a551180560a5c03b54fb883a23642d0442b808210aa9c3caa7052e0b1c2259387273d50fe14b943ea7b30b8c9ec54e389ba4e8497054df8d424c32a5ec88f002610aa0c1c4af08a2060aa44c2cd0d69518e07295bca8b744c417454318c9e4b44a11c6e72262481aa0cc44f2aa1501625293cb88ea42f29e0c0db2ad94dd6203802d089e106c20e90b926ea143c288853511654ed629f947ca75310542d2539988d2514a91dc0452475492e250924aa72b11ac8aa538988be4552972c4c125c94db622585df09dd4a0e94192e0a54b00ec952525f802a497a97ec173036e08d2979d36d04d54a563719294a2271d34889863aa597372c1754d2b9a5233bc67acd291a5533c667a8cef1a5233c267ac7cd0faa1f1c67a4d2b8fc234aa694c7e70fa234a2678c7cd0f8a33c2694c7dd1a514b1e3e287cf19d543561a283fd07ca4352937c4ab24291fc616b87f1125548ee234923aa4cb0694979524b88d2544284bc1cb24d6425c9bd523b8a3e4842918c5872bc1485e0e485e10aea167446988db10c6426c42688bb0176082c17e94cca42b06ac96d51ff81de4c9220bc029082d47e691886b10a1a4b1a8dbd2cb0a6e110a8d8c60524fd466616f830ca30f160c2069572a2eb425416150db8df2432e84d88b501694326418909b22e942d602c95709c934a0496148e9836623a2723c1bb21b538a6300877d115124c6498879c9c4f1be425984de9c1b07049bd4dfd836a37f21c4c2c7071137f6071923c9bdf04eca6394889bd30c9c9e0829c9bcf0d9c089832a9bc31d7c2ff923a9827515c3764c0f9826303c3e78c00828f05140a380ce962b1f1458a4dcb81a20fac0674dc580724bf404b45c78b8e16fc24f4dbd836a4b6a6ddc1b501d536c625294fa8a1317c4925414d8a1205340814aeb809654b256fcaeb15c20bf456f4da7a79656126c4c065099e111263dc83103192b7625490dc819b2b7463d80cd1b4e00446c485ab01c603646a196791ab635b46de8deb096a012c16b8e13125642549824da7819a31ec56e80111b4e36e46a14da79ab637aca2d8aa710fa35b2553c297154d36261638deb1adf06e49694d5d89aa47ac8444c67806e432a0d6c583063e0c8c63340cd98f636ec0d680cd1ab718ac190831d21ae0b34969809d04dd2a9e025909d287903360668aa69aa3118c6a84aa78de62a9c37d86f90e4a0d347248699099a193cab391f8954f36245538d5b08a61bec85c93411b61356e37d8dfe81970c74191803d019535463278688835b06b4066c011063a0c8c01e80cc9a930c8418e804304d934e625580d921b916a61668266835b36ec0d685a921e634e463d801110fb03642d5c1b9294d16a6008834f0b520364a0c45a9880a34e422584531ab634c404384b30d26357426f85a910fe21f440788ff0c7a02ec36895050b6235422d4c6930b5620544728d4b0da218f42d48d488b5702e405d80490b5659d26aec693116e22f445a887f11ca426c6a586d1017618f42d98d49aa0a354269ccd391a66369c6ad4d399a9234e46c04d49896652f445b88b51126426c8ff92a11abd0b5622992ad28e106b66dd82d518f636f40d64d39896a012c8e442d5805a00c469941ad9b7643cc63d86bd00220c7c18e8dc503720b3ca5383bf01b208740d68d4905aa34cc6ae93cd1a7135266a4968b29ca35ba16ac4af2b7e22dc449841b083a1cfc45c8805116a2274202801103ea0144a89958527f656241b882d5121a09dc29588fb20fe43bc127841702c13716a5c8c7a9b7b133434c834f069a1bf4a3143c986420c8c20683c89b7731ec0088db981c636a601a95809ae3203c83c4c7b95ba004426b831d0646383463d8d55000e35ec01a967f1c42113416b9431101e224c9508da9036a432a63dcadd1c1a00b422984d706420c740038d7b096a012c16b80b9101e20444498805083a50f4308828f052e485c6fb4add869e0d4463d80b3253e2b746d48d712d0a12a4998806a9ae34a7c56e8d711b512b7694f801115ba3554697c0e3095206e4a3b4adda53e31ec16b84b5016601041a7835100da012c01480b9101e469c4289685095201ac22b8425084e14343088d2f033a02c416282c915ba37da697c011063e0c8c0dc8d2f1b8a064cae081d50ae6584471e4d2f8af634bc2ce4d8f895206aca3b41ad863e0c8c0d64d71808200440b9938898f701046b88d7b18f64a8c6984c7b80da31ecb42442b894e10aa6b8c0111ad3036469fc1b9247934be2f68e4698f7129c1a7835100d6) (ReplayFast.packedGroup 6 0x122c24784a5174621a4561817b1909022e045827d05592e861d583ad0112049c05884a5091e122c3b6822d075e0dec5d08ba397860f841f18d0a9183123c24583e107c61772434cb9f04a62c9a3b6c089024e0eac1d680a881130dec3b68089030e0eb41d583788edb02241188c5c88530b1c8114379806a02a2044c3ad07560de41d7808908522e7a36ec2d710d110a62b186dc86f30dec1168187010652341d583ad07320ebc214856306f20f841f183df17e61db2214c37b045a10a4a46808915861b741d68399075e1a1c3458b9701462fcc5d188c117c92fce5938bbb85ea303a36ec37b045a061ca468ac307560eb41bd86870dba1a2a1bcc7630e96320c1bc476d98c21db25d1cba305ea2eea36ec22d2222020c2758bc30e0a0f8436e8d0b091e02c2460c415118124de48c877091832fd45e98bf3126e547c46086ba9907090c19c4c6185ea370a044c56115860eac1d683af06f63184116808d0112061c1988b9f1742320c1568b2704a632162ed80b1094a03acae09010990708b41bd8353080131862b08c5d875a2afe1d78abe981f303c65685951951303e2cc8597194902261bd81270112061a5dfc4a501612ebe1d683af045a2afa5d3c4b529c52e866078bbe973f2ebc5cf8c8519192e7e2cc859719052c9e5d08b270b2e164c5cf4ba198ba31842ca8ba6964f2c9c5d04c858b2a321288dc499004d345e68b8c709c830f7c1424dc3973a0abc5cc4d17882a31b2687d68b08010a7e14f824295870eb41d58ac317db00d48bc4b2387be1002585c1cb100d2b4e0a681030a0a159a561cbed17ee0ebc1d595b3075a0e646878231045a08641fe819716460de43b1876915a6370c7208ac31615343e1bd8bfe9a17459c2fe4bed86f60d4c5f6822d080130262f296ae97ff32240c34ac397fe30240c58ac30fb62b22604cb0d0fb62c225ffcad50fb62b62585cac71616062c56b4bef891a126c35c4b23ab522b6cad885d8957f2c8c55f4bed875a529a5e1c23108012f061bd8400977f30245f7859317fd09f6246827c87230f541c8476d97162ecc1ea876c976b265c013493797da1f6c5f9476d976a2e2c5d98bc317822eec5dc873f0b621f24a7a876d126e2efc46595230aa22eda3b6c7cf0ed9316e5e18bbf0f9e2ee2499d11b0f070dcc13a829c8edb1db44998782982b12ac3584c0f981e16542cb8d0e981f342c2cc8d16965f57040754b23833a2c8cab44b2798b616646304adb8916123c2ec4ad3964e2cbc56d85ad15a52cbe2d785b1165d30161f081ee98070f7c144837897d308645fe4243848609aa59cc7630ece1a1a593cb39164e16d456a4be7981e2f9c3ef87c718092f9e60a87e518052f965f28be90b262f9a285c6b72bba142a5fec3e1050d21be90884250916123c4374bf78eca0f8c1bc4b9787be1d9c1458378850f0a1c0f544298852061a143d63b03250a061438280851b16642cb8a5e85030a341404b238b32165c5914b9397262e5c5fb85b518092e5e2d885af17f92e4e5c98b910b5a2e5a55fd5691586164c55f556995922c942ca8b368d8b1b1483f4baf975a2ebc2c98baa8503049cab4427d850209f2a79c385291a022ca7953738896597a56ec0d915b9249606b8924a45b0604916532383024dca8aec57b22ba178499156b38302017c2329424830b11ec0c25667838245dcb3356b18dc60baaacac6a1093d06168f6818491bf07242ba84b50bde203c45b88df0176565405a56afabce069446d884d041150be8f6942ead5b069499d513b89461c0c89d56ab859a09aa419c8912541060e257802d089e01449f68183116e22d445c8893113a201420d93fb00ee143c09e8371106614bab54c0e721ad492e89893d285cf039c925413780aa12ec09b416f82de0b9ab53c03501ae02b2b52c1c925c951ee26a805905ca024c04a8dcb028e51eab51c4b51122225484d889d11724dec5f085af09b509f613e8026ad430434a93569f8f1e1eeab4ec40526415a6e37f93cea19b135486654dfa9be127ab4cc46b094242f299ec73728964cf448c5697805601cab4ac7032abd02f634980bc8c133f240e48eee8493182412455018e2a1c8431d460d804a092439387210c1a54020a2c1452d2717240f751eb899247ac27b56918492182c3048680ad1f10c475b4c8983763222b45c353068a0ab2b44c4a52adf11d4a39538780564e1aa97c4a501ca55ba9fec4b5219254ba240c539099605dc2fb848108c64a4ca9895050ade148432687770e5a4bac2c093fcad0f4dec9d593eca787224c9e15681a4b243642928049299d0f2606b83c8a88f4e1445b53df88da511c9ef54bb8bee160ca5d567985724792b3ac0412cd3537c25484d126f959760288182ac8b127492656118a7a15ba463c4a5118d55de3819352aa57123c9be41858132025402e8184a6fb102c9be930ca9bf1244a6f544781d200ec90885170bf606049258099254a19d4abb4d298b0e16149104c8f8a0a140c0cc4c8989560b3ca954c878efe1e74a239162983f125424b87969837306c6438c1d0b6a323a60dcc89183616b460f4c898b5e16c46444cef99e233bc6948cf2a4db017c22d803b24da02542a28661280d54d6a9a93ab25cd437e00395c121bd568e203805108a2568aafad2e72756532aaf4c4a92bc3035ca3b50b780560a5c85b54638076))))) (q (q (q (ReplayFast.packedGroup 6 0xd3425280db05d61a8c8f58309010a036c264834d087e0d3c17580d309ee004ca0b81910e4a1cac2c485c1010a12948f0830990ce02143818d7b087e0d3c39486592cfe02143818d55087e021438183090de62ae41a687030a152ae60258ab91159219e04288670e0635ea433c43f010e2af404288670e063552433c309087e0214379870310ce0c2c55cc29715712afe25280e727612ae66fb803f1571142e1a7850a90cf0d341a7834306a2219c84d92891c852af6042870329d6388421f8087069a021423c834f05e20394a75872b06a22bdc57f8431094a2beca39853c95730b24ad64309887e02141a7834d06860d4438183091c852ade25293b086131bcc04286670cfa1c0c18484c3088a01241478d7b115b0b7c260883486131bcc14780850e060c22285c34306a2390a184cd7b12363882042c0850a1619f4184450b819a10fc71a8085051e1bcc6b982df098220d402580551a9a0c4eb3f8e18861310fc0668085069e0d0c18482ad0ce2356c48080071c090c2671a834f069a016416c803501ae0bac4a39184849b1aac3e28a46817b114ca724085819a0c240428d4d052e37cc6ad8e2e810b02f40828309087e1c6c1a7834d0e560c4c6b9850b010a22b47028df30a46144c175843f1c6a0c7416c824c86270d3c1a6843f01660bc471a82df061202f4082871b0e560c7471792a3115a38142918df30a2609366368c930d52095465340bd861210fc1a7834d019a367c55b8d4d049a0bc46b980bd1c0a4a8c717424d80b257ea05ec43f1c6a130416f84051b3e00dc18e8ab91a9237cc126824f04aa27cc8c280490d2648fc05e85730af606f49dc8dbe849b0a546cf8ab9087e38d426082df080a00dc6968729069e0c4c18f831d18e238bc64a8c970d56494c1268cb11c32196439e877f195e1a4c91f95070c7e15dca284ab9887e38d416f8725069a19b471786a90d4e1ef471c8c7518f21f1463b4ab7852e37cc6a4862b1c5d2ad618e832318cd246e02a84bb05be20d2184c43f0e4a0d3c1a687bd0e0a033471a8e3905d60b641848c45059637ca184c43f0de60d3c1a682d926d20bac6228c4d219e1aac4338c4b0f960c22443c95f10df1f444ad4869a12a51723b6c85f24b9142e00380851c09141625a8834887f1c0437e8e2e850b173c1f781510f7e1c8c29e414d911e004c22c925909221a8421284270a024882093c3d902764402090c453174d020e2f685f11fc501f61bd83af075a0eac0418755050a048403e814d045a061c093812906622b0c687840116460f841f191db0bb645e45df80b117425704245849115b61c9c97c853d0e0a10fc5f98b9e887f2f9c5c9904a84cb17c42f685e31fed090e2e59206829b0eb403e837b029a061c0948121157d0536090814d0a8a31720a6c08302ee537410c81f502420a141d583ad07320ebc0a68ac9158e2af455b8ac1156a2ae4398875b06e60c5c0a083d50ee20bd448b8abb22022e5c13b8ac4829b05345848597161905360a68ad50b2e2b620a6c18b07aa090c3b6814d166d090e596814d8efe062c1c888891236053459a8b3715d20dcc3988770829b0f543b68ae716562cb41b987db0ee501f60c08121050a020c3aa83ab075a0e641bd831d087e0cc41328243011a01f4058848d091e100498483e10a0a065c0a685668a0b14142858102848710fc1d583ad048520fe207840b0a451a2660f85d28a170d5c1f081970a46161c312425f84ca097c3aa831d261253f488d8262887f020c1bd817b21ed098e3cb91bc8243020c09094dd02f6020c090837b04c608c468741218462020c1d583ad06f6221c09383ab075a0dec090886901510a062c1931082430dec1d683ab010608c444385610662049c118855701061d541bd840107c20f8c3448605024218ec2a5886e8243020c1bd8231075e0eac3aa8557066256e420083df0d1218141f183e106a60484093831d050220fc12486b70a16196421f94fc85030eac1d795dd28ae08c424684a31a162fdc1408688910f43dc2a5818704ca221a460c40b091a1adc31d486989d608c4200854b10d202c2344c2850d11221ea4880b1080221a646085fc8d3f0dcc3b842858ac60dec34f83af025221a41428c0f075a0eac5cf817b0662221c15682f5164d2e8664485db0c75221e1a98886850b0c741d783ab01061d543b1866d0d3e04a409083310aa22e84093837b07be300c1424ba188161044246850b0c752b0e5df80ea90d30ebc1d6869f0252020c1d58b9f066221a40bd88872d160c0459348878d3e05dc5e048698cda21a234fc08307560eb41d7869f06f6158c2ae94dd173e2c9c443840107be2eea443c55d0ac65374593866d060221a65f88c010b26304241fc69918251a7e2b1855d175d02263c890c6810702242ae80890d3e0eac1d6808304851db60a085af039a210441f88cb110e14bc3868390853f00e414f4243807e02a2041c3ab045a0224094948d0d3e0dec0c3808304d600941218bf723e24adc04685570a8a1d5c56183ad07320fc42ed80b129224754291848b091e2fa438f8c8f0bba39043b68ba110d23e740d18f54974331845c98c5b20e521a60d281a11e891db660d8f2d1f923ffc839948704fb0b5ca77408b811644a47a6408b8342069479e4089875e0eb41d5837b0112049c09083310eda02c40458ba1045a) (q (ReplayFast.packedGroup 6 0x15d4aa048bb9176552a60fc4d1112259145f94c1b80be119c04b4c13809612d401684532a75304628385cb0b11303e3bf839089c71314271849e9807031488e4bf5924e072c2be80ef088b31ec40742b1858a0b1c7ed803f05622cd40d9890b0bb602a45df848b1fce3fe420290df1dfa03ac16b84b517ea112c2268c111fe23ffc995805f088a15d4802863d0df245125fac4b505ae242c24781b3181e304c05d8fff037a552c9158bf5116d0ac61638fdb058a0ac477e90df2ab63f9a158c2c5058e3f6c01f80b305ae0ac42258c031d22306c2528bbf03763d549eb8fff098a48347f3844f1fe2493c39494992a0a199c8f84c1b9d223fe4075845321a63f9a601c44b29b63fe46018fff183630462268c10980712d40e585e1259e4f5c409909b1eaa238445a81bb2b2e389c2ed8525200a3f9c92c96871fe10ac616b82c5058e3f6c1588ff918063a4460f8fff29c2552a60fcc13183754fc7f34c13981e41e4608d3651fe1303e407889325423d540bd82a92305300e7fc80b300da012c075945d21a6077c4078fe717eb4cfc7aa42b1858a0b1c7ed803f29b62efc74881bb00963d5401482b1241a3f9a158c0ef080a4a8444890990fda0ac48f24bf3889a224444a94ad1172177c9f64bf1898a15fc24f4b2d89461c0c3138b2d0d6d2ebe234863697271ce47144b3597e2063c16282c71f263e7496984ab1b6e36d43158b351cee0aa403f8baf23e20ccc1dd8f970d7256a423391b6966b2fc47cc818f058e3e4c7ce94b91f3e12cc5c98c891e722cd426e88b7253e224c9508f9497e3063c16282c71f263e746448f3925a6067486b94db01b639dc77182d72a8618aca5c87031f2a3e7c359851309824a2434987990776203c40a8fa104d2469c43588e50dee0a3c2d286d10fae0c3a5f4c033154d2f9e6e581ee97cb128c862465780d2195c2224bc18dfe1bb2211c2d929d9063e0c78f930846556c7ca4b938df22e4a5ddd47120fe5612211cf9d17823b8c0c78f93007e108c7cb8bbb1cee113c016862b059a52e486b8f9f01b63e645e3c6f92a2651c414788b704d6217c98c4bc1831e3e4c01f84231f2e2eec73b844f005a014483c880f1022217c4028077051e3e7431582cd297209ac98c8f9e9777063c7c984231f2e2ebc07290d71f392ebea9f8f951f3254b42268ee320f2426c45a947117273e7ca5c8f9c8847108c0c78f9300720aa49a58b9301ae3b8a5c9c423031e3e4c01c82a908ce017c04b932b1f3e02cc16f953f1f2a3e7431582cd25a60bb41348c6b0776345cad4925088473e740c78f932972108c7cf4b358896114c31b8f948847108c7cc84b30df239dc0c78f9321ae10ac0758f9508a651c4406c8bd11ca118cab84423831e3e4c3158e7709461c0c906845f0986557c7ca93cf0bbe52e47cf82cd25a6036c359819d1dc61e6416f928905da203c6358c71234e4ea20c7cf9d031e3e7c37e8699101a3e6426384231f2e48a422f864f088a5344898806905d1108e0c78f9f101a3e642638f9d0dfa4d9c211818f1f3e20347cc8f9d166a39da59bd41928792cd623a8b932145108e0c78f9f101a3e642638f9d1b6e36d459a8e77089e108c7ca4b35831e3e7c4068f99098e3e7437e9366901b3e740c78f9f166a3e5c91494bd26560b447ca8e7708a62cdc771804b287e2034a2e4b37831e55947cf4b359f3a2cd494f8f94966b00cc59b8ee3175e39dc14b8b352a252ebe0c78f9f09aa36dc6da803500b24fe406b847b28252cde22680331f3a12ac0c78f9f0d321bf459b8ba7883a18445d1c2cf25092cde2268b36831f3e740c782971cee4a8c7ca86bd174e3b8cad38f9917463e5c23380d702fd2e9e9b487f5102a2e9c83c8f96974f063c14b8e7708ce2e9c37c93e71f312e9e260936910be23fc3fa88bd0d260b64a7686d10c7a53aca748f9909963e6c97a85b11c4d063e0c78f990df22d9242ec85d26d12e8e22684b30df200cc2029369071221843fa8895117a106c2c584d892371be448d418f9f3a063c73b8b9f806a0394ac0418f9f3a2e7c2518ba31f2e5a547d086f7031e036c771496580964af4a1e4423894618a4235842308161c0c94085172c62259496187890b112e8e5d186f71f412e8e5cf8f9d2a863e542278b9300a222b47718ba1899255b25cfc02b1f321be45cf95131f2d2e7e7cc8f9d08563e54229960a972f11e407284a521792e4e02882970056036c03b909d1dc52cde44896a3249a13447cd4b358df63e82596c79f0e592cae1b7873503fa4f74883914c964f0f8c9034b0d8662010cb1443eb8e6a13e446e414f87d6053a584c73d064d145627c81130a292bfe2c085d295ef04f40b2415f80e2057a574c74b06fa0ce2573c13b03fe4f6a56dc13d09f2044c298910902c52b263a08255178e0a72563d69f225a1ada562c4b30dea563a560c015032905b60b6805d00b643920b6c093012a0a8c0b64abd889e525255cc693097222ca433c0ef25fd1ca6262920e8b831e9cb2144ffa6664dcc27f450b99e234ac67c43218442033a042c085058e142c06683210e0637ca285c321010a0b1c6fb4321810a0b14190831d0a1619c401f826e8a1702141628321063a00fc133443f81ce16aa0c8c4cf00ca51f43328448810b0214381819081a70bac06943098bca565a0c8c085061210fc3948725069e) (ReplayFast.packedGroup 6 0x1b0639b86c10db6169c5ef8bdb17ae2e745ea87db0dde3d2c218825517a219bc5ec45d187c6059410e840107061c841d8839b075632fc5bf8bdd021a17443df85a70b92173c66b8cd30edf080c38545d187c6059410e840107060e6c51887910842171e052916e88431e3c3c88df50ba236da0b2c3b307620e6c1f183ab0842171c0b28cbf146230d45ee8ce1062a0d9c086950710da1dbc3c8878f0d5a326419e8cdd0db64f8427182cf0e091ab63718df509c61c14356930f05d91dbe94a87bd19321b6c66e833d8ebe2d9a0b2c5c707660ec41cd83ab15ae19b433d867902ca0cfc19e813b184e305c5c78c2d186204340388ac882cb0e0c33c867b0cda444411981f502ca1dbc5e24165969a2b640b287410e7a336a56cc36717a22b646664b4d86ce2e746298ad9821a4434a93416586ce09dc03881651bd2209c12a910517b2336c086950695af19b433d86790cc631546678cbd18662f6c66f8cd900e20954086813b2c05171e1cd83e30e4210845bf8383222208cc5bd83b1169a0ecc5c0442187c61c841d983b107360eac21092950f7a1b6c2e381f504662b645b98b4d16f60da456b4ad98eb60dd456c8bc517b62e3c6538bb295b30dd43fd813b16bd1fee1ba8b650edf33042cb8cba8b8f0f8c39084210f7a1b6c94a87bf07660ec41cd83ab08020d841bf876f16f213ac56c85c70ff626a25bccb79178a2b5c65d4b798eb60c5446f8bdf17b62e3c5eb8bb317321f6c093891728952d9e13c81268edf25b45a685c715ae2dea2e3c6d9014a171a390c22d216510861cd83ab08420da41ba8b7288431e3c3c8872107660ec41cd83e307561dbc275823308020d1c1bf8dc315b22f4c5b38b730e6e25b43c88771222e24641258255220a2df465886a92a022de4382842122dd2f4e3fd8b5f91be309a3fdc1f702762d946278cc10e621fec0b08165021e01c465b855319692b665e28b4d17b62e3c5ce82770e6e0c543ad8771222e245c12a812717b22ecc354950c8edf0ecc1d8839b07c60eac56c840106fe2f4c56b8b4d171e07fc3b74ad795ae2d7c0fd8e3495af080c56b4bd387360ec45eb8c2f16f607dc7214ad987360ec41d983ab03ea2b645e98cbb17ae39046174bd383ea1c543918c37178a2f7c3ed944b0b2624645e991052a0e0414291867d0ce2240261bcad717012b660fa876e95af165c61b8ad919811dbe3b583b307620e6c1d58ad71c8638d45e28bdf169a2e7439b87db02761dbc7a58921052e491a71ace351703165c5c04e4387620e6c1d58cbb17ae39065bd8ad9821a04ec56c4e3582762d942cb8cc09c5304ec4214b9984ee09e45cc4e218276531a2b5c12d107e15aa6fbc70509d21a1a6e1c6db27c2196420684cb1b6f127c27186ad0e09329e13c831502764fac56c8917021a049c5d94b65821a2b669f5911f02c12b5e6138c35171e237c5af4ad180664cd246fc7370d8304348a193ea85171b9c14586ec8d7f15d425a85ef11be507436086bf0176239e47385ba959f12d486484de959b1a6437e86e689eb12a406b8e4686ab4a2416f84c1266d08ee653828f0de603a423b867b0546199c38094eb210e536c25280e529220ec41d283bd076e51cc0dd81b303da028c11d84051e123c7c7998eef05b21a4c120942d2c2d08ee11d8355200e3ffc7aa85e316150d560e08ad115b22b345678ad707f61dfc99e423b9f9e2d947d440e988ee060407485fb009a026427a808506aa43446db823b243a50926dbc5fb08ee566238cc36725190d562fd847701d213d40c0809922d203a42fd84770302013404c84f5010a0d5438c815123da05440ee853d0cce53aa280c03b24210d560a885fb08ee03a427a80850302026402693df0cf615c428083550a7a148c0ee803702d90d5607492270a4508ee2fd8db709ea0d5411d83e322d2370c280867b0ae1370e29e948b0bb101363b4804c9b6f125424784ee9b6b5384a6648bb91c222ea6bdcd191a361f746734d6588ca1954a744d498dfa4f52696c7031d0534ae7d9844f1f79348e3b487670881348638184c308be4f3a68bc4b30df218f42114ced9a42348c3ee8cec9a17128c85d4cf986920d140f94cb1822a0ca2652d639025d31ee0dd8148883f3bf4167840b1dea103477b8ca500321234058840b1dea35946b18ca9191232bc0d986111da22cd463d8b3d083e3bec77f85e10dfe3be2657c49b091a0b3c64186b69953320c1678bee994f0b14a6d4ca5889a113c77c94db1ca1325e23a89e2992b588c4834c938ac6025a646c55f146d321624d84990f2e29248de87c50e96291263dc49b033a35946b18c8903663b4459a8c830d72184420f8eff18f63c02641c79f0f4246f220fc40d1dee12e42bd840b1dea144c0188403255e107a63dc57b08163bd42898031093631ec308841f112e218c2de85a30bda1e6477c86ff0d6d31ee5f28ef90bda31ec59e8c891da131ee229844d1ca24d9477b4c7988a6304c94b94e488470b1c2114c77852e00ac4b24c75895603ac1fc4c71895e11449d14c6b8d6e1ad43cc861129f5319e13c86cb120d222e441892327d5210e1ea9163039a210c4454c6187c207ca62ec7a7243e1b4c243863d0b6e1494a0346018e721df4300871098b712d4b3d4c4d8a2610142ce88d311ae21ec44a868d250e48ca625d1a710fe4f1c2d04c458bc2))) (q (ReplayFast.packedGroup 6 0x341c6818d051646328ca9082d311ea342488283af198a0d9ca9242d38e7209e4362825705a50b8662c8383034e320459182f519450b4e66282af073233420d3c2d303c62e14590821d1876089c5f581f502760ebc1cf8cc519a20d9c0868161104a209c4429105034d0b4e59082331a02089c5f585971a110ad61b3810d0e7a44f2143c2790d89078e2b18d010aba33ec2ca8beb0b260ed468441a786521c1c1c8418d86d617fc12a8741064e0596b15887281130f8c1d583b10e420a1c00e81f5013e2c9c2e585a7022204140d3808917222d143858b8c81130ec404f8b270b960f8c3c887bd0db6069c1868721075604440988105252a169c00e823303ea059418b83b307aa078c5ae8b4b16922d645a9818d04f2050404441e383c60ad45d882d306ea0dc45e68b9b0ab245a2169c13b05c2442a15ac36709c621b4170870b176d078e5e7870b17f5069e1d58111020a027c59385a7076600742e5823303ea0a1c0b281a703c60f540c5813b0d820734386877f108220a4465852f02c20d9c66341e3964e169c2e583ab03c630ac3858c3e83c70f8c59387910f7a1b6c94a85a70756078c2cb82b483c72c9c2d385cb062e0d9c0f184e307a621b42cb8c41187a1d7c13c813d2201069e1f18721003a08cc14383b305a60444082809f164e169c2e5801d03ea05941f1872107660f540c581a71076221441e8c0f039a05045c34111803a038c08842d38e122d8215bcf490bda3d0215acc291996062c09d86d883c71c2c610418d87c61c841d883ab1696027c59385cb003a08cc1b28b470cfa45a2088c6e1010a1d941f1801d07fe027c24a8b270b961e443de86db0ede1af4143929503c6169c1d883b30b0615cc0fa8165062e1c841d582c50de60fc416782c90eb20adc1c682d317222d145ca8b8d13022e2c09e827906ce0ad438585c701de044421a932f03190b4e1c6830d0dba16fc5e58c0d16b20d9c39e82e105a621b460583270cda19ec6038255174916fe18b82790b7e2d2c5a981410b9a220c47e8649120e10c45ab866f16a116fe356813b04f20c5c1b38819108216fa36ec30d17622d245de8bb706ce04ec36e8e2111fa234438746dd84e60ab45cc430d8ebe1d845fc42b7856e068c7c042b783161b74257840703460adc04d963509bd0ade45b88bd10fe21ac15b830c8dbb1ed425a86dc8f6b068c76b476fa5d611223accfc30eb239f47d18ee9052e012c25a884a8eb33ea42578e831dde0144ac446e187c6027c3c887010f79171e3b08341119e14ca04fc01d07560e6c1d883b302ca0a1c04f85c683c70f8c3b2808503c61b84a7845c7859e039c2e387048e13165c5b146d98efe210a360c18b1085078e0f180d48d5b1ab41ba8371179a19ec5cd46ad8ebe09e471088fd0c8a241c3848bc905a619b45e645cf80e21742169c3170eb61dc448b82d3024d17361b4836516b619ec5a340f98a4603e48f695fa8b7f0b5c0e742e182760f4c18b883d067a073c5fc82e10ec2049a2b8c82902c1138e1b3950688430eac1cd83b107660594143801d013e4a543c786ac813f08cc1f1872107e2008c00c812d013e37d43de87150ef220fc2108995051a2a0a210c5a703ea054c2ca89ad12e6090e0c58e2882a725848df8989133e26441b38ae70226441ca83409f803e065c18b86bd0db61b8c844809f02a616544cc8961237e26244c3875f04f20f5409d836721fa2b9a0fdc115021e25aa0a9c09f02a626e42cb898282a70064011812d02a626644b08989130e26443af827906ce20fc710875311fa241c4cb41538032008c096818b02a607ec2cb897c83f704342cb8a2082a73b3c2cb82d71415027e18b897514f626c450b8995150627fc09d875f04f20f541b3810d011342b4a83401d850e0f8c1d883ab0eca0214200834706fe0b3c04f80a508421c1437186d9003a054c2df8b26803b0b3c1f183ab07620ecc143809f014a108438286e10db21b8c36d840107061d9404282430cde138c593879108f603ac06a95c1003a183c0448759010a49fc051418f831607ec0c744e38db21b8c1f1840106fe0d1c3b2808502a745bc6ae801f02a603aa121c7050db21b8c1f1840106fe1c84271824322de357400f809701d5138e1f1840107061c842b7442187c610041c183490e4213a427584e30e021ef438a87910f1e10822b5c985131209544cb44e3964e43846fa87230f1e44d4b08442189d613a42718023003215c4096883e850f0ec41cd83e3043a10041a484210ad60a1c63080230b9a171a2b5c4210dc61b6c10e83e308020e0c1bf83610692059439083b107360eac2b587bf0b9a173c8f98d130d82029437186db062e45bc0118019081604b43778999132625844c38b99131204f41e9888a8ddf0b3cae0808a8d830f8c1d583b10e4208742008349084215ac3df85cf0b9217342d38383014a45bc50f897b133a2a04539810d0edd17463a082551bd115ae37086d90f6a1fec0f74421843a0f8c20083830e420ec41d58df50f7a519c21085cf0e2a008c00c856a82cb17440b2821d07c610041bf836106921c841d983b107360eac360878f0dde07cc0f780c70ff702948e346ef87c6059410e84010ba20d8439083b107360eac3da842112da283c46f898a8d831efc3de85cd0b92173c360896d0b8d1b063608bc5197632e4101813d0ff5) (q (ReplayFast.packedGroup 6 0x7044108f2b254e5a9c760423b8936123400c847904760ea4167966d076a2c9a11dc479059e11e411d883b091a006420680ad01b6247456b8ad90e060b1c4f582fd060a27744de827f2d160ba256bc49b091a1c0c35a8c9706060bfc52a867713a5247623c870312390ea623c849b091a0064167966d15ae0ea4593c7030d6d2b5e23c80192b020b3c4f080db144a0b1c15789f705da1bfc56b8caf1ab637fa590c37f1a1d2b3e2cc8a3888f308ec41d87ad091a103423c82c918f6437c8038ecb159e3cd49a18f8e88f308ec41d848d081a11e472380db159e40c47658be91e692b9e40793c3102111e611d883b081a2b3c23c4ad9a03e113c7514acfa0c2113c7654479847620ec3d690071f1e4acc765423b81ca536c16480192b02102c00f849308f24d9c11d809493174c6c51c483b811a102c822883b29b603942468019003e124c23b809509e25604164823a9077102c0469045003220ec78c941703660234205904510763c6406d8eaf0f5a3fac567898b1ee52b3e2468e469317007c2498dcb019e12340ac893b028e55bc0f7483b88163abc3d6840b1fd6262c7b98159081a40f4028808d208a499441d904a93171eb40598499091a0064011898b035e0f9c9dc931101622b3c0b5c1f302d60e840964acf811a102c41d9044931702cc3d6840b1fd602348228fb5038206ec0d0898303da20eeb18904e904f469ca0f408d8f5a209c80387ad0816209c7f5840d1fea12bc41d808d0de656fc45b889319124a847ac4827811a1bcc4138ad9081a102c81e84af00325604644966d1ee606cc4c585ef016a3ed445c8acf100a3c6406b95571d5d2b662058827209d262e205840d207a1144757844b1c2e1eb40088493036652bc7da85ef159e3c62413c40d104e262c8304ad78936124c564c76706ae0d6c3b2918c9317023441384d7095e1bccadf88b52136001c83c8f3491a3123400c80ad076202aa413c08d0de61eb400884d700321034ac08c892cda06740d98827195218444c588d11efa3c8c06080d72a05262e257844d2b7e569401680311cea3d2406b90c91dc1209e4c58e2a811b1eb4008840b081a02344138caf191238ac70b898bace636ca413c7ad104e262c780840b1fd610347fa84af011a2564adf80d711723a5440290b9123a3f7a4c5c7ad08163fac2068ff5095e20ec24d84932b7e22d484d924d23024022046c7ad200e209c4c58a5509ae1eb44ac8ac9000e03ac047808d13a625e456b80a113d60bfc17a8a432246281a56bc48d0032008c058899b03ee08044da8a4307360d245fe4ac98816413a4c5c40b1316413a553c5ef159d262e2068daa91a312d40d98fbf219202d2413c40b081a209c4688dab209d20ee3d6840b081a3fd42268fea904f1be441387ad0022102c41d8caf209d20ee206883b11a2418248ec49b091a18aca4448d18f5a004437c8827195d20ee25786f9104e1eb400884d70936124c6579007000e41dc79a93a3249a22d2413c49b092620ea3d6c40d104e23444c5891d0f5a03646c28d87154e32bc79a4aa791a203642068827131624743d68f231e56038c730802d0de6544c14782971e1a2b5c79a491d81c6540a3d6c98b15b22b24468849b091a0064249802301c62474553805515ce2c840168c13083a106c30887ad20661bf4942924d014220049bb85131ecd1eb6016849b091a009400c82cd0f5a31e2590cecd29723a8a573c8d101c63b2c553891d13162b64564849b092600b4573943d29ca2004379924d20ed2b9e0168c130836107439f8055096a0a4c83f9585114a205c4954aa7923a2b24206901f20c652e4830491d931600cc5738aa712392b9e4688ad9131600cc0718ac90936124c5738ecb20ee0a5ca878b3695cf2b640668ae7131600cc46880e315922a9c7664ae78936124c37e9441195d2b66564898b11a2209c24d8493081a416483780e31d8200b456c9027052e41b437e8b3695b3209ca5c906c9593262c4138ac9005a31dc944896521360a3c45a9471204e41b456bc025003218acb554ac98982262c4688827123a460484d88b5141e038c7604a0f8df256fa4ccc5e12d0d262e4c5840b1ade413a4c5c40d081640f4413904511a2405406c80e31e323abc22895149303060423d942481230a3c0aa809092db144ca26491d891a103475c88e383724b6a468c48d0032238a445d341217121ce1208843852e568a41dd4411c95209e2fd8826905306e448e4827891a124c07391248ff7134c2c0959486930d248ad47b585c6513a3b7c023032a0e940cd475983aa470a387c699098e2f02386c02d0e17114ca614709a3024eaca384707989622da370c5750dbb144ca5292328db3502491946c5892a110a356c5810c45173616b8f168b97116492c45bf880a22ca21ac37f22210f4e1f886f3060a2b7a1c6c2c90bb50cfe50587dd14110c361ba912705a50b862e485fc82bf0d9c3a0825506562b2443a833f21de057a169c7350ee1078e1b8881a834f0e0c0d381e31646328a0f1c2d3034e078c5c2838305c231641b882fb1a0e19b43318d031a0a10041d8839b07560f845f58cd1198a30ec18b96a1067a21b2170c2d3034e078c5c283830cf619d43348d070802340c682839b07560f843af82792a4233446628c3b11fa0d9c71042d3834e078c5c2838319020b8433d86750cd2) (ReplayFast.packedGroup 6 0x320c1fd8dce8b9b0fec6e845a9851e0cf219dc40b0676320c6a282971bd90cf600c801f21e90cee6a182971bd50bf601280190b5109fe046840b09260bf4335833b067a1d8c13f85550ab24f445d88c8284ff17343b18b4504fe272433d867f0cd229945258a630fd610c452f854914b917363b1831d190509fe3b18777123a173413f840b19060b2c1a68bb1055a2e96ad382e8968b102c2068e01190524763b18019004627045a289cd0ac6258c099811312392d163f587d713a64f944ec491d88163654641433d867619ac17e808d09361234208840d123a0cf49f2908507da1ad434093d30772169c5a2836f0fd21f9c53f909f0b8626d453881412156154c5324b458b4e2a2c54c8a93143e1fac2ff87411502185c84f85c311d626dc53990e30aa6524c533433d923a0cec33582fd067a0234208840d15b22d1404286fd21062e944ea8a930cfa295c641840b081a1da4701843114e52e961b787d1151e2a5c39985ff28f2185a5a2c49b091a1ad45c68a98923b0cec335833d011a1a9c5a2866b05fa102c207876507da1e1c9e9891d228d0cee33582fd067a023424d848d0816103c4e28ba50b9a278419d876527ca1e1c35a862b228e0b1c6f5433b948a2b645248a430f9e1a9c33e8667147a28fc51b8a410e6617fc30b88eb116223cc48c833a8c8f0dd440d433b8e661dc419d83750c8e25bc218854b14752e9619e89c50cd602342058493081a1aac5218ba515b2292433f86690fa628dc5668a41147a1b0c2a4903b086228ea5d2c33d0cd60ee450886af147e1d0417e8411081610343b2908507da1e1c52093d30bfe185c458891927d629143a291bd123b58c45d8466b85fa0cf4046866b174a2ecc5a686fd0ce219f43338b5916b62474522824d147e291c5db94f90e7217fc3ed89ab0b4e185c51e88eb0b86438c51d8431028214ca48ec08d067a19ac5d9891d174a2f245c68bcb95421f2c54f4bc985fa19ac046833d17662d3437e8b8e8cd70bf419e808d082210344e289d716ba2e143f087e3210a274c4e689d10dfa19e4336946729f2271c4e789a30b4e170c39c85ff1396185c218814111d6438c29942fd867a0234205801f092619ac4e289bf05fa275c5c287e10fc6274c4e686fd28ce2f1217ec33d0cd627144df8bc905fa274a5e4c08d067a19ac5e48763010a320a5e4c9bf138a102c00f849316ba27543f487d10fce27344ec89d3213e1bf45e2c0d516c909365228ad9149209345214b8d8fba1f4455186ab153919ae19e808d0cd627dc5c68bb316c52e360468b8d141a1d9424d849319060d3404282ef140e1bac3f3866914112e363ea87d1140e19ec504466b867a023424d840b09262e343358bc50ec619ec64186ed05b2384a335c40b003e124c3b2866b1906035416b8d6c978b102c56c8bc51486292404286fd0cce320c52086cb1c2919ae24d840b09261d945e08c830dfa1bac1a7866b17612f1656c8bc50fa22a6435582f713d92f1654e86ab05ee27c25e0c3ef05dd2e3619e808d0816007c2498b8d17662d9406a8bb7177a2a7c3f487d11506519c5514bbd811a2e643ee87cb28ce2a825dbc08d148e29143e287db1492519c51e4bb38936123433d86750d6119ae2088493081a1964335938f213e4f425c6c49b091a124c37e86eb0cc21ac219ec33d171a0b3c5d2c49b091a1adc3388bee971b00641da966c8b9b126c246867b0cea1ad219ec40b004a006419e85cd010a1aac35389bd139e09ac1d789c104ae1b1e6f68c828b9b2e944ec8b8d067a0234205801f0926274c3e987cd139a27543b18bb307be0f849c789bf01aa1b1c2e64bb388161004641823326a62ec60668e04974b0cf420580190eca320c1d995ad1bd62e7616389bc971b0cf44e1c34b0686320a19ec08d082210344eb8b8d0dfa2e744ea87c50fb627644e683e30f7a1f04a3387790f26169c2e189a31386272c18b8141174a0d1c1b0838106ee19644b189c113a24fac48b833d05d626fa5d2d11103ea08ac3608984973b02345c689d70936123433686b9076226142cb8599139a15544e44b8d93ae274c3ec87c70fbe27544ec89cd07062e348884b8797362e1c4eb4b9b93a60dfc5214b998fba1f8c5404b9592f61f744b74b91803e124c068821d01a92e3e1f691de971b08cc4a04b878fb227525c2c9d70f9627625c0c5f50f7d2dfe3b2878723792c261b18b0896fb126c249843506fe2c8c3784b7b82263d6a5bcc43516e7089c1e34b6794ae29643e28a5a96cb0b642e64b63867e27da5aecb5d13ad2d8633a826696bf281c50487d914152d6e5ad8a9496bb27143ee89d496b72a4c3ee8a4096b328dc52b87dd14b12d5e56c8a9d15321f445214b538f0e2b625a8c9d304aa28725a6c91d15362a643ee8a4296932d245408a830fb229fa5a5c99f13361f644ce4b4996922a6c3f28a9e96931f7c3ed8a98968f1e1c5a2cad9153a1f4454c4b37942e1f5c5114ad995b21f543f38aa0964f2c9c3ea87e115452c9e54e87cb15352b6652487cd14892b5e038897c923b247452387d9148924763f387e1153d20ee3f38a808f5b256c3ec895c8edf1d5c291447986fe2c8a1d4c5bd25d207fc935428389321dba11dc2830cb10236046823b20da0b3c24680190162023411d8e391c761eb47fe883b191206cc6548f851f8e184491981d9112e)))) (q (q (ReplayFast.packedGroup 6 0xc0454c49c3848e102c05146b193de288488c8a9e8c2f279c4e682f513fd0f060c581f716690e86246801907810cee119822b01550c862e4910285970064011812d0aae04d213fc40b0115091e16586fd06420bb4190861707420cec16586fd048e09fc046840b16ca27cc5058a09062a0d9439b87c50fb628344ff83e30f7a37d42e194670f2627f44d389f502820f544e186b10801270e3ad8411081a0d1c32c8a0304ee1ffa190c247091a0064190867387360e74058442187be47f45914321848e0e8424d848d0596021437e833b0c2e0c84046827f084219cc16786b88ce7126c24c840f003e124c339840106960d1c8a382eb0f2e519c06a44218e061bf4205801f092626d41f19111068e0bac068801d010627fc17a89e6864302342108321136b26d44e18a850f8a2a0a4e1c7cf0fb62a8a4daca9f15421f245404321803e124c119832088432e4424c801f1bea4ecc2108b728c2f0e8419d82cb0e061bf4042824704fe0a3c046849b0932103c00f83ab06ee0e641d68ad717de19bc33990f7080207d43588b91240a0bac9ac835b00fa451c3bc87971bea169c9d981db0466090c30b87db0d8f165c4ce461793de29641638616848726c44ca8a2b048625d2358c40b05da2d945058a09128e1f6c11989fe8ce7126c24c840f06ae0f8c1ee8797228d185e205840d201640342288e9687430b2c042824704fe0a3c20586ab0d4e2b5c1d787770d8d0cee16580850ec6320c1658763010a0cec3ba91bc86770b2c123866d0936123435c83830dfa1264205801f07361e5c04491111bea4ecc1768b65128d054e0a9899485970b2c24d848d059e1ada165c27f051e0b2c56b833b13860e821e0c0b1044e02b21d0c247075e09fc20583a113d628741288deb0d8d0e86046830105f627b44ee89430fca2c8c11989e68677126c24682cb0d6a09fc1478ad7048e006400f84930cba19cc1e083010742250c8988721012e0cea1e0c2470ec60ebc13f840b13d628741288deb19050e863b1808d08161bdc7098c8285970ecc123424d8e9e148a123c3c104fe0a3c046840b168a0b2c12687650742290c5a682fb0dee320c35789f7048e384a1d0c27f07820b2c52283730eb602345a2824d0d561aa437e8a47147e2edc3ed8731135628f41d086df252a53e452087930b8609dc2ff8a251476185c18b89b48743102c00f8493178a27da165cb4505960f0413f808d081a1d8c35880850d561aa438186790cc6291c51f8a37148209dc2ff8b8d0e72185c50888eb07420edc64288f3110a28944c694c5181e10c44d5828514752e36205840d06ca1cf412a900b201a11446f446b18ec62d1416583c104fe102c52182fb13ee1ac4641833b069a0d3c5d28bb08d630f045218b45059609fc147808d093612342058019003e103452386b10fbe0fd43398a3d0b9a158c8058097052e3a925a2c3c104fe02344f083011486021417a89f70dfa1c0c1478ad706020bb4163848d081610348058ded201a320c5f7852908a25a9c74b4ad7804a006493b49b587aa23b40a088568dbf104420686df21051ddeb24825104a628622e6ca47011a2d34521865d0fbe29042d4ca3d0862152451d43f5946e0fd43398b4c8a530fd45a6867314a90fd6337866d16b10f1656b8a58878316a41f8827f051e0234208840b0032103c00f83fb05fe0c141fa85cd0a521ddc31586271fa643b414b8e8907822d3454d86730fc6025c2b18a7e8783189c3158019003e19bc354809707820f141bd812306711dde2058dcf195114a61fd840b1b9e2c9c3bb8bcb0cda32a21fac27f060a0bfc2d4808d0a522c9c3bb8bcb0cf2198c33683f510ef1fcc55187d715051fce3f187cb15090fd63f9821f07e91fce4ae87cb12bd0fd61fa83fb06d60a3c2058019003e1fcc4ae8aa314b22a544dc822f0eba09dc4be809700e204ec6a092aa8fe70fd41b5828f0816006400f87cb12be296c54b8a8f137608bc3af82770e7217fc4bf80970c2e01c409d88b11a821fca294c27f060a16a41f8828f011a126c24c848d0822102c00c840f003e008c29486b1169a2a6c4ac86270ce61f8c8768a5514fe28bc114821f045e266c0ca89b512f2025c0c580711cf514a613f808d05f216a41f886fd10ee198c3368bef0a52177c3f18a0b12ba2a545469295031a1c54510837d05960edc601916d067114a62d4827f0dfa0be42948a0b150617dca7c452984fe16a437e88770cda198c04683f505f20dac0128019003e008c5a289ff08c229ec53c92950ebe09dc39c85ff0ef21e4c30b8a2b11d60c5c4799101121253142948a6d180615444d8813b12e92d162d4827f0dfa21dc3368663010a1d9404683f505f20dac1f88411081e519c5a2874b0ac646f487685490bee15543bc94f913ea25a44fd8a03140227f418b813d0e7613e43af947e968b007c2498b45019e0bb44a34b458932008c114819521160f0a43bc08d07f60be41f88411081a2d8c842929529f22d6c3bc87930b4e09dc48e887717321f745de85c312b628c44db8a7304520504360899c90ef2a7c4ae8a33150608a410f822f133e26e443b897c923b1f8c3f48a9e8cd72e6454f87e9150516a613f866b0b511dde3e88b8d13e119ae18e83f1051e124c1dc8c830ece0d5c1ad8765159a0bfc17592028b5309fc147808d08160bf419d85a90b9a) (q (ReplayFast.packedGroup 6 0x19ec3318c0315ae2b663f18b4714da293c2188a7a95af275c17c8a0a93cf0844037819d1765270e0a48ae893071d445bf491d8596148a199c333241520ee2ab896e842308440a9891d01191f3e2cc89508b531044207833521d90cfe24c802303320c840ca427f97961f743e88aa284230cfc108806f033a123400c84328423084413f442f8eca1e1c04291bc842301bc0ce8019004604d43a78153048e02343d182cb0f0e0ccc1088a3c84ff01bc0a9840b081e09fc50883690e6e4fac48c91051962093451c427f811a102c20787d1049a01bc0ce8499091a006401185a9085e1f3c05883a7033209fa3e7c06f033a091c24c80230cfe0664ac191028cff102c0d18fb08b53091c2058f6e885f29ac08a8a22867f02340378153148a0cfc0ce848d08160064207842f0e9e148c2c7c2cb08670ee4058442f848e02340378153148a0cfc0ce848d0032270c54c8ad921d61d4421783a7016110be533819d0032008c50f8135022a102c0ce8499091a0064011819914623cf404580ab0316087c4db433f86662a043b28787067e02148de874f0b2a299a159c2b30fd61f545424403804a00645b0826e87470cfc41d8a7e867f1fac3f48a9886670ccc54287d115010cce3f487d715410ace54e87d714fd094e53c87e9151508463e78a4880df260c0a98247011a009400c821100de291c1dd83bd04a6099c137874d0ce219d43d18b531485094e0a9806f148e091c1de89e1077628442059113147e095c56b406f88160234123806f20222d1c0a989e7118a28fc19989c504aa094c15943338cf619a433f8a43148228dc3ef85a8856727841db8a1080df0234123840b0f32054c19f806f0213009400c866d0cf64bca037c08d048e2d1c205879902a6100c207801f14861f7c51e854914762dec1db833307460cc42b189e10a4628942af896f238228e451b8eab1ede10cc217806f0b1e04241594b7b82a60234012801916f60fd451b867f04d92dee01280190b9a10c41368669148108464c18247011a102c10887e10fc60fec7f389c314fe08a44ac4b478816103481c49eb8862152453749e7811a1e640a9891d848e102c19fc0a3169908464c18153048e0234012801904220cfc1dd83bd123a279c137874d0ce22d1c3d149e7848e0ef4046848d003202b40dc81bb16f627b43f487d10fce279c4f889eb09d643ac2fe874f0b8653cc33e856c96f70b1c56bc40b2021247619f8983048e0ef401283bb04220234205801904ce444c48e82ff004a0064133840b13822b5c4e7491d93da26f43e887e713e227ac9f29200867f084419f89828a2b0fb437191de867f023454f87d11546054c5a6891d150614544f78b7b05ee0cfa5bdc247091a006437180ad09d61c123a0c01f0926033c06886e328cd1456050895c8423260c5e48bcf076e1454046840b0032008c2068a21042219ec334867f15362a5452c87eb1506158c2aa854912fa32945348a75022610c47b442119442091c4628a8d0e82275c12a8b7b011a126420584930ac62a0c2a885e30be2403c7e982110ba92dee205840f12fa2dec2a187490a4629d4082813d0ab20f149fa4b7b92fa102c00c802314d232945bd48c58822102c5e945158a2a21d633a89d70cda0c1454d45158496009400c8a8d076e2884136874117a22a0c2aa8a690ac625f46f38875118a152428a8a7497a302343f5867b15352f3e5e48025003227bc5e78bd104d619ec1818a9a97a327bc33a82ff13ad2f3e4c182470822102c5e88bcf17a71d1c31d4bd183762ba25e7cbc9151a27bc123840b15ae28825e4c983048e023420580250032103c3a283bb077a2f245e6826f179e1f545e88a89143229e44f4867b0ac6273c4bb81bb04a2148c7ad811314c12f463ea83bb08162f440518a1c97a31f541dd83bd004a00643a28bcd04de102c051901104ae27aa5e7c983048e0eec1de802500321d145e6826f0f461e1c20589f114462b5c5474bcd8822102c31d86752b552f263a282470f460ef43c3808d0fd61f5c4f88a9d0cf6264e17f89d89307054c123808d131a260c4ce89930fc61f5c4cf89a1178b1d148754993932626244c1899d132a2ece2b18023003215540978ae9091a05224c9c99513062674123840b0032103c0118325132625840968bb3133e1d14291899102263dba5d9c153131a091c046840b0fc2028c4cd49939306158c4ce498382a62634123808d06de1f743f487d10fce267c4ca89a1133643ac84f874f0ea2260c4c88989165625845d9893d09d617f42d385c32292264a5d9c995045e24f25c8ca99153a1f1454d49f58f9e2a620a9c9f513860fc40468b9107560ec41d98b8d11a208b41198b491732054c1468bb195062e962ca8a6897331d2441f4b91874227d25c6c08d0032008c0968135046215745a44b7393ce1f944f64b4588ea1ca256bc257202127d64e18247011a12642058019004627d41d883ab07360ecc0cc8ad708020e0c1c08b4b025a3f9c7d8819f1edd2b5e24d840b003e124c1ef83e307c21bb406a8b65140e28343e38a0a93eb270c123849b0822102c00f8493081a27d4200835307be0f8c1f086ed01aa2d9432c8a07141a280c361904c93eb27d42468019076a02c24fec9fd13dd27d604683f113860e0c358c37f170e0ddc35889fd060227d450e49fd93da1f644f549f5a232) (ReplayFast.packedGroup 6 0x10c40a085c686c702341f88145042a2d7417c8b6286432d3413b827516b61b7c5b14215811a19c45a641cf828a02341f8866f169905160948875025201bc0468a8d028a073c574414582522a3403781451506073e2af8a59082a1554534414582522a8c3318a95151a01bc208840f0cf619e44eb8a59082a29a42ae874912fa43b41028a3304ee1d7c1e683170aba25f41b680710a8629d409e90fd15ed04263a4810882530234208840d0fc604a40a281cf042a265443b8ae9210a4a543368a7b0e2a29e433d89cd06d609dc33c8a4f13ce15744ba80710ba2285c084c37d0256042419c4215839e04a40a2806f0aaa0c8410a855f0dbe0fa42a483ed0dc64a54a3387c10ef21e4c2d385630cf60d8c0fc83cf0a522724531897314ba14545144529882a273c543897714de28b428ac36b04ee04f421883170b8d0d8e4e38a4b14a225c45268a2714a60dac13b873b027a1d8427c8317079a42ba10ac321011a1f84037824704290c8604687e107e2104420786750e8e19742b1866d164e29944e9897915221524876836b0ebe09dc5388a2f09f204f418b83cd0682233c29884310a51073e0948145011a1f8403781cf06c6155428a8321164e157c33683e8864302343f0806f0936124c2a4832128ce1e6c3bc855f0ae2197433686ea8ae31af42b88a55138e292c5288a4d144e1b6c39d84f9062e16a66f08a528ae315c420a8a0105f2273a2b8c9fb05f2272228ac55f0cf61fcc52a43e994b62a3c20a8a6a86c702343f18362839f04a40a2808d0fc6073c1b1cae913fe19ec17c89cc839f04a40a2855506c6073c336855f00de0fa417b8a0087d3145420a83e88a2b0bdc4fc43e985ee27ea1b1c145011a1f84503855514ca0d8c544867505f2274a1b1c08d0fc201bc20a82158abe29520e7c129028a01bc0128019003e008c2af81cf131e19b45da84150aaa26420e7c129028a157c00f849301aa073c1b1867b04290d8e4f180a1129d08562aa806f042a254420a866d12a908562af84eb0429086e336855513d210544f242158032007c64980ea83f326cc20a89ac839f08a44a38129028a08a433d82f9128105965298667138d051604687dd133a0514518827f07d21e4c0d98396828b051404687dd011a073c0b281f913da007c24982ed0142033a0fcc08d04fe0fc45a6851505fe2d720b2c3f102c9073e13f83f1169a1b8c0b2cb6312b6028415789ec82c3058436d86e316b609e45b1416184e60234208840d0cb22d6c13c827716c62e3c5ae4145811a09fc33583f1028a2d320a9c1ed10561d020a2c5c9177a085438085fc825302343f187dd07e20064011819d02a604140b08b4d0cd609fc094812d12f604bc2d4836d040228c418b83cd028a26dc1f78bbd0a7e17249f086e314e62d6c6898ad6828b04ec6078571111104a60ce808d0fc60584335827f067e0fc45a681050fba05144db81f902ca0f3c0948545143e086c539831506c6541c5188761028221b43c99103220220f494a85a7039e0b6c5b1416182c215742b1856513ce293a0b0c105033a02342088019081e008c966812f0aaa15642a1887715d225d48b48a6d21da198c1b68201139a1d8409e8a2b14f609dc0b08317079a43f256bcb63027a09e487f421b820a067400c8023143e04b41b1950710da221460789b7028b0fbc10d81448f370fbc847415382a61e6c046866b0fba07ec29f8a1f0aae29cc4bd8201027a0ad23cdc08d0fba05962cc8a6682a7054c33f8b99011a1f8456c86630cf619b43cd8599142a298c4e48a6106c6541c2ff825502c9279e037808d15d2297c33689c3882a29e23f9c06f0cea19ec123ca89082a29920a9c153048e19fe246819d1385091e04687dd07e201bc33581fb14ce043c5ca82470eaa2a2c20a856116b1091e1bd819d091a052419c41fb8816103c3b74153811a1f8c0a98b990156158c50b811514bd054e3ee83f10cd6287c0868115172a155c53340ab83f62854086897280df02342058247015601bc0a980a3164d054e03780ab02a6091c046840b1492291c3e380a314850f0e43b8a49148e1f2451e4211856629243e98a4280df08443a283c300de0674123849b091a102c24987a3238e19fc7b743c387860844037819d0032008c09a43c380de0674246801908661fcc04680ab07860844593867b170a198c33c840b0032007c2068aa314b22a543eb8a830ac6152404b83c521ce29d23f9c08d01560f0c4f387f2878702ac0a9808d1492291c3e489e7147902ae037815315ae02ac52383c313ce2d1e2cb8a3c826b545c09a43c382a62b5c0558a47042201bc0ce8411081e0f0c8768749159d2b5e1088247178902ae108806f048e02342058ad70aba02ac3f080a315b3166453240ab80de067400c80ab0046084456b855d026a091c2058a2114d204547b74ad7815601bc0ce824708160064011812d15ae25f4510810d1edd2b5e037819d01560064011812d048e023420587e101463dbc50e810d12f102ae10889e7011a2ba43318679015601bc1088247011a15742a88ad91761063e2ca8a8281571234037819d003202c410889c3058a02ac0468023081e10443a590ed13ce2ba43318153048e32942a1855915ae08e456c8023033a12640cc8a331506063c4dc4ae995d22a6c3f58a8295d31f843f18a7e95af08444f38247011a))) (q (ReplayFast.packedGroup 6 0x22242d394651bea4f843718a7b04f227fa110c08d0fb608940ce81f50932008c11082330462065449f895f12760ad4142894a856b04ec1f1808d0fb2256418b877f07aa0e4436088890b4e51946fa93e10dc6255c13c8946844b08941158233127908960128019003e008c4ca822708c108660948a450432256c1d6899d0466165c54042198252291450f8571043208944bd84e3021a2674113895a844b2a040948a45044a1b1a142c3e310f108660948a4504be2a841f18499004621b4442828512f6086411289b7032a2674607887914610a1612f8aa1081a0ad409d813d136e0a1453942b58252291450f81f512b6089c15a899c84bf04a404687a506fa26d41e18b9104be1f14522833b078a15c6119895a878b0f1424680190ce50f1604687c5143e1dec3ae8499003e124c0118a3107ae0f141d8899d033215c44ea837f0cce2df45918401152628241f086cb136e03540c582d71de115c61a4873d062a0d942e28a0904ea15c420083e1136e0e440c58889166a21c440c81f7196205044bd8a670a8a29ca2b8c315068a0e044bd810d2a0e21b40938571220117161b2831507be1b7c5918a93070209dc4bd810d2a0e21b44429101072215c609e89b714e617140f743c5811a1f145188349143e0f5c39e83150ef61d74207840d13da15c450483df0dbe2c8c549834706c20dfc1c083c505d627544bd886d0d7a09dc8af87b32202169c09e853d14e515c604687c513da0abc51843c586c20dfc193825113a90cee1be8129011a097c3e28a450f4a26d41d68377078a0e6404687c514622674200834907c201f44db897b027607dc19d43c5811a1f140fa8221046208ac4db897b133a04ec19d839914610cee3bd86c10b6a29cc2cc853f14cd097e046837d0f4a26d4094848d0032291c19d808d06fa1e941e18b910252291c2b88377136a097c2728499092617f42a391330bb9097e2e38a690252291c2b88377011a0df43d283c3172202144da806f16ce1054546875504c60eb45e1899f14d20ddc00c801f004625f4097810f29ba43dc1cc89d7012e097c1e28d368b8f1e94046837d07862e440428129148e15c43ab8263136a0ddc2e3840084c7126c24c835707ba098a3d4c3e12cb5171e119895c8ae30df454f8129148e02343d283c3172226d451083690e6e15c41bf8667152a19c4546881b122e2464479910518ce282c1ef8b23178608ac4be8329021a267a2b8c9d706fa28842b889d7151a095454f873706d2206c48c9105064d15c62b88a6906fa2a7c510873706d20c5404687a507862e444da865b0cde2a545b382770eba155c29f877112fa29d448b813d086223cc88087a90c9115c61be8a9f14421cdc1b48129148e02343d283c3172226d403785c7152a1dc448b88f30f56275c13b87c70cde2d9c2b8844f078a19241c0823116461b2c50547c793ae2a7c1b487370ee224648828a8d0d0e09542b08de712f91eae046837d0f4a0f0c5c8806f0ce219f4546841516cd171e1be808d0f4a0f0c5c8806f0cb6171a39cc2330801171e54684150cca29622b8c37d153e1cdc34f8919220a247c42d836927e609444f783290252291c08a83b1133d0f0e3e687c7153d0df63d2808d06fa0f0c2b885550b8e0fb439c8a2100de15242af856314ea29644be841506ce2a3433a865d13ae1c4454a43ed863a0fb239cc08d0f8e0f0c2b885550b8e01bc50e85490abe158c5388a5512f2091c1b386750cba274c548871180e210c456d45c794d21f1c53245718ae21f1c3e48a7e8ae32a6c3e98a82878719e433683c3151a1e9403784990032007c249840d14b2105453485710cc619ec2ae854315062a544eb8097078a29d42e985ad08623aca1e1c66d010a0df43d2808d0f920f0c53c83ed0ac619b450c855f14a215545308019003e008c20689770266044c331867b150e025c4e7807113d639aa1e1c679011a1f243d2875d0932006400f8493081a0f0c28a857114be15742a189750cf629b42e98663139a025c09e8a7b00e20dc42188277298a351c75988fd0f56220a2b8c08506fa1e941f685630aaa28542b882550b8d15c62aa854914ba19b42b885c78cf627222b8c973004a006400f840d051e01c413680971d3210c43318a628a2b293c2aa8a4a878702343e4808506fa1e940378415149e198c33d8a53138e0fb450983c30a9229321e1c25506ca01bc20a87390ef613e41e187fd064d0fb63b1849b09321d2c1e7d1bd07321e5a1e1c5ff0eba1c4418a831714260e64513437d8f4a04a4037808d148e0f0c3e38555148628e41b5c66d0abe28fc13fc415146d04a6037808d07e204a43d287cb078609fc593855f0aaa19b40e7ca59028b29a420a8a8c825304a4551808d028a0fc454f836f039e2a34399836b2c460d8a1b5c129154602340a2866b07e22a7c1b781cf151a0dac5ac854714ea1ccc3ad9467268e26e451983cf062e05043ff808d169a0c8433e8b5c86d72a7c037808d082a29a440d8917124623cc871836328ce26e49a38a3306d614fc53a436b8eb60504a638273811a104420682730cb22d6c13c843116c614cc2d394f886c72d3435e86e30db62d8c5ad821584f2241a0e7c363011a0fc40a2812915462d3432d8b5b0cd62a7c1b781cf042a2d741908b5907da1b8c94a87c128ce1e4c2d385c3137228cc53a83cf062e) (q (ReplayFast.packedGroup 6 0xe041bb89bf12c6270413c83150ee2245c48c8127220a268c271914d0f3604144e482d38e2a148a118d12b046209fc50482f513da0ad600e88d08463006400f809709261cc41b982b505a244441bb82d30ee20bd448c9105064213ac11880ea864325244a184e30762043449e42d385ea259c00e893a856b0dcc398911106ee09fc4f989690ee2446448c89dd220a0ec4271810d130d09fe888834707c65ac2139c1a702c2042409a825f15422764398837304e6288c13f8a0d16460e044bf8771223224644f891050762138c08689a084ff097c0d3816113b22a843988109026a01bc13a827f070210041b9875b07c20f744dd8a350a9629dc34f8141298e248a13fc9d90032007c04b82f512be27c427586a9165d09ce0428109026a0ddc3aa82b4834f02140b08109026a097c037808d034e2a841f48a8f16ce27641398b23141a09fc5118757056b098c200427f84aa09fc14ec55712fd09fe3238071126509ce5478aa113b20e041bb897f1446191c0388255123e1a1c42d86df0f0628320d3c019003e042409a816122220e0404b806f034e02242758bef165d069e888837712b625044aa963f129105860b0855f034d090e3bb89cf1382095c4de41a782c21554084825f00de090c1f681a707d229ac51186750cba15242b189d9152e29dc4bf83650e21090e0848383026a4442118c2e101a908ae50089cf05ea27a2110c955129e10544a8416182120e0c09a825f011a058488882208433270c52f4161821204d412f816122ca2a140d385590b2629aa0b0c109070604d42258161222219b404287630212097c037849b09320fa45118749079d05862258109070604d4336825f00de05842ae911107d105860848383026a097c0b0911112fd05860848383026a2c8c336825f0cf6198c10c816122222a3a10cd11113b105861b380710ba2048e13a827714050426094808d021228440918161147a1f7c521866d0cc60a3451f8a4112de0d9c10c867b138a09dc2e742198252048c0b08a3d146e15642c98a3882c3048c09481091422323409481610a9228ec2aa8a3900de105451f86750b9a27142b1836512de01c456d41618aaa28e41b5806e824702340948135169a29143ed8a3d024608aa0a9c1cb1669048e094808d148a1f6c51e810914221cf412f8a490b4e170c2e48a3b13560504091896f02a62d6410c88ef02c108660948a4506d22324882914d02c3154c51c41538252291418a836902a628940b088cf12424faa0b0c129148a05043ad808d169a097c5248533086229046f786db04e5054e0a08129148a1d6c0468b4d04be2924208840f0f2643b49a392950d7a1b6c5b18b5b07b209e442b834111f2233c48388ef147e1d4c51c41238252097c524808d148a1f6c51e85c3147617244d581410b4e042450883690aae42ac51c410984be04a45248135011a10442078109148a1cc43ed8a3d0246086487681530b9205820a9c12904be292409a8109148a1cc404687db147a048c19f8b4d0462054c4d54231881e104412f812914920864876813502122914398808d0fb628f409181bd02c108ae415894c843304a409a8109148a1cc404687db147a048c4c68757159d048e0948a45011a097c52482191472048c5ac8547147608ac38a87550f3628fc4d581410ac225bc1ba82d32156245c2d388f306c61eea115ca4516b2151c51d875b169a0c743b28411081e46f48768779144a0c5c1fa867d0cca28fc5ae8b5b0bfe0dcc1f58936824704a410c812314710866205840f02561dba091c129148a02345a6831d04be29243b2806f0822103c20a8a3f0cb61d543388b5b237a43b45ae8a2506e61a7c48f885b043225bc091837b076e0ce44f0824b05ea4fcc4fb806d0dc64d640c34219811a2d343388b5d064204a452283730eb6102c0388def053a26ac1258bb70dfa5402084c12900de023410c810914861f7c51e85550a92158c2af8a39147625bc51b841509f204f451f86750cba17344e28a410a6209dc46688f90dee1922084c06f0cda19e4084827f147d0866094808d176628f43ef8a430cf228dc094898d00de19b451f8415147215545a34135825204d41158a3d0432165c4c64219825204d410c808d045628f43ef8a430cda28fc03782310212090a13fc27f147108c60948219026a02341158a3d0fbe290c14681f504610a363368a3f00de157451c84150aca28da118ca11011a1f7c521866d147e01bc4b78231048728e420a8679146d08c63368a3f0816103c3a485590a4619ec51b8105138a057e038815e845704a409a8231026a04a410c8555147216644c64135843204d4115855504661f3c49e413584320064011824307420ec41d58135076208645cc828d0b2e164c4c8428d8046097c0128019003e2a14044846084870e8410c83b107562e345cc808d04860a344cd42438fbe0a344ca4221953a1f7c5424219811a08643ed825f025208845248a3d048617dc8814243811a08643ed8129044228f4121821f1299090e0948221011a08643ed8a3d02c208c6114894c82c304a44d58a250efe02343ed8a3d131a0e444448599147220ec1ea831704be04a4524808d169a0584a324221811a08643ed81f504be12640128019003e008c112819d044226d45a4846107c6087439089b1032a25d41428a2b062e1dfc1ea8c0f0486) (ReplayFast.packedGroup 6 0x28dc00e8a59085e1aac17f89e2885f007452c8763010a104420787450e5a1e3451383170ef219b452887050d7a198c2d443d1891a00641cbc3b504c30ecc058416582ca19ec52b41658cce04242758085003a29641108a5102ca28dc119837f16fa1004382835719050596399801d14b202341478165010a0dbc3e8877114b6245c48c93e516fe23cc88289f90ea209e4509890720fa1af44f186ab0e090886042848d0e9a14f40468b7f14b61f4451b83b5029104561108a66821309841e88397022a2544130808502121d3c5bf84e3110e02321cbc555072d088652b841515150456286806f022a0f442e38563085e08822e3c11507a2171c2a485cd085e1434271806f011a25541f484150fa2295a2e6c3d10212103c2068787227d10be271808d10de0984084874d085d171e08a850d04c20f441cb856c8b3325c420a8976822b138c1e8855f0ac204541b6836f12f5045608481150b321d344aa459989c6098404685990fa219bc545459984c202140848b7f0cde2a3a272c74d0ea2286208ac73f09c604242728599022a044c4b0897b077a1dc44b38919220a41f22ccc4e50212166450f897b021e0eec4ce459989c602343e8859904c20214084896b130625fa2ccc109021e24f41dd894889cb098404281090b32256c2e384e516fd171e04684e30fa2257a2ccc95b0e7e1dc43fc891884c302341e888d10212006401185c7129a25644a485990fce427c4ad893f0aaa1d142b1895116fe24ec099834d022607f49e985f71b15030e13080c28b93450416545c782120c743a88b7f0b3117162188eb08b330234468894d12b21f544af4593863a1d44396458d8ec659022b8c7eb01190fd63f4808c87a30fd404643cd87a20f3451a453d8822102c353863a88c304ac41f43f591a211844a683f512a50e8e1d18a3d148a1f94521446182121d142308952842308441598a3c8a03288c0958a6a89cb1d444a444e391a22532230c8d1129a04243f587d712b210be217895e87eb1fa44ad43ed947616b4524437d86fa27621f5c343069a10021eec3dd0fa61f3454043dd93ea29fa1eac74516fd0496092874f107d0f3e3a78b7e878b113c75d43c3a1c623ba1cec7cd0fca2a121cbc06f0cda157c11043818d7a1e1c3b28411081e02149f286db0e5a26fc4e8874d04f2241c4e7437d86fa16c44d1437d8b4e16b41b589ca86f7163443f43738822103c18e966484771044206823a86d7103c20681510a790d8e1ba836d148904a6094801d148d097e00e825f15450d062d78a76867712749e2426387c6098a108c5df04210ce63a38bcc864f00b4a4043218e8632c2170c40f17e10ad61b3914c855f101c55c429d89564d3a142c3752a1505863ea8160850713346b2427f8c62525a139c4c72d35099e01e95ea84a3039c463423188da1402115c4cd0cad00763cc801c83e3226c9ba41eb895647e20d3c85325ad05d60ba8ab282c31bcc67a40c1834a030208bc029022d04d625996548223067c8ec4101893a0402084c95d003b04440848135011a058400e8b49136a10d4888834707c65ac40d389d513da0bd450441a78fb6185a088c109011a058400e89b5169204d415a401d834e1584084813504be009400c8023022200744bf81eb13e208ac1ee8399073a100451189a1025a0dfc08681f713b2099c0f8422b84be04d40848111003a25fc11881a709ca07ac0de806f0932008c51a819b0782268411583df164609cc1a3800705d108ae4f882af141907ae0de83b107360a0c4d083c11469007608881bd0462042409a81eb076200741cd82831276252c1e0893c83d704d4084823102c209fc19081eb042b28c44f682af141107ae0848135046209fc8888377086a0d8439881a704621394332866f0ee22fbc115891712321c1447991050d7a07ac4e88215137d07ae3bb890d064e286a088c1a7046213940848135022207ac19f827f07620e74170825083d7069c1188161021204d412f8aa113760f84200837f06ee2764511866f222e09545474111834e08c42728109026a097c0378019022226ec1f0834903d6001cb368273821204d4200834b0462021424d8499091a103c1d8839d0f2e451c35c41118462042409a811107c60a141a4827f07625a4c128c9a5134e0abc4d44111821208c414281350032008c8888377025a0f1c088874122c224fa118c273011a0584118833916bd08c60b08a990212023412f823107c61d940d3813500de10041a1825100da1eb427380eb195e5702128c1610212023412f823107c604d42008377143e1cf42068411210a2a4c094837f170e09dc1c0897b06c20d2454c80231bd209444fe83b107362674518810d0efe138c4368885072226dc3d680c517f9069e0b08109026a097c0468411081a069c11883e3053a10041bf833915de282219cc1610212023412f823107c604d4200812906fe2e1c17d8a9886430f8c3c98397073a0cfa14ec1a704e702343ec810904be058411883e3026a04a4200838106ee2e6c4bc8a1d22324fac4fe8919076244145a5810d09c508c655087d91539069e0b08109026a097c0378085034e0dfc21a8667164610045508a97141a0f841ee82630eb61cc413c89bb146a19c41f4875714460da46f7829c834f05840848135034e09cc32d823113aa2744398875b0816103c888827f06c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xccc1d983b5177d030e044839d06de0454205813b0e9e103c2918109091a006406182290b1d030e044839d011a2d5c0428115081604ec3a7840f0a46059406185570a7e0e6c20883630d0e1d9c36f872d0f1a0414084801901d6001c355917902560854121873318a21dc49018919220a0cac4e082ff14210d8e5ab8085020a1034084866706c603ac229844f000e3874641439d87a204ea1bac109003259bc075412587ba2a841ce8a9c81870224061812506df0ccc046412582760454246801906de0494130436f822a04ec3a7840f0816148c09d8019075e008c1da812c818701b41cd811502761d3c0b2808902121264205840f003e124c291853f0aae041448990e90186199c046836304661ce43d485fc86c70dd41b78aa112f629cc5498363027a10c42ff8163104a23cc87186430f4e14ca1b7c73306de1f443b88a77074225fa1baca45147625bc09e8375224e191a061c01f02760454205874f081e148c48980890212126c24980c30dda0f045ab808c878308cc591439b82760224545839b01190e86490813d21de058a1cdca8f0fa20f4451f434187362a141a089ba87370e6c4d885ad135d0e6e2d885b514d90e5e5478a6f0b6a26ca1bbc57507110dce812844d203908ee20a8a5c8277022412f41158112097c0b2808907d20454246801902760e5c4c5413b8fa20232061c68b04761a02044c3770186022409d810902520dcc1f18738873343cca6a4377811204ec129437382520dfc3454305860a113c2268ebc860b3ad4229905484af042439c81288277030c044876509361234205840f0f0e0da412b813b0e9e51a42e485228277023409d80c30112059412387e70229095e09d83f101120e8c046413b8eca1e1c1b480c30112059412b813b1432284420a8a1506e60c1404643738e9e1d943c383690816103c1da891c86d310442078592860b28743f28a1684af030c0448109093612342498115148a0f3c1f183430e7213b41d986b51c5d04ee3c380c30112059409d83cf048e262c1f1808d0fca08643c590f90ad904ee1b487370e360d341a1808902ca0234182840107660e82061c0890eca042409d8787070e0dcc1a680c304ae28741b4837714861c841da897911be266a1bbc13b070e02243c3834d091a124c1bb8b8109d90dde1f88387069a1e1c04687bf07460fec2fb8dda84af030c12b87e70119095e12b81650112030c09d83870eca1e1c1b9874d14221cdc1b4808d060b0d343c3840b081e0e8c3df909f0b86169c4d58a3b02821dc48558917124228e487190ef0a66148c2ab844f020a058c4b7425782760e1c1a683430112042439c82570119030e09d8387069a0d0c0448109153202340618a450e72095a061c74d0822102c182830313aa030c4f642578df6123424984ed1c5e1abc3158b73058e37ca09dc0890276095c094801d153e0074084823307c60c9424d848d067e1adc1cc90e10f360ddc4dc439988165404ad582a708010dde1b4849b0822169c2e18a750282445c855824b14d21d4c460433f803a042411983e307620e6c3908349133e0cfc519897d07825a4c4dc42578112094e5a4808c82770074510812907c602241bb8109011a1ce45a440898eca0424042825307c61c84046801d04ae0e1c4be8a9f011228841bb839906e64444519877903ea08cc10e8227150626e44cf813b0bc61b02044c10907c61c8400e8085070e25f4208840f0e6e4fac48c9105011243b43a982b514d102261928109011200744f78b792232275a12bc253003a04241f187210112095c4f7897d153e2a341ba86470e66246488283cb20f628821e5c1090112123400c83ad0161095e084825307c61c84044808502ca2dfc1e7872f0ea2045412b84150b32139418ad3eb06ea044c8a14257942a29844f28257222d094e04281650212094c275812927ca2dfc1e78387213e1cbc0fc811513160dbc18a8a6113f60bdc4f286ab0e0a1af436d8a6304f2325218ac16506de1d443978109082a13943b89117165624641258599220a08bc1908329062a04141de94f304850c564c88415132d094e0428253070e04a2129c25302ca021451f8415062a28e2129c08502ca02343358b7f079e1d34129841514be1fa453343878e9a2dfa18ac3cf0251088604283d482cb0c54042822102ca0e1c1e583d587aa04a21e5c165044228dc52783f514ad0e1e51b8a4f14b61f5c0464315844228dc0b28a4f0ae22952110c3d109c505960b28a55062a295c1108a5b0f9a0232110c16514aa088418a8a57021202343f38a37046610d218ac1650bbe0c5452d801d0aaa145452c8563085d0c56110866914a61d7c1c3816514aa042400e8a590ac625c404686750a921f545288a4d146e04f41198479075e10044fc8a13079609e463383150e31088611084e3803a2962110c22114ae271c0b28a550bbe04242b1808d0aaa14542178a5b0faa28dc119838316460bec4fc442f811a25c43a28a55091a00645bf831d069a46bc50993d30df6044c5a28d9e844305943b5868b02ca2954084808d003a1f9c3e68a59146e296c3a6823307c62dfc1a1840082cb05942178a57021213ac046801d14b2088427186ab0e0a1a1c36d8a5b0fa20ecc51b44e3938e278c17a89f90dbe1a1a217c9c7021213ac2ef866d0a92145400e8a51149a1cfc52c84f907a2) (q (ReplayFast.packedGroup 6 0x4f941b4810f024626244cb898d031a2612091c7650f0e0da404283cf27ca46f4397810f028a04246fb86bd0316048c1c089d511e63144890412382460d94190886d220a23cc48c89070ee22a2a0c5ca1113820be44f94145942a28e4530818d1391043e50189d105f2290206ec08f0f0e03743a287a281bb030c23d810901420ecc0618109011e2cbc04687650f0e0da424683a3028a154c11785f7059602ac9e987a306a60d143a68149055a037437d8f8081bb2a6450e818b222d023e06181090936123406e808f0cee19f435a810f0eca320a0a2c99b133a1f9c4c6410f86860d3c16682ac81bb030c087847b0186156c1e780cd0eca1e1c1b482fd01ba04246a681450ab20a5c12189c112c62754050836711be15aa087c0c30932124c08785650a9e15840fc86fd225a2f042ea41f9821202341d183e30e4105161c386af019a353414b8b9c821f1d943c383690032008c099810f028a0e1c35780cd1b3e0b1c4f289df0226259a0a2c10f0eca1e1c1b482430d56051404686fb03172d445444145821e1d943c383690486008c00c813307ba15ac0558d9f1905043e3b2878706d20bf406e8c82821b11ec06140dd819a37ca061c14501121d143b180c302ca042420680dd237a1e3408682130bee158c2aa821f0a920f14087866d03f20fa41cb85b50475043e011840d02ca043c00c80890aaa04bc06185f7078a0424119821f09320664a81849b09260e741bf865d0cea1b9c0c58a9d12f2274c53287a70429062e20686750cba15242aa95030cfe062a10ac071257d062e055818b12fe276453b8a49152e29ac511836d0e21062e3d387d51e8e26ac0c58a248427126401180890e8a1d8c06e91bd0f1a10340b2810d021e0664a8180c30212126c20580190926084c1e2821504220acc116821d0682150c09783af042e02ac2f18a2b04322a144d8865d0f4e062c73186e71a55085e08491bf044a16c44d0421582ca10341e29503021e030c04481090cf619b43318215043a0d042a181f907d216c410c4215842a08e42a88340842b07d4084821706d608544ba8a6d145629ec4e68a8500e20dc43b0813d15ee0c5c1eb827721f9085620685e706fa0fb43eb897f14ee2a5c03885c4842702240b281090932124c57f85d90a860874108866d0255043608480e301850376061808902ca04242068399021e037455a8181010a0d3c1a6831d0936006400f8493012e19a437382f1010e25a44c389f3019a04346cf4145811203e43a280c302ca042424d8493081a2dfc1a6834f010a0e6417780dd067a19a4897410f811203e43a280c302ca042400c801f081a089c1118229011a043c33a866d012e08441cc8b7e821f023406181090452084c1118227011203e43a281650932006400f8493081a043c04b839916fe17641e283410a8604ae10c82151315043e04680890e8a059424c84930cf608445bf834d27a617542a1824681f304a424c802301860424113821d032a08cc11680890ec60594208840b081e007c249840d003a097c4cf8a8313720f8c095831d0e9643b4519818b021e150c07c8a750baa16bc1e2410f803a25f44cf8019004604bc534810f056d04ae541899f01120064011812d17322e92061c0890656098c1da8263077a02243a2849b091a030c0958787044243ea095c0c3011204ac0468019003e086c33d809701120234061821b0cf6198c0a2421b874202220a2c0c304c60ef40b280890e8a04ac3b18411081e1a14042872d0f1a05144c583c1079a086c2a485fd0b4e14a417f89c8828b02243a280c304c60ef42068165011a042424c84930aaa11842a185d304860f141a08b2f004a0064135840d02121234942837301d61e9c062920313262922061c263077a022404687630776030c201828d190504ae0468263011205942ae81450256158c19586af0d560ed4123c21913161fac123412b867205140448263093612341da812a878b0f1422684531d650f161e29052867302242ae808d04c604a43a285630776100c1468b7f078219b4108428d8022376c6f983fb058e27820a2c263051a0f740a283f507a90516044855d003a1d8c0b28411081e0fac1d6872d06721d140a243f5811204a43a28e2f16fd0f760508108851b0224392871507aa2dfc14643d58112158c2ae826304be030c1e0c25f011a05941f482190fae0ed44c543638e7a2c24a24879c84c70e6c717839b011a02241b1874502ca042400c801f16fe030c13083c10cf62cbc04b855d0ac6098a061c0c311890f06046808904c20e86108855507390986246801904c10e760b2898b048e1f541f4439b803259b21bfc99b131a1f544d0436381120cae12f828da2ca04a2131c28d043208563eb83e882571ae433686b6824b06ccb3640d5869a098a061c00702121234075814905920aa409540898186022408484110816006400f8493011a097c3a6821516ae049411983eb065611e41bf873906ae0f841da83b31906035456182a90c750cae044808d042a2d5c092810904660fac061808d16ae097cadc874d0822102c012801907660ebc64190f0842b030c044825f0e9a123429e8671029204ee1de812b877656aa08ac9a1133a1f444c640c381860454044848d092604ac276840b0032103c011808d04be2d5c3a785230aae0ed48a9412b821213ac00c808d04be) (ReplayFast.packedGroup 6 0x4e142bd813a831b12ac02884af08a2063c0c681cf0de61ad434683010df201dc80095491001073e2578451288a544cad293351b4e22d445c873f0a2617fc44e88050c324fec19388f1027a0dc4b16418f8c2218acae995a4831b169c0c184af09560144228818d2a2601dc379880310161ad4449868d0836162c2df418d8602062e2578451288a569499a8da7116a22e439f85ff04ee2274402861920fe572419388eb027a0f0a0b5c2e310d248e20b2c1bd03ca49ac59a4145828a114c7f0929f1fe105160a28ff082bf12a4020846f261a24043c892f8828b057c94f8fe1028a1bec7fa4145828a3f5414b802b29ca3bdc16780190956433426a8dd900224a146a486110f121c348a3857f1fdd057e0a28fd516d23fca0a2d55b1fc200b42298ff12972573c7f984050496375c6e994710df222dc45e95a5266a239439f82d90d26352cb10887e8277242c59a41338af62cd2095c8b7158a3fd2094c2d9052e0486163885c823f1bdc25b840702371a4c16c8df9243d045618c831b0fd9043e8008ff7141e3fba084c58723a503e63a991f681bb13249e040d581f600f4988819507ce05aa061c7cb0fa22cfa001c11f0006046a055d3ab2d49027e00c92072b7a1efa04bc451216d023e22e947c80df2d948524019803201ba046c0552bea00760e486be8033006400e8128811312bc9f6939d08750096016812080470154a67401fad3a22d200ec01d0046007c00c8025153e02242ac8019091a124c27680f88113006400f874901aa0e0c3b18109093202148de825f08021e4c04f822707960f1a012c01900462a0c00f876b0112009433e855b13ae25f43378a8d03c6247c49088ed21de199454a85ff011a0eb40fd899f0a820414101828514e9023600c89d7151a1ccc51082550c3100963b580970047007c2aa85530111007e1f880190212007c1f18023004a023c19f87390d62023204bc01904a5023e01280190046094a012c019003e0074534838307c604248b28257044e0092011c01f0032042424c809f003a008c3368679039d008e00e80190212126c24680890cfa199433786b91bee1b8c0114025831e267a011c9d714160bd44f7401f84be0066011801908ea022200cc3d10e8a0094875810f004a008c084849b0032007c249840d011a023c10884e70ac615542a48165073a197433a88c50dce025c12580c3015627144b78a431476290403886c32d1d02ae3ae87d5079a28bc4bc8a711522274c18b80aa8187292451a8a7712fe276454b83cd062e1d84055c07106da04f413b885927e5023e046810f004604242468019003e13a4275867b0cda0594047850d0aba150c5cc8097020a02ac5428a49151e25fc4ec820502be2cdc28084328157126424985d30eba02ac5158a3d14da25d44e6831707ae01c41b6813d02c62094880827504ee27fc36f8a7a815710343eb89c512de28ec1f680711d66198c2188a40811f04ac0b240258046042401284e701121d8c64180230212009427380890aaa0234275849b09260d0c1a6834f2c621ce49e9839d0cea197435786e705d6480c05589d306062712012c023092644ea011c0c3011e008c06e80250119043e18f878d021d03761da80dc82273a0c74893fd1cb904362f78ff081bb030c06e847b06e9037606180dd0a9e006424680b100460434047802302120374061854d043a0dba086c3b30471037606181090046023c06e8341043a043433c836e81bb0e6c06e810901c6008c24c808f0926174c76180230932023c24985d3081a416c0fa81830bda023206ec0230932023c24985d302120364071848d003202c4061844b01ba1aac166810d06823aec792951520410436084821d0422023206ec0230932023c24985d3081a030c08480e301b2112c8328341037a3c9c82a8e2d1c623af425d8aeb005a203c408881724d2224c40288a103e20a5c149841b083a55fca0d4025842219e4199402380460ee406e808f011a030c08482290abe008c24c84930a8e17f42ee83ad16ae11ec33e80eb018a480c01280ab13b21f444e240ab85fe0bd44fb4025948a0bfc4ea4023818615842ef808f08961e64084801900460094114810d0abe154c09980a1011a0ed45ab80850cfa19bc09d82430156320c59740ab9b2622346e64025818615840478261004a154c4c8898912c21d0c15a91051232157c4ce8115289500960618023003204b42a980ab004a1e343bc8261011e04240a2808d0abe062c0c681f902260fec10f8f50828b102c0618023003204b42a980ab004a1e343bc814504c2177c0478109081a157c046818b031a044c10f81f907f63d3c1df86ef2d0e107a0fcca45142225bc39a8314831b06345228a11144a25bc39a83912a120ad20c6cb77031a1f445118b2b12fd063650f8a310e860ca4a848390822726dc4d587d1137500960618019004600942b0812d0aa6044c0558123819a367a089c023003204b44c8898912c203340898d9e804b048c130808f0186112c0128019021e023408a8b57021a15842a982cb0cfa19bc055826d077e1aac0038f631ce2545476e418b94d6299c3e88a38828b1264011819902470e9c06e410f8ec61d148de40dd891a0064058408f81860374047847b0212123400c800701d606e405840dd811e030c06e867d0cca19bc33c810907ba126404f87870eca))) (q (ReplayFast.packedGroup 6 0x95e02393ff116e217cb39825704be32249b48e7284bf011c9ff930b1171095e9ff88b7116a59cc12382539912399a123c44d1126106c2878511083a12bc20380512a26369c149818b0ebe043c2ba81150a6a21fa121c2030b11006600c87fa829700640a5414f8032053a040c0190101050e00c8142845f0064866421d80324b8a10dc0192309080e00c87888267006497d412b803242fa090c019093d009e00c8026813711c431b403780aa212a010c0370041020e37c93d8808f087404190d3008e0b3c7f84047843a020c869804701360b3c101812a8107086c041809a808f011c04d92a3045d011e0238efd0266011c77b8ef5089a026c10e86fd08f6048458e41338256026e023809b1ca23a2c0998e91008212a41238e9320f2426c45a86292536090a099ce511d1211341238e9302663a42123c0951d12460484d88b528e2112c48086291d21025625a8094848734f4008954b2cea3a3a11dc44d1679087602384d701d6020c095821b045e3fc4101c4a905620b5c83c880f04062cd40d9890b10be015420384a9002237947ed91cf1a52090415d838b24ea06647aa80ed005e1fba10dcff105ba086c117418da9260b6c88789068257020c0958ff1045e12a40c68b350366242c2ed82c500aa40140b58fda831b08bc2bd8247200904ae10e8083a54600d4b3681b3166a06741678c890956011c095857b01063f8477b8f4f1fea12d411086fb28a9020e2bd84d7080e12bc0c6823b089a3fac37d80830dfa1c1c26f423b895e51ac26e84db0de61becae68feb1eb2307c950418d9dea3b44780844d279904ae01a966d03662cd40ce82cf191212acae7857b031a3fcc7f08f4f025608862898405234e224c43f85a324661a349c6418d808e322411d95cf006a59b40d98b3504a6088412194710319094e023823b0af611347f48247a3024e1440742438442137211dd5cf1dee3bfc77a8ed10df211344b6421b843611347f3422f808e3bf210ecff1008e3bf47f3844d043908b60ce8c4c8453144c2ce4227a0f24eacaa5422582f6099a111c8b7116a217c84d9574844322dc45a8893213646047f492a11ead0876ae79079213622d4a38818d09b9080e25480110406425c93a8f5484073794101421b895e08668cf9078842f312c40741eb83962662090c6fb1e0102568c093ab141d011e023812109aa4dbc02c809503d60b94020958100223794b254121813607ac04a80410241085600c8d2929bd07ae04d80d71d22006404d8047012a035c74584af095243342b98699008212a431486fd2ba2109c0f5844b16e9025604a8035042a135cac080071fcd025600c8215008e026c26b8e8b1d12001c22684ab21ae433474380330dfa0b3ca53819d01290856023809b09ae035c74480070136035c7458e89089a04ce0998b3519123994ae88b3c8267006434c84ab25c63a3caa588b711264a84732803d035e4b4c8bc8e870066106c20e850d0c221bf48fa83b9182902562b986992ba231aa023c095042a011c9518ff0808f085402380952b9e085ca9f8407247a4a8c7ed8389036604ca10bd2a32009085602380950082026c090d5811d21025602395cf013602547458ff31fe23f8486b84051faa0e242bd8575166a42d47f7409589ae085404a90d72a5a3f9a04ac059006a085c225844d012a3fa47e9828f05b21be40904217842e1a4c20386f928e224bc45b885f270a4da42bd8fd9216a2cd210bc0352b02401210ace931d223a2486b8a0f2c123a1a023c0d7008e026c74840478136035c7498e8b2b9e12ac0238e8726d21fd445e8a0f1d12010431495a1084d011e20386f901ae34f40088693042a3a240238637089624bca388e8f116e134c9c285731c9108563498407089a283c45b9385112615eca0e92a1166a3a3c31a8e648427492c56642118f3230520a2c02b00a2101c45a8115116a051444e875f2b0908163b393c883f700ac45b88b51172224c402841d083601dc1278416828b00ac02884af08a2101c45b88b51172426c44e8805214a4decac293fb00ee09e41ec814105322064441884111fa1914301887f283a15ec0e6410fab4a486499a409b821e051404d81fb005612bc2288011012e0a5c4029513117207e426d8de50bc2080eb3a8ffe83f70514087809b2ab63f6a0f8c6f3183d026e0f881fb05ba1af402884af08a2544c04d8da7053622dc45a88b91126227440293fb00ea04f47f388372b4907c60f881fb805a3f9a0f8c1f103f31be480241f188a212bc04d88b5113a4fec02888b9100a01d409e88b71126544c14d8da71fce569499a95370a1e209447990e3121a5a74297418f85262eea087d29f021e05140c7802b08a2025c14b88032a26224c37d81cf0c2210747f541cf89562e8a0c7d4b91fa600b40e786fb1fbd043e94f8145021e555437c818e83c7224c9df9384831f0514aaa818d8df64022087c14500da135c08780eb21ae3f4cae9813b805a073a087c10f005a00a46448f4c821f051408782cd1fa6574c0e7410f828a114409d810f1fa63fa401f862b178d043e0a284ab00a212bc228801109ae063c0e786f30d6a4ef494886b30f32574c969819d031a0a3c15382a100ee200c4008805234e224c44e88b9083a4fecae1954b0a4a177c087917123264c520c6c3bb04d104ee2558451031a3f4c7f49471116e) (q (ReplayFast.packedGroup 6 0xd406b80592352469416881bd061602441044133838e011c099818d04a60a1410b42c1858e0b5c3b6880e850b1bec379851f095202cc2f784af002211cc8e794530a1a0b0418b85750392583490b8813034a238417785bb0f4a0a143b3835706b60ba43744285850a3e3a18bc01108e612a48e782c128a6143428f8317005e069430885ef20f2203c40a91a70b3a121c86d43178952473c239945305de49d47c38dad2ce90bbe72282851f190b062f794530a1a0bbc28f84af0582485c0d296831e890bbe70693392ad50b067e78dc704af59d47e44253831a04cc02381c7002211cca29850d095237ec257851f205e49d47b181a5242e59d4814418d831a04ca10ad3fd18b606f412b418d808e085410b86fb209e147c226825300664ffc45b818d272109b602a85ef209a1134b3996872a6a4ff47c681bd20e24eec7e74217895e51ac05a421580aa17bc808844d2ce65a1ca9a93fd037a0bba099c1c70022085c13680470bde08540088133054f1bec79a421588e6514c25491cf006a035c02c91d501261984153413388e6514c28684a9239e18b42f784af016a085445b8d7f234e217cab58eef0366090416393691e660a1476e81a50b3a49f42438f2d058204cc1c58c8e850b146c918922084db12a47848dfb08e6473ca298285042a1be48174217838e135c14a804700220c6410b86fb04da3c54708961c84db135c0038f34842f011c18c801108f6085c78a84d5062d085e25780b5117e213445e886b116e20c48d385ef00da101c26b844d000e094c01996732b6a18543098d791afa3b74286850f02f6099c77781a10af64e6c2d086970c02242441689290f3a09b410b85088633135c18a86f909ae0c54257960901690c5e01a8f151c2252c218acf3305fb001c82642959e12001c8084215806a035c02c91d501261984338854516762c742188b28838f011c14a8215038e011c75582fd00aa02cc2578e83022659ac22596831ce10bf626b80b303ef03ac0d9923c838f01542288c71274e4eb4a9a88b9037a201496f82ef18e222d484d90a5113a561413c875f08a212bc9fd88b9100a22dc8d393a7038a071c02a95350bde101c015943d25c2045414c81f726010bbe7b18fa9277640a212bcf6f1f624eec8234215808e0a5412b8eab1d3e397402385ef0022085476482ddac12389a10ac0410952356426a82dd0896514c213850d042a4dc4b3a8e831ce247fc76142dd8bde12bc26d88b7234e4c0c73881a51ab211bcb3a945326263b0a15bc50d2ad5095e12b82b685974dc47c642b798e2014422888b9100a4b7c80893031ec50ad6268944323250a5614a804685671a5c43f4295889a12bc2f7967327fe22dc45a88932136227414a82b300aa54d49fe8c5b214a53dca0d8be1037a071c13c875f056a399c74e93bb1cf10ad6203802d2cba52cc08a92f729250ace26b80071e110a569ff88b5113a426c45b889309ae001c22684af080e094c019861308360a5402a9535214a53dca0d8be1022a23bc3af8279216223342bc88f910fe1a44322429584ae3972146d4b3083a025cab9880084a711349ff80332b3d085e8d6829502c501be129821700dd097e9d08cc2842f011c12f85ef002211ec37e8699051a00d425592a3095e101c64482cf2cda4a146a4819d0366189c30d879f0566015415a82b725ce15d410b42b79eda59ac7d742b589a251048638120856717bc25784071e323b9c37d857b0e0e02d212fd29f095e135c12f8257191239a40d282b501d60acca53857b2cc10ad60d2929f04ae12ac257822f0ae60ace2f784ab059e352475787990df6595c2d0425f9d2e11440288c711172201412f42a78aae151459842a18af64e6cab585a10d221cec27c88c284af31c49d0809680df094c03782568537582426f406f808e01bc25780b50bde4a8c71382758df64142037c8b7116a426c42f92a304ea13f49b4806e84eb11ec9518407002237b4809851f1e062d04990900e80df01bc78b425784a6011c94f85ef04ae31c47138eac84af4a7c02382571d2e114413a42579172201445b885f04ad09d645c88051d2e014412fd2df19123d6a12bc09726d23ab2129c04704a6095c22684ab04ea00cc12f428d89aa51041424275a7fe22d4b39847b0dfa1a64226801104ea00046448d93050a3b4ca9a924d09a23d82142c03501ae51ea12bc253008e322412b803304eb12ac226825fa7fe22dc4498ba684af59cc7338247805a11349ff88b71126106c20e873f1172201445a889d04c2091a129c04704a6095c01980310bde11ec2268c891b263d9404a825f1da5098e2bd938484af094c023825727fe22dc42f844d1126107420d936904c509b68d381a10af64e6c2d0877d121224a43ce82c72bbd098e2f79673089a32246d7818d08f6097c76f418da7fe22d444e909b089a0154a9a8c5b214a506c0c68be084bf004426b80d7168258ba12bc44d2ce64ffc45b8893083a106c28685110a1e095c9ff88b5116e59cc2578011012a11ec203825f1da636446c68d93295e14d426995491ec1097e0bd82672c3e359c6b58ee50a6a4e6a12bcc891ec9094e12b802d006600c41294257889a011c9ff88b7116a22e4449889d100a107420d851104ae098c12f86f919124afa108c68d0421098e13086f91d41098622680512b0a01dc13b86f920fd) (ReplayFast.packedGroup 6 0x52cc0aa850d047a0eac09840fd836a500407e42b5889a1144644833e814b322419e817504ea10b401080a501fb51ac21b40a58d7a07d414393ed2a9617b483981f50d7a0a1c9f685ed0bbe5114379802d00aa03340da803d183e0ad4a59841d0a1a1844ab9880128be4ddca1e815501fa0a3c05290b920610296098861f25620cdc39680a501890a1e01688b7116a0514449909b113a04eca59841d214a506c2888286867b322419e4341a8d6552ca3685ed0682545480743418d32134492690151002025a19ec33d02e90cfe9818eaa867b4c0c1944339aa2a4042194d07921360b9645a94d928d905d6216802102ea113422882e515ba34e475542e5a60608520bac2750d7a10b401081b509ae05d41949401000e0b92199d0b91e190ca6216802101b205d413a86bd19120b9672e82a7021d05d60668275085a00840da803d095e0ca426a810b01b22b7469c93ef05ca3ec486e80a31c223aac945857b092205d40de81db208e1784aa588b5113a22bcac285bb0c7a5512194c4af06524c0c26e832b8df63c62194c275117220149818e551e2a025ca5c8f02864f397404b8f08864305cc84d889d249a4dec852941b28b206f4168863d0036016c02e82350de22fdc0964317a7363bb217ec48f09161ee40ee85dc85df46841559204818b134406242858b02048213ac42d0042135c17782751bfa36f407184ab062a413422680b305da0b5c44c427585de0a1413a8ec885df10b401081b526060c5c6de817301c60de425582c505fa112c22695b701320bbc78a42fd885a008418b8dbd26060bf407182ed05b2226217ec4ab02160bf218bd303050a135c13a8eab000e025472e42ef851e246a142c27508a210b40109303050a0bbc08580d921ba0bf626b80070df23ec48bf857b288d0bbe216802103ea0ade22886f928e222d445c909b100a460404b813b1e290a1613a9303209a043c37d907684eb10b4010826d807a06d4b36426180a2404c78b909d012d043e0168da72a260a5c087425f89a6596210ac44d08a23952046c6f904e901be17a8c9a804301bc010808c812322fc42688bd10d613540484021aab6011c0108215089a52e42579079213622d405a82478df6413a10ac4af031751ac9d140c58b021a840904021aab6031402385ef0d7a092ca5c8f152ce64ffc76e88b7234e062c72e82a903760cc401095f126ba0adc777418ba7fe22e440288b5113a22dc449844d00a200b4a599585083a01dc2888418818b556c062411385ca592a062c04709aa004426b94b9000e03147089618818b13542f784af09ae001c0518eab08a2014463888b7116a22e48d3889d100a10ecb46863d1ede445463d81df0a1a123c248956b0dd63ec406293b8804306bc1648020811b091c037955b0226101c023821504be062c823808d1e29062e2578407089a59cc9ff88b5213622740c5805527fa316ca9a90a528363f240de8f870d924ca49dc418ba7fe22d4b4e8f2c8227062c023821504be044c130851f1e290986154851f27fe59cc2578edd116e217c203869305b24e149cd85731dde4c4418b95f0822717bc72e8eab2d0e1134b3981bd02264eec738425f84da3cca10ac047095618ac10a825f0a3e17bc25784071c4e1a4c45b939b12163b9a12fc5ef095e101cb3993ff116e22d412f909b230212ac644890b1d9d085631584ab0bde12bc20382151e2e2d94852880f04be094e4858fb2842b4b4c2f784af080e59cc9ff88b7116a097c84d90791dbe06bc778418b8b4e092c02384d700da114402885ef18e2062c45c88052d1a094c10a8f1484a703ac86b424780de0a14aad8047048e0bf426b824704a6001cb0d8eaa84a717bc25590d725a618ac17780d72ce64ffc45b88b5234e098412981af2d3a39ba17ec04709ae31c445a82fd080e001c990904685fb1144257804718e2014445c88052d1a22dc8d385ef0496101c16692d30c56067412f82fd24c21e64a54829d0de61a3449742fd83163ebc0d78f6c848f135c12382fd0bde12bc20384ab21ae4b4c31582ef01ae59cc9ff8e73116e06bc12f8e84848f135c12382fc821f00b422884af2a2609dc087424780a231c445c88052d1a092c3158321048e3dc2190cc71116e17bc12584af080e4b4c12f81af048e3eca142c28500dd0c66349939a862f08fcaff42a192163a12142c285008e17bc269801105420c6425584a9062d0c6615084d32ab6004417783179c22586475542ef895e101c86b862b01ae3ab437c84df116e097c4858e7a854312bc203804708a2014417784ab0952136c7058e0f209a22dc45a88b90df2469c44e88051b4e4fecb46863f1ede18d47d881a105410bbeaad805108a212bc02382ef274622e4402968d18f63dba177c451095e101c166862b05de1bcc35a868d274622dc9cd890b0df23eca177c62b00a21144257840709c222dc45c88052d1a097c4858c7b1e79097e8d392d3033a4e6c2bd825e850b135c14282c18956001a142c0470bde135ca9685a70496011c9f688b7234e062c003862b04c2242c1294261a5a60674243825f8d1a59dc14e4253895e101c9cd967318f6398a0c5d3ed1172201445a889d116e224c226802d031652cc20e851104c1085e1609078831700b40c595128413134c09041c784be5442099c5f30bd241d2037c06f026506360d995e88123)))) (q (q (ReplayFast.packedGroup 6 0x2fcc838418f816604f4044926f03c5060e0c18219253e12bca3584dd0df64e1c818418384321af40c1410f821e304c37d823a830701b4044823703060ce4059818f03f7015420381fa846f01b41724219827a08646c780b301124a7c73881f120f203b484d9583116a552c7614219827a08dc255849109160154044840704323dbc0519011249a00bc83c8241116a203c3f7954b01da560c8234219895e086437986fb249a224411dd2a11f1d08de09e9215011209d41728eaa83f707ec11b41f1880e3a7c72e802f048241e402a9592831f063c78441839ce254547b14037895e00da0bac0d921ad04f60c18175027a10b401081f10476556c7d8423ba1ae038c06c955b1cf63b9ca5c805101063eca0f8cd6f2aa2556c0f8422783720e320f8c1f11e2a03640e841f181de12bc203805512563aac407802910624e6cb3c87ee83d717bc023418b837259b20c1c42d004204f40c181eb03163ec46b48eee831707ac0c1842d004204f40c592a3238a3b9a0f5c183085a00840ba813d03d607c469782271ad23c22113c0ef005e09044218d691cb907c60f891c51e2907c60778eab202200a44394183885a00840fa813d030607ac0f880e31a7e3ec20f8cfb11d063ea402a8083028a03346e38fcf2a96095a0f5c42d004236e40c54183885a00840ba81831a5e425c0778055010612bc203929f20f2203c4088831273620148f282b903d61fbc0148ec883d703340f5943f205237ecb3a41eb9ab259d4761418382ea03bc02a842d004204f42038183006a038cac090792022203c0ebc02f26a9060e17283391d5505d60ba813d085a00846b7955b01123dba0bac42d004205d409e81d71b7202240c141d782ea04f4044818303174a7c17241839ede35a476e4175895e10b40ba818b008d05d609e817500aa020c066808920f2426c45a954b1b723dbc6d68f8d2cea3e1a0bac13d011205d40c18f6f270e3d8a0c1c4af03061be495684dc830702cc94f826082eb02240adce69253e39c209ec42d027a00820a0d37b214a506c5f083d904f205040e688f7108104f60ba824b011212bc26b840703ae01440168183000e07ac95088911136225444e880b11724fecac2945f00ee4fb43b0813d02b609dc2f68c131dde068c0f841eb89ae001c0c78edc830712bc01681f500a2101c96990d7033a03640f592a10a26224444d8c45113a202c0c193fb2b0a517c03b85ed0ec204f40ad827703e2304c15a94b91de107c6950889710c6208444890990a2615ec07791e324ae47942d1811d298e1e1439e893083d7092c0c78089056a52e476f41d782ea022425784d71ade001c0eb8f4505de3bbc0188513012a5a8c99a8fcf03e23f220ebc57b03ae00c4950851301de068c44888972132208443181b90592479408e94b70b45075e04495511ce105d60eb817500da104c26b81eb2542226c40582e5000e3ea4a1f8eee83d701b4209808905ca3d120bac4af080e05d4950851301de495c44887f7213259e20bac1f50112135c11380071dba3d8c15a81eb02ea060a113c06d08260b920ebc1d709ae21f400341d7811212bc113823b050e038c0eb85ab1ddd075e0c080e30bee02246dc8edd03ae478a11dc23b26b6038c2fb80891b7211ec58d85ed1f1d08ee0448274844f089c11d8e5b1b723cb211dc08904763b3ca10954a8477022411d80e30bc22cf42d58edc847739342f0823a844f022411382fd26b63d0a17ec22701120bf4071818111c612ac7c3823b23c6177c0ebc1bd03ad0bf673795d504750bbe9508f44831f00b4609907929661074408909b0e7e201445088b5031e50f2172c42d0042022443e81e383ea12bc0f182e5050e0ad408786fb0666200c44992a11dc10b9672a8ed51e0600bc14b832b2a250ad601686f92a260a5c09d42879c9a394c0178513266a1bec73041e3895607d40f182870e120986257946b09ba1bcc1a08260850f01542038e691d2e00bc83c82170482203c84d86930fde22d475680ef2a9639ec10e8ea883c7101c13a802d050e4604349880f283a078c0c14287850e4fb42f695151ece0a3660992a084eb41e413a880f267e399a13ac241006601542039079042e203c408909b0d2a1a5c44987ef114222d4950841b06362f84aa58d352ca508de0ba93ec81235784b53819d058a02420bac02d18260a32052d09d21710226257842d004206d40528dfd1b7a05cc071837909560b14044844b089a56dc8da80991e2a012414782d7048e20d2044c42d004202946de84ab0922122c0718dfd019a09d40da803d011238440ba82ef1e2905d619082e4811310b401080a51b7a12ac248848b01c605cc0668275036a00f425784d7000e05d46bf82b51e5a03f426d88b5113a022437994590036012402d805d025e10e4286852515a20bf49128f0881fb35fc06685df047a08dc1f080fc8113135c0038d7f019a022215acdbd0956135c0038d7f0922122c07181731bfa01b4066803d020a12bc2f0954b116a2274991898108f60224154867b00922abc3798295163e10e409e830d15a10226071898108f601240b680890c7a44c20bac173019a0c8445a944527da1bcc2ef9441026e08f41f180fd88f605b2052c2750d7a10b401081b503ea00f40ba8055056a0cf405290dd0152122c24880fd050e51149f686f30bbe4934400889128be) (q (ReplayFast.packedGroup 6 0x640b395d506d23acc735857516d64a146a48ea50c221e6436e416786d20b3c255801916d64a14308821f02ce0a5c1b5870d207a3c3c37d804b04c1087e16784ab1a921e7c942861b0c4e1bf4066869909aa08bc43e944128464ad42c485fd0cba197c10f436f82b2012c932436ba06e114ca8a8f1c86d312ac9688367899a1a6437e864f28450d9601e84ab22f236ec056433f80d208ea144c6fd06ce0cfc25592d1099a1a64914864f06ca0a2411d436789564b4419f806506cb13343278acd08921e446084341a1a6176c0d580ea867f1bf4266869909564b442c19430837f17bc0df433d8a4a16da19cc1cb0bc236c20ebc4fd03ad0cce5f380ce85734cac02341d7a656075a13cc847108a20c484d942683af09e400c8e190672006401a84ab254640d4829857519120b3c7ba82b903ad09e613c80cd067109e600c8333006a12ac6dc80470dfa0b3cb368d491e4617f41da86fb04f10cce0668333067312ac37e869909a25104090857f059e0bf2199c035095636e402386fd00320b3c153966d1a9217f42f781ed076a0ccc6218c1d060630e219bd09b05ae513a199c1c103923ee2195caf301290ca62f781c1100d0c9e0d29216864348cc46c82288637144c36c430d8bc215d48f494cc82cf12c425a8f1c8087010c19881b702ce50e200ccc8900310bf6062914725090bbe015804e82a707240a942e589760fec3f842d38c224a7215bcda31b3e1cb215ac1dd1221013e14b892b213a0b4c40840198032013c15a82b729720b94017805509760084203892b213a204494f8ea7052e0b4e0d38072856f1bf434c8d710956224c15b9232856b52e40108f5f1cda0ad49c38f6a856b113ca8a4257889e095a027c019006a013c0c58021006a0a9c15c92a300aa12ec15a8fad2cd63f8a15cc19d2cd90ad601084ab0572571415a42b989561a6426881210ae60ad616781d78a261bf49ea92850f32184436c404f806a00841538f41009e062c7a8404f804206840e08e0d102646ac7c2803787f617c41054019804252e401b804f05de00641698021080e0b94017929f1d4e3eb402880ef052e075c401807302b221f47f1401985de008400c8f050572396200cc87d00420bf415c86fd0d321354a2084ab045e144c6a68e7f1d1a03bc9928ebb00320ad217ec0211fae4d1474d42ef8dfa1a640108e6d05de4a7c7b542ef80423d7c14b80510956113c10c82b78c220aca027c03700424a8c02782b709fa3c4215bc0350316144c25586fd0d3213f46b98d751df23bac07793251e4a13440628121056b15fc15a404f89fa3b6201bd4b900420a9c15b804f02163c1472c802f253e3c44289844f006d013e010804f1df239649a282d3a53e3c42027c4ab043a1bf434c8021080e135411794410ae616142c382d305ca4a7c7538e05207e014414b9147182a1ad43cc82c51fc6090401781a502b217940398803234e21442cf804f03ad0b96010929f20190b4e01082d31d1a0ae47eb42d3895600849a28d4d05690ae6227888a856f1bf434c80211b46367c76c84d5095604842c28587056b451c159c2cf0d690a9e01a8124850f4b4c6dd90d6850b062c075958084f30fec2f88ce684eb1c8c169426185ae0b1c41a402781f6009a12bd24d106508eea2d86ea846f1884090421f8a06141c2b34219805a4e0c20e421582ee49e20fdc331036e50ea0f8c5170849034696580d083c71edc378418f8bc24d7a0adc01528dd051634e828482831a4cafe413d8af20aca078c0f1081104ee0a28f3a821f11149bd40fda46e1baa04bd41d2b5d025637d958e811347bc47d40838b56062c10f8ac0806f50dc20d4021885a008401b9551085a008404b803701060224228844d042a05d47554089810607d404b8037049604f408581ab25a63c5472e82a70275020e04b8037007e020c228844d03163aaa041c037027a06ac96981f5012e022404a818900aa020c0a08328812b3dbc7388095021d025e01b91a3089603f201bc42d012e0084226844b02b600dc0c7803501c616ac89b8f14831f00dc0ad842d012e008422684511d5621f410a403782b610b404b8021031e038c22685ab048e00da0c7c0cd00aa11342288089080e3a5c7558e691a8a12ac16781b922f641e416b82c7048205ac4078ead10be075c9428d49057603bc313861b0f3e0e2c73d872d0b0a066201bd49f058a038c991828f006d060e2ba85e129fe53320adc42d004234bc04b844b120210b4010845102b635a43148e5c82b7025c2258901085a00842268451011202cc066815b030618a40f880ef1d05060e0d580b3095201043148d5903e24c3469480ed072a066207ed55b012f060c04b813d011210b4010810b0356063c01a926f01c63c5476e92a1112a22e40c080fd27d9063e09e842d0042042c0c1809701120b9478a832726823b720c1c097085a008409e8d8f0216060c94f8e5c830704f404b842d0042060c085929f00560a5c15395128307042c94f8f08812f10b404b8020828b3d947b1821d1ec1050695088912d46050204bc18303c6063c0fa813d03124a7c02a8083205e025c0a288012a96050684d889d0281063e0f1818303ea02cc044818f056e40bc7c681fb2099078e0c1813d03c6363c02a929f01063b220f1c18300aa04f4044818f01063b247c6904d242a4a84245848f2d46) (ReplayFast.packedGroup 6 0xea416591a7106221441d78267004e0eb43058543280d0ebe25883af116a432484d96a51f9d0ebe0e485e1096215d4a66954b1c4e40bc0198fcf034255aca5a827904161054005830304b50eb601a9691004d0ea615881f9200a137c16f96128597072425882ca867341cc836800707523cd42f08ecb005a114c19c8c13290a106c7e892a102aa14341338f8e875341b4b59822c87470c14a8a43a1889612b2165c2d7055b203c05d428982f6460a080c10120da08b60109060820341cc83682890202038ca9f84a9124a01042f0932b2a7a1434258822d0df207e41d082ca85131164a2989010c5a12a483682891aae0ab21d0c1a5242e3cca156d07320da1164480862d0952514c14482ad2d06143480383a11f1d0ab66b48d571d96533445a909b1e6a4a2483b422daa7a477422d842d00da104c998822d19fe11544538921055a157433a9462874306941864311a8fa0c448ed411182b20442080c4a902010d86569824901010ab668c86bb0ee64fac68a836121ee3322144c51704fe116432784cd0b9608ac69185431aa20ab41a191d3029a076a116c05f0a7e155c22386611835063e01a83c88203473c936953c809f00640278101031e40fc8338ff70dee0fec7fb82650bfa339c64482cf1efe069460081b3076a571435986110641063e1168101009e00642fe82890dea17cc1fd8ce70842063a144c4ab20921bec64482cf05125a9c1538f2f154e3f2a116c101009e006480084b3009e04041328fe5095632241678f53045a0a9c5f68b35033a15ec626439f805a114cad242f5834208a498e92a685133b148be8f88845b013c2fe8265020200648008ff71fca3a3c37a804708a6118c67f4101845a0a2402785fd00320bd408087a70bd60e7c1fd83a0873f17f437b81018bd60fec2ba80191c6e12ac64482cf1f060694af3832111a6184484c86b30d6a4d243d08fc5036604041cf8be285eb17ac82186f707f61e9c1d04289845a013c7f1840500323fec2ba811a845b013c00c86fb045a0bd43d385fd05110bd61d1822d07f612ac37d85e7009e00642fe8a7d1666339c64482cf01ae0d2464583a9299622dc8d383ad12162c8421082f4875b301462181c32bce3d1a1d4c4b10bce3dc42ba8095034a1c1a1d1c22d07f61bec2f3804f0bfa00645998ce701d60d241538c611886070c0e48ef0873b5a7c3dd8791024108b611687a7009e1bec2f380190bfa0e721c6c8bd116a2394457838c873b12ac68e82cf158d08b602786fb0bce00647f4822d003217f425884df166622dc06b88931d26114c950839799123d5a116c6fb0962179c00c85fd166615d4075803509563224167966d045a3d5a144c5e71a3a0e843e092991bea1eec89683f707de33543bc82891886070c0fe916300422e2444485510aba232c688890f1a19084626780650f4e12c42f388b504221b3445782d10c7a476ca158448867b15d4202811b8dee12f408d4211899e019437a85e7097a1e9c45e88b50d9a2394457863d243e1124243833c831f0b64655404f90fa063c0278d6f2042006483386f70b56038c0948eba809f013c37b87a7003235bc2f18210809f063c00c90431ade013c81242ff852e1fc2027c03300323ca425f84050b5632240718f831d7e012c02742f785b20bce349839726d1063e0c78d6f00320bcc17b839d1e0d0bde00c8d6f031e0bcc37a82df05ee038c1768b0085ef12cc04a88b7116a217c84d928926d23a72179d04920563cbc37d85ed096a008426f905d11725acc4028ec508a650fa119d4832511063e0c787a70dea179c6b78019042312ac2d582cf04222b1c68e8c9104660bdc6794211895616ac1678c8903722b1c68e8c91196608cc86a8cf305e60bfc632418f9ade006437d818f1e2e006401094cd1e4222dcb5988931cbe114c95081c799123b7a0c7c6fb07460ea425885e709be22dc44991a7080a16ac64480e3038e39cc95f9233012e063c308821087531bec25894cd116a426c2d580e3125a3ab21d1d013080a533404b88b70d1a224c25582cf19121ad4afc8f64874334746fa8ce6873b5824562439b880a0dda1ccc4050729071e2f384530096071a1cbc9050da10e56349809685eb32ac17a8c5e872314dc220438195be0e441e9838087232c4417c8b0083b71254a1140838356020a0b2c1db02c904ce09995ca81f31da407c438d897a31721c3c61b16590e0e01883a8834f00bc0d3435b880a495a1abc5810d1108161ad835705d208121c0c2fb15e90066a5c801884271bf434c821286ff146495c406f82d201bc62b437d895652221bcc0471fd90dd6911931e82b7056ca1d4371a98217f2132c26506e10da668c83691a350dce2bf86ac86e35734b318ffc86d74bac9bc835e86d31f1468e428b8516452c37642899af60a2468f87e719d50a263f087df0fb233a2061cb1701862c54589421f8a4204c20ebcced258e347c3e58ce882cf14e42ee416199e2142c67781610fb233da00cc16700320a2470c84ab19120b3c7ba92851a922dac10f90590c221e6481a90530bc61b820b3c0cd0956075c00c816719120b3c1b48e991eba00a4942821f16d6184480c870b20150da616780cd09564b4410f836685fb06941904167819a0b3c10f8166845f1e84396421f89561a6426881210afe1bf4a2082fc82cf0b3c64484ab03ae))) (q (ReplayFast.packedGroup 6 0x3662298f0b051a3d9205ec0d9099e576c02b82c5005a114c06684d70032083464484ab10fa0b1c05e92d3121606741ea86110e1a10748b595a507a622442ef85ef231614e41b9909902ca17521eac4d70032114c1ec847f0962462c23e940307a645f43cc85df0a720f54ad9942887b300b422984d700324cd42898f571e8e17bc148420d81b221f41ec40d988a651c445e88e50df212cc45a88b7005a4cd42678057080a144c64484ab01b2242c3498d4b26424e6c31e820d1e85036622986f9005a12cc99a851328e222f447288b5099e10141638d4b264218f41068f60817b3f740608f6480af015c1f7845309ae006405e80eb294e32240d983f518264a847ab93fd1e8d02f622984d7003232241428d6f002603641f88c13017a4a8414b8f6487e3114c76f8513289a4a4c02e40d98df6114c26b801901b20fc21fac4d7003208d40608ede87e31bec26b80191e6d036660992a11f21015e06c83ef00ca135c00c83f1096232248c5917d00ad0fc601683ef01b20f64032845309ae006499a8513059e32247ab85ef2526118c63f43d98df6114c26b8019191240240608f9081b30fbc03284cf08a6135c00c80d8875f354c9cd40d99a72528408580c901b211248468525037a0f6445d83ae87df00b4229840509661be4a38839f266a22dc45e88e510be4da439f869307de13ec43f43ef90be0b645a1828087271bec831436b8df63cda140c2810a6a21fc36886cf0f0217fc45442818eba1d7c3694069a93201a4009801b0996348c14081b1072656441b543ed9ca22cd48bb8e8e87d75a74921401d803a2a9a1f4c44b29363ada1e3c049078d032606c80c887c711243328442815300f40d783f90152123c06a43e1859a09a20cbc4cb032e12021eec0f30a610f667e591e31f110f5659a91e31ead0f4e80080c11f110a66010804701823dea148c40528ea22dc8d3857b27164e6a127d293009200f4aae413988a6401406093fd274e3e349d78fce824f4a4c0234025809600b4229840509ba569405e8025116e22d414c8291049e224c84d87ef2412517409c812687a314340aa9530824f049ca9c43cf80423ad2084c0410952133422b81dd1202348c084435986b25812196c4b306590f360a98aea87971bcc37a8100826b04d437a821087934d5c14243c78a4a426c45780b90b6e0b44abc43c589ae1bcc37d8100877f008475b43b9916e2b1475c41098c4a18e408443b39cba3a445538e828757178476141f1a99a22d484d82e323724c820eec45703e105be22c84cb293a14e42fb8d2300d20eac0ee816f06d50ebe25885e12b2d0eae26585f7293a14e4481801322e254aa1d4c28f22e505b6265816c871b55ac98e92e886a7115ca2989010952541406291b085570064712967520b50a9679080191e3d08d677e80191dfd07fe17186930b0646740cc81bd071645d43da41e3899e019429d85390665074e25980b5299a011c9a68fe4832f118c69141818042135c00c9567207105ce0d18bf482db4a4c29c8583003617749a3819a8263013c82840ff832e06541c980ff054904be07780310af60684190923303b207fc69340e38cce19c48c7848b23b90266098805b08e2038c48086712459017625883ae80b74714b5980e3006a560409880a301c600d4ac0955100b601740108f1e80bb016c09886f3096a008404c805d09ba22dc44992a11ef1017609880e3006a0214225805d037251dc2458491159205b41fe835303024c8c11a866722964c5a04cc021096a038c01a86f302e606d4a2c801b025e143404c8ad12035026601a80e3036a02a4162817328b2012425a86f308960264147884a830b132cb0394e8829f179c0e9405d8e0a04c202dd1c51b72410409880850e0a038c99186670ce201744c0805b01c64c8c15582a3030211eca08925f006a43740da812d259a04bc245849101520eac97e85191592183c0a7872d03c606121afc7a705ed0746389871f0a461632098cdb91a5e04c40e896b3004240e20e8c0e303a204c41df80070df600d4b59818106be3c7c14a84af089a00cc2f684d9116e224c950841b1dba14344c081b52af50d7eb5986fb01c612d401089812646406c024828f04c108f616f838c83a70e3426f4131a08204c402ecf8101c600d40dc8e331c5e06044c0847b0036017402d816d06be074c11e82351f86177c0b0c1bd100d04c61df80e3006a06d40b98e331c5e04c44c0847b0036017402d816d025e0d7c1d492fd0aaa0fbc0b04131806a038c0da80a903020ee41d98131025a0ea42a9925e878709343a793e8877f0efcb5980350042062c83043c18092430a1afc3ff07fa0d7a1dfc035031641b2152c2a5256d0cd61548dc4843f0cd410f43af896a58921d6d1d7214d0ea60bb81b7047902f601680bc815717a405540b782a602da19cc2a9183508b61a8834f00d6086a080c101045a413a165d32b209908b6003907320da12c42f08339045a2cbc1658e5d1dfa114ca3a917d11723b7440281df00423c7c784951108c6012458e93510df23cca165c0210bc2401c0e48db11d6a0b2c0558ec88597118cb40422d800e3cd41d4833920e641b4116805f2656496c16543a9800e3cd419c907320da08b499583a90597401c2f082cb234e579c7c680ab8156389a1d4d32b08ca017c01a85e1096205ecaf1828f0546) (q (ReplayFast.packedGroup 6 0x6e411c4139804a0234064816508b2240406684d705da580409c816f2a0a03ac32d8661247a434c1d88380827312d4496909b116a04e409481be82cb11644808611019a35fc784802b052e0b1c9cf884f10aa433c45e93691e660d4c1e294cd1e59043616c8234811b0194012888f0192009404683c5019a135c6b484a9099e11644808d8928fa514c30e865d0cb603e408082030a7e09941ce8368819310ac012408daa9a009600e80c9004a015c78a84b5125a426c45a808d078a546a046c025003a032402b808d03024132046c025003a032402b8f15096a24b484d88b5102a239437c8d4b0c7a51c4225950480af00fc26b8284804b0074012934d03fe015c1e2810d1c4d0096064801d09ae00649698175033a02340b28fe9004a532482485e9299a060c45a8799115e05d47f482cd095652a40c885250b72094a0b2c0c9003a12cc046880d003a05d40e9402589ae0064059801d0049032600e80c902ca404478a82d7058e0a5c02582470a09059600e820d1e06135c00c90130df21a4c1aa863d02ca118ca82420d803a2da414b802b09ae00645b284ab1e2e12d4025945d058e0904130880f0de6214442f825b24ba184434682b2819300740649011269a0f1409481fe8193007426b8019269a5324a30863d0192023410690131a96239445e81d2841b118ca3084d70032032414b84d70032532409490491fd20b1c2f494cd117a22d443588af06160b44188408d89ae006404641ffaaca41320dfd4cd2051059604694c91e06403c80990150bce08ca086c0a309ae043209cd4cd20e1043682382110201015e26b80a3208e179c0804025a69a3c5a00ec01d004a04e41d5810d003a04e41e280251d86533445a8405012e1a342ba80211d6a015c76484b5022904e6012801d00423ad402b95671d910456266864f26a2118c1e39258821b007426b80071cba009600e802508a6045402584b500ae0594229804b096a472401684531826107430880210de604e40df82fb287a201445c946d2ace04320dfc04b096a008405c88112136201445a943d28da0a3c96a810c804b045402584b5003a114c0128165878a4722012c115003a015c0fa8c13296600b4229841d0e7e12d4010840502ca387c71185130a1e3de49db8fbb2426137401283af116d059626b8e2f182652ccab38e450902144c7c64115803a015c26b80071e6600841528165078a04520b2c4d7000e059208ac4cd09ae001c0168453080a118c3279351215249646918391009206fc27095b522d622d445c850f0a2218444028077051e4b5434380850a921dd467e91d1022a37843079650837f17842f68f3082cb0084b0a82a48183080455540838e0a040202bc01d00ae1be42028083072a3b0a041c057003a135c00380211d6a397437c84b30106030422594992976012474890cb21850306041801d09ae001c02b8e5d28e222dc45a889321364a8497293af1ce1020e02b801d09ae001c0108eb51cba0b7c37c84b3080a3a0c2bd80830896541431e914481071be402b801d09ae001c1d980211d6a35646aa9471116e224c95084811ce1015e00e84d700ae2cbc02b845328e222e440288b5115e22dc37c82d509ae001c77e80211e3e12cc1cf8453005a4cd439f8893080a4acc2f7850f1dba020c777824f0151020e6be8d791e3e20c49cd81a10d1e1a4446e88c901063cb498383dd0b71020e2d385390a5a118c58c405788a600b425986f9266a51c445b84d705aa001c28684050a263b740bb826706323bba00ec4d70032015c00e83bf0042135c00c8057003a575c20280831cae12ac0608e7d024a06cc48580151d3209040ff83771d65030602b8021003a322473582cf0956135c00c95d70af6068c11083b881070074010805709ae0064aeb84ab059e322443e8e6b008e07ac0418e7d12160b7474c4083834a15ec1108c4d116e59f200ec1650366529c26b80c101d6015c00e84d70032030472f8c89257e12ac0b2890b1d42049400982cf29760b1c16b82ed2baa31b42318c6f010614fc3624165803a015c26b80191d0a007402b84d70032322473980ef0182397c95f81a322ba3b1419481651d25030626b801900ae007425581bf05423a8474281b3058e21f47498c891ce60b3c95f85ef018206945d58bad08964ed20dfc01d00ae135c00c8c891ce603bc43e8e93085a4afc060932507d23b1206cc2d907120bcc2d992f4803b322406c8057080a135c106828d037e03ac71394a7116e22d40ce81b3234e57641f6822900390a3637c84d7050a00fc00c82ed07320b3c2598057080a3a7416c8389058e15ccaec95d5010631ba106cc8901b212ac02b887d037e389c45b88b5234e217cb4e8e8f1cde4da40d282291d3a242caec40d989ae03641e44165a6ae062a06cd49b08961be42599471099602f603285391a9e112200ece6f1c9a0074731405780ae02f422984d70032322414c8c89059e12ac25986f9073e18440b2890b01b1059622986f91912011c01080c102523d7206cc0470042114c0f580c11e7e068414840bd80ae0084016845310fa02f425986f905aa4cd464485131dad02f602b802108a6135c00c8f2118264a847bd82872a2a407202bc4d700ae02f40b28285007e322426b8019058e03620b2c4b30df2114c016933505aa02f426b851319120a1401f81291da5) (ReplayFast.packedGroup 6 0x4404a80ab0bde12d426b80790032003c05e84df116e469c55380f92bce32241538f4681f32a9c007803509ae01e400c81251f9502f626b8079003200040078aa7006a04947d940ab812a004401084d700f200640079365006a2a9c0928fbc812b025425a829b0bde004204ac01100f2003c01a80ab012a4d9455381251f4d025600780350022008403c8aa7024a3e8a029c4d700f2006400086f91fd1004626b80790032000402986f3017a004402790090df2014e03c800f002202f401a805305ae36d40928b3480a703e420284b509ae01e400c8fd920020b7c17982c707124bd40b582230af615e41ed8053012a49cc0e640f989ae12d403c801900023fa4071c1f11fc90246372923280f3003c26b8091000e02640108405000201e477e8f1f08ce4cac18a84b30df21a4c05a8097117a3cb4472818480f3003c03c80390496024420284b501f20aa408983c50512045419c932b02aa038c2f780b50a26069445b88bf234e01ec42685a500061424107813d06c504561e280910042416c7bc80b523ce579a089c00f0042044c164800f055212d40488021019a4d941448e251ef22a9c05a8fbb116e22d42c181b31126426c91982d70c2202ec0de80fe82271becb1940f9896a003c26b8099008e11949b28fff2656401416f811281c7003c07c80ab1f1903660dd8035277603ec2c183e703c205e4a17407981b2135c0008079052a003c26b8091000e008478f800126ca0f1479694cb116e217c99593690629020e289832680f3045406c84b5001e4d941e280792656020c26f88b7116a217c84d91cb26d241c203cc00f00f2038ca65411581b212d4010901b05ae0b1c195906081b3135c0078099008e02440038efd1fb64cac0fc900500be12d41588405024e03647ff4113a00e043600786f5029d0246000800f09ae02647f3802120724d940c790471e2a02ac165401f803e532a041c00f2656135c2f9808280bb144c0974011817a003c9b280468003003c000932b021a17bc02e84d700020064008800f00420f1482d84a90122532a02ec02100b90046010800109ae003c04c8011003201749b2805903d2389406b811280bb045400086bd09ae0174152411580ba135c0008019001e02640238021096a0044238968324aa3de428681a5242e0aaa086c4d7001e026415c800081f34d947c34079a6ca40a202ec00f26560006010800100ba003c01d8079027e003c25480d72762406a03cc0010496003c02c803b08e6063406b91d509ea2404a2980930aba155c0b882a306c1000600792a30002017405e804680030174010905f004217bc02e800f09663c7c37c8e2701560b7c86488b7117a22d482d8fbb00f621ac84d92e5218606f40248001000a4eec7bc81a508e24954286811902aa07f48c8828f061d0176007807925460172046c2df0219017605e805d001e116c26b8fff200a1784492808d0df2389c080823d1df901e600792a300ba003c03c9071078a2494a658f3301c722d40e4833680f3003c492805d01c60bb403c40e389ae0f2a03cc05d017a0cb42f7800f08b6135c26f88b728a602348d3850d2ad617f46558079092a038c0ce81a50bb603e406a81ed0c12310a07cc2df1db9038e1868c0103663f2203cc45b28a6240402f918f0886198403c40bd801e135c04c408d801e116ca29890100be038c32d91910a8a501a03cc545232101769b2800e80af00a440e8078803b0234637400f801e015c1e7802100ae003c00e929f1d49015e00e8021001e015c81c805d2ab6008482f80cd09ae406c0158297017a112c48094530556184428685a7096217841e284df061a22dc0ce88510bb60b149cf40bd8042406c14b905f09ae02f41528d69008e07ac16380f9078a1a0c8cd40f98042033426b80c98b4e0aaa05ec2970056008406684d729ca0aac2d383c480bb0074010800f00ae40e4aad8021001e015c37c81292035015e00e8021001e135c00c8057253e40ea02bc057007e135c00e800f050a4b4c0ce86f9096600840ba8047016a22fc426929f19123da45c1903c80af003c00e929f0df20084094900a804b160c090400f803a015c0128eab095209fc02b8025001e397400e80bd078a3b0ca6680cd1d56356425a805d1d920eac2ba88b5029a045205ec057004a0174764801d1d563564066835280bb015c012800f1cba12d437c805d03e23b0a02ec00f004a015c72e8e9f099602f202bc00f00ae10ac00784d700320094064805d003a39547568ea90df207c2064c42b0996135c00c801d1caa3ab474b80bd8df212d4163842302d6088c31e804924e251c2007c00f004a007475584a904fe003c0128e9f003a00940078eab08b242446c48d171d91003e215801d004a02f475484d700323ab437c84b301924b4c0ba819d1d1253341868183026a0b6434988b7117a1cec04b883110be2394007800d02820b0c98387af190d032600e80bd1d52135c00c8ead0df212cc74b936908461fd431e88bd0742362205ec01d29423a2426b80191d5a1be425984cf017a02d2046cc4718f9009601284a904fe009402084a90192023406684591202514c30e862d0a1a059425a804b03ba04e426685cb0456348c2a185450a7e03e40a691d3040615cc0af879105a2452c17480b907be203c8d38181247a34fc061819d2b1a401a0c0c4d701d6))))) (q (q (q (ReplayFast.packedGroup 6 0x12fc127828504460e4c11a846324b214942ba85e301e3144c202804b125a0bbc4078811234e224c43f859b246603c45c9439381fe083c11984bf0725019e22e949900ce541432a84d11a4614e42fa954f018a021436d86d70bae461c17091610e5a061c2b487490add0e5625d8393889e0e1e950893511210d8625f802d080a012c227836110022244a1e841d051e1844adc86850d1618f43258775292a227c452887f102e1a34ab180b70242362c95a43838c7a2af21c0c44f06c220ca1b9d1d10c5e1a020b0c1cb23c503fe07f8eab01fe05841b8823c82c303fc76181611d6a015411e8e710a265ab410b8e9081fb11d407e4371894a0ba63808b44842f039c10b410f81de067c0e0810e842f1c049a940ff81fe2e5c0f840fd8bea131c394848f092203f207fcb9701fd03f602a84bb213622749bd90a5037a0b4407e40ff82c202641078235042203fc11c81a5042e41e4243880f234e08a42f8822281ff069411a80550a264cec11984bb2cd604d42c19079034a38bc134880f1026224c8d592330c22088c01b81bd059206cc07f42b9839257ca04fc45d0456129426687010c9e4964ab393890a923544b4582e9013e1ba214fc29f057105861b9932b1d56133422e84a506ea3a447388ecb0be20dc476185390bea1ca4a8286d70db604ac2eb81611d050dd625285fb01ce528a1b9d32b04790dc69b5924286d7545402f42138032131c1094193a56a0c7c0c94315836a00b416495f71136202c970831528790da6250939486c312ec203887b0d1a4932198c09903f906de380938909220d4a0adc02d036e0cc4586815b0a1a05549414353898e0cfe327833f2591090e121812086733ad410b8e9e866f4bc49bd432d901e430a14ed181053a4b9214fc1c1053d00962628024828716142c386232779009e0a1802686574e6c40793a4865302640fc4327a6d2025218bd36901190406379913902010c560aa83a881ab06bc06a40b7897e02da17ac57b05e905b6ab3816c83b712740ed42b7856e4f52189c70f00310c465f2801884e709cc00c421d856e0872186d0a300310c2e37f801885f70e1c6854237894e08da179c51307050b7610187a28287050c03542d5a28e342a165d28900f90ae60a981fe856f128c00c42b3898e0062155c2ed15950a96015804b052e4aea14fc1c9024d0a760e0810c85373a1c7ec8fdf00964f8a000c0012b890a6600082b6852b00041894291800210a2146c0012b8d0a260008d4c850b0004718427f800241aa135c0011b8109a60008e3284cf000470d42618002386212dc0011ff5094e0008e38849f00047164247800237c2122c0011bb908f60008ebc84730004811423580024152119c00120c9088e000906c842300047fc420f80023e02106c00120d107fe0008ff683fb000475d41f980023a9a0f8c001208107ae000903483d3000481f41e1800241120ebc0011fc5074e0008f10839b00047b541c78002381a0dfc0011b4106460008f7e831b00047c14185800239b20c1c0011f0906060008da282f300047a8416b800236720b4c00120850596000906682bf000475f414f800241ba0a6c0011ff905060008fac827f00047a0413980023baa09ac0011f8504ce0008fc4826300047d2412f800236fa093c0011f8104560008fc68227000473f410d80023eda07cc00120ad038e0008f74819b000475840bd8002405a05ac0011c3902ae0008ec0812f0004746409580024032046c0012041020e000902680fb000474d407980023f5a037c0011ebd017e000902480b7000476c405380023ca2023c0011df100e60008f2480430004782401f80023c6a00ec0011cb100460008f26801f3cac000c00f003a007c00884d700f200640e3801f0022135c03c8019001e00e401082a526ca3cbc0008f17034a144c1b5830c8073007c00884d70002003c01c805b0469007e37c806f00be007c0078079054e3224023818f00be17bc029806e80bf017c037c00f008e4d940c784d700f20264259801100023c4c77d84050bde389c45b8693054e0c5a02fc04709ae003c04c818f08f612cc0088f01011a0432029c4b30022000476a8ee70b823c62023c00f00f200d409f8079004200440238c891dad011e25984d7001e01e404c80470df202d445b91a703d6000400880211e1e00d42de81251dd100e6007801d89fa01e2008c053001e004401c80b300f2033426b8019013218ac154847b05da2ce496982cd053e47c413592b704d247041228171077601f4a5495b32b520a7434e805f0d0e19649b283e30266152c037801c80a7135c03c80190166003c00882ed055218ac0298039019a0b7c23d8b3925a60b3414f826b256e09a48f88245238205c41dd807d2b660a7434e805f0d0e19649b283710bde31bc0b48c9a80bf1dd42ae855106e9014e00780110072135c03c80190132011c02f936525a60b3402984050c564704154826902e257342fe807d077652a414e95a90de61a34b4f93f7012e075c801405389ae003c04c804726ca12d4000805301c5004605580950de6004426b80790032000405e80f9009e044c0418c891f21020e25a80828227135c03c8019015603e404a86f30002013c83a40f981560254010807909ae00640079365072502f605580950de6008403c84d700320004007903b26ca04c2055c6f9012b) (q (ReplayFast.packedGroup 6 0x8e01983710066008c7f38067007a06ec5df82c5094a524463d90471d56404425f804b052e2d543f8403383e2008e01182d300460dc4019802d00da019c05b823904220a5cab38305046a12ec93481bd03824eec09a40b7806601b459781df00cd00ce1b89567006604d411a8211014b07042bd81a1097609e401b82228067019c0d780b3272608f4134817b08f60362013c04b089e2b9c9bd402380ce322401180a500da019c059802701e2129463d809f1ffe012c05b8811100a3f6c85c8ff0804f019c0dd803d00da02cc054803301e22b0c263870105922b241a98026814b008c033804b00da02cc06a80f1094a31ec04f9029014a416a078c067016603ac07880a9053d035603381bb007a01b405981c92ac6204c8d580f1094a1c0423a8bbf18f6081404f802701fa3eec1899060804f00f411681bb01f648c406a858503b61944325860b0e5a009c96640f181d602a40f680f081fb113c25d802d2412455c93488110c220a3c45083830d0903de2029234806706c49c9849d27720f9c0f9959d06ba054410f837f23a1008e0338c8900462e5c7488b9700663a0c76195d90382068425f82792be63b2a019cb9700ce00f405980a9035e2b0c16280d5093a15cc76185e5039212fc25284c7016631ec74f82d704824e5c407881310be238415d85bb07161e94380828b2a51008e11e8023053e08cc1088135097e15f40d082790572088a011c067016606bc9c98233042215d42f284bf049e0a1413481af02f600f407d812d064a089428c850d259a0624202810524f248c411c82910e5a00cc12082d705064e5c91f8235101e015401191a710a21fbc29585270b36097407b860081e317f41328ad480cf03c4169806681e3019c00c80fd026e03c40338699061600642639441094603fc6ca8f6d1e9a12fcab181c9102604848d588e10ae617942dd87a5059e1b9c18882b71ee618143a695f3256a022a07fc13701e2019c34c830b0032131ca2084a30242043c7f280ff06ce3f8207fc4bf1b9e012c2039097166a03fc1778fd2821f04dc07880670d32006425184c702420c2ca20836f021e0d9c81b410f9c1215cc02584070976043c7d780ff05de403a09bc067026e03c400c84a306161ca423b813b0bf23a2209dc067003203c4251830b026e1ca423b85f52a9e3a9402a84bb043a39ecb358e68826f03c40338019098e0c2c09b93671cd104de0338019098e0c2c1c080f100ce006409b813b08ee1174752413b826e03c40338019098e0c340728ea51d523a24757936b034a04ea09bc0f100ce0064263830b0d3212ec02a8143089611dc09b8ea91d121e9497381c90aea1794473414381e2019c00c830d01ca3aa47448eaf25ce069497782b88277211415c40f180ce0b4c033801901fa050c07880670032128c263830b0d32054c7a9812102763d0c0e0816106ce3dda0b0c02d0976113c8ab92690c220a5c1be8f6082771a6400c84a3098e04846d2804b0616510435e81890b0a161c07f813b052e0d9c16a8f8b1eee0b141724153828603c403386990616006426380b3067e12fc016804b080a05841e68153101e204440991a71062224c40291ab039e095c6cb8f4f1b363cfca88960f03424e6c20e80f51726498212bc4bf005a054c93483cd10222284402880f11261af4a0d82772172561a0e7c44f1e9e3cfc7be81a12be5058625f802d0d320c2c00c84c72882128c0908161039e3d3c6cc940b052e03fc7ae41cf8d32006425184c7024215cc185847506c1058634c80190946131c09085870b0a012c1859441089e3d3c6cc8f7d29720b541fd8f5d058a0bfa0a1c067003203f412b80f100ce00640a18b35039e0b44225845d02c23fba168c1cf0d32006425184c7024209cc2ef8b0b06ce3fba12bc14301e2019c0e786990032128c2638121061651041b385850b0e375416782d4839f1a6400c84c70616095a0a1c06701e2073c22592b281e303c416880670286087400c84a3098e0c2c34c85f50e52553c22584771cd63994731924d0382211473a8313834200da168c143070e019c34c80190946131c09080f11cde0b441b38e6a85a339940e485e50aea1a6400c84a3098e048425f8d33061651049bd881311c216ec3d2831305a239d41fd94ef1cc60b3c2c282fa870f019c1858019098e4d9a169d631003103c6078814380ce006407ec4c706160e02078c0670032128c18580f1043a17d4394954f089611dc07e8e8b1cfa07048f140fd8032128c1858729089603f441940f180ce00640788143098e0c3434c84a301ca04840e783671d15073e34c80190946131c090857304e6177c17e8611039d050e225847708ba3acc9b08e8a81e3019c00c80f108ea09ca07fc2cd028503c603385df00321a6418584c7094604842b990811122234c289923305a6166a033c0f103e2131c7b780a301fe01b405984a507023f9c1b790470e52019c22590392c7a03f44004381894a039ca8e40f181e20dc41c340f1870e03fc0788f87042e15d423a8701098e3d54a998525094a49641b08f7881e303fc1c382170e02131c0789345070215d47ff40f188ea12948aa85df07263fc46ef8de31ffe496425f85750a4a03c21c9c475094a45542ef806d01660dbc17a905b1f92242c04f438781fe0e4c1079567046a12ec0368305070d0e4e07f820f0466) (ReplayFast.packedGroup 6 0x4e6c2bb80ad26d201b40988079017a31d49a2806e815b1a4c17184c1016602d417685a7085a14e4949846315f6004ca82852d015a18f446782c50daa1b3c49c82bf07ae1bdc3d8415b816602d4021816902b64d940759293002656020adc0b505ae010c05980f9214a2044402815b02be02d407c80550976096c644818d2cd60a9c099415b80da42e407590d700bd02ee2f8950280931a4c17184c1101e23fc05c91810176012406681bd099614e422492d902cd050e0e0939b055904ee0eb8b35080a4e6a097c85f00f60464076800b05860e2c0d98198821f0b8c34993372301010e09780b50276010c949827f0026062a021c043027614e4265810f080a17dc26082df2512203c40a88e50286010c9448811100a203c449810f005a012c09d841b07a201d20a1c44b2a0a18f496084870ae6591c36a4043827652ec021812f021e101405a85a702be050c2608319025e010c09d828902b6065c0c2415b901e02d4097804302be130409d85a72976050c087832f08960f04a4c413b808604bc08780b50276057c0668055065a057c16f885f04c6044c11e81ab03524b4c162930500f904ee202816f034e1304944880f0276113c07193b70632043209dc04b034e13049448811114204ec407889310be0b7c016840518ee259420e841b051e1844288850f036a056c9db81ab2b0605ac3ac92b70a6a0e2c16282be82b74a24407815b01c6098c09f415b805a25941479289101e224c20e861102b506d60378247276e14d49cd8130834f063407c844f06d602cc143827e82df05bc1ca80f882df012c2029289101e204444992a1089e05bc05e82a5052e069a0b7cd6f0609043e087816f08d209420b7c10f036a02d40b781cfa53e09fa0b7c4a9253e38bc0b7955b26e208d411c820f080e13040bb41b5821e02640d8d29f047906b625581f0821f043c097c47504a1043e0878329025e203c42f81f11ade0c9a0d4c1ab22f6560a0b3c4cb02cd06262ba940c8303348c0cd95e500360c8c329417780960bba011c0231fd105ce25084690e510586303927e82a70ae497792e682a30a741bc414382264d94093413b8ebe1d8421e8266826f0be4103412fa512043a096c0b504fe4a2416f823d02474e5c852823326ca08d2087c02302d1042625193d10e0618ac94740ff816a3b2207ed0710dee41ca06cc1a501b1035604a81eb052e0144b4b40cb82520252064cd6903e102d601180b5019217ec1b440c98046006471780b5019605bc11a80990191032e00c82330196006409a80b50046026423780d52d06083a06ac1730479032e01180b5019613440d681d50b06465cb3a40cb804602d400c80cb046609a47178235097e01042548d8f099a115c11581dd021208f4a2982390096147414b91d123a64ad432a80d48197008c05a80191b1e032611e9387018b556c11c40b58196008c07f80cb004603f40658023018a559c05a82612ce903160628023008211bc08740c5816603140fb8022818b032c0119365018a0a5406440c5818a008c238803b021f008cb418055097604b408781232cd604ba096c26b2cd60602087c0232cd2032a062c0cb004612a400c810f1c5e0312087c01904d103fe25082e881fb09146ed9674818b11c401d812b084a031431940cb8046032c91d846901fe03f40ce8041021e2cd40d1966d1ea9043e011819d0bb60b14a4889010082128426386291ffe043c25f804b024a242c7aa8fdb05ae24b41778241101e121415e40fd81fe008c07e929f1ffd03f601180cb247603f459a8469172e514c28b84a1098e04b494f8bf51ea904b609b8e9081fb02cc01180cb036611a4a298901272618a4263851d0a2e12846f280fc821f3a4469e8d3b025903fe01180cb247603fc087819d008206940d0966d1e89043e07f8023019648ec23484a1098e514c5cb8517021e04ec09b8f8709fe3f2209dce6f1d8e3a042f883fb038220bc935410f8046032c5cb84c7021d04de34c830b059e090c15b410f88d2043a07fc023019648ec07f8137034a01040928f86826f03fc0ce8023019648ec25084bf034a0104a4885db058a04dc025812512163e3c7b183fb05fd04de0928e70825b1a6411b40ff8046032c23480ff025a008c065846928a6147428b8901253e12842638e3d1c7e03f2096c023098e043ea29850d039249f499d88d311b6012c02a936b109a00dc75c40ff972e032a07ed1d11a520482078c1b32921032e0119303019603c400c821081e300640788019046503c61b7820e8197008c06584cd08ae348c9958097051207f40c280410952514c48081a503ba143428e927d23a6234c84c8d29051903660d0813e819700641088019041e08cc11a8223034a072401b92ef26f5019e40b80f6804f06f4013404381d20262019c297060d008e03380231012008c0198043016f00640f840438086019c0bb80cb0132006411e8239032e0e8a021c06702ee06d406585f70292010c8c1848f232a0ad413840338032008c0f88033080a019c04c8019046608f409a84bf0096249c91788110d1a201405b8239052e42e4a88823508961334115864f01ab006405982d7052220d4379823a816f006411e817703f60c5400d9351060900ce033803d02ee06a4192809900320854119823d04720a4425f8297005a090449690c104b1008e0118c8900cd))) (q (ReplayFast.packedGroup 6 0x1cc14b890b205503de05480c501e603d40258023016a00241b7953302a63e347bd8525033a130c22e8443002659b207ac0b5004641d41b78f9081e702d4079803d018a02d4011800907f632240dd9071177e12fc16280a9009602d400484a5191231ec17f902e81e7322483b40f1816a008c7b8836f2091031600485f5016a129406280b90a7258c482f40c5801202d406296311f9d03a616b8c9e818b008c06283fb0be209f2062c0090bea02d48318d2120ed02e626280250b060cec02185d2815302cc05a82ed01520024a48802329b60ec407280b505ae2bd41fd8da920ed02a605980b505da008c00484a51d9a17c41fd82d701fe53bc1678c891d0a0a8473981b31d42069402ac2c71751010e2c0878f0241008e004802301ce010c02a80a9017255dc76140b9897e0024073957726a61bcc7658abf1d3e0d7c07f40a98012008c073957701520b7c00480e7101217ec05a80b3037234fc1768abb15fa16542cb8af907862c0a054c04b00120dd40738809008602d405c80a9018a3e3482f840709760bba062c43f001102e60048809007e5aa4abe8f8d20be41c484b8fce815355dc81740458f4e178c6328aed09d6318a013c0412551008e0228027004601547488fdb00960a5c15888ad0dee401a022c023001258c4aa1802700aa0b7c2608693008a1bdc14d82f702521e9c7474045808a10147f540678dee04a2013c009004601549068067166a02a416692d30c5658c43818027033a1acc2ef879905be02e440792cf25123a3a05cc827166902a659a857b1fce008c2608055080a4b7474840a58dee1e9c6594067801212944854023816a008c7ab80a51fba00242528c7a804702d400480a51fba019c01184050a264014166862b2c621c0c0138d0b20021acc2ef868d097e15d43cc8488814b019c0118405016a0154749804b00124014b189001097e0bbc1cb4067816a0024aa1900480ab02d400494db01d2019c00480e927ce029402a8ff0814b2e7c0044067859e401202ac00901d254bc07280f11b522cd47ff90070af6047a022d00306ee3f7a013c4750211002e37b95ec80130294004800b0132009c02a80b919120154260823d008a1a4c944806703e1002e05980a50012009c05480eb035e03ec02a82df0982002c1198211024605ec3498817231203dc0f840a5804e02940048c89046502e604c80b304660cc41439289212a0c5a052c00b026a002c02a85a705be002405a80b3039602940f681bb05da2e2c0d08210814b002c04c80f280173224004c05505be002c052800902f22cd401393d703fd0026052805505be0024107813500864f5c1194009837202941678d6f0bb6010c0008008814b002c02a84c10166029404c80f3059e35bc0d480c5068206440e680b90d26219407b40f380aa130405a823d00861a4c94481010466205c09480f70472089c0f840c58132015426080b3059e35bc0d483410012120c2ba833102ee0232004c09900aa1304062880f0596430c0048388818b015442f831701730154260869326d20b2c0338094815b0b1c04a40a581360842005c055016607d4013800b013604b41078233101e06942ba85e5234e217c1149369018a07c204dc1b3054e03aca53400b804e07d402a82df098202d405980d900020a7c0f692e5101e204c8d3883110be238404d816b037e04fc0c894330bca0c24005800501ea03ccb3394d706da0fcc052882502c601b407582aa814b4b94408880f05be130487191010a621904349937f021e0c0413d409b804e07d414f800100aa456409a812706de579c146814101364da4098407f83664902034c143001200349334055816a0154099806900be009c0b284bf04fe322416781b3054e06342ed815f02d2012c20282ee80d302d401f80550266049413f4055816a09fc64480b5031a009c0b281cb00aa05a440385e3029d015605a81ce809305649968116804f010c05a804904fe0844171869300d208d402a80a5026a160c03f823d004e46040f8880f2d06514c107850d034a00a40ac812e80ff01540248069046a02d413f869305c6010c10885832302203c42f807f0472556c0f880ad29a6083a056c2a91126217c03d81a50a2600c4919812f0c22055419a91c1064a47c408e82c526c501fe125829124710156024805508f608f202ac04900d208d402a8407016a09fc34984c10086084423781f1004e0cac09a4069808601241089365047a02d413f84c105c6012c05c881323562054472853909961a4c71784632a0a18f436a87a500fe160c0b685d3037a177c8538069041d01fe02580b504fe130409a9267001a050a013d345041e00f49dd80fb035e009a03cc44f0839012694f804302b601249b28079015a1a4c17184c100fe07ac1bc840502860a9c086407f8d26130403f82a7027501fe02a840700f64b4c0ce82cd006a1a4c260812519120cac09f81410a2611ec03f82a90c560c948f89327000501e6024936502b6010c03c80ad901e4604153815080f31a4c17184c110be4da404a8079080a050c1538130809302b40ad82e3098202cc05a82ed008603ac86b894500fa4da41c4885f0ae60122056c15b05c6130402180b300da012c07580b921ae203c42f832709820b8c02580b9102a2394407885f102e02cc05a82ed008601b4075894521ae1a4c25588b3027a) (q (ReplayFast.packedGroup 6 0x7ac25c8407038e016401a821b071215d423d8b4103d1028e92a80890032001c0f8409bac36022204cc2110bca08ca044c0090022002400c80530132011c95181d3080a1a4c644809b00b604e41f5857b00724d9400f84b9055e21ec411883911a60bca03ec7a7097a17acb21401d801201f400e81b1000e07e203ec009003a028c03e810b022501f6004801902be06c40fc808903fa028c05480cd09720074202857b02ea01f2054c00929420072051c08903fa00640af81b103f2025c05180a902261a4c05985f1015502ce004857b080a00742de8b3d11a6112c43d949b09720332054c1b103f202240fe80a30a2602a400981248153002400e81e504be02a41f281b3238502a60048583003a134c00c825f23be006c29c84ab02421a6c841814503ca025c0af80ab08421ef437b83fb0bb2596c2a3854919ca1a94343401b8b06079426980190bba4d1c0cd801b0956523c0a287bc81130224051cc8903090226004801902be06c40fc801d011205d41f58096811306c40fc801902be12f42ba840500fb0e2403e4069897a0e6a006c00d00d204d2038c029015101a6004813901b213f4089802902b2046440f88d72bce4a7c0a0400d81b249f44699099269200340348019264204ca034c0d924fa234c84c934902690136004805b0a26074a025c0091e69010e06d84a52ac100de26480db094a13ca019c45f02fd00961ae834b030e0132011c6f706bd002601980b30012008c05a82df004a1c0c5cf804325122044402881510d6012cb18954308ea02241768c89059e00dc37b8ca107f607d40348349061e01c405f8b6e806f0094011803301120024b188c89173e010c944880f10be012c26084a51f164da4b35803680d3327463486f70602412c7c5802d2375010e01280090e0658c401982df0046022405a84a501663b1c2f883fb0dee53bc740890b1d3a0bb416382cf18e500de7e6890b20590096012803305be008c04480b5001241cc07e85f107f653bc7e480371d864a2440a881310d646ac8cc830f058a0a5c814803f177e06740d7850902b23e1a01bc03305be022400494db27ce0b14a1a905a804b00242528b4500d200dc004952f0bea02d42528e83004a02e4346853912160ce201bc00900d202d4b4484e90de617d401982df004612949448815102621ac8d58037008617c41fd9199061e0b141478297018a028c06085392932473405c91f11f5103162ed955b033a2e0c7b1404380664a2440888050096002403485f5004602d42528fd11f1e009405c81a502b200a4b1e853900e64184021844f014503060199289101e469c0118009094a0304243868d004a3d140d28228818310140199289102646ac40888a1101e012c00485f5098a0b7c01184c129ce21fc3d285730ba656ec29281bd248a429c7bc4037807a002491d80332512204c8d588111142203c0258069016a5a2427486f30bea131416f80230982129405980a3080a03041aa94e710fe18f43d285732a0a174cadd8525037a49148308fbb0be200dc0d782ed2622164405883a719590306349803280d300cc16f802309821a4c03440a982b20462044c0b501660bb401980230982072404492e5102623840c491ab101e217c00480e50bca129405484eb018a082c0ce81a50292030464493691ecd0316019802309820724972881311c20624407885f05be169c0fa8009094a02cc07480c5140a0c0c06082cf13b503a648582c903da30641818c24818b00cc01181c925ca130440988e10312203c42f80c1018a4da475140c58066008c1678c890bca15d42608009094a0dbc7b382a50402312a060c03326d240c2054c033004613040e4808925ca204c470818905be002407285e50b4e07d425280b3184607b467c91330366242c64d8bb904022db4a8c959d19125a2c7659031052e3122044c0230392169c01980b50012129405982df0112391c17681f5159607b467c913300fe54640608af48113008c01981c905be169c05a81f5001202cca4882ed036607b45654033816a008c00484a5015200cc07480f101120a5c06281c918f640aa062c0a901e2022414b80c5089e00b49bd915122ae203c48685ff112623d420d88b10a221862078c009006648ec05a8c892099022606284bb0152012c011802d089e086493480772816071440188011126426c44e841b214a2af4922850f05b617fc044864481d3002405a80e92c6241da074c0c5015203c4227800908ea008c1fd85f1001217d405a81f519c6108407440f1801200cc91d80b52c624132019c0c5097610b4054804b00da008c05a8009094a02cc01980f301ea06940ac93452cd603ec14b80f1098a4144020822d008600946e4937c80870024234849d001212943948085098a17d48c9868d0976101c01180b50166514c07b820300861e5417683572b7615140de937b066e203c409837b235604dc5b840f1816a03c4aad902a81f7008c06280a9009603d40148159229e01ca07bc041084e0584a2940f5806602d47c840f3806602a42d380f4806702a40258023016a002425283fb01e60dbcab18153102a067443581491eca0b5c163803281e702d400480f31f1258c47c640f38046031405481a502b214248408844818b02a40258023016a002425280c501e603d42f880f71f1206940ac80290a12219c4248fcb100a) (ReplayFast.packedGroup 6 0x131405c80c10956112c013406fa5660bd4225962680d300e402f8185008e00fc167843f294e434c08e80558366045c289815323f6015202fc039173e00fa023c04700be32240b1405f80be00e401f84ab05d1017e0238039007e0156b18811e808f32240238039007e550c09640478072011c6448122808f00e401f82b30616011c644838102bd011e18582b30b4e00e401f8055008e32249b380f280ab068434c84ab056604841859441059e322415b831102ca05840ed874d0c0a4ad2023c02d0bca1a6425582b302420c2c2ba85a7059e3224635844f06ce050a01fc01900a500e60108047007e0b6401c8055004210fc64486bd05da0b3c0239369058e2184402881f0e0631cc37b816d026a144c0d2802e807f322416c805f25a606741678021007e5aa435e82ed00aa011c31587030d664a443cc83bb076a09bc9f8823f00d201c4037816c80e31bdcaf7406f82b24acc289844b27a2177c17a88d507f6062a034c15f166a04d428980ef067a1fdc084963701ed017e255890a80b72cd42bd815f009b013459a405599120b3c02f80f3004210fc09b80210e06011c167805f094a1af40d2805b02a2242c0d982d900aa04ea02dc51301de4c945a28100808f011c01095432c6201ca023c2cf0042129435e82ed175e2d94381862b2c624a4407f839d014a046201cd63100de0332010c01100420b3c04480eb09560d9486980468043004401c8d6f004100e600882cf0112004402d8139068206a40ba80690071016e008808906ca016c35e81a303720b6402ac2ed00a9011e0028046805f00bc14b8159270201c2039c13d01fe008c08c406f867a0362033c1bb2921017ea6d8088809b068c18d40318e4e1c5a006c1f5003a0224051805901ae13f40068007037606cc02484710a2e556cac592a523aa0a8c12481710206020200fd55b0091003604495e928ee0b040244005801a000c002805b034a022435e80eb05b201fa002c003001a012400283eb0092003400180050156007c024801d268a4acc01880bd02521bdca814031a69a0234033820c803f242c006400581560074016840502d600140c8934d01c612e42278051000e006c16c85252b9249ec44f88a30a22143c42f889311ca4da403c82810dee060a002c4050aea046c0c140038092000c04a805a80070124001800500de022400f93450039001607c934500a602ac00e4003809201340298003031e0072001c05300ca133c2898031034a0564959807b0aea179493e832111ae1844402881f00e2000c0028325181201cc0de828f04aa033c02f83e12b8101360248019000e0064008400d8092003403a808b0112016c0268053003a01dc8fd95670071022e045809580de0632045c0750a2603bc99280ab003a01dc692806f00f7112c0594077803a349405d82f480eb04e4099806f8032001a006c04900de04e409f851300ea00749a2810d269a049c006813e80eb01bc02480ab027101be024806f003a02ac044406f809201b4016807700de05648fd8d2508960e342f89503001e526c106406f809201bc202807500b501de024806f080a144c026807581c61a4c9a68463032251f42f284bd0a4a4b12037c02d0af61014028844f0972349402d81bf000e1a4c16c82af270a0e2443d880b10ca227c0378891007e4b4c03a80770c564feca4a841b02ba055c147829325e613e431f8511047e0e3c161404983ae012428680a1012a026c0fc81ad18f6242c0e681410116056401492e9103e212403d40a1816e092c05080a903f102860b4824b034e032a024c1d7014207340d2804903d217940cc81410366028c05685fd035e2eb20ccc0a303f2066408840ad83f207a4056803f01aa050409281f081ab17949a481c30759028664481f080930354050804902ea07942c181b3035501260eb80a1039a028c0fc815902ea0504077819f009102860eb80a30336066405041af859e07c20d5c19522f607c206ac1bb033501269a6804900f714240f04049814607e40f58051080e00a4423884900f61fbc402823f01aa00fc02440a183ae07e40dd81cd02b205d416483b1014202540f38aad052e061c1c28ae08337066c0d3c1e10dee02dc0b4419b814607e405b81f102d24b4c065419987f60782004c0091afd065e0048d76831700247794189801239720c2c0091cbd05fe0048f1e82f7002478a417780123bf20bac00903a505be0048d6c82db0024770416780123b720b2c0091abd058e0048eda82c30024767415f80123b420adc0091e4105560048ee682a7002477841518012393a09cc0090271053e0048d608287002476b413d80123c0a09dc0091ca504de0048e50826b0024780413180123bd2097c0091ddd04b60048ed48247002476f405b8012016a08fc0091e5d04760048efe80a7002402940478012011a08cc0091e31045e0048f168227002472a410f80123c72084c0091df500e600480388203002472d40ff80123c4a07ec0091e5903ee0048f3081ef002477b40f580123cca079c0091c990086004802081e3002478540e980123c2206cc0091e1903360048f06818b002469840c18012360a00fc009003d00460048010817f00246c2400f8012003a05cc0091b0102d60048d62804712f401140b3a9360592051c089014602ae27e800681474954051809b015305a404a8089031e)))) (q (q (ReplayFast.packedGroup 6 0x2c9f3800580221174252822b098e348c380864f24b2027c8aa8391047615241b94003800a0024013816702f6007400884770aea129407294910006067411488d32d3a03d2004c00900090086013817e80130084011800b0a2e147400884c70a1a009caa982e700520054004816680532e5c0084009804e004426384a1001205dc8e891fb024234a409740038bbe000c27740218022483401380f5004e0084074400b80160042011d39900210086011804a803b00a400e8015004e012c37b8021094a009c0a4812901d100a600e8015033a008401381bb037206cc0b3812f00521434289939902f500a6013802902ee556440f884902b2009c284804a803b009c07a40198992048200ac037002a036c00e4015809e006400e801508ea00ba00ac04d009e014c00a80370032007425283f911d239c47619361089642f41f58ec880a748f40278019003a06cc234802f806e00bc00b404f803a01340c48809094a0134264810b1ce23a0c69f81b9002a03840de91e326da201a026c01d1742009a008c0270021011e3dd839d09425402021d073041a037407d403988d2029a017c00d0e061c047658ec9005e003401c85f51d8601f400d8e70807300340c484a5281d00de0138188805f00340a8802f1a5a005a017c4750019005675581f90e0607e400a81128037129472340198036025c748813709920064a5f402581b62ada00dc475012d006604b80db026d005e26480db2829003e042800b094a2d12005c00b098e021438d834f069a0d0c3958351063a11d400b800f094a0e049b39155214202d4035822d0e7202fcb42803d013a0fec0b28523030e2d3a00bc0db280a002e0058085006e02fc1a6834f05e202e40cb87250f8602143d386f7010e32ca005c34d0e4a1f0c04283430bf6005c0cb80b9016a02fc1fd84010015005e04280158992010a007c197010a0d341a18351063e130c23a90d924b2193c9958013018a06dc2fd853f0a9602d40f980bf03b646bc1fd818102ca04440a74003801e000c26480268007003c26480030095003e0078001013200040088001000e0322007c00309a6131400740038006178c00a8001046500562f184c9000b009c07e400389a61314268802100a5000694f80010d3a1c94391871d059e0bec255879f0d3a0b3c35c86110d6e0c2c013801909a60512000c0270006036c00084972ad9000e00086990d1a005c00a802709fa0074255887d1912000c024802d000a05e41bc851309720144227927b06b6149400d8b348033009c255887d1912000c0248405000a05e404881fe802f009c0329293002b12ac34c802710fa32240018015009212ac002833d03fd0056002814c8003009c2558039059e0004aed934d08c651f46c485370c9a005435a86b9010a08ba00ac65b228e013c1294001804e13f400e8c8910fa0b3c00c84ab002a005c01786110c4e186c00084d3024200942bf879924c61adc042866d0e5a1da41ae834b030e15b2000c8ab009200b40028001166a05e41bc81ff034607642898051089e0c842d7927a805f012401686b90f321e84023800500020de4227802e808f1ad404280190006012426981210ae615fc002804d166a05e41bc863d034612e4028844f0876088444f4017809200b422580170d6a1ae404286650f321e8402381210ae600bc2bf804d8092001459a824502f20de4077872d0a26183c11f87f6805f01241328005005d011e02484d304ca0014000802fa956144c0bc4017889619bc35b8799002e0824012c61b0c4e18442b9857f05320124002804c802f01240278265022a2cf40c14015804e13f400e887d0092322416784ab121604940d98015002e529cb2780550b0a0094023866f0c4e186c027829901060534017820c808f1ad435c85fd010a19943d0860f0e5a0d741a58bff03a100962c280470d6a1ae42fe80850f42093401292b50c1e198c48a40478b0a189c30d9263008e1da41ae834b17fe593202ac121018e0652023c585256a064c931835106865464b3840038006096a01fc0d100c207bc069403981ba009e013830b008e041401c803f059e10fc15b83110f32184402d805500be015a02ac05b004e0b3c188861106160adc3cf8699056612aca208047007200fc02a806905c2451c02e814e80d3016c02a8047004e0b3c188861106160adc34c82b3095604842b982130cbe09cc2ef82fc80b7009c18582cf056e1e841888039007e10fc15984ab0d320484a20812b11024ad4302821280ab009c1858039007e01540b980270d3212ac01c803f00aa0b8418582cf056e1e7c18882b3288205bc8a3405580b6011c02a805f804e0b3c5b5405b804e0b3c188861106160adc3cc8699007200fc21f82b3095604842b9805f008e04dc0d2831b0c52044a02bc05b026101560aa80d501fd009e02f8047007200fc0c28057004e03c4b54811d00aa00e401f8027175e03c202bc039007e10fc01c92d301e2011c02f8185023a0b3c02b94a6804f0b3c01c803f00d2039c08e805f030a011c14b802700af176c08b8057023e00be0d285132bce235c402881f005d015e16784ab0162004c01c85db022e00fc073811d00be061402393452526056a013c03900be0614023803f01ce04740ac84ab033a02740d9815301de035408f84c500de045c01380570a1a551a013c039007e) (q (ReplayFast.packedGroup 4 0xe601c826d0057001c0f840118056211c0088848800700fc00140338066000a012c025000501161998002808746cc001403b9ad2000a01ccadd000500de05380028063051c001402f9b96000a003c007000500b6a6880028053505c001402780c6000a011c059000500860678002803b13dc001401981b6000a00bc4c900050046428817c801f000caa986290c5a48342358011001e005425084c901b6434c91e9453002e5a64a07850d05ba1bcc3368671076248eca3985572b3606cc06180430032041c8fd82971f5500667c881291ecd004600184a10072000c06d8003241a1324250846b09e2554cb4c86290de651cc023800f0ce200547ed90051ffe0044803400f88da003a008c2970089003e001803b00b2128406f8231281e155c049400b8006078c0474009800609d4018921b0d460062002c00301b65a22001c003007a004425280272476003c63d81bb00122efc00a801d000a0b140bd80e902fe101401690b9052e0904028880310021fb4428889301da096497692488013000c033801080070024008952f00050026008800306e20072001c0090006009c0bd40038016000c0108163021e00442638701172e0e0400a934502110086010802702cd00860108011172e009c00a844f0046085c0084023a6c205da005c0110006) (ReplayFast.packedGroup 3 0x9425281b30016000c0ac8f631ede3e1c7bc84050aea12dc1c493cb1f19000e00b8039000600f49e580088007003c01c800315520ec455683fb209e144c7c7400383ea005c01880450066009c1a293cb000500f60fa8af115620ec41de83b7074a00c45878b25160a2c1c01983fb0efe0e141b1829715c900e601c802b2ab60a4201cc019058a00fc00a803d094a02bc021800f058e40447b181b903660ac40059345203500d61a3834505d500ce0368186802b00d400a402380460052004c00f001100b601680328037006c01c40478072083a01fc019212500de23a8036805b117c0164039a60600e40248001000d))) (q (ReplayFast.packedGroup 2 0x940018023002a00840148829036600141ac80450c1a052a001c00300320014252800f006e4f2c7f390071ffe0cf480240038032006c01284a5002e07d4001802900260074017800902b20694552803100664f2c01a4009801e3d8c7b7829708ea00b49e58f7923be113c5714003801e006400d81f5000a) (q (ReplayFast.packedGroup 1 0xac01d8210800b000c003803903ea003402480410952011c0ac800504720a5c23784270c22069400885090445001600381f5003d000e00c84a5002e) (ReplayFast.packedGroup 0 0x80050006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39929 : (runProg 6 (evenMask 217) (s39929,get4 s39929 0) p39929).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1060 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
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
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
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
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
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
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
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
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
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
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [39] [24, 58] 1 0 (by decide))
  have Z5943 := (m.poolC false [53] [24, 58] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [58] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [58] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [58] 0 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [58] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 53] [58] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h24 h38 h46 h52 h54 h70 h85 h94 h108 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u110 := (R u46 Z2329 46)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u69 := (R u101 (R u70 (R u65 Z227 65) 70) 101)
  have good : Claims4 f s39929 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3351,Z7481,(R u1 Z3 1)⟩,⟨Z789,Z4400,Z789,Z789⟩,⟨(R (R Z1657 u88 88) u128 128),Z5174,(R (R Z1657 u88 88) u128 128),(R (R Z1657 u88 88) u128 128)⟩,⟨(R u57 Z2493 57),Z6534,(R u57 Z2493 57),(R u57 Z2493 57)⟩⟩,⟨⟨Z175,Z3578,Z175,Z175⟩,⟨(R u91 Z970 91),Z4664,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u37 Z1880 37),Z5472,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u116 Z2694 116),Z6774,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u65 Z450 65),Z3823,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u24 Z1214 24),(R Z4822 u8 8),(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨(R u121 Z2093 121),Z5773,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u116 Z2891 116),(R Z7081 u128 128),(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨(R u108 Z609 108),Z4123,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u91 Z1426 91),Z5000,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u101 Z2316 101),Z6162,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z3117 57),(R Z7269 u54 54),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3417,Z7541,(R u65 Z31 65)⟩,⟨Z813,Z4464,Z813,Z813⟩,⟨Z1755,Z5227,Z1755,Z1755⟩,⟨Z2573,(R Z6590 u54 54),Z2573,Z2573⟩⟩,⟨⟨(R u70 Z287 70),Z3645,(R u70 Z287 70),(R u70 Z287 70)⟩,⟨(R u116 Z1019 116),Z4728,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u101 Z1932 101),Z5547,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨(R u101 Z2740 101),Z6804,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z488,Z3863,Z488,Z488⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z4867 u8 8),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2159 108),Z5851,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u121 Z2939 121),Z7143,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u46 Z675 46),Z4188,(R u46 Z675 46),(R u46 Z675 46)⟩,⟨(R u94 Z1531 94),Z5081,(R u94 Z1531 94),(R u94 Z1531 94)⟩,⟨(R u46 (R Z2353 u38 38) 46),Z6203,(R u46 (R Z2353 u38 38) 46),(R u46 (R Z2353 u38 38) 46)⟩,⟨(R u94 Z3202 94),(R Z7306 u128 128),(R u94 Z3202 94),(R u94 Z3202 94)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3463,(R Z7745 u54 54),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u21 (R u1 Z836 1) 21),Z4536,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1812,Z5293,Z1812,Z1812⟩,⟨Z2613,(R Z6688 u128 128),Z2613,Z2613⟩⟩,⟨⟨Z332,Z3701,Z332,Z332⟩,⟨(R u21 (R Z1067 u5 5) 21),(R Z4760 u8 8),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u37 Z1974 37),Z5596,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2810,(R Z6862 u128 128),Z2810,Z2810⟩⟩,⟨⟨(R u27 Z531 27),(R Z3988 u8 8),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1377 27),(R Z4902 u8 8),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2251 108),Z5989,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u57 Z2955 57),Z7180,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z726,Z4264,Z726,Z726⟩,⟨(R u94 Z1548 94),Z5113,(R u94 Z1548 94),(R u94 Z1548 94)⟩,⟨Z2412,Z6264,Z2412,Z2412⟩,⟨(R Z3262 u128 128),Z7372,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3521,(R (R Z7795 u54 54) u128 128),(R u65 Z125 65)⟩,⟨Z922,Z4600,Z922,Z922⟩,⟨Z1851,Z5401,Z1851,Z1851⟩,⟨(R u116 Z2677 116),(R Z6747 u128 128),(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨Z388,Z3754,Z388,Z388⟩,⟨(R u21 Z1160 21),(R Z4788 u8 8),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R (R Z2037 u8 8) u38 38),Z5705,(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,⟨Z2840,(R Z7052 u128 128),Z2840,Z2840⟩⟩,⟨⟨(R Z588 u44 44),Z4052,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1394,Z4930,Z1394,Z1394⟩,⟨(R u108 Z2267 108),Z6106,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7210,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z763,Z4328,Z763,Z763⟩,⟨(R u91 Z1585 91),Z5139,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u46 Z2437 46),(R Z6338 u54 54),(R u46 Z2437 46),(R u46 Z2437 46)⟩,⟨Z3279,Z7444,Z3279,Z3279⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3357,(R Z7488 u128 128),(R u1 Z11 1)⟩,⟨(R Z799 u8 8),Z4412,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5181,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u121 Z2523 121),Z6550,(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨Z182,Z3593,Z182,Z182⟩,⟨(R u91 Z979 91),Z4680,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z5487,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R u116 Z2698 116),Z6783,(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨Z463,Z3833,Z463,Z463⟩,⟨(R u24 Z1223 24),(R Z4842 u8 8),(R u24 Z1223 24),(R u24 Z1223 24)⟩,⟨(R u121 Z2106 121),Z5788,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2916 57),(R Z7092 u54 54),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z618,Z4140,Z618,Z618⟩,⟨Z1446,Z5038,Z1446,Z1446⟩,⟨(R Z2325 u110 110),Z6170,(R Z2325 u110 110),(R Z2325 u110 110)⟩,⟨(R u121 Z3136 121),Z7285,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3434,(R Z7558 u54 54),(R u1 Z37 1)⟩,⟨Z818,Z4480,Z818,Z818⟩,⟨Z1762,Z5240,Z1762,Z1762⟩,⟨(R u116 Z2579 116),(R Z6598 u128 128),(R u116 Z2579 116),(R u116 Z2579 116)⟩⟩,⟨⟨(R u70 (R Z294 u69 69) 70),Z3661,(R u70 (R Z294 u69 69) 70),(R u70 (R Z294 u69 69) 70)⟩,⟨(R u116 Z1031 116),(R Z4736 u8 8),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u101 (R u70 Z1938 70) 101),Z5557,(R u101 (R u70 Z1938 70) 101),(R u101 (R u70 Z1938 70) 101)⟩,⟨Z2792,Z6843,Z2792,Z2792⟩⟩,⟨⟨Z501,Z3873,Z501,Z501⟩,⟨(R Z1330 u30 30),(R Z4879 u8 8),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨Z2185,Z5871,Z2185,Z2185⟩,⟨(R u121 Z2943 121),Z7150,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z698,Z4208,Z698,Z698⟩,⟨(R u94 Z1536 94),Z5088,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨Z2385,(R Z6222 u54 54),Z2385,Z2385⟩,⟨Z3220,(R Z7317 u54 54),Z3220,Z3220⟩⟩⟩,⟨⟨⟨Z88,Z3471,Z7761,Z88⟩,⟨(R Z878 u85 85),Z4552,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1817,Z5333,Z1817,Z1817⟩,⟨(R Z2619 u52 52),(R Z6710 u128 128),(R Z2619 u52 52),(R Z2619 u52 52)⟩⟩,⟨⟨Z343,Z3718,Z343,Z343⟩,⟨(R u94 (R u70 Z1138 70) 94),(R Z4766 u8 8),(R u94 (R u70 Z1138 70) 94),(R u94 (R u70 Z1138 70) 94)⟩,⟨(R u101 Z1988 101),Z5634,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨Z2819,(R Z6881 u54 54),Z2819,Z2819⟩⟩,⟨⟨(R u91 Z548 91),(R Z4000 u8 8),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1381 91),Z4907,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2255 108),Z5994,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u121 Z2975 121),(R Z7187 u128 128),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z733,Z4280,Z733,Z733⟩,⟨(R u94 Z1552 94),Z5121,(R u94 Z1552 94),(R u94 Z1552 94)⟩,⟨Z2418,Z6288,Z2418,Z2418⟩,⟨Z3267,(R Z7389 u54 54),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3546,(R Z7811 u128 128),(R u65 Z130 65)⟩,⟨Z931,Z4616,Z931,Z931⟩,⟨(R u108 Z1855 108),Z5420,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u116 Z2682 116),Z6754,(R u116 Z2682 116),(R u116 Z2682 116)⟩⟩,⟨⟨Z397,Z3763,Z397,Z397⟩,⟨(R (R Z1195 u85 85) u88 88),(R Z4792 u8 8),(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨Z2056,Z5735,Z2056,Z2056⟩,⟨Z2854,Z7059,Z2854,Z2854⟩⟩,⟨⟨Z593,Z4068,Z593,Z593⟩,⟨(R u27 Z1398 27),Z4952,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2271 108),Z6114,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7248,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z770,Z4348,Z770,Z770⟩,⟨(R u91 Z1592 91),Z5155,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2444,(R Z6346 u128 128),Z2444,Z2444⟩,⟨Z3283,Z7451,Z3283,Z3283⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3385,(R Z7528 u54 54),(R (R u1 Z18 1) u5 5)⟩,⟨Z804,Z4428,Z804,Z804⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5188,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2541,(R Z6560 u54 54),Z2541,Z2541⟩⟩,⟨⟨Z188,Z3632,Z188,Z188⟩,⟨Z992,Z4696,Z992,Z992⟩,⟨(R u101 Z1892 101),Z5505,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u37 Z2714 37),(R Z6790 u54 54),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z473,Z3840,Z473,Z473⟩,⟨(R u24 (R Z1227 u8 8) 24),(R Z4855 u8 8),(R u24 (R Z1227 u8 8) 24),(R u24 (R Z1227 u8 8) 24)⟩,⟨(R u46 Z2134 46),Z5819,(R u46 Z2134 46),(R u46 Z2134 46)⟩,⟨(R u57 Z2929 57),Z7129,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z648,Z4156,Z648,Z648⟩,⟨(R Z1470 u30 30),Z5065,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u46 Z2339 46),Z6179,(R u46 Z2339 46),(R u46 Z2339 46)⟩,⟨(R u121 Z3143 121),(R Z7292 u128 128),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3443,(R (R Z7565 u54 54) u128 128),(R u1 Z44 1)⟩,⟨Z822,Z4504,Z822,Z822⟩,⟨Z1773,Z5252,Z1773,Z1773⟩,⟨(R u116 Z2583 116),(R Z6619 u54 54),(R u116 Z2583 116),(R u116 Z2583 116)⟩⟩,⟨⟨(R u70 (R Z298 u69 69) 70),Z3668,(R u70 (R Z298 u69 69) 70),(R u70 (R Z298 u69 69) 70)⟩,⟨(R u21 Z1047 21),(R Z4742 u8 8),(R u21 Z1047 21),(R u21 Z1047 21)⟩,⟨(R u37 Z1960 37),Z5575,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2800,Z6848,Z2800,Z2800⟩⟩,⟨⟨Z508,Z3879,Z508,Z508⟩,⟨(R u94 Z1350 94),(R Z4884 u8 8),(R u94 Z1350 94),(R u94 Z1350 94)⟩,⟨(R Z2194 u44 44),Z5958,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u57 Z2947 57),(R Z7166 u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u94 Z703 94),Z4228,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u94 Z1540 94),Z5102,(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨Z2392,(R Z6230 u128 128),Z2392,Z2392⟩,⟨Z3234,(R Z7359 u54 54),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3489,(R Z7768 u128 128),(R u1 Z92 1)⟩,⟨Z894,Z4568,Z894,Z894⟩,⟨Z1825,Z5341,Z1825,Z1825⟩,⟨(R u116 Z2627 116),Z6733,(R u116 Z2627 116),(R u116 Z2627 116)⟩⟩,⟨⟨(R Z349 u69 69),Z3724,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1148,(R Z4773 u8 8),Z1148,Z1148⟩,⟨(R u101 Z1998 101),Z5671,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2830,Z7038,Z2830,Z2830⟩⟩,⟨⟨(R u91 Z557 91),(R Z4016 u8 8),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1385 91),Z4911,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2259 108),Z6010,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 Z2979 121),Z7194,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z752,Z4296,Z752,Z752⟩,⟨(R u27 Z1560 27),Z5128,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2428,Z6312,Z2428,Z2428⟩,⟨Z3271,(R (R Z7396 u54 54) u128 128),Z3271,Z3271⟩⟩⟩,⟨⟨⟨Z161,Z3566,(R Z7846 u54 54),Z161⟩,⟨Z935,Z4636,Z935,Z935⟩,⟨(R u108 Z1859 108),Z5425,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u116 Z2686 116),(R Z6761 u54 54),(R u116 Z2686 116),(R u116 Z2686 116)⟩⟩,⟨⟨(R u1 Z415 1),Z3783,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1199 u88 88),(R Z4804 u8 8),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2060,Z5748,Z2060,Z2060⟩,⟨Z2858,Z7066,Z2858,Z2858⟩⟩,⟨⟨(R u108 Z600 108),Z4084,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u27 Z1402 27),Z4977,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2275 108),Z6136,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R (R Z3076 u44 44) u52 52),Z7255,(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨Z774,Z4368,Z774,Z774⟩,⟨Z1606,Z5161,Z1606,Z1606⟩,⟨(R u46 Z2451 46),Z6369,(R u46 Z2451 46),(R u46 Z2451 46)⟩,⟨Z3321,(R Z7458 u54 54),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3410,Z7534,(R u65 Z23 65)⟩,⟨Z809,Z4448,Z809,Z809⟩,⟨(R Z1733 u38 38),Z5208,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R (R Z2563 u52 52) u54 54),Z6570,(R (R Z2563 u52 52) u54 54),(R (R Z2563 u52 52) u54 54)⟩⟩,⟨⟨Z192,Z3639,Z192,Z192⟩,⟨Z1003,Z4712,Z1003,Z1003⟩,⟨(R u101 Z1898 101),Z5529,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u101 Z2729 101),Z6797,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z481,Z3859,Z481,Z481⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z4860 u8 8),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2147 108),Z5847,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u121 Z2933 121),(R Z7136 u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z669 u69 69),Z4172,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u94 Z1527 94),Z5074,(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨(R u46 Z2348 46),Z6198,(R u46 Z2348 46),(R u46 Z2348 46)⟩,⟨Z3158,Z7299,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3449,(R Z7738 u54 54),(R u65 Z64 65)⟩,⟨Z826,Z4520,Z826,Z826⟩,⟨Z1787,Z5261,Z1787,Z1787⟩,⟨Z2587,(R Z6626 u128 128),Z2587,Z2587⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3691,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u21 Z1060 21),(R Z4753 u8 8),(R u21 Z1060 21),(R u21 Z1060 21)⟩,⟨(R u37 Z1970 37),Z5590,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2804,(R Z6855 u128 128),Z2804,Z2804⟩⟩,⟨⟨(R u27 Z515 27),Z3885,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨Z1357,(R Z4888 u8 8),Z1357,Z1357⟩,⟨(R u108 Z2201 108),Z5966,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u57 Z2951 57),Z7173,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u94 (R u70 Z711 70) 94),Z4248,(R u94 (R u70 Z711 70) 94),(R u94 (R u70 Z711 70) 94)⟩,⟨(R u94 Z1544 94),Z5108,(R u94 Z1544 94),(R u94 Z1544 94)⟩,⟨Z2404,Z6238,Z2404,Z2404⟩,⟨Z3257,Z7365,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3508,(R Z7775 u128 128),(R u65 Z115 65)⟩,⟨Z904,Z4584,Z904,Z904⟩,⟨(R u116 Z1847 116),Z5381,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2646,Z6740,Z2646,Z2646⟩⟩,⟨⟨(R u70 Z381 70),Z3746,(R u70 Z381 70),(R u70 Z381 70)⟩,⟨(R u24 (R u21 Z1152 21) 24),(R Z4782 u8 8),(R u24 (R u21 Z1152 21) 24),(R u24 (R u21 Z1152 21) 24)⟩,⟨(R Z2032 u38 38),Z5693,(R Z2032 u38 38),(R Z2032 u38 38)⟩,⟨Z2834,Z7045,Z2834,Z2834⟩⟩,⟨⟨Z576,(R Z4036 u8 8),Z576,Z576⟩,⟨(R u91 Z1390 91),Z4916,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2263 108),(R Z6020 u54 54),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨Z2998,(R Z7201 u128 128),Z2998,Z2998⟩⟩,⟨⟨Z758,Z4312,Z758,Z758⟩,⟨(R u27 Z1570 27),Z5132,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2432,Z6316,Z2432,Z2432⟩,⟨Z3275,Z7406,Z3275,Z3275⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3572,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u27 Z954 27),Z4652,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u116 Z1863 116),Z5430,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u116 Z2690 116),Z6765,(R u116 Z2690 116),(R u116 Z2690 116)⟩⟩,⟨⟨(R u65 Z434 65),Z3789,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u24 Z1206 24),(R Z4817 u8 8),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u57 Z2067 57),Z5752,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u24 Z2869 24),Z7074,(R u24 Z2869 24),(R u24 Z2869 24)⟩⟩,⟨⟨Z605,Z4108,Z605,Z605⟩,⟨(R u91 Z1422 91),Z4993,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u46 (R u37 Z2284 37) 46),(R Z6157 u54 54),(R u46 (R u37 Z2284 37) 46),(R u46 (R u37 Z2284 37) 46)⟩,⟨Z3105,(R Z7262 u54 54),Z3105,Z3105⟩⟩,⟨⟨Z780,Z4384,Z780,Z780⟩,⟨(R u24 Z1623 24),Z5167,(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨Z2470,(R Z6391 u54 54),Z2470,Z2470⟩,⟨Z3331,(R Z7465 u54 54),Z3331,Z3331⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3352,(R Z7482 u128 128),(R u1 Z5 1)⟩,⟨Z790,Z4404,Z790,Z790⟩,⟨Z1659,Z5176,Z1659,Z1659⟩,⟨(R u57 Z2499 57),Z6536,(R u57 Z2499 57),(R u57 Z2499 57)⟩⟩,⟨⟨Z178,Z3579,Z178,Z178⟩,⟨(R u91 Z971 91),Z4668,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1882 37),Z5474,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u116 Z2695 116),(R Z6776 u54 54),(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨Z455,Z3824,Z455,Z455⟩,⟨(R u24 Z1216 24),(R Z4824 u8 8),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R u121 Z2096 121),Z5778,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u116 Z2897 116),Z7085,(R u116 Z2897 116),(R u116 Z2897 116)⟩⟩,⟨⟨(R u108 Z610 108),Z4124,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u91 Z1427 91),Z5003,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u101 Z2317 101),Z6164,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 Z3118 57),Z7270,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3420,(R Z7543 u54 54),(R u65 Z32 65)⟩,⟨Z814,Z4468,Z814,Z814⟩,⟨Z1759,Z5228,Z1759,Z1759⟩,⟨Z2574,(R Z6591 u54 54),Z2574,Z2574⟩⟩,⟨⟨(R u70 Z288 70),Z3649,(R u70 Z288 70),(R u70 Z288 70)⟩,⟨(R u116 Z1025 116),Z4732,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u101 Z1934 101),Z5550,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R Z2748 u85 85),(R Z6805 u128 128),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨Z497,Z3864,Z497,Z497⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z4869 u8 8),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2168 u110 110),Z5852,(R Z2168 u110 110),(R Z2168 u110 110)⟩,⟨(R u121 Z2940 121),(R Z7144 u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u46 Z678 46),Z4192,(R u46 Z678 46),(R u46 Z678 46)⟩,⟨(R u94 Z1532 94),Z5082,(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨(R u46 (R Z2354 u38 38) 46),Z6204,(R u46 (R Z2354 u38 38) 46),(R u46 (R Z2354 u38 38) 46)⟩,⟨(R (R Z3205 u110 110) u128 128),Z7311,(R (R Z3205 u110 110) u128 128),(R (R Z3205 u110 110) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3465,Z7746,(R u65 Z69 65)⟩,⟨(R u65 Z859 65),Z4540,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1813,Z5294,Z1813,Z1813⟩,⟨(R Z2615 u52 52),(R Z6702 u54 54),(R Z2615 u52 52),(R Z2615 u52 52)⟩⟩,⟨⟨Z333,Z3707,Z333,Z333⟩,⟨(R u21 (R Z1068 u5 5) 21),(R Z4761 u8 8),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u101 Z1985 101),Z5599,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨Z2811,(R Z6875 u54 54),Z2811,Z2811⟩⟩,⟨⟨(R u91 Z541 91),(R Z3992 u8 8),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1378 91),(R Z4903 u8 8),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2252 108),Z5990,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u57 Z2956 57),Z7183,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z728,Z4268,Z728,Z728⟩,⟨(R u94 Z1549 94),Z5114,(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨Z2414,Z6276,Z2414,Z2414⟩,⟨Z3263,(R Z7374 u54 54),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3524,(R Z7796 u128 128),(R u65 Z126 65)⟩,⟨Z924,Z4604,Z924,Z924⟩,⟨(R u116 (R u108 Z1852 108) 116),Z5402,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R u116 Z2678 116),Z6748,(R u116 Z2678 116),(R u116 Z2678 116)⟩⟩,⟨⟨(R u70 Z390 70),Z3755,(R u70 Z390 70),(R u70 Z390 70)⟩,⟨(R u21 Z1164 21),(R Z4789 u8 8),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2053,Z5710,Z2053,Z2053⟩,⟨Z2841,Z7053,Z2841,Z2841⟩⟩,⟨⟨(R Z589 u44 44),Z4060,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u27 Z1395 27),Z4935,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2268 108),Z6110,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7212 u54 54),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z764,Z4332,Z764,Z764⟩,⟨(R u91 Z1586 91),Z5141,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u46 Z2438 46),(R Z6339 u54 54),(R u46 Z2438 46),(R u46 Z2438 46)⟩,⟨Z3280,Z7445,Z3280,Z3280⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3359,Z7522,(R u1 Z15 1)⟩,⟨(R Z801 u8 8),Z4416,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5184,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u121 Z2529 121),(R Z6557 u54 54),(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨Z184,Z3595,Z184,Z184⟩,⟨(R u91 Z980 91),Z4684,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1889 101),Z5490,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u116 Z2699 116),Z6784,(R u116 Z2699 116),(R u116 Z2699 116)⟩⟩,⟨⟨Z469,Z3835,Z469,Z469⟩,⟨(R u24 (R Z1224 u8 8) 24),(R Z4846 u8 8),(R u24 (R Z1224 u8 8) 24),(R u24 (R Z1224 u8 8) 24)⟩,⟨Z2112,Z5796,Z2112,Z2112⟩,⟨(R u57 Z2917 57),Z7093,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z621,Z4144,Z621,Z621⟩,⟨Z1447,Z5059,Z1447,Z1447⟩,⟨(R u46 Z2330 46),Z6174,(R u46 Z2330 46),(R u46 Z2330 46)⟩,⟨(R u121 Z3137 121),(R Z7286 u128 128),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3437,Z7559,(R u1 Z38 1)⟩,⟨Z819,Z4488,Z819,Z819⟩,⟨Z1763,Z5245,Z1763,Z1763⟩,⟨(R u116 Z2580 116),(R Z6600 u128 128),(R u116 Z2580 116),(R u116 Z2580 116)⟩⟩,⟨⟨(R u70 (R Z295 u69 69) 70),Z3663,(R u70 (R Z295 u69 69) 70),(R u70 (R Z295 u69 69) 70)⟩,⟨(R u116 Z1035 116),(R Z4737 u8 8),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u101 (R u70 Z1941 70) 101),Z5568,(R u101 (R u70 Z1941 70) 101),(R u101 (R u70 Z1941 70) 101)⟩,⟨Z2794,(R Z6845 u54 54),Z2794,Z2794⟩⟩,⟨⟨Z504,Z3874,Z504,Z504⟩,⟨Z1331,(R Z4880 u8 8),Z1331,Z1331⟩,⟨Z2188,Z5872,Z2188,Z2188⟩,⟨(R u121 Z2944 121),(R Z7151 u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u70 Z699 70),Z4212,(R u70 Z699 70),(R u70 Z699 70)⟩,⟨(R u94 Z1537 94),Z5093,(R u94 Z1537 94),(R u94 Z1537 94)⟩,⟨Z2386,(R Z6223 u54 54),Z2386,Z2386⟩,⟨Z3221,(R Z7319 u128 128),Z3221,Z3221⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3472,(R Z7762 u128 128),(R u1 Z89 1)⟩,⟨Z883,Z4556,Z883,Z883⟩,⟨Z1818,Z5338,Z1818,Z1818⟩,⟨(R u116 Z2621 116),(R Z6712 u128 128),(R u116 Z2621 116),(R u116 Z2621 116)⟩⟩,⟨⟨Z345,Z3719,Z345,Z345⟩,⟨(R u94 Z1139 94),(R Z4770 u8 8),(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨(R u101 Z1995 101),Z5636,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2824,(R (R Z6882 u54 54) u128 128),Z2824,Z2824⟩⟩,⟨⟨(R u91 Z550 91),(R Z4004 u8 8),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1382 91),Z4908,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2256 108),Z5996,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u121 Z2976 121),Z7188,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z739,Z4284,Z739,Z739⟩,⟨Z1553,Z5122,Z1553,Z1553⟩,⟨Z2420,Z6294,Z2420,Z2420⟩,⟨Z3268,Z7390,Z3268,Z3268⟩⟩⟩,⟨⟨⟨Z139,Z3550,(R Z7815 u54 54),Z139⟩,⟨Z932,Z4620,Z932,Z932⟩,⟨(R u116 Z1856 116),Z5421,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u116 Z2683 116),Z6755,(R u116 Z2683 116),(R u116 Z2683 116)⟩⟩,⟨⟨(R Z404 u88 88),Z3775,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R (R Z1196 u85 85) u88 88),(R Z4795 u8 8),(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨Z2057,Z5736,Z2057,Z2057⟩,⟨Z2855,Z7060,Z2855,Z2855⟩⟩,⟨⟨(R u108 Z595 108),Z4072,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u27 Z1399 27),Z4954,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2272 108),Z6115,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3052,Z7249,Z3052,Z3052⟩⟩,⟨⟨Z771,Z4356,Z771,Z771⟩,⟨(R u91 Z1596 91),Z5156,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2445,Z6362,Z2445,Z2445⟩,⟨Z3284,(R Z7452 u128 128),Z3284,Z3284⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3386,Z7529,(R u65 Z19 65)⟩,⟨Z805,Z4432,Z805,Z805⟩,⟨Z1712,Z5189,Z1712,Z1712⟩,⟨Z2551,Z6562,Z2551,Z2551⟩⟩,⟨⟨Z189,Z3633,Z189,Z189⟩,⟨(R u24 Z995 24),Z4700,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u101 Z1894 101),Z5512,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z6791,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨Z475,Z3841,Z475,Z475⟩,⟨Z1254,(R Z4856 u8 8),Z1254,Z1254⟩,⟨(R u46 Z2135 46),Z5829,(R u46 Z2135 46),(R u46 Z2135 46)⟩,⟨(R u121 Z2930 121),Z7132,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z665 u69 69),Z4160,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u94 Z1476 94),Z5066,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R u46 Z2341 46),Z6180,(R u46 Z2341 46),(R u46 Z2341 46)⟩,⟨(R u121 Z3144 121),Z7293,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3445,(R Z7566 u128 128),(R u1 Z45 1)⟩,⟨Z823,Z4508,Z823,Z823⟩,⟨Z1774,Z5253,Z1774,Z1774⟩,⟨Z2584,(R Z6620 u54 54),Z2584,Z2584⟩⟩,⟨⟨Z300,Z3670,Z300,Z300⟩,⟨(R u21 Z1051 21),(R Z4747 u8 8),(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R u37 Z1961 37),Z5583,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2801,Z6851,Z2801,Z2801⟩⟩,⟨⟨Z509,Z3880,Z509,Z509⟩,⟨(R u94 Z1351 94),(R Z4885 u8 8),(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨(R Z2195 u44 44),Z5962,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u57 Z2948 57),(R Z7170 u54 54),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u94 (R u70 Z705 70) 94),Z4232,(R u94 (R u70 Z705 70) 94),(R u94 (R u70 Z705 70) 94)⟩,⟨(R u94 Z1541 94),Z5103,(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨Z2398,(R Z6232 u128 128),Z2398,Z2398⟩,⟨Z3237,Z7360,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3491,Z7771,(R u1 Z99 1)⟩,⟨Z896,Z4572,Z896,Z896⟩,⟨Z1831,Z5357,Z1831,Z1831⟩,⟨(R u116 Z2630 116),Z6734,(R u116 Z2630 116),(R u116 Z2630 116)⟩⟩,⟨⟨(R Z350 u69 69),Z3742,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u24 (R u21 Z1149 21) 24),(R Z4776 u8 8),(R u24 (R u21 Z1149 21) 24),(R u24 (R u21 Z1149 21) 24)⟩,⟨(R u101 Z1999 101),Z5684,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2831,Z7039,Z2831,Z2831⟩⟩,⟨⟨Z560,(R Z4024 u8 8),Z560,Z560⟩,⟨(R u91 Z1387 91),Z4913,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2260 108),(R Z6017 u54 54),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u121 Z2980 121),Z7197,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z753,Z4300,Z753,Z753⟩,⟨(R u27 Z1564 27),Z5129,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2429,Z6313,Z2429,Z2429⟩,⟨Z3272,Z7401,Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3568,(R (R Z7847 u54 54) u128 128),(R Z162 u8 8)⟩,⟨Z936,Z4640,Z936,Z936⟩,⟨(R u116 Z1860 116),Z5427,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u116 Z2687 116),Z6762,(R u116 Z2687 116),(R u116 Z2687 116)⟩⟩,⟨⟨(R u1 Z417 1),Z3784,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R Z1200 u85 85),(R Z4807 u8 8),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2061,Z5749,Z2061,Z2061⟩,⟨Z2859,(R Z7067 u128 128),Z2859,Z2859⟩⟩,⟨⟨Z602,Z4088,Z602,Z602⟩,⟨(R u27 Z1403 27),Z4979,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2276,Z6138,Z2276,Z2276⟩,⟨(R (R Z3077 u44 44) u52 52),(R Z7256 u128 128),(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨Z775,Z4372,Z775,Z775⟩,⟨(R u24 Z1614 24),Z5162,(R u24 Z1614 24),(R u24 Z1614 24)⟩,⟨Z2455,Z6370,Z2455,Z2455⟩,⟨Z3323,Z7459,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3412,(R Z7536 u54 54),(R u65 Z25 65)⟩,⟨Z810,Z4452,Z810,Z810⟩,⟨(R Z1734 u38 38),Z5214,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u116 Z2568 116),Z6571,(R u116 Z2568 116),(R u116 Z2568 116)⟩⟩,⟨⟨Z193,Z3641,Z193,Z193⟩,⟨(R u24 Z1006 24),Z4716,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u101 Z1899 101),Z5535,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u101 Z2732 101),Z6798,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z482,Z3860,Z482,Z482⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z4861 u8 8),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2152,Z5848,Z2152,Z2152⟩,⟨(R u121 Z2934 121),Z7137,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z670 u69 69),Z4176,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u94 Z1528 94),Z5075,(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨(R u46 (R Z2350 u38 38) 46),Z6199,(R u46 (R Z2350 u38 38) 46),(R u46 (R Z2350 u38 38) 46)⟩,⟨(R u46 Z3170 46),Z7302,(R u46 Z3170 46),(R u46 Z3170 46)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3451,Z7739,(R u65 Z65 65)⟩,⟨Z828,Z4524,Z828,Z828⟩,⟨Z1788,Z5276,Z1788,Z1788⟩,⟨Z2592,(R Z6628 u128 128),Z2592,Z2592⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3692,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u21 (R Z1063 u5 5) 21),(R Z4754 u8 8),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u37 Z1971 37),Z5591,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2805,Z6858,Z2805,Z2805⟩⟩,⟨⟨(R u27 Z518 27),(R Z3976 u8 8),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1364 27),(R Z4894 u8 8),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u108 Z2205 108),Z5970,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u57 Z2952 57),Z7174,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u94 (R u70 Z714 70) 94),Z4252,(R u94 (R u70 Z714 70) 94),(R u94 (R u70 Z714 70) 94)⟩,⟨(R u94 Z1545 94),Z5109,(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨Z2406,Z6254,Z2406,Z2406⟩,⟨(R Z3258 u128 128),(R Z7367 u54 54),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3512,(R Z7788 u54 54),(R u65 Z116 65)⟩,⟨Z906,Z4588,Z906,Z906⟩,⟨Z1848,Z5383,Z1848,Z1848⟩,⟨(R u116 Z2674 116),Z6743,(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨(R u70 Z383 70),Z3749,(R u70 Z383 70),(R u70 Z383 70)⟩,⟨(R u24 Z1154 24),(R Z4783 u8 8),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R (R Z2033 u8 8) u38 38),Z5696,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨Z2837,Z7048,Z2837,Z2837⟩⟩,⟨⟨Z579,(R Z4040 u8 8),Z579,Z579⟩,⟨(R u91 Z1391 91),Z4918,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2264 108),Z6022,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7205,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z759,Z4315,Z759,Z759⟩,⟨(R u27 Z1572 27),Z5133,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2433,Z6318,Z2433,Z2433⟩,⟨Z3276,(R Z7408 u54 54),Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3574,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z959,Z4656,Z959,Z959⟩,⟨(R u116 (R u108 Z1864 108) 116),Z5439,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R u116 Z2691 116),Z6769,(R u116 Z2691 116),(R u116 Z2691 116)⟩⟩,⟨⟨(R u65 Z437 65),Z3791,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u24 Z1208 24),(R Z4818 u8 8),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R u57 Z2070 57),Z5760,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u24 Z2879 24),Z7077,(R u24 Z2879 24),(R u24 Z2879 24)⟩⟩,⟨⟨(R u108 Z606 108),Z4112,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u91 Z1423 91),Z4995,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u46 (R u37 Z2285 37) 46),(R Z6158 u54 54),(R u46 (R u37 Z2285 37) 46),(R u46 (R u37 Z2285 37) 46)⟩,⟨(R u57 Z3106 57),Z7263,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z781,Z4388,Z781,Z781⟩,⟨(R u24 Z1626 24),Z5170,(R u24 Z1626 24),(R u24 Z1626 24)⟩,⟨(R u108 Z2479 108),(R Z6392 u54 54),(R u108 Z2479 108),(R u108 Z2479 108)⟩,⟨Z3337,Z7466,Z3337,Z3337⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3353,(R Z7486 u54 54),(R u1 Z9 1)⟩,⟨Z796,Z4407,Z796,Z796⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5177,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u121 Z2516 121),Z6538,(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨Z180,Z3589,Z180,Z180⟩,⟨(R u91 Z973 91),Z4672,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1883 37),Z5479,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u116 Z2696 116),Z6777,(R u116 Z2696 116),(R u116 Z2696 116)⟩⟩,⟨⟨Z459,Z3825,Z459,Z459⟩,⟨(R u24 Z1219 24),(R Z4829 u8 8),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨(R u121 Z2100 121),Z5782,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R (R Z2909 u88 88) u128 128),Z7087,(R (R Z2909 u88 88) u128 128),(R (R Z2909 u88 88) u128 128)⟩⟩,⟨⟨(R u108 Z611 108),Z4128,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u91 Z1428 91),Z5020,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u101 Z2320 101),(R Z6166 u128 128),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 Z3123 57),(R Z7271 u128 128),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3432,Z7544,(R u65 Z33 65)⟩,⟨Z815,Z4472,Z815,Z815⟩,⟨Z1760,Z5231,Z1760,Z1760⟩,⟨Z2577,(R Z6592 u54 54),Z2577,Z2577⟩⟩,⟨⟨(R u70 Z289 70),Z3651,(R u70 Z289 70),(R u70 Z289 70)⟩,⟨Z1029,(R Z4733 u8 8),Z1029,Z1029⟩,⟨(R u101 (R u70 Z1935 70) 101),Z5552,(R u101 (R u70 Z1935 70) 101),(R u101 (R u70 Z1935 70) 101)⟩,⟨Z2780,Z6839,Z2780,Z2780⟩⟩,⟨⟨Z498,Z3866,Z498,Z498⟩,⟨Z1307,(R Z4874 u8 8),Z1307,Z1307⟩,⟨Z2170,Z5869,Z2170,Z2170⟩,⟨(R u121 Z2941 121),Z7147,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u46 Z684 46),Z4196,(R u46 Z684 46),(R u46 Z684 46)⟩,⟨(R u94 Z1534 94),Z5083,(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨(R u46 (R Z2355 u38 38) 46),Z6214,(R u46 (R Z2355 u38 38) 46),(R u46 (R Z2355 u38 38) 46)⟩,⟨Z3211,Z7312,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3469,(R Z7747 u128 128),(R u65 Z70 65)⟩,⟨(R u65 Z866 65),Z4544,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1814,Z5313,Z1814,Z1814⟩,⟨(R Z2616 u52 52),(R Z6704 u54 54),(R Z2616 u52 52),(R Z2616 u52 52)⟩⟩,⟨⟨Z334,Z3713,Z334,Z334⟩,⟨Z1095,(R Z4763 u8 8),Z1095,Z1095⟩,⟨(R u101 Z1986 101),Z5616,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨Z2813,Z6876,Z2813,Z2813⟩⟩,⟨⟨(R u91 Z544 91),(R Z3995 u8 8),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1379 91),Z4904,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2253 108),Z5992,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u121 Z2973 121),(R Z7185 u54 54),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z729,Z4272,Z729,Z729⟩,⟨(R u94 Z1550 94),Z5115,(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨Z2415,(R Z6282 u54 54),Z2415,Z2415⟩,⟨Z3265,Z7375,Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3525,(R Z7809 u54 54),(R u65 Z127 65)⟩,⟨Z929,Z4608,Z929,Z929⟩,⟨(R u108 Z1853 108),Z5414,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u116 Z2679 116),Z6749,(R u116 Z2679 116),(R u116 Z2679 116)⟩⟩,⟨⟨(R u70 Z392 70),Z3756,(R u70 Z392 70),(R u70 Z392 70)⟩,⟨Z1193,(R Z4790 u8 8),Z1193,Z1193⟩,⟨Z2054,Z5721,Z2054,Z2054⟩,⟨Z2850,Z7054,Z2850,Z2850⟩⟩,⟨⟨(R Z590 u44 44),Z4063,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u27 Z1396 27),Z4937,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2269 108),Z6112,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7213,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z765,Z4336,Z765,Z765⟩,⟨(R u91 Z1590 91),Z5148,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u46 Z2439 46),(R Z6340 u54 54),(R u46 Z2439 46),(R u46 Z2439 46)⟩,⟨Z3281,Z7448,Z3281,Z3281⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3382,Z7523,(R u1 Z16 1)⟩,⟨(R Z802 u8 8),Z4420,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5185,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u121 Z2532 121),(R Z6558 u54 54),(R u121 Z2532 121),(R u121 Z2532 121)⟩⟩,⟨⟨Z185,Z3613,Z185,Z185⟩,⟨(R u91 Z982 91),Z4688,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1890 101),Z5492,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2700,Z6785,Z2700,Z2700⟩⟩,⟨⟨Z471,Z3837,Z471,Z471⟩,⟨(R u24 (R Z1225 u8 8) 24),(R Z4847 u8 8),(R u24 (R Z1225 u8 8) 24),(R u24 (R Z1225 u8 8) 24)⟩,⟨Z2117,Z5798,Z2117,Z2117⟩,⟨(R u57 Z2924 57),(R Z7094 u128 128),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R Z640 u5 5),Z4148,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u21 Z1461 21),Z5060,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R u46 Z2332 46),Z6177,(R u46 Z2332 46),(R u46 Z2332 46)⟩,⟨(R u121 Z3138 121),(R Z7290 u54 54),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3439,(R Z7560 u128 128),(R u1 Z39 1)⟩,⟨Z820,Z4492,Z820,Z820⟩,⟨Z1765,Z5248,Z1765,Z1765⟩,⟨(R u116 Z2581 116),(R Z6617 u54 54),(R u116 Z2581 116),(R u116 Z2581 116)⟩⟩,⟨⟨(R u70 (R Z296 u69 69) 70),Z3665,(R u70 (R Z296 u69 69) 70),(R u70 (R Z296 u69 69) 70)⟩,⟨(R Z1036 u88 88),(R Z4740 u8 8),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1958,Z5570,Z1958,Z1958⟩,⟨Z2795,Z6846,Z2795,Z2795⟩⟩,⟨⟨Z506,Z3875,Z506,Z506⟩,⟨(R u94 Z1345 94),(R Z4881 u8 8),(R u94 Z1345 94),(R u94 Z1345 94)⟩,⟨(R Z2191 u44 44),Z5923,(R Z2191 u44 44),(R Z2191 u44 44)⟩,⟨(R u121 Z2945 121),(R Z7164 u54 54),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u94 Z700 94),Z4220,(R u94 Z700 94),(R u94 Z700 94)⟩,⟨(R u94 Z1538 94),Z5095,(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨Z2388,(R Z6224 u54 54),Z2388,Z2388⟩,⟨Z3225,Z7354,Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3475,(R Z7766 u54 54),(R u1 Z90 1)⟩,⟨Z885,Z4560,Z885,Z885⟩,⟨Z1819,Z5339,Z1819,Z1819⟩,⟨(R u116 Z2623 116),Z6731,(R u116 Z2623 116),(R u116 Z2623 116)⟩⟩,⟨⟨(R Z347 u69 69),Z3721,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u70 Z1140 70),(R Z4771 u8 8),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R u101 Z1996 101),Z5666,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2827,(R Z6883 u128 128),Z2827,Z2827⟩⟩,⟨⟨(R u91 Z554 91),(R Z4008 u8 8),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1383 91),Z4909,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2257 108),Z5998,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u121 Z2977 121),Z7192,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z747,Z4288,Z747,Z747⟩,⟨(R u27 Z1554 27),Z5124,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2424,Z6296,Z2424,Z2424⟩,⟨Z3269,(R Z7391 u128 128),Z3269,Z3269⟩⟩⟩,⟨⟨⟨Z141,Z3563,(R (R Z7816 u54 54) u128 128),Z141⟩,⟨Z933,Z4624,Z933,Z933⟩,⟨Z1857,Z5422,Z1857,Z1857⟩,⟨(R u116 Z2684 116),Z6756,(R u116 Z2684 116),(R u116 Z2684 116)⟩⟩,⟨⟨Z406,Z3776,Z406,Z406⟩,⟨(R (R Z1197 u85 85) u88 88),(R Z4798 u8 8),(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨Z2058,Z5737,Z2058,Z2058⟩,⟨Z2856,Z7063,Z2856,Z2856⟩⟩,⟨⟨Z596,Z4076,Z596,Z596⟩,⟨(R u27 Z1400 27),Z4972,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2273 108),Z6130,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R (R Z3073 u44 44) u52 52),Z7252,(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨Z772,Z4360,Z772,Z772⟩,⟨(R u91 Z1597 91),Z5158,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u46 Z2449 46),Z6364,(R u46 Z2449 46),(R u46 Z2449 46)⟩,⟨Z3317,Z7453,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3388,(R Z7530 u128 128),(R u65 Z21 65)⟩,⟨Z807,Z4436,Z807,Z807⟩,⟨Z1726,Z5190,Z1726,Z1726⟩,⟨Z2561,Z6564,Z2561,Z2561⟩⟩,⟨⟨Z190,Z3635,Z190,Z190⟩,⟨(R u24 Z1000 24),Z4704,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u101 Z1895 101),Z5515,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u37 (R u21 Z2719 21) 37),(R Z6792 u128 128),(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩⟩,⟨⟨Z478,Z3854,Z478,Z478⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z4857 u8 8),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2141 u44 44),Z5839,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u121 Z2931 121),(R Z7134 u54 54),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z666 u69 69),Z4164,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u94 Z1483 94),Z5068,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u46 Z2342 46),Z6194,(R u46 Z2342 46),(R u46 Z2342 46)⟩,⟨(R u121 Z3149 121),Z7297,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3446,Z7733,(R u70 (R u65 Z62 65) 70)⟩,⟨Z824,Z4512,Z824,Z824⟩,⟨Z1785,Z5255,Z1785,Z1785⟩,⟨Z2585,Z6622,Z2585,Z2585⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3689,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R u21 Z1053 21),(R Z4751 u8 8),(R u21 Z1053 21),(R u21 Z1053 21)⟩,⟨(R u37 Z1962 37),Z5588,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2802,(R Z6853 u54 54),Z2802,Z2802⟩⟩,⟨⟨Z510,Z3881,Z510,Z510⟩,⟨(R u94 Z1352 94),(R Z4886 u8 8),(R u94 Z1352 94),(R u94 Z1352 94)⟩,⟨(R u108 Z2197 108),Z5963,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u57 Z2949 57),(R (R Z7171 u54 54) u128 128),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u70 Z708 70),Z4240,(R u70 Z708 70),(R u70 Z708 70)⟩,⟨(R u94 Z1542 94),Z5106,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨Z2401,Z6234,Z2401,Z2401⟩,⟨Z3251,(R Z7361 u128 128),Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3495,(R Z7773 u54 54),(R u1 Z101 1)⟩,⟨Z898,Z4576,Z898,Z898⟩,⟨(R (R Z1842 u44 44) u52 52),Z5358,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨Z2632,Z6738,Z2632,Z2632⟩⟩,⟨⟨(R Z352 u69 69),Z3743,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u24 (R u21 Z1150 21) 24),(R Z4777 u8 8),(R u24 (R u21 Z1150 21) 24),(R u24 (R u21 Z1150 21) 24)⟩,⟨(R u101 Z2000 101),Z5689,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2832,Z7043,Z2832,Z2832⟩⟩,⟨⟨Z565,(R Z4028 u8 8),Z565,Z565⟩,⟨(R u91 Z1388 91),Z4914,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2261 108),(R Z6018 u54 54),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u121 Z2981 121),(R Z7199 u54 54),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z754,Z4304,Z754,Z754⟩,⟨(R u27 Z1565 27),Z5130,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2430,Z6314,Z2430,Z2430⟩,⟨Z3273,Z7402,Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3569,(R Z7848 u128 128),(R Z163 u8 8)⟩,⟨(R u27 Z941 27),Z4644,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u116 (R u108 Z1861 108) 116),Z5428,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨(R u116 Z2688 116),(R Z6763 u128 128),(R u116 Z2688 116),(R u116 Z2688 116)⟩⟩,⟨⟨(R u1 Z424 1),Z3786,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u24 Z1202 24),(R Z4815 u8 8),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2062,Z5750,Z2062,Z2062⟩,⟨Z2867,Z7072,Z2867,Z2867⟩⟩,⟨⟨Z603,Z4096,Z603,Z603⟩,⟨(R u27 Z1404 27),Z4980,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u46 (R u37 Z2278 37) 46),Z6140,(R u46 (R u37 Z2278 37) 46),(R u46 (R u37 Z2278 37) 46)⟩,⟨(R u116 (R u108 Z3092 108) 116),Z7257,(R u116 (R u108 Z3092 108) 116),(R u116 (R u108 Z3092 108) 116)⟩⟩,⟨⟨Z777,Z4376,Z777,Z777⟩,⟨(R u24 Z1615 24),Z5163,(R u24 Z1615 24),(R u24 Z1615 24)⟩,⟨(R u108 Z2466 108),(R Z6389 u54 54),(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨Z3326,(R Z7460 u128 128),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3413,Z7537,(R u65 Z26 65)⟩,⟨Z811,Z4456,Z811,Z811⟩,⟨(R Z1735 u38 38),Z5215,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u116 Z2570 116),Z6572,(R u116 Z2570 116),(R u116 Z2570 116)⟩⟩,⟨⟨(R u70 Z284 70),Z3642,(R u70 Z284 70),(R u70 Z284 70)⟩,⟨(R Z1013 u52 52),Z4720,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u101 Z1901 101),Z5538,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u101 Z2734 101),Z6801,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z484,Z3861,Z484,Z484⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z4864 u8 8),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2157 108),Z5849,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z2935 121),Z7140,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z671,Z4180,Z671,Z671⟩,⟨(R u94 Z1529 94),Z5076,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u46 (R Z2351 u38 38) 46),Z6201,(R u46 (R Z2351 u38 38) 46),(R u46 (R Z2351 u38 38) 46)⟩,⟨(R (R Z3180 u30 30) u54 54),(R Z7304 u54 54),(R (R Z3180 u30 30) u54 54),(R (R Z3180 u30 30) u54 54)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3460,(R Z7740 u128 128),(R u70 (R u65 Z66 65) 70)⟩,⟨Z829,Z4528,Z829,Z829⟩,⟨Z1791,Z5285,Z1791,Z1791⟩,⟨Z2594,(R Z6678 u54 54),Z2594,Z2594⟩⟩,⟨⟨(R Z326 u5 5),Z3694,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u21 (R Z1065 u5 5) 21),(R Z4756 u8 8),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u37 Z1972 37),Z5593,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2806,(R Z6860 u54 54),Z2806,Z2806⟩⟩,⟨⟨(R u27 Z522 27),(R Z3980 u8 8),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1365 27),(R Z4898 u8 8),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2222,Z5972,Z2222,Z2222⟩,⟨(R u57 Z2953 57),Z7178,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z724,Z4256,Z724,Z724⟩,⟨(R u94 Z1546 94),Z5110,(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨Z2407,Z6258,Z2407,Z2407⟩,⟨(R Z3259 u128 128),Z7368,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3517,Z7789,(R u65 Z117 65)⟩,⟨Z908,Z4592,Z908,Z908⟩,⟨(R u108 Z1849 108),Z5388,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u116 Z2675 116),(R Z6745 u54 54),(R u116 Z2675 116),(R u116 Z2675 116)⟩⟩,⟨⟨Z384,Z3750,Z384,Z384⟩,⟨(R u24 Z1157 24),(R Z4784 u8 8),(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨(R (R Z2034 u8 8) u38 38),Z5699,(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,⟨Z2838,(R Z7050 u54 54),Z2838,Z2838⟩⟩,⟨⟨Z582,(R Z4044 u8 8),Z582,Z582⟩,⟨(R u91 Z1392 91),Z4919,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2265 108),(R Z6026 u128 128),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7206,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z760,Z4316,Z760,Z760⟩,⟨(R u91 Z1580 91),Z5135,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2434,Z6320,Z2434,Z2434⟩,⟨Z3277,Z7409,Z3277,Z3277⟩⟩⟩,⟨⟨⟨Z172,Z3575,Z172,Z172⟩,⟨(R u91 Z964 91),Z4659,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 Z1878 37),Z5457,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R u116 Z2692 116),Z6770,(R u116 Z2692 116),(R u116 Z2692 116)⟩⟩,⟨⟨(R u65 Z441 65),Z3792,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u24 Z1210 24),(R Z4819 u8 8),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R u57 Z2074 57),Z5769,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u116 Z2886 116),(R Z7079 u54 54),(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨(R u108 Z607 108),Z4116,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u91 Z1424 91),Z4996,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u37 Z2291 37),(R Z6159 u54 54),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 Z3110 57),(R Z7264 u128 128),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z783,Z4392,Z783,Z783⟩,⟨(R u94 Z1635 94),Z5171,(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨(R (R Z2485 u110 110) u128 128),Z6394,(R (R Z2485 u110 110) u128 128),(R (R Z2485 u110 110) u128 128)⟩,⟨Z3339,(R Z7467 u128 128),Z3339,Z3339⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3355,(R (R Z7487 u54 54) u128 128),(R u1 Z10 1)⟩,⟨(R Z798 u8 8),Z4408,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5178,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u121 Z2519 121),Z6540,(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩,⟨⟨Z181,Z3591,Z181,Z181⟩,⟨(R u91 Z977 91),Z4676,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1885 37),Z5481,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u116 Z2697 116),Z6779,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨Z462,Z3830,Z462,Z462⟩,⟨(R u24 (R Z1222 u8 8) 24),(R Z4840 u8 8),(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨(R u121 Z2102 121),Z5785,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2915 57),Z7090,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z612,Z4136,Z612,Z612⟩,⟨(R u91 Z1429 91),Z5034,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u101 Z2322 101),(R Z6168 u128 128),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z3132 121),(R Z7284 u54 54),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3433,(R Z7545 u128 128),(R (R u65 Z34 65) u69 69)⟩,⟨Z817,Z4476,Z817,Z817⟩,⟨Z1761,Z5235,Z1761,Z1761⟩,⟨(R u116 Z2578 116),Z6594,(R u116 Z2578 116),(R u116 Z2578 116)⟩⟩,⟨⟨(R u70 Z293 70),Z3658,(R u70 Z293 70),(R u70 Z293 70)⟩,⟨(R u116 Z1030 116),(R Z4735 u8 8),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u101 Z1937 101),Z5553,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2790,Z6840,Z2790,Z2790⟩⟩,⟨⟨Z499,Z3868,Z499,Z499⟩,⟨(R Z1329 u30 30),(R Z4876 u8 8),(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨Z2181,Z5870,Z2181,Z2181⟩,⟨(R u121 Z2942 121),(R Z7149 u54 54),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R Z692 u6 6) u30 30),Z4200,(R (R Z692 u6 6) u30 30),(R (R Z692 u6 6) u30 30)⟩,⟨(R u94 Z1535 94),Z5086,(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨Z2382,(R Z6221 u54 54),Z2382,Z2382⟩,⟨Z3219,Z7315,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3470,(R Z7760 u54 54),(R u65 Z71 65)⟩,⟨(R u65 Z872 65),Z4548,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1815,Z5320,Z1815,Z1815⟩,⟨(R Z2618 u52 52),(R (R Z6706 u54 54) u128 128),(R Z2618 u52 52),(R Z2618 u52 52)⟩⟩,⟨⟨Z335,Z3716,Z335,Z335⟩,⟨(R u24 (R u21 Z1096 21) 24),(R Z4765 u8 8),(R u24 (R u21 Z1096 21) 24),(R u24 (R u21 Z1096 21) 24)⟩,⟨(R u101 Z1987 101),Z5630,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨Z2815,(R Z6877 u128 128),Z2815,Z2815⟩⟩,⟨⟨(R u91 Z546 91),(R Z3996 u8 8),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1380 91),Z4905,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2254 108),Z5993,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u121 Z2974 121),Z7186,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z732,Z4276,Z732,Z732⟩,⟨(R u94 Z1551 94),Z5116,(R u94 Z1551 94),(R u94 Z1551 94)⟩,⟨Z2416,(R Z6284 u54 54),Z2416,Z2416⟩,⟨Z3266,(R Z7376 u128 128),Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3545,Z7810,(R u65 Z129 65)⟩,⟨Z930,Z4612,Z930,Z930⟩,⟨(R u116 Z1854 116),Z5418,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u116 Z2680 116),Z6750,(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨(R u70 Z394 70),Z3757,(R u70 Z394 70),(R u70 Z394 70)⟩,⟨Z1194,(R Z4791 u8 8),Z1194,Z1194⟩,⟨Z2055,Z5734,Z2055,Z2055⟩,⟨Z2853,Z7058,Z2853,Z2853⟩⟩,⟨⟨Z592,Z4064,Z592,Z592⟩,⟨(R u27 Z1397 27),Z4940,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2270 108),Z6113,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7214 u128 128),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z768,Z4344,Z768,Z768⟩,⟨(R u91 Z1591 91),Z5150,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2443,Z6342,Z2443,Z2443⟩,⟨Z3282,(R Z7450 u54 54),Z3282,Z3282⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3384,Z7526,(R u1 Z17 1)⟩,⟨(R Z803 u8 8),Z4424,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5187,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2537,(R Z6559 u54 54),Z2537,Z2537⟩⟩,⟨⟨Z186,Z3620,Z186,Z186⟩,⟨Z989,Z4692,Z989,Z989⟩,⟨(R u101 Z1891 101),Z5493,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u37 Z2712 37),Z6788,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z472,Z3839,Z472,Z472⟩,⟨(R u24 (R Z1226 u8 8) 24),(R Z4850 u8 8),(R u24 (R Z1226 u8 8) 24),(R u24 (R Z1226 u8 8) 24)⟩,⟨(R u46 Z2122 46),Z5805,(R u46 Z2122 46),(R u46 Z2122 46)⟩,⟨(R u57 Z2926 57),Z7128,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z643 u5 5),Z4152,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u21 Z1467 21),Z5061,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨(R u46 Z2335 46),Z6178,(R u46 Z2335 46),(R u46 Z2335 46)⟩,⟨(R u121 Z3142 121),(R (R Z7291 u54 54) u128 128),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3441,(R Z7564 u54 54),(R u1 Z43 1)⟩,⟨Z821,Z4500,Z821,Z821⟩,⟨Z1770,Z5251,Z1770,Z1770⟩,⟨(R u116 Z2582 116),(R Z6618 u54 54),(R u116 Z2582 116),(R u116 Z2582 116)⟩⟩,⟨⟨(R u70 (R Z297 u69 69) 70),Z3666,(R u70 (R Z297 u69 69) 70),(R u70 (R Z297 u69 69) 70)⟩,⟨(R u21 Z1044 21),(R Z4741 u8 8),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u37 Z1959 37),Z5572,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2797,(R Z6847 u128 128),Z2797,Z2797⟩⟩,⟨⟨Z507,Z3876,Z507,Z507⟩,⟨Z1347,(R Z4882 u8 8),Z1347,Z1347⟩,⟨(R Z2193 u44 44),(R Z5943 u54 54),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨Z2946,Z7165,Z2946,Z2946⟩⟩,⟨⟨(R u70 Z702 70),Z4224,(R u70 Z702 70),(R u70 Z702 70)⟩,⟨(R u94 Z1539 94),Z5100,(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨Z2389,Z6228,Z2389,Z2389⟩,⟨Z3231,Z7357,Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3488,(R (R Z7767 u54 54) u128 128),(R u1 Z91 1)⟩,⟨Z887,Z4564,Z887,Z887⟩,⟨Z1822,Z5340,Z1822,Z1822⟩,⟨(R u116 Z2626 116),Z6732,(R u116 Z2626 116),(R u116 Z2626 116)⟩⟩,⟨⟨(R Z348 u69 69),Z3722,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u94 (R u70 Z1141 70) 94),(R Z4772 u8 8),(R u94 (R u70 Z1141 70) 94),(R u94 (R u70 Z1141 70) 94)⟩,⟨(R u101 Z1997 101),Z5667,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2829,Z7037,Z2829,Z2829⟩⟩,⟨⟨(R u91 Z555 91),(R Z4012 u8 8),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1384 91),Z4910,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2258 108),Z6000,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u121 Z2978 121),Z7193,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z749,Z4292,Z749,Z749⟩,⟨(R u27 Z1559 27),Z5125,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2427,Z6310,Z2427,Z2427⟩,⟨Z3270,(R Z7395 u54 54),Z3270,Z3270⟩⟩⟩,⟨⟨⟨Z156,Z3564,(R Z7817 u128 128),Z156⟩,⟨Z934,Z4628,Z934,Z934⟩,⟨(R u116 (R u108 Z1858 108) 116),Z5424,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R u116 Z2685 116),Z6759,(R u116 Z2685 116),(R u116 Z2685 116)⟩⟩,⟨⟨(R u1 Z411 1),Z3780,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R (R Z1198 u85 85) u88 88),(R Z4800 u8 8),(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨Z2059,Z5747,Z2059,Z2059⟩,⟨Z2857,(R Z7065 u54 54),Z2857,Z2857⟩⟩,⟨⟨(R u108 Z598 108),Z4080,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u27 Z1401 27),Z4975,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2274 108),Z6134,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R Z3074 u52 52),(R Z7254 u54 54),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z773,Z4364,Z773,Z773⟩,⟨(R u91 Z1598 91),Z5159,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u46 Z2450 46),Z6366,(R u46 Z2450 46),(R u46 Z2450 46)⟩,⟨Z3319,Z7456,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3390,Z7531,(R u65 Z22 65)⟩,⟨Z808,Z4444,Z808,Z808⟩,⟨Z1732,Z5196,Z1732,Z1732⟩,⟨(R (R Z2562 u52 52) u54 54),(R Z6568 u128 128),(R (R Z2562 u52 52) u54 54),(R (R Z2562 u52 52) u54 54)⟩⟩,⟨⟨Z191,Z3637,Z191,Z191⟩,⟨(R u24 Z1001 24),Z4708,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u101 Z1896 101),Z5526,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u37 (R u21 Z2720 21) 37),Z6796,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨Z480,Z3858,Z480,Z480⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z4858 u8 8),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2145 108),Z5841,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 Z2932 121),Z7135,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z668 u69 69),Z4168,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R Z1499 u85 85),Z5072,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u46 Z2345 46),Z6197,(R u46 Z2345 46),(R u46 Z2345 46)⟩,⟨Z3155,Z7298,Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3447,Z7736,(R u65 Z63 65)⟩,⟨Z825,Z4516,Z825,Z825⟩,⟨Z1786,Z5256,Z1786,Z1786⟩,⟨Z2586,Z6624,Z2586,Z2586⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3690,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u21 Z1057 21),(R Z4752 u8 8),(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u37 Z1969 37),Z5589,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2803,Z6854,Z2803,Z2803⟩⟩,⟨⟨Z511,Z3883,Z511,Z511⟩,⟨Z1353,(R Z4887 u8 8),Z1353,Z1353⟩,⟨(R u108 Z2198 108),Z5964,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u57 Z2950 57),(R Z7172 u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u94 Z709 94),Z4244,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R u94 Z1543 94),Z5107,(R u94 Z1543 94),(R u94 Z1543 94)⟩,⟨Z2403,Z6236,Z2403,Z2403⟩,⟨Z3252,Z7362,Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3501,Z7774,(R u1 Z104 1)⟩,⟨Z901,Z4580,Z901,Z901⟩,⟨(R u108 Z1846 108),Z5366,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2639,Z6739,Z2639,Z2639⟩⟩,⟨⟨(R u70 Z380 70),Z3745,(R u70 Z380 70),(R u70 Z380 70)⟩,⟨(R u24 (R u21 Z1151 21) 24),(R Z4781 u8 8),(R u24 (R u21 Z1151 21) 24),(R u24 (R u21 Z1151 21) 24)⟩,⟨Z2011,Z5690,Z2011,Z2011⟩,⟨Z2833,Z7044,Z2833,Z2833⟩⟩,⟨⟨Z570,(R Z4032 u8 8),Z570,Z570⟩,⟨(R u91 Z1389 91),Z4915,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2262 108),(R Z6019 u54 54),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u121 Z2982 121),Z7200,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z755,Z4308,Z755,Z755⟩,⟨(R u27 Z1566 27),Z5131,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2431,Z6315,Z2431,Z2431⟩,⟨Z3274,Z7403,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3570,(R (R Z7852 u54 54) u128 128),(R Z164 u8 8)⟩,⟨(R u27 Z945 27),Z4648,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u108 Z1862 108),Z5429,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u116 Z2689 116),Z6764,(R u116 Z2689 116),(R u116 Z2689 116)⟩⟩,⟨⟨Z429,Z3787,Z429,Z429⟩,⟨(R u24 Z1203 24),(R Z4816 u8 8),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2063,Z5751,Z2063,Z2063⟩,⟨(R u24 Z2868 24),Z7073,(R u24 Z2868 24),(R u24 Z2868 24)⟩⟩,⟨⟨(R u108 Z604 108),Z4100,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u91 Z1421 91),Z4988,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u46 (R u37 Z2281 37) 46),Z6150,(R u46 (R u37 Z2281 37) 46),(R u46 (R u37 Z2281 37) 46)⟩,⟨(R u116 (R u108 Z3098 108) 116),Z7260,(R u116 (R u108 Z3098 108) 116),(R u116 (R u108 Z3098 108) 116)⟩⟩,⟨⟨Z778,Z4380,Z778,Z778⟩,⟨Z1616,Z5165,Z1616,Z1616⟩,⟨(R u108 Z2468 108),(R Z6390 u54 54),(R u108 Z2468 108),(R u108 Z2468 108)⟩,⟨Z3327,Z7463,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3415,(R Z7538 u128 128),(R u65 Z27 65)⟩,⟨Z812,Z4460,Z812,Z812⟩,⟨(R Z1737 u38 38),Z5221,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u116 Z2571 116),(R Z6589 u54 54),(R u116 Z2571 116),(R u116 Z2571 116)⟩⟩,⟨⟨(R u70 Z285 70),Z3644,(R u70 Z285 70),(R u70 Z285 70)⟩,⟨Z1018,Z4724,Z1018,Z1018⟩,⟨(R u101 (R Z1904 u69 69) 101),Z5544,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R u101 Z2738 101),(R Z6803 u54 54),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z485,Z3862,Z485,Z485⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z4865 u8 8),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2158 108),Z5850,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u121 Z2937 121),(R Z7142 u54 54),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z672,Z4184,Z672,Z672⟩,⟨(R u94 Z1530 94),Z5079,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u46 Z2352 46),Z6202,(R u46 Z2352 46),(R u46 Z2352 46)⟩,⟨(R u94 Z3193 94),Z7305,(R u94 Z3193 94),(R u94 Z3193 94)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3462,Z7743,(R u70 (R u65 Z67 65) 70)⟩,⟨Z830,Z4532,Z830,Z830⟩,⟨Z1811,Z5290,Z1811,Z1811⟩,⟨Z2606,(R Z6680 u54 54),Z2606,Z2606⟩⟩,⟨⟨Z331,Z3696,Z331,Z331⟩,⟨(R u21 (R Z1066 u5 5) 21),(R Z4759 u8 8),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u37 Z1973 37),Z5595,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2808,Z6861,Z2808,Z2808⟩⟩,⟨⟨(R u27 Z528 27),(R Z3984 u8 8),(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u27 Z1374 27),(R Z4901 u8 8),(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u108 Z2250 108),Z5974,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u57 Z2954 57),Z7179,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z725,Z4260,Z725,Z725⟩,⟨(R u94 Z1547 94),Z5112,(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨Z2411,Z6262,Z2411,Z2411⟩,⟨(R Z3260 u128 128),(R Z7369 u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3519,(R Z7794 u54 54),(R u65 Z118 65)⟩,⟨Z918,Z4596,Z918,Z918⟩,⟨(R u116 Z1850 116),Z5399,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u116 Z2676 116),Z6746,(R u116 Z2676 116),(R u116 Z2676 116)⟩⟩,⟨⟨Z386,Z3752,Z386,Z386⟩,⟨(R u24 Z1158 24),(R Z4785 u8 8),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R (R Z2035 u8 8) u38 38),Z5700,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨Z2839,Z7051,Z2839,Z2839⟩⟩,⟨⟨Z586,(R Z4048 u8 8),Z586,Z586⟩,⟨(R u91 Z1393 91),Z4925,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2266 108),Z6102,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7207,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z761,Z4320,Z761,Z761⟩,⟨(R u91 Z1584 91),Z5136,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2435,(R Z6337 u54 54),Z2435,Z2435⟩,⟨Z3278,(R Z7410 u128 128),Z3278,Z3278⟩⟩⟩,⟨⟨⟨Z174,Z3577,Z174,Z174⟩,⟨(R u91 Z967 91),Z4660,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1879 37),Z5466,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u116 Z2693 116),Z6771,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u65 Z443 65),Z3820,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u24 Z1212 24),(R Z4821 u8 8),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2086,Z5770,Z2086,Z2086⟩,⟨Z2888,Z7080,Z2888,Z2888⟩⟩,⟨⟨Z608,Z4120,Z608,Z608⟩,⟨(R u91 Z1425 91),Z4999,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u101 Z2313 101),(R Z6160 u54 54),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z3112 57),Z7267,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z784,Z4396,Z784,Z784⟩,⟨(R u94 Z1644 94),Z5172,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R u57 Z2490 57),(R Z6398 u128 128),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3341,(R Z7480 u54 54),Z3341,Z3341⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39929 ok39929)
