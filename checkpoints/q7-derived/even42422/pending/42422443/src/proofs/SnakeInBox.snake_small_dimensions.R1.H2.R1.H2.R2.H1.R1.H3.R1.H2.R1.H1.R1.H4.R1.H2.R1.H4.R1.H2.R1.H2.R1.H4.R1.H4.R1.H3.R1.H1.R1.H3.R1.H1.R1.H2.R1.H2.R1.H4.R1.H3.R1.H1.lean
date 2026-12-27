import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1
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
private def s34283 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 141303956250849) (lf 792721500716531744) (lf 155653)) (node (lf 55528894308389) (lf 900827139401121836) (lf 55528894308389) (lf 55528894308389)) (node (lf 17114325167) (lf 7379562412976084877352) (lf 17114325167) (lf 17114325167)) (node (lf 59930162520101) (lf 12013142084) (lf 59930162520101) (lf 59930162520101))) (node (node (lf 918820095354028164) (lf 3391797) (lf 1153042462697816112) (lf 918820095354028164)) (node (lf 7181131823) (lf 1026927930309902400) (lf 7181131823) (lf 7181131823)) (node (lf 1695949) (lf 9372080991117006307372) (lf 1695949) (lf 1695949)) (node (lf 68726792478821) (lf 8117288045344570212364) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 1253401) (lf 3244397) (lf 1253401) (lf 1253401)) (node (lf 97318524526761) (lf 1144046259834699888) (lf 97318524526761) (lf 97318524526761)) (node (lf 121510330785941) (lf 9298185950421209350228) (lf 121510330785941) (lf 121510330785941)) (node (lf 17248952557) (lf 84667764260878) (lf 17248952557) (lf 17248952557))) (node (node (lf 14832345229) (lf 954848892238331932) (lf 14832345229) (lf 14832345229)) (node (lf 8120639529) (lf 9150539909450900865052) (lf 8120639529) (lf 8120639529)) (node (lf 105181121531399715726983196) (lf 5369126926) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 16980599003) (lf 8781343814799604269076) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 1597575) (lf 3383707) (lf 1062937480238071840) (lf 1597575)) (node (lf 6641602578041397330052) (lf 878300895061114926) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 141300197744801) (lf 8265105207707556298792) (lf 141300197744801) (lf 141300197744801)) (node (lf 13208400242012121219110) (lf 135805658841168) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 5436088333) (lf 3440961) (lf 140753326932036) (lf 5436088333)) (node (lf 59926403915789) (lf 1144024265844047944) (lf 59926403915789) (lf 59926403915789)) (node (lf 5436448837) (lf 9298194936729743179822) (lf 5436448837) (lf 5436448837)) (node (lf 132507057823917) (lf 792710505600253964) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 50029859676187) (lf 3375481) (lf 50029859676187) (lf 50029859676187)) (node (lf 434227) (lf 8855148809891132719132) (lf 434227) (lf 434227)) (node (lf 1108003719927611542) (lf 9372081032898448162936) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2056403) (lf 90164517175310) (lf 2056403) (lf 2056403))) (node (node (lf 122606218076311) (lf 783713205909569566) (lf 122606218076311) (lf 122606218076311)) (node (lf 12819325083) (lf 9372026939125384740892) (lf 12819325083) (lf 12819325083)) (node (lf 69825498701911) (lf 806241100255068180) (lf 69825498701911) (lf 69825498701911)) (node (lf 139105067180253) (lf 8781442893991406600212) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 1351813) (lf 3326229) (lf 90165322743844) (lf 1351813)) (node (lf 15503515811) (lf 1135014320159031342) (lf 15503515811) (lf 15503515811)) (node (lf 1630403) (lf 7822257251347178405932) (lf 1630403) (lf 1630403)) (node (lf 16711999689) (lf 891789696731037708) (lf 16711999689) (lf 16711999689))) (node (node (lf 46732801155093) (lf 3195211) (lf 140753326932048) (lf 46732801155093)) (node (lf 7449485359) (lf 1008923977362178134) (lf 7449485359) (lf 7449485359)) (node (lf 7449747535) (lf 9298239979323086733370) (lf 7449747535) (lf 7449747535)) (node (lf 69826438291535) (lf 8781541968785162420236) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 18143888236557) (lf 3408255) (lf 18143888236557) (lf 18143888236557)) (node (lf 16443154597) (lf 6862963500321660567580) (lf 16443154597) (lf 16443154597)) (node (lf 8120967241) (lf 135799081828364) (lf 8120967241) (lf 8120967241)) (node (lf 16980582645) (lf 108856349327374) (lf 16980582645) (lf 16980582645))) (node (node (lf 4362346525) (lf 1116999920575774750) (lf 4362346525) (lf 4362346525)) (node (lf 16980123829) (lf 8855392005370522796062) (lf 16980123829) (lf 16980123829)) (node (lf 9371954918371161129118) (lf 98417028661280) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 14093884496544902529086) (lf 720660608143589402) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 13490266265) (lf 3326245) (lf 1071953475719954480) (lf 13490266265)) (node (lf 11879653543) (lf 954870335869190202) (lf 11879653543) (lf 11879653543)) (node (lf 127008023044231) (lf 9298113870836938735660) (lf 127008023044231) (lf 127008023044231)) (node (lf 1117024664419893416) (lf 8781316788803793485836) (lf 1117024664419893416) (lf 1117024664419893416))) (node (node (lf 7822230218758660702340) (lf 3277149) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 62125695688749) (lf 1035953267949748324) (lf 62125695688749) (lf 62125695688749)) (node (lf 7583965257) (lf 9371954905720602493000) (lf 7583965257) (lf 7583965257)) (node (lf 9372026984762097385646) (lf 693635708220506126) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 121506840682651) (lf 1035935126880305176) (lf 121506840682651) (lf 121506840682651)) (node (lf 1466535) (lf 7379535384781250838556) (lf 1466535) (lf 1466535)) (node (lf 16846135515) (lf 140749501988876) (lf 16846135515) (lf 16846135515)) (node (lf 2023655) (lf 130849266335758) (lf 2023655) (lf 2023655))) (node (node (lf 8265006124671624773784) (lf 963877533915988008) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 4362592303) (lf 7822203205952626606120) (lf 4362592303) (lf 4362592303)) (node (lf 141302345490593) (lf 98417297195044) (lf 141302345490593) (lf 141302345490593)) (node (lf 141304359002361) (lf 990876586591420442) (lf 141304359002361) (lf 141304359002361))))) (node (node (node (node (lf 548871) (lf 9482770506747171700960) (lf 8781442900588476366880) (lf 548871)) (node (lf 88255274378863047984037892) (lf 1008913530458210348) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 35737953509409) (lf 9298023796645367906344) (lf 35737953509409) (lf 35737953509409)) (node (lf 13134604257418382426180) (lf 130853897093188) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 2080497671) (lf 3522869) (lf 8781713125362212110384) (lf 2080497671)) (node (lf 1342130966965354530) (lf 1135014321366990912) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 1679499) (lf 9297996778346138517550) (lf 1679499) (lf 1679499)) (node (lf 62129722662957) (lf 1153009474932572172) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 10330428900450345598996) (lf 3285391) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 132503030849705) (lf 1144052856904466556) (lf 132503030849705) (lf 132503030849705)) (node (lf 1098999269653364884) (lf 9298239993616737894484) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1153054011731837104) (lf 140747823333390) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 52229017165851) (lf 1008913529384468508) (lf 52229017165851) (lf 52229017165851)) (node (lf 12416622745) (lf 9298122869240100470812) (lf 12416622745) (lf 12416622745)) (node (lf 123709890978005) (lf 120958292295694) (lf 123709890978005) (lf 123709890978005)) (node (lf 9372081034554964132026) (lf 7305631310497920057364) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 1597587) (lf 3260685) (lf 8707854082677108604960) (lf 1597587)) (node (lf 8412526040113556504708) (lf 954870335063883822) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 17248559281) (lf 8855464068462118993960) (lf 17248559281) (lf 17248559281)) (node (lf 15504007335) (lf 1071977664975962163) (lf 15504007335) (lf 15504007335))) (node (node (lf 1225023082331373582) (lf 3547567) (lf 1071965570347958342) (lf 1225023082331373582)) (node (lf 130304007577765) (lf 1008922874092453972) (lf 130304007577765) (lf 130304007577765)) (node (lf 6241755205) (lf 9371846808334429126708) (lf 6241755205) (lf 6241755205)) (node (lf 8855504637150434525356) (lf 8781442889593360089100) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 50031738707987) (lf 3473785) (lf 50031738707987) (lf 50031738707987)) (node (lf 1482931) (lf 6641584557038233780252) (lf 1482931) (lf 1482931)) (node (lf 5839167561) (lf 135799081385996) (lf 5839167561) (lf 5839167561)) (node (lf 1728691) (lf 999889283538255886) (lf 1728691) (lf 1728691))) (node (node (lf 8191210140627843104918) (lf 864777999202385950) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12953542837) (lf 6346436652957855711262) (lf 12953542837) (lf 12953542837)) (node (lf 105785658228184424664186958) (lf 1071955127537877012) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 141304224719069) (lf 140747421024276) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1105927) (lf 3162395) (lf 990882084149657636) (lf 1105927)) (node (lf 8486285992611741450374) (lf 900827139937992756) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 55530236715013) (lf 9371783753541599313964) (lf 55530236715013) (lf 55530236715013)) (node (lf 16175112361) (lf 1062926485121253388) (lf 16175112361) (lf 16175112361))) (node (node (lf 83418980840616371656237074) (lf 3342667) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 91277957943850287122137102) (lf 1080981571400237142) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5302181903) (lf 8412670166292385923136) (lf 5302181903) (lf 5302181903)) (node (lf 110620845065368920025317422) (lf 1062926485121794060) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 51129237069837) (lf 125353654517827) (lf 51129237069837) (lf 51129237069837)) (node (lf 466983) (lf 8264916049926136627228) (lf 466983) (lf 466983)) (node (lf 12691900401952093700120) (lf 98415686582284) (lf 12691900401952093700120) (lf 12691900401952093700120)) (node (lf 16980549861) (lf 129749620391950) (lf 16980549861) (lf 16980549861))) (node (node (lf 53330676293657) (lf 774711504212951080) (lf 53330676293657) (lf 53330676293657)) (node (lf 12148121757) (lf 9298194927933650157598) (lf 12148121757) (lf 12148121757)) (node (lf 6510338141) (lf 98417028759584) (lf 6510338141) (lf 6510338141)) (node (lf 141304358985967) (lf 1153009475872096282) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 900812294652477572) (lf 3457321) (lf 8191246178216592326704) (lf 900812294652477572)) (node (lf 11879653541) (lf 1026927929907249210) (lf 11879653541) (lf 11879653541)) (node (lf 8486466157489704943750) (lf 9298122878036193493036) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7315742819) (lf 6493947545257412608012) (lf 7315742819) (lf 7315742819))) (node (node (lf 5838675991) (lf 3277151) (lf 5838675991) (lf 5838675991)) (node (lf 4362477615) (lf 1117018061242564708) (lf 4362477615) (lf 4362477615)) (node (lf 5839167571) (lf 9372026963314640552008) (lf 5839167571) (lf 5839167571)) (node (lf 62129856946225) (lf 81368424022030) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10537361549) (lf 1135014318682636312) (lf 10537361549) (lf 10537361549)) (node (lf 2023615) (lf 9297996768450533867548) (lf 2023615) (lf 2023615)) (node (lf 14698569883) (lf 135800423710734) (lf 14698569883) (lf 14698569883)) (node (lf 17249018101) (lf 140752253059086) (lf 17249018101) (lf 17249018101))) (node (node (lf 1335331) (lf 1035935127954047016) (lf 1335331) (lf 1335331)) (node (lf 4228341791) (lf 6862999535715749363752) (lf 4228341791) (lf 4228341791)) (node (lf 1153045214564941984) (lf 891811144321777712) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 141304358969585) (lf 999883785980477466) (lf 141304358969585) (lf 141304358969585))))) (node (node (node (node (lf 1106053) (lf 9482770504547611443392) (lf 990879885126303776) (lf 1106053)) (node (lf 125906229436579) (lf 1080958477897957420) (lf 125906229436579) (lf 125906229436579)) (node (lf 1441187619047604256) (lf 7896161319033439420456) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15369789605) (lf 1071965574978715718) (lf 15369789605) (lf 15369789605))) (node (node (lf 9961593105864873598982) (lf 3359035) (lf 120952453726276) (lf 9961593105864873598982)) (node (lf 3288702989) (lf 1008916280780783688) (lf 3288702989) (lf 3288702989)) (node (lf 1695883) (lf 8265096203806836424750) (lf 1695883) (lf 1695883)) (node (lf 110016382146554406048989228) (lf 738667310071709708) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 10805780629) (lf 3457393) (lf 10805780629) (lf 10805780629)) (node (lf 132504104607913) (lf 6420178589958019465240) (lf 132504104607913) (lf 132504104607913)) (node (lf 1761367) (lf 9372081013107238862932) (lf 1761367) (lf 1761367)) (node (lf 2023669) (lf 891800691847462926) (lf 2023669) (lf 2023669))) (node (node (lf 86440483642843358226989070) (lf 1080971123422527516) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 16711688377) (lf 9298167905236374257692) (lf 16711688377) (lf 16711688377)) (node (lf 139103322218653) (lf 130849266098190) (lf 139103322218653) (lf 139103322218653)) (node (lf 1711436586065756268) (lf 1153009475469443092) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 1409392645) (lf 3211535) (lf 792723698934480932) (lf 1409392645)) (node (lf 6912548903) (lf 1026916381881040942) (lf 6912548903) (lf 6912548903)) (node (lf 141300197695649) (lf 9372062974519473537064) (lf 141300197695649) (lf 141300197695649)) (node (lf 9076870067985174806694) (lf 1071978769118249054) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10134659219) (lf 3260741) (lf 999920069864292432) (lf 10134659219)) (node (lf 11611185293) (lf 1035944471856726100) (lf 11611185293) (lf 11611185293)) (node (lf 6241755149) (lf 9371846811632964010042) (lf 6241755149) (lf 6241755149)) (node (lf 1957999) (lf 990868890010025996) (lf 1957999) (lf 1957999))) (node (node (lf 102815008792731) (lf 3375485) (lf 102815008792731) (lf 102815008792731)) (node (lf 1482805) (lf 7895963154052764991516) (lf 1482805) (lf 1482805)) (node (lf 6510272537) (lf 1112473779751305228) (lf 6510272537) (lf 6510272537)) (node (lf 8121131109) (lf 96761587040270) (lf 8121131109) (lf 8121131109))) (node (node (lf 1318945) (lf 963877533244899358) (lf 1318945) (lf 1318945)) (node (lf 12550840493) (lf 8264916051025648255006) (lf 12550840493) (lf 12550840493)) (node (lf 123710025162911) (lf 1112485875318915098) (lf 123710025162911) (lf 123710025162911)) (node (lf 17249050845) (lf 1071938082557263892) (lf 17249050845) (lf 17249050845)))) (node (node (node (lf 1237127) (lf 3293467) (lf 140748494864420) (lf 1237127)) (node (lf 10920724719606218145828) (lf 1026927929504596020) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 97926681115941660810297348) (lf 9150485875051465343020) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16712081609) (lf 5903624713299868942348) (lf 16712081609) (lf 16712081609))) (node (node (lf 99516071190675) (lf 3260753) (lf 99516071190675) (lf 99516071190675)) (node (lf 1071961176731410598) (lf 1026943869671735392) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14966972615) (lf 8265096218100487585864) (lf 14966972615) (lf 14966972615)) (node (lf 140203907735727) (lf 8707854071681992327180) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 51129237020685) (lf 878297595049787416) (lf 51129237020685) (lf 51129237020685)) (node (lf 319511) (lf 9150359765465805717532) (lf 319511) (lf 319511)) (node (lf 6241869907) (lf 1112510063635562508) (lf 6241869907) (lf 6241869907)) (node (lf 16443547829) (lf 990900775847247886) (lf 16443547829) (lf 16443547829))) (node (node (lf 123705863954589) (lf 810740296400142376) (lf 123705863954589) (lf 123705863954589)) (node (lf 864793395117523100) (lf 6862963506918730334248) (lf 864793395117523100) (lf 864793395117523100)) (node (lf 6510338081) (lf 1112511164489383968) (lf 6510338081) (lf 6510338081)) (node (lf 141304358887615) (lf 7305703371390492999706) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1269899) (lf 3244331) (lf 990888681219424304) (lf 1269899)) (node (lf 1384613) (lf 1135009370007896122) (lf 1384613) (lf 1384613)) (node (lf 5436416071) (lf 8855464070661142249516) (lf 5436416071) (lf 5436416071)) (node (lf 16040960235) (lf 8707556834106585333772) (lf 16040960235) (lf 16040960235))) (node (node (lf 10268893319) (lf 3309923) (lf 10268893319) (lf 10268893319)) (node (lf 62125695672361) (lf 1144039659006836836) (lf 62125695672361) (lf 62125695672361)) (node (lf 14295916691) (lf 8855401042256591503444) (lf 14295916691) (lf 14295916691)) (node (lf 1657386792661942320) (lf 999880487445102606) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 10805813397) (lf 878296495806578716) (lf 10805813397) (lf 10805813397)) (node (lf 9076653869361316282518) (lf 7822320292945868685340) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 68725718605853) (lf 98418102239246) (lf 68725718605853) (lf 68725718605853)) (node (lf 8523849851) (lf 1071986461069115406) (lf 8523849851) (lf 8523849851))) (node (node (lf 15235063971) (lf 1116999921246863400) (lf 15235063971) (lf 15235063971)) (node (lf 12953575611) (lf 9297969753449839362088) (lf 12953575611) (lf 12953575611)) (node (lf 6913040483) (lf 1112510066051481648) (lf 6913040483) (lf 6913040483)) (node (lf 141304358904001) (lf 8191345245313766752282) (lf 141304358904001) (lf 141304358904001))))) (node (node (node (node (lf 1597573) (lf 3293443) (lf 8117459193125526880288) (lf 1597573)) (node (lf 99517145063557) (lf 1135001673426501676) (lf 99517145063557) (lf 99517145063557)) (node (lf 12953575585) (lf 8855392010868080934952) (lf 12953575585) (lf 12953575585)) (node (lf 1099008066820260004) (lf 129754385449040) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 3288604687) (lf 3522875) (lf 17180524612) (lf 3288604687)) (node (lf 7315234829) (lf 1080973871060746312) (lf 7315234829) (lf 7315234829)) (node (lf 1794187) (lf 9298113871936450363438) (lf 1794187) (lf 1794187)) (node (lf 139104396091627) (lf 8781388846397831544844) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 828750302635278484) (lf 3424627) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1080969475564880044) (lf 9371846792941266337816) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 122609976631495) (lf 9298276029010826690656) (lf 122609976631495) (lf 122609976631495)) (node (lf 2056439) (lf 1062937480237678606) (lf 2056439) (lf 2056439))) (node (node (lf 105014166282395) (lf 1135014318951071772) (lf 105014166282395) (lf 105014166282395)) (node (lf 9150449853405299277976) (lf 9150620974244193681436) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 9298167940976811278492) (lf 806232304161914900) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 1711436585663037532) (lf 7305703368091958116372) (lf 1711436585663037532) (lf 1711436585663037532)))) (node (node (node (lf 4630683653) (lf 3457297) (lf 8191147092427720228900) (lf 4630683653)) (node (lf 11745435815) (lf 1080959575597277230) (lf 11745435815) (lf 11745435815)) (node (lf 565315) (lf 8264925065921484406828) (lf 565315) (lf 565315)) (node (lf 15504023721) (lf 720652908340822028) (lf 15504023721) (lf 15504023721))) (node (node (lf 7748434236364146507923) (lf 3211591) (lf 1062971565098647632) (lf 7748434236364146507923)) (node (lf 1062946280693858444) (lf 1117009268907638868) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 15906480269) (lf 9150539925943575281722) (lf 15906480269) (lf 15906480269)) (node (lf 62129856897071) (lf 140746884153356) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 8043618171440365453450) (lf 3473789) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12416622757) (lf 9150341751067296202780) (lf 12416622757) (lf 12416622757)) (node (lf 8120967253) (lf 1112479277309526028) (lf 8120967253) (lf 8120967253)) (node (lf 8389566549) (lf 999895880608120846) (lf 8389566549) (lf 8389566549))) (node (node (lf 4362346527) (lf 1035935127282958366) (lf 4362346527) (lf 4362346527)) (node (lf 16980074669) (lf 9371720695450234617886) (lf 16980074669) (lf 16980074669)) (node (lf 140202699579551) (lf 806234503990509600) (lf 140202699579551) (lf 140202699579551)) (node (lf 16980484317) (lf 6051252716781923729434) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 11342651527) (lf 3359007) (lf 96762392510512) (lf 11342651527)) (node (lf 1333096279248805924) (lf 1135014320561684532) (lf 1333096279248805924) (lf 1333096279248805924)) (node (lf 98531217821735768226848834) (lf 8412670155297269645356) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1117024664420122824) (lf 7305577262904345001996) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 117110136316053) (lf 3277145) (lf 117110136316053) (lf 117110136316053)) (node (lf 130854635823270) (lf 1117015865977405536) (lf 130854635823270) (lf 130854635823270)) (node (lf 7583965263) (lf 9371900862525073948744) (lf 7583965263) (lf 7583965263)) (node (lf 9372026984762366017742) (lf 1153043559793541132) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10478164982626875768844) (lf 963853892469833752) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1515687) (lf 7822203199355556839452) (lf 1515687) (lf 1515687)) (node (lf 8255168603) (lf 1112518859728715788) (lf 8255168603) (lf 8255168603)) (node (lf 974951) (lf 140750776483854) (lf 974951) (lf 974951))) (node (node (lf 123705863938201) (lf 878307491728326696) (lf 123705863938201) (lf 123705863938201)) (node (lf 1135009372759752860) (lf 9150359772062875484200) (lf 1135009372759752860) (lf 1135009372759752860)) (node (lf 53332555735073) (lf 140754065555488) (lf 53332555735073) (lf 53332555735073)) (node (lf 9445881521099734106302) (lf 8707655920994969059354) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 3020136461) (lf 3359023) (lf 140749300170800) (lf 3020136461)) (node (lf 1515689) (lf 954870336271843392) (lf 1515689) (lf 1515689)) (node (lf 876621) (lf 9150666019036560490540) (lf 876621) (lf 876621)) (node (lf 16846282987) (lf 6493974566855176880140) (lf 16846282987) (lf 16846282987))) (node (node (lf 10671546503) (lf 3408231) (lf 10671546503) (lf 10671546503)) (node (lf 62126769446953) (lf 1135033563021803622) (lf 62126769446953) (lf 62126769446953)) (node (lf 6241820741) (lf 8855446078252865290324) (lf 6241820741) (lf 6241820741)) (node (lf 132507192107185) (lf 738675003700232206) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 14832378013) (lf 864776894858919964) (lf 14832378013) (lf 14832378013)) (node (lf 8120639541) (lf 9371846795140289593372) (lf 8120639541) (lf 8120639541)) (node (lf 68725987057693) (lf 7986511886) (lf 68725987057693) (lf 68725987057693)) (node (lf 8523833403) (lf 6493947549655459119124) (lf 8523833403) (lf 8523833403))) (node (node (lf 29139809902627) (lf 878297596391964716) (lf 29139809902627) (lf 29139809902627)) (node (lf 12819325103) (lf 8264979106917989695528) (lf 12819325103) (lf 12819325103)) (node (lf 15369789603) (lf 1071953475719815216) (lf 15369789603) (lf 15369789603)) (node (lf 141304224751809) (lf 8117306070738196004896) (lf 141304224751809) (lf 141304224751809)))))) (node (node (node (node (node (lf 286725) (lf 141303956250817) (lf 8117360113933724549152) (lf 286725)) (node (lf 55528894341157) (lf 954857688331354156) (lf 55528894341157) (lf 55528894341157)) (node (lf 17114325151) (lf 7822284270745919422504) (lf 17114325151) (lf 17114325151)) (node (lf 64328745918533) (lf 16576544836) (lf 64328745918533) (lf 64328745918533))) (node (node (lf 918828891447050372) (lf 3424565) (lf 8707863098672456384560) (lf 918828891447050372)) (node (lf 1342104577880981538) (lf 1035935129564659776) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 1679555) (lf 7822230230848925761582) (lf 1679555) (lf 1679555)) (node (lf 59930565189677) (lf 8191075021639542636556) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 18143619768341) (lf 3309933) (lf 18143619768341) (lf 18143619768341)) (node (lf 106114751783085) (lf 1135043458626453624) (lf 106114751783085) (lf 106114751783085)) (node (lf 134705007206549) (lf 9150621005030519259220) (lf 134705007206549) (lf 134705007206549)) (node (lf 16175177905) (lf 990876586591076366) (lf 16175177905) (lf 16175177905))) (node (node (lf 8117288054694580748428) (lf 954870333855924252) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 8120639513) (lf 9298113862040845713436) (lf 8120639513) (lf 8120639513)) (node (lf 105181121531399715726917660) (lf 12013142030) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 16980598971) (lf 6051252713483388846100) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 1204363) (lf 3178765) (lf 1071944679627030560) (lf 1204363)) (node (lf 8412526040113757855906) (lf 878307492130979886) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12953526449) (lf 9150548923247225389096) (lf 12953526449) (lf 12953526449)) (node (lf 13208400238163494748198) (lf 17181335632) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 5436219405) (lf 3473729) (lf 990900775847329862) (lf 5436219405)) (node (lf 11068532859376786243596) (lf 1144024264971190339) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 6241787981) (lf 9298239972726016966702) (lf 6241787981) (lf 6241787981)) (node (lf 139104396091565) (lf 8117360102938608271372) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 50031738724379) (lf 3408249) (lf 50031738724379) (lf 50031738724379)) (node (lf 483379) (lf 9371657643955939688476) (lf 483379) (lf 483379)) (node (lf 1108007568553853078) (lf 98418102820912) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2056371) (lf 891802890870751246) (lf 2056371) (lf 2056371))) (node (node (lf 122608365592731) (lf 878297595452440606) (lf 122608365592731) (lf 122608365592731)) (node (lf 16845889723) (lf 9298275991627431346204) (lf 16845889723) (lf 16845889723)) (node (lf 53332690001951) (lf 1112485874916261908) (lf 53332690001951) (lf 53332690001951)) (node (lf 16980599021) (lf 1153018271562596372) (lf 16980599021) (lf 16980599021)))) (node (node (node (lf 10000375941) (lf 3375385) (lf 1062939679261229092) (lf 10000375941)) (node (lf 11745419399) (lf 1144021519413788718) (lf 11745419399) (lf 11745419399)) (node (lf 1728707) (lf 7896044227642150830124) (lf 1728707) (lf 1728707)) (node (lf 16711999657) (lf 76971182768140) (lf 16711999657) (lf 16711999657))) (node (node (lf 46732801187861) (lf 3244363) (lf 140753461166160) (lf 46732801187861)) (node (lf 61026184060943) (lf 1026938372113596502) (lf 61026184060943) (lf 61026184060943)) (node (lf 5436465167) (lf 9298276008120105762874) (lf 5436465167) (lf 5436465167)) (node (lf 69826438291503) (lf 1153030365653811212) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 51129505521691) (lf 3441023) (lf 51129505521691) (lf 51129505521691)) (node (lf 16443154581) (lf 7379472334386467536924) (lf 16443154581) (lf 16443154581)) (node (lf 6510157849) (lf 891811141905858572) (lf 6510157849) (lf 6510157849)) (node (lf 16712114405) (lf 5369266190) (lf 16712114405) (lf 16712114405))) (node (node (lf 6509830173) (lf 1134993976845107230) (lf 6509830173) (lf 6509830173)) (node (lf 12953428125) (lf 9298113863140357341214) (lf 12953428125) (lf 12953428125)) (node (lf 9371954918370892693662) (lf 135800424005664) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 14093884496544902398014) (lf 8117288053041151606810) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 92369178378372) (lf 3375401) (lf 140749300072496) (lf 92369178378372)) (node (lf 11879653543) (lf 1008908580441292858) (lf 11879653543) (lf 11879653543)) (node (lf 7896134315035445444742) (lf 9371900847131911159852) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1117024664285675688) (lf 1153002877862707212) (lf 1117024664285675688) (lf 1117024664285675688))) (node (node (lf 7822230220957683957892) (lf 3342685) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 35737416622121) (lf 1035953271707844708) (lf 35737416622121) (lf 35737416622121)) (node (lf 7584096337) (lf 9371972920119112007752) (lf 7584096337) (lf 7584096337)) (node (lf 9372022478413690945710) (lf 720657306387382286) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 86322065875085) (lf 1080971123154092056) (lf 86322065875085) (lf 86322065875085)) (node (lf 1466519) (lf 7822257242551085383708) (lf 1466519) (lf 1466519)) (node (lf 14832853147) (lf 140754065391628) (lf 14832853147) (lf 14832853147)) (node (lf 2023639) (lf 17180524558) (lf 2023639) (lf 2023639))) (node (node (lf 1008911880453079196) (lf 1008913530189774888) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 4362592287) (lf 8264925063722461151272) (lf 4362592287) (lf 4362592287)) (node (lf 141302345474209) (lf 135800692539428) (lf 141302345474209) (lf 141302345474209)) (node (lf 141304359002353) (lf 140747823677466) (lf 141304359002353) (lf 141304359002353))))) (node (node (node (node (lf 286739) (lf 9482770506747171700928) (lf 1153018272367902752) (lf 286739)) (node (lf 88255274414894044026257412) (lf 1026915282369413164) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 11806208975238511067168) (lf 9371810772940340330536) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 13134604257418382426148) (lf 135805658841156) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 3154239495) (lf 3359031) (lf 1153051258790969392) (lf 3154239495)) (node (lf 1342130966965370914) (lf 1144021520621748288) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 1695939) (lf 7822320302841473335342) (lf 1695939) (lf 1695939)) (node (lf 68727060930605) (lf 6493992581253686394892) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 88520954929301) (lf 3309935) (lf 88520954929301) (lf 88520954929301)) (node (lf 132504104607919) (lf 7822122132363240767512) (lf 132504104607919) (lf 132504104607919)) (node (lf 134154714497172) (lf 9372026969911710318676) (lf 134154714497172) (lf 134154714497172)) (node (lf 1007733) (lf 738678302235164686) (lf 1007733) (lf 1007733))) (node (node (lf 52229017165839) (lf 1026906486276390940) (lf 52229017165839) (lf 52229017165839)) (node (lf 16711622837) (lf 9371909845535072895004) (lf 16711622837) (lf 16711622837)) (node (lf 139103322218709) (lf 135804584968206) (lf 139103322218709) (lf 139103322218709)) (node (lf 2072701) (lf 720657309608706068) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1597603) (lf 3293453) (lf 8781641058972081029152) (lf 1597603)) (node (lf 8412526040113757855876) (lf 963877534318641198) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 17248559265) (lf 9298194933431208296488) (lf 17248559265) (lf 17248559265)) (node (lf 16040911047) (lf 1071977669606621276) (lf 16040911047) (lf 16040911047))) (node (node (lf 1225023082331373580) (lf 3178821) (lf 140750776565830) (lf 1225023082331373580)) (node (lf 11879686285) (lf 1008922877850550356) (lf 11879686285) (lf 11879686285)) (node (lf 7315497029) (lf 8855464075059188760628) (lf 7315497029) (lf 7315497029)) (node (lf 9298240007368015970476) (lf 1153018271025725452) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 10404368998033204142098) (lf 3539321) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1532083) (lf 6862945485923151052828) (lf 1532083) (lf 1532083)) (node (lf 8120885333) (lf 806225706555179020) (lf 8120885333) (lf 8120885333)) (node (lf 9224480056518695862450) (lf 1062939679260966926) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 999903581619609754) (lf 878307491057238046) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 12953542829) (lf 6420223629252828135454) (lf 12953542829) (lf 12953542829)) (node (lf 105784551419033653416149022) (lf 806232304564568090) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 17249050869) (lf 891794095449096212) (lf 17249050869) (lf 17249050869)))) (node (node (node (lf 1543626759) (lf 3195163) (lf 999889283538616356) (lf 1543626759)) (node (lf 1384489) (lf 954870335466537012) (lf 1384489) (lf 1384489)) (node (lf 97926681115943860034904130) (lf 7822320301741961707564) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16711983305) (lf 1071933684510212108) (lf 16711983305) (lf 16711983305))) (node (node (lf 83418980840614172431630340) (lf 3178833) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 131403519221927) (lf 1117010368419266646) (lf 131403519221927) (lf 131403519221927)) (node (lf 7449862223) (lf 8855392024062220468288) (lf 7449862223) (lf 7449862223)) (node (lf 110621361578709332567638062) (lf 1071933684510752780) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 18143888187405) (lf 878287699444989976) (lf 18143888187405) (lf 18143888187405)) (node (lf 466967) (lf 8412490002516081475612) (lf 466967) (lf 466967)) (node (lf 12691900407449651839000) (lf 76973800554508) (lf 12691900407449651839000) (lf 12691900407449651839000)) (node (lf 16980549845) (lf 130849266237454) (lf 16980549845) (lf 16980549845))) (node (node (lf 6510092321) (lf 878296496611885096) (lf 6510092321) (lf 6510092321)) (node (lf 16980025517) (lf 9298239963929923944478) (lf 16980025517) (lf 16980025517)) (node (lf 53332690051153) (lf 135800424103968) (lf 53332690051153) (lf 53332690051153)) (node (lf 141304358985951) (lf 6493992588950267789338) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 109962438312070) (lf 3522857) (lf 8707755012281399296048) (lf 109962438312070)) (node (lf 11879653541) (lf 1035935129162006586) (lf 11879653541) (lf 11879653541)) (node (lf 1646665) (lf 9371909854331165917228) (lf 1646665) (lf 1646665)) (node (lf 8255283307) (lf 693631312992616460) (lf 8255283307) (lf 8255283307))) (node (node (lf 5838725143) (lf 3318163) (lf 5838725143) (lf 5838725143)) (node (lf 7583703087) (lf 1117018065000661092) (lf 7583703087) (lf 7583703087)) (node (lf 102157552558725185994768402) (lf 9372062992111659581512) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 62129856716849) (lf 891794094777597966) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 121506572230797) (lf 756690508633669660) (lf 121506572230797) (lf 121506572230797)) (node (lf 1368215) (lf 9371783744745506291740) (lf 1368215) (lf 1368215)) (node (lf 16846119067) (lf 98417296834574) (lf 16846119067) (lf 16846119067)) (node (lf 17249018041) (lf 1062971565098647566) (lf 17249018041) (lf 17249018041))) (node (node (lf 303139) (lf 1080956278874701864) (lf 303139) (lf 303139)) (node (lf 8523341883) (lf 7084360464600666636328) (lf 8523341883) (lf 8523341883)) (node (lf 140752589668512) (lf 98418102501424) (lf 140752589668512) (lf 140752589668512)) (node (lf 141304358969569) (lf 1062934181703188506) (lf 141304358969569) (lf 141304358969569))))) (node (node (node (node (lf 1138821) (lf 9482761497348356702400) (lf 1062937480237973536) (lf 1138821)) (node (lf 99517413531813) (lf 1080971124496269356) (lf 99517413531813) (lf 99517413531813)) (node (lf 11806208975238511067168) (lf 8265096200508301541416) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 16443613413) (lf 120958292295760) (lf 16443613413) (lf 16443613413))) (node (node (lf 2214715405) (lf 3391803) (lf 122052099571780) (lf 2214715405)) (node (lf 7315267629) (lf 1026930675532202056) (lf 7315267629) (lf 7315267629)) (node (lf 1794243) (lf 8412670156396781273134) (lf 1794243) (lf 1794243)) (node (lf 110016824881924623630434348) (lf 8117306059743079727116) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 101715631349909) (lf 3482023) (lf 101715631349909) (lf 101715631349909)) (node (lf 864788446912544936) (lf 7084306412609045069848) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 5839151175) (lf 9298167937122211463254) (lf 5839151175) (lf 5839151175)) (node (lf 2056437) (lf 87966299193358) (lf 2056437) (lf 2056437))) (node (node (lf 86441664369572614550798358) (lf 1116978478823964700) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12416524441) (lf 9371954881531346681884) (lf 12416524441) (lf 12416524441)) (node (lf 9298167940976811344076) (lf 130853897093134) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 1711436586065756252) (lf 6493992585651732906004) (lf 1711436586065756252) (lf 1711436586065756252)))) (node (node (node (lf 2483134469) (lf 3244303) (lf 7305703376888051138596) (lf 2483134469)) (node (lf 6912598055) (lf 1026927929101942830) (lf 6912598055) (lf 6912598055)) (node (lf 141300197630113) (lf 9372080988917983051816) (lf 141300197630113) (lf 141300197630113)) (node (lf 16175128805) (lf 1071986461069115443) (lf 16175128805) (lf 16175128805))) (node (node (lf 10403094675) (lf 3293509) (lf 1062970465587003472) (lf 10403094675)) (node (lf 15906218149) (lf 1035944475614822484) (lf 15906218149) (lf 15906218149)) (node (lf 7315496973) (lf 7896161328929044070458) (lf 7315496973) (lf 7315496973)) (node (lf 62129856929895) (lf 999876089398984716) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 6862900449933387776138) (lf 3391869) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 64324987297813) (lf 8264898035527627112476) (lf 64324987297813) (lf 64324987297813)) (node (lf 8120885321) (lf 806232303625043980) (lf 8120885321) (lf 8120885321)) (node (lf 8121131093) (lf 891809487940616206) (lf 8121131093) (lf 8121131093))) (node (node (lf 2214846493) (lf 1008913529518686238) (lf 2214846493) (lf 2214846493)) (node (lf 12550840477) (lf 8412490003615593103390) (lf 12550840477) (lf 12550840477)) (node (lf 123710025097375) (lf 98416626106394) (lf 123710025097375) (lf 123710025097375)) (node (lf 139104664527069) (lf 140747421122580) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1368199) (lf 3326235) (lf 8707854084876131860516) (lf 1368199)) (node (lf 1333091880732508196) (lf 1035935128759353396) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 97926681115943859833552900) (lf 9371846803936382615596) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16712081577) (lf 6051198665889813790732) (lf 16712081577) (lf 16712081577))) (node (node (lf 99516339658901) (lf 3277139) (lf 99516339658901) (lf 99516339658901)) (node (lf 130853696299174) (lf 1026943873429831776) (lf 130853696299174) (lf 130853696299174)) (node (lf 16040714439) (lf 8855392028460266979400) (lf 16040714439) (lf 16040714439)) (node (lf 131407411994799) (lf 8781641047976964751372) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10477894764999764770828) (lf 878300893584719896) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 93696104730989123072213014) (lf 9297933718055750565916) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 8255152219) (lf 999897532962947084) (lf 8255152219) (lf 8255152219)) (node (lf 16443416757) (lf 999907975236206606) (lf 16443416757) (lf 16443416757))) (node (node (lf 106113677910169) (lf 878300894658461736) (lf 106113677910169) (lf 106113677910169)) (node (lf 1135012671697354924) (lf 7084324435803647606824) (lf 1135012671697354924) (lf 1135012671697354924)) (node (lf 53332689952801) (lf 1062947929088426016) (lf 53332689952801) (lf 53332689952801)) (node (lf 141304358756543) (lf 792718202181648410) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 1155085) (lf 3309867) (lf 999895880608383024) (lf 1155085)) (node (lf 12416589993) (lf 1135014320964337722) (lf 12416589993) (lf 12416589993)) (node (lf 5436416069) (lf 9150611975841031946284) (lf 5436416069) (lf 5436416069)) (node (lf 15906726115) (lf 8781343810401557757964) (lf 15906726115) (lf 15906726115))) (node (node (lf 14429659287) (lf 3424613) (lf 14429659287) (lf 14429659287)) (node (lf 4362477613) (lf 1144039662764933220) (lf 4362477613) (lf 4362477613)) (node (lf 14430134419) (lf 9150548947436481200212) (lf 14430134419) (lf 14430134419)) (node (lf 1657386792527724592) (lf 1062930883167813646) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 121506840682645) (lf 878297595318222876) (lf 121506840682645) (lf 121506840682645)) (node (lf 4362543157) (lf 8265042150715703230492) (lf 4362543157) (lf 4362543157)) (node (lf 68725987057749) (lf 135801497583630) (lf 68725987057749) (lf 68725987057749)) (node (lf 8389615723) (lf 140753326931982) (lf 8389615723) (lf 8389615723))) (node (node (lf 15235080355) (lf 1135014319756378152) (lf 15235080355) (lf 15235080355)) (node (lf 12953575599) (lf 9371756729744811786280) (lf 12953575599) (lf 12953575599)) (node (lf 7181475939) (lf 1112511165563125808) (lf 7181475939) (lf 7181475939)) (node (lf 141304358772929) (lf 6493992592248802672672) (lf 141304358772929) (lf 141304358772929))))) (node (node (node (node (lf 1138823) (lf 3318163) (lf 8707755003485306273824) (lf 1138823)) (node (lf 125906229469349) (lf 1135014320024813612) (lf 125906229469349) (lf 125906229469349)) (node (lf 17248559295) (lf 9150539916047970631720) (lf 17248559295) (lf 17248559295)) (node (lf 1892455) (lf 135805524607056) (lf 1892455) (lf 1892455))) (node (node (lf 5436088335) (lf 3350935) (lf 1062970465587003460) (lf 5436088335)) (node (lf 26941055082509) (lf 1080973874818842696) (lf 26941055082509) (lf 26941055082509)) (node (lf 1925259) (lf 9298167915131978907694) (lf 1925259) (lf 1925259)) (node (lf 139104127639725) (lf 1153011673955860492) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1269787) (lf 3473779) (lf 1269787) (lf 1269787)) (node (lf 1080969475564880040) (lf 8265096191712208519192) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 122609976533143) (lf 9298276032309361573990) (lf 122609976533143) (lf 122609976533143)) (node (lf 2023651) (lf 1071944679626637326) (lf 2023651) (lf 2023651))) (node (node (lf 122606352326811) (lf 1144021518205829148) (lf 122606352326811) (lf 122606352326811)) (node (lf 1531963) (lf 9298194926834138529820) (lf 1531963) (lf 1531963)) (node (lf 9298154428528259072156) (lf 1112477078823108628) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 141304224768237) (lf 792714903646765076) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 4630814725) (lf 3178773) (lf 8707655926492527198244) (lf 4630814725)) (node (lf 11342766215) (lf 1080971124630487086) (lf 11342766215) (lf 11342766215)) (node (lf 581699) (lf 8412499018511429255212) (lf 581699) (lf 581699)) (node (lf 16712081639) (lf 738667307118739468) (lf 16712081639) (lf 16712081639))) (node (node (lf 1220629) (lf 3227975) (lf 1071978764487606352) (lf 1220629)) (node (lf 1433647) (lf 1135023663659057236) (lf 1433647) (lf 1433647)) (node (lf 129757137707148) (lf 9298113878533520130106) (lf 129757137707148) (lf 129757137707148)) (node (lf 69826572574767) (lf 891789697402585100) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 8043618172539877081226) (lf 3539325) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12416622741) (lf 9297915703657241051164) (lf 12416622741) (lf 12416622741)) (node (lf 8120868937) (lf 806241099718197260) (lf 8120868937) (lf 8120868937)) (node (lf 8389566517) (lf 1062946276330831886) (lf 8389566517) (lf 8389566517))) (node (node (lf 6509830175) (lf 1080950781316562974) (lf 6509830175) (lf 6509830175)) (node (lf 16980074653) (lf 9297942726354516951070) (lf 16980074653) (lf 16980074653)) (node (lf 9371954918371161194702) (lf 1112479278651703328) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 9445872513900345131228) (lf 6493974574551758274586) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 13490135175) (lf 3490079) (lf 990888681219326000) (lf 13490135175)) (node (lf 97318121824421) (lf 1144021519816441908) (lf 97318121824421) (lf 97318121824421)) (node (lf 98530627489893313900199942) (lf 8486457131592242069548) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1117024664420122792) (lf 666609716033650700) (lf 1117024664420122792) (lf 1117024664420122792))) (node (node (lf 117110136348821) (lf 3178845) (lf 117110136348821) (lf 117110136348821)) (node (lf 1450033) (lf 1135030260728823904) (lf 1450033) (lf 1450033)) (node (lf 6510223437) (lf 9371909869724328706120) (lf 6510223437) (lf 6510223437)) (node (lf 9372026984762366017710) (lf 8781713105571002810380) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 88521223397525) (lf 1008889888743620632) (lf 88521223397525) (lf 88521223397525)) (node (lf 1515671) (lf 8855220867485170778140) (lf 1515671) (lf 1515671)) (node (lf 6376087579) (lf 1071933684510515212) (lf 6376087579) (lf 6376087579)) (node (lf 974935) (lf 120952453726222) (lf 974935) (lf 974935))) (node (node (lf 123708011454617) (lf 900827139132686376) (lf 123708011454617) (lf 123708011454617)) (node (lf 1135012671294636188) (lf 9297933724652820332584) (lf 1135012671294636188) (lf 1135012671294636188)) (node (lf 6510223393) (lf 792723697793630244) (lf 6510223393) (lf 6510223393)) (node (lf 9445881521099733975230) (lf 8781442897289941483546) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 5167751181) (lf 3457327) (lf 8191345257408394657840) (lf 5167751181)) (node (lf 3959808045) (lf 963877535526600768) (lf 3959808045) (lf 3959808045)) (node (lf 876623) (lf 9298239971626505338924) (lf 876623) (lf 876623)) (node (lf 1126030764565946594) (lf 720652910756888588) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 14429708439) (lf 3424615) (lf 14429708439) (lf 14429708439)) (node (lf 7583703081) (lf 1144040762276560998) (lf 7583703081) (lf 7583703081)) (node (lf 6241820693) (lf 9150593983432754987092) (lf 6241820693) (lf 6241820693)) (node (lf 17248952559) (lf 792718200033984526) (lf 17248952559) (lf 17248952559))) (node (node (lf 10537312397) (lf 878307490923020316) (lf 10537312397) (lf 10537312397)) (node (lf 4362543145) (lf 8265096193911231774748) (lf 4362543145) (lf 4362543145)) (node (lf 68725718556701) (lf 16576446478) (lf 68725718556701) (lf 68725718556701)) (node (lf 8255135803) (lf 693635711039127572) (lf 8255135803) (lf 8255135803))) (node (node (lf 55528088969251) (lf 810742500255236140) (lf 55528088969251) (lf 55528088969251)) (node (lf 12819325087) (lf 9150422822457658785832) (lf 12819325087) (lf 12819325087)) (node (lf 15504007331) (lf 1071955129416925232) (lf 15504007331) (lf 15504007331)) (node (lf 141304224686305) (lf 8707601881097975398432) (lf 141304224686305) (lf 141304224686305)))))) (node (node (node (node (node (lf 155655) (lf 141303956119745) (lf 8191147090228696973344) (lf 155655)) (node (lf 55528357404677) (lf 954870334929666092) (lf 55528357404677) (lf 55528357404677)) (node (lf 9371810785588751483038) (lf 8265006128515753967656) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 64328745918501) (lf 129754385449028) (lf 64328745918501) (lf 64328745918501))) (node (node (lf 918828892453707914) (lf 3473717) (lf 8781650074967428808752) (lf 918828892453707914)) (node (lf 1342130966160048162) (lf 1080971125838446656) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 1794253) (lf 8412526041208705155118) (lf 1794253) (lf 1794253)) (node (lf 68726792478765) (lf 8707583855704349605900) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 31338296188949) (lf 3342701) (lf 31338296188949) (lf 31338296188949)) (node (lf 132503030849709) (lf 1144050657881211000) (lf 132503030849709) (lf 132503030849709)) (node (lf 134155184283858) (lf 9298194957620464107604) (lf 134155184283858) (lf 134155184283858)) (node (lf 141303419347121) (lf 999883785980035086) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1302559) (lf 963877533110681628) (lf 1302559) (lf 1302559)) (node (lf 12953526453) (lf 8265105201110486532124) (lf 12953526453) (lf 12953526453)) (node (lf 105181121517887267174711324) (lf 7986610190) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 17114816731) (lf 6493974571253223391252) (lf 17114816731) (lf 17114816731)))) (node (node (node (lf 1335435) (lf 3195149) (lf 140748226428960) (lf 1335435)) (node (lf 8412490009117514285188) (lf 900827139535339566) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12953526433) (lf 9150593959243499175976) (lf 12953526433) (lf 12953526433)) (node (lf 16040911075) (lf 17181892688) (lf 16040911075) (lf 16040911075))) (node (node (lf 5436219425) (lf 3506497) (lf 999907975236288582) (lf 5436219425)) (node (lf 11879686309) (lf 1144024269602144328) (lf 11879686309) (lf 11879686309)) (node (lf 7315529805) (lf 9298276001523035996206) (lf 7315529805) (lf 7315529805)) (node (lf 9298240007368016167116) (lf 8191147079233580695564) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 32437673615379) (lf 3424633) (lf 32437673615379) (lf 32437673615379)) (node (lf 417827) (lf 6346436651858344083484) (lf 417827) (lf 417827)) (node (lf 9076798001593970114710) (lf 12013461584) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1859795) (lf 90165322481678) (lf 1859795) (lf 1859795))) (node (node (lf 855771900802187414) (lf 810734803673841694) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 16845856923) (lf 9372062967922403770396) (lf 16845856923) (lf 16845856923)) (node (lf 69825498701855) (lf 98416223453204) (lf 69825498701855) (lf 69825498701855)) (node (lf 16980599005) (lf 81369229721620) (lf 16980599005) (lf 16980599005)))) (node (node (node (lf 11074117765) (lf 3408153) (lf 140748494766116) (lf 11074117765)) (node (lf 15503581351) (lf 878304193998700596) (lf 15503581351) (lf 15503581351)) (node (lf 1859779) (lf 9150422824656682041388) (lf 1859779) (lf 1859779)) (node (lf 15503794345) (lf 990868890009583628) (lf 15503794345) (lf 15503794345))) (node (node (lf 83417800140907063963435012) (lf 3260747) (lf 1153043565162250332) (lf 83417800140907063963435012)) (node (lf 3154436111) (lf 1026938375871692886) (lf 3154436111) (lf 3154436111)) (node (lf 6375989319) (lf 9372080998813587701818) (lf 6375989319) (lf 6375989319)) (node (lf 69826438094895) (lf 990868890010124300) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 15944730714125) (lf 3473791) (lf 15944730714125) (lf 15944730714125)) (node (lf 9002839869819446395028) (lf 7822194192156302082076) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8120967193) (lf 1112497969007476748) (lf 8120967193) (lf 8120967193)) (node (lf 16712114389) (lf 120952453627918) (lf 16712114389) (lf 16712114389))) (node (node (lf 53330676293661) (lf 1135014319085289502) (lf 53330676293661) (lf 53330676293661)) (node (lf 16980123821) (lf 8412679154799943008286) (lf 16980123821) (lf 16980123821)) (node (lf 9371950412022486253726) (lf 891811143248035872) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 14093884494345342271550) (lf 8707583863400931000346) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 109961364422788) (lf 3408169) (lf 891809488611885104) (lf 109961364422788)) (node (lf 1384615) (lf 1008913531397734458) (lf 1384615) (lf 1384615)) (node (lf 8486430125394151096454) (lf 8265105209906579554348) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1925227) (lf 5903651734897633214476) (lf 1925227) (lf 1925227))) (node (node (lf 1237015) (lf 3162463) (lf 1237015) (lf 1237015)) (node (lf 3288719401) (lf 1080989264223535204) (lf 3288719401) (lf 3288719401)) (node (lf 101553901350691461298487368) (lf 9371981927318366765128) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 1974385) (lf 738671705165299726) (lf 1974385) (lf 1974385))) (node (node (lf 10537361557) (lf 1116976279800709144) (lf 10537361557) (lf 10537361557)) (node (lf 1564839) (lf 8855274910680699322396) (lf 1564839) (lf 1564839)) (node (lf 16846151899) (lf 98416222961678) (lf 16846151899) (lf 16846151899)) (node (lf 2039929) (lf 999920069864292366) (lf 2039929) (lf 2039929))) (node (node (lf 1008911880453079192) (lf 1026913083346157608) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 8523358271) (lf 8412499016312405999656) (lf 8523358271) (lf 8523358271)) (node (lf 140752589668572) (lf 1071946878650048548) (lf 140752589668572) (lf 140752589668572)) (node (lf 141304359002337) (lf 891797393983979546) (lf 141304359002337) (lf 141304359002337))))) (node (node (node (node (lf 548883) (lf 9482770506747171569856) (lf 891800691847757856) (lf 548883)) (node (lf 95119098552483) (lf 1026927928967725100) (lf 95119098552483) (lf 95119098552483)) (node (lf 1441187619047669808) (lf 7822320299542938452008) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 13134604253569890156580) (lf 108863664291910) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 3154370575) (lf 3408183) (lf 108857020432452) (lf 3154370575)) (node (lf 1417261) (lf 954873085252239432) (lf 1417261) (lf 1417261)) (node (lf 1794255) (lf 8265042160611307880494) (lf 1794255) (lf 1794255)) (node (lf 68726792429613) (lf 738667309266403340) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 10268893333) (lf 3342703) (lf 10268893333) (lf 10268893333)) (node (lf 106114751766697) (lf 8855139800492854706200) (lf 106114751766697) (lf 106114751766697)) (node (lf 1098999269653364884) (lf 9298276022413756923988) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1007715) (lf 792721498568917006) (lf 1007715) (lf 1007715))) (node (node (lf 52228882915351) (lf 1026927927893983260) (lf 52228882915351) (lf 52228882915351)) (node (lf 12953526441) (lf 8412724189696705167388) (lf 12953526441) (lf 12953526441)) (node (lf 123709890928797) (lf 129754385448974) (lf 123709890928797) (lf 123709890928797)) (node (lf 68727732019293) (lf 8117288049742616723476) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 7158066364012550996100) (lf 3326221) (lf 1153042461624074272) (lf 7158066364012550996100)) (node (lf 1368103) (lf 1008901983371526190) (lf 1368103) (lf 1368103)) (node (lf 106115288670369) (lf 9298239969427482083368) (lf 106115288670369) (lf 106115288670369)) (node (lf 16040911015) (lf 1112519964609069148) (lf 16040911015) (lf 16040911015))) (node (node (lf 1204243) (lf 3195205) (lf 8781650087062056714310) (lf 1204243)) (node (lf 15906250925) (lf 1026937272601968724) (lf 15906250925) (lf 15906250925)) (node (lf 5167947789) (lf 7822320309438543102010) (lf 5167947789) (lf 5167947789)) (node (lf 9298226494919463764140) (lf 891789696731480076) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10404369013426501156891) (lf 3187075) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1466531) (lf 7084306414808068325404) (lf 1466531) (lf 1466531)) (node (lf 6510272585) (lf 1112470481216372748) (lf 6510272585) (lf 6510272585)) (node (lf 2007157) (lf 1071946878649925646) (lf 2007157) (lf 2007157))) (node (node (lf 999903581619609750) (lf 900827138461597726) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 12953542813) (lf 7822194193255813709854) (lf 12953542813) (lf 12953542813)) (node (lf 105785658228184424664121374) (lf 1112477079225761818) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 141304224653533) (lf 990873288056635412) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 2617368583) (lf 3244315) (lf 1062939679261327396) (lf 2617368583)) (node (lf 31339370061861) (lf 1008913530995081268) (lf 31339370061861) (lf 31339370061861)) (node (lf 97926090784102505085681668) (lf 8265042159511796252716) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16711983273) (lf 140746883710988) (lf 16711983273) (lf 16711983273))) (node (node (lf 83418980840616371454885892) (lf 3211601) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 131404458762415) (lf 1135024766928781398) (lf 131404458762415) (lf 131404458762415)) (node (lf 6375989263) (lf 8855446067257749012544) (lf 6375989263) (lf 6375989263)) (node (lf 110621361574202983892762670) (lf 140746884251660) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 51129505521685) (lf 878288798956634136) (lf 51129505521685) (lf 51129505521685)) (node (lf 516135) (lf 8486276978811053899804) (lf 516135) (lf 516135)) (node (lf 1794139) (lf 135799081926668) (lf 1794139) (lf 1794139)) (node (lf 16980549813) (lf 17180426254) (lf 16980549813) (lf 16980549813))) (node (node (lf 88521357631641) (lf 783718703467708456) (lf 88521357631641) (lf 88521357631641)) (node (lf 16980025501) (lf 9372080983420424912926) (lf 16980025501) (lf 16980025501)) (node (lf 53332690051105) (lf 990890335050367008) (lf 53332690051105) (lf 53332690051105)) (node (lf 141304358985919) (lf 738675006653104154) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 109962438312068) (lf 3162411) (lf 8781541988576371720240) (lf 109962438312068)) (node (lf 12416524453) (lf 1080971125435793466) (lf 12416524453) (lf 12416524453)) (node (lf 44535120453701) (lf 9298167914032467279916) (lf 44535120453701) (lf 44535120453701)) (node (lf 893035) (lf 693631313797922828) (lf 893035) (lf 893035))) (node (node (lf 10268893331) (lf 3342687) (lf 10268893331) (lf 10268893331)) (node (lf 35737416605737) (lf 1135032459752079460) (lf 35737416605737) (lf 35737416605737)) (node (lf 14430150867) (lf 9372081006510169096264) (lf 14430150867) (lf 14430150867)) (node (lf 62129722499121) (lf 81369229328398) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 14832345243) (lf 756690503801831452) (lf 14832345243) (lf 14832345243)) (node (lf 2023591) (lf 7822284264148849655836) (lf 2023591) (lf 2023591)) (node (lf 1810525) (lf 135800692178958) (lf 1810525) (lf 1810525)) (node (lf 1153058410315284664) (lf 1071978764487606286) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 319523) (lf 1080971124227833896) (lf 319523) (lf 319523)) (node (lf 8523341871) (lf 8264952085320225423400) (lf 8523341871) (lf 8523341871)) (node (lf 140752589652128) (lf 135801497845808) (lf 140752589652128) (lf 140752589652128)) (node (lf 141304358969537) (lf 1071941381092147226) (lf 141304358969537) (lf 141304358969537))))) (node (node (node (node (lf 1204357) (lf 3162371) (lf 1071944679626932256) (lf 1204357)) (node (lf 95119098552453) (lf 1116987274916986924) (lf 95119098552453) (lf 95119098552453)) (node (lf 1441187618644951072) (lf 8412670153098246389800) (lf 1441187618644951072) (lf 1441187618644951072)) (node (lf 15906676901) (lf 122057803939920) (lf 15906676901) (lf 15906676901))) (node (node (lf 3288457229) (lf 3440955) (lf 129749620490308) (lf 3288457229)) (node (lf 3020201997) (lf 1026930679290298440) (lf 3020201997) (lf 3020201997)) (node (lf 1925315) (lf 8855392014166615818286) (lf 1925315) (lf 1925315)) (node (lf 110016824868412175078228012) (lf 8191093036038052151308) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 12416393365) (lf 3359091) (lf 12416393365) (lf 12416393365)) (node (lf 8855301943827497320616) (lf 7379454317788934766616) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 6376054855) (lf 9372081014206750490710) (lf 6376054855) (lf 6376054855)) (node (lf 2007251) (lf 990879885126008846) (lf 2007251) (lf 2007251))) (node (node (lf 86441664369572614550765582) (lf 1116999920441557020) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 16711622825) (lf 9298185919634883772444) (lf 16711622825) (lf 16711622825)) (node (lf 8265136760400524181660) (lf 17181335566) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 1711436586065690716) (lf 738671708118220820) (lf 1711436586065690716) (lf 1711436586065690716)))) (node (node (node (lf 4630618117) (lf 3375377) (lf 792723699739787300) (lf 4630618117)) (node (lf 6912532487) (lf 1035935128356700206) (lf 6912532487) (lf 6912532487)) (node (lf 9445602264933327044768) (lf 7379481350381815316524) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 16711999717) (lf 666609712007069708) (lf 16711999717) (lf 16711999717))) (node (node (lf 14161191059) (lf 3342661) (lf 1071977664975962192) (lf 14161191059)) (node (lf 130303739076749) (lf 1080980466318344259) (lf 130303739076749) (lf 130303739076749)) (node (lf 15906611405) (lf 8265096210403906191418) (lf 15906611405) (lf 15906611405)) (node (lf 69826572574827) (lf 1062926485121695756) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 8043492070650799079562) (lf 3416479) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 11363716797751741530148) (lf 8486258964412544385052) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 8120885273) (lf 1112477078286237708) (lf 8120885273) (lf 8120885273)) (node (lf 8121131061) (lf 96762392346638) (lf 8121131061) (lf 8121131061))) (node (node (lf 35736342749213) (lf 1026907585788018718) (lf 35736342749213) (lf 35736342749213)) (node (lf 16980074677) (lf 9150359766565317345310) (lf 16980074677) (lf 16980074677)) (node (lf 140202833862815) (lf 84670381948954) (lf 140202833862815) (lf 140202833862815)) (node (lf 16980549869) (lf 8781641052375011262484) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 1630343) (lf 3391773) (lf 1153043561404153892) (lf 1630343)) (node (lf 1333096278779019300) (lf 1080971125033140276) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 1630279) (lf 7896161321232462676012) (lf 1630279) (lf 1630279)) (node (lf 16174882985) (lf 6493920523659648335884) (lf 16174882985) (lf 16174882985))) (node (node (lf 117108525703317) (lf 3211609) (lf 117108525703317) (lf 117108525703317)) (node (lf 130854635831471) (lf 1035951072684589152) (lf 130854635831471) (lf 130854635831471)) (node (lf 16040845519) (lf 9150539933640156676168) (lf 16040845519) (lf 16040845519)) (node (lf 140203773485231) (lf 1153042460281896972) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10478164982626875818004) (lf 900827138058944536) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1515699) (lf 9371720694350722990108) (lf 1515699) (lf 1515699)) (node (lf 6241869851) (lf 1112511163147206668) (lf 6241869851) (lf 6241869851)) (node (lf 991351) (lf 1062958370958917646) (lf 991351) (lf 991351))) (node (node (lf 123705863954585) (lf 878304193193394216) (lf 123705863954585) (lf 123705863954585)) (node (lf 1135012671697354908) (lf 7822194198753371848744) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 6510321745) (lf 1071944679626792992) (lf 6510321745) (lf 6510321745)) (node (lf 140203773386943) (lf 8117360110635189665818) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1946263557) (lf 3326251) (lf 1062946276331094064) (lf 1946263557)) (node (lf 12416589993) (lf 1144021520219095098) (lf 12416589993) (lf 12416589993)) (node (lf 1646791) (lf 9150620983040286703660) (lf 1646791) (lf 1646791)) (node (lf 16846266603) (lf 1153006176397639692) (lf 16846266603) (lf 16846266603))) (node (node (lf 10671546515) (lf 3457381) (lf 10671546515) (lf 10671546515)) (node (lf 7583703085) (lf 1080990367493259366) (lf 7583703085) (lf 7583703085)) (node (lf 8043744303020015894674) (lf 9371909876321398472788) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16175194349) (lf 140747420631054) (lf 16175194349) (lf 16175194349))) (node (node (lf 10805813389) (lf 878300893853155356) (lf 10805813389) (lf 10805813389)) (node (lf 3825639465) (lf 8855337961075482624028) (lf 3825639465) (lf 3825639465)) (node (lf 53332555767837) (lf 4563820558) (lf 53332555767837) (lf 53332555767837)) (node (lf 8389615707) (lf 140753461166094) (lf 8389615707) (lf 8389615707))) (node (node (lf 1017911383462019235) (lf 1144021519011135528) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 12953575583) (lf 7084387486198430908456) (lf 12953575583) (lf 12953575583)) (node (lf 106993846205060452603936802) (lf 1062947930162167856) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 141304224751857) (lf 738678304382681120) (lf 141304224751857) (lf 141304224751857))))) (node (node (node (node (lf 1204359) (lf 3326211) (lf 990879885126402080) (lf 1204359)) (node (lf 125906229502117) (lf 1144021519279570988) (lf 125906229502117) (lf 125906229502117)) (node (lf 106115691323553) (lf 9298113868637915480104) (lf 106115691323553) (lf 106115691323553)) (node (lf 61029808365639) (lf 130849266335795) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 5436219407) (lf 3375425) (lf 140752253059140) (lf 5436219407)) (node (lf 59926672416805) (lf 1117002671837872200) (lf 59926672416805) (lf 59926672416805)) (node (lf 8634058124478226382986) (lf 8486529190285791756334) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 139104396091621) (lf 792710504794947596) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 17044376608787) (lf 3539315) (lf 17044376608787) (lf 17044376608787)) (node (lf 1080969475564863656) (lf 7895918118056491204636) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 1108007568553951430) (lf 9298276037806919712880) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2023635) (lf 140748226035726) (lf 2023635) (lf 2023635))) (node (node (lf 122606352326807) (lf 878294296917508126) (lf 122606352326807) (lf 122606352326807)) (node (lf 4228341787) (lf 9150666010240467468316) (lf 4228341787) (lf 4228341787)) (node (lf 9298167940976408625308) (lf 806234503185203220) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 141304224768221) (lf 8117360107336654782484) (lf 141304224768221) (lf 141304224768221)))) (node (node (node (lf 1155205) (lf 3227925) (lf 8781442902787499622436) (lf 1155205)) (node (lf 15503532199) (lf 1116988374428614702) (lf 15503532199) (lf 15503532199)) (node (lf 680003) (lf 9150368781461153497132) (lf 680003) (lf 680003)) (node (lf 16175128777) (lf 792710503452491788) (lf 16175128777) (lf 16175128777))) (node (node (lf 29139004465171) (lf 3260743) (lf 140752387293264) (lf 29139004465171)) (node (lf 4228259887) (lf 1135023667417153620) (lf 4228259887) (lf 4228259887)) (node (lf 5436465223) (lf 9298167921729048674362) (lf 5436465223) (lf 5436465223)) (node (lf 69826438324327) (lf 8117459182130410602508) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1286173) (lf 3359103) (lf 1286173) (lf 1286173)) (node (lf 101716973625493) (lf 9371702679952213475356) (lf 101716973625493) (lf 101716973625493)) (node (lf 5704851481) (lf 1112485874379390988) (lf 5704851481) (lf 5704851481)) (node (lf 7852564565) (lf 1071953475719790606) (lf 7852564565) (lf 7852564565))) (node (node (lf 53330676293663) (lf 1080971123556745246) (lf 53330676293663) (lf 53330676293663)) (node (lf 12953493677) (lf 9371846796239801221150) (lf 12953493677) (lf 12953493677)) (node (lf 8265145767599913156766) (lf 806241101060374560) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 2089087) (lf 720660607338283034) (lf 2089087) (lf 2089087)))) (node (node (node (lf 11342651525) (lf 3227941) (lf 999895880608284720) (lf 11342651525)) (node (lf 11342766245) (lf 864793392365174842) (lf 11342766245) (lf 11342766245)) (node (lf 98531217785703672605851654) (lf 8855392013067104190508) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1080990369708572840) (lf 8117234002149041668108) (lf 1080990369708572840) (lf 1080990369708572840))) (node (node (lf 6641530511650192507012) (lf 3195229) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 26941189365801) (lf 1135030264486920288) (lf 26941189365801) (lf 26941189365801)) (node (lf 7583965261) (lf 8855446071655795523656) (lf 7583965261) (lf 7583965261)) (node (lf 8855513644349823500462) (lf 1153051256375050252) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 88521223397517) (lf 1026904287253135384) (lf 88521223397517) (lf 88521223397517)) (node (lf 2023609) (lf 9150368772665060474908) (lf 2023609) (lf 2023609)) (node (lf 14967087323) (lf 1071955127001006092) (lf 14967087323) (lf 14967087323)) (node (lf 2040055) (lf 122052099571726) (lf 2040055) (lf 2040055))) (node (node (lf 864779649745649816) (lf 954855485616971816) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 1564735) (lf 9371720700947792756776) (lf 1564735) (lf 1564735)) (node (lf 141302345490653) (lf 806241101328810020) (lf 141302345490653) (lf 141302345490653)) (node (lf 9445881518900173848766) (lf 1153018271965249562) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 9887797121271134789636) (lf 3178801) (lf 8707854091473201627184) (lf 9887797121271134789636)) (node (lf 3959791651) (lf 1008913531800387648) (lf 3959791651) (lf 3959791651)) (node (lf 876635) (lf 9298276000423524368428) (lf 876635) (lf 876635)) (node (lf 1941613) (lf 7305631306099873546252) (lf 1941613) (lf 1941613))) (node (node (lf 14429642887) (lf 3178861) (lf 14429642887) (lf 14429642887)) (node (lf 7583834161) (lf 1117024662070427760) (lf 7583834161) (lf 7583834161)) (node (lf 5704818709) (lf 9298167936022699835476) (lf 5704818709) (lf 5704818709)) (node (lf 16175194289) (lf 84666958954510) (lf 16175194289) (lf 16175194289))) (node (node (lf 121506572181645) (lf 900805696709787676) (lf 121506572181645) (lf 121506572181645)) (node (lf 4362543129) (lf 8412670146501176623132) (lf 4362543129) (lf 4362543129)) (node (lf 105181121531399715726983244) (lf 108863664209934) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 17114833147) (lf 693635711844433940) (lf 17114833147) (lf 17114833147))) (node (node (lf 29140078370853) (lf 878300894926897196) (lf 29140078370853) (lf 29140078370853)) (node (lf 17114325179) (lf 9297996775047603634216) (lf 17114325179) (lf 17114325179)) (node (lf 8634112179769926238370) (lf 1112519961656279088) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 141304224686273) (lf 792721499911225376) (lf 141304224686273) (lf 141304224686273)))))) (node (node (node (node (node (lf 286727) (lf 141303419248833) (lf 8707655924293503942688) (lf 286727)) (node (lf 88253503491431971867082756) (lf 1008900883859898412) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1581121) (lf 9150449844055423057960) (lf 1581121) (lf 1581121)) (node (lf 59930162274341) (lf 130849266237491) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 7527046286980775231620) (lf 3506485) (lf 1153043562209460272) (lf 7527046286980775231620)) (node (lf 1342130966965370924) (lf 1116999922857476160) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 1925325) (lf 8412553062806469427246) (lf 1925325) (lf 1925325)) (node (lf 68727060930661) (lf 8781370831999322030092) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 2214797333) (lf 3211631) (lf 2214797333) (lf 2214797333)) (node (lf 106114751783081) (lf 1144052853146370172) (lf 106114751783081) (lf 106114751783081)) (node (lf 120960574963860) (lf 9150666041026793046100) (lf 120960574963860) (lf 120960574963860)) (node (lf 17248952497) (lf 1062934181702746126) (lf 17248952497) (lf 17248952497))) (node (node (lf 18144022454287) (lf 1008892087766876188) (lf 18144022454287) (lf 18144022454287)) (node (lf 12416622761) (lf 8855401011470265925660) (lf 12416622761) (lf 12416622761)) (node (lf 105181121531399715324264476) (lf 16576544782) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 17114816699) (lf 720657308803399700) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 1335443) (lf 3244301) (lf 8191345248612301635616) (lf 1335443)) (node (lf 8412526037914533249156) (lf 954858784151855150) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12953460897) (lf 9298167911833444024360) (lf 12953460897) (lf 12953460897)) (node (lf 15504007367) (lf 1112518865097424988) (lf 15504007367) (lf 15504007367))) (node (node (lf 1225005489071439884) (lf 3522881) (lf 1062958370958999622) (lf 1225005489071439884)) (node (lf 97318390243469) (lf 963886881576763476) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436448781) (lf 9372080992216517935150) (lf 5436448781) (lf 5436448781)) (node (lf 9298240007368016167084) (lf 8707655913298387664908) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 50031738740763) (lf 3449251) (lf 50031738740763) (lf 50031738740763)) (node (lf 417811) (lf 6420223628153316507676) (lf 417811) (lf 417811)) (node (lf 6510272597) (lf 98415686041612) (lf 6510272597) (lf 6510272597)) (node (lf 1859763) (lf 990882084149297166) (lf 1859763) (lf 1859763))) (node (node (lf 999887088878043286) (lf 837756401438113822) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 1126004372998078618) (lf 9372080982320913285148) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 69825364418591) (lf 1071938082557026324) (lf 69825364418591) (lf 69825364418591)) (node (lf 141304224719085) (lf 990873288056537108) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 11074183301) (lf 3424537) (lf 891802891542118436) (lf 11074183301)) (node (lf 15503515783) (lf 878307492533633076) (lf 15503515783) (lf 15503515783)) (node (lf 55531042054213) (lf 9297996777246626889772) (lf 55531042054213) (lf 55531042054213)) (node (lf 16175112393) (lf 999876089398542348) (lf 16175112393) (lf 16175112393))) (node (node (lf 83418980732527781374738436) (lf 3293515) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7449468943) (lf 1035945575126450262) (lf 7449468943) (lf 7449468943)) (node (lf 7449731143) (lf 9371846814931498893376) (lf 7449731143) (lf 7449731143)) (node (lf 110621361578709332567834702) (lf 999876089399083020) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 51129237069845) (lf 3539327) (lf 51129237069845) (lf 51129237069845)) (node (lf 516153) (lf 7895981168451274506268) (lf 516153) (lf 516153)) (node (lf 12691792315561036808216) (lf 76971183071244) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 16712114357) (lf 122052099473422) (lf 16712114357) (lf 16712114357))) (node (node (lf 4362346521) (lf 1144001176099864606) (lf 4362346521) (lf 4362346521)) (node (lf 16980123805) (lf 9298167906335885885470) (lf 16980123805) (lf 16980123805)) (node (lf 1843297) (lf 1112497970349654048) (lf 1843297) (lf 1843297)) (node (lf 115457101795695841518534718) (lf 8781370839695903424538) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 109962438164612) (lf 3424553) (lf 8117459201921619902512) (lf 109962438164612)) (node (lf 101716705222821) (lf 1026922978950807610) (lf 101716705222821) (lf 101716705222821)) (node (lf 8486466154191170060422) (lf 9150548925446248644652) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449976939) (lf 6051225687487578062860) (lf 7449976939) (lf 7449976939))) (node (node (lf 2080579607) (lf 3211615) (lf 2080579607) (lf 2080579607)) (node (lf 62125695688745) (lf 1080989267981631588) (lf 62125695688745) (lf 62125695688745)) (node (lf 1728595) (lf 9298239987019668127816) (lf 1728595) (lf 1728595)) (node (lf 62129856946257) (lf 792714901499052046) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 121506572230805) (lf 1116999920173121560) (lf 121506572230805) (lf 121506572230805)) (node (lf 1564823) (lf 9150422815860589019164) (lf 1564823) (lf 1564823)) (node (lf 14967070875) (lf 98417028366350) (lf 14967070875) (lf 14967070875)) (node (lf 1693419988264583224) (lf 1062970465587003406) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 1008911880453062808) (lf 1026927928699289640) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 4228341807) (lf 9297942731852075089960) (lf 4228341807) (lf 4228341807)) (node (lf 123709958095008) (lf 98418102403120) (lf 123709958095008) (lf 123709958095008)) (node (lf 141304359002305) (lf 990876586591518746) (lf 141304359002305) (lf 141304359002305))))) (node (node (node (node (lf 9518817198302440767492) (lf 9482770506746634698944) (lf 87966299488288) (lf 9518817198302440767492)) (node (lf 99517145063587) (lf 1035935128222482476) (lf 99517145063587) (lf 99517145063587)) (node (lf 1441187619047669792) (lf 9371846801737359360040) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 15906676963) (lf 135802974240838) (lf 15906676963) (lf 15906676963))) (node (node (lf 5301854223) (lf 3424567) (lf 140750776483908) (lf 5301854223)) (node (lf 3288703013) (lf 963880284506996808) (lf 3288703013) (lf 3288703013)) (node (lf 1925327) (lf 9371846805035894243374) (lf 1925327) (lf 1925327)) (node (lf 110016824881924623630630956) (lf 7305649320498383061004) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 10805780631) (lf 3441009) (lf 10805780631) (lf 10805780631)) (node (lf 132503030833321) (lf 6198817661073102192664) (lf 132503030833321) (lf 132503030833321)) (node (lf 134155184283796) (lf 9372062998708729348180) (lf 134155184283796) (lf 134155184283796)) (node (lf 111830139851395718072385586) (lf 87965493886990) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 52228882915343) (lf 1035935127148740636) (lf 52228882915343) (lf 52228882915343)) (node (lf 12953526425) (lf 8855446047466539712540) (lf 12953526425) (lf 12953526425)) (node (lf 139103322218701) (lf 135805524606990) (lf 139103322218701) (lf 139103322218701)) (node (lf 68727329366109) (lf 8707583860102396117012) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 1089541) (lf 3162383) (lf 8781713116566119088160) (lf 1089541)) (node (lf 3154452519) (lf 1008913530592428078) (lf 3154452519) (lf 3154452519)) (node (lf 141300197695665) (lf 9298275998224501112872) (lf 141300197695665) (lf 141300197695665)) (node (lf 15503777959) (lf 1112518865231642718) (lf 15503777959) (lf 15503777959))) (node (node (lf 1812111379) (lf 3227973) (lf 8781713137456840015942) (lf 1812111379)) (node (lf 130304007577741) (lf 1026937276360065108) (lf 130304007577741) (lf 130304007577741)) (node (lf 7315628109) (lf 9298059835337991585850) (lf 7315628109) (lf 7315628109)) (node (lf 9298240007367613317292) (lf 76971183210508) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10404369013426366930962) (lf 3219847) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 1466515) (lf 7822176177757792567324) (lf 1466515) (lf 1466515)) (node (lf 8120967255) (lf 806229005090111500) (lf 8120967255) (lf 8120967255)) (node (lf 8389599349) (lf 140748494503950) (lf 8389599349) (lf 8389599349))) (node (node (lf 999903581552459926) (lf 954870333990141982) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 16980123835) (lf 7895981169550786134046) (lf 16980123835) (lf 16980123835)) (node (lf 140202833862871) (lf 806241100657721370) (lf 140202833862871) (lf 140202833862871)) (node (lf 17249050861) (lf 1062930883168305172) (lf 17249050861) (lf 17249050861)))) (node (node (node (lf 4764852231) (lf 3277083) (lf 1071946878650286116) (lf 4764852231)) (node (lf 10920724719606218145828) (lf 1026919680415924276) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 97926681079912863791333380) (lf 8412616112101741101100) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15369576617) (lf 5682263784414951669772) (lf 15369576617) (lf 15369576617))) (node (node (lf 83418980840616371656237060) (lf 3244369) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 104465417232550) (lf 1144031966183538774) (lf 104465417232550) (lf 104465417232550)) (node (lf 7449731087) (lf 7896161336625625464904) (lf 7449731087) (lf 7449731087)) (node (lf 132507192058031) (lf 8191345237617185357836) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 51129505521677) (lf 878294296514854936) (lf 51129505521677) (lf 51129505521677)) (node (lf 516119) (lf 8855211860285916020764) (lf 516119) (lf 516119)) (node (lf 6376104027) (lf 990890333708189708) (lf 6376104027) (lf 6376104027)) (node (lf 16443547861) (lf 108857020432398) (lf 16443547861) (lf 16443547861))) (node (node (lf 106113677910173) (lf 878297596123529256) (lf 106113677910173) (lf 106113677910173)) (node (lf 16979959965) (lf 6641602578033813061672) (lf 16979959965) (lf 16979959965)) (node (lf 6510338129) (lf 1112510064977739808) (lf 6510338129) (lf 6510338129)) (node (lf 141304358887647) (lf 792718201376342042) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1155211) (lf 3195179) (lf 1153030368069730352) (lf 1155211)) (node (lf 12416524453) (lf 1116999922454822970) (lf 12416524453) (lf 12416524453)) (node (lf 4899528773) (lf 9371954890327439704108) (lf 4899528773) (lf 4899528773)) (node (lf 909419) (lf 8117261023746805940236) (lf 909419) (lf 909419))) (node (node (lf 10671562903) (lf 3514795) (lf 10671562903) (lf 10671562903)) (node (lf 3288703017) (lf 1135032463510175844) (lf 3288703017) (lf 3288703017)) (node (lf 14698586323) (lf 8265105231896812109908) (lf 14698586323) (lf 14698586323)) (node (lf 1657386792662171696) (lf 990873288056143886) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 88521223348365) (lf 878294296783290396) (lf 88521223348365) (lf 88521223348365)) (node (lf 2023575) (lf 8855301932278463594524) (lf 2023575) (lf 2023575)) (node (lf 68725987057755) (lf 96760446189582) (lf 68725987057755) (lf 68725987057755)) (node (lf 2056315) (lf 140752387293198) (lf 2056315) (lf 2056315))) (node (node (lf 11208532131) (lf 1116985074618228776) (lf 11208532131) (lf 11208532131)) (node (lf 8523341855) (lf 9150395800859894513704) (lf 8523341855) (lf 8523341855)) (node (lf 1859683) (lf 990890336124108848) (lf 1859683) (lf 1859683)) (node (lf 141304358904033) (lf 140747823775770) (lf 141304358904033) (lf 141304358904033))))) (node (node (node (node (lf 1335429) (lf 3227907) (lf 891800692518862880) (lf 1335429)) (node (lf 125905692598437) (lf 1116999921515298860) (lf 125905692598437) (lf 125905692598437)) (node (lf 12953575601) (lf 8486457129393218813992) (lf 12953575601) (lf 12953575601)) (node (lf 16443547813) (lf 135804584968272) (lf 16443547813) (lf 16443547813))) (node (node (lf 5435940877) (lf 3506491) (lf 130849266335812) (lf 5435940877)) (node (lf 7315234853) (lf 1035937878545055816) (lf 7315234853) (lf 7315234853)) (node (lf 1925339) (lf 9150539919346505515054) (lf 1925339) (lf 1925339)) (node (lf 110016824881924623227781164) (lf 8707601870102859120652) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 12416458905) (lf 3391859) (lf 12416458905) (lf 12416458905)) (node (lf 1080961229026328744) (lf 7822176175558769311768) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 5839052823) (lf 9298185957018279116896) (lf 5839052823) (lf 5839052823)) (node (lf 2007219) (lf 999887084514967566) (lf 2007219) (lf 2007219))) (node (node (lf 88521357615255) (lf 1134992877333479452) (lf 88521357615255) (lf 88521357615255)) (node (lf 16711622809) (lf 8855473069064303984668) (lf 16711622809) (lf 16711622809)) (node (lf 9298167940976811344028) (lf 17181892622) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 14020088513050675347548) (lf 792714902841458708) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 2483200005) (lf 3440913) (lf 8117360116132747804708) (lf 2483200005)) (node (lf 11342766243) (lf 1080959577409585198) (lf 11342766243) (lf 11342766243)) (node (lf 1597507) (lf 7822203208151649861676) (lf 1597507) (lf 1597507)) (node (lf 15504023753) (lf 693631310173945868) (lf 15504023753) (lf 15504023753))) (node (node (lf 10403111059) (lf 3162439) (lf 140752253059152) (lf 10403111059)) (node (lf 15906218125) (lf 1080980471888609364) (lf 15906218125) (lf 15906218125)) (node (lf 14832738445) (lf 8855392020763685584954) (lf 14832738445) (lf 14832738445)) (node (lf 69826572574823) (lf 1071933684510654476) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 8043618172539944263818) (lf 3441021) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 11363716797751741530132) (lf 8855193845887406506012) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 6510256201) (lf 806234502648332300) (lf 6510256201) (lf 6510256201)) (node (lf 8389566565) (lf 990888681219162126) (lf 8389566565) (lf 8389566565))) (node (node (lf 53328528793625) (lf 1026927928028200990) (lf 53328528793625) (lf 53328528793625)) (node (lf 12550774941) (lf 9297933719155262193694) (lf 12550774941) (lf 12550774941)) (node (lf 140202699612375) (lf 1112511164086730778) (lf 140202699612375) (lf 140202699612375)) (node (lf 16980549853) (lf 1153043560330412052) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 13356032135) (lf 3490077) (lf 891809487940780080) (lf 13356032135)) (node (lf 1333096279248805926) (lf 1116999922052169780) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 56630687899719) (lf 8265096202707324796972) (lf 56630687899719) (lf 56630687899719)) (node (lf 16711753897) (lf 666609715228344332) (lf 16711753897) (lf 16711753897))) (node (node (lf 99516071190661) (lf 3227993) (lf 99516071190661) (lf 99516071190661)) (node (lf 1071961176731410598) (lf 1080987068958376032) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 130856783569094) (lf 9298113886230101524552) (lf 130856783569094) (lf 130856783569094)) (node (lf 140203773452463) (lf 8707863078881247084556) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10478164982626875817996) (lf 954870333587488792) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1564857) (lf 7379481341585722294300) (lf 1564857) (lf 1564857)) (node (lf 6376087635) (lf 1062947927746248716) (lf 6376087635) (lf 6376087635)) (node (lf 1040503) (lf 1071965570347876366) (lf 1040503) (lf 1040503))) (node (node (lf 123708011454623) (lf 864783491928686632) (lf 123708011454623) (lf 123708011454623)) (node (lf 1135012671697289372) (lf 8264916056523206393896) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 6510321697) (lf 140749502152736) (lf 6510321697) (lf 6510321697)) (node (lf 9445881521099734106334) (lf 8191147086930162090010) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 3020005381) (lf 3457325) (lf 1071953475720052784) (lf 3020005381)) (node (lf 1450153) (lf 900827140743299136) (lf 1450153) (lf 1450153)) (node (lf 745549) (lf 9298194935630231552044) (lf 745549) (lf 745549)) (node (lf 16040943843) (lf 6051252709085342334988) (lf 16040943843) (lf 16040943843))) (node (node (lf 14429642899) (lf 3359079) (lf 14429642899) (lf 14429642899)) (node (lf 4362477609) (lf 1117019164512288870) (lf 4362477609) (lf 4362477609)) (node (lf 1744981) (lf 8412724220483030745172) (lf 1744981) (lf 1744981)) (node (lf 141303419363565) (lf 720660604922314766) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 121506840682637) (lf 878304192388087836) (lf 121506840682637) (lf 121506840682637)) (node (lf 3825639449) (lf 9298059818845317169180) (lf 3825639449) (lf 3825639449)) (node (lf 68725987057741) (lf 12013043726) (lf 68725987057741) (lf 68725987057741)) (node (lf 8389615675) (lf 5903651739295679725588) (lf 8389615675) (lf 8389615675))) (node (node (lf 1351717) (lf 783720902490964012) (lf 1351717) (lf 1351717)) (node (lf 17114341567) (lf 7822257249148155150376) (lf 17114341567) (lf 17114341567)) (node (lf 15504023779) (lf 1112518862144634928) (lf 15504023779) (lf 15504023779)) (node (lf 141304224751841) (lf 738678305187987488) (lf 141304224751841) (lf 141304224751841))))) (node (node (node (node (lf 1335431) (lf 3547567) (lf 999887084515360800) (lf 1335431)) (node (lf 125906229436549) (lf 810743599766863918) (lf 125906229436549) (lf 125906229436549)) (node (lf 141300197744817) (lf 9371900844932887904296) (lf 141300197744817) (lf 141300197744817)) (node (lf 61029808136231) (lf 130853897093200) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 3288604685) (lf 3408193) (lf 140752387293252) (lf 3288604685)) (node (lf 59926672416781) (lf 1135017070347386952) (lf 59926672416781) (lf 59926672416781)) (node (lf 1679437) (lf 9298185929530488422446) (lf 1679437) (lf 1679437)) (node (lf 132507057823949) (lf 7305703363693911605260) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 32437673631771) (lf 3252619) (lf 32437673631771) (lf 32437673631771)) (node (lf 1466419) (lf 8264852999531353325596) (lf 1466419) (lf 1466419)) (node (lf 1108007568553951382) (lf 9372081028500401651824) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2056419) (lf 792723697592205326) (lf 2056419) (lf 2056419))) (node (node (lf 122608365609119) (lf 774706006654812190) (lf 122608365609119) (lf 122608365609119)) (node (lf 11585104751532957909018) (lf 9298239962830412316700) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1826911) (lf 1112479277846396948) (lf 1826911) (lf 1826911)) (node (lf 17249050875) (lf 8707655917696434176020) (lf 17249050875) (lf 17249050875)))) (node (node (node (lf 1220741) (lf 3277077) (lf 1153018272636338212) (lf 1220741)) (node (lf 11745419427) (lf 1116999921649516590) (lf 11745419427) (lf 11745419427)) (node (lf 811075) (lf 9297942734051098345516) (lf 811075) (lf 811075)) (node (lf 16175128745) (lf 76970377461772) (lf 16175128745) (lf 16175128745))) (node (node (lf 29139004497941) (lf 3162443) (lf 1071986461069115472) (lf 29139004497941)) (node (lf 3288719375) (lf 1144030866671910996) (lf 3288719375) (lf 3288719375)) (node (lf 6376005711) (lf 9298194943326812946490) (lf 6376005711) (lf 6376005711)) (node (lf 69826438324271) (lf 8707754992490189996044) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 18143888236565) (lf 3383707) (lf 18143888236565) (lf 18143888236565)) (node (lf 12148056213) (lf 6420241642551826022428) (lf 12148056213) (lf 12148056213)) (node (lf 8120868889) (lf 98415686483980) (lf 8120868889) (lf 8120868889)) (node (lf 7852564533) (lf 140749299908622) (lf 7852564533) (lf 7852564533))) (node (node (lf 2214830105) (lf 1116979578335592478) (lf 2214830105) (lf 2214830105)) (node (lf 12953493661) (lf 8265096195010743402526) (lf 12953493661) (lf 12953493661)) (node (lf 9371954918371161194654) (lf 1112485875721568288) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 14093884496544902529118) (lf 7305631313796454940698) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 13490135173) (lf 3309861) (lf 1062946276330995760) (lf 13490135173)) (node (lf 11342766245) (lf 878307492936286266) (lf 11342766245) (lf 11342766245)) (node (lf 127008023060679) (lf 9150539918246993887276) (lf 127008023060679) (lf 127008023060679)) (node (lf 1117019166727536808) (lf 8707529812508821061644) (lf 1117019166727536808) (lf 1117019166727536808))) (node (node (lf 7822122132367603810436) (lf 3244381) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3288719405) (lf 1144037463741677664) (lf 3288719405) (lf 3288719405)) (node (lf 6510223433) (lf 9298167929425630068808) (lf 6510223433) (lf 6510223433)) (node (lf 9372026984762365821102) (lf 1153052355886694412) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 10805813403) (lf 1026927927625547800) (lf 10805813403) (lf 10805813403)) (node (lf 1564851) (lf 9297942725255005323292) (lf 1564851) (lf 1564851)) (node (lf 14832853203) (lf 1112519959240359948) (lf 14832853203) (lf 14832853203)) (node (lf 2089207) (lf 129749620490254) (lf 2089207) (lf 2089207))) (node (node (lf 1008894837821505688) (lf 954870334661230632) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 4362592315) (lf 6862972514117985091624) (lf 4362592315) (lf 4362592315)) (node (lf 123710025212065) (lf 1112485875990003748) (lf 123710025212065) (lf 123710025212065)) (node (lf 9408965512754617893054) (lf 84667764604954) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 774704907278172292) (lf 3375413) (lf 8781641067768174051376) (lf 774704907278172292)) (node (lf 7181131821) (lf 1026926277485690944) (lf 7181131821) (lf 7181131821)) (node (lf 12175328519692063703106) (lf 9372062976718496792620) (lf 12175328519692063703106) (lf 12175328519692063703106)) (node (lf 68727060930667) (lf 720652911562194956) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 7895918115861830975622) (lf 3195245) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 91882494649641645491191848) (lf 1135039060579942512) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 51132995510293) (lf 8855464092651374805076) (lf 51132995510293) (lf 51132995510293)) (node (lf 141303419363505) (lf 891797393312530446) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 14832345237) (lf 900827138327379996) (lf 14832345237) (lf 14832345237)) (node (lf 8120705081) (lf 8855392004271011168284) (lf 8120705081) (lf 8120705081)) (node (lf 105180088500219139439820828) (lf 135802974158862) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 16980599019) (lf 8117261028144852451348) (lf 16980599019) (lf 16980599019))) (node (node (lf 55528357437477) (lf 878307491996762156) (lf 55528357437477) (lf 55528357437477)) (node (lf 12819226783) (lf 9371783751342576058408) (lf 12819226783) (lf 12819226783)) (node (lf 1876069) (lf 108863664209988) (lf 1876069) (lf 1876069)) (node (lf 141304224555201) (lf 7305703374689027883040) (lf 141304224555201) (lf 141304224555201)))))))
set_option maxRecDepth 524288 in
private def p34283 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x220c52e48a7a302008c8d391a91386047c1b78a7111072224406410ba302462c1bf8415114e22a449d88a1124e220c3b2802322d602ec8d391a90e5e0cdc0858889101a0dbc4d289c7067e0ec43b8899f0f2219f4892436fa31601bc1b78f0d236a063c2ee900486df17842f1836f02923cdc0c7907a86df01bc71e818f1d49042e8c0802322d6469c09e91a9231601bc1eb83d5067e0ae433e87990f2215b40a485790eee46d471e8a63134e063c2f08ea480474604085916b235204f4037918b234e46cc8da91b7145a0cfc01183fb07ae0ae4201880f03aa46e2085d16b235204f4037918b234e46cc8da91b7145a0cfc01183fb07ae0ae43809180804746048b591a9027a01bc8c591a7236646d48db8a2d067e28f41eb82b9002601c40d7810b06d60b3c07d849b0912006c24891bb12b21a9401186dd0c6e18e40344023a2d604f4037918b234e46cc8da91b700e206bc08591bb0046004c06f836f22161f7a4acc7ef0fd21bdc4ac51bba2d646a409e806f2316469c8d991b5236e28b419f8a3d07ae0ae403881af02161c048dcd1a909361224009801b0d4a202c3258064947b46a409e916b00de462c8d391b3236a46dc516832900e20e9c0118013035e042c88580de945b01c4009802307aa03741fd810b035d25660378959147a052471e8ea11d5217541638a2c947b3cdc83f82c7147a151451651b780de462c8d391b3236a46048b5813d2352178408881e6a35746ac79b51b59cf2052480151b3827a462c24c848900de16648d985df1cf246868d08f0ca367122424c813d0b3201c48d981a6a2d7469c09e918b09321224037916b1cf239540a38ea30b3246ce2f19180a3631c84389850a868b0f5c1ea82130ea60d128b5d1a7028a45aa8d7c5df0b312326464847ea35b22b4466476d8eba1db28d4d1a9230146ae04b907093430b4c4d051a98856468a8d3c07100de3bec73480971fa5469616782450db1468e8c58f0d00de39e48d0c0972001456624c84910b8246742dd50f3a2b224f24b2c92f11fd256e3ae90f292b3256c4b28958a33f0e5c87949658a5e25928cec07107ea03ec0d2519b87ee1fc421a519981aa04628cbc6a505710e7e191811f073d4656191839e86b701c41ad8357034924968c887eb137e1d541bf872f081a228449389250ecd464e10b82b8a3230f7c1f289a71112271a8c7c89d231b24fc49e518b80de461c8c4ce3d01423cd28c3c09301363a828c2c65100cd460e2ad818f025522b649788aca3033cfc03791751d5545fe095917da1ba208a8bdc0fb22f313b42905177905a226c45a5175812e41e28b9c8a7115224ea8b8c927110545be0608336912324fc448516d87fe0b3a8b5c06f22d33b9c7cd80971ca9459e7879165812e403a7bdc1491ef50c1e1f98306a2c7183c3955161a2960cda183c239060e0b3a8afc06f1d920a54826515d88021b4411c82d8a2a7100436e488987fa454a40fc81f11110cde19083368faf1d7c3be87d6a2b739f473d846d1cfd44be05d807100de44bc038806f029604fc0a68e6ea2b324fc4905157a29a095a434c91310d1455603885b5034d454e038832b0f0e0e9a8a8c8a1229f249c492514d90d2244c494514b9102248a8a4c0ef03570fd40d241a7834e0d9c0d5512fa25e05448a3c1471cc924562018914a28b207c453512f80e201bc7408f8d028a3f0a423c927108d245603880fb225d208641089150e1d450e44f8881926a22028a0c7870fb5222e410888b06a544fe205913d84ae44ee4508867924e219a47bc93f11ed244648989109eef053c7bb51398c5a0dc289bc751225544d63af84010fb61f74391913385960dc2898c14902823e32897c5b9035d44b6195875f0f0e1caa4fdc9fb03fe07f452749fb941608044fd512b86520d12894c0250026089c1e58224a24b01bc8929127852a0a5c753512580de448e81d82991d1544861de822685ab1df43ec42d385a60d9416a511f82e6079a88ed119018d446e0f78248a23322c441fc909107d445e276850aa22b158c09a511389f213f477751118fe60fdc3ed510f82de10be03780430101107e217841f06e1443603782b5097201140414901920222be48f88ae91ab12dc021817d0101143e456892f11a9119622084648a0f141c38a850ea2171c4c390850498470a9c041487b922621ea610c0d90a1530466088c23184a149c60d4c11982230842958c12982314bc29c8c10a21324b443651078872208c455844d09ee01f409e859aa20b20a4881c90911c1440621c8607089d43fe21c84ab0c0e00ec22748738e921caa40dc81b10e543f608880dca1f700ec21c844f041643e6459885f91d6217a437c92f10dd436e86d886ea1ef159c24e50f58cde0b0414250f38e821db2878c01f002e43be13b8066916f24b445b50ed803e005c03350eb8dd21a42874c66d0d21439e1f982d8a1cb09a403350e390da24b441150e184e2019a86bc4030efa435a417c92d105d437e0878370a1bb24b4424484b9096436e497883090bb240c475882a869f247c42e434b86960d3c20750d98ae61ce43c950d78ebe16d43f287daa1ab135437050d38ec208f41b847c58d761f12868c75f0dae433e1228630a19b17c430550cb86e60c841018334a19303cc28f426384ea098c1b850c786e6103210ac5f10c41083610682150059) (ReplayFast.packedGroup 6 0x1bd435452338a9e15fa86fc11721bd48462a79210a4631134917c8b7115548b62d5922b91d222f290bd217243548a602282a700fd489e02a922584e2018a911c60703d61a548a08284a40300e4900400f801e22d2910c7cf0b75487e34a921d8b86206290dc0af028e04aa90cc37101ea03e401650db8122436c14246858e9e1432341c4ff007212bc34286830b0a238486352179092431a90ac1eb0509484e4558555111948462e4857ea1ef135487b484b90960242907c0550059483633681eb2417003c464520983ca04040635207911a23f28ffd1ff0509481644688db0afd480e8f48062a4031a4448090c6a3ff21d446451fd892e1b622fec1f10bf947ee21981dca3f3056c49f51ed88d6019a8e9c277063546de1638284a34f13e4226412d8aaa04b28bfc4330dfe0c6a898c899128d441e0a8803100f924d60ad89348f57159c3d550c789fe114a856c7cf101d308e0878262984345142084113808e044a531d0dd0aaa04ac006888c933f01041348062927f02cc09a493d883a47b2312c11123a518462ad891c8bfb184431285fc926b02cc06f49338c5a0922497c66d057e0a1a365c66705861b2a315c62b08c924b614280070121249e135831c923f12b4883491d806245fa3e2c3e50f89246e01f899e8f5713543d5491989aa469a48bc7591279244e0a2913092131d4c61048f580de308a10ac7590429188e3ac86228c431d64310444d88721132228c43908a1114e21c8452889710e4225444f8872113a3b3c7550ecd1f0e3ab87c28f7f1d5c3df47c78eae1f1a3e0c7570f81116621d845888bb10ec22e433586420cd222dc43b08b523ce1ef90c691e346dc477c4bd215922a626a8a62913322a444c486b915221aa462c92711890d4e49383529137249c479400f9136003a43ac89b10e9218644d886090a7226c42948419136210245fc92f117d215e477885691d7244c47a4877922621da41cc9131071239649a891691b324d44994893926a224a42ac93510a921e649f887890b324fc42c45f591d617d2275c90909d5235e48488d8902f247c40b48d3923e235a45dc91f11752236496888c902b24b440a48c7925a2392387c91d0e1d231648c870e9187246c38745f591e217d2275c8d309d511fe462847e9183230c23f48bf918211fa447c8c708fd223645f847e86a7223c1a9481d911a0d4a007c81d001d206640c800e902f205c0074815902a003a0d3c071034d47de0ae8081090a04d28cfc75d233d220e1f68882924b13cc49242d58ebe0b52888c75f222144560389114826f01c409b413380e204ca09cc071027104ee038813a88d3110423443a786560e9a3efc75f0fbd1f663af87d8826b01c409a44f5888613d2042c06f0109021e037808680ff01bc03f47dd8ebe1f7205cc32f0171433e3b090ce8c631d8431850cb8e7e432a233c44108cd118e22084628bfb11142fe41f5865a07d2041c06f010502060378080a1931d8c864451d8ec61472292c7630a49147e3b1851e8a471d8c291519187c64642474c90911d145fe0a280af22fe01f2089c37102260cf406e51f58c4e1caa8edc56123b509ce08b827300c520f648f883d018d47ce28a847f08b6230449788b8a3e312042468594921723ac48551ef8cda0a6448151e78222479a8f6c42d23d301448f451eb883a0b3418d51e980a60dc28f3d1e101bd28f603784b71479479633386caa3c713542ae85df0b79478600e806284df2404348417780de12dc0bb803d010101b613b806b80d60044036422b84de0dc2111c22b002e088a8efc6370db147761c2838f01b9476e2af872aa36f46dc26284c72175476613c837090a3206c42851d78cc619842fb8630a3ab1da440951bb808209c41154825925e2092470c8e1121222c23c2c7850fb521b68dd886ca3a700fc03145218ec6148247dc92711f547462ef81e2a39f0aec1424917922e1c3a8e6c0ef07fe06928e5c01f0449216e477885a91ab01bc46a51c99c86027c78951c78bae15fa8e2c57f11ba233247fc8ff125e23328e1c10103c9470611c82d0a2f71d8c8bd51bf8ec603ec29051bd923e20f2424c849237724b445551af8aba46ba8bcc76322f146e64d383710ed6204a8dbd0ad2152132c85250ad898212fc85651b59d7602547a751b3805212723d5c5e10f55469e3ea85c0a2d711143955141a21223f285ec11100c920b644d882c91bb24bc46e4583a206160a538c55d0b81298e2ae87cf0bba170252ec0710166445251ec177010128b63b1875f0b89271e242848113871d8c3af85ba937f05e40f349bb8662089a427c909109d1eae3e785c08f3f1e7c3d5872a93530a9418949a7884210c41b849a5865e0cb4016485d90ba1a4a4d0c9a10b9e175486249a1a16e172485e499f84f20454034495980ce01941c98118927b08c410a4903896600c403e885d0d21170e47589028b7f170c24685be924b03dc28f48a78ebe0ff48a047db8ebe1f6a441c7710eae1aec3e0433b82f205c4284410b8676045406e4023a352462c01191810216229c4d489c3232226fc208889d127e24f44418801124a26ec4e387570ee21f0435886bb1341220e8d480232316469c09e8499091201bc44148a7a302008c8d3813d2352462c24c848900de0dbc441c59903c646d2085d1810046469c8d48765114e042c4d4811f06de)) (q (ReplayFast.packedGroup 6 0x21d643a890ca75b015423253a7a74e42529d5c81b24a14e9e7a493a7012e3ad29d3d3a72646404a9d4c1010b8e07929d3d09501363d224dfc427137d4e9640d8288a62705d498952a9896e4aa29d1c0b7032e04d29d0c17500fd4e7e19f8220a73b09740f78220a5d7121497546238462188a089c047067e089c013832d03de044a311c5f10c4546ce038856b074a46ca9cdc225044607c41a0872aa20300ec88088b31036170c30384ab03d60a5c33690fb262a1a54198839b0f160f62042c4b9056e02129ccc555028604aa9cbc4ad006a11329a1c51126851a6625a84970d32166a9cac44d11c215f29c9c3f305a14e4630a86a6a71f04040f3538d915e112a931c7af0d4d497e09e926280af015c92f538b81e614828d9d1b3027149c60089270a713009c113533189924cc29c3c58b0e961eea9c2c5af0fde17aa961c4b70302021a28fc5212586147a1c1c7550706039c1a9538389561284764517d815e00c4097917d00f94dee195832926f54d269a48e9ea6d31ea48ea487b82f20f5a34bc87b114503c606c936881db03c4076802c8d1f1a3c23c8696a7034e04694809d1a994e0604a80a31b0d4dfe0bc937d8f62165a9bdc17908561ec41ea5373a6e24dca9bcc09d1c754dde72f80971de54dd6424812aa6e737ac6b880971a754dc69b880950146360a9b8cd49013a349a9b7ceaf013a38fa9b6c60f23b54dae71b80af1c694da63a9912aa6cf38d404e8e5aa6cb4d947538e49013a3b229b2d36520ea025c79d536581464d8e04a8f5ea6c31dc497f879311b2250240fc81f0e1d4d7e02784c901214d7604a8f42a6b712fc2e784e4a6b300e498b52a78e6a4a9a9abc73b066e1e6440f893aa6ab453c48753538e761e429a8c89112614d3e2618f32a69b1d843af86d8a697011c06e53498a2a3a929a3c667098222329a2c29f0dd21a4a9a1c1850b794d062a784bf117d1676027845c8b2f165c242859c81f303e40778064a67f440c2c3533d807a0aba99dc1810556021299cc8c711552176259885d00f94cde0cf819d04c54cd60b09114a6671454998c04f08b54cbe2b3819b0b794cb68819328a437155490d532b89724c92994c4fb24214c9e01e932582ea0202991c175007a4c4a990c42b03cd238e42988e2a63f208c03e531d889a23842bf531b89ca4c6695888cc885f12e421753178942113298ac66d05114c4e155807ea6230dec89f530f89f22dea986c585256e236a157c4b9055d1abe11882548d4f1a9c24386aea617159c09b53098b5e444439090c8a27700b44d2823f06e11e0689d84128eff1dfc3c0849ca60f0fb43e0462b88ea015431553058efa1f943dd53038ef24652980c7390af61e4a97fc7710f814bf639c837d22dd4bee1f2840ea5f30f8c20752f78e221c7428552f58ce21aaa979c55d09aa1272978c5cb09c943563e790d4a5df13d433948f5808a23d2976c86911094a6e94d893ea5d7125c35452e9892e1652973c76725cb454420652e38bba4882970c04302fa021a96fc56702c624fa910c4d524414b7623f91030af94b6e0ad819b127d4b663ae865aa5af09ac154831ca5ab0a540f5807d102e209a967c161259d4a4e22d92930a62031a969d2110a9e4a52968c7ad0bc6166424b86a4a59f066c0f149bb9376032a966c4330639483644688ca920b02bc2aa920c90c32184482420983d60822965c8bb119d4b262aa88bea58f17742cc52c58c5e0dc2961c4d108c94b062b381aca20312ac880420d84da097410680b106e14afe15d86dc91cf239c2d552bd853a199c9039290a1f343e410452bb8cda0a4c9038690a57300ec3038452a56f19b444652b58086058c04052b388d601aa958c66d117d4abe3368284a55b09c411352a9807a4aa2955c4b7255305ac0405233895213fc91f88e124654a9e1bc8766a54b07ac00752a390da113a936c0af007249b4943883b08ee437409552a18956113294fc5990b2a1d2c3bf872aa4ef02bc93b529d8f0e0ff43ec529b87f604e291fc039247d4a6646c8790855f0abc0415297858e436a94ad10308fd4a4e29b852708b5471e27c91c6a523181c875528f905a01f2946c0fb0a4543ae33390ea8a1f11342878546a3b309948ec528b8ab64a26265888ca50f13f493691190899496692c807ca50b210447152838a0219ca940c4f30a4148ce2e69232a4ff059c93ec0b3027149ee108802ca4f3465444c870ea4ef06242ad812aa4eb19bc1425273822a47a2938c01f044d49be445886304ad499e27d9266a4db13f4933526b821a0dc2934c0af018d499e08380c68f6712d43d985030b3543de03890f6a49b4934395462b89a618aa932c03d0101206640d8818a4c712e415a8045010d498625c82af0109497e317846687171d1c1c552258082489292ec0dd0ea6037a92dc5e30b3149668bb844e8ce719d4339872aa30702bc0a29182a4af009c05682210662032a92ac8bb11bd494e28a845aa4a30a548dbc66f03d646da927d1db0e5619d424e48e7917e239a1c5c38b0ed9493605a84f4a497009c11252498ad21caa37cc67105521be291fc4a9247d491e27e844ca48b1e9c3955243896a49063d686a4a47f13fc226523d85060494048523b87fa1e1c3ef51638c26458a461c60b11d6230a91cc481091e1aa291bc4ed0a3d1be637c86a8909f213c23f52358ce2) (ReplayFast.packedGroup 6 0x4c00d8077136a074c0744077830a109c037802500260ae49b983bd08320f0c11391a903be09749c090de80eb01bc009801b00ee01d40ed80e980c6019418682b90856195c8d493df15d101d60d8807714fe01d40478a3101d22794117837b05d20f8489f40e980de0c3c13882b8811f29fc037830500f70ae413889e505ee44a203aca7f00ee06c4038806f15ca0bf403a808f03aa07644da9191131601ec51883010572084c030914315260dbc2708fd280f729fc17e8071011a01ec533811f1e0201842708a9280f729fc03d8c21128d023e53f895d06fa01d457282fd00ee06c40478a31060208e4169916d059e1ac48c881dd0802102c1e78af1113a2bb4073d18d25fd023e53f895d06fa0bf40d8894907c2102c450889d1146227c8b888471122463442c883911b201ec533808915e2023c576877701d2465409e81d107920a044da8a4f01ce023409392fd0e76029c05481950f26129c26c9295242103a65768a7f12ba0df40d8898b03ba0f54980891506520e1c5568ac3068a03a405d8108811f0f3c86b81dc81131aec3bc930680f722241dc8af111062bb203aca7f15ca0bf403b801300362794894831b00c60aec53f807703aa07644da919113160a9453f837b05fa06c420588a1113a227c433918d10b22364047807500f6047c0a48a6711120ee41d88af115da293c3b8873b0f2501ee0c8835104ad01d603a828d129201c4044809700f63fac7e6811103d63df49578871069e205c05e820a811f0dec17e840b113e21544518839113a4634053807b02a6055c05d856d09f6141c556407b823e063c533888907722bc43628aec80ef00940098a0b27ba1afc03b8225155244940ed831c80ef282c9ee93e7084e282c9ee86bf27ce0c6435f93ed14fe46444da8a0b27ba06c411c807715e201ec570808f05b21ac49f5837f0c862ba2047d3dd0362004c00d836707f2299c208889d112246349819223023e167c2d3898b15860764291845f00c901ee5728af10936124430d86b70db20b641fc8a670ef24f64208407794fe100416c86d715c201dc1b9837f149e2ba43f5838a80ef282c53f888914ce46444da86bf15ca4f742e381b1129201c4037840b113a227c448885500ee25740ec898b00f2047c0a981571ce239b48ca84fb0cda12bc34584d90aa64b7203bc1b114fe2224533919127ba102c4508759064626d44a4810101ce07741a9823500ee1a2c5768591260a1d043a5920515d101de4518877113a216426e807700f606c4038817902e24ddc7af90b31f5e3fac0478555015e09f29bbc07700f601bc04b84d926ee06440ca80af0ab609f226ec07100de392473882a31d9205c40478125024e137472f803704f94fb650593dd0362075c0ea81d114fe25741be93e7063208e41ff82d90d624fac578888921ae0f5a9f5c07107ca104c44e918d0f821dbc3bc83a714cd4f9e13891248d7f282c9ee802500261afc390d12504e2089235fca0b27ba06c4037802500264f9c53f86bf13ca0894554831306f607540ec89b52322262c03c840b113a22448c687210bc24fa676e82971d3522963bb91948e431c8457887ef0da210043ee47218e42299c3bc839e8e4301c41fc83a70e421e0c8648aed1586169c36246bfa7ce282c037830914621afc0ea81d9136a262c04680791c920a5c1348e3a8d7f29fc1f093dd036225741be86bf136a102c44e918d114a4fa457693eb15e2222413d8a66a7d70f8497f86c30c7e2b829f4c7fb0ca61794574858b240b14fc55648a58b622b0c329853515d11b163b887c28d7f29fc4ae837d07c24f740d8818501ce02340ee813d0d7e05e42f2859f032a216c452840a8d7f039c1be83e10b8e252440087fb0fde104c5748aed15e2227444f872f0ee2463442c88d90a7e4c1c3e181910f261e4436286bf0ab612bc90253e78622282c9ee8025002608942139124a7c70fe41d35143a7ca07dc527837327c6102c8a18334a7cb01bc89282b914154f8e396873515d20e543b653e185b60ba41698a30a7bf07dc24c8489004a004c1e183bd078a0eac4c58a4f044e2bb4533873b06f20c1c3bb8335146221fc1f38891232a047c15f89b503ae2b442cc85791ed14f6e17582fd05f64f6a894c06f05720094009822722520f24011898aa7bb0b7c17982ef27b728c453f830713c94f6644e918d0f81241601b8904825f442486e8287050611f4005812ea7af251c8a28412a7ab1c1c49353d38f2623644915337a66e018a963c49909121ec496353d18f6216621b5c36b05b1488e3bc87c2809b0e1c3a8821b2255012e025804d06a51e061bd878104a12b6e0c1856d0f252aa6009801b00c5265e4cb8adb0af62aa2905c7050f5e1aaa13fc2970cde0b1c911427d84fa09fc90553cf8f721aaa9e6c299096601f24cbc9970aea15e455d4997930215cc4cb53cb915e23029e4c44108864e2a3f0c7e112b503e603380f923b14f1e12282d6a78b1f4c0cf85c0a78700f49d053c1a12a4e9e9d3905f277f02747a453bd83024eda9ddc0650caa018a9dcc1eb21e91ede3db872aa76f0114158808690eb1e7439546c98cde07ac14a86c910ea0a129dac05500cd4cee25b933aa683128c9a053b38946175427253b18596437a9d7c4950059483690684e4a3f302cc8fc8569222a497428280dea39700448e5490d8d92))) (q (q (ReplayFast.packedGroup 6 0x194c009801b2309055e009801b12b6467c1ca8062814f282c9ee80770096126c24486ad0f5e4602047c735066901ee3fc839112b501de02582ad0912126c02587030d51012e0258077014e29fc0c1808f05b606fc025807700f6293c0538a7f06e608d4180830f060a28c457289b507c2069c0ab859f15e21d5c9eb87c4846b01bc0128013045208d473b4305860228c404682a51e1508d60128013141608a403a408f809601dc0538a7f23460ba451893db15ca01ec04780250026282c11493dd224906fe0258077014e29fc03781f7037e0ae49f282f3141506fe13b807682af01c40ab41838372071c0e581c1136a2574568898b034e0d6c07785b10232018456180d5152614a455640e99c923a1404d8ec8814f01ec0128013014e282c11493dd04ee4492053c07b060e28c41c68a4f00de0c341e283ab07860ae457691a914ce262c0fb877727b60f9c572919b15e2029c43f8891231a4654160811f0f8e26d42cf81a6814f2bb439d833506f2194c574407b80f629fc1d48a67060e28c41de827b141501ee1c3806f00f6029c4c580e91416084c1e583b105722bb453382db06020c3c1ef877714622b94208889d113e22448c688d9232a220c980811f15e22ab44da891501e24554561895d0a622b42074c0a713160e1c03d806f27ba01e473c80e904d239da053c38700f60f241d983cd1416299c57693dd014e034c06d895d155a14fc29e8ae90cae2a4a053c77707be04f4038806f030615b4053895d06fa102c44f88d904f628c40df8ae5061239e480391ef1f0906fe3458794814f01bc0388183070e046403080f315262b0c296852915a21634556407b8372071c0e089b512ba262c07780d3023101de02589e500ee01ec53f82f706f6029c4da9191037206fc1e58aed07620f242058a67131622743bb811f039b22448ca41bf809601dc03d8a7f014e26d40dc919113ca0dec17b8a4f1552102c450889d113e45c444888d9037e07345788235066e1cd439d8ae915da0e5c3f0423594fe06e405d8a6700e208d41e7898b023e44bc3d88fc8846b299c527807100de2bb41ea873b0eee2b6a0e6c1bf14ce01c403787792606047c4c583cf15da1cec19b8793017615b40c141bf91120ee41db8af115da262c39d8771066e1e4c2b6912e814f012c03880a714ce0fec0d280ef1551029e025807700f629fc0df8a4f13ca0dec17b8aa9014e28c4117913d11e506fe0d3859f13ca0dec17b807107960ec41e48aed14ce262c1ef81c1081622748c686c515e2055e8aa891508062b4456181a50a6203bc4ae407b93ca0094009912100e201bc15c8303077a0eac20b83c31462293c533898b045e0f9c03d89b501cb02340d9811f1ded01ee1ba832100e246740d28ac301ca03bc3ad888b12ba210c0df80bf021101de4f28071004a004c1128aa900f601dc8a489b480ef282c038806f02ae01dc73b8e3b030e399a0abca0b13f60a5407481b3077e262a03dca0b27ba004c0128225224a2aa453f831300f6029c4da81b9052a03a603780a9852e3a12053c071239901ee5058013004a089403780771cee38ec04d823480ef01d404982991e5501d614c8ffa809701bc03b8a7f01d201ec07482a505b603a403b8a7f00ea2b440d8804b014e0f241e783b7149e2bb4533873b0eee23cc451889f1072236405585d50f25029e025806f01d201dc53f80750362126424480711316079c08880a71cb639b40a38ec50b321ec476640a793160b6c1468ad1129201bc27184db15ca0c3c18289e514620dec1f0822f08162284451889f10ce20e442a824f014e022c05485d502b202bc01b82c702ae3b6c37f8edc82af19b40f5921d0d2102a62ea8156809703a416d828d00ee29fc03a8ad103622524009801b0096129c271809715ca0c3c18289e500c628c41bd811107c208bc20588a1113a219c4488879049e0b24019866f03d607344c580a90d2223f48849347262a1dec0919194815301c477981451e0d012e07482db00ee29fc03a8ad1063200cc02580a9079e05e457690b30aee07341a240a980e23fac4c581e7028a04447d7404b80660b6c1468a7f15a206c44a4807109660d1408881cd13160d443c583b90796299c52783df06e6102c45088a322e220e4054804b066e3df439a814915d23eb43d8919e80970c8c259803300e2051405e8db50cda07ac025921e86a3262c5688499091201c457685990af23f9c0a28fac839b040414681b1027a0f241e783b7039a01f45278aed14ce464441383730e761ddc20591bd1142227444f91711122236419b919521b249a21a2c033051a004c00d81e700c604f4125807d1056217c1044319851a2b440388fcd209a12cc18c81e703ca26fc0b8818520923e542aa891c863301c47e6810102223e540a280af0062262c9e683cf02f2209c5769049237a15cc06340e9941603a40ef8319068a0a648af434594160c6403c898b00ea2b4407481df09c6025c13b89e51552045c088834513f63b948f78f2a868b2b4407881790baa2ab48898f44863301d456880e903be282c11a827713ca2aa408b8111063203c48958aad0e8e14e4574431995a21264244806f13f6175474d8e9304fb05e49e8423580de3a4414b8ec883bf0094009819584d20892074ca0b27ba0094009872080ef01dc50593dd084e46a203bc07500de) (ReplayFast.packedGroup 6 0xac49ee5403916e14f2a00c03909fa143a9ffc4b703024992058c03f021a02c406f53fd85764fb29fdc5030e554fe60b28138a7ef03bc1b8433d867a4d2a9fac10d016203fa9f9c9370f254fc687f93ef9166206c9f6c66d052e48529f5d1ad21fd4f9e87f803b0c0e4f969cf88b2a7c3199c13753dba7b64d6a9efc555028625729eec17b00fd4b1627b844a923711d448d92c508c94f6e46688ad23494f5e1fc82d0a6af01041369356a79f181c9e2c4ab273f0a742e1866d273e43a614990e8a77b11bc853539f9036217c10482e724294e0e2aa9382a73b11bc7065383828615fa8a0c29d0cda450295ec43925794dfe8b588ca8457097c1155141a28249fa9bbc62d22354d5e19e8220a53f0b04149929ea283450490a53538312156c2d553478ab6213c41c481d912620729a2c0b302c6037a999c17b01c54c16059816526954c0e2b1813691cf153c2e688e6a53f49d48a08af0a4ff181c14e86909f874a7c24e4f7f8ac649fa7bbc4fd1f29244e4898f77029605447e14f7792263ddc7bf527b843e49ea973c22307820c72925c01524954b86194832d04514b6e824927521694b6624284970d551a6625a86a70d321ab2091c66f10de22fc0918288a5af13f496ac07d22ee1132424d23f1092486a13ac42d04ea0c72968c2ad0f721a9a95cd23f252345dc87c52898ec211a2943c2ad217949d60f59274a49f12d492750d78902435a93bc4bf24db156c446526b8a9e19bc94452698e064e427f4c5550a9e3fa2877c03f21dd494e194832b07b148ce197832b027103d607a80ef2695488e7fc81491f71487e46385a8a43b02cc0b28047067e038a90bc4852423125c3565205803200ac11052018902123c35651f98ec603ec1b8413187a604c41ed51ef8ec24b628e6d26b240546be25a87b902f246ba8e3c4230639469627e9358a34703bc08c519d867e088a3a0c03b0e8146460ad91f8a30b00cc96a51818072485a8bec039250d1f5e257920089b71f5c26d43458e6e0d120abc2f902ad09fe255827ea2f312cc9a2516d828a45f28b5c4a5268d457e25a92d0a2ab04fc936468388fa1a0a365c6e90d951be615486f8941712ac505488989522222390c3790e41265e09e8996a2a717849e2514b89924cca085c03f0215452638192d695e312ac57845f5887e17d2275c43d09d524be149892ea18f00e48634aad89722ab2047c379011d450e020939ca27f0f94362459d8992167289ec3eb244544be2569382a253178c9bf512589564ae2883c3eb260543e625891068f57066c3d5426f895609bc22750e5896e4b82870c4b7277936463fb919e81e30e24078467781e645e22fec6770bf924963b18924864b0c946c850d7891e1aaa144c66f051142f625a93ce9bcb109c18e46f9896a09dc38180410c2a088c37c822503de07c435387ad1c66007c6f24e3388ea18c41c5865a9bcb37940344e29807e019a70ec0ef0359381e2b181610b3137e60ea93349bcb467c3314dd58f722bb26dac54f0b55369e02a8a7e9ab713e42379396926b00fc08889349847454c36c4325864a308a0cac041032930860cc841d03c50d3e309872a864f011c9cf4325864a30846fc43259c3a0d3c192802f064e369c6da807e864f00e47034325869e0c94024803d010601fc70384b7027a38a40bd8da71ab620fc458923f08d643ba192c34f064e0c9401e808300fe381c25b813d087238a440a883b1ab6369c6dac16f013637526adc327064213fc0664a5d82ce29721a7cc211bf20d3c611cd5b012e38721a7c28d06460c94190933d054e38cc6f29315184621c41a7820b0076381a611c6071c0d308604e8e1c95e30a749484aed8ac605b42cd4ae9a35a1392572c14d24652b860af83a1033204ca56dcadb00ca308c0334adb80a6014486f826300d52b460cd85671587057c09a4aad856e020a554c17b24c92a4e2e88515098a16aa53fc03f2179299e0c282bb0121293e088899e946301048724a0b89fa4ae24fdc04121c1279601f91e6936b0a34961498b8aaa257625491c6929313ec2bf491588da43fa453c34f10e1222627c921090f303440164847904224c43c94843888645aa41cc13f24ed1f8641089308fbb04fc93447c78876153c262888c8cf31b7436d84030cf216d43ed47c58ace4b6a3abc7bd0db11d0687c844e8dc3153c94446db8dc2123c36d4721811e452c95346bf8972021a2bbc0b3026514f6262925289bb03cc08c44db8fba229c1fb83d6872f1ddc3c9436f8e6e1ddc1adc6870f210c1639b830486a308cc35c8214868b1a343c843198e620c361c08766860b1a343bb8790846b1ac43e041bf893612448d282d282af0dec053c73525cd01de397876680971cec19b402386fe1cbc3bb840f22e61e42009c0770096029c0098ae902ae008c57293db2301008e33e86a3037e29fc37a8022837f1a8c576872f0cfa0eac1de8a67149e1ddc0d3c3790f2224dc0c1d14f0ecd055e33e849b093212243d786a515da1bdc0118a7f0786201c1de842b131616645688a4f225e15e41bc935680470b4c5188aed0e5e0dfc9f083e1081a008c44f898b11b20edc3c8877714cd004e0538077009619f424d848900261ebc3528aed1006200437b87e914fe2b4457893e103960f943b880230822262c44f83c911b24d4c52740138096126c24481570d4a)) (q (ReplayFast.packedGroup 6 0x1b9404b86fd04d6015c33e8041276a430c333826f0bfe077ca3592b91f6609ac9f781110c8e01b20efc2a5084e0c4c0bc8041032a077c11192e103e207bc1a082d906d20ffc1fc91db03c60f5c2ef858f09ae19eaa38c17323cd51ae04b90b6a8c70444036468f8c0e1a3c87f4e33853238caa24c607289138cea318e3300ae12b4a3588b30b8651c437e8f63095a3cbca3e8f74a8e3015c7199463095a51ac459881b04ee109c18d82bb27da3cbaa35d0ff12323b92a31ce3304ee0a946f286fd054a37943728057006a12b4a3188b5115e20b4467807d006a12b47b18ef51eea4d6c0a2931f1ede3c242ff924b15a1518e25689191de938ce14c803f04ee04440318049003a4ed401a84ad1c6605cc06f84f7254222ac45788b7119e162437286fd137e171c2ef88f109ca3d3c29e8f5c8b1300fc088827700c600740b980dd01be01442138de5137e0ec418d81dd0bbe16249fc83ff035d38cea318277007e0444031801d007e044402b8035095a51ac45a882d00fa04f406f80dd24ba1414194871d084e079c0ee85e5033e1b4e08591e88b6705c400dc03f04ee044403180530042006c00e806d01be037492e850507161c9427784270c320c6c0f381dd0cb638cc2f285b30da61272a35d2a121fe13e4793546384ee0444036943f0c8e4fbaa1fc277274150b6917859ca7df0a948ce53a1884e518a96dc46b008209a4033805528f54a463ae875f102147ee4d290dea2674fb4825492d925a079a796d1eb226524b607781e280af10cc383947104ee474c18e82bb1e5a50fc02b892d23f611ac035811125224fbc9d052918c0e0a3401a84ad08724a4433384cf285a22cca42881b25b550b689284f914163eb2948d0b528d63ec49489124a3f7479402b492d80ae181c219870704ee0c7414680350c56520487f912508d601ac088846f2859015e219870704ee0c748e98de31bc224b4235846f00d65184823810f0222045c8278055276a3e5433384cf002a47ec2f1948706e2091402b851f09da44a2a43c4010f62203a8fdc28d095a10e482490f910462234370855520962b447e6492d88660c7414682bb006a12b48fd904f0cce133ca4390490bc6447c7ca8919116622ac45a881b105e20b403e813d03c6061449654878cce00d42568439257213e47ca92a111562234370855520961f147e651fb9bc2378c219831d051a0aec8f582cb28c2437c8fd904928ef178c4df51fba572356c7ca88ab02e220bca3b91faa87f3cb4219870704ee474ca388f25287e43fc505846b1dda0444035543f85764fba796c09708e63cb29d0d3a122513cb679691e588661c1ca2091d29e5b10cc3838277063a0a348e982bb28e212b4239943f1e4618ac23a80551e5a29fc26091e5290d50fea3884330e0e09dc18e828d23a60aec25684bd287e3cb437394891e4e47962f186e708e6447c77291a51166170c485947f23ca522e3c587bd101d522625e8473095a17545748d5aa87f51c42398d6d1ad610cc3838277063a0a348e991eb0596437ca4485c70bc2178c794943f1e4d52260f389bf02e2521e79392b91dc9521645988ab116a170c446882d0d2a15c403e53aba75622caa41c8b722955206459885f103619b490a82090576092c8bf547f8cce1b9c349547d8c0e199c3738690a7fb43fc459831b10364ff2a3dc47308de3d3aa3cc4810b7951de0c2935ea76b11d49da511f8222447aa3ad0df240551ce37384e4a8e309ac383843328c551be30390ff1166217c40d946da7fa0c6c1258208a8d713e485a5469859a1f4436d54678cc619842fb8618a8cb4ff418d5463854a0c729f0c24322754c1619f9304a4af005492b531f8dce4f82089c17102254a2e0a2928b263d51863159046a8bf22bc505545da7ca43faa2dd0210c0e3fdaa2cc00b03d226ea538c5df14e14df60bf937ca6070584981545782e6165aa2ac44503e200b2070c32901c1514e9f68f94a8a30e141b8544f88de4192a26c46f1fc946062aa9180a74313dc8925247808a4e8248cc039248d1b5e2ef855d12311b4636886d70cb5238ea2388e324355036373940ca86f19b4a1b544ba47e2384a2354498cda09baa23c55509fe051c2bf54458a221712a1fc54f09f250faa21d1ad262d510615d93f0a87f128421c866d2562223496e88cd11561394343844aa6334c649784279a1be0dc413c8062a7430ac49d0543d8ec61d7c2df543b858219bc0f591fea873476486f806aa86f4f2c87f54358cda502aa11c4f90baa128421c935b119a508c9a052f1897e4bc216ac7e705a950ce5648ab70a562bf2a18c4ab089e240434a542f88c618dc234542d89fa3eaaa15c0272695131e33384c7111950a627e87dca57f1b9495f54278aaa4ac2a12c16300fd507628a941ca67f48fc27f814d267e22c22d6c1850b591dfe33682930d2519ee01581f1093a1dfc33d5405808a5012a11c47d115a2374a10c44b0d0215f2a0fc4b702fa166a93ec16324f94f3e2d885ea91f3239447c8916867b43fc01d93cf1165045608a833ca83b041ca00541b815e04fc8be54198792089a9ccc00121ba4e62a0bc55522d54dfe9bf84e48d1f22cc2e1868ea82b181c3a0541395d243faa08c55523fd503e3e785dd1021503630393e0a29b45343b3540b8076181c14e826ea8130ca41968226a80f12f425f9068a80b) (q (ReplayFast.packedGroup 6 0x49a22c7c22324964bac2c74a678036299c6c7808b1c36024c8104e1b8036025c5334d8f8036299c04584ad1b1e478495c80972166246445988ab103620bc45b842702f2386c85f86fd0c56474c85382bb23a1386e70d82a5236e413270dc179084e09dc18982bb23a246dc70d51e194ce09dc14680971bca022c38390c0a3a34d7c8a5818523a242e270dd04d2856429a6c7c08b012e3eba533c08b1de6022c7af808b14ce028478c4a67895a022c48c88b5105a22cc40d8d8f1b1a09dc01a8a671c3601f495c813d028a3d9c78384271bca0a942b191d31e564e8c15d81eb24ea0a0c7b8839b1e5a04e408b801523c1386e0458a6704ee0a346f24a678e0e3dca058c1852425006e13b803f00361c0ca578e1b095a00d492680b10bfe113c45588b5105e22dc416807d012e024c09e93b52952405c80e84c9009e452c0a482ad203e3f0418b85670166299c09a40b184ee1c0c156831d062e105c21180b0a5eb09dc01f93b4a49b09dc97a801a8f4312d43d9859b0f424932a57ce1b003652a4a5782770e0612b401a82ad062e0c742148417084602c42ff844f116a20b403e91cd1e26053c7ad51cd81423c72058c03f23de1a9c3da83c100f60f1c32d82450162141439491cc816300fc05880e3065e0dc2a57c27725eb12d438182ad25a205fc3dc928725b20c5c18e860f0c26494c2cd92f50cea105c280872b06da0b62a54c2770e060ab46f2549b82e2109c0f34d7f9afa35fc39551e7855a498a7bbc4970b35006e70d801b1eee09dc01f808b095a00d48f3844d115622d404b8093116e20b49da9021216601f4853814922963fac3e290b8a3cf022c27c809721653dde13b803f011612b401a80931eee11344558097116e4ed481090a7022205cc8a5842703ce177c85c4f7784ee13dc2c4808b2935006e70d808b1ebe022c00d81f701420a947bb401b895a00d48f3844d115622d445788b7105a233c03e813d011609dc01f93b51eaa12b40398f5f295e028478c8111084e018c0f380490b8e14f42728f6b0dca177c2f084bb0035479e27b8277007e022c7af80a11e32479c27c94a8a95f130425e8f710c563d52a56c2bb242952ae917914aa95305cc7b3549b812e40827bbc277007e3c646c68d8f1e560444a318f770c8e526aa37d34d28dd529e05994a582b60372a48d02902923f1270dd4910126386aa51c29520a5527e23a84629c37524413b828d0116025c70d8703293e379414a8ff69c3700fc8108e191c3605c408884270626018c0ee94a1803a014c02883ff02160dc2a48d49104ee022c0508f5f293e0a54792549f8c2a4fbaa4dc063127a0c72a48c08b051a526c13b94910e063794a4ec2951e1552461469491293709dc9f783270c2a007c5278f18a9331e6c39554978f7212d435654958e3a1412a48c2951e551a663dc8698a4e700fc033927300d5523677692b91eb551c61c5876d0e86089aa37c371127e0c6c1fb86dea8b709dc9da52d78f3a203a49fc2cb2919038619780e08117022c049893f01160a64256803501423bb40a592d6a51f052c03e408b81160a9402b928f012e4f54812528f80ae022c15293d51e3924fe04582a504d20a649f7832721e2191ca3842c582ca24fa05ec7610eba1982045c299095a00d4162928f058a0a6402b867d095a00d421c946f1e263fdca2d8f8b21fe4fc40f588ab116a022c87d882d102a02f403e42c5853212b401a82db01760b14a3e860727e219b40f594310e8243ec1179490858b02ec14c80570cfa12b401a82db28de3c4c7fb945b27e219b40f582c528621d0487d94918e760dd419b92ed04ad51be14c8057006a025ca488f0b0dfa51bc2148f1ca51f51f404980a121fe3bb445a814b251d524e214831ca92300d404b8f0b281a3c6aa47c329065a08829eac42927a952361668370a8fb024c0508f24a8e30a94a3882bb006a12b4a3e5445830a5112a43c2bb0dbd51461949450a90307ac98a547d864e4fbc0f485ff25464abaa38c2a5062d0c562148314914f181c9f688a7041151b6219870723a551ae0af81dca8bf1c1c18e54538c0e50c2852c47308de429296dc6e5274126a621389a8a15702fc87d4fb1895a43e48bb90c69c1f181c3eb41df899a223202bd45300ae077c23586fd0c5601b4878827723d6043c08b846f1c1a383c1b891e91e5a24ca02bd2db1f62077c02b942b08de42aa96dd2db1f6312b401a829928a6517c827860703be19b42359463084e3ec450588b30b86217c40d86910dca51b2a2fc05728a6414414c81df08d6015c7b191b728c621c4a2f8fb2a8a711cc0ef543f916220fc067484f8ab6213c8c152db83be025c96d542b84d601049da52e180aa119a909c2bb26bd44ce909923ea18704040674f7784d2472c5274e338ebe1b6a33dcf01028a3bb22d9c69108f6139226bc33f09ad163e1da8138802f009c00b80e28b1300fca3841df8532077c7198057006a12b421c85b3012e4144861858f0c0e43fc33384cf290a09bc85b86e50b11163e01a90510b1e430c459881b236d16ce37e8e3303be015c33e80730cf6162425d85b28cf71bf413b8035012e109c18d82bb0b1e22cc455881b105e22dca29867b26be06147bb92b927da41227bbc17903c6177c8a591328cf74fb4a30458fa54243fc7bb44d7a8560c9a0f8c39b10f5077e01a8e33287e) (ReplayFast.packedGroup 6 0x2522a8fc18f0ab6173c916551d8c3614448fec7cf244213548fe491b80aa246a263c43b098d546e13893b4aa3301544fd551783d62052a8ac187163d493e307924ea40f199c90390eaa2f3199c8bc52378b6248daa89c03924d15446088817103b94d0e242848126be4d0c998550f8aaa1724a0cc18f245933ee45588b7266133cea0c822499ab0dd49764ccf99f63354667854119e53356296852f19a9543600a801d00cd542e14d829f20a554267b2907b012a3b3a67dccef19a214cc67d55078c0e3ec2a82d4b11d6213ec72b54b189fa52c2a81c3ff05ad52d6756804f1c7d4ce601a94b500f948ae25c8dd29b6b00fc8c8456b8a2a17246ad93391b690e962b583a4952714f49158a92a66b4b2c8a5525b8f5a496a856c2b72585230e0cd93348ee717848564681807a2ab22f9c5f30d021dcc461543b851e50ea916c4cd0a2a48b499854f3900a1db2a5fc1db071e1372976c33525da095247cc7590be223e2a4ad0d70dbd4f6e28380b3022a01c48bd94f3221601048f493db01b204341b8822b03de089c016874f10854f6e9828506a2f71c44a4a4e0589424f6a61cc047067e08a25f1cc3917ae0b7c5f14c3985ca0bbc61c4dc18aba48848bd88a889e713cc07b80b89b1b1d143b64d89841238026b2cd570412015ca7f4d5784123814a818d57012e36349b98dd71ad637046c494bf1ac937062398e049b130a5495c8dc11b11355ea818d57041252a49b954a5807e5292070c111007e141407055038412540c04e93dd264637d2a81c20927ba3632a76c04311aa05bca7654bf82e252faa52c329065e0444a52412da1ba04b40974e0584123814a818de701464f7469f5503a67a540669f94ff812e35daa7ec62b1bfd53b638b872906520cbc28280e2a1fb00fc87e54bf86560ca421382ad07a137061568dc09b8b159c195832f1b890cb61968329008e089a9eec17501094bce0b094eca46719c425a92f2a3770cb41948615255937361958329055637326e9c15d24c90c4e16c83129b9b109c1e84dc5833604ea6e0c32b06521ee40bc83d89b7b0a446ab4db980ba01640164dab8aba166a6ccc2b30c2a46ea104c209014a02746b34d7f807a0cb419482b104e20882699c04f21b50f4e0b492328413082404d8dc10412026c6de80971a664cf46e984a525823714a7b8db9007a130c48a846d1162440c99d82ab27ba373403f8d9909fe0f4c09e8d7f08fa16126bfc439267605a46e691331b5508266de87270e461c5c3948d670142349c99e94f7258236346b58d7f1aee11b448a88b310be0a5c303803b0cda4fc4104826f057652fa960c06f258153ee236801aa9f311cc00d54f7854e523a960c03d241d494e0bf9252a4670d7c1b1832b065e04cc96092329bff11cc2388dfe9baf0aa4a4743d386560ca43c58dd708520f4aa47c269291d494e3dc9252a83711cca0d54f5a56222e2907c32d065e1104907416b82d653b2a79c7170e521412a78c16d29d953be39d83968d7f0adc35f54ed8ac648ca6decd71013636f29fcc4b1095a4242927c613249d4b5e383851b0a32189c31792d6874b02cc1d293f8a9d7204c407876b0fa60dc296bc41f0bba4da439587cb25ad53a63a8872aa9cf4bb419a54cb8956532a962c5ff25894db6309936ca9cb11b404554e38e0e334a7f0c1411fc1537e02382a504d60cfca6f54e1891a166aa6fc0e3004e0c9aa6ec04327b95076256941ca9b7128c9a088cd25e15366024845aa9af50fc22654b5a96a209aa6ac78b0b0d534e0579184a9a302cc9fc4905895e2412a67c38104a14a3e018928ea99b09dc01e93b490a7214c41c532d82a243e49968828a1371294251909aa99712cc2528eaea6a71164359935a91db438c90a4853a6a6214c47654c994c6236a486c66f121a49d2a63c29705323a32a62c9fd04022832a61c0f30a450a260f58288a38f0ab48e353dd85564f72a60c297041152fe12586e5297b0aac18b54bb8556020a453c03b052e229aa06c03b281952e67308e7310923b4a697cd311a5e0dc2a47c041291d52de2368d42a54700ec9519274a96b22bc22954b39d2211b474754b189f23972a0ec4a109523b122e8c5d1283921464289214a447053c91145478202151a8fdc05f23f552be21985e303cd4f5615293d4a8fb0ab4a3e54ad8c96202aa4ec2ad062d52363838429063551f638294928f6f0e6c1e947a58f4a1eda9dec13b026a0eb41db831ca7530ebc09c52eb871e0462925c473277904b6046812c84b7096c92550c3a58204e2111c83f04d2472c111899f0662430a133c0ad15a1096e133825b06e14b460cc83a1260549a691f88b1220620fc27f8849015e511c0c293a9018d484e29e91d1a45e2462533c179084e0ab43dc83db25a201346f2401b94ce006c8e8921324d2025c049924d1b1e3fdc80e92e7852a4ae2934d21323a209dc53387030df2025c0498ff7052a12d401a82ad250e1ee418b8665092e247c15d91092429493604b80931f15363e1548d8ea42752a453351d194ce006c92694a923a2484ca4692b901423c52909d4a9055a363c909524d94ce006c01a84ad23c217fc22788b5105a22cc40d86f904ee1c0c15694a9250e19948e8921300fa052c18b94ad1e15484ea4e829528f9478638192d0a3a33bb40508ee29c3744ec12183709b1f1c0c135861525ce))))) (q (q (q (ReplayFast.packedGroup 6 0x444328912b0e2a1c4c9c587d9242233f4a8494f3176201e46894cfd934233bc5a48b7d0b462ccc0ff905499df4f8467e857b18ae33bc177807926914846900916524221702667c04107820ef41c483650d4e1c0421a81d301ae1bd41df8085172a32f4078912b0d321c5438987470fb2017c32f94370c5e4e2c2df89a117c64dbc8b484fd199d54ee04f953981323912a9bc0a3212132f61b2836d065247625cac1db100e10d25c6cb8d0af215d465d8c6104f632625c6cb8d196a315c13d8c90971b15ec65e8c6d04f6326a5becb9516fa15cc5c655358912120c11b439f87d20e7a1f7c5a507de1b1251bc3e9023e1ddc51b8396931b2634009802c92fb25f44bf802caa671aec98354f38b3e530c2d154e196a62d145aa8b41167e2d4459287392556248418650f38e661ce45d14b8997462e242958b829a2f407c802809d1e2d3406879913c808b011403f4cf7890253825e3cbc70aea15e46804bc799ee15ec68b4bbf8366070c5df857b178d3466801901d013a3c52689d4151d8933f667e8d190a56344a9f0cc130af6309a8b2c481090a17020d4c1d307ea06a2121c3f3048651424c3c1d322c926064c0899290f3034406b830307e621e24c0c9810a72261a4c2c983279226142958527132a53cc4c4462191f6188284fc4b711e93ede76c8fb72572427a43cc38928a221e49f08316aa63392c04d8e86aa5f07bc11245958906124c2ca552d8b8a17aaa95d52b16853dde2438f76aa572d14a94c53b16a1548e1319272aa271db403d88050b2d2dce3ae875f10112dc65b88b770ae62dca977c6ab25b24bba8b2c3f522c952662cd85ec89eb13d43c4872aa8a71d7c1fb9450a897074c8d1543787e61d841229450a2cb04cc0d250c3871204625c9cb8b1e1e02847a14b8b812645925c2ce7b1d5e026c71f4b239d92026c7244b1f829e2d22099d0c302652c7612082470475168e58e85a3170a169c5c945a38b4a168c5c54b1d963e2c742d08b22a82b3a8c04e8e44a6df50549aed36f01464d72a0ace9d20b2025c79853a5a6fe41843739058a6ff1bb4374909696932d245a98573168921e619482628477035c43c4237847608da978c8d90e5e1ddc974c2970f214a663bb83eb25fe25041499298a5571de48c682c1260d2226237888924aa14f294bc4a526fd48be2a785cb245d36d60888db4a51b153c2e584a909fe48fc45588b1115e1f1c88188cf0afa19fc978522f82a2129c018846d09fe4c72845c4a90d5108de11b802ca10f1cc43b3508182fe1a6283cc66d274941be3039414a0c710e4254926a8c1f1c04307503f8c563cf2114c75304511aa60a395128ce7121c97441a78e6a069a307c60f0ce61e9c30986a68c1f1aa435586130c1e5262699c4c91a65402e8a5922f21fd3f7633792969a6719bc6994bcd8bf207d22d8c5b12519160e25590ff179a22c423e8582979b00eca2949458e2625125ddcbcb17761aec5e64d33858e34ca637cc6f0ecd251638f86188a472514230c6b1219d03f6492802d08c203f42914fa38d7625163e086f11222251279fc2410bf607d2217c17b085d2186a60886121d13aae755907908e6418a755d07920c63cfca2592ab1f46420426195291d56421c9558fa30136402c3e28fdd0aaa512c9558fa302de10bc8458439280a50dc81f4eaba5563e8ca91900b1d5645d4837552788ea29fa1a7c34f0d4945d601f811100aa11d40324eaba2ea3aac9558fa32a4e153c840c8d5210154a62509062aa4f549c8ba8eab25563e8c46a90810952418aa93d52711723cfca409062aa4f3cfc9558fa322ea3aac262843b20f2026c805816f085e4ac484552aba556418aa92c297236d511e9178450a6ab02bc01c8145223a4e5a955d52526aa00f48059079288e4204a0d92ab1fb95496a23908102ee512aa40c46f2295511e83c9481210e172c2399481210e45d4755854f09fe12a401c8439247e4c74a2388aaa903512c83c84730baa48fc45891031166206ca9293f91fba066c2b3815d026a04dc00a839b010201fc25c828d2116491ca40903eaa4b402ca91d07901363cfaa3fc0af25264ddaa25d1751d55511e2a7813d24ca12e483c908b097e4ada8bad1751e7d50561509338a6ab402c75580a120f14d4608387dca2e7013c48244ef89e213bc09c51618cda4f2a893c4ab2829448e47d890e98df4d543784c6b881a45cc1b74c658eee1e4451bd3512329284610087208f2b1e54385879888230fd40eb81ac868f10541a3841093ef2ed463f85a718cd27ae39a9161254d27368a892a69393449c89142e785ce27244e682e113d5272617882dd146d0b9e50889c905ce27da5d8cc6b18ca2ec42d38c6e98d731ac5d785a1177131ae2d185a518d5238e25488e2a67312b499c525b896a496aa0dc4a128354cb6258932c9c0b11cc70253f98952511a9fac4a528fd4dde254944a84bf097c9bb52f189464bc2011c3df0045460625491808d97133c36553b9851e4ee26e6c1751b994a6e059929aa37701048dd509b8942426a9cdc4a727f1479e38291e68daf067c36b528180a24fd28d2c473234901de1c08076a18f12a4863523781f648da07bc0f7250137261048dc89c33355c70c5399a8124e6a4aec1870bae13e4254855512ba4c749cc88daaa4302cc94d93da8ad713142b55155830e45524a4c4a30baa) (ReplayFast.packedGroup 6 0x272420c8427077a54bca288df7053234f238acb490e2a33bc63647158af615e462b40b9963e10640e981db05b60b9c09183bd077e0ea41e0806100be4f0c05c952f059e2c7416f82ef0e7a2eac1f48bde81730ef458f93c30222018420c81d303b60b9c0918699077e0ea41e0838922561c4438a80b917c60bbc3c2c7851b8615e42b98b2e8f0b30746138575167502e6088805b00be01842358d8b197a02e409b930b21921e145d88fb69b170b6c6898c35812a028c7ad4b1d963a2f967b480951da92c7e16d82e702460ef41df83a907820e2408c843501ae01841ee83f507e601fc39e8b1e97c7542c6e7473d85be0bbc5f08bab164e2f9c5f28bdf0e7a1a347f84b1f923617b458ecb491b162f8a48dd53b163a3a02173c46b02461a641de83bf07820e2421584290836046406b80d1067e018402d82e712361d7c58f8df1197a30d48148ff9220240426f8c07f2422371c6e7ced1053a3a4a61ac07f197a54ea58fc3bd077e01fc1a1833f07520f0419491a9139248046f88c3522222c7c6e75111a06e41f4880905a986b400c73c8fbb02922d2248dc3bd077e01fc1a1833f083610a421583a907820ca440486e5123630d46e39211169232f44cb814f029248047dd8df1a9a20e949244dc79b9e32f46e382931d2d373e73c85d713922d2462b857b18d9371e65e82ef053a3a142eb8dc3a7c22cca65ecb49132e32f46c5c57919df15d46304cbd97c6282489d4c3580fe32f25cacea32a723a025a3cb9520062c76051901c923711d448d8dcf1be2027c6a8491baa8213d46e58dc32912371a27ac09f014237b2173c3890856046420d84290fe6201c27a41bfa35206fc17346298686034406b83bd07520f041948761286e514412084e70ac21e24421891a89eb0d0c06880d7077a0ea41e083290cb647bca1b94510c520904273856109ea4f2448dcb1d0bf70b9c8d4456189364eba273c499092600b2091c3bf07520f041c4832919de076c8408f772396048c249855f0ac21574864911109ce035c06883432a26246c403841b0cb2018402d865b23de00b42fd8d8a8cb3198c8698658923733bc0ed92170245197e2378e9e89cf33bc142c1db2185048e67781db07520e2409194d10231048e1e08cef03b642041df859b0906472c67b83892a9a177408c80d701a20cfc0d5812300b2018411b8db928a654b43898f3f0e4a147a091d54f07820efc67781db210233dcaa683890bba06ac516811906860cfc06880d70716166c241849f077a4c3c8e58f770d320ea41948c3529c2105c90091e9123644eca28802d163a07a432f865b08d61bf437285c709ce4e145c9828502462d1c5a2852b16a12e4e00d8b929697028478744e78f121cac273953d00362d2c5c58efd02823c3a5a5cb3f16aa2c945a98b4116a22d345a587710e5e0c8c36188f8aa7b0a14a988123167e2d543618b4c850b3a4475791011d91048ea9884c10cde1394466886f050a0b1c71b8e410876048aa70c0d707160f041df859b09060ef498791cb19ee076c1c4843506ca0fdc9da952d27161c94389805b2a5652cc71e8ea1013639e2a59cccf1fa605048004c35867e035c1c583c1077e166c241849f077a4c3c8e58cf703b60ea41c482db086a0d941fb83f3276a54b4a70938b0e4a1c4c02d86630dca4dbc9b28c35199e54f261ad543228252cc61a554f871233bc0ed81ab02320cfc1de930f0d32553c16d9548aa9f0e2467781db2a9a046419f85dd07160f0484083bf0b36120c1de930f239633dc34c8a2d2a9e197c23589c92aa202a459182972aab3a44aa9c09b1c75554600d82992781553e19f8b1d28a2105c4e440a9815239daaa6c3c119de076c84083bf239633dc7bb8389023217ac3f9880708362014aa5876123de018432c554b8686034406b83a907820e2419492011236530c27a5549a6ca551e14989c8aa8b025433d554385ca0afc5d481b31c714c3e01e92c2a42f15742f5521185222722900c445065251448f481f30059472e24484990b35362e8ed84f499df0efc1e0859701e20ef40208cef04bb0974a974cef877e0f042cb80d9065233bc20c92f721bd33be1df83c12102165a389c33f03ea08ea34cc32907820efc1de871328a6362c3538cef100e420434c85eca1030e2406c81189ba30cfc08c484f899a213a677c3bf010a0ca41e083a9077a1c4ca298d8b1ba20fd41f9841b082e472c06b80d921020e2c90092110d4e26849b78cbd19de016431f806108ca530c5c685a3214a2dc2677d3b5298633bc98751cb87121c4c19483c1077e0ef4a298d8b0231385e1388df3a39627ea6e8c3bf010a514c1e083bd242e480435383a928a2270c0d68763026e1c0caa08db70b4637cc6e880a51c2d36de3b18079176236dc0a08dd0aa8334d469e80a51a99362e0ed842703a6106486f93dd242255046aa8df3012a362aaa0c7630b462ec403c93811a791c4e1de83c10d4e1c0c3894fe19fc24042813ce811d8a026c7224ff1823e3192767d0271d9e05047f84b95813e2e52a9fc483092a1ab25dfce7f1cda2efc7214cfd999e33f4a9ec09f20ab02547894cfda0023cd47e98bbf977e2572667c0a10146025c7864cbd9a3254ec7518b95814241c2389c3bf010a0e241e083bd0d4e0d945ca8cbd06da0ca438086f5086a074c667952f01e21a648f4806708ea)) (q (ReplayFast.packedGroup 6 0x10a420d880707820ea41de807503b642043f98b410c522e745a78ba1173e1ddc16889210e5e2dfc1868b3700c214ec5ba42d187d61d541918891231a09ec883913d0f822d6c08d859f0d6206a41688b21045a08e40c68b370702222a314c3c107520efc1de807503b6420440387f3168218a45a88b4516a62d54397877707d62d84490918d0f82220c35b8b3f286e2d325b0cb51061a2c94030853b168518a631483c107520efc1de807503b6420440387f316822d8c5d18b83174e2d7c4908b611676018429d8b7696bf1de41f5918d04f61f045af86b7286e2e6a5b1c7770d161e44879872f170118a61e083a9077e0ef403a81db2102201c3f98b41126e24e48a789110c5226145b0807704f62d74a1b8b3496c3076c8408075077e0f045d18c9b17052cd617880770d162e645d286b70ddd26165a8807716a518a6498918d06520e241e083a9077e0ef403a81db2102106c40387f3168226143148b55164a0fac97f90d30d6e2d324c2cb3b174e434c1f587790f821adc5cd4629926246341e083a9077e0ef403a81db2102201c3f98b41130a2cf431483eb25fe50dc35b8b34930b0e241df81db210210a402f87510436013406b80d1130a0bd48d48237179a36e25a0cb4116ca2da45b58b6316ce1a2c3b890f30f2224dc8a780771656018429d8b608c5309ec5934247a8a2091c314811897930bc41c08c9b125221a44888bc9191250dc65f8bcb8462095a5e4c2f10d7608bc3778297299d2eee1e083eb0ef20e7c883913d0f82046c2cf81a917762f2ca1b86b71791326e399830c97871de4448918d073e441c89e8c9b178532f6883913d1937046c2cf81a8968f076c1c48b4702312f1e39c8bc699332d445a28b5316822c943998b7b06192d1e1de83bf01ae01fc5a3833f0fe6201c20d81db2102017c3a883bd077e0f047bb85dd217a326438d861899330f041df91cb19ee3ddc06880d700be1d441c483292402476caa54b47968e076c48d4b7da7922df25a3c1db08522d1c751407580be192c03a4c7598ea3a4c1478ea298eb0a4414a90368cbf197c74e4c7398a2456c0a18e6b08e639b2636cfb9052e3f1262cc42f0c31314614a922297bf3f8475847db8b3e1f6c5d84b4996922f7c74947db87ee1f6a5f1c3f3048644ea5bec44509064bbc30c4b7187ee1fb421a4b1d8072431c27f943e922719c4a4a471d92262f8c7378e5d027e3a02091ce6b1d62051c72b405f877a017c078825d01b21d4c0918b1d0e3a514227ac4f51b7e028c6e54b1d80be03641c4841902311c7638e850884bb010412e473d8286545234ccc5116e11966242848107ea0fdc2e2405f80be2df406b833f0e7a1a641de83bf065201fc62c8659163a31b459186072aa931b675780a51d3a105ca914c5998da2df406b83bd077e01fc19f873d0d32316432c4c6d82222df262cce851cf6181c73b4b1d9ab234e43038d408cb30f041df8c590cb22c7262ccb7d01ae1cf409183bd077e01fc0889026989f261c2bb4b7d87122df408c4be397c6451c7284be3829a050c7274b7d989e017c34c83bd077e0f040ed842716fa4f0c5f14c4b828e39a25f1c7151c2e551a5bec427189e1cf40918b7d1896491c5f14c4b85263a8a5bec42b03b61cf402f8123077a4f0c758838b29622df46254c4f8e7a048c34c83bd077e0f0486181db189e1c549e18ed0989f106421383bd077e0f049e18c4e98a331442bd857519bd314666b857919a1313e6ac8ed11d6a397c753945109fe0bbc16f878504720b9c5ac4c4d807a01fa5f1c293052e40da5e3c39726021dc46244b95829e488c15094909723054483749c98542541a39ec73d0cb3076c5ca805f02460e2419485ed0836201c32c473d877a1cf45ca805f1392313c62c853b18e527261de873d172a017c4e48c4d189614e462849c9877e0ef41e0873d0e2a2e540918b7d088e27242138bc69393048c4e44b7d98ae150462f4b7ba29e24dc1cb49c9aa6e416a39ecb9500be1a641df83c10e7a2c7403c8b711392111c03c8b71163a4f043468b910a822e8a4e4cb7b0a822e0239ec05f02461a6439e81f716f91cf603981230d320ef41948c6d17c6272404f873d053e40a46f9841904552f8e5f1903698db048c1de842718da3fe40498f2698db09a46f94c278e2a43125cac05f00eb1d1c3ae838906521db4215841b02325144132927280bf048c34c83bd077e0f041c480750eba1d1c3b6842b0852106c40286570232017c068833f00b601fc5ca92110e2a2d1a5cac07f1b8e2e525efc2971da11cf6713829f1aa10b9e1738c9b0aea3262173c57b0af2324205ccc3d286e31d203ac07505ce048c1de83bf078202e439e871497573a2c78f80931fe502e602f80b908d6048c5d591ab08d602e402f8bab0246109c00d8bc797163d125d5c3bd077e01fc091869907123a8c768842702320cfc74991011d612d265a48b7d8542528a5a4c29920a5272614c907c80eb0b9c05c89c900ea048c34c83bd077e017c03f8b4920fa0a647514b49877e0ef409182e70172272403a805f084e01fc813812305ce02e44e4807508d6006c84e49c982461cf60ed85ec80eb11ac34c83bd077e0f041c4873d0232035c19f806100fe1e144e48b1d03fe4fa400d807501263c8258fcdbb1a72024c6b64b1d978e2df239ec3bd2786109c34c806100be) (q (ReplayFast.packedGroup 6 0x21a446c92e904a106ce1c081a9061a2d04494892310d223645b18b9704624bc4128411b8172039c1df811b164e06cc5ab81bf05de3aaa0d9c1db21020efc5ac80750a762d7208dc0b906520e241df805f01ce06cc0df8647023506fe02f83bd0c8e0c5a0d9c2df03b63aac20b8119032253746ec8d630126365a0d4d0f30e5e2e0a0c8d5230231046e08d8b3705ba3aaa08dc2e11d5502e603a83bd077e02e45a88b2507020f04073811b169e261417d8eab12520c5c434943717962d3208dc3bf077a02e40ed9081168a01d402f95290c8e2d0a075cf63239a3932072c3f3061610d205cc0e707520e2405c824707820ef41d48c47176e047c0d983c1077a2edc50d8a1903b60efc1d483890232035c06885771b5a2f8c77b808d187d02e605c81db00ea0ef41df83a90712046c63c8a15142e03ac6338763297e035c0688be3187a311462781ab01ca2ed2075c075077a0e2407383a9188a1ddc0c882470a2231fc1f589f7176a047c1cf80eb112e216c0d981928323076c98481bf2336319c5da830b01d6047c1f4839f032230f208dc11b077a0ea40d48bd1046e312498482d0846f1ce43b89301126e453c18641a98352046a0c8c8970366023442d819083531ddc39c857b03520e7c44c893b072d06a607383bd07520e2411b81a9048f076c0d585ed1efe04620d4c1a9177108de1de9309037e14ac5d741a98eee076c9808931231a44f42cf85ea8237039c0ed908100ea0ef41d4838917aa317c62083810eee06a4631811b0ada08dc1cf9107175a050c0a4814707ea3a247c894dd086908de4498941227a167c2f441a983b642041d483bd18820c8c03a8c5f0eaa514c98481bf045a31545d683e9073e03ac40e411b83b642041d483bd18821ddc03a8c5f0e5e0efc1c48397126222441cf8119175a03444c340b981ce076c8408075077a0ea41c481a9023602e45ea8c5f188201dc3978b7a81730e241d483bd00ea076c84080e70352046c39c80b907ee4c2421a82db037e08dc1238077124623641cb82d18a56310a123cbd1146e2ea211bc0b928a608b439c807500be0ef41d4838917b2311463383230eee1d6c2748bb5073e225444c8867118a24ec2f787970cfa08dc89b81f704a508de3a8833f0c3106fe2da841081731ce403a83bd075206fc6228c7f07d64d8435d86b7017106fe5e389371262453c448918d00ee2f745e88771197a0e7c5d441a98dca076c8408075077a0ea41e08bdb18fa318462383810e6606fc64081a912421d9a0dfc3c103b642041de8c6100ea31f4984852b18d1046e37281db0af62f5462f8c4100ee1ddc4908891231a0e7c5d683f5086a32f463185b5226a0c5a073c1db210201d41de83a90852201c3f98b4705a2046c0df857b046e091c3b082f117aa318c62f8c4118b601dc1f586b701ce2482178c57b077a0ea41e0868b05e236fc6fb86db029a4b646d894d11b45091e11b8b4705a206fc2bd811b0fe6106c21481db210201d41de83a928a208b4123868b05e21b6c3148bf7197201dc1c091568c531c4c3978d0f0c52441c6818893286e25044418c968e271ddc3c88c65126e0fac8a78d0f00ee307a36dc1430292051c73c9007085e3e12178c2f105c2306c60f8bf717c21cbca1b92990d6e305a123cbd518c6317c620807707021dc439783eb124224a4491918d10d223643e082570dd21e4211bc05f009a034406b838908360ca48698b4705a206fc2bd811b0852076c84083bd077e31341238ab11566316c11b82f500f234f4a284247877e0ef4030841b06522d1c16881bf02361fcc0ed908100ea0ea48ec8c4d0af61d8c12386db0c5232cc656853319711b6e6878cf50a663362314c3eb0d6e441c89892fe848f050c0a48d34837f106c0ed908100be0f040df8abb157a091c60e804d01ae034411b94510e36016438942478782076c84082d1037e0ea465d87f31a222f0c43180751a1a0ef4630811b08360bc41c08257045a08c4a2887611a0906fe08d87f300ea0ef41d483c1037e311c6618cc5048e2f245fe424787820ea40df80751986018429d8cae837f1fcc20d81db00ea0f040df8d21048e51443b1852b1a29091e1c4811906da0f045838b09077a32041c480d701a22f8c13d8ca6837f046c1688b470fe6201c20d842903b6017c1de83bf07d61de40d489210c521f044a08893220e050c0a48147048e222ca2881bf009a08e406b80d10db654d40438e8691171d4438d8d9b1a6a0cfc62c41bf877a201c3f9841b085206fc0ed838906da046419f80d101ae1fcc403841b03b6420402f8751077a0f041c4832924022df462c8be30db63a1a123c7f3100e106c21481db07120ca43b090d3048d18a603a83c10d761adc3148c9b194a50dc68d462980be0ef41df83c1071218a46508c2b009a08e406b945118ee0bd403c807f1a7918a6194943721a62f9a0d4c891231a2eea08dc2d1168e1fcc40381db210201d41d483c1111618a44908891231a046c2bd8d1f1776330208dcd0b196e1de4883913d073e046c2cf81a91781222e68e857b1a0d18a61688b47100e106c0ed9081077a0ea41e0862911162c842bd8c1900c208e466994510ec614cc6784b21900e342461680610a76339a445c88b0af631ec651827b1981222e62e8c9504f632da314c3c103b64204403830d0e661cbc68442d1877e) (ReplayFast.packedGroup 6 0x21f2123c32908561fc44038dc9048e2f3c5f683c303862ca2123c32b048e2f6461283c303862ce2123c73b06f24a9c4f589211246463446c824717a22ffc5fc83c30ee22cac130c5790f25091ea77814d04c20f0c5ee824717ad09865998b3d048f17340e6c3eb0d8904fe1958329048e098421587f10ffa37246198bfd17e22f6c617877907d60f0c1bc92a7167627ac490813f03990986123832b06522f4c5f58bf51812301c3d883cf0fc60de49538e13165a302c4f58921028e1de41f581cc848f200c3fa8c0884831c0411fc0750e1219f46ab8e228423355c6f541bf86764662099c4b3095634fa094c0931b92015c700411b982a0bdc66440e78412372404c8d8281af37346c440a9887613248b940758dfa01d46bf937280eb1bec37a86fd0dca02a43158eab1c3201d46be8d6b1b0619b46bb80d188da502a03ace19013a02646e481771c2612bc03a40b988e21392054c6fd26e501d670c8deb1bc238048a082bf1b05017e0949314804b02e402f83bf07820e2419480250832044489b80750b2e02a497b91e88153165c3a8850b0886157c2788599091249ea03ac0250222141c0128427085601d40688eaa80eb0ca41c483a9077e00940e984190222017c89b8211043e01d405c842708560ef49e180a901ae013460840d78ec64f248f4802d124a4c2c27940d1804a0ef49e1842701720efc1e082ef0e2a344c1df83bd01720f041778715186902a61df83c12352141c0738980804b0e246e8802480bb13d4aa0402580ba009420d8429017201d402f8751077a0efc1d483c107120ca489b80f101a24df40c881bf01ae014c02d805523d2514c4c381330ec650f440487010152046a0dfc981132e31d45018a070a7228520c8c445092a186438081b2823731d45d8950881af017c1c4913701a2035c01681e901e202e4012937d00ba106c21480750bfe0ef41df83a907820cc4194811b10121d7c8ec8c4f21da11ac4c381910e2a1e149b782ef19fa2efc73c81ab813638f20c8cc751932246c5ef9037283a43ea08dc6490c8e43b2054c7630e2a1a640548b950236168c717411b85420a7c6ef40a99a9a11c46a2405d877a0efc626402587123744012405980b239449268ee280b3016471a809b1cb5016692680a11dd90096012805f00b2191c876832907120ea41df805f226e034401280d707820ef403a80b900b203c4323805d086a313c1fa919b0b2e02a42df915922ca4f24043802d00aa046ca958c750d321e141778bab052a197a08dc3bf0782165c1de81910e2a246ca59902681530ca41c483a9077e017c89b80d1004a035c1e083bd00ea02e402c80f10c8e017421a8369189e0fd48cd86330b2e1d44054811b00aa01fca6181910e2a2ec476741918c8e0efc1e0859718ea31cc34c411b89ce15843c48843005a1244037899708ca31d476794c30fb502a6078859700fe4ed4a798c2718ea1e141778bab052a3a9202ec0e50b2e105c03f93b50322261c099875f287a2c7c02e952b29e60a546aa405da87a1d7c6db8b8d1aa100961c4805f226e034406b80f100b201d43a883bd07820ca402e8417004a198405e945116fa47a4120802d0ac212243559466804b0ea4194838907820efc1de805f0ea201d405c8059226e03c406b80d100ba105c099898708d6016c03f8317004a1584054861903661aac244802c804b165c012802b17c650f44d08b931aa234c469a873d1a5102a61d48417077e04cc1e08597077a0ca438d871f240224fc3ec84891302456435580a91342281a02ec43506d20fdc1f98b7d0bf60d941b4805d00b606fa02ec6610bee186448993b523ad016602f83890436013402e8059035619240688277086a0efc1e080b901e2165c1de807f00ea017c3a88329047e26048d480e7932e2f9205cc05f0ea20ef41df83c107120ca40ed908101ce02e410d804d00c2035c0688649023601640d59499091208fc241802d21e210d211fc36916fa06fe5e6802c83570d9413084348237046c02f80b9009a034410d87510932124c30c85f91b71046e1e083bf077a076c840805f01ce02e432482468173039c0ed908100be0efc1e0823f037e076c1c481190356076c073811b01720ef41df83a901ae0cfc03f85e901520a162b394d08357076c073823f2102017c3a883bf07520f04194828501ae0cfc7bf8cf703b606ac168855d0b3628b4323861924e61c949da85210cb10b460ed85ea847f076c1c4811901ce076c840805f0ea20ef41df83c1067e08fc02d82470bda472c30c84450bf208ea123d2d9293212d42f6423f877a0f041df805f0ea201d40ed9081067e08fc07385ec847f3ddc85e946681532d2462880a90286399c14b8e70846f1c0c30c41bf8bda17ac34f8daa8367120c355861883533ddc85e411b817201d41df811b03522ce41e083bf00ea2e8c1c481db01ce03945ce8993132a0ea45b3943721022d8c49b8939229e244459a875f28a6090c11f823b023106a61df838903b6039c08d80e507e610d484081a912de25ac597852b02322cc43b1887883530f041df807503b642040d4838901ce046c07280b9075206cc5b48b9f037e2e9c1868b5f124106fe9848b8883670f041df807503b642040d4838901ce0fcc21a82db01ca50dc1de83a9065206cc3af9453127e08b43ec876f07020b6c18689291246)))) (q (q (ReplayFast.packedGroup 6 0x37aa094c013025206fc33e8d571bc20a5499e8d48837f04a40098e1905a206fc6e6820885a304a470c8013046e0a6469b423780260a5c70c41bf852e37820b5c0d71a7d04a6009828d291d01d630d890c802706fc00981291a920aac00981bf0252352499e8e1929ee37846c1816b00ea1c9c38b836106be08dc700860705b20b1c61d4129837e360c16881291c310b463818012825304a400941f9a21a37820dfc1bf1aae082400981f905a207ec02b942b1a6d0b460df816b2a0209366ab824788e650320fcc1bf02d6355c104801303f2540402b94b7281907e60df801303f207ee6b28d3e83f3355c104801300ae34dc0e4c2a5291d06fe1048dcd002505ae03a8e1f0412004c6b280e79b9a3572009c0750e2e0d841af87290026039c70f8deb05ae360c9b982c30132372401e81771c2619241388de11c0253b46d2850d09fe324c3038aad1c31039e37280750026355c33e80e70e1104fe1e781e681cf04fc07393731aae199c138820902ee05ac6ee8de71c1e37ba0b5d2c104e237fc0fd413f81ce08249b994ed1b420b4416e40e7839237ea009c075037e004c07381c902d6355c0fc81fb00724c7c2ff813e83f7355c0fc940d013a35aa0fcc09d1aed05ae04e84731aed04fe020940881cf360c03a81bf1c3e004c1b0835f05ae039c70982c301760d7c1aa836326e605dc0b58dc9023236cc0d28107030e2c42073c36106be01d416b8e1f037e0b0c09f801301761b9438b8729065215b407391bb1c0214346f084ff186e320c35082011925039e70c80e7007a01046a48e0113923782073ce190cce38043eb85ff0c0e50246f04013837e04fc03a836106be091c6d282e11c260b5c6c18e0100ea387c26782c3095210e46d2803f06520bc41968de1002607ec1008a1f14422694024866f23fe3f742a68555030a0b146d94013849a369417880751c3e133c16184a9087200fc692872706c20c7c19583291876004c0738c85190e1a8c90781f9193e3834318873b0eee327433791ff009618742a8881e85e301d470f85ff01ce1c0471140e7899e12a421c8e190cce43ac47e888d0aaa36cca5280e685c323549b9424780ea355c33e8709037e091c6d482d105ba028c69542dd9aae08241958329085609041e8878b05624fd46ce88fd22124ee2168c209014605d46954247841205c4104823f86520cbc87e41bf80ea37ac6ab867d0e1237ac104937b085637bc0df813d02ea057c0b88d3b1b5e36842aa90f91052440c4a441bf9bf637ac6ab832b06520f541e8878b27ea23f48849373048e37ea09fc0750dca0cac194823f027e37ec6f582091aae4dec2158def037e0f541e8878b27ea23f48849373048f0ac46ee91b71ae106fe6ab8667041206c42528d23063e04f40ba815f02e234ec6d78da10aaa43e4481803122da208c42e94170e6e1ddc21f843d13ae23940dec89f068d04fe11f813f037e06f20e4c09d1b2506fe104817526e106f66ab866d06560ca40de81bf17ea2fa459587f110061ff44038bff17f62ff45fc87710e6a4a9c2bc93d2837f06f46ab8209037e072412384a50dca1e2c3fe87e30fea1a4c4eb8c0b180e23f488392a724ee3402123c20904830cac194842b07a907261958329112a22648a7893b254e072440187f507a9072660387fd180e2ce4617880729de15e461241bf865210ac5f541bd841206c41958329080e06f45f483d507be1fec3f187f517da2fcc5f7837f081e22748c685cf227906f620382090362355c25286e506e606f41ef840f114222748a78891231a4a9c0df878b0fc61fd434989ef186223f48839277227906fe195832907a906f6203820903620cac19483d506e61f8c3fa82dc827f08fc03a86e506560ca470f82411c32199c09f8407037a06fc0d881c926f60f5470987e30fea12bc34988fd048e0dcc16882dd97fe2fec4e692fa85a30dcc1ef840f114222748a7918d254e27bc61886e12279091e195832913a22fa45f78bf30dc20dfc97d918f2279072670c813d02ea05c46a48da5006221720dfc13f1b921024203823f06560ca40df83d50f621fec3fa8e130bae2fb46128b33029a27aa0dec13f080e08fc19583290f160f540de81c9037f091c0c081be848f372438b83550e520d8c70981bf02f6369408c8509020e13ec58b41c98e2e1ca49bd8175067605c47098d491b4a13ec9968c130bc238520dec13f0482386412381bc837f352404f8dc8837b1c8c1af8075047e171c203878b101a1f7c0df840706560ca43c583d505a236942e3880d027a0cbc60885b70b7204ec6d980af037a4dec0ba8e131a9215cc01890f91836209c2a2883c837b0d541b18dc9023207240de8b0e848f101c19583290f160f5403a8e1f047e19443f4863b037e091c168c17102fe37242eb8e12848f101c19583290f160f543338da5048e4dec0ba8e131a9212bc2b7857321f2277460b8c1f10461b04446424786aa0d8c6e4811903922c5429b8b16837f101c19583290f160f5438b87290676072c6e4413f8482386411f871706aa1ca41b1832b065204fc3c582470ca2200c4008c0107aa301429b8543180606fc5894247827e01d470f86e50e2e1ca41958329048e2fac5fa89d7180e1ddc1bc92a713d6248449180bb11b253bc2b684af05a2302c3f78c0521b2142460142d1a31a4aac89e82ff24d6) (ReplayFast.packedGroup 6 0x113c459885f0afa168c78c94c1052e4fc41bd940d07c208bc16486970829168e2be8f0d0032168c1578e388b470cb478581eb0afa3c342b7853b1e1e00ec250844f116a20b46b48d67052a01f487d813d06620ab427a83da8afb028c71c80190afa2ab478c457d8ade14ec787832d1e1600ec250945c8adf3c3c1968f0b1ad2359c2ff86071e3215bc3818f0d1e2613d4a9f82b7014638e22b7c32d1e163c3c3038f190bfe12542418d691ace13d4352456180320084033450d8a1a38e2196c32d1c720ac42afc4830032020a196c341065914360518f1286833c3c29d801a865b333c7894229892a120c2228443091635a46b3855f045238e42868ee30afa15842b783410e560cb44ff83c912f646cc0a2833a8ac315f42868ee31e1e13f42b0457d8a1a3b8c2af8f191e1e11147858607150218643a784fd14f114361148e390abe3c647878445017614342be8f0b0c0e0a8454089ff0c320f243a18a47150e165e1bc89ea8afb14340bf8f151e1e0cfc2b784f90ac115be01580192559143601580190052143419f80e309ee4ab42b0cf0f045238e401a855f1e3212ac2ff84531166170c196866d13fe1a4415282170ade3c32286c55f1e323c3c222801900523c2c3038a810c321d3c3a880e28453157c78c8f0f088a006401482291e16181c54086190e9e1d4428693331dc514362af8f191e1e08a478586071502111430c8751148e1d3c53c80c309fe25ec0c08f1484533c3c241802b0032110c87093b705623c540bd8ee309fe29e428686170451157e2af89ff0ac23c341488e391e1e00642218d691ace13d421790ad2a7e3b8c78a84ff0d0a29e22b0c55f092a120c6b48d670a6f13d429b455f8abe0ab4786455f85b615842af45778e9614122b0c49509061114221848b1ad2359c27a86f50d4a184c39585611e3915ce3cd87a7108515be17d89d88ac31f2440586350db1157e7868f1b05a60b04511453b9e1e1104788846d1e2514de38186aa89eb1e8c3da884287f70a3c1fd44f384661b0c10a43e987d246540c9885b112d139e2a784cb25b912661d383d484fb157413e4497820e152a248c567026901a602a847500d112263bb839e887f4624786443d9e320274810441b813a3c6205ac0b5008e05fc19f850101c5104624b87b32505102639b85f281fb01bc01e80fc880f128c8e284e487f70b0448643d38082546a1b2c4bd0a2a173c2d5433b86763eec1b28fc087a300eca2e4365813a3bda19dcfc11dee0cec1b2933d18da09dc01e93b51f7e3ef47e0846d06ca3ee499e8fc5281a3f1c37e93f1057652f2076c0ed02310d969ea8fc8869717fc951433b812e3992197c0350292155498e432d85323c6212dc0b704b50c8e19182fb05ee2dba191cb3705fa2cb218fc37f061706d497c42ff87f60bc607785b503aa06b2170c777232a486c1cb42d187fe4862126c3ff27ed04261be8845113e0d2c084424191d6221211fc745222d08de276851e842304040354085830202120fdc47d08f2172427c857c83f3145423e847908f611c42e781f911d216a435a86bd26b64b2c22c41f988e2145423c847b117a23449a941c98392014c028943883930194033826521bd069626184c11c9505ae21987728267162c28240e788d6006a070c667099e232206bc129039205ac070812904ee035c33e813301cd035e094827706be035c358836105b2004ca4e8e1882d7038406b86b102521c9c38b836129ee4cf496086191c3218c41af86b106c20b64009871706aa09dc32d865d08d61db4a3682091b06378416393f08267015c11b40e781ae38646a486e701c2004c39387170652186469b8607049a32ac0fe8c2881c304a40fd816a81af038406b81fb1a7d035e07080d7025103860708d571c32387c094933d05a23522070c67d026604a4393871706be0d8c07380e1041237246c181f91a9253dc30c8de10c0e0a5c1e981a51b66061c1558bb283f308dc070c1290e2e1ca41b1805703f20904693866d098653f43158521042234ac11f817301c108461aa835f06c60d846e28d2f095610e48998d4f0aba177c9108d6081cf04a470f820900ae039a099c129042204cc70f8e091c62355c02b8d5d007a4b04a768a3d1c2236a471582dd88da4a32099c12903f204cc0fd80571aae0b4600d862b273907eea7f8e0083f337340944133826634dc6a48d3f1a4e354c6ab862b29fa402c6a1413382520d841af835506c6375ca7b8e19285604cc1208d6503f6349c6a98d430872130ca40866d117222fc0fc855b1a5d09060948e0100ae3522108c211041208dc6a492c11c1908466e482091c2a362410482111b06062c394836308aa1494094835f035a1c9c38b8d4929ee4cf428a86191bc238643038bc484230824108423784123724108c0931b0507e610492f31a9e37146a9854f0986355c25292b0825304a46ee8deb0412491c9b941bf8cfa0ae2094d3731bce37ac01d92c11bd204a414682091aae11b43368607286205d43c582411d5504a61088deb1bea07dc39387170c32379c9b980130c0e0a5c638820909c205d48804013802606fc14881f90252084633e821083f306fc094801303f20a646fa41f9837e01cc009829f1b7906fe0df8e190252004c14682931a764f0c1048dea837f06fc33e8d5703f235220dfc129002608dc33e8d57051e)) (q (ReplayFast.packedGroup 6 0x14bc66d839301e6013408c41bd99d64a9c6758cc719c2151458c837f125645140de8b79038a0c2c1a3840f177a0f741f083df01de323c658832b0cbe0bdc1798c0f18a617cc11c8393101a37641b841bd925645140de81cb068d06f6675837f125645140e5840f07be32c41db82f318a5023e10f852f19b6019c02a8676809b197c66381b10602314c1028ceb06fe023c67081bd195201340f383471142453c29c8cd901e2086c34c41bd86fe1cd41a388a122e2432c19b853919c602ec66c852f0e9e445c66d404d840a33ac663830118a606c40de83cd01a633b40268ce30d1a0ecc0118cb0837b0814675808f19c2036e2a28b18811f0814675830118a6197c66381b1011e338c0de81d903a22c645de83e306fe102c4509171219632a406d853f19b21d4c28440db81b61af20dec1bd011e331c1808c530cbe035c0d88b79008a01e41a381f719c62a9455088a1113a228c44f9171112221dc42a90cb054632a433e86890d1a0e1c107821919d233b43fd8309270e1c643b78783196209ec1cf8c8f177a08e4168430999c61a34676868919d2336418484f909fa0562184ce9d06120ed43148c8e837b0814675808f19c61cc41808c530cbe331c0d881bd19520c3c3a9874d19b233b43468347113e236429f8799163215ec360430f837a32a41c3820519d60c04629865f198e06c489580bb02e22de403c830f19620ed46768347113e215424481590af63362187c30118a606f46548387225605c45bc8079017608146758cc706fe197c0d883df0816227c42a848902a6164466c41bd811e338c663830118a6197c0d890cb110206f2047ccc7040a33ac1bf865f06de22848b8808f19521cd419b80bb061e076458c916f19b21d3c284c58d0a110c3e663808f19520814675873506fe197c1808c5306de22848b8833716f2030c66c80bb113e21540d883db061e141a047c20519d6331c1808c530cbe0dbc4509171011e227c42a81b1009a02ec0b88b7900f205640a9848919b215ec67683b51962164608f8bbd03aa14fc58c448981e21b6c58c437789824a5a047c1f70436023c654430f8ada16442c58b7919b201e43998159056e0c3a1b7c1b1068d0c3e654830581760132102c3010cbe331c244837718a61964676839503622a8c39b868d060a33646c688010c860d1c6748ce51142228c44f85f11136244446c860b0c121bbc3798795068a081425484c10d664c5c3ba93ca860b314c32c8ced0d1a06c41a388a1113e45c446c836f060a1e546548cb10af60c3a32cc3950fee256a244c30118a6194c3268ce319d21a2467084e3198e197c0d883471146244437943778c9a338a187c3b316f10c0632f8cc7061e33a42448ceb06023384271837719da203c755864d055a338c34390c086ef0c3c6748cc70cbe1224675830119c2138c1ca875d01ae06c41e58ca906e617cc4518911079e079c0f185ab191e190c37886b919c90c060d8837719da0d1c18088a086df1cec1b992fd0d890c063268ce30c86339447d8351191e08e418083470d0e228c44f891111b21bbc35893d706de32c21bbc3cb1b221fdc6548b191d5619341bb83010c86338c2f98c8f19ca228447d835089130c3c32f8cc703620dfc24483cb0be632a4450873503051226663837f0eca06c4676880b0e5e3aac1808c8f0c6a060c450430f8cbe331c0d8830f0912194c675837f1d5620342f988a1229e1a7a2f9c6590be512266638697198e1a146548213079633b43298ceb0dc2336429f8b1903b207545bc8bbd063e22741d88891091232c2389c3b719611b860788b1907921b6e0ee92370a6a336a342c6db0e6a1a1236dc30f0cbe331c0d88eab1002178c1a38ceb114245c419b80bb0db6141c66c46db8a7e1b1615b8b190d8307645bc46bd8a7e336232fccc705fa33a417b8c0f0d2e197a350ccd90b16442c9c3465f8cbe22848a78cc705ee303c17e8ce90d3f194c3248ceb0d33421c671465f998e0bdc60782fd19d206c434b86590cbe32c234bc37f0d0b194c675465f85ee303c1748c8f04720b6c1fc82ce8cb30f7c207463585d20f8420945098a6a14242768cda8c5309ec658461787c210322fdcceb142232a22fcc8651102023a2fbc37f0826454484345f3877232c22f7c6b906a2448c37845eba2ae01da2f4c9b1138214d44a645cd8e7e080497645b787c208bc1bd926e8b5708e412641a98f7206a2208c4111eed06a685e84110351168e1cd833107a915f60c281dc8abf178c9e8453ba4b61c0429d432d828a0cb42af8fd3012a3c022afc32d0296051419d8fdf00ae52a47f5432d828a157c04b832c8adf1b94702455f828a025c0518efa8a774db48af450d82a205147f380971e050f4623789188683476c7e1432da9f23bf215bc0c3066d021e1a08f0d0a1a0d04786832d0bfe14ec78782b71e3212ac04382b107a23c2a043c3411e1a0cb415b8f191e1e120c00c8443010e4b0c0bd8f151dc613fc149868514090d06241801906810cb62418019065a3c341a0c341297638e2196cf0f056e3c6429d832d1e1643fc459803b278a0adc78c82291e1e00ac00c86071e16157c89082248abf0adc78c8f0f0c0e09c478542b78a760adc71c8f1301462e4c78642b7856e157a227c4f50d5508a61148f12859319b414b8690845315bc29d8f0f065a3c2c01d82290942) (q (ReplayFast.packedGroup 6 0x177413e47dfa6e2035a394c1070e511f6e1c7944a87230e445b847d980864d1216ac3f705a91f5e94894ea8f77051c93447b5895e52123d9c4a922651e8e02d91fa8b6712942d9479980624a2a3cbc035123d1e5601c94d68f0b12a498e477d89564af23bac0bd23ad1db60a1895c8eb7053493347558bba37023a5c4ab24fd1d0e25591408e7b11cca114729807250a2393c1d71389197e325856081d3006c07442038cbe279c4e982031395036e58089f515f62bcc52d868706ea080406d4723845e08c451a471f831e0cea38cc7130b211c5e249848302f2166238ac11f011a38dc1968ee0849f0cd44428869049d1c4e22189088e1b2a5c31f89da8dc32adc0618a548db7124c24184430b361b3e3a2850a8d8b29ec2978a7c8d831d2c22185048d7b4f2453d46a3803200848f64545888611042a246a1888a07f40ff8a5915de1a7e3a886188d330a5c818469781de16d40d6468d80320084031422983720234114444f805600643a4844e8693531c1a446858d0e283233bc0190042019c2358b9317090d2675a829520850c06573868d15fd048e180812284b3111422086cf219d094e12c834904a5197ea6281fd03fe294232cc47120ad18ce2958ac08c532adc099c74b0265182e2998a7a8c13125424186530c9a1a92168c2d1058e0b0479845fb94460bf451d45f3892a120c24586f50dba18e435245cd84720b3a2d5c49509061aac324953e8b2314ac53c458d880247022a2c5af0a3914fe3af877d1085087e24a848b043e0e3407286e28a6f11ac518440b8926122c9e485c484e70f3c24a848300560064322863719e6465a11ec23d0c6106561398195081e102a227c74d044d103e075809701363a22205c273032a3b34812809301d509ce241801901060aac1398195204a3aac04c8f6281ab163406a850684e709cc7558483003252ea139c195014a09ca1cfc49509161d841b4836d0ebe0b3c37142af8906006404183c3010109ce04e8086832b06541cf8eab09060abc75c88f504e64112157c1951e9a025c84c427388820654847839f1d563d340279099097a120c21b8019147a443c1578dd3213a3ea485089051fc50656207840b073e035c75580190036065415787031ac6125424182ad089d06561c9839f1d56103c205801b01ae125400c8021091611047268d631d863b740ca828d04e609dc0318111021e398c01c91a509fa22ac45b859d0c3614dc98f8edf0dfa3cb436e45378056006422185ff0c0e180c74d822728e2242455c89df070f0e040da4195870e0e7c755840f0816006c76e802b0032110c0108277032a018c74d81110c0e398c50689e709fa07f45578a510a1b1d4c2854387873e3aac207840b0036111400c80210a1a09dc30c806300ce1d3c3a181110c8e398c18e84fd03b60e1a286c02104d628c43238de48a134fc474d4489809e11bc909440f87263b341cf8eab00ae430471280d7092a120c1568536873f120c00c840f09120e7a21ec40f087912262078393087b0274726440f81460eca205c44108e611c484743b3812a3d8a1cfd3251d990e4e2419326870f2aac55c844308821514297895727162a9a1b7c03f28490cde89794cb27810c7e02a949e86234cd49ad430f9cda396c0a38ec4861715540a389488613177c88f430582be066c98543018a1a3dec7d342f989524e52176c4a9267d0b8627e8fac85a3418415f8f4a856f0e4c2d542a38a1a312c751426187da0bac7d142418e5e1dc4130421f871a0c448cd421986fe421c8a88616841f400c2ea9000840b10f480341c5a6ae009c08a41bd84da010403590ed071208820dad14d04b1055e9c688c082ab0e3c1f9824d06e203cc2e240db866a090486640d98d0e1bca05fc3750b99023e17c840c809b013404783cf19d9023e0478ca9009a33ac6638713254e24ac8a2892311b22484448872106fe27ac39a828d07be1ddc479840f034e19b40dc82e910a20b82047c3c9009b33ac663837f16f2023c676872f009a32a41d88cb107be1d9c49089231256224446c9145114a0e5c0a1840e809b33ac663808f19da1cbc5bc804d06fe0cc406c8ce90ece27ac494892b10d245141858bbd017e303c2fd8ce30c66339411882f704ad02fe05d80bf163207541c991a281b3331c06c8bbd139a0c7a06cc72f254e0dfc494892310d2220419b80bb017e2c640ea80d8811f2de40268ceb198e0dfc04780db079632a44f592a7017e24ac58c914503aa0c2c5de415383820d1a06dccc719d633a41bf83cb195227ac95380bb017e24a44958b1910d245141858bbd01b3468c1c98c0f05f2055c1a68256811f01343fd86a30d4233ac663804d077232c41ef83cb19521cd45bc837f056e220444f888710ae2214475887f1122030c35187fb011e2ef40da839f023e102c386876f02aa054c16d856d09f201cc3dd82b90e9207dc3068ce2811f14ac66d853f163207549e7404d811e314c0de8ca90796023c6298ceb037a32a4026892311b23384676872f07620f246588b790af20e5a047cceb037a32a4026892b228a248c46c8855198e33841bf808f19da1cbc06c8b79076632c41ef8777081a0a4c3c840d9838a15e41a3879505da0a7c3468c0f02b20c14671408f879a2de40e282f3068d013667080db19c214e466c80f1009a303c18c808f19c5013629c8cd901b2) (ReplayFast.packedGroup 6 0x25543f780d50c2e1cb40268a8d01362a3c3b884e91ade208230bd0590c0e41d2279c37f107a18d41ee91c11449115e025844108ae415c239906488af182c13881950df61c04329863f0096115c57c8af7082a0dfc3b3892b228a13cc1698a3489e72bdc1bf861688af012c3fa8457032a1924329881f07c213cc046872d138220a441ec37f082622848a787670e5e1cc457748298372071c9e4894c89e70f845658acd158a1cbc1bf8767124224ac47b914509e6104c56781cb0fde2b0240fc1950df6194c02586bd15962b34515872f06fe08e416b876707ba4b9240ec44120ae181c83547f59e6211b479a472d888611048df460b8caa29dc3298a870c161af600c802127924eea306c2710caa110431f804b003200843068a8314ee1cb49dd871308ae1af2389cf23013a411a306c71304e2065437d87010ca61954025860d153a1cb4174878785a628fa396c441206a40cc23690308c1b194c20a837f0ece24ac8a2892911d61c8432486550c7e006401086db05a6288451a8a33144a17c43068447145203c4032471384e2065437d86490ca6012c5818aef06fe1cc43b3892b228a1b6c1698a408db70ba431a903501363c7a344caeb0e422942342c4e315a9012e13b804a8cbb451420643018602286c3428a1286030c04345868915dd17ae1bf80a68af71ac497f4415888a1cb439b872f0c322baa112ca9d0b2e2922025c1950852012a06cc1f70cfa186203bc7690e55012e11281950e0e0c6c02582db088a110406c880b21a210545428afd15ea0dec03b45618ac20c3220ac0d9044a06543838441088a0c6c40590d10cb6204c18e804b05b6124c2418443005215ec1bd838b11420d6c1db912d0f0e1d3c9f184150b364ef40d885b50bcd0d6e1bd838b11420d6c32e85eb14dd0d6e1bd835a8cbb0dec1a6808e8af72a1c541838100ef01dc2b0c23122ad0e2e8a7886700ee095c1188af686b70f7c04740d98032008403382db044a0654383804b063a0c6c06c87eb0eba035c22284430ed21cac24a84930f1207541fc876f09060064010848b0882192c32080630d4a1b6416c93c9045a0d6c5418a7b15162a0435b87370d0e0c9447c8513215d0d6e0ca87eb0eba0b6c06b844508861cac3b7837b04ae219446c838b07ca2bcc39b835a87170b6c1bd825710ce0bc6450808e83ab2a1458083e50ac2190457a8231262207041db899081b306543b487070636012c16d84450886110440790d1225a036457a8a8515ae29b411881cb02470f7c98840d9888a08940ca876908861c1c407912d00960b6c06c84e109c62a4453e8a650c960dec1ef8c6b15a503662228225032a1da42218707101e44b4220831b21a21d7416d80d70e560c7402580d9055a0aac152894515021974343846b212a006c76440d98eba0b6c06b8445088606543b4872b024629940e582db068e0ab415288a3128a244406c8a6882470dec3ae82db01ae111422181950ed21cac1ef8c6b081a0ab415288a1128a219c5e58ae281d30f7c206404b832a51f40258677044a0654383831d0716048c15580e8809708940ca87070cee0c6c4ec838b0032008403182db092600a44b781c1068e228444f9171229e236402589df0e7215ec98083970ede1dc44ea93e313ea0fe417893bc80971c4c4e9837300964a9c05d89f10db6141a074c1950032008403193c913c2076406a80e913be1fac29589f0824719dc11281950e0e0c741c580210032018c03382ab279227840ca849300521fd408885e303b20754283896f026a277c2bd82e102451fd64ec846b032a1c1c4f68441172639fc75d8ec903721454343899d1d8e279c2da94ac8cef10a40ca40e980420064033846b1726065438389ed092a122c33b80e90d0e1b9c4f391df2a610e2e00c802100c6019c9e489e105b6035c11281950e0e27b44f184e308520e2a3c0c9ed032a125424587ed0c9619044fa89e713d21b6435b86ad8d0e42fa1c5c9ed032a12542418445088611044099291101e1da4325872b0d4a279c3e5868721721454853422f8a9e062c9164225844a1fd4577822f160627cc24a848300320e2c50d80830d5a07fc2b0846b0ca22bfc344904300363a5a1c5c7f515de08bc581875d13e60b6c24a8493088a110c220878104022964194874707161cac1e4842907621c1c4cc8a8906361e2453981c121a20f7c57c823126211e063fa8aef045e2c0c4f982db0ac2190457c8231103a29641c583c908520ec44cc8a8914e607041ef8780903b0b6c129886310ce23dc45082db088a110c328864115fe2be41a8891714821adc181819516122a243b4912d11e629ca112c02b0fea006415282248feb08bc32f8b028d4300843258066845f0654a4681950e0e06544f983810eca0b6c2228441045e0c0c40590d115f208c48ab89f3070200640108767254e1ccc52c8abd0e26018a117c9f3045e0e0416d84950906111450d86ab0d421fd40d9872d03691fd64f98483092a1aac50d86a107020b6c90287f5157a1ccc0da47f580421c4c4cf46a183ee1a82117c9f3103a290411787f515dd20764f98aef0eca0b6c2228441032a0c644948911103a08b41188af90c62096486886b115fe202c37783030d12286a40ecaef13e61fd618c892910d20e0416d82568ba311bc2e8455f82f2157a0b5c6ff02d51f8e156920a84fb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4ec21b82d1094208640468f391e7a3ccc77d866f08da06242ad920d0d721b9c57c8a8315ee008c5354219935626f44e084e1135a086432789b687c307641cfcfd320ee3cd4839818f0452268a043c75f00c20d7c222844307ee06543e6872b009a4752030c04d00961254245839f032a01843f987ed010e1b7432286390be60b041f0840b05d628bc51f85411449102e83a8687152a2b4c2a08aea87c32bf456b86450a822a6a160c2c115ae137c54d42c189c2138c548423d947613845124087809a065403087f3047a021c1608a3b09c628ba160c04d01f2065402581d115ae073c16082c70b9e3ce2043c1950096021c1f08f34810f0654157842b069e390c04f8086869f026404a8e7e847b012c026819500c21fcc3af87cb047a28ec51784e3069e41dc7b080990856408a1a7c04d1476012c24a8483088a110c1a78d831e6a1cac374840b1ebd0d3e0268a3b032a012c1f086e9055e1254241844508864dcc1a793648817184c35243e180960fe21c9cea10126400211ec0f9009a065402581d1039e08a411e809d0136025c157842b1cf108f60268ad7009608a426f8a9b092a120c1608f310c9e1a945738f3b0c0e09c478f4229858e0b0479a41cf8906006411490771ec2026404a808d20463b2c0e789bc845308a479e80a50856021a114c4830032027404d808d012e40244de81cf1d510746025848300320bac07f8ad50d7241dc79e80970136023475490091366073e0e7808081ff0bac2719077058e3cd207cc445088208f2030c04d009611040ec81d1072603e403080871ffe02344d580ff200a0b5c28a8a7a81ff2a142da900109c629f2030c04b02520654220822908ae14a453b875f004200a420591d900c216d42d780fe845311041f084430882147453d85151e72026c83940f9872601340ec81d1009608a4220852501f20f84294c7f5013613ca07cc525038e04a43af848b092a14a479a80f90dba0b1c83b45298252122c24a809b01f21b7479e852900c22a6c35c8a968a53258c35c896081f3006401080f88a4b04a43af848b0042125400c8441010e3ffc7fe900108da0b1c80486dd01f3191407c89ac88af3ffc1f0cf33013641921c9c04d03b20744025844114460f847ff81b9039614941c943e1944601340ec81d1032a012c22b83e08a4b268c2da8a2e88af013451d81d90096115c51284e109e711bc82c445788161fac2d78a3f145614d403089508817013432b881287c3110c2208393200a145428e8a2a8727071c0dc89511c3a268a0ecc5fb05d20bac54241d1809a0e7c0ca87bd0096110c220840b08ae171c3f585e10bc6501c28e81d107264dbc23681d9012e3a949a494150a9e0f820ecce3d1e723cdc6ad854f0a2a487c45541d18882110c28e848300323ccc83480971d3e02046e981d903a23f440c785e888af1d7c02681951026012c22b44e98d0a2bd222bc1290032195c0e4440b832a12542458f350816204c32186dd20ee0b1c51d864d0c1228cc343907488171104832804f20b2065422185c70bc2178c28e907320e211bc28a88890ae20f86515808d24590e7e026804b15fe2904175840b032a2a241f0845709e606545208aff05d612542458f35011a271427488130c861b741cf8af889d3110483285e10b6213a483944f3836213842718a9f15ba1fac581864f1079115e544804d15fe0bac02584410452271422b8fff2002138c56e85450b6a2b3428a900489d314545664457838e072c4b4869715b9102e520804d15fe0bac02581950fe62b742718f3507f310ac80082af01263a821cfc6b920ed0df624984430916110428e852101f6170216bc443088203ec29242258e761cbc52b421f8d864c1a026c04d032a1fc440386fb0e02087c1f886550c9218fc02591c107560b5a10fc655009a194c0ca8807043e2a7c581854115b9087e026819508561954329804d043e201c249848300520abc1de83c30b3204e41fc837d0052124c09c802b00320084112839f12f90fe656c8a4d1312165c1cfc0bb0e390df632984df0a8226540e185792039087e026804b0b560c1c32486550c7e087c38488070fe20b5e00c8483010600849b7936513f6551c5008a0d141e28744fc8a090c0e1b0c26f904e843f013418386550c7e004c02584950032122c37d839f0dc6087c1fb81c8809b1924329804b090600640ca87010df609c402680832a92283450b89ff0e620dfc3b3892b228a0b4c00c8483010627e49b793650c0e1b6a026c04d0c1609c40ca86fb0ca6012c221844105d2115c1fc837306fe0df452b8a3f12ce03c411c915d05ae13a42058ab906ce14942948aca882b2c0c8438aee87f3013430582e9032a1bec329804b0f0e013430582e9032a1bec324804b082a2bbc52087310472457416b83f909d21d9c58483dd14e6271449086bd0ef2463456685a70f851056025860b009a0ba422b81950df6105439684e90a6628aa274c2392a0510560ca82710ca61c0420a876712424634025860b009a0ba422b86fb09d213cc8ae87ef0a8228ba279c2d3148513a6026860b05d2065437d804b227e0b4c4d185a70d7a28aa22bc1950df619541698a24809b18343058271032a1bec38086490ca61954125804b08ae1c3454f8a9d152a1d6420a837f0be21d9c490892b228a13cc0e581b90382071c54889ad12fe) (ReplayFast.packedGroup 6 0x11ac0158019044e125424186a508820f0c0ca88130b8e09cc0c0817b02d205d408c81b31fa23f3c7ec8efb285a43fa0d9c437088206cc82d90671f3a41f479b803b21fe02bc0f5804f001d06ce22081b31f2e3e647cf8f851dce12ac87f866d0992061c53188aa836711049bb905f20ae02a47984119a0623f2c81b93771f2503fe025802300c2120c00c808101fd01860158019044e125424186a500c103fe0158019044e1254241919681f3008c4f982fb15fd036e4b782fb132102360c2856a80c30c04101903a809b0134030406580ca27b417b8a8480cb0bec17e89d880c3008c24a848300320084033864b00c21904352808d00ca065417d82fd13b220143c084e313c5019601180190042019c32580610c820194046c9ed15ce295457a82010e6e08c466a40658046006401080670882192c03081950ed21d742228443009604a4395876f092a120c352864100c64f2403289d313d227844f383210e761d642f8868720d61e4428987e080cb008c00c802100ce192c03081950ed21d742228443009604a4395849509061a9432080632792122c04684e300ca294c5288a4d0e6e1a1c3f580db0db21adc844406580ca1cec1ba819515c62b4c11887eb100a095c06d8a8110ce0f94178408d8096065424a84830d4a008c220907520ca1a1c5288ac515c63cd41ba873b0a2a08c41fc825720e62a0443187cb231a44fc06d406584021a1c81d4061804627cc57f8a5915de0bec1ba873f0402539c129404d804600ac00c86a1044d008e03281f703660744030804d00460c04326808d0d1603fa046c9fd0e42285a011c06503a20184011804d0096125424582170372190c16986d9011a008a032c0f90366074433e81950046013402584950926111400c84430042073c10c83950c9a0c0432b876903ae01941ea8233042604a41b18483041204646c18aa9012a3522109c1750fbd06ce0e8867d032a008c026804b092a124c2228443065206cc10981d7077a073c10d82338e561e243e4858c8437013403081d103660f2433e8213042a08e4025848300320204014849303ae04e43a983430b364dbc119821b2a8a0c3a11cc02b00320084014898d0d0e2642119d36f22d20a8c27e898284371bb404e80a315ce181c71d4215888a1a7a0d9c495088a0c0410d875103650746011804d032a03e424a848303a21a943268214811b1004046421f888a110c19494e883a3012c241801903a2008c025827101f2120c00c8021057202040bd81750432195c4ac83670b99086602681950046085611c804b1016100416741d7890600641db808105710746041936481f303e401141cf8eba1d7c40541b983ee0c0410980ff0d0e1a220c4caeb12be14d456240ff95fa1c8452a40618046013457f806105fa2a2407cc3f3011b012c2e6406180c2013457f804b092a120c010848b011a1b643228639153e1a9457784e10c2e27ec81a408d8096013457f8441011a2a7c27084f320c9023622084450046434457c804b02520134245849500c24d343588aff0906193c32b86a515de2c0c398819501f22a243f98add09c641d430b8c6f060240d41bc808c81f30dfc843892111ee08541a685f7038e06e44b482b7138901860268aff0046012c2228441219e2be403086b70b1a2c22030c04d15fe012c03080f90c9e2a7c270907681f3013457f80230472012c07c4061809a2bfc01182390096018407cc2fd27262a22046c21314b101860268aef092a120c352804b20c2422430382712079008e02684950916008c36f80f900c219340468aff14822be457782eb0bde138432b8a9e811b1254026848300c21934352848b00461b7c07c804b011a076407f8b0115f6290c10c8af281ff0134011848b092a1b7c07c80610c9a02340ec84830d4a012c3b880ff03122bd457382330d86087c2f8862112850626025804d0916125401186df01f2018432684830d4a02340ec80ff0d764224343907709c2195c54a40ff947628d451986b703ad023624a84830d4a065424586df0096201404680ff147628bc51a8a330d6e138c35640ff8096074457a86c3039d023624584950dbe2c0456f80ff148501860118195009a122c24a86df01f2012c241880b101201843528189011a2c0457d8a4315e60bac10cc6b903ad02360468a3b146a28cc21586b70d0e3dc48448099205d02363b8808d15ea2b8c17586bb03af1a1c844408d84661b0c10f894311f6023410a8ae6811b087c4a188fb0d860bac1a88f3d011a26dc13081d7013640220c4c48b092a1b7c57f8a4115f22bbc58482eb0d6e17bc79e809b011a1c9c8044061809a122c24a80230dbe03e4025880903122bfc520806115f10626011804d1012012c24584950dbe03e40c48a3b148628fc51a86b70ee210ac157808705ea27e41de8217144206fc0d341898916125436f80f903122bd457e8b0104661cbc3b886c307da087c19289411286236410c81db03ae258c1c189bc84330abc3c8867d010e0b7c8c98a12810f3cf40439008831303e403082eb15f61aec79e808d1372075c80482af010f024c754406185d61ae479e864f011a41dc270809b135a075c804402380c20fdc0ca80870fd6171c3e987d107fa00a4249840302760f74026804b03b20f840118a23147e08f44d181b90bee193c5194023888223bc07c80290926)) (q (ReplayFast.packedGroup 6 0x18604780230032008403193c900c201964f0852f13c5018617b8381011e021c397802300320084033804d017618f4323830d125221a4177806114122b5456986af04020ef45264061832a021c397830d124623644948869004600640108067009a191c31e8701011e02ec1c0804b05ca029c118825503ee0abc03082b9141901860ca804d0fe21d94043820100c227f40328a5a814f021c0ca80a7146902ee04780230032008403193c90d89023e043872f00460064010806327920654033804d100e1fbc32386fb0c7a023c05d8381061a24a443482f714f62a0454186af04021c6452340bb8046012c4ec82e905a6273a047c0870e5e008c04789d913ea279c1bf877107ca1d9c41e89231256070446c914512de0d1407489cb076e2752047c0870e5e012c1c0830d125221a410c8256810f065401180190042019c02689f3010e20044038b031512191c1c082f70c7a06e420a408780460064010806308862b74043811127922b34297852716061b3c55e408795ba008c0ca80190042018c02680870fd22c0c9e4852f1599021e56e808f1512072c01189f305ee012c249848b1612021c1be85bb2009023e0ca804d0fe2200c0478b02814f013412c8a83141e1fc44018afb15ee1cbc1868921231a0fbc4dc80a7227a0eac53540a78b3e168416b8ac6811f2b74297837d1599021e2cf85a50b42271416b8acc80cb0f0c120897480c30ef45048a17143a0c6449188d9077e09044b8404d80c20134011804b09060064221802100c60464484808700ca417c83a9365094202040808331027a034c7cf84fd0f29019601180190042018c9e4804d071201940ca81cf065212542498483088a110c35286ab22c6185432f91370792202c40987a102221f2c2f340878046006401080872792018a043c67d00ca06540e78061009a0ca4011804b0906111400c8443004202ec40580a70ea2087c047912d0f9a1f2c3e4808300ce018c31b83892866124c015802100520b4c12490df06e2021c07786e702760e7a05dc065032a018401180190042019c32f8641017627cc57f8acd15122bbc55e8af906f6149c1188add04ae1fac4318b0911ee1adc48b40bb8046197c180804d003200840338641065201940ca81cf088a110c3a3872b0ede018424a8493017627b45648ab70a4e2b5c3f581d50f1102ee34389e715022b145578ae306f6149c1188ad304ae1fac4318af3231a0f9435b87c0814f029c05d80c30d0e2b342958b0281872bf42958ac881772af43438ab6814f110c5758ac5031214ac4848aae811f087410a4065892a01341de83a909260abc0258065011e1e2424184950d564d9402e821f060101960118064811f0fdc02683a9092a0ef424186ab0052124c1df8139055e0e1402584350fe61664047899914361c7419f9548811f01341df849309060e141fb804b086a1fcc1c88023055e0ef41d480290272125404786ab00c2029c4e58a1726ca1cbc0eb8300814f1a2c83a820501423a9a047c483092a1aac249802b1322284c0ca954908561fcc19385990e39019600c802100c6043c0124061809a008c032806113da0bd41de89ca80c30134011806505de0bec1de8a12809b008c03080f9009a029c112806500960abc04789d305f62952047c1950b2e1c840fb808f07560eb4101819101b61d3c06186e105ea2812047c1950e4207dc21584950906023c1e186ab2a92272c17d8a12811f023c06d40a793e20bec57e408f8052124c09c819509064a9c2cb89230176236438e856d0b321e4c1cb87f30ee229d2030c061009a008c04789f313a627c411280a7004627cc0ca89ed0bfe012c0948443055e10ac0d98ffd1b7e39e40dd876f0eee458c4ea900707561a2c4e541bb8b2e0de43b3892311b21e4c0d3868b1f6106ce01189ed13e6165c05d819506f21d9c49188d903661fcc4fa87710f26069c0a6868b12de0f0c4e541b38046006401089e30376018c3ed899c814f008c026808f13e227cc4e98379044a1d9c4959145032a202c40989d9014e0d1c47983e3038e27544ce82ff129d023e0d98061009a04640478afd1606295c54e81fd06ea18dc50b81bf150e0e2c1ad88a1076e07461a381c1132906fe026808f00c2046454e863715ee2c0c52b837515fa008c0258495003200842458441037e2c1436c87710d6e41b41c5894300c61efc9e48515159506fe026808f0366295c0fe8a1700c2046454e863706ea2c0c0ca8afd03ee1fcc56c84e300960e2c48786f3055e06fa047c04d00c20744112830d1256451449488690702008c00c802104ae0d34118821300ce18dc541808f15e9084e1c0804b009a018408c81d1044a0c34494886904ae084c490918d032a008c24a848b0fe6085c31b86d904330b4c3914217869a08b42208aa50af61dd2109c04d00c2074411281951026075e186892910d20e0402580230032008412b81d70c6e019a0ebc231045a0e0439184e915ea31bc358939283a3018408c838114b22a7c9538637037324a457c8869179506ce030804d004606cc4f98a591606046454f863715f208c42fc94ce8367013401182250366274c1c38a568367013401181b30e4227c20d9c04d044a018408c838706ea2a7431b8af70462093a0c0c6e71d51046601186a281ff00d492c406181fe04f4025802300c2013432d861b0cc6) (ReplayFast.packedGroup 6 0x1fdc03087e5160a01343fd8afd0d6e0bf424584950c361b641dc87830656295c1b983e5092a120c2228443142e1034450889d22e2463486587c115d61c2c3a483350e5607dc6fe87e30c31018600c80230fca1fdc582804d0ff62bf435b802905fa01841da8a6e80c30f943bc87c1128e45141e681d0809b00a400c80230fca1fdc3fd84450882013457e8b0515ee0bf41f280830ede1e0c0438a6f09c22a7432289f106f6018420640838032008c3fb804d15ee1d8422284430106295c194874d0e55020e00c80230fee013457b876100521fec57e82fd0fca2c142228443010629bc195879e81070f94222844111e61de4030c89d231a02243e08461147d0136014801900461f943fd84450882018457a8b0107ca020c52a92a712424634026832b06c229b431887790469013601187610099020e01180190ff61f940148b0107ca1d841bf8021088a110c22083290e9a1cac3b7879d01062484495918d228a1f0420686b1219e0762041c7670e66442c55b406180c2020c3b08023088a110c06b879e81070bf401440638796018a030c02906fe006401187e515f60bf41f285eb14a6018420988a1229e1d9c399805d156501860e083cd131d00a601180190ff61f940108a8515161fdc5438029009a0ca41958a4714be0de439a80610306250a030c77907d6111422095330f82018451140298042006401187e515161fec542849509161d849a68a830d6e382c0148e2d0042008c27c86c114f100a6010801900461d8c53d87f7150e162c2c840198046120c00c802901020f3c041407b80f62952014c08f00521c1c0ca408f80520b6c0108023088a110c06b819525221e7a03dca5b00f3111422095330f82288435886b7219e294a032c3e507be29d2031c2f305fa284a030c6b10d6e433c541404d888a110c3cf4029832a008c22284430fbe012c3cf402180520fd41f8835f06d219dc241801900f602040108023088a110c1e083c50f4a01e2014c6770906006403d80810046124c222844300520ebc1e2813900ca013421a835d06aa018c03087a50e3a25c2026c0650cee120c00c807b0102008c2228443009901e62bb8029092604e400c8983135e038c5308a050e2a047c03c8a291cd20c1c17789de80cb10ac0ca4063803200a48ee4061878a0f041ae838d09ea4814aa4405d888604ca015c4430c51008601183c1005613dc011849309060064014807b0102165407180610042017403193a90e39018e3fe89750182252c1c780e512e60ebc1e2806480bb008400c84f7005201ec071848301020162010c08f0056018400c805d0496110c010844100ce018c08786510a4218cc56c408f804601843fe801909ee01ec015859500ba092c24984430042122c220806303a6043c29085bd1341018600c84f7005201ec071802b0b2a120c040806113221b8456b85751cba3eb404b8eee80f70f1c011402b80460f1c01183c1003213dc01480e30906020401187ff00c201741258493088a00ac22183af078a04e4110807b011e076c053871d01761b8419680131a721e9205dc445088636746cf87a4814f0174030808f071e26444bb897101ca09ec4b9408f84961a3203dc24b00560064110844504061d2430c869d14aa07f45094061804601843ff819480c301ec29c805d00f61ccc01182fb01ae0184047830d125224444348921231a0e04125844515be029c05d80c301a62b5411886b704a2036437740d38dca111422184410ec218dc867872b058228bc3b7826081871b9424a848b0d621b643788637058102ee3728445088611048f7865b0e561dbc3c1953314ca28bc1f58235219d029e02e807b0e66008c17d83810e921d345698a4d040206d2047c7e7032901ee030805d05f61b9406b824b00462b64271807b05aa14fc3a4874d089e2bac52b8201206a1b441e2831680f7018456c84e300ba0bec37280d70496008c2228443160a065403d8761011e021c4398662811f017417d80d700c22b6458281950046092c271807b0ec21114221863715d6021c39587a90e9a113c52b8201209213e48204087888a11043b7878304c229bc51f83eb0a4501ee58280d70dca008c24a8483088a122c36c8af70d6e41dc71090970ae6198432d90bf08d61d24045861911ea3b2a032c97704f625c2030c07b0045017601181950ffe01744f187f90a7227c202ec1950856008c0ca8277078a008c24184450032110c041804d80ba4dcc3cf404ba70235cc69e80971bd9008e01180190042019c0268651009a008c00c802100ce191c03080230032008403193c9159627c40328087032a0134015844315d6012c0fb82271212023c55c82530a4e218c56c88f7231a201c3f78623150e2c1428a913e809701942f8802300c227c4043873704620064010806327922b2c3ac804d032a1c040258443014e02ec100881d03fe295c28a8a1712120ef455c8a870a4e0dec56c82570fde218c582918d227d02ee220903b04a640cc6ed886b0a2640d43878f1f0ee21e3404d8b05206e3fcc3f78716814f008c03089f100ca021c39b8231011e295c1008cd4811f0bbc17b8a17077a2a1a032c061009a008c00c802100ce18f43288af680c3013401180190042019c31e80632792021c397808f00c2019405383810ac1029e56a852f158d019604780230032008403193c900c9))) (q (q (ReplayFast.packedGroup 6 0x13dc2ff944722950bd69ee936f009e10ec17a8ea11fa612b419694d285eb4f749b7803b009e10ec04a8e6d015e07ac15f828f102a205c4558871242a11e41e842f3a06a02647fb42f197163aba0cac46f003502f613b90f100da47ac05e810f022e437c49f819485df0d3c1c942e99d56025476642df9cb602547cd42d7a1be01b216ac18b0e3d0b3e338861504a90b3630a82b304e6009c61c42c18f8a3f4a15ed22b1c850ade0ba9260805b01c4059802c855f1b7461182ce85530acc91a42a38f4a1cac1b883a307b109ee13489a884e70cfc0b8934a802f0a9400b426b82224c12130c4b51ba909660bf813284af02d490e83a527f5005e193817f067e005a12ac2b3292d08ee159823a833b1b5c2199291019222a4a07819d0ed624fc8fc862d040907fe25a86f703fd094625084a31d61093e00a9388842719d410942439c8e39140648e4c848313ec24b423d82e2042a11dc6f724c508e63738edc846b109c184423385961dac8fc42319e7206fc79e41f589f23cda0e3c1f5038d085623e82148457092413c42278bb201ea112c18506c9087e38392cc843b1aa42158eaa84371eb45b9853a8433144c20442178c361d5a10ac4a50baa13e4a1042138aca0642106c2bb0c36081637f90d484070acc8ce401f803e01441218220826709ac099400380065162100c7210a9507fe338924083fb22b48d241db8d3610420c0c6ed0301076615581691899075e4378965053a07ac33690e90efe4fb4958931525921804302878d057a154493c41d5806e4d42040c035018501ee040807b1cfa025c78841d3854a524a0e8c2a50629073e16684170635006600c83408397006470d40ed803203b207ec01901f9071e00c8db88383006411d41bf803248ca0ddc019249d06e600c87a2836b006489d41b3803208320d6c01921ed064600c849c805b0064016417b8f9e179a03dc17b032201ea0cad1e91265064604194e522cd01ee0bd808122b601ec0c893d51d11064673d807b03223a1c73b89151166206c13b86fd1d1210a4a3241919cee503414682771d1210a4a2f417b8322459c0bd4191832253ec0bd4191810605ea0c4c2b3272105ee0408e8502f6020413b8183a8fa3a220bdc08100f1054e13482a90e0618548a4831704ba439a061c4f928864eca03ccccf00f1029e6678e788103030c040933d2036129405384c3201a10e4155933b29ba313480c8f8902d20cec2aa866d0f6611fc26f910327f1030e0538081055631340b4833b027a4cf499d80c329ba10ec261815302f6060c8088f870aaa19b444688db1291060e21d84c308da060c0c493d51f2103ce07985ed0b79060e9ea902c82f7404c8148f8f0baa03920a9c04f02a605ec8088ff501523e1a0bdc04f0876130c236817b0306062633687b2830704d47c1405f8076017a0bdcf8d1ff20a5c01b805e82a710ec80990291f1e3fec236923f007202bc952413580760a5c02f40a781023c4499d8f0f08da3c5415594dd189a3b8c09e8169007204d419d40818102029a05dc54f080d029e7ff809d1e21020605d815327fe02ec04e8ffd08da013c25e843b007a34640538f85247e22ac45b859d0c3648fc459881b007219b43d9833b02d201fc040828d056212042438ff30c0e46dc9f6826f257e4022053c46d094212f421d940502f63fcc03f803b122a0a3445988ab103619b402f81eb111a1f1c19d9315014e0e6c1424153813a00f4556900681774ffc78786811e323c3468c86ed08da12f421d866d28163c2c15894050176313209dc22b240504d62aa80d882674fbc96294de823f1f3ca2241198dca1aac3d68eaa81f30afc3a140ef88e2547a074c55b28310396236937681b713fc2bf40d989f217543c240d58e02490a05dc16901763b8a069c7611c65033e15592c28193157497140c38946129481440c18f36491205dc7b30675017e255866d03d643fc45988ab1036223402f8814814f15342aa808f1fad027e04d8f38811f02cc021927d026a4a6c0d680ef07620372044c08920b613f47ce408989f213ec7cb408788e61392000c0cf00020322041c083010e028c82a4087a342020e04980a1013e3cd203dce7f00f339e404e8e3880cb111c045406380620cb403e40618876153c8f9405d80a60922026c0971e6500ae2158812805305a435f4023a3b2198a010d12512021d2a00cc195004200a4030837f00ba0f94206889d231a22848a7802907ca01841bf804d004600643fd87670e161ccc3e086b7005500860108029004600643fd806280bb0084014806106fe006401187e50ff62c0417e806500ba24ac8a2841303820f344cd405d80c2006401187e500520dfc3b3873300ba2afa032c023004200a400c87e5076a0192010c0610052006401187e50ff600845808a5b05fa4a9c495914511e629d41dd81531335008601180190ff601e401082db091612543f2804d0c361b6416981d880f300a41f2807900f6018401483e50bd501ee014806106fe006401187e50ff62914041807b0e161d9c4959145082607041dd897481070dfc4a18947229e45143b384130e6607040e38a4b12ea03544a9407980520f94030801900461fec3bc85eb14aa01e41bf865d128d018602680290032008c3f287f70ff62bf458282fd0d6e0f940308a57010629bc3bc93d911e5020e01480190046) (ReplayFast.packedGroup 6 0x34637680d0810f128404340c388e6030a0d4d25303510bc625682f0864302741a743198dfe51a20adc4bd02b50c560298932861b2dcc8dc42e385c616da0d4c17f03510c1e3738376860b10e43d9430189620cba136c4cf1fb906ce13691e903650bfe03d901680cf010403381bd23d1093e127934a85ef0ecc76642f584da0ce421281170731009608780252286437a0bdc81302f6202a178c03525a9036604b80a3006a036479b42ef887a3aaa157c763251106ae157807980f2333c05281aa81c7134c17587d501c50bae20183ff0dbd0946253825081c7134c36c845f0b89011e05980472a42038a174c14d045d0b3e1cd8304857b06148e142b3909a46f439442af85de472421f422f895208ba154cf3f053700fc016400f8c56003a147d47d0c9a202a0ffc18711c5003e14781ff001e0a6c7a790650132405a14dc00f03fe01ec1478255014a3cca141c09b05050a3e99e81ff001e0a3c7a78ebb0126405a147d33d00f60954141c0a11c81095604d807a83ff4f740ff423b88e60362118c0951e4908be86388e101b508967ad8fb11dd907fe31581fe8407027472341ff801e52a4026c04d236a4192026c04d1c82027474f404d814601320adc4bf09863d4a0a2c04f03162a4a09dc5d7045d04960b981110082158c05993a32536045409d411d89fe00e43c240ff815e156c9ba40eb8f8a3c02046c4ad01fd003e0468d8f011a44340078455044a023430a867101d60954140808d221a18549b780eb001e1154a3d811d057a38f411d8124823b443437a861526de19c412a941d023a028c77381f51e6e46942ea8151257222c4146910329aa4e4208ec2cf1e6a3bb47ad8291257103ae04682710c2a080c046800f08aa1854886936f28f603ac7218e371c6a46944589103061639140ff8e4c81d709c401a84ad01d6028c77d8ee709fa2464057814526aa22c4080883f244a0334198927081d712b479a8eed052224648bb8062811b003c046933d023a09dca3e80ea823b52a4046c11d011a00a601e8028811b0474007845526de0894118829b02b638f478f8f37040e3b9c01f81110f8a46440468f38840f11b4973415ba6de0a6c23684bd04621154007822526e6012c08e80a31a2638ec01d815b26ce48fc459885f1036057c14781eb0186049417582fb0f5e10ac14185a3040d056e71d803b08da00fc08880b3126a1f140ad925d0a0a391c2b482b285374dbc1188455001e089408e8e431e4a3cd47ad829b28f64ae4776803f02221f148c8808d1eb908c622a800f044a4dbc9b9804b023a01c437a86710d6212d40b085630a7651ec15784a1024a38f478f8231006a14542e782b322d21ee485e94010d4a0a340f585ff05510ace9d18935253613dc8ec93170c4a22ac0249402855f047422a800f044a058402593730a763d8a154d0ab01fd0476340811d001e1154112c43f23920626052807a823b4f749b7811d08da06249ee800f044a3bec71e8f370aaa00d40a480d8844b003c08e93dd03120aa437a80a31a2638ec71b803b0aaa028c23684a10baa13e49ca9317024a1e2c455842b0ee6231ca8882251c8d0aa615480a31df63cdc0969168855311b42508d131c6a38dc01c87bb085639320c4d3dd0cfa355c0078179009614ec75581258146393208ec00f0dea19c4340811d1e6a390c7928f431e020a6c01a84ad024a3d6c0a4807d104e22bc6ad41259e8612b46c38d8308aa12d48d787b91eba1a94a3d84c50bfe4db43cb851503d622dc22d87410092092c312411d801e3d0c22a800f0d02047479a8e431e4a3bb47ad829b05fd047637a86711c863d0c25684b50f721a942ff90bd051a19eca3d80fe801f003c6c7800f0c2a1bd4138812508aa047404d807b0566057c2c7818885030104088893502b646440cc93da824b003c6c7800f04e2185488686f508aa19c49b7811d0136027404b846d094201ec734818904aa080c6cc83c1282a1aa48b4411d801e44349b782710c2a1bd4338846f05660aa4101825d2472127c16f82af0c3647442ce400f823a003c22a809b295201ea08ec00f08aa026c03d93dd001e115404d807b012e0274745936f08da00ec08e8e6903d60494455931709ee098449a941509fe45a2092c04f0876115445b8815266202b45689348823b4dbc01d846d013a025c02784c90dea10ec3388125282a15541408ea509aa13e406c9317115620bc45b845d0c361b7415d8091023a545a140c46d2a3d04b6250846d043904969b7846d08aa026c03d8097013a46bca8f8ea4801f003c092933d001e049413b947d05e2065476641258d020bba007d4a927ba003c81a80951d21003e9ee93730096003c16f8171007e044409280b315c2042c8c89203032e4762092d3dd001e0b7c0b8936f0076013c264843b05d2507417a90711d423f4c2aa82950292461403e8823105e223409681250502024217ad36f283a00ec02784c90876025473681eb057e0a3c762846f09f2113445988ab103620bc91e881485d34f749b9804b0a760ba2007d3dd26de0bd40078095052a0bdc83882ff88de4ae217bc09527ba4dbc25a91af0f72158c839846f29061e5a007c2f527ba4dbc01d804f0dea10ec33881eb05ee3b1417f8ad108de02b4007923e85ff4f749b78ec708de52ac91f42f7a7ba4dbc25a91af0f72098476386a508de)) (q (ReplayFast.packedGroup 6 0x149b742578166515412b4159800a3d0c0028381000a085c0bb936e821314c45c340058212001410b82fb05010426084821721c20d8c0028109042e02940bb807b1e160a7431582471e3504260028079000a027c10b82ef02f206c437684bf0ada178c894842b005613dc3b280a30b9e11cc0438e05171e3334467815911a62154084854a86c70274002435d8b9e0d72002c0051ebe0d8c1c342f385e629721b1c005042e0bee0bb936485e74a6c70e9304800b001410b93ff03550b7e3038388844b199c010420b857e4fc2002c21702ee0bdc10b81770956027c3ef804b000a010413893b5009a001c10593670912390a105c5e309560a7c04a836928f63bb41e884fd11620bc446b813d085600ac0f3876502021522003c5e3223e0d8c312400582ee00147218e9106fe013402a862b08ea3b2c53f86e90cce0e1416f400582ee0ce42b680951e4a001402a862b08ea3d8453f86e90cce0e147764005812a181c6c08d85006a0134262836928f643fc45988ab1162170c42f88b708b6001c0248005224e082c12582fb0c4a1d2c3478eed08fa19ac334873b09fa13ac4234217844a085c9df9094842f089410b8f67013a42ca10bc22505e6085c140c0a50835085e14092470502027c17984bf044a0274795803b042e030c375862b1ee1085e795803b0b9612fc2a78f5508da030c27c851504761bac98b813d1ee222ac93288b7118e12042438459042e16a2179c2251ebe0bcc1c3c09920410bce04f82250502491c826838700763d7c85382d1895213e4a40846f24610a069b2822585020bcc112809d1e89089617982810726089492382d08727029404e8f0e85a30a0404e82f32136027c2a786ed097e3c8433683950c560e4c16982d1147250ea1cacf41087611c4a6d43938c563d2a179c28105e60e4c0528d1887270e4c923822487270bcc14086ed013e12fc04e8f270b9e0e46239838da7d6021a179c281013e1bb439e4281844a027c14082f3248e0e32179c2f3071b3d0c1c0c099201d0bce84882f300aa11d43158a7f212e4dfc7a18fa50a0e0b0c27d837385a63252179d041053a4244257854f211a10ec26283731e850a06112809f05023d6c04c901d248e41241798055070211d43158a7f216a3eb4333838589fa0082179d04906fe428a140c28107a60a041c284ab044a027c1798f4f1e2650142e88eec85e700f404c82ff009e0ac403f813d11110a061c2809f0a9e12ac21c828105e63c9414e86070c563d84265920685030e1404f828105e7153c266837505e50e161128385248e0e1a1c5c03b0c0e13e41c4d3e522490e1e0ba9265090203f21c2c225248e027c2a783851e9e3c942628374870b027c2a784cd06ea0d1626684ab068a1c4a1c1c4cd095610e495d43818dd218ac85a40fd88ea0c7c9d68f3f01f90dfe237900a86eb181c01d84ab08720dd21bec81307ee202214dc67f00c10a062558f2528f64f9a0fdc04f098a11bca40806124aa07ea112c2810dda0894a65809f0536028c7588ead0876153c25f847126310a6e14086ed013e028c14d4281844a532c04f936f0502390c7628ebb099a0d16027846f0cda0182140d36f044a027c0268083012a3d6c1be8345012a131445b836928f65364140437d812a3d6c026829f011a0d1402484c5116e0da4a3d845a844b027c11286ed01464dbc14dc73d2829089604f805507a60ce49b781ab011a3a447218d13099a153c3be862b1d95023604a8f251eb6181c1128a7f0c4a11ac1259127011a07a40a4829b1e010a0614f80951eb60cf427c85c914fe0a0423583011e010dee72685e31c8900ae2f187b100550de676284fb1cb504de0cc83a1026d0dde25984af1d890dd6336939f111d0dce33681eb057e47fa1b4c5151e9d0d8e0298051134d0bae36e82eb22710d6e04a8f5a867b3bb49968f5a86730a7414f8e90813f0cf404f835b21060ce479c817706c6015423a862b20ba29fc8428507011211cc3738cd286c705dc83d84c3210641a41b190850dce41741b2c0c3248e00ec81c4363a10641741b1924720710d8e0bb907b09f21754238804f0876130c25289150076181c45580c3116e117430d83631fae155417cc2f90cfe055a1b1cdd30902121ca2086dc86bf025c79c40198a06140400c435b813e0cf41ad80a3013a05dc723435b867a0d6c04e8f6a86b70d6c04f833d013a3d947a3835f02b613043158f6c86bf1bb4061803b248e3ca21adc33d0146080a04fc33d06b6027c802435d88e633721adc33d014a345a19ed0731eba0d6c85c835f06ba42c48499073067a42ec374866706c6015423a89fb09f200848254363a1260d8c33386e9214a502a19ed09320e618ac19e8363a48e412a19ed0a506790d8600190f486b70d7c0bb835a86bf3d741af907284e70444139435f812a3b1a1aed0731eba0d6e04c901e86ab54c405080971e350cbe1aa832f1cc10d561968ed3028e39ca1a8c09b1c8d0d3e01d80c2869b027478d43479c7e026c73d4245848a11a21a2c8ab1ab5036e0a890f9220a036a1a1c03b01863b4a19cc3391e710d0604b8ea88673025c752413782be04da19ac54f045d0cbe7da81491f0109469cd941d04a23aba195cecb065302547b0432582e2044426b4025804a480a06dc4a901b509062eb824084af53c412b431188e20c42040c4730101) (q (ReplayFast.packedGroup 6 0x17840ef83791c863b2c16186e901b10b7631581998bc2390c7648ebb03323b2c37482c305aa10ac0cb8e6d05ba15741b1817922a62d6c8e0832285bb199c264843b1d8a0ddc1bc85552592131c48388db0d96522c2c242d58bc2078621581de83333b247218ebb099210ec2f087ab1cda10ac3b981df0f161ec41bc8ec506ee155498641139d5e532c1e8846f19f503ae1d993650332027c2f0829f0226134407580951eb63d842ae86e90cce454c21587b1225205e4015880f09ee1d143e58f4300423c940f082cd0cf6445c99742cd88561f1419f849883c313dc5c7810905e214b488b8b8681d70254075842b09660a7c2f081971e0215540ef8eed006243e427d80af123a209c0c291bd2411065e0cd815f03c50426088817103c22c345c785b90211044e14f85e1032e10ac94880ff012a3d6c7b0855d06c644a40bc86e90cce454c27b8f43006a51ec010826f05e23c942ff867b04e224b408940ff8bc22b442b3819b01ee03fc1b185bc843717840cd88c302c2080c07b81e30fce16fa101c55d0336230c70381f981ee51e20cbc095032e03ae0a8814901d63bb20cbc0951ec21ba4215829f0bc2080c0cb81f88407057c169832904522d6a0ccc09f033210ac3b987b101fd066604f862b26ca025414f87ab1e0205240cc8f4283f343e477681df82220e120ccc4f928f60bc20cbd3651056242c2e18823096245e43c5880f0f7a1b2c7a78f010aaa131a07fcec506b641c204fc00527ba027a06dc0390185027e002800f013e036c75581291d423aa469e80ff059a3a8a07fcea51d3a065c72a80ff2349065e7528e3d0a9e173c74e8473032e39a407791751d3d065e088803f1a7a04a46da81850332065c91691d900d23a7a06dc09f000a003c10d80db26de19f46ab81df1db2355416641df894210e433e8d5703be080c37584731c0a4d6c6968e63119614ec2f1816106ba393c23a927703f23962101c67d1aae05e410141df894219f46ab817304061bac239935b119a22b40ef82ee8407357c29d8ede81b74dbc04f821b0406027c002821b001e036a159c03b0186505210dc09f000a35247668d4d059a003c7638ec51d5e153c1288ecb099610e4721821b1cb600e41688ebb07a650ec748421b9d8a086c1598e6d2a1e45d475d42b3822200fc2e4854f1a9a35246da81850332065c91691d900d23aea10dceaf08d611bc6d38eba83bf1eb42f1817328ae4b148af40db88e6036ca0a84a10dd64d6c83188ca81b7027472540d98a0e0dca04fc00503be027c1598eab0cfa355c2f181790435027e0ef800505660d7c9b7800f08e6027c04b91691e6e05442a780d8813f11cc2e78035087212fc25380db012e07d479b93170602153c04088ab1df62234463809f1b690ace05181df800a077c17b8eaa83bf003c15981291bda41dc83981df059a41c20efd059006a3cd427c82d120ca01540ef846b2a3229fc81a9169052a4cb2159c2b30bc61eb45b980951b060b360bc853a85670acc04a8f5d05aa0a4419e811105990b562658f4308723d6c2a7825128763c92159c00f0651077e9cb80ffa0c622aa06dc0971e79027e35a85ac800b027c00280db01fe077c803907503f7026c79d41df82ee41d483e85cb1e76417c0ef906b00aa11cc0fd8fd926ee549c7cf41fb9ba6120492380fc83bf00f42e5854f08da03bc91682d11fb2061401c91f701663e7a07fd36501b70b7406d8005013e077c0fd80ff01363cc404d8f372552235477d941b1dcd03fe7fe9003096e3c3446a8f85255249948d2833b05aa04f407f41fba002416483888d525523e6c7e982b31071077e04f800501b60b740fd81df07020e1c1c4c09b1e610e1e04d873d0dce40fa1c0c5cb0a9e3ff421c8473060e18ac80441df895e153c82c8f35087213e402a862b08ea41dc4fd8667206a077c455912483f7153c1c0807b05e6026c7988ae51dce50140fd4381a00241648328f35289e051216ec09f000a036c16e817702ea491c932848101fa0a6e14d906720b640dc1bf8f3685370bcc25284bf03f6415c3368061009e3cc20fdc54f094a12fc21c84f903f60e0478f41fb89f21cf42a784a5097e0e1c0fd804f05350e1e21c90330703181c336815685e711cc32c42dda0b205dc83884af0a9e10e479a84cd09f2491c81a91612249036e1c08079013e0e040028eab05ba036c10b8e9d0e7a0bcc75142dd813e0014755838101b610ac25282dd1d46178c0bc9129223e079c27b8e9d1caa0404239934900720e1a16ec381013e001475580db1d3e3a742e5854f085611b471e82dd22d254440c2922c81b710ac25280db0bc605e4894802b06c613dc88f81e7047e040418f804d26de11b428a8035070f173c28740db870e45d404b84a5097e4dbc79b91690872153c2e5815109fe036c2bf868325290e1e04b8387012e4dbc0268f37245e45a21c3c42b2a2206149b7804d0ad63cda1c0c0050702020c750438582e2079a1c0c0051d423aac04f842b0966416479a83690bc644a40158363223e08fc7cd831f091241921b4d059006a41c416884f920ca015423a951914fe40d45c88f9a86c71204246855e85f71d8423342f38bc618ac23a818106b90a7604b903e842f18ac0c041af82f2178c3d8842b03c624b44078403035d05660b6856305e500160ac8005042e0a740bb8392853b) (ReplayFast.packedGroup 6 0x27c10c85072136178406c8207013a060404480bf20be3f3c7cb905b03320c2c9d288db018322dc06040bf8876130c2f08215117223342ce9331018207e483e907f1faa3e74373861f007246940578cd319f222c42978531107e341c06586570c96306405f8cfe83f307e49d986e70d663f641828f9e842b237445693591f3e3e747bc82152591081e04e82f283f33e8410e8fda8303415c8338fd11f3210ac35440c18b3a5474998405d813a01da015c07705de027c03b802b0cfa355c02e809f0182060403b936f0056003c02691af1d5238f423985e11d46175427c82d51caa141c8d28cf9115622dc2ce86b905a632420c0c077013e0304015867d1aae01749b7804d235e025c23984a11e6e07d42ea8d5b060222c477d91030f8a45a495c8151040e0a342c38f1f0f164e42060c09f0056003c03b80a3013a4dbc0d28e4b0dd60b549b38039018646bca0a405d80aa134415785e1018100ae9b2802b04f201dc04f8e3d098607e48b48eab0bc204a474e847309fa00e402e84d1042e030ca0a855d22a611d418f93ad19a6146c28c862f0a161ea4186405d80ee469445788cf116220fc45588b7105e00e42398439013e38f4261804b094a3aac2f08129009a013c2ce93310c3614448fe8ea90302131c06180870a9a505410d8e69015e4a4c40a813d024207a49af82bb08560d8c3d8892d22a61f5c8ec805c84f3027c015807703f2025c8b48eab26de11cc8d288b5105a06d402a82791e7a11d44fd82dd9e3e0a84a0641b5a34a22d44168097094a013425e82dd1e7a1b9c0408f37043606d216ec8b5105a09e625287ab036b0a6403141998baa13ec2aa8147080d00ae9b2807705de07e403b80a3013a4dbc9b391a51166170c015862b1c962bc41e98e3a8057027c9b78077014602740fc9367234a22cc2e182dd282a157402593730bc206647258af11c760104138842b225200ac1b18179258e4da43b59153125a142c8f481c904f213c40da864103de017216fd36910e90b769b2807705de15b40fc850700ee1bb404f85e1013a4dbc166d11305790b0e27d82bd8baa33e211fc42508320dc20fcc077013e0b541774077813e01dc01e81f91d564cac2f0817720e208647cd924702ea10ac81a9059032e078c30b8fd3030a460210cc5e1022205bc99041f980ee4f7403b81f902ee42dc86084af213208647d984ff0072491c16f905084333d8c8608111248e414415f88a727e2092c95941f9813e178403b8177248e05d421592652522065c0ef892d03c6127c0cf81f9216642448248fad09fa082e01d82de83f305dc28380eb03f2086411f820b1f4a051c7ef423f807a4b048ec93b484333fac0a38fae841707840a381e483f32dfc17e8b6c83cb3c04a26820b1f9907867d58f7d1dda3e54264855506e9042623a93b503924eb43e984210c86204206cc15d1ba6159c0cd81f9092101de04f80d900ee3aac8d790710bc237b409490590f5e10ac40788130f9604242688475063e1da49d6851923e90426a2781df22d2422c08440c188ea0c7c06093ac80ef036404f80771d9a078409e81e50aba496a0f2c7af0bc2003c7658e4305860b54762850705a60b9a0f0c09f01b246bc04f80771d9a03643d785e1085635240f084d108ea0c7c9d6851b0c5e1f5a0f0cec51d5e13e4128800f1d96390c2678ebb03ca013c2378e5b0a0e00e41e881e1115622c473688b7107e51fa0f2ceaf1d7611bc27c85e1001e3b2c72184cf058635346a38d4b1a9200fc08887c51cda08649af818503ca108421891e9240648948ec8e91250200ec2888cfb089908662aa846f09f210e4418883311ba22b496488bb0b0a113422593310076086203bc0d9013e46bc1d9823f013e03643d785e10856203c3e5881316e6094415e805509a24dcc04a936f032e3d6c7768f010d5211ac9d684630c4e146403b42c18a86031a15ec2510856178404a936f032e3d6ca3d8eed0d523c0211fc2d5013d030628d85190c4e18bc4d380c10fad03ae27d84f91f49036604f80d91d563a842f080eb025641c4894802b06c61d1416a8f9b222e4cbc196412b82a205241608f9a81d7027c06c8eab0bc23a8483a80eb0256157421587b1225200ac1b18179101e13dc3a291530f9641648379035059a3e6c88b932f1fa60c7ca27938f26a904ae83a85e1025610ac0ef90711f3613ec79a9077099e199c82c850720de40d40f08fd3060a11aca8c41e182be0b4c1148b58825741c479a9077099e199c25985e120ca10ec027842b03be3e6c01884fb02563f4c2aa92c9015e223445c883b11b6031c2bf8543252504ae21585e1032d04260cb8fd281d718ac075819920e103ae3d58fd30aaa3a8483a84b30bc210ac3b9878b03be3e6c01884fb015e161446d88df21ba46f409582bd018d036604f80eb1d923b342f080d9027a042476586e90cce0b7426881e10aba454c21587b1225200ac40784f70f963abc0108e91059a08fc18f42dd9c86199c374813d0bc23aec0f0855d08561ec4894827d06c6203c27b849f1d5e454c3de87cb00421b2c7488907059a22b41e88e5a83c3178421581df032e0c3a084c62b01b204240ccc755225104263d585e103c20c3a06cc5e11c863b240cc805509a20b7476586e9058610ac06c855d0f6244a40bc802b22a6203c5ad8109278e08fc23440d98856))))) (q (q (q (ReplayFast.packedGroup 6 0x130479e402182560da4839400381ba000c06f802100ba0f4c0bc8271008205dc2b6802b00261b94025809d017e4d9c01c91a509fa38144588e471c9a0dec41f855d258e086c1b1842b26d6454c0f381c90372040432381ef1375017606f83d3000600840bb8e43005605bc010817700063aec06f802b0dca06c4764805d1cb6044404f40e380aa4eb4970823723e1000e05180df004205dc0158003012a093c0158f610dca1c247af83d3225213dc21581790bc609c43378291006a010405f81e728f63bb4080939704de22cc45885ff103620fc1b040038c56003c01a84ad01be0104010802b00261b9404a8f4f1b0e3d7c148866d04e205e4a3d826f0bfe01dc77684fd07a20bc445988b10cf6206c41f856325a24e8c0e4865105ea480c1b8810103de0c5400191ce80ef044403b40df81ba039401081770056037c0719379005605dc31581c71c964a7c72487011c99071e0158177013a038a0b7c7011d99046e2f1847502f20d8c894842b0f620c7c9d684ed10f60f6c31d86270ea644b440640e5804205dc9ae80df004205dc01586e501ca046c38082ee82370ae408d846d013a4d940bc91011c75046e7208e8f01f23afa072c0df004205dc01580e38dca390c74880f9049e3b2206fc02102ee00ac05186e50462093c9b18035095a1d0c30382e510c10376010817726b90366035950d1bf1008607192470056038c0108055007a01bc23a93b52776099431f810f275a4b84268851f124a1c940e340d18076502c23d80c28043038c01e8aad01c6491c015802101a202747a285d51e8212f421d8d751af2426c9e086e51e42075c46680b881a3038c01e8aad0042038c06c809d1ece3d449238f270cda034206cc0e3248e038c010802b0dca046c06c947b01ba3c8ca1a8f5481bb12f4372834f01b63b9206cc03d0dca04440b793bb003a037c06e80d901ca11ec25e8f2328163d52072c4f7007a05bc03f910f090a0444250843901ca0ef40ef85c709ca2334456931700763caca138ef881b30444250846b08da01ac7aa824b01b1046e04e802081c7038c9ae40eb87361012071c02103f2038c010802b0dca028c9b3803901d61bec17740eb834a030a071c111007e008401586e50146027405f93bb1c76015472084bd05650086010803d155a008401586e501c642447a19095095e046c28380eb248e05d49e19041051a19b40f582bf242a442447e869321321bec84b82d3099e289c5ac857123fd046e84a8e03007a004c088816f277601fc024805500a60144146908d0992491c11f90412a2219b40f582bf030a436a071c021248e00ac37280e31ec6430407c905081c7008401586e50df60a7c07182c10056008401e811b00aa11d49da863f08ca1204993411b895200ac010829f0df6046c85f90a7209a3ebc1e8886d2771046e010802b053e05d49328485090210ac01e8013023617840cb89c722a6078c0f281e10392061423588488237008401586e50df60a7c0ba9265090a10ac01e850701c609e409b821d0586195432382730c0e046a161c2d30056004c0e48c8b0452388210ed0a50a9e087214fc6fb007a004c372811102de4eec00e805500a6014406f84f722f6269c0f385e1053e0b0685990b5044a412214fc8f1007a05bc03f910f090a127c088843901ca3fa413c90bf2876413213ccfe911e20dd4139cf25068a412a10ed47b214a0e0c303844905a2411a046d0e321f101a601f811100d100869ae808d1d9a00ac76287011d921bec76586671c86133c12881b100423aec027846f00c23b1c16a805d1cb5008601586e51d8a13e4765866700420f4c748408d8056023414f824f26c902361ad808d043a4ae404a80bf1dd90876046809507a651ea046c02b043a023438083b2811b00ac372808d26ca0cac04a866728163c92046c08d012a51ea135c2c127f1023602a808c849f1c0417b408da6ca0ce4046421d8df60eca040c0810982081a10cc3d32069085e0618f36840f0d0479e4149829205447e9826b1f3507e60518d12817312f405c41b3898612fc72341998986390206cc0d91e45057625284bd08da2ba448a412da1f2018c83885df265d044e7cd905920ea12ac30b8a0b021322cc2e182c8817f044405f40e5a94e0ec493e40e381d60b8206cc03b0c0e218205fc273003a489202ec66d057e3abc21c94cb09920f44089805d116622ac28b881b105e2234497935f0ef6049c1f4409f84e6007415f8743244a3a4203bc33f049d017628a8112805700ac0bb803d00ee027c05f8eab00ba3d347b484730baa036477a923f26ee22cc4578f090b86233c915815d1ee601fc376828d0b66181c9238f2e81b305dc7b485d508e610e46cb8d95007a01bc88787c502de121424384b91e1201fc7b985550dda0c1c7ba80d908f612f4a058f591e5e01543128a7f01c606ca06cc5550baa11cc25084392635017605f805d1d5502fe015803d2656027c2f0802b02ee00f403b8219017e039408480d881cb141c7988f491e8a3ba437682c281b3027c01585e101b202fc0bb82190a0e01dc84d80e51e663cdc77d812d1dcd039604f802b0bc2036410c817700ee03947b38eef0dda469445985c3248e3c9c30382c881cb0b342ea86ed1eaa3bcc0728f06817f027c2f0802b007a02fc084d2c100aa13441578108817f01dc261802b02ee) (ReplayFast.packedGroup 6 0x16403c420980ce01e202cd33b0412016210ec2a504d20d641ab84230625082603380f0826705fc8d6813281e34f54207405980ce0d543738067068e03c402c803f28b601ecaa982830bb60572078c20901e201542688475063e0abc9d685190a3618bc31387a50292103a078c3470dce129403d82830bb602e48d683d080cf000c033805509a20abc16d80d70bbe11d49d6862f05ae10740cf817903c5019e001806701e206de13486fd274106d637e802504d2010416d80d7085a24f4181825f28e90096134804105b6035c49382750049019e00182db01ae177c078804104d2109c0bc89a927420a940f1819f05b20db4a97864700cd04861b3836a81e3000c16d81b10ada017a060c17922521ec48d880f10931023e2ef92ce80bf035c03d8003011e1b9437384e109b206d402f93231d62391475e8e931daa43fc2f080c080bf135437386e5000605dc2ef8121036e067421d8eb91c9a43fc02788ab116e4cc4288932f27d2017c73a41b5800606d49918ed2836b000c0bb8eb71d32479476f408f80f6035c04781b5043a04ac0018eb11c8a3af437e847102ba245410a85c701830304455421d80f6000c9918e92836b1354001855d0bbe1b5c4e182770dfa109c4df93b10635048600181770d621bf40da408f80f6000c0479323024104ae01e9313000504860018eb11da63af4749815d08da503413b8215051a087a047c003046a05dc001808f043a09dc0908e571cc211cc117412182ee0a5c0908ead048e04aa090c297000609dca8688c302ee10ec238812084631c1c75c421d811e05dc001846b04ee087472b8e61045f5034146821f1cc508762358177052e0874756940d0255087614b800308d6177c0bb843b084e065c090c037289252d471f8eb702ea39aa047c177034a000c74c8e531d1a38ec7478439007211cc02791a51d3622aca36821b105e45ac15d8e6726be02bc090808e817713ec08380bb061505ae213951102e204440cf821d266d04fe213816b0bc204fa10ec01d0da5086671d809b1ced08562ea8ed481bf129406f869082573d5c04b8ec081ef086c461819b02564a7407b85be82eb02bc0ba420f955a06aa0fcc4a300660a840fc807c840f05a477d42058baa176c74041f98ae24fd20f2c7b923c21c0c86b942e83c306ec8f041d78a9e075a084c2ad02121ebc382828f23cd076e14b90ff03d641e445941d78baa13e425084390076181c17c80c282fb19b49a3408f8942246445588b1115e22dc41f88cf2526021a03fc17d03b64392021c04302c64ad403f8485011d072679e804b0dce030a0e3c4c3097e3ce20dcc8a90192081418c8232836f177c760819d1d85006624380190ce506d62ef8e99033a3a6a0c0d3f11d3105d60f58297236e00dc40c416f8e06178c29d84332521052638385dd083e1f5a096d3ed1d2904ae0cd930282371d8c17d411384723b6a084d23b09b61ebc1eb40ff8b9e3b5a07ac56d0bb2083a002c6e50009012e261804a81cb199c163829703d647fc00490da81bf23fc05c40dd854a159c09b825b15a102ee94287dc81034f547a64077815e00e42aa8143045e431c8c081b72239017619f804680b70cfc0e282c52536450c07a837080a7141c0b19520809b134423a93ad00aa0aa2015c46f234d008614c932c8027172c05d40038026000c9ee936e800700ac0018475004200f40ba93b524ca18fc24093ac8007004c001905920be129479884c300561b9482b82f308760c449b7905d02ee491c82d90310d3217549d9866d03d64834466855510de3f3c167931480434dbc009c021007a2ab4010803d005605d49328481002611d49da863f2759004e010817524ca121424093c3051a00f4923804d094205dc21c80030056004c37282f300a2014c14d8eab0df610ac169805d0bc2065c4e3915305aa079c0f1892d23b2437c0e480890302016c0c2863d042a092446681e927663cdc699907e80bb0d9483d4053a0fa0d3c81d4051897a4d3a026c021007a2ab4001817720e213e4254802b0dca41d492390350c2e04248924021800600ac01087011d550086001802b066e008402880531d4e11cc02e804d0c560f4c38482071d16046c146940c80bb1b9471e84731a7a05e400983111d4a177c2ae805d04e202fc72a91a5115620bc45b859d0c363aac215836304fa079c8a99343022e47a486f82bb2235017623981791d163aac37d842b0f6244a410381e7281a03c414683da80a700840019365012e11cc02983d305ba0a72029c021000600ac04b93650dca014c78f80bf22d2381479c81b51d55014e23982a1281a3aac37d8f3c80a30084015833700061b940288e3d1d46130c23993b309f2030c466803b007222b47458e55089609c40b885ff00ed0146010800300561b940288f3701025224315804c80a3025c010c02b066e000c79a8ea120ea00842b68051206a0f4c832944f009e02fc7cd8919115622d445b882d0a7a4cc4839851105323a84031812d01fe13543844051800600ac83a8ded00261b94089803f02224eec02a805300a2419411f837f061241ca010c0031d4200d483a8f3520e2037427c9397116a20b4010805d206900860019071004241ba06ec00320e241d47508f35289e13e43159077099e199c10c803520ea10e430b82a10f6a449204fc4c3069d01760a493cc8097)) (q (ReplayFast.packedGroup 6 0x39421c80e300f60764a6e81991e0605f477740e3a6460162053c8f5096e00f4a2d8f471ea63d942369313044e029c7829377280a3bc205dc075008a016401e945b02b6038c072932300f6174c06782ab29ba313409e80bb1e463d447758607066902eea6e81d9007a033c2e9827708da02ec48a815d024622ac37290dd01a220e477a40bb9e4e02ec77240e5807a516c2528f4108764c8c03d866d03b23bf49a394dd1dd1038e13b8f6f01b31c1c068c2ab2925029e153836f033101d602c803d28b64c8c12a405980ce01d402c80a701a2026c06c82770dca074c72640d988e61294702873d26b638d40998e4481a30164053827700ea01140688e3b01b2392c31586fd1c8211b40938e4c81b3174c0d986e70721034604d8058814f0164022835080b7059402d405981a201ec1e980d100f618ac74386e700ea011405381b308e60162068c04500ea029c13b80d901a2038c72292db0e79038e1e9827725b6129439e83111d79034602280750366034471d8e4508e6075a068c04500ea06cc13b843908e6034437286e7084e0c6c15d81810c56038c8a5837f11723a4c336934081b3011403a80a704ee036407280bf274215bc71a40e581b20f4c13b8075094a02fc9d086e51c0a0c4472c40d980ea036471d847323ca393206cc277008a01d40d980d90dca1b9c104842706360aec07782db01ae038c1bf80e5000e3a6a077c2db01ae18ac02f81af1dbd038e23980e281cb11cc8a5837f117207f472940e3a7e23a3a06cc27701a311cc2e78e0501a20e340348e5281a311cc252838d06223a3a053ce83014e4f5476c40bd82e60452053c4731d2a43fc459881b1db251b415d812c80eb01147598347094a38fc03a8311014e0f4c756407580ea3ac42a780031c7e12fc69f84a50dca1b9c75b862b017a3ab4235843b29ea452a053ce8d00ea3ac42a780031c7e09dc25f84a506223ab431580691d6e54142838667298e07ac16391ff04622ad203ac00304ee029c756942b00e9029e0018e3f1a7e3504252831101de1b943738e6b1d6e3ae40b0917f23d64ec4a5740759d1a000c71f84bf1a7e3504252862b1d6e017c735855b031e039202fc47500da043c13b816101b2038c610862f05ad016625285cf282639da028c2db00060e4a025c2db00060622022c04b014a012c02f8059034a04fc2ed800300f2026c0fa80450c560f4c0e4803b1e3d011623984a500a21b943738f3d1d5613543e780751e3e50141588ee7008a4ddc1034075a1fe22c488193831df605a493293f1090e521a028cf3300a2030c0ae80391e3e5014773404b80be01640d2800300f6134418f8511009601d4376807b013a0f4c23980d08097000c03d862b200603d40539009009611cc27c803d0dce4ecc04f88cf244e234c2a341a580060e4c00183891ff903460688f0a813f000c7f9809f1e1904fe04d8f3680eb000c68c4067800606aa02fc05900ea017c033813f264653740ccc0ed08d60f4c113807b03b24f5404d8ef526ee3c220abc1d9067504fe914813d07a64c8c03d94dd07a6176c23981f7094a026c7a88eef22260f4408380f18f2a22c446b820081db0a9c134803d00de06f403590ed29ba03b205dd3770136076477c406780ea00f4a2d805f00b202ec03d80f1044e019c23990ff013622c488193df03b2048e01e945b04ee3bfc155815d0dca524c784406783b2537403340f183b2537404d8f0328363bba03bc4ff00ed019e04d80671dc902ee991807480bf01d402f83d3264601ec04d808080bf01d402f803d28b64c8c03d809b1e420764a6e8efd01763ba202fc075007a516c16d80591e8a026c02f40bb806e02ea06ec4bd09863d0202ec16500b901d602c807501ba08140788473043209dc87f88af119e048c37e840f024f10a49fe4123894a0d540d2947281bb01d423980dd09a20154157847500da040418f851128b600bc31581a5285601d402c8233296208dc2528123042a143a06ec237084e01d416d80d700b211cc13b80dd0dfa4e846f28209039e0c6c15d82cb21be04fc28440dd84ee055ca588473033210e416d80d7094a049c9ea93a1042a1b9427288cd119622b49ac844b1cc234b42ff941701ba393a0abc171046645ec4f2412788e6066425294b10246085409388af119e13943738ede824f43fc9ac8e528247141ca588277084e06c416d85e128da087c383819702420a3409182bd0dce138c19785831d31048e21c80d7094a1e2c40787d70f961f4c11683a702461b9c27186870cfe52e47398cb5024e055a091cccb1832048c65b423780b23b5411b82390c563b4a11cc07500b211cc6a882331daa08dc28394b10dce11d4a71423783620b6c9ea805e833312f40cc42098e221c6c30c91ee80eb01641a380750c5635041198e571d623ab4a5a866d084e38fc2618d4105b6035c13b86fd23d64e848e98e8d298e0aec16581eb0152437c86d8e6b030a51aa03ac0591c7e130c7588eb70dce082426882c7285611d474694c700ea4eb2119c2db01ae00fc0b542099d5a10ec21384710baa0c1c2aa8e6b032e178475c4059a7fe082499d805880cf506c77c405980ce03c402c420d915a096202cc05900ce18ac1a3856d00f6554c03d859f01360a0c25e846d122a22ac45b840f0486144422c820d27e101669ff8058845f02941a6405980ce) (q (ReplayFast.packedGroup 6 0x1ee04280510982008c002809b0006027471c807b1ad21bac037803d0972134403f831f04260ad430a82710a324e62042c09f014a06c4002808500f102960118005267a09dca3e8e4c813f008c002809b0006021471c409d8046000c786409b800a008c99e94a91c71025e0118005001e392c99e8003045e3cf2028c05100460014798933d1c7d01fe00180050d0202d2025c427223d008e0118005221a003c0a980668047026c04b800500964cf4041800f01760014025933d097201fc011808300f611d400786eb1fe640147fe8eab0b9e128423982d301fa123c1638c8d0bce046406a828d0695012e002807f0106003c74386eb1cf209dc0c18004804701fc0418005001e012c99e80bb00fe020c03d84d1063e146402a847508ca189c002867d1aae0abc025806f0972084c39591630dca4cf428d86eb1fe63ff4755803b094211cc163860f0ed21e9c146802324ea0df443885dd115e469c801404b80f6134402a847508ca18bc313831f0a32146c28882af000a19f46ab800f1cee39ec743803b09421bac2398e791d1209dc0258e81040a13e4108850e80ff020c03f809d007a083c002409d80fe020c03c407f80fe020c002933d1cf63a0c03d8e0525ea3942041c08f000901fe2618005001e027402a84d108ea1194041807f014a02d499e80a70076027c061902a813f001499e80a70c36130c05c83fb013d02e61fd9002814b186c052407f8986027404184d100aa11d418f851b055e001433e8d57096a157405c806f007a064403f89588173130c04e84d100aa11d4232861b01060014052831f0a320abc33e8d57001e39dc743847307f639e43818a9903c10296002800f202a3fd473d933d07f63ff2041c4d100aa11d4232862f0c360abc002867d1aae000c53f933d04ee1c0c16b841d033e0c6c18e82bb08020a3453880b9014a243404140b9800a003c746890d1d6d02d673b834f1d01029674980db1ca50276002807b011f52a40014083800a003c1a18e98800b001404182db00060a02043c33f016a05fc1514083810e0284043800503f6021c002808301363924a6e8ef28107023c0418005013a17649bb809b16460764783409d800a026c724933b1ecd023e2398082810f029404194f9014a020c00280870082023c06781d9248e5014914833b20523e3c09e8555007208ea047c0051d0a020c0028269054a0c9472f803927421b9472484c3084e35646ab80c31c0a13f48d28ed11dae22c40bc85df032e20fc0f189bf1ce2067c08080af21be032c1989142810f02940418005010e138c270808f007a033c0ec94dd264640a419d93771f1d023e052808709c2138c04180051ab23a147248e970076023c768809d007e08cc76b82d128b63afa04ec083000a3a5c01d84a1010e138405284e31d0a023c76884f9089a22ac7248e5f26ee39c404e8ed705a2418c75f862b1db502760af8427000a35646ab819b0ace2b440cb81dd026e4e8c01385e121be098c08982cb0629023e041803b084e00146ac86e51aae05e40f5827723a6023c72f951129421892047c427000a020c7248d591aae469404e88ab011e017c45b8ed729023afa04ec083234a22ac0028e491ab21b9425084391aae39c405788150092013c75f809d035e18ac089409d82f2109c2ef84d1137e078c4968101022e067ca00826306e21444122831a810f02940418005010e3c647428ffb098600f4067803b018640a2043c00526463924261808308e612840028e970076030c76880b9010e2334456844d234a13dc04e40b982f2001421385c701fe078c0f3819703be3b740cf80c0814b00140019006813b05dc72f82770b11020e00293a680b3134423292d708c5001600280590102020c00294f900b1020602b800280b30164051800480eb01c412b405980ea016400280a11e1e02040014075800a028400280591e420a8406b84a500ea3c3c00182770c5601a46bc8d751af63d2c77484c10cce1b9c213809d1e8e4cb47a2817900be3bf419680630f321844415897912da063440d82e324e90276213827708ea543402a84d115a21194031861b0c5e20ac36482d71216206c15d819f0d8e0a243de80ea80eb001402c8f210542035c252807b000603746bd8f41087601d47a582770dfa47ac33681eb013a3d1c7a6917f05760b2c8ff90df0a9e51dc7a2409d800603747a081eb0cda1bf413b843b054212947a685e122fe1eac0ce82bb1dfa50447a240759e8210ec2388d751af23c8415084a50cce1b9c03a8f470b9e4d6c06f8307119a1814300855b0ab2155c437870f051249d444c83e7232901d637386671e8210ec23882a1094a027405c8307119a20944b293f503f21e2c03a8f44813b000c2ea8f451e9a08d410d946d1dd20aec476806280eb000c2ef82350406018c7744059812e0012025c41f0e0e177416f8148808b22a406480fb0bba1f3c37e8809029218b40dc4005813a0f4c025809d07a6029402280751e720164002866d1e623ccc79b843908da536a052c09b013a01d400183d300f502760228075000a000c04e805901c602947878f150e7a3c5a071c059013a011403a8005038e3c7c798803b042d02760228075000a016404d809d00063ff404f900280b34ffc02c40bb813a4022053c09d1fe501d602c803d008a1294a2d815b00ea02ec47a84b7014e) (ReplayFast.packedGroup 6 0x15541828147015e0124446884111b609aa012c00707a600dc003804101ae167c05c800301d605ac009856d04a2000c27c846f058e1ac40a981f90cce013c10081fb017209c40fb84cf02c2141c91f8305116622ac2e1882f116e131c04893310b3a15442a980ab0a2e187441b883510ce231442c82530f1e180c0c98c0d182a1a541ee8647051a0092041c00b030a10cc2f09208809312bc070400da652236c46f926b237a00340634033906222e49a14007800e06ac00381e1006600fc0c4819528b60bfa003c0030106001c01994a9084e09dca3195110c4a11ac0c2804900360842003c003006e020c0198007040602e426786b1007e0444213817102d6526c0cb85e50a9e04240fc84af0cce004c21c84f927964492041c033000e032c00180c301821ac401f8111084e05c40b5949b0bca0424112403380660784003812d02be023406d405fa1ae0c7a019c0030106017c04180e7011a001c04194a90065039ea5482248107039c041411b8b0e11dc2c040e78196039ca5481f881cf087c0b0408d852a023492840338332015c03d40078066039c0d58189000e006c0ca846b05fe015487740e7800600cc00382db01ae05cc08d816f01ce01e208dc11b02e6518c13b811108d6189400d8049084e08a40ee411b81be039e0739462806700cc0118003064100ce003803302be017ea5481b900ae0602019c007006652a40c4819505fe015400d846b0e0609dc03582ad238e13740f24033844e0b6c06b8007006606f40c484fd27564492019c1e30066015423a811b00be0cb414a9251103620ac9e6807d095a4f020f1c1e3038e015c02841e3832a078c2f1807883c706540bc8427009e078c114c18504230d241084227800e089c3818a6701b5089e06d82258392015c06f4219842a00dc01e933b0432026485681b284334cec002803d041a026425584390cce133c06e89b503d6549413f91ff10e21e2c2a688af141644940ae84f7283d085e50591190e51083604c81ae83532354954815d22aa03d201bc07f042a06c40d58215013600dc0d481bb042e1be40fc94cb002611bc163935f041a20c20d4c6f903f2532c0098277013605840d481bb87a603aa0d4c4fd0072041c23783d122aa22ac45881df105e20fc163935f030a0a940b69257222900de10a809b019600dc01f81bb28b6026c10b8703017203ac02781eb04da0a340d44217830a061c10c41bb819600dc009803f03f20b1c9f8846f28b603aa01bc0cb099e080c05c8161006e089425a8703002619bc16381eb0f720ab494391e121ae4b6424d85ff0376085c23780eb063e1444276851915da164c0cb81df0b8e214a112c161019607e410fc0131416086e459881b2a49086652e81de842f1ee4009816109fa114445988b1103620fc14587290736077c130816d09de14341ec4215800e0854095812c842b01fc003c00727fe0782109c6e9044905de46a815e80b3438406d400782ee001c04d84cf0006004ca5480b90406000c23780eb00be077c235951901960154a318161087207e48978667141622ac936819700b2075a108c1eb04d90016002822884130014a304207800a5132102c005217d080e0028d48840300146a341fd800a3b2a0fdc0051a9507e60028ec883eb001481141e7800a36120f0c0051cfd077e0028e6c83af001476641d3800a372a0e7c0051b0d02ae00280aa8393001482641c7800a429a0dec005204106e60028fae8367001483a41af800a41620d2c00520ed067e0029070833b00146f64199800a42ca0cbc0051d8d0646002901e831b00148494189800a403a0c1c0051e8506060028fa482fb00147014175800a3eb20b0c0051cb5057e0028f8a82bb00147cd415b800a425a0a4c005216904fe0029072826f00148004133800a4092096c0052039049e0028fde824700147be4119800a3c0208bc0051fd5044e0028fec821f00147e640ff800a3f9a07ec0051fdd03ee0028fe481eb00147e940ef800a42a2075c0051d75039600290a281c7001483240df800a410206ec0052069036e0028ff681ab001482440cf800a3e52065c0051d21030e0028de0818300146f140bb800a3a8205cc0051a9902d60028eec816300147b040a7800a3c4a052c0051e49028e0028f5a814300146c1409f800a360204ec0051e9d026e0028e4280db00147af4069800a3d8a017c0051e69001e0028177000635347218d4904ee133c0038475276a01a402f806d005e396c7368eaf020202bc21c84fd011e3b248978667254222ac458926d107e3b1c06384d10bbe04f49d6842703c618bc0cf82d6800f0014001827702ee35246a6809b000e3b3204dc00502ee3aec00182771cb63abc27e803901363a446c78ec9254222ac41788b722963b1c2ef842702f226a405881e2813700140bb808f1d9200140bb8eaf009e10ec001837f1d8e177c213819702ea39b204bc055149d021616d8002810700140018e7e80ff0014762407b800a424203cc00521310146002908c80470014001900080273abc002c0510046004c002800f1e9601cca7c806680a3025c009c013014201e400994f900a2004a03cc0130046020c5a5405181460272009c013014a0144002803d0362083a028c013036201e2009c08500a21304011800500f6026c001809d1c723c5478b86eb08e613e403f925f0025)))) (q (q (ReplayFast.packedGroup 6 0x59c03886fd007e042c8f481cb06e200b4019806103e619e400c403b81721ec40224033805a01d479f4025812600240218007001a07e401d8197028a0dfc2ad80cb02b2077a006c009000e024c8978161001a065c244803a801b05840218919115622dc31580eb2662144406481d68013001c99d800c800f001400381a5000e067c0128007006606cc01b876d01ea011c09f813b0011011e2b3828500ba0e6c0ed80dc8067024c01280070176141c01b8033036500de2378008806713e425485d702ba012c083814d15ca0bb491f917d023a1e5409f878b116602b4005854d0662206c0b4849102722c2c3ed839b02620a3498a4007804a024c0028037029201fca6e803308de001a01bc025006e011c002804908de53340774049800a1db40ec8112808f5374023804908de53340e340498eda076408b404789f212a42eb804708d611bc0768209224a22c4881938303b218ac10340478eda09dc31586fd008e076407d40478a0e13e42eb81d90556034409185ed00560a5c62b4037812600140fe8025012600dc25d81f90086011c0cb813b0075011e3b681df035a19943b681df0dfa09dc2b38165050a017402680cb057644041d5831a806f024c0128161006e010e237803b8c5603aa01bc5d705da48fc3c588b103ae235c21486ff04821d940bd4025835e01ec9e0800d29ba060427d800502b612bc2eb862b00a21324336802503b2049a006c0930025002631580e2800f18ac07240058012001c01b800500860852002c007007600f40028009041d0016358800705a600ec006856d006e00240af8137000a06f427d8293008e141c1588c36808f04dc0de80db253e0622021c095026d003601d800d006e002421781bd0dd2062407c940501b5003600680378132011c0218007012600dc0cf910d0431011e04c804909f212a42eb8007008e010c014803a809705740ff80f4808f133c07a866f0049010e04c8007036600ec021856d00e6438410c4043808600ec00380490112141c2558667099e1ac40cf815d0bae00940a680f502d20b4c0028b58808700ec46a803b008601242558667000e462c09484cf033a067c2eb84f9004a03d496f856703460684023807901b9011e059816300a6045402387d906e247a40f781c0808701242558667000e002426788d50086012c0e1819f01ea13e4012404b91aa01242558667000e133c21c813f033e13e49694049800e083201dc007001206aa006c007001204da003c00d0126001a010c08d2781001e0068073000e00240c4819528560bfa006c00d004200ec024804b29ba0024076846b0eda48a409e933d0bae12a427c82a703b2048c08b810712320bb48be87950cce0b1c459878b00160cc440d80fd051610a43db404ba9ba018a024c03b001a008410a94dd001203b4235909f006705d48aa8032807700343588153001a00eca1580ea807700ec2678037001207842eb802109f212a40fc8667004a077c2b6800d08de04ec0cb856700b900ee0068021006e00240f081f702c206ec015c14d020e00e42eb84a909f211bc078802a801b00eca6e800c80770034010803b00c6175c25484f9099e09dc99e94cd0092012c333802503b2036407e404b8372492c0424049a67a033c0e4803900920764087403b801a012c010400d804210e42678007006e032c2eb84f9095200ec006807903f21c0c156866f058e00940ef804d032e062c16884e711ce03ac3c5851100bd013606581eb0076013414280eb073600ac436828a801b09dc065803b006e12a427c856d000e175c10081fb0012133c0b08507020e053404181f90e060214235846f01d6015415682c7001a065c26884650c36025c0f5866f029a00ec254845305d22c7445988b10aa61544199890b103617d488188e50d9a0a2c08d89410399025e2ff91e70cc61a9c2f6919f163502160a68107007612a427c85d7089a047417687951162154c46b81a70481020e27c807984364492031d33d0012057c0de80390092055a025d33d042a08640ba819901aa085c019c1d901fd00960a1818729924e0a010c02129ba004a010c021004a15b400484cf0026062447a80ed267a127c23593c10cce11d4028843b0276063416381d927aa049c2f692c90065009601b909f00f500860108009099e004c0c0818901be4cf427d814d2782199c25781d9024e061c0ea8a631075008610c807a8013000c00481b10d620adc0a98006801304ac04280090362001c358800301564f540eb400981ae06bc0d893c1002600940c6800704d2002403d82a5064a00840c040098362001c13480412782199c00984b302fa00940c684cf0d62012c0c0821d04f60a949d082bb0012049c968920315b6437c323825c8013063c42791830012212a025c17d024a012c04b9463024e171c028846b01d100960d8812b0049018606982ea805712a4015401f898a0182008c011003d00960128095004a001c35880d700c602ac020800302fa05ac00186b102a64f04a158051030200c427d8151058e0a649e6882b1046209c40d882f237a4abc9af808300f1018e35880630157000c02b942b02a602360ca81c680c709c4358800300f650ac0a982350bbe03dc9e081810cce0b1c96d8299096600c4093832d00c62174411878b025e0a9421381f0804b021401240498cce13e42548439099e) (ReplayFast.packedGroup 5 0x60c00482ad0e0609dc00d846b00d60c7418b812125d500560c180150011005e04d81830012004400d401580ae004ea54806c80234bd4a3d400980ce00bc05180b1030613e400880b50a0e004c08c8003014e0534014806d0426029414980088027003400180a68023028c0c184f900ce00bc058842f00da084ca0280a4801b053439492851315001e3038076800b00140478006800b00140018006800b00149918006800b00340038005040a056c04081fc801b003c00380032646001c001800d000e0044009817d022200fc16d80d704ee1bf431291eb003a08f4901401380ae4bd40104011800e18ac01080570302014402781b701be0a8421d94cb0cda004403d8151265a02a48c2818d04ce049a008c00703d618ac028804f099205f413b86fd23d60b6c06b842702f2474c15d82cb21b6437c2be400d800e004c05c820303f2000c021800d097601fc008816104ee1bf4312893d23a60aec9f880bf0195004600380030026010c2558439040602e401c8919115622dc13b862b0dfa03ac8f584c9009e0b4422d859d032e144430d84d50cda4adc182854d03be066c0d685c515861b5400a801d004e02dc115400d800e000c0fc82030172004c0068235032e4bd413b86fd01d618948f5837f003a47a405e80ca801b001c0018013008607e425584390172058448c88ab105e22dc13b862b0dfa03ac8f584c9009e520422d81970a22177c26a91e3265e06140ef935f026a0aec06581b523a5001e003800503ea001c00b812d031213e400781bd001a12bc31582ff0992013c23780190022036a00cc439041604d40ab81368023001c00b812d0c560bfc027818908de003c0de84af0cda007c0c8800d03a637240088137057e0064a02815e8033001c00b812d009e11bc00781bd095e007c0c884d509920c141e8833b1156159c41788b701224cc408f8132802309c426a86fd11ea0a9c18e8317090a121c00882cb244a05541c787cf28de09340794017800a001c0fa801711aa005c0378019037e001c0c481bd02be12ac27e933b0046082c02c4019801e001c0c48017000e06f40c884ab0c560bfc2448176802f001400381f5001b001c0f081890c560bfc0ca81aa800f001c006933d0032026400b400d801a006600780078132001a004c16905622d12003c009000e005e00281a4800f005c0038009035e00dc0d44017a30e0026003933b00120036049800503f90026003933b000e024c00681f90172002406b84390086009413b862b01d61324027803b0032077c09a80cb0bfa05fc00b833f054a135c28181c522860434043401989aa157405c816714ba4a6c0d08a5d0166)) (q (ReplayFast.packedGroup 4 0x1a40028015016a001c04d800d014a19b400889030b8612cc34a8017000a028c00980070136005405a84b3251e209c8de878b0dca00c440d800d014a19b4008804104d2079c04f82a503a210a415d92af050e002c0f481ed07361ddc11083d7066205b406280cd0232040c0828739073a0d4c9f94017800a0034052866d000e026c00a80b50022240c00286e5001a029413481d10576004c003809b002a02d4259928f104e46f4018881b255e002c3ad4015800a206c2e1800d014a19b41348007013612cc14c82a527de0c9c2ff81e90d224abc37282bb03a201a2008c005000e026c00981cf0142052c0a0814f016a04640518563054a016a006c005000e026c0c18013001a02d40a584fd20dd003600280070136060c008808a800f001400680a5267a01b401e80130556537496181d9016a060c051800702310036002803d04d2427c91482a70306028c09e800d08d637cc876806b0bfe088408094dd06622c7405a400d800a48a409e909f0146060c153801329ba05a405a800d023248fc01c8077116217fc1114013800a029c00980052646026c02b8182801b001405a84ff0305002600a80090146060ca6e80b526460764053800d0231005604d80090146060c27c8017016a054400a806d003641bca3d83d30149005600b809b002a) (q (ReplayFast.packedGroup 3 0x6ac002800727fe028a003c005000e07dc000856d0012000c053862b013a060c01594050169001e002856d0012003c0368001005e02940c184af07150006002800100da003c003809b0026060c00580a5003609dc235800928f601540068e29016900360a584fd23c217fc14a933880170014000806d001e1be40044001800a001c04d84b3001a029400880011056005c03e803503050006002800d014a00441348007013612cc0098015016a005c947800b104e17fc8de8019003a49c4198810700010076002800d014a001c04d81830a6e022a00cc005002e002c003809b00ca060a00bc005000e0a6404d400b800a) (ReplayFast.packedGroup 0 0x10006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34283 : (runProg 6 (evenMask 217) (s34283,get4 s34283 0) p34283).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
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
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3951 := (m.poolC true [49] [4, 32] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4279 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4387 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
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
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [24, 58] 1 0 (by decide))
  have Z5923 := (m.poolC false [39] [24, 58] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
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
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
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
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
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
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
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
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h8 h21 h30 h44 h64 h68 h71 h85 h94 h98 h104 h108 h116
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s34283 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3307,(R Z7426 u104 104),(R u1 Z5 1)⟩,⟨Z898,Z4332,Z898,Z898⟩,⟨(R u91 Z1597 91),Z5363,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2548,(R (R Z6538 u98 98) u104 104),Z2548,Z2548⟩⟩,⟨⟨(R Z295 u72 72),Z3564,(R Z7677 u64 64),(R Z295 u72 72)⟩,⟨(R u21 Z1057 21),Z4532,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u101 Z1889 101),Z5508,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2758,Z6940,Z2758,Z2758⟩⟩,⟨⟨Z565,Z3813,Z565,Z565⟩,⟨Z1228,Z4720,Z1228,Z1228⟩,⟨Z2150,Z5805,Z2150,Z2150⟩,⟨(R u116 Z2896 116),(R (R Z7060 u71 71) u104 104),(R u116 Z2896 116),(R u116 Z2896 116)⟩⟩,⟨⟨(R u94 Z717 94),Z4154,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u27 Z1403 27),Z5162,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2352,(R (R Z6137 u71 71) u104 104),Z2352,Z2352⟩,⟨(R u121 Z3137 121),Z7186,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3341,(R Z7465 u104 104),(R u65 Z27 65)⟩,⟨Z930,Z4372,Z930,Z930⟩,⟨Z1642,Z5390,Z1642,Z1642⟩,⟨(R Z2616 u52 52),(R Z6624 u104 104),(R Z2616 u52 52),(R Z2616 u52 52)⟩⟩,⟨⟨(R u8 Z368 8),Z3616,(R (R Z7767 u64 64) u98 98),(R u8 Z368 8)⟩,⟨Z1114,Z4586,Z1114,Z1114⟩,⟨(R u37 Z1906 37),Z5579,(R u37 Z1906 37),(R u37 Z1906 37)⟩,⟨Z2792,(R Z6974 u104 104),Z2792,Z2792⟩⟩,⟨⟨Z622,Z3858,Z622,Z622⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5069,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2220 u108 108),Z5872,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2940 121),(R (R Z7085 u71 71) u98 98),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z763,Z4198,Z763,Z763⟩,⟨(R u94 Z1476 94),Z5189,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2388,Z6186,Z2388,Z2388⟩,⟨Z3192,Z7236,Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3420,(R (R Z7523 u98 98) u104 104),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u91 Z977 91),Z4416,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5445,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u116 Z2681 116),(R Z6892 u71 71),(R u116 Z2681 116),(R u116 Z2681 116)⟩⟩,⟨⟨Z475,Z3663,(R (R Z7816 u64 64) u104 104),Z475⟩,⟨(R u21 Z1152 21),Z4624,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u37 Z1961 37),Z5703,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2823,Z7007,Z2823,Z2823⟩⟩,⟨⟨Z673,Z3882,Z673,Z673⟩,⟨(R u94 Z1351 94),Z5090,(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨(R u44 Z2240 44),(R Z6064 u98 98),(R u44 Z2240 44),(R u44 Z2240 44)⟩,⟨(R u121 Z2973 121),(R (R Z7128 u71 71) u98 98),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u8 Z791 8),Z4244,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨(R u94 Z1539 94),Z5281,(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨Z2432,(R Z6310 u98 98),Z2432,Z2432⟩,⟨(R Z3233 u64 64),(R Z7299 u104 104),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z187 68),Z3496,(R Z7650 u98 98),(R u68 Z187 68)⟩,⟨(R u68 Z1021 68),Z4480,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨Z1811,Z5479,Z1811,Z1811⟩,⟨(R u116 Z2698 116),Z6915,(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨Z509,Z3746,Z509,Z509⟩,⟨Z1205,Z4674,Z1205,Z1205⟩,⟨(R u8 Z2030 8),Z5773,(R u8 Z2030 8),(R u8 Z2030 8)⟩,⟨Z2857,(R Z7037 u71 71),Z2857,Z2857⟩⟩,⟨⟨Z701,Z4104,Z701,Z701⟩,⟨(R u91 Z1384 91),Z5128,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u101 Z2310 101),(R Z6098 u64 64),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7150 u71 71) u104 104),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z826,Z4284,Z826,Z826⟩,⟨(R u27 Z1558 27),Z5331,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2471,(R Z6370 u104 104),Z2471,Z2471⟩,⟨Z3291,(R Z7356 u98 98),Z3291,Z3291⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3311,Z7432,(R u1 Z11 1)⟩,⟨Z906,Z4344,Z906,Z906⟩,⟨Z1623,Z5371,Z1623,Z1623⟩,⟨(R Z2562 u52 52),(R Z6562 u98 98),(R Z2562 u52 52),(R Z2562 u52 52)⟩⟩,⟨⟨(R u8 Z305 8),Z3570,Z7685,(R u8 Z305 8)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z4548,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u101 Z1893 101),Z5530,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2766,(R Z6945 u64 64),Z2766,Z2766⟩⟩,⟨⟨(R Z586 u4 4),Z3823,(R Z586 u4 4),(R Z586 u4 4)⟩,⟨Z1234,Z4732,Z1234,Z1234⟩,⟨(R Z2166 u108 108),Z5812,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R Z2909 u104 104),(R (R Z7067 u64 64) u71 71),(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨Z728,Z4164,Z728,Z728⟩,⟨(R u91 Z1423 91),Z5170,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2356,(R Z6146 u71 71),Z2356,Z2356⟩,⟨Z3155,Z7193,Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3376,Z7476,(R u65 Z32 65)⟩,⟨Z934,Z4388,Z934,Z934⟩,⟨(R u94 Z1647 94),Z5404,(R u94 Z1647 94),(R u94 Z1647 94)⟩,⟨(R u116 Z2624 116),Z6665,(R u116 Z2624 116),(R u116 Z2624 116)⟩⟩,⟨⟨(R u8 (R Z378 u4 4) 8),Z3620,(R Z7774 u104 104),(R u8 (R Z378 u4 4) 8)⟩,⟨Z1134,Z4594,Z1134,Z1134⟩,⟨(R u37 Z1910 37),Z5616,(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨Z2802,Z6980,Z2802,Z2802⟩⟩,⟨⟨Z637,Z3862,Z637,Z637⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5075,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u44 Z2225 44),(R Z6032 u71 71),(R u44 Z2225 44),(R u44 Z2225 44)⟩,⟨(R u121 Z2944 121),(R Z7090 u71 71),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z773,Z4210,Z773,Z773⟩,⟨(R u94 Z1527 94),Z5193,(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨Z2403,Z6226,Z2403,Z2403⟩,⟨Z3196,(R (R Z7256 u64 64) u98 98),Z3196,Z3196⟩⟩⟩,⟨⟨⟨Z88,Z3441,(R Z7540 u104 104),Z88⟩,⟨Z985,Z4432,Z985,Z985⟩,⟨Z1728,Z5453,Z1728,Z1728⟩,⟨(R u116 Z2686 116),(R Z6898 u71 71),(R u116 Z2686 116),(R u116 Z2686 116)⟩⟩,⟨⟨Z482,Z3670,Z482,Z482⟩,⟨Z1173,Z4636,Z1173,Z1173⟩,⟨(R u37 Z1971 37),Z5719,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2829,(R Z7013 u104 104),Z2829,Z2829⟩⟩,⟨⟨Z680,Z3951,Z680,Z680⟩,⟨(R u27 Z1364 27),Z5095,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u44 Z2247 44),(R Z6070 u104 104),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u121 Z2977 121),(R (R Z7134 u71 71) u98 98),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z796,Z4254,Z796,Z796⟩,⟨(R u94 Z1543 94),Z5305,(R u94 Z1543 94),(R u94 Z1543 94)⟩,⟨(R u44 Z2436 44),(R Z6318 u104 104),(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3239,(R Z7306 u64 64),Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u68 Z191 68),Z3512,Z7655,(R u68 Z191 68)⟩,⟨(R u68 Z1027 68),Z4492,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨Z1817,Z5486,Z1817,Z1817⟩,⟨(R u37 Z2706 37),Z6920,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R u27 Z522 27),Z3754,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u8 Z1209 8),Z4682,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u57 Z2067 57),Z5785,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2863,(R (R Z7043 u71 71) u98 98),Z2863,Z2863⟩⟩,⟨⟨(R u94 Z705 94),Z4116,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u91 Z1389 91),Z5136,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u101 Z2320 101),(R Z6112 u71 71),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u116 Z3089 116),(R (R Z7162 u64 64) u71 71),(R u116 Z3089 116),(R u116 Z3089 116)⟩⟩,⟨⟨Z830,Z4296,Z830,Z830⟩,⟨(R u27 Z1565 27),Z5340,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2484 u108 108),Z6458,(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨Z3295,(R Z7372 u104 104),Z3295,Z3295⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3315,(R Z7447 u98 98),(R u65 Z19 65)⟩,⟨Z918,Z4354,Z918,Z918⟩,⟨(R (R Z1630 u30 30) u64 64),Z5382,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u116 Z2571 116),Z6594,(R u116 Z2571 116),(R u116 Z2571 116)⟩⟩,⟨⟨(R Z326 u5 5),Z3589,(R (R Z7742 u98 98) u104 104),(R Z326 u5 5)⟩,⟨(R u21 Z1098 21),Z4564,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u101 Z1897 101),Z5552,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2776,(R Z6951 u104 104),Z2776,Z2776⟩⟩,⟨⟨(R u68 Z602 68),Z3829,(R u68 Z602 68),(R u68 Z602 68)⟩,⟨Z1245,Z4923,Z1245,Z1245⟩,⟨Z2170,Z5816,Z2170,Z2170⟩,⟨(R u121 Z2930 121),(R Z7073 u71 71),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z745,Z4176,Z745,Z745⟩,⟨(R u91 Z1427 91),Z5176,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2371,(R Z6161 u71 71),Z2371,Z2371⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7201 u64 64),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3384,(R Z7502 u98 98),(R u1 Z40 1)⟩,⟨(R u27 Z945 27),Z4398,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1651,Z5416,Z1651,Z1651⟩,⟨Z2646,Z6682,Z2646,Z2646⟩⟩,⟨⟨(R u65 Z434 65),Z3637,(R Z7803 u104 104),(R u65 Z434 65)⟩,⟨(R u94 Z1138 94),Z4602,(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨(R u37 Z1914 37),Z5671,(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨Z2806,(R Z6995 u98 98),Z2806,Z2806⟩⟩,⟨⟨Z647,Z3873,Z647,Z647⟩,⟨Z1307,Z5080,Z1307,Z1307⟩,⟨(R u44 Z2230 44),Z6040,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u57 Z2948 57),(R (R Z7108 u71 71) u98 98),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z777,Z4224,Z777,Z777⟩,⟨(R u94 Z1531 94),Z5215,(R u94 Z1531 94),(R u94 Z1531 94)⟩,⟨Z2415,Z6248,Z2415,Z2415⟩,⟨(R u94 Z3200 94),(R Z7270 u104 104),(R u94 Z3200 94),(R u94 Z3200 94)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3447,(R (R Z7545 u64 64) u104 104),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1011 u52 52),Z4448,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1736,Z5470,Z1736,Z1736⟩,⟨(R u116 Z2690 116),Z6902,(R u116 Z2690 116),(R u116 Z2690 116)⟩⟩,⟨⟨Z488,Z3692,Z488,Z488⟩,⟨(R Z1196 u85 85),Z4650,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u101 Z1995 101),Z5754,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2841,Z7024,Z2841,Z2841⟩⟩,⟨⟨Z689,Z4068,Z689,Z689⟩,⟨(R u27 Z1374 27),Z5099,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u37 Z2281 37),Z6080,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z2981 121),(R Z7139 u71 71),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z807,Z4263,Z807,Z807⟩,⟨(R u94 Z1547 94),Z5315,(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨(R u44 Z2442 44),Z6332,(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3246,Z7334,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3521,(R Z7661 u104 104),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u116 (R u68 Z1031 68) 116),Z4506,(R u116 (R u68 Z1031 68) 116),(R u116 (R u68 Z1031 68) 116)⟩,⟨(R u44 Z1823 44),Z5495,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u101 Z2729 101),Z6929,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u91 Z546 91),Z3773,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1214,Z4690,Z1214,Z1214⟩,⟨(R u121 Z2100 121),Z5792,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R (R Z2884 u52 52) u64 64),(R Z7048 u71 71),(R (R Z2884 u52 52) u64 64),(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨(R u94 Z709 94),Z4132,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R u91 Z1393 91),Z5148,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2339,(R Z6122 u71 71),Z2339,Z2339⟩,⟨(R u57 Z3106 57),(R Z7170 u71 71),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u65 Z866 65),Z4304,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1580 91),Z5350,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u57 Z2490 57),Z6472,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3299,Z7383,Z3299,Z3299⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3325,Z7455,(R u65 Z23 65)⟩,⟨Z923,Z4362,Z923,Z923⟩,⟨(R u94 Z1635 94),Z5386,(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨(R Z2592 u98 98),(R Z6618 u104 104),(R Z2592 u98 98),(R Z2592 u98 98)⟩⟩,⟨⟨(R u8 Z361 8),Z3596,(R (R (R Z7747 u64 64) u98 98) u104 104),(R u8 Z361 8)⟩,⟨(R u21 Z1105 21),Z4574,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u101 Z1902 101),Z5557,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2781,Z6957,Z2781,Z2781⟩⟩,⟨⟨(R Z614 u108 108),Z3837,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R Z1251 u72 72),Z5020,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2207,Z5850,Z2207,Z2207⟩,⟨(R u121 Z2935 121),(R Z7079 u71 71),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z753,Z4184,Z753,Z753⟩,⟨Z1446,Z5184,Z1446,Z1446⟩,⟨Z2379,Z6174,Z2379,Z2379⟩,⟨(R (R Z3184 u30 30) u64 64),Z7229,(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3395,Z7507,(R u1 Z44 1)⟩,⟨(R u91 Z967 91),Z4407,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5424,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u116 Z2677 116),(R Z6886 u71 71),(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨Z455,Z3644,(R Z7809 u104 104),Z455⟩,⟨(R Z1144 u85 85),Z4612,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u101 Z1941 101),Z5677,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2813,(R (R Z7000 u64 64) u98 98),Z2813,Z2813⟩⟩,⟨⟨Z669,Z3877,Z669,Z669⟩,⟨(R u94 Z1344 94),Z5085,(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨(R u44 Z2235 44),Z6048,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u57 Z2952 57),(R Z7113 u71 71),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u8 Z785 8),Z4236,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨(R u94 Z1535 94),Z5221,(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨Z2427,Z6294,Z2427,Z2427⟩,⟨(R u94 Z3204 94),Z7293,(R u94 Z3204 94),(R u94 Z3204 94)⟩⟩⟩,⟨⟨⟨(R u68 Z175 68),Z3460,(R (R Z7644 u98 98) u104 104),(R u68 Z175 68)⟩,⟨(R (R Z1015 u4 4) u52 52),Z4464,(R (R Z1015 u4 4) u52 52),(R (R Z1015 u4 4) u52 52)⟩,⟨Z1786,Z5475,Z1786,Z1786⟩,⟨(R u116 Z2694 116),Z6908,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨Z501,Z3729,Z501,Z501⟩,⟨(R (R Z1200 u71 71) u85 85),Z4664,(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,⟨(R u8 Z2021 8),Z5760,(R u8 Z2021 8),(R u8 Z2021 8)⟩,⟨Z2853,(R Z7030 u64 64),Z2853,Z2853⟩⟩,⟨⟨(R Z697 u30 30),Z4090,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R u91 Z1380 91),Z5106,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u37 Z2290 37),Z6092,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7144 u64 64) u71 71),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z816,Z4272,Z816,Z816⟩,⟨(R u94 Z1551 94),Z5324,(R u94 Z1551 94),(R u94 Z1551 94)⟩,⟨Z2450,(R Z6348 u64 64),Z2450,Z2450⟩,⟨Z3259,Z7340,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u8 Z261 8),Z3536,(R (R Z7666 u64 64) u104 104),(R u8 Z261 8)⟩,⟨(R u116 (R u68 Z1035 68) 116),Z4520,(R u116 (R u68 Z1035 68) 116),(R u116 (R u68 Z1035 68) 116)⟩,⟨(R u37 Z1876 37),Z5503,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨(R u101 Z2740 101),Z6934,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u91 Z555 91),Z3786,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1219,Z4704,Z1219,Z1219⟩,⟨(R u44 Z2128 44),Z5798,(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨Z2889,(R Z7054 u71 71),Z2889,Z2889⟩⟩,⟨⟨(R u94 Z713 94),Z4147,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u27 Z1398 27),Z5156,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2345,(R (R Z6131 u71 71) u98 98),Z2345,Z2345⟩,⟨(R u57 Z3118 57),Z7176,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z885,Z4316,Z885,Z885⟩,⟨(R u91 Z1590 91),Z5356,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u121 Z2523 121),Z6485,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3303,Z7405,Z3303,Z3303⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3308,Z7428,(R u1 Z6 1)⟩,⟨Z901,Z4334,Z901,Z901⟩,⟨(R u91 Z1598 91),Z5364,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2558,(R (R Z6540 u98 98) u104 104),Z2558,Z2558⟩⟩,⟨⟨(R Z296 u72 72),Z3566,Z7679,(R Z296 u72 72)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z4536,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u101 Z1890 101),Z5512,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2760,Z6941,Z2760,Z2760⟩⟩,⟨⟨Z566,Z3816,Z566,Z566⟩,⟨Z1229,Z4724,Z1229,Z1229⟩,⟨Z2162,Z5808,Z2162,Z2162⟩,⟨(R u116 Z2898 116),(R Z7062 u71 71),(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨Z719,Z4156,Z719,Z719⟩,⟨(R u27 Z1404 27),Z5163,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2353,(R (R Z6138 u71 71) u104 104),Z2353,Z2353⟩,⟨(R u121 Z3138 121),Z7188,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3372,(R Z7466 u104 104),(R u65 Z28 65)⟩,⟨Z931,Z4380,Z931,Z931⟩,⟨(R u94 Z1643 94),Z5394,(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨(R Z2618 u52 52),(R (R Z6626 u64 64) u104 104),(R Z2618 u52 52),(R Z2618 u52 52)⟩⟩,⟨⟨(R u8 Z369 8),Z3617,(R Z7770 u104 104),(R u8 Z369 8)⟩,⟨(R Z1121 u30 30),Z4587,(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨(R u37 Z1907 37),Z5582,(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨Z2794,Z6976,Z2794,Z2794⟩⟩,⟨⟨Z628,Z3859,Z628,Z628⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5072,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2221 u108 108),Z5907,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2941 121),(R Z7086 u71 71),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z766,Z4200,Z766,Z766⟩,⟨(R u94 Z1477 94),Z5190,(R u94 Z1477 94),(R u94 Z1477 94)⟩,⟨Z2389,Z6188,Z2389,Z2389⟩,⟨(R u94 Z3193 94),(R Z7237 u64 64),(R u94 Z3193 94),(R u94 Z3193 94)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3432,(R Z7528 u98 98),(R u65 Z66 65)⟩,⟨(R u91 Z979 91),Z4420,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5446,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u116 Z2682 116),(R (R Z6893 u71 71) u104 104),(R u116 Z2682 116),(R u116 Z2682 116)⟩⟩,⟨⟨Z478,Z3665,(R (R Z7817 u64 64) u104 104),Z478⟩,⟨Z1158,Z4626,Z1158,Z1158⟩,⟨(R u37 Z1962 37),Z5705,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2824,(R Z7008 u64 64),Z2824,Z2824⟩⟩,⟨⟨Z675,Z3883,Z675,Z675⟩,⟨(R u94 Z1352 94),Z5092,(R u94 Z1352 94),(R u94 Z1352 94)⟩,⟨(R u44 Z2241 44),Z6066,(R u44 Z2241 44),(R u44 Z2241 44)⟩,⟨(R u121 Z2974 121),(R (R (R Z7129 u71 71) u98 98) u104 104),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u8 Z792 8),Z4246,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨(R u94 Z1540 94),Z5283,(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨Z2433,(R Z6312 u98 98),Z2433,Z2433⟩,⟨(R Z3234 u64 64),Z7301,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R (R u68 Z188 68) u72 72),Z3508,(R (R Z7651 u64 64) u98 98),(R (R u68 Z188 68) u72 72)⟩,⟨(R u116 Z1022 116),Z4486,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1813,Z5480,Z1813,Z1813⟩,⟨(R u116 Z2699 116),(R Z6916 u64 64),(R u116 Z2699 116),(R u116 Z2699 116)⟩⟩,⟨⟨Z510,Z3749,Z510,Z510⟩,⟨Z1206,Z4676,Z1206,Z1206⟩,⟨(R u8 Z2031 8),Z5778,(R u8 Z2031 8),(R u8 Z2031 8)⟩,⟨Z2858,(R Z7038 u71 71),Z2858,Z2858⟩⟩,⟨⟨Z702,Z4108,Z702,Z702⟩,⟨(R u91 Z1385 91),Z5129,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u101 Z2311 101),(R Z6100 u64 64),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R (R Z7151 u64 64) u71 71) u104 104),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R Z827 u72 72),Z4288,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u27 Z1559 27),Z5333,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2477,(R Z6372 u104 104),Z2477,Z2477⟩,⟨Z3292,(R (R Z7361 u64 64) u98 98),Z3292,Z3292⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3312,(R Z7433 u64 64),(R u1 Z15 1)⟩,⟨Z908,Z4346,Z908,Z908⟩,⟨(R Z1627 u30 30),Z5372,(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R Z2563 u52 52),(R Z6564 u98 98),(R Z2563 u52 52),(R Z2563 u52 52)⟩⟩,⟨⟨(R u8 Z306 8),Z3572,(R Z7686 u64 64),(R u8 Z306 8)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z4552,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u101 Z1894 101),Z5542,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2768,Z6947,Z2768,Z2768⟩⟩,⟨⟨Z592,Z3824,Z592,Z592⟩,⟨Z1236,Z4912,Z1236,Z1236⟩,⟨(R (R Z2167 u98 98) u108 108),Z5813,(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨(R u57 Z2915 57),(R Z7068 u71 71),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z733,Z4166,Z733,Z733⟩,⟨(R u91 Z1424 91),Z5171,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2367,(R Z6152 u71 71),Z2367,Z2367⟩,⟨Z3158,(R Z7194 u104 104),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3378,Z7477,(R u65 Z33 65)⟩,⟨Z935,Z4392,Z935,Z935⟩,⟨(R u94 Z1648 94),Z5410,(R u94 Z1648 94),(R u94 Z1648 94)⟩,⟨(R u116 Z2626 116),Z6666,(R u116 Z2626 116),(R u116 Z2626 116)⟩⟩,⟨⟨(R u8 (R Z379 u4 4) 8),Z3632,(R (R Z7775 u64 64) u104 104),(R u8 (R Z379 u4 4) 8)⟩,⟨(R u94 Z1135 94),Z4596,(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨(R u37 Z1911 37),Z5639,(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨Z2803,(R Z6981 u64 64),Z2803,Z2803⟩⟩,⟨⟨(R Z640 u5 5),Z3864,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5076,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u44 Z2226 44),Z6034,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z2945 121),(R Z7092 u71 71),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z774 u71 71),Z4212,(R Z774 u71 71),(R Z774 u71 71)⟩,⟨(R u94 Z1528 94),Z5194,(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨Z2404,Z6234,Z2404,Z2404⟩,⟨(R u94 Z3197 94),(R Z7257 u104 104),(R u94 Z3197 94),(R u94 Z3197 94)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3443,(R Z7541 u104 104),(R u1 Z99 1)⟩,⟨Z989,Z4436,Z989,Z989⟩,⟨Z1733,Z5464,Z1733,Z1733⟩,⟨(R u116 Z2687 116),(R Z6899 u71 71),(R u116 Z2687 116),(R u116 Z2687 116)⟩⟩,⟨⟨Z483,Z3689,Z483,Z483⟩,⟨Z1181,Z4640,Z1181,Z1181⟩,⟨(R u37 Z1972 37),Z5721,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2830,(R Z7014 u104 104),Z2830,Z2830⟩⟩,⟨⟨Z682,Z4052,Z682,Z682⟩,⟨(R u27 Z1365 27),Z5096,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u44 Z2249 44),(R Z6071 u104 104),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u121 Z2978 121),(R (R Z7135 u71 71) u98 98),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u8 Z797 8),Z4256,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨(R u94 Z1544 94),Z5308,(R u94 Z1544 94),(R u94 Z1544 94)⟩,⟨Z2437,(R Z6320 u104 104),Z2437,Z2437⟩,⟨Z3240,Z7308,Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R (R u68 Z192 68) u72 72),Z3515,Z7657,(R (R u68 Z192 68) u72 72)⟩,⟨(R u116 Z1028 116),Z4496,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1818,Z5487,Z1818,Z1818⟩,⟨(R u37 Z2708 37),(R Z6922 u98 98),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R u27 Z531 27),Z3756,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u8 Z1211 8),Z4684,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z2086,Z5787,Z2086,Z2086⟩,⟨Z2869,(R Z7044 u71 71),Z2869,Z2869⟩⟩,⟨⟨Z706,Z4126,Z706,Z706⟩,⟨(R u91 Z1390 91),Z5137,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2322 101),(R Z6114 u71 71),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u116 Z3096 116),(R Z7164 u71 71),(R u116 Z3096 116),(R u116 Z3096 116)⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4298,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u27 Z1566 27),Z5341,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R (R Z2486 u104 104) u108 108),(R Z6462 u104 104),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,⟨Z3296,(R Z7374 u104 104),Z3296,Z3296⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3316,(R Z7450 u98 98),(R u65 Z20 65)⟩,⟨Z920,Z4356,Z920,Z920⟩,⟨(R Z1631 u64 64),Z5383,(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨(R u116 Z2578 116),(R Z6606 u104 104),(R u116 Z2578 116),(R u116 Z2578 116)⟩⟩,⟨⟨(R u8 Z355 8),Z3591,(R (R Z7743 u98 98) u104 104),(R u8 Z355 8)⟩,⟨(R u21 Z1099 21),Z4566,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u101 Z1898 101),Z5553,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2777,Z6953,Z2777,Z2777⟩⟩,⟨⟨Z603,Z3830,Z603,Z603⟩,⟨(R Z1248 u72 72),Z4941,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u44 Z2172 44),Z5821,(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨(R u121 Z2931 121),(R (R Z7074 u71 71) u104 104),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z747,Z4178,Z747,Z747⟩,⟨(R u91 Z1428 91),Z5177,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2376,(R Z6162 u71 71),Z2376,Z2376⟩,⟨(R (R Z3181 u30 30) u64 64),Z7203,(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3385,Z7503,(R u1 Z41 1)⟩,⟨(R u27 Z954 27),Z4400,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1652,Z5417,Z1652,Z1652⟩,⟨(R u116 Z2674 116),Z6701,(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨(R u65 Z437 65),Z3639,(R Z7805 u104 104),(R u65 Z437 65)⟩,⟨(R u94 Z1139 94),Z4604,(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨(R u37 Z1915 37),Z5672,(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨Z2807,(R Z6996 u98 98),Z2807,Z2807⟩⟩,⟨⟨Z665,Z3874,Z665,Z665⟩,⟨Z1327,Z5081,Z1327,Z1327⟩,⟨(R u44 Z2231 44),Z6042,(R u44 Z2231 44),(R u44 Z2231 44)⟩,⟨(R u57 Z2949 57),(R Z7109 u71 71),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u8 Z779 8),Z4228,(R u8 Z779 8),(R u8 Z779 8)⟩,⟨(R u94 Z1532 94),Z5216,(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨Z2417,(R Z6262 u104 104),Z2417,Z2417⟩,⟨Z3201,(R (R Z7271 u64 64) u104 104),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3449,Z7554,(R u68 (R u65 Z117 65) 68)⟩,⟨(R (R Z1012 u4 4) u52 52),Z4452,(R (R Z1012 u4 4) u52 52),(R (R Z1012 u4 4) u52 52)⟩,⟨Z1737,Z5472,Z1737,Z1737⟩,⟨(R u116 Z2691 116),Z6903,(R u116 Z2691 116),(R u116 Z2691 116)⟩⟩,⟨⟨Z497,Z3703,Z497,Z497⟩,⟨(R (R Z1197 u71 71) u85 85),Z4652,(R (R Z1197 u71 71) u85 85),(R (R Z1197 u71 71) u85 85)⟩,⟨(R u101 Z1996 101),Z5757,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2845,Z7025,Z2845,Z2845⟩⟩,⟨⟨(R Z692 u30 30),Z4072,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R u27 Z1377 27),Z5100,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u37 Z2284 37),Z6082,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z2982 121),(R Z7140 u71 71),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z809,Z4264,Z809,Z809⟩,⟨(R u94 Z1548 94),Z5316,(R u94 Z1548 94),(R u94 Z1548 94)⟩,⟨Z2444,Z6338,Z2444,Z2444⟩,⟨Z3247,(R Z7335 u104 104),Z3247,Z3247⟩⟩⟩,⟨⟨⟨Z247,Z3524,(R Z7662 u104 104),Z247⟩,⟨(R u68 Z1032 68),Z4508,(R u68 Z1032 68),(R u68 Z1032 68)⟩,⟨(R u44 Z1829 44),Z5496,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u101 Z2732 101),Z6930,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u91 Z548 91),Z3778,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u8 Z1215 8),Z4692,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u121 Z2106 121),Z5793,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R (R Z2885 u52 52) u64 64),(R Z7050 u71 71),(R (R Z2885 u52 52) u64 64),(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨Z710,Z4136,Z710,Z710⟩,⟨(R u27 Z1395 27),Z5150,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2341,(R Z6124 u71 71),Z2341,Z2341⟩,⟨(R u57 Z3110 57),(R (R Z7171 u64 64) u71 71),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R u65 Z872 65),Z4308,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u91 Z1584 91),Z5351,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u57 Z2493 57),Z6476,(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3300,Z7399,Z3300,Z3300⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3326,Z7458,(R u65 Z24 65)⟩,⟨Z924,Z4364,Z924,Z924⟩,⟨(R u94 Z1636 94),Z5387,(R u94 Z1636 94),(R u94 Z1636 94)⟩,⟨Z2594,(R Z6620 u104 104),Z2594,Z2594⟩⟩,⟨⟨(R u8 Z362 8),Z3613,(R Z7756 u98 98),(R u8 Z362 8)⟩,⟨Z1107,Z4576,Z1107,Z1107⟩,⟨(R u101 Z1903 101),Z5570,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2788,(R Z6958 u64 64),Z2788,Z2788⟩⟩,⟨⟨Z618,Z3839,Z618,Z618⟩,⟨(R Z1252 u72 72),Z5022,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2214,Z5866,Z2214,Z2214⟩,⟨(R u121 Z2936 121),(R Z7080 u71 71),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z754,Z4188,Z754,Z754⟩,⟨Z1447,Z5185,Z1447,Z1447⟩,⟨Z2380,Z6176,Z2380,Z2380⟩,⟨Z3186,(R Z7230 u104 104),Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3412,Z7509,(R u1 Z45 1)⟩,⟨(R u91 Z970 91),Z4408,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5425,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u116 Z2678 116),(R Z6887 u71 71),(R u116 Z2678 116),(R u116 Z2678 116)⟩⟩,⟨⟨Z459,Z3645,(R Z7810 u104 104),Z459⟩,⟨Z1148,Z4614,Z1148,Z1148⟩,⟨(R (R Z1957 u98 98) u104 104),Z5678,(R (R Z1957 u98 98) u104 104),(R (R Z1957 u98 98) u104 104)⟩,⟨Z2815,(R Z7001 u104 104),Z2815,Z2815⟩⟩,⟨⟨Z670,Z3879,Z670,Z670⟩,⟨(R u94 Z1345 94),Z5086,(R u94 Z1345 94),(R u94 Z1345 94)⟩,⟨(R u44 Z2237 44),Z6054,(R u44 Z2237 44),(R u44 Z2237 44)⟩,⟨(R u57 Z2953 57),(R Z7115 u71 71),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u8 Z786 8),Z4238,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨(R u94 Z1536 94),Z5233,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨Z2429,Z6296,Z2429,Z2429⟩,⟨Z3205,Z7295,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u68 Z176 68),Z3465,(R Z7646 u98 98),(R u68 Z176 68)⟩,⟨Z1016,Z4468,Z1016,Z1016⟩,⟨Z1787,Z5476,Z1787,Z1787⟩,⟨(R u116 Z2695 116),(R Z6909 u104 104),(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨Z504,Z3742,Z504,Z504⟩,⟨Z1201,Z4666,Z1201,Z1201⟩,⟨(R u8 Z2026 8),Z5767,(R u8 Z2026 8),(R u8 Z2026 8)⟩,⟨Z2854,Z7034,Z2854,Z2854⟩⟩,⟨⟨Z698,Z4094,Z698,Z698⟩,⟨(R u91 Z1381 91),Z5111,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u37 Z2291 37),Z6093,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7146 u71 71) u104 104),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z822,Z4276,Z822,Z822⟩,⟨(R u94 Z1552 94),Z5325,(R u94 Z1552 94),(R u94 Z1552 94)⟩,⟨(R u44 Z2453 44),Z6353,(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3260,Z7341,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u8 Z263 8),Z3540,Z7673,(R u8 Z263 8)⟩,⟨(R u21 Z1044 21),Z4524,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u37 Z1880 37),Z5504,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R Z2748 u85 85),(R Z6936 u98 98),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R u91 Z557 91),Z3787,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u8 Z1220 8),Z4708,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u44 Z2130 44),Z5799,(R u44 Z2130 44),(R u44 Z2130 44)⟩,⟨(R u116 Z2890 116),(R Z7056 u71 71),(R u116 Z2890 116),(R u116 Z2890 116)⟩⟩,⟨⟨(R u94 Z714 94),Z4148,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u27 Z1399 27),Z5158,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2348,(R (R Z6132 u71 71) u98 98),Z2348,Z2348⟩,⟨(R u57 Z3124 57),(R Z7178 u98 98),(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨Z887,Z4318,Z887,Z887⟩,⟨(R u91 Z1591 91),Z5360,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u121 Z2529 121),Z6486,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3304,Z7408,Z3304,Z3304⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3309,Z7429,(R u1 Z9 1)⟩,⟨Z902,Z4336,Z902,Z902⟩,⟨Z1603,Z5366,Z1603,Z1603⟩,⟨Z2559,(R Z6558 u98 98),Z2559,Z2559⟩⟩,⟨⟨(R Z297 u72 72),Z3568,Z7680,(R Z297 u72 72)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z4540,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u101 Z1891 101),Z5515,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2762,Z6943,Z2762,Z2762⟩⟩,⟨⟨Z577,Z3817,Z577,Z577⟩,⟨Z1231,Z4728,Z1231,Z1231⟩,⟨(R (R Z2164 u98 98) u108 108),Z5809,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨Z2900,(R Z7063 u71 71),Z2900,Z2900⟩⟩,⟨⟨Z724,Z4160,Z724,Z724⟩,⟨(R u91 Z1421 91),Z5165,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2354,(R (R Z6139 u71 71) u104 104),Z2354,Z2354⟩,⟨(R u121 Z3143 121),Z7190,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3373,(R (R Z7467 u64 64) u104 104),(R u65 Z29 65)⟩,⟨Z932,Z4384,Z932,Z932⟩,⟨(R u94 Z1644 94),Z5400,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R u116 Z2621 116),(R (R Z6628 u64 64) u104 104),(R u116 Z2621 116),(R u116 Z2621 116)⟩⟩,⟨⟨(R u8 Z373 8),Z3618,(R Z7771 u104 104),(R u8 Z373 8)⟩,⟨(R u94 Z1132 94),Z4588,(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨(R u37 Z1908 37),Z5584,(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨Z2800,Z6977,Z2800,Z2800⟩⟩,⟨⟨Z630,Z3860,Z630,Z630⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5073,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2222,(R Z5923 u104 104),Z2222,Z2222⟩,⟨(R u121 Z2942 121),(R (R Z7087 u71 71) u104 104),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z771 u71 71),Z4202,(R Z771 u71 71),(R Z771 u71 71)⟩,⟨(R u94 Z1483 94),Z5191,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2392,(R Z6202 u104 104),Z2392,Z2392⟩,⟨(R u94 Z3194 94),(R (R Z7249 u98 98) u104 104),(R u94 Z3194 94),(R u94 Z3194 94)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3433,(R (R Z7530 u64 64) u98 98),(R u65 Z67 65)⟩,⟨(R u91 Z980 91),Z4424,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5451,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u116 Z2683 116),(R Z6895 u71 71),(R u116 Z2683 116),(R u116 Z2683 116)⟩⟩,⟨⟨Z480,Z3666,(R Z7836 u64 64),Z480⟩,⟨(R u21 Z1160 21),Z4628,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u37 Z1969 37),Z5707,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2826,(R Z7010 u104 104),Z2826,Z2826⟩⟩,⟨⟨Z676,Z3884,Z676,Z676⟩,⟨Z1357,Z5093,Z1357,Z1357⟩,⟨(R u44 Z2242 44),Z6068,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z2975 121),(R (R Z7131 u71 71) u98 98),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z793,Z4248,Z793,Z793⟩,⟨(R u94 Z1541 94),Z5286,(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨Z2434,Z6314,Z2434,Z2434⟩,⟨(R Z3236 u64 64),Z7304,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R (R u68 Z189 68) u72 72),Z3509,(R Z7652 u104 104),(R (R u68 Z189 68) u72 72)⟩,⟨(R u116 (R u68 Z1025 68) 116),Z4488,(R u116 (R u68 Z1025 68) 116),(R u116 (R u68 Z1025 68) 116)⟩,⟨Z1814,Z5481,Z1814,Z1814⟩,⟨Z2700,Z6917,Z2700,Z2700⟩⟩,⟨⟨Z512,Z3750,Z512,Z512⟩,⟨(R u8 Z1207 8),Z4678,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z2032,Z5782,Z2032,Z2032⟩,⟨Z2859,(R Z7039 u71 71),Z2859,Z2859⟩⟩,⟨⟨(R u94 Z703 94),Z4110,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u91 Z1387 91),Z5134,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u101 Z2316 101),(R Z6102 u71 71),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3052,(R Z7158 u71 71),Z3052,Z3052⟩⟩,⟨⟨(R Z828 u72 72),Z4290,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u27 Z1560 27),Z5334,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R (R Z2482 u104 104) u108 108),Z6393,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3293,(R Z7362 u104 104),Z3293,Z3293⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3313,(R Z7444 u98 98),(R u1 Z16 1)⟩,⟨Z910,Z4348,Z910,Z910⟩,⟨(R (R Z1628 u30 30) u64 64),Z5373,(R (R Z1628 u30 30) u64 64),(R (R Z1628 u30 30) u64 64)⟩,⟨(R Z2565 u52 52),(R Z6570 u104 104),(R Z2565 u52 52),(R Z2565 u52 52)⟩⟩,⟨⟨(R u8 Z308 8),Z3574,(R (R Z7733 u98 98) u104 104),(R u8 Z308 8)⟩,⟨Z1095,Z4556,Z1095,Z1095⟩,⟨(R u101 Z1895 101),Z5544,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2771,(R Z6949 u98 98),Z2771,Z2771⟩⟩,⟨⟨(R u68 Z593 68),Z3825,(R u68 Z593 68),(R u68 Z593 68)⟩,⟨Z1238,Z4917,Z1238,Z1238⟩,⟨(R Z2168 u98 98),Z5814,(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u57 Z2923 57),(R Z7070 u71 71),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z737,Z4168,Z737,Z737⟩,⟨(R u91 Z1425 91),Z5172,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2368,(R Z6158 u71 71),Z2368,Z2368⟩,⟨Z3166,Z7196,Z3166,Z3166⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3380,(R Z7478 u64 64),(R u65 Z34 65)⟩,⟨Z936,Z4394,Z936,Z936⟩,⟨Z1649,Z5413,Z1649,Z1649⟩,⟨(R u116 Z2627 116),Z6668,(R u116 Z2627 116),(R u116 Z2627 116)⟩⟩,⟨⟨Z406,Z3633,Z7789,Z406⟩,⟨(R u94 Z1136 94),Z4598,(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨(R u37 Z1912 37),Z5663,(R u37 Z1912 37),(R u37 Z1912 37)⟩,⟨Z2804,(R Z6992 u98 98),Z2804,Z2804⟩⟩,⟨⟨(R Z642 u5 5),Z3866,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5077,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u44 Z2228 44),Z6036,(R u44 Z2228 44),(R u44 Z2228 44)⟩,⟨Z2946,(R Z7093 u71 71),Z2946,Z2946⟩⟩,⟨⟨(R Z775 u71 71),Z4216,(R Z775 u71 71),(R Z775 u71 71)⟩,⟨(R u94 Z1529 94),Z5213,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨Z2406,Z6236,Z2406,Z2406⟩,⟨Z3198,(R Z7266 u104 104),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3445,(R Z7543 u104 104),(R u1 Z100 1)⟩,⟨Z1000,Z4444,Z1000,Z1000⟩,⟨Z1734,Z5466,Z1734,Z1734⟩,⟨(R u116 Z2688 116),(R (R Z6900 u64 64) u71 71),(R u116 Z2688 116),(R u116 Z2688 116)⟩⟩,⟨⟨Z484,Z3690,Z484,Z484⟩,⟨Z1183,Z4644,Z1183,Z1183⟩,⟨(R u37 Z1973 37),Z5734,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2832,(R (R Z7015 u64 64) u104 104),Z2832,Z2832⟩⟩,⟨⟨Z684,Z4056,Z684,Z684⟩,⟨(R u27 Z1371 27),Z5097,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2276,(R Z6072 u104 104),Z2276,Z2276⟩,⟨(R u121 Z2979 121),(R (R (R Z7136 u64 64) u71 71) u98 98),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z804,Z4258,Z804,Z804⟩,⟨(R u94 Z1545 94),Z5312,(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨Z2439,Z6326,Z2439,Z2439⟩,⟨Z3241,(R Z7312 u104 104),Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R (R u68 Z193 68) u72 72),Z3517,Z7658,(R (R u68 Z193 68) u72 72)⟩,⟨(R u68 Z1029 68),Z4500,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨Z1819,Z5492,Z1819,Z1819⟩,⟨(R u37 (R u21 Z2710 21) 37),(R Z6924 u104 104),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨(R u91 Z541 91),Z3757,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1212,Z4686,Z1212,Z1212⟩,⟨(R u121 Z2093 121),Z5788,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2875,(R (R Z7045 u71 71) u104 104),Z2875,Z2875⟩⟩,⟨⟨(R u94 Z707 94),Z4127,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u91 Z1391 91),Z5139,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2329,(R Z6116 u71 71),Z2329,Z2329⟩,⟨(R Z3101 u108 108),(R Z7165 u71 71),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4300,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u27 Z1571 27),Z5345,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R (R Z2487 u104 104) u108 108),(R Z6464 u104 104),(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,⟨Z3297,(R Z7375 u104 104),Z3297,Z3297⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3317,(R Z7451 u98 98),(R u65 Z21 65)⟩,⟨Z921,Z4358,Z921,Z921⟩,⟨(R (R Z1632 u30 30) u64 64),Z5384,(R (R Z1632 u30 30) u64 64),(R (R Z1632 u30 30) u64 64)⟩,⟨(R u116 Z2580 116),(R Z6610 u104 104),(R u116 Z2580 116),(R u116 Z2580 116)⟩⟩,⟨⟨(R u8 Z356 8),Z3593,(R (R Z7745 u98 98) u104 104),(R u8 Z356 8)⟩,⟨(R u21 Z1101 21),Z4568,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u101 Z1899 101),Z5555,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2778,Z6954,Z2778,Z2778⟩⟩,⟨⟨(R u68 Z605 68),Z3833,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨Z1249,Z4942,Z1249,Z1249⟩,⟨(R u44 Z2175 44),Z5837,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u121 Z2933 121),(R Z7076 u71 71),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z749,Z4180,Z749,Z749⟩,⟨(R u91 Z1429 91),Z5181,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2377,(R (R Z6166 u64 64) u71 71),Z2377,Z2377⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z7207 u104 104),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3392,(R Z7504 u104 104),(R u1 Z42 1)⟩,⟨(R u27 Z956 27),Z4404,(R u27 Z956 27),(R u27 Z956 27)⟩,⟨Z1657,Z5421,Z1657,Z1657⟩,⟨(R u116 Z2675 116),(R Z6884 u71 71),(R u116 Z2675 116),(R u116 Z2675 116)⟩⟩,⟨⟨(R u65 Z441 65),Z3641,(R Z7806 u104 104),(R u65 Z441 65)⟩,⟨Z1140,Z4607,Z1140,Z1140⟩,⟨(R u101 Z1939 101),Z5673,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2808,(R Z6998 u98 98),Z2808,Z2808⟩⟩,⟨⟨Z666,Z3875,Z666,Z666⟩,⟨(R Z1329 u30 30),Z5083,(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨(R u44 Z2233 44),Z6044,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u57 Z2950 57),(R (R Z7110 u71 71) u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z780,Z4230,Z780,Z780⟩,⟨(R u94 Z1533 94),Z5219,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨Z2418,(R Z6263 u104 104),Z2418,Z2418⟩,⟨(R u94 Z3202 94),Z7281,(R u94 Z3202 94),(R u94 Z3202 94)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3452,(R Z7560 u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨(R (R Z1013 u4 4) u52 52),Z4456,(R (R Z1013 u4 4) u52 52),(R (R Z1013 u4 4) u52 52)⟩,⟨Z1765,Z5473,Z1765,Z1765⟩,⟨(R u116 Z2692 116),Z6905,(R u116 Z2692 116),(R u116 Z2692 116)⟩⟩,⟨⟨Z498,Z3726,Z498,Z498⟩,⟨(R (R Z1198 u71 71) u85 85),Z4656,(R (R Z1198 u71 71) u85 85),(R (R Z1198 u71 71) u85 85)⟩,⟨(R u101 Z1998 101),Z5758,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2847,(R Z7026 u64 64),Z2847,Z2847⟩⟩,⟨⟨(R Z694 u30 30),Z4084,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u91 Z1378 91),Z5101,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u37 Z2285 37),Z6084,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7142 u71 71),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z810,Z4268,Z810,Z810⟩,⟨(R u94 Z1549 94),Z5318,(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R u44 Z2446 44),Z6341,(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3257,Z7337,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u8 Z258 8),Z3525,(R Z7664 u104 104),(R u8 Z258 8)⟩,⟨(R u116 Z1033 116),Z4512,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u116 (R u68 Z1854 68) 116),Z5500,(R u116 (R u68 Z1854 68) 116),(R u116 (R u68 Z1854 68) 116)⟩,⟨(R u101 Z2734 101),(R Z6931 u64 64),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u91 Z550 91),Z3780,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u8 Z1217 8),Z4696,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z2112,Z5795,Z2112,Z2112⟩,⟨(R u116 Z2886 116),(R (R Z7052 u64 64) u71 71),(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨(R u94 Z711 94),Z4140,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u27 Z1396 27),Z5153,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2342,(R (R Z6129 u71 71) u98 98),Z2342,Z2342⟩,⟨(R u57 Z3111 57),(R (R Z7172 u64 64) u71 71),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R Z878 u85 85),Z4312,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u91 Z1585 91),Z5352,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2511,Z6482,Z2511,Z2511⟩,⟨Z3301,(R Z7401 u98 98),Z3301,Z3301⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3327,(R Z7462 u104 104),(R u65 Z25 65)⟩,⟨Z927,Z4368,Z927,Z927⟩,⟨Z1640,Z5388,Z1640,Z1640⟩,⟨Z2606,(R Z6621 u104 104),Z2606,Z2606⟩⟩,⟨⟨(R u8 Z363 8),Z3614,(R (R Z7758 u64 64) u98 98),(R u8 Z363 8)⟩,⟨Z1108,Z4580,Z1108,Z1108⟩,⟨(R u101 Z1904 101),Z5572,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2790,(R Z6972 u98 98),Z2790,Z2790⟩⟩,⟨⟨Z619,Z3841,Z619,Z619⟩,⟨(R Z1253 u72 72),Z5065,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R Z2217 u108 108),Z5869,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2937 121),(R (R Z7081 u64 64) u71 71),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z757,Z4192,Z757,Z757⟩,⟨(R u21 Z1461 21),Z5187,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2381,Z6178,Z2381,Z2381⟩,⟨Z3187,Z7232,Z3187,Z3187⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3415,Z7510,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u91 Z971 91),Z4410,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5428,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u116 Z2679 116),(R Z6889 u71 71),(R u116 Z2679 116),(R u116 Z2679 116)⟩⟩,⟨⟨Z465,Z3647,(R (R Z7811 u64 64) u104 104),Z465⟩,⟨(R u21 Z1150 21),Z4616,(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R u37 Z1959 37),Z5691,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2817,Z7003,Z2817,Z2817⟩⟩,⟨⟨Z671,Z3880,Z671,Z671⟩,⟨Z1347,Z5087,Z1347,Z1347⟩,⟨(R u44 Z2238 44),Z6056,(R u44 Z2238 44),(R u44 Z2238 44)⟩,⟨(R u57 Z2954 57),(R Z7116 u71 71),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z787,Z4240,Z787,Z787⟩,⟨(R u94 Z1537 94),Z5276,(R u94 Z1537 94),(R u94 Z1537 94)⟩,⟨Z2430,Z6302,Z2430,Z2430⟩,⟨Z3211,(R Z7297 u98 98),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 Z181 68),Z3491,(R Z7647 u98 98),(R u68 Z181 68)⟩,⟨(R u68 Z1018 68),Z4470,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨Z1788,Z5477,Z1788,Z1788⟩,⟨(R u116 Z2696 116),Z6911,(R u116 Z2696 116),(R u116 Z2696 116)⟩⟩,⟨⟨Z506,Z3743,Z506,Z506⟩,⟨Z1202,Z4668,Z1202,Z1202⟩,⟨(R u8 Z2027 8),Z5770,(R u8 Z2027 8),(R u8 Z2027 8)⟩,⟨Z2855,(R Z7035 u64 64),Z2855,Z2855⟩⟩,⟨⟨Z699,Z4098,Z699,Z699⟩,⟨(R u91 Z1382 91),Z5112,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u101 Z2304 101),Z6094,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7147 u71 71) u104 104),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R Z824 u72 72),Z4279,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1553,Z5326,Z1553,Z1553⟩,⟨Z2464,Z6354,Z2464,Z2464⟩,⟨Z3262,(R Z7342 u64 64),Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3545,Z7675,(R Z272 u5 5)⟩,⟨(R u21 Z1047 21),Z4528,(R u21 Z1047 21),(R u21 Z1047 21)⟩,⟨(R u37 Z1885 37),Z5506,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2753,Z6937,Z2753,Z2753⟩⟩,⟨⟨(R u91 Z558 91),Z3810,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u8 Z1221 8),Z4712,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u44 Z2132 44),Z5800,(R u44 Z2132 44),(R u44 Z2132 44)⟩,⟨(R u116 Z2892 116),(R (R Z7058 u71 71) u98 98),(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨Z715,Z4150,Z715,Z715⟩,⟨(R u27 Z1400 27),Z5159,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2350,(R Z6134 u71 71),Z2350,Z2350⟩,⟨(R u121 Z3132 121),(R Z7180 u104 104),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z894,Z4320,Z894,Z894⟩,⟨(R u91 Z1592 91),Z5361,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2537,Z6488,Z2537,Z2537⟩,⟨Z3305,(R Z7424 u98 98),Z3305,Z3305⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3310,Z7431,(R u1 Z10 1)⟩,⟨Z904,Z4342,Z904,Z904⟩,⟨Z1606,Z5370,Z1606,Z1606⟩,⟨Z2560,(R Z6561 u98 98),Z2560,Z2560⟩⟩,⟨⟨Z298,Z3569,(R Z7681 u64 64),Z298⟩,⟨(R u21 (R Z1066 u5 5) 21),Z4544,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u101 Z1892 101),Z5526,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2764,Z6944,Z2764,Z2764⟩⟩,⟨⟨(R u44 Z578 44),Z3820,(R u44 Z578 44),(R u44 Z578 44)⟩,⟨Z1232,Z4730,Z1232,Z1232⟩,⟨(R (R Z2165 u98 98) u108 108),Z5811,(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨(R u116 Z2903 116),(R Z7065 u71 71),(R u116 Z2903 116),(R u116 Z2903 116)⟩⟩,⟨⟨Z726,Z4162,Z726,Z726⟩,⟨(R u91 Z1422 91),Z5168,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2355,(R (R Z6140 u71 71) u104 104),Z2355,Z2355⟩,⟨(R u121 Z3144 121),(R Z7192 u98 98),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3375,Z7474,(R u65 Z31 65)⟩,⟨Z933,Z4387,Z933,Z933⟩,⟨(R u94 Z1646 94),Z5401,(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨(R u116 Z2623 116),Z6664,(R u116 Z2623 116),(R u116 Z2623 116)⟩⟩,⟨⟨(R u8 (R Z374 u4 4) 8),Z3619,(R Z7773 u104 104),(R u8 (R Z374 u4 4) 8)⟩,⟨Z1133,Z4592,Z1133,Z1133⟩,⟨(R u37 Z1909 37),Z5586,(R u37 Z1909 37),(R u37 Z1909 37)⟩,⟨Z2801,Z6979,Z2801,Z2801⟩⟩,⟨⟨Z634,Z3861,Z634,Z634⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5074,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u44 Z2224 44),(R Z6030 u71 71),(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u121 Z2943 121),(R Z7089 u71 71),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z772 u71 71),Z4206,(R Z772 u71 71),(R Z772 u71 71)⟩,⟨(R Z1499 u85 85),Z5192,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2401,Z6225,Z2401,Z2401⟩,⟨Z3195,(R Z7251 u98 98),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3434,(R Z7531 u104 104),(R u65 Z69 65)⟩,⟨(R u91 Z982 91),Z4428,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1726,Z5452,Z1726,Z1726⟩,⟨(R u116 Z2685 116),(R Z6896 u71 71),(R u116 Z2685 116),(R u116 Z2685 116)⟩⟩,⟨⟨Z481,Z3668,Z481,Z481⟩,⟨(R u21 Z1164 21),Z4632,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u37 Z1970 37),Z5716,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2827,(R Z7011 u104 104),Z2827,Z2827⟩⟩,⟨⟨Z678,Z3886,Z678,Z678⟩,⟨(R u27 Z1363 27),Z5094,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u44 Z2245 44),(R Z6069 u104 104),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u121 Z2976 121),(R (R Z7132 u71 71) u98 98),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u8 Z794 8),Z4250,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R u94 Z1542 94),Z5296,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨Z2435,Z6316,Z2435,Z2435⟩,⟨Z3237,Z7305,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u72 72),Z3510,Z7654,(R (R u68 Z190 68) u72 72)⟩,⟨Z1026,Z4490,Z1026,Z1026⟩,⟨Z1815,Z5485,Z1815,Z1815⟩,⟨(R u37 Z2703 37),Z6918,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u27 Z518 27),Z3752,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1208,Z4680,Z1208,Z1208⟩,⟨Z2064,Z5784,Z2064,Z2064⟩,⟨Z2862,(R Z7041 u71 71),Z2862,Z2862⟩⟩,⟨⟨Z704,Z4112,Z704,Z704⟩,⟨(R u91 Z1388 91),Z5135,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z2317 101),(R Z6110 u71 71),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R (R Z3074 u52 52) u64 64),(R Z7160 u71 71),(R (R Z3074 u52 52) u64 64),(R (R Z3074 u52 52) u64 64)⟩⟩,⟨⟨(R Z829 u72 72),Z4292,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u27 Z1564 27),Z5338,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R (R Z2483 u104 104) u108 108),(R Z6454 u98 98),(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,⟨Z3294,(R Z7371 u104 104),Z3294,Z3294⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3314,(R (R Z7445 u98 98) u104 104),(R (R u1 Z18 1) u5 5)⟩,⟨Z911,Z4352,Z911,Z911⟩,⟨(R (R Z1629 u30 30) u64 64),Z5381,(R (R Z1629 u30 30) u64 64),(R (R Z1629 u30 30) u64 64)⟩,⟨(R u116 Z2568 116),(R Z6572 u104 104),(R u116 Z2568 116),(R u116 Z2568 116)⟩⟩,⟨⟨(R u8 Z309 8),Z3575,(R (R Z7740 u64 64) u98 98),(R u8 Z309 8)⟩,⟨(R u21 Z1096 21),Z4560,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u101 Z1896 101),Z5550,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2775,Z6950,Z2775,Z2775⟩⟩,⟨⟨(R u68 Z596 68),Z3828,(R u68 Z596 68),(R u68 Z596 68)⟩,⟨Z1240,Z4921,Z1240,Z1240⟩,⟨(R (R Z2169 u98 98) u108 108),Z5815,(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨(R u57 Z2929 57),(R (R Z7072 u71 71) u98 98),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z739,Z4172,Z739,Z739⟩,⟨(R u91 Z1426 91),Z5174,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2369,(R Z6160 u71 71),Z2369,Z2369⟩,⟨Z3175,Z7199,Z3175,Z3175⟩⟩⟩,⟨⟨⟨Z35,Z3382,Z7486,Z35⟩,⟨(R u27 Z941 27),Z4396,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1650,Z5415,Z1650,Z1650⟩,⟨(R u116 Z2630 116),Z6680,(R u116 Z2630 116),(R u116 Z2630 116)⟩⟩,⟨⟨(R u1 Z411 1),Z3635,Z7794,(R u1 Z411 1)⟩,⟨Z1137,Z4600,Z1137,Z1137⟩,⟨(R u37 Z1913 37),Z5670,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨Z2805,(R (R Z6993 u98 98) u104 104),Z2805,Z2805⟩⟩,⟨⟨(R Z643 u5 5),Z3868,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5079,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u44 Z2229 44),Z6038,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u57 Z2947 57),(R (R Z7094 u64 64) u71 71),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z776 u71 71),Z4220,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨(R u94 Z1530 94),Z5214,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨Z2414,Z6246,Z2414,Z2414⟩,⟨(R u94 Z3199 94),(R Z7269 u104 104),(R u94 Z3199 94),(R u94 Z3199 94)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3446,(R Z7544 u104 104),(R u1 Z101 1)⟩,⟨(R Z1010 u4 4),Z4446,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨Z1735,Z5467,Z1735,Z1735⟩,⟨(R u116 Z2689 116),Z6901,(R u116 Z2689 116),(R u116 Z2689 116)⟩⟩,⟨⟨Z485,Z3691,Z485,Z485⟩,⟨(R (R Z1195 u71 71) u85 85),Z4648,(R (R Z1195 u71 71) u85 85),(R (R Z1195 u71 71) u85 85)⟩,⟨(R u37 Z1974 37),Z5753,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2839,Z7022,Z2839,Z2839⟩⟩,⟨⟨Z686,Z4060,Z686,Z686⟩,⟨(R u27 Z1372 27),Z5098,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u37 Z2278 37),Z6078,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2980 121),(R (R Z7137 u71 71) u104 104),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z806,Z4260,Z806,Z806⟩,⟨(R u94 Z1546 94),Z5314,(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨(R u44 Z2440 44),Z6328,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3245,(R Z7333 u98 98),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3519,(R Z7659 u64 64),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u116 Z1030 116),Z4504,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u44 Z1820 44),Z5493,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z6926,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨(R u91 Z544 91),Z3763,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u8 Z1213 8),Z4688,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u121 Z2096 121),Z5789,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R (R Z2881 u52 52) u64 64),(R Z7047 u71 71),(R (R Z2881 u52 52) u64 64),(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨Z708,Z4128,Z708,Z708⟩,⟨(R u91 Z1392 91),Z5144,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2332,(R Z6121 u71 71),Z2332,Z2332⟩,⟨Z3105,(R (R Z7166 u64 64) u71 71),Z3105,Z3105⟩⟩,⟨⟨(R u65 Z859 65),Z4303,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u27 Z1572 27),Z5349,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2488,Z6470,Z2488,Z2488⟩,⟨Z3298,(R (R Z7376 u64 64) u104 104),Z3298,Z3298⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3321,(R Z7453 u104 104),(R u65 Z22 65)⟩,⟨Z922,Z4360,Z922,Z922⟩,⟨(R u94 Z1634 94),Z5385,(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨(R u116 Z2582 116),(R Z6612 u104 104),(R u116 Z2582 116),(R u116 Z2582 116)⟩⟩,⟨⟨(R u8 Z357 8),Z3595,(R (R Z7746 u98 98) u104 104),(R u8 Z357 8)⟩,⟨(R u21 Z1102 21),Z4572,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u101 Z1901 101),Z5556,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2779,Z6956,Z2779,Z2779⟩⟩,⟨⟨(R u68 Z608 68),Z3835,(R u68 Z608 68),(R u68 Z608 68)⟩,⟨(R Z1250 u72 72),Z4943,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u44 Z2179 44),Z5841,(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨(R u121 Z2934 121),(R Z7077 u71 71),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z751,Z4182,Z751,Z751⟩,⟨(R u91 Z1430 91),Z5183,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2378,(R (R Z6168 u64 64) u71 71),Z2378,Z2378⟩,⟨(R Z3183 u30 30),(R Z7228 u98 98),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3394,Z7506,(R u1 Z43 1)⟩,⟨(R u91 Z964 91),Z4406,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1659,Z5422,Z1659,Z1659⟩,⟨(R u116 Z2676 116),(R Z6885 u71 71),(R u116 Z2676 116),(R u116 Z2676 116)⟩⟩,⟨⟨(R u65 Z443 65),Z3642,(R (R Z7807 u64 64) u104 104),(R u65 Z443 65)⟩,⟨(R u94 Z1141 94),Z4608,(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨(R u101 Z1940 101),Z5676,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2811,(R Z6999 u98 98),Z2811,Z2811⟩⟩,⟨⟨Z668,Z3876,Z668,Z668⟩,⟨(R Z1330 u30 30),Z5084,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u44 Z2234 44),Z6046,(R u44 Z2234 44),(R u44 Z2234 44)⟩,⟨(R u57 Z2951 57),(R Z7112 u71 71),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z784,Z4232,Z784,Z784⟩,⟨(R u94 Z1534 94),Z5220,(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨Z2420,Z6276,Z2420,Z2420⟩,⟨(R u94 Z3203 94),(R Z7286 u64 64),(R u94 Z3203 94),(R u94 Z3203 94)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3456,(R Z7643 u98 98),(R u65 Z130 65)⟩,⟨(R (R Z1014 u4 4) u52 52),Z4460,(R (R Z1014 u4 4) u52 52),(R (R Z1014 u4 4) u52 52)⟩,⟨Z1773,Z5474,Z1773,Z1773⟩,⟨(R u116 Z2693 116),(R Z6907 u98 98),(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨Z499,Z3727,Z499,Z499⟩,⟨(R Z1199 u71 71),Z4660,(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨(R (R Z2009 u71 71) u104 104),Z5759,(R (R Z2009 u71 71) u104 104),(R (R Z2009 u71 71) u104 104)⟩,⟨Z2850,Z7028,Z2850,Z2850⟩⟩,⟨⟨(R Z695 u30 30),Z4088,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u91 Z1379 91),Z5105,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u37 Z2287 37),Z6090,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7143 u71 71),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z813,Z4271,Z813,Z813⟩,⟨(R u94 Z1550 94),Z5320,(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨(R u44 Z2448 44),(R Z6346 u64 64),(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3258,Z7338,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u8 Z259 8),Z3531,(R Z7665 u104 104),(R u8 Z259 8)⟩,⟨(R u116 (R u68 Z1034 68) 116),Z4516,(R u116 (R u68 Z1034 68) 116),(R u116 (R u68 Z1034 68) 116)⟩,⟨(R u37 Z1875 37),Z5501,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨(R u101 Z2738 101),Z6932,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u91 Z554 91),Z3784,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u8 Z1218 8),Z4700,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2117,Z5796,Z2117,Z2117⟩,⟨Z2887,(R Z7053 u71 71),Z2887,Z2887⟩⟩,⟨⟨Z712,Z4144,Z712,Z712⟩,⟨(R u27 Z1397 27),Z5155,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2343,(R (R Z6130 u71 71) u98 98),Z2343,Z2343⟩,⟨(R u57 Z3112 57),Z7173,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z883,Z4314,Z883,Z883⟩,⟨(R u91 Z1586 91),Z5354,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u121 Z2516 121),Z6484,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3302,(R Z7403 u104 104),Z3302,Z3302⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3339,(R Z7463 u104 104),(R u65 Z26 65)⟩,⟨Z929,Z4370,Z929,Z929⟩,⟨Z1641,Z5389,Z1641,Z1641⟩,⟨Z2613,(R Z6622 u104 104),Z2613,Z2613⟩⟩,⟨⟨(R u8 Z367 8),Z3615,(R (R Z7762 u64 64) u98 98),(R u8 Z367 8)⟩,⟨Z1111,Z4584,Z1111,Z1111⟩,⟨Z1905,Z5575,Z1905,Z1905⟩,⟨Z2791,Z6973,Z2791,Z2791⟩⟩,⟨⟨Z621,Z3854,Z621,Z621⟩,⟨Z1254,Z5066,Z1254,Z1254⟩,⟨(R Z2219 u108 108),Z5871,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2939 121),(R Z7083 u71 71),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z760,Z4194,Z760,Z760⟩,⟨(R Z1470 u30 30),Z5188,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2382,Z6180,Z2382,Z2382⟩,⟨(R u94 Z3188 94),Z7235,(R u94 Z3188 94),(R u94 Z3188 94)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3417,(R Z7511 u64 64),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u91 Z973 91),Z4412,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5429,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u116 Z2680 116),(R (R Z6891 u71 71) u98 98),(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨Z471,Z3661,(R Z7815 u104 104),Z471⟩,⟨(R u21 Z1151 21),Z4620,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u37 Z1960 37),Z5700,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2821,Z7006,Z2821,Z2821⟩⟩,⟨⟨Z672,Z3881,Z672,Z672⟩,⟨(R u94 Z1350 94),Z5088,(R u94 Z1350 94),(R u94 Z1350 94)⟩,⟨(R u44 Z2239 44),(R Z6062 u98 98),(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u57 Z2955 57),(R (R Z7117 u64 64) u71 71),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u8 Z788 8),Z4242,(R u8 Z788 8),(R u8 Z788 8)⟩,⟨(R u94 Z1538 94),Z5278,(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨Z2431,Z6304,Z2431,Z2431⟩,⟨(R Z3232 u64 64),Z7298,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z182 68),Z3495,(R Z7649 u98 98),(R u68 Z182 68)⟩,⟨(R u116 Z1019 116),Z4472,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1799,Z5478,Z1799,Z1799⟩,⟨(R u116 Z2697 116),Z6914,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨Z507,Z3745,Z507,Z507⟩,⟨(R u8 Z1204 8),Z4672,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u8 Z2029 8),Z5772,(R u8 Z2029 8),(R u8 Z2029 8)⟩,⟨Z2856,(R Z7036 u64 64),Z2856,Z2856⟩⟩,⟨⟨(R u94 Z700 94),Z4100,(R u94 Z700 94),(R u94 Z700 94)⟩,⟨(R u91 Z1383 91),Z5113,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u101 Z2307 101),Z6096,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7149 u71 71) u104 104),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R Z825 u72 72),Z4280,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u27 Z1554 27),Z5328,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2465,Z6356,Z2465,Z2465⟩,⟨Z3263,(R (R Z7354 u98 98) u104 104),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R Z294 u72 72),Z3563,Z7676,(R Z294 u72 72)⟩,⟨(R u21 Z1051 21),Z4530,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R u37 (R Z1888 u5 5) 37),Z5507,(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩,⟨Z2755,(R Z6938 u104 104),Z2755,Z2755⟩⟩,⟨⟨Z560,Z3811,Z560,Z560⟩,⟨Z1223,Z4716,Z1223,Z1223⟩,⟨Z2135,Z5803,Z2135,Z2135⟩,⟨Z2894,(R Z7059 u71 71),Z2894,Z2894⟩⟩,⟨⟨(R u94 Z716 94),Z4152,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u27 Z1401 27),Z5161,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2351,(R Z6136 u71 71),Z2351,Z2351⟩,⟨(R u121 Z3136 121),Z7182,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z896,Z4328,Z896,Z896⟩,⟨(R u91 Z1596 91),Z5362,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2541,(R Z6534 u98 98),Z2541,Z2541⟩,⟨Z3306,Z7425,Z3306,Z3306⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34283 ok34283)
