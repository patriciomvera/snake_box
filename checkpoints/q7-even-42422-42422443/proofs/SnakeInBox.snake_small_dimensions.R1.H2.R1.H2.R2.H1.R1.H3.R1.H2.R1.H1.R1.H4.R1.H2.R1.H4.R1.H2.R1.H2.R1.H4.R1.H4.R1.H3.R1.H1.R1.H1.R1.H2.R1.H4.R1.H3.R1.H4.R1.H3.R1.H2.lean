import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1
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
private def s22352 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9150485872852442087464) (lf 57349) (lf 57349)) (node (lf 1071961176731410598) (lf 7231790287708884205582) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 1567303803656110108) (lf 3522875)) (node (node (lf 17985404932) (lf 1062947927477813256) (lf 17985404932) (lf 17985404932)) (node (lf 3825639465) (lf 882786896999645204) (lf 3825639465) (lf 3825639465)) (lf 139104127639781) (lf 11678081070)) (node (node (lf 32437673631771) (lf 98418102599728) (lf 32437673631771) (lf 32437673631771)) (node (lf 12953575611) (lf 96765613834288) (lf 12953575611) (lf 12953575611)) (lf 2007251) (lf 1144052853146370172)) (node (node (lf 15369347235) (lf 6493893499862860808200) (lf 15369347235) (lf 15369347235)) (lf 1794187) (lf 139104597409980) (lf 138551351017536))) (node (node (node (lf 1204359) (lf 1144019870012129344) (lf 1204359) (lf 1204359)) (node (lf 132503030849705) (lf 792711608333107214) (lf 132503030849705) (lf 132503030849705)) (lf 7315693637) (lf 3293515)) (node (node (lf 10403111059) (lf 98415820800014) (lf 10403111059) (lf 10403111059)) (node (lf 9150449853405299277976) (lf 1071938083765469204) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 9298226494919463764140) (lf 1143997877564981272)) (node (node (lf 8043618172539944263818) (lf 1062952878165819452) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 11806492703664705601592) (lf 103360267681852) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 7852564533) (lf 136349911810076)) (node (node (lf 1026919682631024772) (lf 8781316786604770230280) (lf 1026919682631024772) (lf 1026919682631024772)) (lf 14295916691) (lf 70926889525313) (lf 136354877866086))) (node (node (node (lf 13221666949) (lf 9150666034429723279432) (lf 13221666949) (lf 13221666949)) (node (lf 1482931) (lf 1071934784022380558) (lf 1482931) (lf 1482931)) (lf 6913040425) (lf 3211615)) (node (node (lf 7822122132367603810436) (lf 98416223453204) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 68723839311931) (lf 8707745992987516633114) (lf 68723839311931) (lf 68723839311931)) (lf 1974385) (lf 1144006673658003496)) (node (node (lf 103914386186389) (lf 12013240400) (lf 103914386186389) (lf 103914386186389)) (node (lf 112713432342661) (lf 1062957271447371844) (lf 112713432342661) (lf 112713432342661)) (lf 2023655) (lf 131952670539816)) (node (node (lf 11879653543) (lf 8707655911099364409352) (lf 11879653543) (lf 11879653543)) (lf 1761367) (lf 3244301) (lf 8486258964412544385052))) (node (node (node (lf 40134926082057) (lf 806222407751811080) (lf 40134926082057) (lf 40134926082057)) (node (lf 93696104730989123072213014) (lf 8707556838504631844884) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 8120770601) (lf 3539315)) (node (node (lf 14429642887) (lf 882803943590625306) (lf 14429642887) (lf 14429642887)) (node (lf 106115557138605) (lf 7231970450385677025328) (lf 106115557138605) (lf 106115557138605)) (lf 62129722499121) (lf 1144019867797536832)) (node (node (lf 12953313437) (lf 129750358917212) (lf 12953313437) (lf 12953313437)) (node (lf 4899512329) (lf 129749620605008) (lf 4899512329) (lf 4899512329)) (lf 2072701) (lf 105565196386356)) (node (node (lf 15906349229) (lf 74772965359624) (lf 15906349229) (lf 15906349229)) (lf 16711852185) (lf 3277083) (lf 8412616103305648078876)))) (node (node (node (node (lf 155655) (lf 8855473075661373751336) (lf 155655) (lf 155655)) (node (lf 1071961176664227982) (lf 8707529813608332689422) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 69825364418591) (lf 3350935)) (node (node (lf 1216014783430647814) (lf 1112519958971924488) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 8120705081) (lf 882786899415564308) (lf 8120705081) (lf 8120705081)) (lf 132507057823917) (lf 13422911560)) (node (node (lf 10404368998033204142098) (lf 98418102894640) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12819325103) (lf 96765613932592) (lf 12819325103) (lf 12819325103)) (lf 2056419) (lf 131951596797976)) (node (node (lf 15369347241) (lf 639585920051429384) (lf 15369347241) (lf 15369347241)) (lf 6376005711) (lf 140204511772910) (lf 138551887888456))) (node (node (node (lf 1335443) (lf 7822284277342989189172) (lf 1335443) (lf 1335443)) (node (lf 132504104607913) (lf 846754801579950094) (lf 132504104607913) (lf 132504104607913)) (lf 134706081079493) (lf 3244369)) (node (node (lf 1220629) (lf 1062947927880466446) (lf 1220629) (lf 1220629)) (node (lf 94905178124558541550665754) (lf 792718202986954778) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 110620845065368920025317422) (lf 1080949681804935196)) (node (node (lf 1946378261) (lf 107764152664132) (lf 1946378261) (lf 1946378261)) (node (lf 12953559225) (lf 103362683600956) (lf 12953559225) (lf 12953559225)) (lf 16712114357) (lf 105563719991326)) (node (node (lf 11745435815) (lf 7231817306008113594376) (lf 11745435815) (lf 11745435815)) (lf 981902380739747986) (lf 3252619) (lf 138555109113976))) (node (node (node (lf 1543577607) (lf 9150621013826612281444) (lf 1543577607) (lf 1543577607)) (node (lf 11363716799950966136882) (lf 1071934784022478862) (lf 11363716799950966136882) (lf 11363716799950966136882)) (lf 8121016393) (lf 3514795)) (node (node (lf 7822230220957885309060) (lf 1062930883168067604) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 35738221977629) (lf 84668704227354) (lf 35738221977629) (lf 35738221977629)) (lf 62129856946225) (lf 900815592314437678)) (node (node (lf 34636696870927) (lf 129749620490291) (lf 34636696870927) (lf 34636696870927)) (node (lf 1026932878649892996) (lf 1062957271447470148) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 8523849851) (lf 11678351406)) (node (node (lf 11879653513) (lf 846751502105542664) (lf 11879653513) (lf 11879653513)) (lf 14430134423) (lf 3162383) (lf 837764099160358940))) (node (node (node (lf 9740205152083657170948) (lf 806241099449761800) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 1515671) (lf 7231916391796985692180) (lf 1515671) (lf 1515671)) (lf 893035) (lf 3187075)) (node (node (lf 10268893333) (lf 98416626204698) (lf 10268893333) (lf 10268893333)) (node (lf 139100905971869) (lf 8707709976285125509168) (lf 139100905971869) (lf 139100905971869)) (lf 70926083956785) (lf 1144024265844047944)) (node (node (lf 12953297049) (lf 12013535324) (lf 12953297049) (lf 12953297049)) (node (lf 1646729) (lf 129750962896976) (lf 1646729) (lf 1646729)) (lf 70926889492573) (lf 105565599039546)) (node (node (lf 7449485359) (lf 74775381278728) (lf 7449485359) (lf 7449485359)) (lf 1117010369560772760) (lf 3162411) (lf 9150611967044938924060)))) (node (node (node (node (lf 548883) (lf 864790096044884020) (lf 548883) (lf 548883)) (node (lf 62126769446959) (lf 7231817309306648477710) (lf 62126769446959) (lf 62126769446959)) (lf 12913288357382309134366) (lf 3178821)) (node (node (lf 95667109314694) (lf 693632411363393550) (lf 95667109314694) (lf 95667109314694)) (node (lf 12416622761) (lf 1071938082557263892) (lf 12416622761) (lf 12416622761)) (lf 139104127590605) (lf 16107266160)) (node (node (lf 120407194837147) (lf 882808889044140092) (lf 120407194837147) (lf 120407194837147)) (node (lf 17114325167) (lf 8781713125362212110384) (lf 17114325167) (lf 17114325167)) (lf 1859763) (lf 98966515908636)) (node (node (lf 12148121733) (lf 5682263782215928414216) (lf 12148121733) (lf 12148121733)) (lf 6375989263) (lf 70927023841401) (lf 125358687682646))) (node (node (node (lf 4630585349) (lf 9298239982621621616704) (lf 4630585349) (lf 4630585349)) (node (lf 1080969475564880044) (lf 882783598464761870) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 1099008066820260036) (lf 3490133)) (node (node (lf 46732801187861) (lf 135799216537614) (lf 46732801187861) (lf 46732801187861)) (node (lf 855787295844221082) (lf 846761397710192666) (lf 855787295844221082) (lf 855787295844221082)) (lf 132507192058031) (lf 900806796221415454)) (node (node (lf 6241361947) (lf 107764152778820) (lf 6241361947) (lf 6241361947)) (node (lf 565315) (lf 1062952873400975420) (lf 565315) (lf 565315)) (lf 16443547861) (lf 138549069316126)) (node (node (lf 15503515811) (lf 8707556831907562078216) (lf 15503515811) (lf 15503515811)) (lf 12544308438262509879316) (lf 3547567) (lf 7084252369413516525592))) (node (node (node (lf 11208302727) (lf 9372063014101892137072) (lf 11208302727) (lf 11208302727)) (node (lf 103916265447573) (lf 78073916276750) (lf 103916265447573) (lf 103916265447573)) (lf 7584129097) (lf 3309933)) (node (node (lf 5838675991) (lf 1071938082557026324) (lf 5838675991) (lf 5838675991)) (node (lf 11658630518499585720348) (lf 84668704325658) (lf 11658630518499585720348) (lf 11658630518499585720348)) (lf 70926084202577) (lf 1144013270727770164)) (node (node (lf 10671579287) (lf 130849266335795) (lf 10671579287) (lf 10671579287)) (node (lf 15503908999) (lf 1071964470836445252) (lf 15503908999) (lf 15503908999)) (lf 16980599003) (lf 13423181896)) (node (node (lf 7181033507) (lf 8781496930589865377800) (lf 7181033507) (lf 7181033507)) (lf 1761481) (lf 3326223) (lf 1135001674567352348))) (node (node (node (lf 7379454317793297612932) (lf 74772159815688) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1466519) (lf 7231970434992514236436) (lf 1466519) (lf 1466519)) (lf 15906726115) (lf 3539325)) (node (node (lf 12416393365) (lf 84670985691162) (lf 12416393365) (lf 12416393365)) (node (lf 9298023808194401697948) (lf 882802290296651824) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 132507124990128) (lf 1117010364661170262)) (node (node (lf 105563720745112) (lf 129750358917214) (lf 105563720745112) (lf 105563720745112)) (node (lf 745539) (lf 8590704732) (lf 745539) (lf 745539)) (lf 68726792364093) (lf 138550948364346)) (node (node (lf 97318524477583) (lf 74775381377032) (lf 97318524477583) (lf 97318524477583)) (lf 6241869851) (lf 3178801) (lf 9298239962830412316700)))) (node (node (node (node (lf 1138821) (lf 1080966176693944378) (lf 1138821) (lf 1138821)) (node (lf 1369155863667154990) (lf 6936768483318561112078) (lf 1369155863667154990) (lf 1369155863667154990)) (lf 15504007331) (lf 3342661)) (node (node (lf 1812111379) (lf 846754799298174990) (lf 1812111379) (lf 1812111379)) (node (lf 16711688377) (lf 1071938082557362196) (lf 16711688377) (lf 16711688377)) (lf 9298240007368016167116) (lf 810731505138958360)) (node (node (lf 120407194820755) (lf 135802303152188) (lf 120407194820755) (lf 120407194820755)) (node (lf 35738356260913) (lf 882808887366418492) (lf 35738356260913) (lf 35738356260913)) (lf 8121131093) (lf 116558702215196)) (node (node (lf 810742502202294404) (lf 666607517010395144) (lf 810742502202294404) (lf 810742502202294404)) (lf 184725470322766) (lf 70927023808577) (lf 136354743648356))) (node (node (node (lf 10000343173) (lf 9372081002112122585152) (lf 10000343173) (lf 10000343173)) (node (lf 434227) (lf 882783600880680974) (lf 434227) (lf 434227)) (lf 1108016365720846502) (lf 3277149)) (node (node (lf 99516339658901) (lf 846758097833058324) (lf 99516339658901) (lf 99516339658901)) (node (lf 1126004372998078618) (lf 846761400931418138) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 1144046262788374758) (lf 1026913083346157608)) (node (node (lf 51131384569877) (lf 1071964471440556100) (lf 51131384569877) (lf 51131384569877)) (node (lf 55531042054213) (lf 1062952874743267388) (lf 55531042054213) (lf 55531042054213)) (lf 974951) (lf 105564391079976)) (node (node (lf 1384489) (lf 7231916385199915925512) (lf 1384489) (lf 1384489)) (lf 16443416773) (lf 3227913) (lf 7822284261949826400280))) (node (node (node (lf 1171591) (lf 135799215906830) (lf 1171591) (lf 1171591)) (node (lf 16443154581) (lf 6936669407425293664276) (lf 16443154581) (lf 16443154581)) (lf 6778593321) (lf 3285391)) (node (node (lf 10671546515) (lf 792718200235491354) (lf 10671546515) (lf 10671546515)) (node (lf 103916399665309) (lf 1071941381092261914) (lf 103916399665309) (lf 103916399665309)) (lf 7584194641) (lf 1035933476740448320)) (node (node (lf 12819095695) (lf 12013535312) (lf 12819095695) (lf 12819095695)) (node (lf 15436791942) (lf 6308986960) (lf 15436791942) (lf 15436791942)) (lf 17114816699) (lf 16912842876)) (node (node (lf 163834346553378) (lf 882780300064096264) (lf 163834346553378) (lf 163834346553378)) (lf 1745097) (lf 3408153) (lf 7379562406379015110684))) (node (node (node (lf 1269899) (lf 98415418245128) (lf 1269899) (lf 1269899)) (node (lf 1368215) (lf 8707709960891962720276) (lf 1368215) (lf 1368215)) (lf 1639371844329750628) (lf 10604339230)) (node (node (lf 12416393365) (lf 882802291974373424) (lf 12416393365) (lf 12416393365)) (node (lf 4362592315) (lf 96763197915184) (lf 4362592315) (lf 4362592315)) (lf 1007667) (lf 1117019160754192486)) (node (node (lf 11611218083) (lf 1071986461069115443) (lf 11611218083) (lf 11611218083)) (node (lf 1794253) (lf 1071986461069115486) (lf 1794253) (lf 1794253)) (lf 139104664527037) (lf 125357211287616)) (node (node (lf 131403519221903) (lf 8781713103371979554824) (lf 131403519221903) (lf 131403519221903)) (lf 137453652033690) (lf 3391797) (lf 783720904437121064))))) (node (node (node (node (node (lf 155653) (lf 8486529186987256873000) (lf 155653) (lf 155653)) (node (lf 1071953480082833550) (lf 666610815545278478) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 1567320846287716380) (lf 3178813)) (node (node (lf 1171471) (lf 1112518859460280328) (lf 1171471) (lf 1171471)) (node (lf 3825639449) (lf 882786897133862932) (lf 3825639449) (lf 3825639449)) (lf 130307900350637) (lf 11677491246)) (node (node (lf 50029859676187) (lf 96763331895344) (lf 50029859676187) (lf 50029859676187)) (node (lf 12953575599) (lf 96763332231216) (lf 12953575599) (lf 12953575599)) (lf 2007219) (lf 85772107743256)) (node (node (lf 15369412771) (lf 6936615357632695353352) (lf 15369412771) (lf 15369412771)) (lf 1925259) (lf 2089087) (lf 139650862661696))) (node (node (node (lf 1335431) (lf 1135043457082949752) (lf 1335431) (lf 1335431)) (node (lf 132504104607919) (lf 7231970431693979353102) (lf 132504104607919) (lf 132504104607919)) (lf 130307497681093) (lf 3342667)) (node (node (lf 14161207443) (lf 78071500005390) (lf 14161207443) (lf 14161207443)) (node (lf 1531963) (lf 6936768489915630878746) (lf 1531963) (lf 1531963)) (lf 9298240007367613317292) (lf 837755301926486044)) (node (node (lf 8043618171440365453450) (lf 1071960072789655603) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12953575613) (lf 103360401899580) (lf 12953575613) (lf 12953575613)) (lf 7852433461) (lf 138548935098396)) (node (node (lf 1026919682631073924) (lf 666607520231620616) (lf 1026919682631073924) (lf 1026919682631073924)) (lf 14698602707) (lf 70926621089857) (lf 136355548954736))) (node (node (node (lf 1613957) (lf 9372026963314640552008) (lf 1613957) (lf 1613957)) (node (lf 1532083) (lf 78073916162062) (lf 1532083) (lf 1532083)) (lf 8121098343) (lf 3277151)) (node (node (lf 7822230220957885309074) (lf 81370034888724) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 33539064504349) (lf 8781532969282489057306) (lf 33539064504349) (lf 33539064504349)) (lf 7584211053) (lf 95669055479854)) (node (node (lf 12684861589) (lf 16576643152) (lf 12684861589) (lf 12684861589)) (node (lf 125908377215173) (lf 1071964470836330564) (lf 125908377215173) (lf 125908377215173)) (lf 2023639) (lf 136350717116456)) (node (node (lf 11342766217) (lf 8781442887394336833544) (lf 11342766217) (lf 11342766217)) (lf 1540295949585891350) (lf 3260685) (lf 8855193845887406506012))) (node (node (node (lf 9740205143286557491204) (lf 666607515064238088) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1515699) (lf 8781343814799604269076) (lf 1515699) (lf 1515699)) (lf 13282196226605658472488) (lf 3252619)) (node (node (lf 7895918115861830975622) (lf 84667764465690) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 139101174472885) (lf 846773492338098224) (lf 139101174472885) (lf 139101174472885)) (lf 8657969233) (lf 1080973871060746312)) (node (node (lf 1302685) (lf 130849266434099) (lf 1302685) (lf 1302685)) (node (lf 5436416009) (lf 130849266450512) (lf 5436416009) (lf 5436416009)) (lf 70926889607229) (lf 109963242962996)) (node (node (lf 129754989985965) (lf 74773099577352) (lf 129754989985965) (lf 129754989985965)) (lf 2040009) (lf 3293467) (lf 8855337961075482624028)))) (node (node (node (node (lf 286727) (lf 9150620980841263448104) (lf 286727) (lf 286727)) (node (lf 1450033) (lf 8781316789903305113614) (lf 1450033) (lf 1450033)) (lf 12913288357382577635406) (lf 3375425)) (node (node (lf 1216014783430770703) (lf 135798813884424) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 3825541145) (lf 81370035126292) (lf 3825541145) (lf 3825541145)) (lf 139104396091597) (lf 14228217940)) (node (node (lf 10404369013426501156891) (lf 135801498239024) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 12819325087) (lf 1062946276331208752) (lf 12819325087) (lf 12819325087)) (lf 2056403) (lf 138548666662936)) (node (node (lf 12148088965) (lf 639585920185647112) (lf 12148088965) (lf 12148088965)) (lf 7449747535) (lf 1148555360443678910) (lf 139651399532616))) (node (node (node (lf 729663413244969092) (lf 8855337974269622157364) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 864788446912544936) (lf 8707709957593427836942) (lf 864788446912544936) (lf 864788446912544936)) (lf 16443613413) (lf 3260753)) (node (node (lf 29139004497941) (lf 1071934784022142990) (lf 29139004497941) (lf 29139004497941)) (node (lf 105016045559963) (lf 792718203121172506) (lf 105016045559963) (lf 105016045559963)) (lf 110621361578709332567638062) (lf 1080949679992627228)) (node (node (lf 33537051025429) (lf 135802840023108) (lf 33537051025429) (lf 33537051025429)) (node (lf 12953559217) (lf 1062952873400959036) (lf 12953559217) (lf 12953559217)) (lf 16980549861) (lf 125354929586206)) (node (node (lf 11342766215) (lf 693629114774667272) (lf 11342766215) (lf 11342766215)) (lf 1744981) (lf 3318163) (lf 139654620758136))) (node (node (node (lf 2617319431) (lf 9150666049822886068324) (lf 2617319431) (lf 2617319431)) (node (lf 93091568025198314593337364) (lf 78073916260366) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 8121016361) (lf 3309929)) (node (node (lf 1237015) (lf 1062947928283119636) (lf 1237015) (lf 1237015)) (node (lf 68723839311925) (lf 1062934181703188506) (lf 68723839311925) (lf 68723839311925)) (lf 8657969263) (lf 1116988374428614702)) (node (node (lf 52228882915343) (lf 129754385449040) (lf 52228882915343) (lf 52228882915343)) (node (lf 1026937276696404100) (lf 1071964470836428868) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 8389615675) (lf 12081004596)) (node (node (lf 12416524425) (lf 846751502910849032) (lf 12416524425) (lf 12416524425)) (lf 1761493) (lf 3211535) (lf 864785696924631068))) (node (node (node (lf 756688309476966532) (lf 846751500763291656) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 2023609) (lf 792714903646765076) (lf 2023609) (lf 2023609)) (lf 909419) (lf 3219847)) (node (node (lf 10268893321) (lf 84668703989786) (lf 10268893321) (lf 10268893321)) (node (lf 139100905906333) (lf 846773495559323696) (lf 139100905906333) (lf 139100905906333)) (lf 132507192107185) (lf 1080980468130512980)) (node (node (lf 1286297) (lf 16576938076) (lf 1286297) (lf 1286297)) (node (lf 13490495625) (lf 130850474541136) (lf 13490495625) (lf 13490495625)) (lf 70926889492541) (lf 125356808634426)) (node (node (lf 61026184060943) (lf 74773099675656) (lf 61026184060943) (lf 61026184060943)) (lf 1794139) (lf 3195179) (lf 8855473069064303984668)))) (node (node (node (node (lf 548899) (lf 1080962878159061044) (lf 548899) (lf 548899)) (node (lf 62126769446953) (lf 693632413309550606) (lf 62126769446953) (lf 62126769446953)) (lf 6913040483) (lf 3195205)) (node (node (lf 95668115988618) (lf 806229005224329230) (lf 95668115988618) (lf 95668115988618)) (node (lf 12416622745) (lf 81372451045396) (lf 12416622745) (lf 12416622745)) (lf 139104127590573) (lf 16644137080)) (node (node (lf 102814874558611) (lf 103359462211635) (lf 102814874558611) (lf 102814874558611)) (node (lf 17114325151) (lf 1062946277673500720) (lf 17114325151) (lf 17114325151)) (lf 9224480056518695862450) (lf 102265050841116)) (node (node (lf 15369412781) (lf 6493920521460625080328) (lf 15369412781) (lf 15369412781)) (lf 7449731087) (lf 70927023841393) (lf 136353804124246))) (node (node (node (lf 172037) (lf 9372026958916594040896) (lf 172037) (lf 172037)) (node (lf 1080969475564880040) (lf 882783598598979598) (lf 1080969475564880040) (lf 1080969475564880040)) (lf 1892455) (lf 3539287)) (node (node (lf 83418980840616371454885892) (lf 693635709898276884) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1126004373065261234) (lf 846761398515499034) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 140203907735727) (lf 1116979578335592478)) (node (node (lf 51131384569883) (lf 1062957276212330564) (lf 51131384569883) (lf 51131384569883)) (node (lf 680003) (lf 1071960072789934140) (lf 680003) (lf 680003)) (lf 16443547829) (lf 11544100904)) (node (node (lf 11745419399) (lf 8781343808202534502408) (lf 11745419399) (lf 11745419399)) (lf 14295916741) (lf 3383707) (lf 8855139800492854706200))) (node (node (node (lf 1122439) (lf 9372081028500401651824) (lf 1122439) (lf 1122439)) (node (lf 12416622741) (lf 8781713106670514438158) (lf 12416622741) (lf 12416622741)) (lf 7584129065) (lf 3342701)) (node (node (lf 10268893331) (lf 1071955127537877012) (lf 10268893331) (lf 10268893331)) (node (lf 11658900734477227950108) (lf 1062934181703286810) (lf 11658900734477227950108) (lf 11658900734477227950108)) (lf 70926084202545) (lf 1116994971498381370)) (node (node (lf 10671579279) (lf 130853897093200) (lf 10671579279) (lf 10671579279)) (node (lf 15436792008) (lf 107760730226756) (lf 15436792008) (lf 15436792008)) (lf 16980598971) (lf 15302230116)) (node (node (lf 163831125229602) (lf 846751505326768136) (lf 163831125229602) (lf 163831125229602)) (lf 2040023) (lf 3227925) (lf 7084360458003596869660))) (node (node (node (lf 900812294652502150) (lf 98415418146824) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1564839) (lf 846758099175309332) (lf 1564839) (lf 1564839)) (lf 16846266603) (lf 3383707)) (node (node (lf 1253525) (lf 846773490995847216) (lf 1253525) (lf 1253525)) (node (lf 9298023808194401632412) (lf 8707746005082144538672) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 16175186096) (lf 1080989264223535204)) (node (node (lf 1335331) (lf 130849266450483) (lf 1335331) (lf 1335331)) (node (lf 876611) (lf 1071986461069115484) (lf 876611) (lf 876611)) (lf 114852675792889672658419804) (lf 109964048269376)) (node (node (lf 131403519221927) (lf 1062924286098653192) (lf 131403519221927) (lf 131403519221927)) (lf 6376087579) (lf 3211569) (lf 9372026939125384740892)))) (node (node (node (node (lf 1204357) (lf 1135009372222488634) (lf 1204357) (lf 1204357)) (node (lf 1369155863667154984) (lf 7231916388498450808846) (lf 1369155863667154984) (lf 1369155863667154984)) (lf 1053968771944571042) (lf 3162443)) (node (node (lf 10134659219) (lf 846775145766289422) (lf 10134659219) (lf 10134659219)) (node (lf 12416524441) (lf 81372451143700) (lf 12416524441) (lf 12416524441)) (lf 9298240007368016167084) (lf 900803497686532120)) (node (node (lf 120409073901723) (lf 103360267518003) (lf 120409073901723) (lf 120409073901723)) (node (lf 35738222010417) (lf 8707746011679214305340) (lf 35738222010417) (lf 35738222010417)) (lf 8121131061) (lf 125354795368476)) (node (node (lf 1026919682631073954) (lf 666607517815701512) (lf 1026919682631073954) (lf 1026919682631073954)) (lf 184725470322760) (lf 70927023743041) (lf 138553766936676))) (node (node (node (lf 1122437) (lf 9371972920119112007752) (lf 1122437) (lf 1122437)) (node (lf 483379) (lf 78071500242958) (lf 483379) (lf 483379)) (lf 7584145509) (lf 3293533)) (node (node (lf 99516339626117) (lf 882803943187972116) (lf 99516339626117) (lf 99516339626117)) (node (lf 1548349) (lf 882790194729222170) (lf 1548349) (lf 1548349)) (lf 1080995317913796782) (lf 1035920282600914984)) (node (node (lf 6241624093) (lf 1112519962998456388) (lf 6241624093) (lf 6241624093)) (node (lf 11953868501719538221060) (lf 1071960073998024764) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 974935) (lf 109962437656616)) (node (node (lf 2751782921) (lf 792708306576998408) (lf 2751782921) (lf 2751782921)) (lf 14295802005) (lf 3326217) (lf 774711505353768988))) (node (node (node (lf 1237127) (lf 98416223772692) (lf 1237127) (lf 1237127)) (node (lf 9002857885867424759956) (lf 7231817312605183361044) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 8121098313) (lf 3309935)) (node (node (lf 14429642899) (lf 806241100657721370) (lf 14429642899) (lf 14429642899)) (node (lf 139100906021045) (lf 84670986043418) (lf 139100906021045) (lf 139100906021045)) (lf 7584194609) (lf 1080969473014235200)) (node (node (lf 87421577519247) (lf 16576938064) (lf 87421577519247) (lf 87421577519247)) (node (lf 1646665) (lf 129749620588624) (lf 1646665) (lf 1646665)) (lf 16846250171) (lf 102266258800686)) (node (node (lf 12685025453) (lf 8707745983091911983112) (lf 12685025453) (lf 12685025453)) (lf 2040021) (lf 3490073) (lf 7822284264148849655836))) (node (node (node (lf 17985404932) (lf 74773099339784) (lf 17985404932) (lf 17985404932)) (node (lf 2023591) (lf 8781496937186935144468) (lf 2023591) (lf 2023591)) (lf 1639378441600868458) (lf 11275427880)) (node (node (lf 12416393353) (lf 1112496871911751728) (lf 12416393353) (lf 12416393353)) (node (lf 8523341883) (lf 96763332132912) (lf 8523341883) (lf 8523341883)) (lf 111830139851395718072385586) (lf 1135039056821846128)) (node (node (lf 12148088995) (lf 1071986461673111660) (lf 12148088995) (lf 12148088995)) (node (lf 1925325) (lf 129750962896990) (lf 1925325) (lf 1925325)) (lf 139105000128748) (lf 126456722931776)) (node (node (lf 131403384938639) (lf 1062924287440945160) (lf 131403384938639) (lf 131403384938639)) (lf 51133398294557) (lf 3522869) (lf 7084333443002902364200))))) (node (node (node (node (node (lf 286725) (lf 8855464068462118993960) (lf 286725) (lf 286725)) (node (lf 1071961176731410574) (lf 666610816350584846) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 12839492372788973043740) (lf 3277117)) (node (node (lf 1215997190170861574) (lf 1071931485487259656) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 8120639541) (lf 8707745989688981749780) (lf 8120639541) (lf 8120639541)) (lf 139104396091621) (lf 12080734260)) (node (node (lf 50031738724379) (lf 1062947930162167856) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953575583) (lf 1062946276331192368) (lf 12953575583) (lf 12953575583)) (lf 2056439) (lf 92369177608216)) (node (node (lf 12148121769) (lf 7231763262812585050120) (lf 12148121769) (lf 12148121769)) (lf 128657491853450) (lf 70927023726687) (lf 131954818023496))) (node (node (node (lf 1204363) (lf 1144050656337707128) (lf 1204363) (lf 1204363)) (node (lf 132503030833321) (lf 846754800640425998) (lf 132503030833321) (lf 132503030833321)) (lf 15906676963) (lf 3178833)) (node (node (lf 14161240211) (lf 98415820898318) (lf 14161240211) (lf 14161240211)) (node (lf 4094124059) (lf 7231916395095520575514) (lf 4094124059) (lf 4094124059)) (lf 1957999) (lf 864776899690758172)) (node (node (lf 8043618172539877081226) (lf 103366106546236) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12953575601) (lf 1062952873400860732) (lf 12953575601) (lf 12953575601)) (lf 16980582645) (lf 139648446742556)) (node (node (lf 3154452519) (lf 6493947543058389352456) (lf 3154452519) (lf 3154452519)) (lf 14430134419) (lf 3162371) (lf 138554572243056))) (node (node (node (lf 1105927) (lf 9150621006130030886998) (lf 1105927) (lf 1105927)) (node (lf 1466531) (lf 78071634558990) (lf 1466531) (lf 1466531)) (lf 7584145481) (lf 3318163)) (node (node (lf 7822230218758660702340) (lf 81370169106452) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 68723570860085) (lf 882790197950447642) (lf 68723570860085) (lf 68723570860085)) (lf 70926084202605) (lf 131952939196528)) (node (node (lf 103364630364308) (lf 12013256784) (lf 103364630364308) (lf 103364630364308)) (node (lf 1026937276964864197) (lf 107760730112068) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 13872528070710259515448) (lf 138549740404776)) (node (node (lf 97318121824393) (lf 792708309798223880) (lf 97318121824393) (lf 97318121824393)) (lf 1761491) (lf 3293453) (lf 9150341751067296202780))) (node (node (node (lf 9740205152082650513412) (lf 806225706286743560) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1564857) (lf 693635715065659412) (lf 1564857) (lf 1564857)) (lf 1925227) (lf 3408249)) (node (node (lf 1253401) (lf 98416626106394) (lf 1253401) (lf 1253401)) (node (lf 106115557073053) (lf 846773493143404592) (lf 106115557073053) (lf 106115557073053)) (lf 8657969201) (lf 1117002668079775816)) (node (node (lf 1302681) (lf 130853897093212) (lf 1302681) (lf 1302681)) (node (lf 1646789) (lf 8590704720) (lf 1646789) (lf 1646789)) (lf 68727732019293) (lf 131953475846196)) (node (node (lf 1433647) (lf 1062924286098538504) (lf 1433647) (lf 1433647)) (lf 1646745) (lf 3326235) (lf 9150485866255372320796)))) (node (node (node (node (lf 548871) (lf 9150666016837537234984) (lf 548871) (lf 548871)) (node (lf 35737416622121) (lf 666610818766503950) (lf 35737416622121) (lf 35737416622121)) (lf 12913148743045081579550) (lf 3522881)) (node (node (lf 9961593105864873598982) (lf 666610813599121422) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 8120639513) (lf 81370169344020) (lf 8120639513) (lf 8120639513)) (lf 139104396091565) (lf 15301959780)) (node (node (lf 10404369013426366930962) (lf 882808885621522483) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 17114325179) (lf 1071953475720167472) (lf 17114325179) (lf 17114325179)) (lf 2056371) (lf 92369446043676)) (node (node (lf 15369412777) (lf 8707502788712033533960) (lf 15369412777) (lf 15369412777)) (lf 5436465167) (lf 140204511772862) (lf 131955623329876))) (node (node (node (lf 1089541) (lf 8855337980866691924032) (lf 1089541) (lf 1089541)) (node (lf 8855301943827497320616) (lf 846754803861651470) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 15906676933) (lf 3293521)) (node (node (lf 46731190542357) (lf 78073915924494) (lf 46731190542357) (lf 46731190542357)) (node (lf 138001394393243) (lf 792718205402873882) (lf 138001394393243) (lf 138001394393243)) (lf 110621361578709332299202606) (lf 1116978478823964700)) (node (node (lf 51129237069845) (lf 107764152762436) (lf 51129237069845) (lf 51129237069845)) (node (lf 12953526449) (lf 1071960072789917756) (lf 12953526449) (lf 12953526449)) (lf 16980549845) (lf 131951999451166)) (node (node (lf 15503532199) (lf 693629115579973640) (lf 15503532199) (lf 15503532199)) (lf 51132995625029) (lf 3416479) (lf 139654889193596))) (node (node (node (lf 9597689991) (lf 9150666050922397696102) (lf 9597689991) (lf 9597689991)) (node (lf 11363716797751741530132) (lf 1062927584633536526) (lf 11363716797751741530132) (lf 11363716797751741530132)) (lf 6912811049) (lf 3178861)) (node (node (lf 1677910035) (lf 1062930883906732052) (lf 1677910035) (lf 1677910035)) (node (lf 68723839311901) (lf 1071941381092147226) (lf 68723839311901) (lf 68723839311901)) (lf 7584211025) (lf 900818890849321012)) (node (node (lf 52231030431759) (lf 129750358917200) (lf 52231030431759) (lf 52231030431759)) (node (lf 1026937276964839556) (lf 107760730210372) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 17114833147) (lf 12483657786)) (node (node (lf 101716705222793) (lf 846751503045066760) (lf 101716705222793) (lf 101716705222793)) (lf 16711868629) (lf 3244303) (lf 954857689472204828))) (node (node (node (lf 900803497552822404) (lf 846775145363636232) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1564851) (lf 8781442893991406600212) (lf 1564851) (lf 1564851)) (lf 1007723) (lf 3391869)) (node (node (lf 1253527) (lf 1062947928685772826) (lf 1253527) (lf 1253527)) (node (lf 7084401006900703232156) (lf 882802289357127728) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 16175186156) (lf 1117009265149542484)) (node (node (lf 1581213) (lf 129749620604979) (lf 1581213) (lf 1581213)) (node (lf 745551) (lf 129749620605020) (lf 745551) (lf 745551)) (lf 70926889361469) (lf 131953878499386)) (node (node (lf 4228243471) (lf 1062924286098636808) (lf 4228243471) (lf 4228243471)) (lf 6376104027) (lf 3309867) (lf 9150620974244193681436)))) (node (node (node (node (lf 9518817198302440767492) (lf 1135006073687605300) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1369129474381430824) (lf 693632414114856974) (lf 1369129474381430824) (lf 1369129474381430824)) (lf 15504023779) (lf 3227973)) (node (node (lf 783713206178758790) (lf 792711603165724686) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 16711622837) (lf 81370169442324) (lf 16711622837) (lf 16711622837)) (lf 130307497500845) (lf 16912572540)) (node (node (lf 120409073885339) (lf 103366106153020) (lf 120409073885339) (lf 120409073885339)) (node (lf 9371810785588751483038) (lf 882808886426894396) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 8389599349) (lf 105563585773596)) (node (node (lf 15369347205) (lf 6936642379230459625480) (lf 15369347205) (lf 15369347205)) (lf 184723389923400) (lf 70927023841345) (lf 126459138850916))) (node (node (node (lf 565253) (lf 9298276011418640646208) (lf 565253) (lf 565253)) (node (lf 1080969475564863656) (lf 8707745986390446866446) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 16040911075) (lf 3178845)) (node (node (lf 99516071190675) (lf 792714901700608020) (lf 99516071190675) (lf 99516071190675)) (node (lf 9224227824150620029082) (lf 8707709964190497603610) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 131407411994799) (lf 1144001176099864606)) (node (node (lf 4093878293) (lf 1071964470836232243) (lf 4093878293) (lf 4093878293)) (node (lf 811075) (lf 103362683715644) (lf 811075) (lf 811075)) (lf 9298276040562678857908) (lf 95668786282536)) (node (node (lf 15503581351) (lf 693629117995892744) (lf 15503581351) (lf 15503581351)) (lf 14295916693) (lf 3178761) (lf 900814493675225112))) (node (node (node (lf 10134610055) (lf 9372081032898448162936) (lf 10134610055) (lf 10134610055)) (node (lf 12685058197) (lf 1062927585975828494) (lf 12685058197) (lf 12685058197)) (lf 8121000009) (lf 3211631)) (node (node (lf 10671562903) (lf 81372450807828) (lf 10671562903) (lf 10671562903)) (node (lf 106115557187765) (lf 1071941381092245530) (lf 106115557187765) (lf 106115557187765)) (lf 62129856716849) (lf 900825487919087680)) (node (node (lf 12819095707) (lf 130849870561360) (lf 12819095707) (lf 12819095707)) (node (lf 14362935430) (lf 1062957272789778500) (lf 14362935430) (lf 14362935430)) (lf 17114816747) (lf 16107536496)) (node (node (lf 163834346455074) (lf 882780299124572168) (lf 163834346455074) (lf 163834346455074)) (lf 1761433) (lf 3277077) (lf 8855247889082935050268))) (node (node (node (lf 900812294652502148) (lf 135798813491208) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1564823) (lf 846758099980615700) (lf 1564823) (lf 1564823)) (lf 16040943843) (lf 10201686040)) (node (node (lf 101715094446217) (lf 882802288551682096) (lf 101715094446217) (lf 101715094446217)) (node (lf 9298010295745849426076) (lf 8781532981377116962864) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 16175169712) (lf 1117018061242564708)) (node (node (lf 1368227) (lf 130849870561374) (lf 1368227) (lf 1368227)) (node (lf 876635) (lf 129750962896988) (lf 876635) (lf 876635)) (lf 114852675792889672658419772) (lf 116561118134336)) (node (node (lf 105015240155279) (lf 1071931485487611912) (lf 105015240155279) (lf 105015240155279)) (lf 14698569883) (lf 3309873) (lf 9298275991627431346204)))) (node (node (node (node (lf 1335429) (lf 1116998272247857216) (lf 1335429) (lf 1335429)) (node (lf 132503030849709) (lf 792711605111881742) (lf 132503030849709) (lf 132503030849709)) (lf 1876069) (lf 3195211)) (node (node (lf 10403094675) (lf 882803942785318926) (lf 10403094675) (lf 10403094675)) (node (lf 16711622825) (lf 1071938082557378580) (lf 16711622825) (lf 16711622825)) (lf 8855504637150434525356) (lf 1116976279800709144)) (node (node (lf 6862900449933387776138) (lf 103366106267708) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 70922862567473) (lf 8781532987974186729532) (lf 70922862567473) (lf 70922862567473)) (lf 8389566517) (lf 126454307012636)) (node (node (lf 1026915284316078212) (lf 666607517949919240) (lf 1026915284316078212) (lf 1026915284316078212)) (lf 5839167571) (lf 70926889590897) (lf 139653278580836))) (node (node (node (lf 13221568645) (lf 8855473093253559795784) (lf 13221568645) (lf 13221568645)) (node (lf 417827) (lf 78071634460686) (lf 417827) (lf 417827)) (lf 8121016421) (lf 3342685)) (node (node (lf 117110136348821) (lf 1112496870032703508) (lf 117110136348821) (lf 117110136348821)) (node (lf 35738222026805) (lf 882790195534528538) (lf 35738222026805) (lf 35738222026805)) (lf 1144046262788374702) (lf 1080956278874701864)) (node (node (lf 10537361557) (lf 135802840416324) (lf 10537361557) (lf 10537361557)) (node (lf 11953940559313576148996) (lf 107758314192964) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 2040055) (lf 125355600674856)) (node (node (lf 3288670217) (lf 792708307382304776) (lf 3288670217) (lf 3288670217)) (lf 134704470204565) (lf 3178765) (lf 7379454319987958022172))) (node (node (node (lf 1368199) (lf 16576544819) (lf 1368199) (lf 1368199)) (node (lf 516147) (lf 693635711844433940) (lf 516147) (lf 516147)) (lf 8121098281) (lf 3391859)) (node (node (lf 10671546503) (lf 846761396367941658) (lf 10671546503) (lf 10671546503)) (node (lf 139100906021037) (lf 8781713113267584204826) (lf 139100906021037) (lf 139100906021037)) (lf 70926084186193) (lf 1116998270033264704)) (node (node (lf 105014032031887) (lf 129749620588595) (lf 105014032031887) (lf 105014032031887)) (node (lf 5436416069) (lf 130849266434128) (lf 5436416069) (lf 5436416069)) (lf 16846119099) (lf 131953073193006)) (node (node (lf 15906250925) (lf 8781532959386884407304) (lf 15906250925) (lf 15906250925)) (lf 16711852233) (lf 3162395) (lf 8412580074508629049372))) (node (node (node (lf 2195460) (lf 98415418261512) (lf 2195460) (lf 2195460)) (node (lf 9076653869361316282518) (lf 846758102396534804) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 1639378441399517284) (lf 1409163)) (node (node (lf 1253513) (lf 98418102501424) (lf 1253513) (lf 1253513)) (node (lf 4228243487) (lf 1062946276331094064) (lf 4228243487) (lf 4228243487)) (lf 2056437) (lf 1135043454868357240)) (node (node (lf 15369314467) (lf 135805658988654) (lf 15369314467) (lf 15369314467)) (node (lf 1679499) (lf 130850474541150) (lf 1679499) (lf 1679499)) (lf 139105000128700) (lf 131954281152576)) (node (node (lf 131404458745999) (lf 1071931486695702536) (lf 131404458745999) (lf 131404458745999)) (lf 68725718556701) (lf 3359031) (lf 8486403086197690269736))))) (node (node (node (node (node (lf 548869) (lf 9150611973642008690728) (lf 548869) (lf 548869)) (node (lf 8781505959783715618958) (lf 666610816484802574) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 1567320846287667228) (lf 3309885)) (node (node (lf 1216014782356905990) (lf 1071955126732570632) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 4362543129) (lf 8781532965983954173972) (lf 4362543129) (lf 4362543129)) (lf 132507057823949) (lf 12886040640)) (node (node (lf 10404224882845128286226) (lf 1071953475719815216) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 17114341567) (lf 1071953475720151088) (lf 17114341567) (lf 17114341567)) (lf 2023603) (lf 105563317338136)) (node (node (lf 11611218053) (lf 639585919246123016) (lf 11611218053) (lf 11611218053)) (lf 15906480325) (lf 140204578824383) (lf 136352864600136))) (node (node (node (lf 1335435) (lf 1144052855360962684) (lf 1335435) (lf 1335435)) (node (lf 132504104607917) (lf 846754801445732366) (lf 132504104607917) (lf 132504104607917)) (lf 15369789637) (lf 3211601)) (node (node (lf 7748434236364146507923) (lf 98415820914702) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4228341787) (lf 792718202181648410) (lf 4228341787) (lf 4228341787)) (lf 110621361578709332567834702) (lf 900805696709787676)) (node (node (lf 1286173) (lf 135802303545404) (lf 1286173) (lf 1286173)) (node (lf 106115557171377) (lf 1071960072789819452) (lf 106115557171377) (lf 106115557171377)) (lf 16712114405) (lf 92369580261406)) (node (node (lf 11342766243) (lf 6936669400828223897608) (lf 11342766243) (lf 11342766243)) (lf 14698569875) (lf 3227907) (lf 139654083887216))) (node (node (node (lf 1006706695) (lf 8855473108646722584676) (lf 1006706695) (lf 1006706695)) (node (lf 1466515) (lf 1062927584633520142) (lf 1466515) (lf 1466515)) (lf 7584145449) (lf 3342687)) (node (node (lf 7822230220957683957892) (lf 98416223567892) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 68723570860061) (lf 84668570009626) (lf 68723570860061) (lf 68723570860061)) (lf 62129856946257) (lf 837765197531136046)) (node (node (lf 1302559) (lf 16576659536) (lf 1302559) (lf 1302559)) (node (lf 954875284611965060) (lf 107758448508996) (lf 954875284611965060) (lf 954875284611965060)) (lf 136905708437688) (lf 139649252048936)) (node (node (lf 12416589993) (lf 7231970428395444469768) (lf 12416589993) (lf 12416589993)) (lf 1761431) (lf 3326221) (lf 810742501396086812))) (node (node (node (lf 9740205152083657170950) (lf 693629112828510216) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 1515687) (lf 6936768486617095995412) (lf 1515687) (lf 1515687)) (lf 7449976939) (lf 3506553)) (node (node (lf 1261038683667218452) (lf 84668569772058) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 103915996946589) (lf 846773493277622320) (lf 103915996946589) (lf 103915996946589)) (lf 7583965233) (lf 1135017066589290568)) (node (node (lf 1581215) (lf 8590688307) (lf 1581215) (lf 1581215)) (node (lf 13490495625) (lf 1071986461069115472) (lf 13490495625) (lf 13490495625)) (lf 70926889558077) (lf 138550545711156)) (node (node (lf 3288719375) (lf 1071931485487497224) (lf 3288719375) (lf 3288719375)) (lf 2039961) (lf 3408159) (lf 8855464061865049227292)))) (node (node (node (node (lf 286739) (lf 837768498280611892) (lf 286739) (lf 286739)) (node (lf 62125695688745) (lf 6936669404126758780942) (lf 62125695688745) (lf 62125695688745)) (lf 12913288357382577569822) (lf 3547567)) (node (node (lf 86871016292486) (lf 806225706689396750) (lf 86871016292486) (lf 86871016292486)) (node (lf 12953526453) (lf 1062930883168305172) (lf 12953526453) (lf 12953526453)) (lf 132507057627309) (lf 15436177510)) (node (node (lf 102815008792731) (lf 882808893070671932) (lf 102815008792731) (lf 102815008792731)) (node (lf 12819226783) (lf 96765613948976) (lf 12819226783) (lf 12819226783)) (lf 1859795) (lf 11544002588)) (node (node (lf 15369314437) (lf 8781289765007005958152) (lf 15369314437) (lf 15369314437)) (lf 7449862223) (lf 140204243271870) (lf 138552693194836))) (node (node (node (lf 73733) (lf 9150666030031676768320) (lf 73733) (lf 73733)) (node (lf 1080961229026328744) (lf 882783597659455502) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 16443547845) (lf 3342673)) (node (node (lf 46732801155093) (lf 98415821193230) (lf 46732801155093) (lf 46732801155093)) (node (lf 138001528610971) (lf 7231970438291049119770) (lf 138001528610971) (lf 138001528610971)) (lf 140203907735783) (lf 1144000076588236828)) (node (node (lf 4093878299) (lf 135802840121412) (lf 4093878299) (lf 4093878299)) (node (lf 869299194305118384) (lf 103362683699260) (lf 869299194305118384) (lf 869299194305118384)) (lf 16980549813) (lf 136350046027806)) (node (node (lf 11745419427) (lf 693629115714191368) (lf 11745419427) (lf 11745419427)) (lf 51132995510293) (lf 3514795) (lf 774704908015468568))) (node (node (node (lf 10134560903) (lf 9298276037806919712880) (lf 10134560903) (lf 10134560903)) (node (lf 12685090997) (lf 1071934784022495246) (lf 12685090997) (lf 12685090997)) (lf 8121098341) (lf 3244397)) (node (node (lf 2080579607) (lf 1112518860265586708) (lf 2080579607) (lf 2080579607)) (node (lf 68723570810909) (lf 84670985928730) (lf 68723570810909) (lf 68723570810909)) (lf 7584210993) (lf 1116991672963498036)) (node (node (lf 10551960982613777367054) (lf 135805524607056) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 15503794311) (lf 1062957271447486532) (lf 15503794311) (lf 15503794311)) (lf 16980599019) (lf 12886310976)) (node (node (lf 828759099802173576) (lf 8707709954294892953608) (lf 828759099802173576) (lf 828759099802173576)) (lf 14430150809) (lf 3293455) (lf 1080958479038808092))) (node (node (node (lf 900812293645844612) (lf 882803942382665736) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1466535) (lf 792714906867990548) (lf 1466535) (lf 1466535)) (lf 16040960235) (lf 3416479)) (node (node (lf 10268876937) (lf 1071941381091909658) (lf 10268876937) (lf 10268876937)) (node (lf 9298023808194401697964) (lf 882802290162434096) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 132507124990128) (lf 1144030862913814612)) (node (node (lf 1581209) (lf 129754385449054) (lf 1581209) (lf 1581209)) (node (lf 876623) (lf 130849266450524) (lf 876623) (lf 876623)) (lf 68727329366109) (lf 136351925076026)) (node (node (lf 7449468943) (lf 1071931485487595528) (lf 7449468943) (lf 7449468943)) (lf 6241869907) (lf 3326251) (lf 9150666010240467468316)))) (node (node (node (node (lf 1106053) (lf 864793394579767354) (lf 1106053) (lf 1106053)) (node (lf 1369155862660497448) (lf 8707556835206096961550) (lf 1369155862660497448) (lf 1369155862660497448)) (lf 15772475619) (lf 3260741)) (node (node (lf 1204243) (lf 806241099852414990) (lf 1204243) (lf 1204243)) (node (lf 12953526441) (lf 1062930883168403476) (lf 12953526441) (lf 12953526441)) (lf 139104127393965) (lf 17046790270)) (node (node (lf 102815008776339) (lf 103362079621180) (lf 102815008776339) (lf 102815008776339)) (node (lf 1581121) (lf 882808887232200764) (lf 1581121) (lf 1581121)) (lf 8121131109) (lf 109961632350236)) (node (node (lf 15369412741) (lf 7231790284410349322248) (lf 15369412741) (lf 15369412741)) (lf 1513271052884099144) (lf 70927023808625) (lf 131956697071716))) (node (node (node (lf 4630683653) (lf 9372062987713613070400) (lf 4630683653) (lf 4630683653)) (node (lf 1466419) (lf 8781532962685419290638) (lf 1466419) (lf 1466419)) (lf 16040911015) (lf 3195229)) (node (node (lf 99516339626131) (lf 806241100255068180) (lf 99516339626131) (lf 99516339626131)) (node (lf 1126003273486450842) (lf 8781496940485470027802) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 140203773452463) (lf 864783496760524840)) (node (node (lf 6241361941) (lf 1071964475467087940) (lf 6241361941) (lf 6241361941)) (node (lf 1613893) (lf 8781713131959281877052) (lf 1613893) (lf 1613893)) (lf 991351) (lf 102265856147496)) (node (node (lf 8486285992611741450374) (lf 6936768480020026228744) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 117112149942421) (lf 3211529) (lf 7084360455804573614104))) (node (node (node (lf 11208351879) (lf 135798813253640) (lf 11208351879) (lf 11208351879)) (node (lf 16443220149) (lf 1071934785230585870) (lf 16443220149) (lf 16443220149)) (lf 8120999977) (lf 3260783)) (node (node (lf 10268893319) (lf 135799619190804) (lf 10268893319) (lf 10268893319)) (node (lf 139101174472891) (lf 84670986027034) (lf 139101174472891) (lf 139101174472891)) (lf 8657969261) (lf 1026926277485690944)) (node (node (lf 10671546511) (lf 135805658841168) (lf 10671546511) (lf 10671546511)) (node (lf 15436677254) (lf 1071964472044535876) (lf 15436677254) (lf 15436677254)) (lf 17114816731) (lf 16644407416)) (node (node (lf 163834346553390) (lf 882780299929878536) (lf 163834346553390) (lf 163834346553390)) (lf 16711868617) (lf 3375385) (lf 8855274910680699322396))) (node (node (node (lf 1171595) (lf 74772965122056) (lf 1171595) (lf 1171595)) (node (lf 2023615) (lf 846758100114833428) (lf 2023615) (lf 2023615)) (lf 1941613) (lf 10470121500)) (node (node (lf 10268876937) (lf 882803945067020336) (lf 10268876937) (lf 10268876937)) (node (lf 9298023808193998979228) (lf 882802292578353200) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 958515) (lf 1144039659006836836)) (node (node (lf 1859747) (lf 16576938078) (lf 1859747) (lf 1859747)) (node (lf 1486246157188972610) (lf 130850474541148) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 139105067180221) (lf 117660629778496)) (node (node (lf 131404458762415) (lf 74775381393416) (lf 131404458762415) (lf 131404458762415)) (lf 16846119067) (lf 3375413) (lf 9372080982320913285148)))) (node (node (node (node (lf 1138823) (lf 1135012670757371968) (lf 1138823) (lf 1138823)) (node (lf 106114751783081) (lf 792711606051405838) (lf 106114751783081) (lf 106114751783081)) (lf 6778806341) (lf 3260747)) (node (node (lf 14161191059) (lf 78070694699022) (lf 14161191059) (lf 14161191059)) (node (lf 16711622809) (lf 1062930884510711828) (lf 16711622809) (lf 16711622809)) (lf 9298240007368015970476) (lf 1134990678310223896)) (node (node (lf 8043492070650799079562) (lf 135802303266876) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 11806208975238779568176) (lf 882808889648119868) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 7852564565) (lf 131951865233436)) (node (node (lf 1026919682362589316) (lf 8707529810309797806088) (lf 1026919682362589316) (lf 1026919682362589316)) (lf 14698586323) (lf 70926889590849) (lf 131956831289446))) (node (node (node (lf 1220741) (lf 9150620998433449492552) (lf 1220741) (lf 1220741)) (node (lf 417811) (lf 1062927584633421838) (lf 417811) (lf 417811)) (lf 6913040457) (lf 3162463)) (node (node (lf 6641530511650192507012) (lf 81369229582356) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 35738222026781) (lf 882790195668746266) (lf 35738222026781) (lf 35738222026781)) (lf 1144045712696983726) (lf 1134999474403246120)) (node (node (lf 12684861595) (lf 6174670899) (lf 12684861595) (lf 12684861595)) (node (lf 11953940565910645915652) (lf 107758448410692) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 2089207) (lf 126455112319016)) (node (node (lf 3825541129) (lf 792708307516522504) (lf 3825541129) (lf 3825541129)) (lf 1098995421161226388) (lf 3195149) (lf 8412471988117571960860))) (node (node (node (lf 1122313) (lf 639585917299965960) (lf 1122313) (lf 1122313)) (node (lf 417815) (lf 693635712649740308) (lf 417815) (lf 417815)) (lf 7583899689) (lf 3506547)) (node (node (lf 14429708439) (lf 846775146571595802) (lf 14429708439) (lf 14429708439)) (node (lf 139100906021021) (lf 1071941382300352538) (lf 139100906021021) (lf 139100906021021)) (lf 70926084186161) (lf 1135012668542779456)) (node (node (lf 855771350710796430) (lf 129754385449052) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 44535120437257) (lf 8590688336) (lf 44535120437257) (lf 44535120437257)) (lf 9372081034554964132026) (lf 102266661453876)) (node (node (lf 130304812916909) (lf 882780302345797640) (lf 130304812916909) (lf 130304812916909)) (lf 14295834777) (lf 3195163) (lf 8855301932278463594524))) (node (node (node (lf 2195484) (lf 135798813605896) (lf 2195484) (lf 2195484)) (node (lf 4362543157) (lf 882786896194338836) (lf 4362543157) (lf 4362543157)) (lf 132507057873125) (lf 1409091)) (node (node (lf 1515673) (lf 96763197677616) (lf 1515673) (lf 1515673)) (node (lf 8523341855) (lf 1071953475720052784) (lf 8523341855) (lf 8523341855)) (lf 2007267) (lf 1144050654123114616)) (node (node (lf 12148121763) (lf 5460875831733246869512) (lf 12148121763) (lf 12148121763)) (node (lf 1925339) (lf 1071986462277091436) (lf 1925339) (lf 1925339)) (lf 139105000063164) (lf 136352327729216)) (node (node (lf 855780697969049742) (lf 6936642382528994508814) (lf 855780697969049742) (lf 855780697969049742)) (lf 1567320846287716436) (lf 3506487) (lf 8855337967672552390696))))))
set_option maxRecDepth 524288 in
private def p22352 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc0c36d42e185c20c7c29f854d17850c7e11382e102da009400c86bf063e1af40b780c0863f009400c816d018e0f0c1c1807702de059c29d86ed0dfa1acc191831f0db612f229dc16702de009400c816d018e0e0c2cb86ef0bf61ad427184e5063e29ac10f84bc87871ab42cb86ae863f01e41e1853b063e29742688a62863f052c18f453b953a134454643c3815a02c434c431f80ee04c450242e185c2089c35f86dd0b2e1b8418f852b089e1b5a18fc6bf0dba0c7c22d86d4863f0f64012838107a20ea435c42e1844e0e0401285a30dbe14fc2a682e10d761b4c17c86e307b20f941e886ed0d3a1bc41d4828701a214ec1ce858d06221b2c35c82110a5e1b3c15e831f07851ae629f854d07060df42c686b904da144c20a854d0afa1ba42bd46e38a7e1aec2a6838306fa1b8c2c6826d0dca15f42bd86e70dd3078424e46e7803e105428983c506a91b96372852b08a21bd2371c6e5088a1be235cc54d0a7e0e0c35c42ff81562f6417f46df8b36168c11386bf0dfd1b6e0d4821f03fd1b6607e806c8da314f45eb46c58a26121420d46c1804a006434f46bf8a7a1aee14e8bd68d7316341fe86a7862212ea352c27304ca073a34bc69709e9151e29e829d0a8d1a8629e85468d3f03cc05f4697890a12340d0468f89d615ea2fdc6d101621bba125c2390576092c058868a85c30c3417045b18b6217ea17fc2390495089e11383e505fe2f721fec53f0a9a162217fc67b08c21a22140c6a50b461aa2113cbdd044e0a0434b82ff0b221a5217fc2ff0d821c042cf86e10d1e1bbc1fe80ad02da1aba1fec16d0dde1c0403c80770d5e0ff452f8a0502ce2a540a586b48d2f2f741138281004a006434b86c10e02167c370868f0d3d1a5e5ee82810b32164436f802500321a5c34fc16d01811a5e35f83d908c21b9a17fc69f0b221a82140c6750d7205b41138bdd0a6e1a9c35d86bd02ce1a1428d867b0cee1a5c33c80ab05fe0a0235dc6b902da009400c80bf0d4e1ae41138bdd004a00640b680c107b22f9c35d80610cf51a9e35c801f00321a9c1d5816d00d62f5235ec24105c60a3c297825a8d4f19ec35c822717ba1a9c35e86ef0b2e1baa35ec3d90d611aee37485970dc51ac622e8bc88d4f007c00c806b02ce05b401284610d160f645f386cd0d621a9c05f80ab179d1ae61138bdd0d0e1ade2cc86968d1f0f6423086e8844f2f74113868f0a9a14fc5e186b90d6e168c35e46b98d7214ac2bd84930d76168c36246bb88ba1b6a35cc45d08ae1bca347c54d0a7e16342c4826d095e1a3c29586d90d7610f435c46d98a562fe2347c68f07060e0401380250af6121420d851307520f44344867b08b21a32347c3d90d1219ec226868e844f089c5ee86d90df6167c2ce86da8df71bec2d186de8db31a545ee859f0d6e14fc5ff844b0a121b64257843904e6163a5fec6950b3e1a1a113c2270cf92f2623086e285c301e412185590571089e33a822717ba0b84348845d0cf50b8617082e50cf6006401280bf060e14fc00f832902ce16342c7806b0a1a2ff413e86770d0a19e407180ab179e0f445e4422797ba0c1c600828f065e089c6014c019806089c60081e298071a542ce86909803009c00c8bf497ff14fc22584570db21b5c2578415087209cc2c54bfd804e007c25784b3036d2fee295857c8503033c14046678b5e199a5fcc4570d192fde120828f04b52fd6244819e97e714ac24284310a1215ea37ec6ad0d9e01e45f982cf05861bf25f9c6ad0d9e01e401280190d3a02fc0558bf194b204c453a4bef8a5e15f25f6c52f0c6715342be431f8c660c7c2d8860c97d703cc0604be981fa01aa5f3c02700322f9a5eecbdd0d252f9e171857f090a12340ce4be58a7a14a414a854697c702bc0734be18bfa17625efc01f06a917f633785f88bef15642c64281850208e40dd85f7049916ce2d985fd04c12f7600f8bdb87a60f8c1aa4bd98bf216b42ec80e68ce7039c13086730bad2f5e292854697ab1a2c33a8025003219dc06080ad02ce2f3c33c4bd38a1a09f25e8c54d0a252f3e03c807712fe26740a589908bb714fc188858d0b1e14340f9827c8b5f16bc2ed46fd8dfa21443694bcd848614fc2ac8512979703dc0384bc980c21a22102c46908f5080e101827304092f1e0ba81b68bab19642ea458182aa054409182430566141413e457f8b0213f42bf48518486154c15b484f84860ac2305c2610ce6182a20cc5410362106421c482f905e213c2ca8850978b14c42184bc3860e1632325c29b039d16ae2d5864a8c9f193c30ac6630c292f0614b81cf177f09cc1974bbd848e03645c14bbb80ee02425dcc1b5082a10e25dbc07d042e2ed62df866b0be52ece26d8baa976319a42f44baf837a085a5d6c331084200c419e45a980fa17042d4861506792eae21084789753100c5d3c5c3174b196431c45ed8b5617b25d1c46f070917ae33585ea974307ac0444b89971217aa5cfc46b03d207525cec4c908f12e6e23484788bef09842fb86738ce617f25ccc5e90cd216f25cbc313172b15345c24b9386de07525c8c5bd171f19a42e440eb81d609f25c6c6690bb92e2e2ef8b898cd6172a5c3c6510c8a17125c2c53f0b192e0e2a081ad04f92e060be818f00552116422884d08a6202a422c43b0882203229cc1ad0871061e29c853b108905e60bc81870055) (ReplayFast.packedGroup 6 0x144a0e2c147171e30ec5908c5302622ac423481c498a7051c5c78c3b08d2314a626cb21122a24646268a9513923174539803901de01f403f8035024e04c458a8ab100f20274623811d018202fc2ae83f5077a094c28981770056013c180817098bb04dc019808098b701041a64c598756030262bc13d0d5d313659285c50ca231341024c55884e10bc289460b8c160c8219fc3af067d31365908c4d164930b601f8c2c98a7051c6278ab1038b245448c815502a22c8c0e283ed0b4e0cc458a803d00a60d9c0374c4f971a0fc4627810898a32e341f8810d189f00442d34bd787e22f5a626c569165130a601d8c28989703bc6144c4985460762623c09d023d31164e48c43805e01ea620c059187f07e45dd466d8cda2b8a61ec3f30a8930ee4e48c39808e021a60dcc1b00d503a607480f104f930de0fc8092986b011c0f780889867011c04446af813a0302337c07d00020222336c1e7011519ae2ac830d056519a60a586bb0012021a0e6c029017d07160e281cd04f9198e26b8b288cc3011c2de8b8f0111197e23481e70cbb022400581d48c932e3c322c0470c1f079c044460980b2023a2c0c0790b0116a601a85a88a8b00cc357433b86620cea19fc331067d0cf6198833c8a6f14dc2a2424984720922126c2390499180e12186028c03183c30045ef8c1217ba2f2c6090bc9174630485d08c3719ac30d46318c9218c231fc66f0cb91886337866c8c0f191430340158cc600522d3c6690b4d169633485a48c3f19a431f44fb8cc213ea30ec65f09f50dde30f83768c3718741bb45ff8c420dda2d3c61b06ed09862ff8260802b169c00a45a58b4a0052618c33106c21084018864e977300f41a44bad8a822ee2090c0790241047603c811c824701e4091412580f2049237fc3611759025603b80948b1314fc2c442b984860ae215bc243056d162e29f858a823f01e408f458f8a7e163a053c247014d096e120825a8a73150429c44398a8210e2049c0770125023e03b808e8a0f141c37f41878a6e061a32cc02f0d5d195e255840f0cae190e32c8642836f10dc0db4c2f80a603bc01c836900d930b613e80f104a602fa615c6130b6d2f7e1988bde985307240354c2780a60da407e8c25807601b2611c1f104f9196e322865a8dcf107423486e6984316142554c1f86d60d1a2dfc66b0b7d30761ad8c1698370cb40274c19807e06722dfc5bf00f9013e0278c1884670c940fb82329833014413e464f867a193c23c4c1781fa30560e480728b7718242dd4075981a01ea039c073002e01d20d1c5710805066e0d1801d0335024603b805703f602422efc66b0bbd304e01480c4982306f40334c0f8b6e303633585be9817010c1a446398c72196430b4c09825e04ec5684c078aae2e12602c57108f5300e01781bd00fa2ed410d45dd805e1772600c00503a92ffe026803900d50ad6121830b05692fe609d8b5a8cbb197427d4bf3821a003c0ec4beb854a2b3a5f3c02303392f7e01a84210b512f7620080698c6e189a033c0690002019a5ecc1e50dd5174e05986630ba52f5e04c810c8567090c1594bd581ca0302301c553056517a62f486690c052f3e12980c4979307940ea46058cb218122e3c6090b8d2f0e097807e8c6f19ac31b4bb780ee01340474a95805e01f252dc5f50c5928161b786ec8e030eac34b46ff84de144421c45dd80f616f42df86690cd617742db810900120192357c1290d5d1bf601780648bc319642f046fb807a01c237cc1ff097d1bb6376807c8def03cc1dd80c08deb15c409d847b170e01fa379c37d0de3091c122802a8ddf01ec376cb8708f51bae01781bd176d17d632285f48d2f00d434b46e982ae056413e46e780660204372cb8708f1194632286508dc7010c1a545f78a7e0c342fb46e1853a073a36fc24101720a4c12d42b184860ac22e4c0630b9219a42da46dd97fa1a4a311c62306ed1b6e30986268daf00d436ac07d0da70e54367c5c70c1218ba158c30b05611b2e03e85c100ca16e633185b88d8b07fc0da84b8855308ec15446bb87e6052c08446b98d1e01f235ac6b50cf21ae40b186768d7301e455681311611184e33586128d6b01e455680771442052c58746b38b7a01ea357c09900f6042434ecb8d0b791a5e03d833b0d1f171c30486188c1b18fc334862485c32e44043424b8c1a183c338422981ee01b2112c24b0d12089c170869d04521afc1c0802507a20ea434b8699044a009c00c853f0a9a0ff4257868f0d7214ac0d046978d3a00941c083d107520b84013801909e613d4242848d0d2e14fc2a684af0d72068234bc2e1044e1a7411486bf0d3117ee18781fe8453009c00c816d045217ec35e86968bf30634176424b844e1afc12586928b5b04c452d424b84960a34144868702de19d2125c35b0d3a0b841138025003e006435a83d50d761abc0b6822901821af40b3806d0d161a1433c86770a3202ac06780e70bb216b42fc824b17811abe34e801906fa0d6c1a382e10d5e2fcc35946af8d3a0b842cc86af06b6007c1fe84af06ad1aee35a83d50ce91ae61c18027048214bc362857a8d6f0b6c42846b586b62f7a359c4550dad1abe00c837d06b60d1c5f984550ded1a761ec83cb17bd1a3e2a6868f07f91a6634386b70d250b8617086908bf7009400c8bea85c3007c170858d87b214ee1e58354863f)) (q (ReplayFast.packedGroup 6 0x307a593c38707760d1a591c023033d2c8623481d9173201fa58ac03917952b8e02e827c95630c2c159441f883e021a539c30b0c0528962168232867f011c0314173923201ea042c68f067d01c60a5854480a3014407e805100e201345938c2480e3014407e8a2502e62c5401a8b2700a2021460a8ae3191629cc01c81e71642014c0388c8d156204c403d85bd171e2c8c647c3910296022a646c079013a02fc0bd802a991705cc58a8035164204dc1d7807b0b862e9459183ed080130565938c1500a1316604886e9176d30a607e8c28964f0da402849c980fa2466347833c8bbb11cc23885128b67026409486ba838b11ac54a85c70c4501460e285dd1392014448c8b1506c216ca592c4550f890fbe20e833c80a32c8403b805107de0164304835706aa30fc5dd814702a60f0459381f108d62c8c59284390a1e142423883f9188a2c5420683310c361902622c387070930ee235861a983300fc0604c0b872230ca48cc91500a1071651285dd1392014448a8b1506c2071248ac3871229245e1e2809f07510676014819c922b10b460540c99832096a061c0c90036030a365ca95181e1bf22eec35b06ca2c5419881c5144a2c8436585b386622c844e48ae317d229cc07981bd038a289402c802f010a244c48b803f152a17142e085f50bda16e430a833b075616cc06081e5013a0254558814707de04c42ee46cb80b230fc1f78bbb164e0f4459281e508d60d645918b290c3610cc26585850caa12b2330c6b90675071619889c9005e011c5908be914e603cc48a81c515c606f436541c58cc22c9c1988be914e600fc4e4802f010a01440ee823306f2246406083ab0d2e0cec098861115622e3c17d8147038a30ea48cc03f1392011c014809d033a2ac40dc81310dfa303c622466186622fa4539803f1392011c0178085072607bc33080890262172c5588613013a316419d491586622fa4539803f01e602140288915123210742158425067a18642e3807b02622ac403c809d018202fc1da81830a2600ac1fb805d00b60bec0aa8c2c9913054c04a4c8787ea144a63cc15305f530d601f819d0052030260dc3090c0508ce23781dd04652fa609b83af0d2d1bde02086f6975f00f463c4085810a00ec04280530db20da4042465d8b8a16f42f68b8f0cb918fe00580888c170e1c1b3842d177117665cc8b9e8a3f00f407e8c78899f0ebc19d40bb83ba02ea153cc0d00fd021604289c9005e049c4898917054e01645dd81e50a3e2c5404085c50b8217d42f685b9099e2c9c61f8ae30b670d840de86eb00ce085437e84e5050e002c024804b03a60be4305451f80b22eec0f28077005e049c0288387099e2c9c2378c3f070a2b8c1f58043085a06f4040834d0b8a170c1d585f5174a2c8410b84050982158424c44cf80b22eec0f2802f024e147c57180810b8a17d42678bae854f02144e4802f024e014451280810b7a2e3c0ee82a715c5162e021842d0699147e0ee805088db00bc1dc841f972202021d6c30d0ab2162a042c127139200bc0b98b150102170430a85b90b8a17b42fa8913122e021457185b3144a01645dd81e516420d840de833b067a019403382150a3e0eb41d7841f0016012414381d501ce11b431f85d88baf105421c45b3939205cc58a808515c6049c01780810b7a2e3c153c1e7038a30ca0ddc0e703a6175c15385b2810b049c4e4802f0102171c1988051010a28940dd8609164e054c592846b16462ac41f9862287730e4c61a43b3811e015413e4149870e010c0a4423389d612720f6c5e106ed06fe01d804d03922fa20ddcc3709d607e40b0823082e7010c0288387029310b41b2834881d711cc23883b30772144a066c3f1021902ee01d84eb039208bc119823503e603ac60d4085824e31142e086150b7216f45c789c9008e00d41988913122e0d8419e869700ca018c20e81b9037606fc0cd8b21075e29cc09e80bb156206740b98015019a039c2eb85b3029207b404240eb81f603aa642c5c700f5320e1e380e2990300ec0e48c7f80a62fa263ec175041119864e486611889307e01e83bb183d31ee296857c98f30d9c029806c98ef02640968108856b157415a4c75971e021a639c1b9042d14c629883be811b2e2c0464c7180a600aa637c3cf06a931b60f38c6d0b960222636c5eb08d2079c30d8c6b80260752634c4690c35319e615833c98cb312c0ea4c6387560d1a626c04f00d5312e2f78622964b0e3c5914663826201fa028cb250cc601425e4c45108a601921f7c3ed16450bee09e8c4680a32c840288a2505f60db41b78c4d02a62ac4098805900fe054c55881470b8a16f42f68b8d0212003c5e48bba85f701445128b2105f6051c0a98ab102620fbc255c5bd00fd0fbe5908131164a11a462742fb964a2c840288a2505f62b8c5db89c90dd6079404a805914490bee61b8b2705f6317453983ef0102049c0988ab1013a311c08e855d012611ee0fa82b287df00b401789c9009a312a17dc4671226245c2e285c70ca2196c2f6847b08f215942b7809303ca12ac254841303aa075c00982fb0c460fbc27d83f10c020aa2630c05918bf079404a405180a207161c88b2280a32c8448a8919189a071462e8a9514e6272401c807f024e04c4558807902aa054404e8c2d00a219b60ba802a838b051c59285bd171e07143364c53876e) (q (ReplayFast.packedGroup 6 0x4d44e5454b8b1e17dc18382f28a2b145429b4321870601dc36282028513171403e424b85121454160854b0642092c2ba42858a360a12154c54b0551359e188858e9acb0c2415c4d63945a052c59a45b7861212f2170c2e11885075e5d88b8d03ae074c1ba800f021904261f881090d3a01fa032c02f008e16dc0324c7589d631d26b0c41d02e5357e2738396852b0a5412d460581020b4c30285c28d5b0e0c1be81dd093d0a0614086ac9abb19ec22e8692976b08645da8080845300e41144c2581fa30926adc5270a8d30960298c248c8b04ec03f4373871a011c0de83728b5f31742de8b8f07221912073c5af01cd356602c802a9aaf0f1c6aac43704f9202e1c8880a8be3183c2f882169a930d8c1cb44ad83ce085a253c0590c5a12b432d8375094d20a61f88d4880d301a42014063986606940238087005e018c06782fd1051354e04e8c8e997332e454a4be7802e2f9a6a8c02308320d5a6a7c05306ad35361b185e3871a011c1cb85bb00c90dce1b18371872e16ec37e401186e200441b98d49054a178c6a5c5ed03b1352615281330219351e0508151023d351612a81989a87070c0ba8198821304c40844d41974e01fa69fc1c9046934f621584250a25195e0478bbb028e079432b4d3b99ca3172256c62d0c4a196c30f840f0816051c1e0809506b2079421984ac9a73058c3044d3787120e6269ac32b09e534ce1c5838916a133061bc8cc09a6300f41a54d2f8ae2119c3774d2d82ea30b2695c38b098e0e62694c4e70735349e1c583968ce30d743388d068bc311a415283770bfe17842f6810d001e337a630cb8d1762042c0e9814718c13496018835f0675348e01a833a868b2eb41a24d2182a61822642c4030c7b321431e4327864e071c11a4ced99da01fa68fc389151a0e2c54e4be385062f8a142c2850a6d1f4e01787d295c7016c5714d0f813a306213cc279039d32fe33485bc98270d7c023838d0b7a17045c785b90112021c0328d0f019e0bf40d28829851619ca3eec12f0cd11f4e023838d197e018a3d8c03f182606821d8c39d076118ae315839481631f4c05880ad0f611ede31387b68da71b4c03d47b989d20e6a3d8c0ab105102c605887b08f6f0d741ca40b18f6e02c43dc47db80b20d523ecc7d90fb60ce43ee4d1d89c60e6a68dc7210e36115c3864d1986be0e52591c0171645345e1c584d5072d30e61c68c389563048c558811e9a2b00fc0628d138052067a381c7030e2202bc38c4c3986ba0e5a3e9c7b10fa602bc3ed480f871a0e52405c14b1871146628c85369003203c40087c7057a1f2a400c80f057e0b0c40847fd9016200422187fc98eb07746654817808e31d4032480f8f92203c16488169037344c40f8815057a206a689cd13102e0b144084d1385820b2c40740d781aa057a069c0d701a600aa688c33d0db60e52687c35f0062018a686c03500f9342e1c680888b93011c2e480889a130d741b1886e8cd32e345c783910cd1341e2108d0586ba0cf2681c98513b201c44cb4173806a05ca680c0db005533fe26d84e7168120fe1c683968ce31b6c1cb45b18b6219c23f5c44b0fd5202e22e8447107d1116222845b08be202a330c0350cc133f62a0853f097133ee0238064991f00fc05f45a9866216a2618c35f18611aee6478b8b0d7532ae01f80c3018209046554cf98b7a01f267bc4670716169a67ac4e107310b8602382e099e70e6c23c835b083a0d2a208c14707821042678c2a3021533be09b8c5d19db2e9c200461b87da0e2430d43cd879a0d52675c30f040133866068b8f19c201ea674c585081d2f5e195823081672f5c05982c5080931de1f88c768c7318e42004ce782a6023a672c6cf073103d607a8251017d338e2e285cf00fa3386000808699bf11a40ec4cdd8db60cea66dc131094700d403d449b89360dec2514cd9836a10e22a7c54f0aa20e1266bc04106ca2c9a66ac01700460682669c1fd19a305640494ccf87da17fa666c0591775199e28c80e70cce14da618c6ff186218541b78629072d332e237849e99930fb42014cc789d612ea662c36f08f1330e1c584cd072d327664e8c4699830dfc24e4c53877a314a65fc5bb072903b607f80ed04f931d663a85b4989317ac60684690c3601f41f580051892048a082c5eb181a11a430d807f00fa041400281d8997b1af40cd4cbb802a170265ccb91077118be63a86248ba3174431745bb8b7618ba65bc147186d0d3621681dd069a03ac24e422b885a127202bcc3f00ae08aa65ac02f08f22e1e5c3807c99671b3c03e422b986e07e4374832d038e08aa658c03300f932be1cb82a7854e189a2f8cb8f0be1193e198842109b6193a656c46f097932ae04d827c99530eec0624bff81ee2ffa653c02b016e0682652c1b9045d328e2dd806497ab00c419d806307562f5264bc3bb192d32860f381d2993f11a40ea4a73824629cc08f4ba187262e8264ec30b0245133e01b84ce993711ac2544c9988720d4a211c3f707ea108c2148512992f0d941a34b9d88ce2e7264ac38f0b4d2ece2348bb29847023c6118bba99270a4c12d4c9183f607f413e4c23861e308a646c1e5177516de2db8c8b981a310a5e7c5c10c2a1bfa300c183005513ee30084fa81f303e45e74c15878e09f2512c387144918c6021837907ee0fd462a834c8c3b18c430e4bcb870e) (ReplayFast.packedGroup 6 0x1f42e2860705a604d409788c318f2239a409ccc1102624fc34e85d317d1204e24d8cc110b2217c34e85d3102623c440c88d8902708e409f815318f2048445a88d505b613a4409485f893623fc4b3881989d208ec11c881305b6206242ccb99002a227c00a8b99114600545cc885910be22b444c835f06621a742e9813b1122223434b809d027a30661d580f31831181609d8604915b2e6400a885910be00d419888ad09d622ac44f838b0b6a189c3128c0d0c2601ec692846b0b4e0fec45143df991e0f7c06348ad9732005444f8239114622b42e984e3111a09543b24b9997323332663cce500f532ee2ae83849943093c0cd4c3985de04fc15c4bcf85720bb21d9c6e9076503760fc846f179e30fc25e822f0462024c06e8313052e2e0a06fc54301be09f2610c38f18412316196823490b3005461c889f1872216445585b50c4e17ac4624859802a216411b80ba992f16143d34c39809a2eec5ccc1e5047608f401a807d1732074a5f4c8e318f222fa5eac33d0db62cea337c2550335152e1fe854a8ccf0e34337410982620422125c59f049501c61f98070851b0a3433347fd8712333a1b9c4e706e500460098010888b11143fe4bcf83f2331a5e5c33117d12ca601d8d4292e7010464b48ab88ca22aa4a8c46b03b11eb63d587830b3e1eb2475c8eb072d0a262738c38819303240cd4015802a00d4198823f047a01f42de85a5008e0a2443b48c588d62312489c07d17320762475c6db067923462e2846b1a95231611d823d03b10a260298c29002a23fc01a8b29051121ee181820690e300d41ae886789ce215e659883e8f6f0d7419e86db198516d61ae8cc280db0fb42064015802a01b42e988be80db01b423283930ba6231423583310c361eda207c60d081d005661780150ba622fc4388862802b16d40368465006a0cc411f823d002916d634e8867027a03cc43d83ed0b6a21ac09d84a30b862e9420083ab1a1d16d609e809d00f2215c11b8b1f01ed005602380150b9a0ee207bc03f11a103d607480be80db00d42e9869d00da03d42da88b301ee23ac1ae8b3b0c4e303430984a30676049c09d83ab0186095446e45b580da00d42e985b5118a0d746598b3a8b6b03d403685b512c60eac48980450451244e01a8331047e08f42d2861106ba0cea07ac06d10e21a742e9886301ea219a438c38d006a0cc411f823d008e16943128d1881eb01b419880f50276248c2518047181a21ec3138ca081eb16d401a8331047e08f407a813d013a011c4388b1f10d521c611b8045008e215c1aa8357078e10dc616406d8d3a174c2da8035066208fc11e88bf11c602744a881270276244c58f806d10e2011c07a406d90ba08dc01c806c92a3174c45f85b50662248c0228047045221c234ec13119b61a744a845b592e60da409d8131026e049c1ad8035066208fc11e8bcb0b4a16d43088625101e22fc4718871013a00fc5ea4bcb86b6011c438886310d621ec0798b3b0c4e184c69183ab12f30954061497386b60cc41b489230946011c60688710c4e2cec43d4963807203bc62b4951847e08ec0664923847e08f401a8cbb09451a9e35384b888cb11944a840f58b4a33e2036c0ef01ea013c03645d3806a08fc11c8c5d075e174a477c03f1a89021601a808518b919c626c867091a3095433685e981d2323a232c5e9047211946068cb100fe23444b1813b1246221612a874a88cb189c2328979071a13641cc45ff871a35b2232c38d047608f4442846506fe07642f685c519c632c403e807f028e23440038127188e17fc08188ee910b22142f48bcb12e62f3a442c4c1107e0d8c1ae88850a3e24d24b9c387126a25cc650c35d16752f3e2e08615093a10742168935006a3412594c5ed16512f2e65888d100fa2a5401a8885179624d22e9c1370ba61702597c3310d2d17a62f48962920f0d9c5dc45e9965e241c11d823d03b60774491897919be17a411d8239027615c41694b2f965217b42e28b2f166b000403e4b2f965217b42e7860f071a2542594c23b047a328258fc13f0556055408e4a7d87da33ba4e9c5c718b903ae5948bcf01d6189c59a46af9a8e09f2075cb2f181a03ac4e98c5d14fa03bc3578baf163d2ae60778bae8d5f03ac4e98c0d18ba29f401c86130946336c691812715720eac3574d6f806a16fa36cc04d0db135b626c8396979f03ac4e9835d0a3e2c7a32fc625171e189c2f5865e81d703ac58f8361179e2ca26b5cb9110152f3e0758b1f006232cc59acb3516770e241ca4b398062304c03e4aeb80622722493c031179e01f2492c361037a186437f475186c61e12075c75106b601440758b39005e13644928aeb124e2cec652c38b164f32cc1cb4a2d83ca3292493c07d181a189c41f8c411459249626c86eb06e607946668a2c8ea3014401780eb167213641b1878509ea01f43a88c0d043a189c666883f145911ee1fb809308f635a2315cb8f0c1d162e2008389174a18aa075cb2f0b160d94075804114fa317460686271ad503ae1c38927124a0d1c59383ab01d629f41c283eb19dd35ae0288b351ac70e241b183948b1701dc03c8a2d1572011c0988c430b7a2e3c6b142b5870e162a08dc11b0569358e0418b351ac6328e1c880869727079c5c9860e8c33328c30c4c1b87da325216ec2dd183535a604e811c8cdb017433646c5826e)))) (q (q (ReplayFast.packedGroup 6 0x18f46d7c56d199135e61c58a4e8ce711ac6bc42fd819e0bf43394dad813a36ae09e80be9b5333ec20e8c668db71b6c19e470182621c02516c83f098233ec5168c329b4f13446934da3860e12f26c1c1f31b45352e1238d4a842b076c01a83371b42360c0938214988f05046234d79806a35e26d2c241048a06626d1c1f704f9343e1208d0e9b4300fc12a8d8311de00a40bb8bc5018d367e20e85a49b3b04ec0978ac68d6716a409d86b29b1b04f46c645a583b616926cdc3890c4136660f78c209b2f0e442d34bab86c227a25c3c6b917be0d6c01a8c17124e2e1c5d54c9383b608b2299c533192510165d2840483db0fcc0f685b2975711a44f484d7175530a60e48be7185136566c780ea9b27284c0948a029b2300a400e80c69b1f04d409d8a9a9b1b02746164d8b898a119c6c4c56b026a1bba6c3c25315c536160ed8050981f2a54607833e9b07076c3374d818756315a652c32b1949355e1aa8d5706ad22160ed88848ce300d41c686709aff0b2c3a546b9806a1ae401a8d069afb00fc62b4d7b88ce131c23c4d79872635de0f7865d8cba01f26bac2d1024918fe03e85c50b7a17b45c7863f193d337666e83969a5f03cc0e64d25979625fa652c1db0469246609d8d2e83af0a9409781d70d65238e4d083af13dd22d612a88b491bb04a403d4287898e329210ac081083a24620ddcd2503762bf410a8a6b00b22f7c1ad822911b9085669281bb15fa2f7c46e8bb715f6051c0a98c3d154d06ee6a28d25199e27944a68949006a238c0de807d0b8a170433085f50bda16e41d580670dfa03940058049009635cc547803f18ae2b2c66681e5042a0a1c0dd4d7397962d6a16bc30105ae180a6b8c1371adb15a437740f9807e03e25f4c04d17d1357e0bb802a9a9709040624d45806a01f4468c8d10b891f9e22b87e69a4b0d746924d43849e0a8264ac38b192934966928bdf1a86138c5894d438c420e245854d0587163412692c03509ce32cc1cd4d0f851e09f2667c369199d34161c48b7899f300d43384b11899a2c42675c03500fa1b3c11c48b380b20d5c66681b51165338e12880c2999f00ec36c4605871e1812650c947128a1ba264ac4670951321e0a38608851b033c1464c5f84a6030a62cc2a50e25193e234864e985716a43124c238c4e2cea5f4c0fb18b125e60a1897885a72e1425f40fb807603ec1694bb386060cba5ccc46718352cb6183858e8c3b136461843b1886e0d621cec39d0c3a0ec255bc0c712cf00a40d0493f8bd6327a491c241048a067a48dca5b042d244e22b87a292071e8c225879e91ff090412285030a2210c40cf45e18282048a06ac0d504f904ce1f881330bc123ce1848200914711ac45148f180520662473c1fd0125238e1b089e491bb0d844dd48d18ca22eca45fc1e5199922e60508124916b02740a08c8e916718246758ccc914707a4254489f80ee013401d86f0860b07d40498305046118060cb8600833b006c0ce4899848209140d04895838e094c0cd4891806a04c431e888d87e204c4201488584aa050c43bc32b05ed0dfe1bc837f093d21ae01f886b033633540d081c1038e056412283b290d70904129815780b218240ab8c2290c715042a1805906b1217e0a9812090bb2174097813b15a9217655b8131165918e61d78639099d216601a812f054a2344040415983ea056404a481387e20fb44d7469d87160e245b740dd83f2334c23784eb097a03742868b848c4300d459346078a820d62302c3f30b4d179e12a87b10336174e07281b900cd08860cd8cd504422eea2d4c3ed08d632522d2c1c7194115ce1f883ed15910ce6201840706da0ce41ca44f98482090c17a44f7848e090c09140d981b20354647414f86be00fc0cd81a1037200a464780c701ca0eac0338c2b1a49005600a8b99113e13dc00a8b99029e077444a44f7806a01f46068627116a0dbc11cc35d1abd053e00a814f04722264451813b0d3a174c448888d027a1c3a11cc015029e228c00a814f0472174c442888c85a7072c035425d813a050401f8255018d053e0a7825d0856109449f885d046e1a742e988e3117e31e4168c3f7190d097e026822884bb0d740a7841d0b5108fe1fa8d3c847b10741ae85a8829f22cc0a78051127e181434e85d30ac2238c45f88ad18f1053e45988130982216442f814f0d3a08f446e86050ada23c211ec5d309820cc40a9823d117204ec4918045012a2edc0f286eb10c508f60a9803518f204f404e837906fe2edc25085610c0a21ac1af8c191185053e00a825f047e13e412e84f7047608e423b8035123601f42e285bd0c0e2e3411e88e7025e041c08682d305a20fcc18e814f0ae618842f3423d806a0cc411e823f00fa16f42d280450982054c5db809517b221da42fc03511e623fc09d885f00f5230e19d86db8db60e6a459c813098208fc11d823d006a0cc4459893f0d3a238c0a989129167240c4b388c30d3a174c45948c3847e08ec01a88e7118604a403d85bd181a2e34313810d06da0e624b3c153047e08ec11e80350662244e03e85c50b7a17b42d281d3008a317a481c143007e095446cc1a111ab00a40798c8e916b08ec11e8035122522b61bc837f0941217e60689031033189c69b48139982126c2b0881310321a742e98605117231e446e4605847608e401a8604903308ec11c80351236) (q (ReplayFast.packedGroup 6 0xd6c6848681009a339c114893111c222ec61e8147176d1a06684820b04de09b444e81ff03ce1a0401d8c70905310cc45140c9815601140644237964e0e2449840c9846e03246584237917608dc1208247000600bc43780ef191e049c0a1813d00fe243c49688e1105216f234bcd1709aa189c59385eb067300145cf4239871a30ca11bc07d019330343138b3b126102ae02f80ab006a1a5c1ae80c9179608e403e8237048a09046db81dd034200fc432885b1826223a11cc05f01561a5c1ae80c91796091412081dd0342037401f88d3006a2532064c33900be02ac34b823906ba21e401a850304c6091403e85c1181a16e43138cc312ca077406480dd037233ec452433980be36dc055423986ba00d411c812700f6303431385c3174a077c121824106560bbc2b0833912d2138c6d3883f12ca03744464339806a01ec2e08615067a303431385c3174a0ce2366cdb71a111a5e02f80ab008a107401a8db71a12272211cc24304820cac0ef82ec815702ac27380ab09c62422055c0ab00be08e41378263039e1a5c364c245048200fc0cf46978d2e09bc13181cf06ba09141218241007e06640f0848909261d943b687a5058a226c34dc03510ad1a5e01f8d58847302ac34b835d04721a6c1b986c91b36231a364cbcb199a229211cc239164e0e2443e469b86ba079434b86eb10ca2f2c43c469786ba22dc5e58900847300c401b8864815700ec02f80ab0472227c44b4239847201e4638423989ce0d7401a8245048201f459385c50b7a17042f68b8d0c2a0cf420e81a103c2227c44d8893025e0bf2055c241048e02ac07780bf1a96049c1d5833106ba1a5a055c35d04de020c13681ff0662090463882390d920da407e86cd0d3602bc05586968d93079c45b423998e20da4364405f808a24cc02f88810c923704022893300be220432488a9071a24140f38dcb047119260df81ba80bf017c1c4896e80bf0114499864900be049c2518c0d0c4e3462324c90503762a5445485bd071a192202fc04512660d7c02f8243048e053c4658dcd11d9232e1218271124204bc62c42718486090419581db05d901166dd804511da3494137826d04c609c44af88cb119e04b462e85bd0cd225ba465c04301e632a2022c8cb1b76010c03c8c7111020914123802b008a34941c6826f04da098c1388243024e04f4467895f188616f45c78087028e04944b7836506f2318c53e48cb9b76010c03c8245048e00ac0228d25071a090c08e84f7028e0de44af80870b96303462e8973119536ee021860b1b4b09bc1318da51ba607740e74d25808636ec6e888a91a4a182c4304d2586c6017c44b826f04c6091412381cf037a19ec69286ca9ba70914120842d033d37460218d59848a091c6ac4dc584de098c1228dc49b77010c12282471b76356603b8d589b77010c6dd88a8911b090c12081df06560bbc17688a50ac204fc44688929b9f116422988569b9b054c08e46f180ee1bc26e5c6270c4a30345c786669b9307841774dc7808607846d24dc58482073c0cc4dc38ec21da416287809b830d741f74dbf805e0d8c26c8b2699c3189c67086249b7b18946954dbb83ba36926dcc1ef08d619724a6c38b129936de0ee8b389b4b0914120842d034128b6017838d0b7a17046068b8f0b72189c5164b3983922ce2654c241048e32a26b9c3630da700cc3694c71848a091c63846f1809a1bc2692c0450055216601a808110b216f40078829971a20a2672c35d13b1178604e82ad0bc131560528c54882f105c21c4287805e0a1a607c6e500fd07360e688ee97f3133469d4bf19b4a077447f4bdf807a0dac36c46f1807a1bc25e9c1471879191e2f28646919f233c465827c967300ec6d24a7982522aca4b0ca79026e36ea4aecbf1025e04ec52f494d899a2c9a4a4c50517a5232616587d0907b339403e480f82860954176410b84aa042a380c445108220f422587fe8bcf1c7c38a859b0e49042e01f8700820f041c085800f06ea07621f7cc81029d085610a812f02762b4a10acab502622caa0a7c21517be00d403e85c10b72185419e88c9029e085401f8bdf07de02a401a807d0b82185419e85e70b7216f45c68b8f0b8a17b433083ab101e27944a68949181e33ec07281a518ae0bf4565480f806a01f46068627101d0fbe054803500fa170430a833d0bce04ec1f789ed12c2257460945e780fa17042dc89cf1672014210acbdf006a28fc03e8c0d0c4e2cec526414f829e072410a85e7006a072465284c110ae2f7c6b98a8e829f179c0ed8bdf006a01f40a785c10b72185419e88c991922f2c6dc8b5b1673011c5e48856919323244cf45e797be179c0e482151671179e5ef81db131a00d403e86610b820eac2dc8615067a10742f38b3994122f2c5234ab7838e070413e4701867a0cec20e83ab156d0fbe5fc8050829f2f7c19b8143167236840dc814f13ca2d6c032813101e622d4565414f866e050c59c825517be00d4198814f13da03cc45a80c30e0226c20a7cdb707de053a59cc1c91b4123366928988851708b4133828a9193232454788cd167136ee09a8b2a94f329e409d8a969b73267c5e589ec9b6f1854314880e9b6b02b419d4db1826219a217ec2a51b610a2e1328208834b0a2c0238c33010e069417e4db3813a04f409145818b02047a6d8c36d06de2fca31ec0350276) (ReplayFast.packedGroup 6 0x1fda222c44d0e02111422484611011110e22386b50f82110c3e146b588ba1faa223c7c50fde111c3f6465f888e1e82226c701088a2134226880c8cb304d44ae43478f7a115c3f2425f84be21144258347109118ae18082b28b53119c37a41a78356069a29bcae50a6e2b840e18c27136e16a453380f300820eec62b80510c562a8a2d4c051184e26dc0e183ed0b5228641c8889a8b53309c4db8609028e054c32c8aa28a6f309c0e18ae500a226dc1af838900621b4c5338d1901e6189c60686130bde348c55183ab1af91466018839100ca2f2c03d80638b8216e42de8b8f00c5145e07e836900e514562b48cc8882b0e3432f8cf4868717ac63481e90026327a142c721050a1c6c28b8536850b1c841a18284834f069c0154343831a1c342d4872108c2112c38b871d082a14641a18bc5090a145439145198e42146438c45a98e421c7c2d4845d0e1916a6390818d050b0a1438844ab866216a2200c2ad0abd0dae287850907f10d1e223880684bf097c1a38805087a20221a3c4570896211a12fc45d0886113c40141fd808e00c449240ef86f6194a01ccb0f161207f453789090d6a242c01c813111b900e6153825f16022c241c483ed03fa29bc01c8aad013a01fc2e18ba508020eac4b189c51a321bdc57b4039807203bc510425f807228840fe8a6f027a2ab4077c669095500e60fe8a6f068e271401c8b01161203bc12f8baf06b60dac57b48df82a62eda1a3c02f11be2c4c65983471601237e0fe8a6f11be335c57b48df96020e2436bc35f0dad2376556813b013a03ac58f80f691a730ec313485399ee36f21b5c03503fa29bc59d8627181a184c66d833b1b022ab21a3c4d91a6d07f65848b0f10a607f457b8b0118ba3034313836b007a29f41a38d36919f16cc5c5880a90a7214c58446d3826e1b4a429cb0110a62c044e2889b826e35ca40ac1371029214e1c48b0e902b0e246b9464798ee191c036434787560d1c1c384d9162507f6584889b184a199c4e2409583fa0252408c5ef026232fa166c2cd103e0b3c40842cd859a0b2440a483384820a4413e482f8b2620bc42988328b27160c2c948cb80863692193c03311b90be60ed832682af218c0ab424b85f2092a1eec42507b9231e14c86a08ddf027464e45238a461bba433c0451295195e1c7865681ef050c07b44a7871e129a1a6c38706991bee01f8ca6829f053c02846bb8b7218545e4833c8aab15541c2469b86c20fba333c361179518be04c812d03ce1aea0a7c62f139e2cac0e1814f156a18ae3338734829f18bc4e781c3029e2c6c3158c430ccf30343138d628c5f053c28f8b1a8c572584144c04101e60eec62b414f8c56273c1af8289029e18bc6208b368c5f070c31589cf06be0cc45958c2b167518ae324835d07de2ba401a88671455182e1c680470c5e3462144cae900a206ec5158289008e0e3431586248123024466983b28b77131c64a453b99da171460683ab0ca2189c6794287800200145c941c3850e03f40e18baf1631070e0e18b33050e247c48e853b17d228a229dc05106ba1a6c02884e301d5070e14381c319022b9a0e1c2870b762c6430582870b762c641b3805300a22cc40e186fb0a7635ec20e88c68a770a1c32985c719622c5453b41c3850e16ec58c8b3106ce129402881c30a7610742eb8b9d015619343298a29171e171c0f586668a770a1c2dd8b1906ce014c29d8d30918f31bc69845bb806a014426a838b06ba2c9a1eec177086a0f7219fc3970b760cfa2ffc3630bfd22de235885a850f0a1c45b89cd00a20d8c028802f00fa2b9c4638a2903ba28b2463c051005e01f460686271882330c599428780a22cc426c8051166227344638b33050e0d8c02848c7939a01441b18051116e2b9c4e6802f10ae310451448b780a2273445b8373112628a245bc4e700a1101e1d78406915f1a9c0ff48a989721a9c60348a5991a1baa44dc35b1795224e5ec8ccc911b0d84608488189622eb243ec3af19dd21b609b8ba918b921565528af10296286a00ec023003a01ba41ac853105e20c642988548b27164c41788531061164e2cb859b0b2620d242ac5a110a9214e2d1859910a520c62cb85911061214e2cf8852896b087c14b8bb2882f12d40da84168bc30fdc2f0463f83ce18fa42dc03506620fc42d385bd0bdd20fe1bd86228e6b04c462146ef850602bc12646cd807e09540d044718b221e021eec47108350f361ee83cc8d0324fc2e545ef826201ea06dc3a501b6029a2f2c047194508463a0873904221cd21bdc5e50bde2fca138c37b06f20c1c180855e820b017c082835b182e3422082c0450086307426c836310f20414436822988d21bd2082c045048a090c120832b04e2076c407812703421b9c432410386ce305a02fc05f0d02040c41f8627071a01141238229020a032446f468189b20112114c04508d20e34123883f0dea189c08280c911d1017e0228469115e1374081889b0ad6017c09d88a480bf011410286530b8e17bc3778c43000a00cc4308cdf111e0a9402f88928207011423b850d0a06090c120832b03b615ec1774101871a03242e5846900fa01fc0028001000e021c08081031896337a082cc0d071a01f403f8007024e3122064cc0d00fa001c08240ab80b20d5a02fc0390482091c0778daa808b011402f80ab019208a436688f68453))) (q (ReplayFast.packedGroup 6 0x4a409b86f30c422af2379c1490de30d8c09b80a9100e1364094813700662c9c372c38915a11b1e240849107091aee35d881f0b22207235dc5990b2a208a2eac8271042167c41244cf83c21b321ffc3ed0ad20ffa059c52f04b5026604c83f1075e133c3088617171a17545d280b28b9f0f7448b85128b9b0fb46cb458b87da162a210c467071a07bc32e80050002108464f45bf8b7e2e7202fc3b90b9e196c2e6802f008e11ac0f7839306c2017c35d84a888f731e40a9813d08f51b0e3ea80af0f651ad60de8d4c8ca70e941ac464d874634f2324c1cf17cd171e0188c6719f514a613282068a47017421b83568a1b11a46024339867201f2182cbbb00aa08bc1828ab68a0f1c3438f82130e29140e1838c0681ab0c3c06a42498a3a0b2c12442f18a462f845f1429585d22fba0d5c529052903860708d0082f306ac0bc424386c6330a082c38b09a20e62080c10104860904329832b0a0e171c081810510de24b417888bb026e00bc2b0864c85e30404329832b0c92143428182430482050c2bd82f08ca7040c2e3892d0c9224cc082886f121e15c4017813b0c9b088c49846498206171c23b85f3808a24a22e3c5c7008a17cc4508d59007e230413782631a4218244728147187a32822f9c5f30b8e01141b0810110ce0774324803f11822f2c4a046498062040c0808bf1113206e46d445f3820a171c3e245f188ce0e4c31145c7970e0402082c103020236dc0e4803b11fd040e08081030209088e1f68c84843b2e442f241058202087402188cb020a219c4398941114211a40238a950b8a170432885b9044611e426b89588a0f076c1774223805e10745e488990dea361210ec10100b230fc283410191fa011408084d910d20d8c0178c3110ae23dc6e88896820323f402284771092136408042018b2620d441c405f80620d841dc85cb0b9a184c2dc85c7067901362f888670402017c026821d008a01440ef8243048208842428d3505dd087615d805f04021434281824304823334111821d0afa206a2f8c477009a13b2283c507050f0d94055405f8be222842f9805f040213040f7846b1b6e072459c8867050e076c20e805108f219345d881d5000a24644a045f38402017c2f888a110e600bc2f9804d04de09b410481ef0e9117ce1c981dd0d6a219a2f8c1050401017e026805f0be2221a02fc04d12a601141008b87126e37441b1805e8be301344a9804508ee0804105884b0209171e2208cfa8b7f19343298b8f0b8e2cd45d0423782be05c2100c201046e09bc131889f039d08de11b88fd009a254c10081b909822284218c1eb072617c410b8367800216fc2f942878076248a100c2870402013411b81bd10e610c42774237809a08da143c04d11fa08de022847709dd0806026826f04da098c2788477008a254c47e8959040207a43fc81e1065e014418e87fa809b13040268367046e22841438389114d0a1e029804519f2227401e86f3120e10745cd86530b8e32c460f888e846f08dc260804d06ce1924137826d041607fc143464983ce01141c684690c7e001400081d508432e24685428780a6079c121803b18e21bcc03c86c30d8e2394152805103c2219c143841d0842241c4944367846e01342608367008a1f143de86ea86cf08dc02684c106ce1ef4375887286cf1304026823704c609bc10581cf06ce2184324828686cf0d8c54a802f06e6171459386f10ca2331211bc04d09820d9c11b88fd112e21a41c6851186c61f0a11bc367046e013426088670a221b94439892712511b96684805e8a23219c082895910e611a40178a950a221bb21b3c23710ce01342608101007607240818bf0820323f444b838d19f223dc01e805306ce31c43798bb900f2107446d84690dca0402143cb9b0c9a194c5c78bb10b8e0a1c03e4649883a1084324886e8de31074210889d0c93010c491404d809a08dc62081bb1ba223da288c5c50ad61944021805108f2076c20e8898846f11dc275804511f90136260823708ee013444987c4809b11dc02284c1009a1bc4494803500fa17142fa8431191a085a218c245048206e401d8bf5033108de10584c110ce06ec11b804d0de2192446f8bb7177623840a3893103ca0e2461e80c9117617cc6398bfe846f144428182371ba210c211bc26304de082c0e781bb124600b402189291a1208da21ec7430e7e10f439e484b837e2122324c6490de224a2424c6490de223da3e2c04510e518361c685f0881b0e241cc860d08191f0e0178b268f7b079c45047718ece0af43b84063808e0e3403e80630d95117e4de81371325116e22d87c50fca117c3f7445b90921ef422d87c29093118422e87e28e8f16443a34847860e2e12422c4df09ba2be2406cb47026e2a0a3a9c7570ea6115c399480986be1b6a403ca9702522b4a19fc38d067d20161c0802a83db0e440f64803826204a454d47f786fa0e0c250462186be18820d3c37d034d1fd639187250b221c823dfc7bf0f8a113c3e147e98fde114c3f44347868e1fd422c8b248feb1fa423087be8fe31e6c3d484550f110d1e1a387e08fdb05dc28947eb935a04bc4e547c1827614da3d0cc0903851c6604781fe83670c0c0d98d0e876301741d84447888e16742c887f28cb319644ae813714f11c061c986b588ce35da226c13714e111263ac82c70e99111e3f887f50b2e) (q (ReplayFast.packedGroup 6 0xaa457c8af097514062a785010af9108e03c8423070921a627288688e7b077406e465f9206117432f46198e821cf42278742867b00c430c833c845711bc0f0822a920b10844f748e981e623a2480c9950276266a47fc079013a082c081804303b609542f08d5f084e335247ecc0d0cc523de11e87eb82621faa476c131047913ee07984fa8f67076c6d044fb827604c4476441b84aa050c64742a989f60aa20bbc42702ee106a2f0c5e118a609721dec2b5077a0edc2ee8387085a1eca476caa5116a14da05dc4eb08de33f405d48e9877625e23dec1430f79238609f82ad0241237e00d8d128dcb11ac37248dd828e0fc42a248db83be2f5a40ccb8f0349186e30d88189133306c44c48d5827636ba451c137133911d64518a4680d30fb40348d36883711d420d48c989b22c42334c669167522f662f8caa91772f941f4466f83c219ba45cc53f013a35d43358bcd04ba0e7c62348a7862632b2451c1bb1691227e53484e9151114ee29d807e913b13ac0ef857719951ece0f087b3094122663128d36912f138459348939a2e189c19ccc0d0bd60ce2447c1e503ad0dee6608a7281ab0dec06a488794b60e62334c6690c4921e6082856d00d10ade2ae82b682670044099486f8caa228a434c31d0435068e09d81a28a0314041fc4865981a189c1214861813a01040154859827a35a2426c14b072204c420f484b98a21892424c35d1a3920e657881bb143d20d62ca85990f510b3e167875885870b14161872290631db438f82c30ec9155660385551709209e1b18d28904b244c3cb4823806602b40404249859609222d8cb3b095618922bac1a9097514761358277065d092628e82490b6215d2410c52f0a2520360f481ef143909e61348278869b20341a647fb8b361fea40fc0331b15207601a833c901b36dc46548098a4a231a403c0331b111ff60198d70869b010c1a647fb898220c23fcc12f10b102ee6db80ba851f0c0414782d5065d1fb6292854d0af51ed61818da28e930c0c0ff46f9819e0bc2317c051054a2aea311c62f03de07a450d461784ce2efa124c27f0491172607980c4820f0a940834541805e1722240c2bd01d504ae2a0827704f614fc37c4037825600da04cc0f3116900de01b8098832305fc0c8802a88631f1c46487ca847f08fc55841cd807e09540f081430399101e018835f17a909b62c38cac847f091c0528d3c805b054445c4017807e00b42168561080e005c30b8b4c802f10b401f802d0ac210c420e842d0076005c1ad8623047e189c68e423f892210b401f803b0032120460686370e9209b449789d718860e142958551047d1d26406873b98862762136c03f003210b424084910ac233242958137027609b453883850aee08fa203c01706b6101a326c33d0c2a18a436d8d290b5b138c01c452b815a16b454044b987a20d62136c92f026e22f200bc03f007609b425c852b06c2219400b452b807e10b445d8016897309b401d841d09720d843da8016897300b400c842d090212442b08017070a24b41f5864c84db09b401f802d085a15842038431967a29fc2188b3e880f107401689c884db00fc01d818f005a10b4249852b090a1074136840706c612e230bcb5308622a2225cc7850e76138c273845d0f0e231c11a8038880f158425c835d067a185c30a8ba50c522cec4ce8137080d09b601d802d085a107413689eb13ae0e241ae8d1084db1214216836304da2d34271878484db0d8c23b8045005a107419e86150c523464136869c8c9b04dc64244b9932e2764218c137044509b61368481090a12e42a080190902124432683850aa234f200bc019002e1204248838508620d52317caf503ce28da311c477008a188a107c7550e66083c3a4426d8c5e09b45ca47b5810a21e2317c7b50a9a14fc0cb8019002e120424884930a5634f41fe838507ea301c28185f706260c4404a857d05da00fc093818f09261214116835b007610b46b087ed130a265c4ec89a9137218bc4eb47ed8fda29a450d8aa5119e2bc23f6c1bd04211f16022892910e60d8457547b58a9a14fc2488b8504da34f41fe864d8032005c1aa83a31745188e4398aeb125110c62a185510c990a4e1c883ed18d9072e264843081ab0cc431140738536035200ec1cb007601cc00e8293033118fe600807c81a3034417845278a4e231a17fcae306b10a0e14182fe8a3702b452f42ff8a360bfa0dac4b9036a12f2115c387045506c613e8ab7178e06c40cc460f83ce18fc2348005000207545c4860e8d770b143e345d58d76175211ec23d13551a7e69e809f0d3d03560d480d48dcb07a4610423d824e02b44c889ad0276269c37287c50f6a08f44d447c5885a1ed23e1c3ab0f7b09546c884ce8f6b095446a84ce8f6715dc2bc82b5085a0edc3f684ce8de70e3441e46e5935a26c426c86e508d208143768651000e1ff44d746e5935a15a44da412988d21bb207ec07d0d9e33d2056c1370dca04a44d68ac70de602b428f8abc815b04dc3728129135a2b1c1ae80a90cb20da401980fd15a20e241cb86270c26348c68380ad15a607843da473f8caa3082378c5430a820d4a372c13702522b1c378813702521b940a48abc8dcb04a401981370152196437286f306be1cfc50a838d067e02b466e473f91d2055c6cf88088de7138c56b46e5825204dc55484e70dca) (ReplayFast.packedGroup 6 0x6dc01f823306fa035c01540a589d6077449981dd017611bc2758cfd0416040411f821f01ba051403c80a514ce07ca06ec1dd01ba0144105810109d606c418f83ae8363077406e84eb03620c7e301831f08b506c60ee84eb08de1ab41bf8443088e06c432c444399fa19ac4278117036a299c4628580875f0774275837f08860ebc32c445b83ba1aea221c1dd09d60dfc223884f075f029408f431f90020c7c4e6423f83ba11bc2758cfd041604040db88a701e608fc0e38ab715c620da11fc03f041604040cc8235045e008c196816101950706168811e8363029409140d782f60f3a05dc46f09d633f4105810103ba08fc06b842b0176051401f81b1016e02f40c1818d0dbe094c5168ae30c02201435685cf0a9a06d441b827c836313ac0ee8933047e02ec0a2803f08de13ac67e820b020207740db81c1065a05840b48ae31906360c0d841c183ba082c080846f09d633f411f80bb028a06dc01f8235038e070455b8ae301d203141e383d906a9034e1da8d3c8197320c6c140bb847e032c32c8a2501ae077427580bb031a06ac069835b08b5034e20e88bd105d032e275803f01ae1a7c0c181dd041604042378cfd031a28b40db825315c600ac21580cb118e357434840cb89d6035c34f81dd031a08d205dc0d7083a02ec11f873d03ba2894275869f0cb2032c0fb8325195a19ac40081c311722364069828186c60d744e340d38cd2162c55783af14b1032e11f80d70d3e196421580bb0e7a11bc2758cfd041604040ee8a25109e0a04463844302fa063c55b84b5019632b45ca88470d5a142c06985310f9a1f1c17887ae8887077427586bb08851f26571835b1aad1b0e60a83548d77124400b8bfb0a9e009c0cc44438886111e3e886bb0f91110e07584e3088608bc3f784b7088d0a0632c841d0416040440081c301d624840e3817d031e2adc6ad8ae305020384069835506b622e446c84e30cd2162c3618a589243196411681e5117224842718d3691b3272c53a88cf15651a7e23784eb19fa082c08081dd007e229c0fb8cad0b0e1a7a453c03f041604040db80bf07be148c07440d7847e13ac0ee849b10a2035c0a28659114e087c192880101d622f627187ce914f19640a281ab016622560e383ce843f08fc06b8659028a13ac0ee849b10a211bc0cd8b95097a087c40085e701d5035e27581dd1266035c0ee8895007e08cc1be84eb08de33f41058101036e2b8c336827d01d220de0b18c828fd32b6c39a89f681af077444a803f047e13ac24d823306fa1cf42378cfd041604041bd87bf036e09b433680d7114e0f6445e47e7825e2b5a3dfc4eb03ee2fb465643cf8f7e1fa422e87e686f700fc46c41b7807e0084014809b156e0664129827d1b0606da136c03f0cda09f457183c701d2038a016c46f09d633f41bd8a71005903d603c809d007e19b451080f4847f082c08083cf047e29c4136482f82e62d4c5a68a890ff70e24369459386c60d744ef42018b26080441787fb0b3a20da538c1dd09d6099451680b314df063424d426d88de13ac67e8a5b005b077424d8cc10d7a00b411a423f88de13ac67e820b02020f74052837b08560b44136820b02020dec052807908de13ac67e823f14cf071c5718b80847f11bc105810109d633f4052823f03ba082c08081f3846a08bc196816102d207cc57189ff990609f2490c6270c4a30345c78d0b000201ea1bdc0a508de13ac67e81dd093633040cd802d04db07dc0aa8920805b2adc301802c814b11bc2758cfd03ba006c01480a1014a06640d08d3d038e2adc6c1826c847f11bc2758cfd041604040ee83dd06f610ac168823f1a8e048c33582af036a252455b88c49173289c511808513fd0f3e23784eb19fa082c08081dd07ba027409e83cf06f607dc0aa842b117232b252fc1dd09360dec05981c70339296e0ee842b031a2fdc11a437b86f6126a516c4eb03ee28b21e7c09d007e082c08081dd1442031c05f83df079e0d54011805b156e0662516ccad060e08b2515cd870c0128a627581f7195a0c1c11848a788de13ac67e80df03ee229a06fc0df15c60d52510c09d00f2096412982d10dde29cc5718601093500de1b08036943b0f5c1ac4a198af212824c9c55d056504e64de85370272264a50ac66b0b6e0aca25cc059097202aa4e2c35d1371205e1b287da867b011c40b833d028e2712507c2d11745273e3a5874d057a1d3a4e6cb951959243e1c3890f0931272602c8c888d6b139c35a49c5883a330417d49b78c4a20642f14991808e0d7c0178aeb1b9e1b2a207c389081e0e524bcc9a903ca075c4e349738782102a3ffc05901561ffc4b7c4b11775209e0a18ce28d9f1b3c413460b8296182a4b4c003021125961c48cea92c706e45ff49618712191a20fc3691a9d0026004841e92bf00e457c863d15f521b659e8b4510da29fa4aec3ed10f9256609b8638929b00d41ae85ad10ad21b62b6886c8b5b139c2d6494b87da2f7469b48fd91fa189a49fc1450cb219da49bc9d513c22f2c4cc493383ee0c94118463987da18e2498cc3910ed24be01a81d6925b04ec0988a0e924b125c491c54f17dd24864848124923f03cc48b491d8a0612f2487c90f18b5245e0f0841b00521b32489c15310b1243e2a78c52921700bc42649098cd632b2115c22b18f60ad2483c09f013a0fe2481c079013a))))) (q (q (q (ReplayFast.packedGroup 6 0x17d44348a950271030615e85ad10da0b2427280c085932d7c01a8c84857b1f7c3eb82bd0fa901ce03982c90502032c1ae8363026a265a164c40b019616b441582c91059102e028853701d61024274891a80e7102c140809b00e621b41b087d9063a26ea039c07306ba0d8c18e89b885030a04028440b8fc61f8422787e4881301443dc8536848f054c42f811d07ea1544123882111bd0e7606d802a851b014429b81c304360e244434259897a0abc0ff423b823e048c33685fb1211061e11f88e682ff19ac2db884e82f701645dd84b10971057e0758d8f079d03064af8aec81632d145af8bcb1525026e2c98bab168901ce05887df0fb2227a01bc0450be621cc47288c100a200dc4a0406b81e6026c039806b091a122c5f7867d0a9d01ae01f8073018202dc0af805300d605ec0c287f70055057e060802d02da058c03980bd027a02dc093809b17ca094c02684c1015211bc23b817f003e01740e78be70256123c5718ba3056e057c0c88187062a12c421e820d88ae112c3ca4187856e064425984af0b0e0fe41d18187041a09642cf85630ace15b43bc87690eea1dec3bb823b08260e72106c039041a09663a284570f350836126820d0ef211043bd420d841a0b043ad424d8e6e092c39c41918ede1ea4160877e82ff2f9405f8437095e073c0bf81910ea506c63d6883508e21dfa0bfc6790d261a2c33a869905190306617807304a600b4060817f00ba19220bfc0bf086e073c2c68c348183026c0398be504a60964026803f005a0f742378477030a123c095817f0042007c57180c117460ed41e583d905a20fe42c38d1b049a1e840d884b50fe2116422b859108c220ea0bfc09b091e01cc0c2817f17ca130401f8477120602fc257824d1a3609b43d081b10712089c1cc8ba30c4a0fac30f840b07a2116425a84570f3a1cac2048790896b1eac39784090f2511663a287470e85102e1aa87f10782102c2c887430f3211643c3424d8562059c0cf81b10f5a20d43bc877f08ae1ce20cfc7130e421c8c1258714817f0d641e8835680e730bc039816d005a02fc352809b007e01cc0cf819b091e04f40138ba3056e049c12640bf80e604f4093802d0136213c05f8bc101e6093466a858d0f610936260848d03e6057e0288cd701d30a04153839a817f02fc039803f08de00b4095809b009a067c591802902ea03a468a816d07b60a844ff40bf82c601ce016803f00e61a94126407380e611bc016803f0256026c026821f033e2f041424073807e00b403986a5033e00a40b280be80e70364237802d007e04ac04d804d096a067c02680d902ba057c0268059199a12c403983590a430f2c06144b5805234b20aec03f00f202743368d8c812b057404a445b8a86181a095c8630255026e617809a816b014429b81c30712139c657409b805a026c35280b517ca12ea138c77d0efe165c3c141b3847e33f46ba82af142902d6016809b0d4a00fc591819f005216342e440b38d4a12ea04dc02d0366026c2378cfd04e202cc12c8253016e2b8c05a8633036a1c6425e40b58932126c1be8190816700b40d9846f007e03cc29080b30dc202d468a40b388de00b401f81b30a42026c09e80b304e2116c30481ff195a213c25a452184ce05d406e819e80b7016c64144bb8c32209422e84530f3112d60b683d9172a07cc02885370502139c3c2445b807e026c09e884f005a06cc23780f304e211dc0628d150042037414b82670e3232b45ca844783e6014429b80eb09d2110e3b687a30f4a092c3be443b959e24bc5a241b384de06ca1e1c1b5076f07fc25e427f8b5a1d52138c163013507ce6e1877105820b2c3af41b384c6073c36440b58dc22c8c1e6409b813611bc11f81f304a609641208cfd005a0f740d9809f016a144c0b8827f04e212620d9c1f308de026c11f802d076e06cc142c0f302e106ce13a846f19fa06cc14243b788de094c12c83c303220df41db84988787094c12c846f09360ede079827f82e218cc13f43af8e3e1c6c229870c84db367402840b388de33f41ee8387056a243c24c83b701660c8425e409b83e6094c120846f19fa09b404d827d063f0ec4187c3d10a4509b601681f30482094c2378cfd01e62b8c01f80c1079a0c7c1208253061e11bc67e802702ea05fc13681ff09362e5c656431f807e00ac3468693089e1a42187c46f19fa0c3c04d827d192210dc25d430f80ee00fc33686e904d9037613c80dd039d0a161838cac84ff2ecc25e424d9a5e067a11fc313061e12f210fc02902ea17a20f9c0f3036f323c06180210b1906c605d80ea81bb2e0c2ba40bb82761f9a059c52d17a1029638f87110e361c54290827f049a17f4332843b0e3a10dc37087210b460a12016c4eb03ba029401680bb145a1efc537402d814a13ac10581010166051452d802c816702942758a5b0165035e5af8a93010a2d12065c13b026a2a2a059c1ab03ba126c52f80b30cb2225205dc0a508de13ac67e820b020207740db80f304a62b8c05d80dd031a035c065822e81bb082c080846f09d633f41298ae301e607740db803f04660df437d866d02f609f464180d782c208d205dc20b020211bc2758cfd014a094c57180f303ba06dc01f80bb00a20f7451080c1109e0f346ce80d70c02034c35686a90d4615341e18bea81af082c080846f09d633f41298ae303ba) (ReplayFast.packedGroup 6 0x59601b80d1005a00fc6e280df08de05fc07a84490e261c541608722822b0344016803f1b8a11bc08a811b1a5e066208dc6a5052e037208ac03701a200b401f8dc501be11bc67e842d022a12440bf88010502046c69e86c10a9d046e04f80c707be0e7c34486c6822b03440168111851a03d6028853701d613a43aa40df88de33f421583dd05a21bbc07a402980ee11bc67e842b07ba0b440a9885f0d8e351c08f866b03f6006c01480df035606345fb8201007236543dd87cf04261f2a06fc199053a0a5c1008d95086203aa068c46f19fa00dc215842d083a00b41ee84770302064c0ca849509261f14052817f01a219641648ba301be19b40158059115e1c44389834f05860a0438b40df88de33f41d380db014e34f41d8826904ea155c04883b681a300dc215846f092a06540c98189005a034430b88c702222e8c06f891d00b21d22088c0250cf61a4c1ef86b081bf00dc068802d0c2e11bc24a8ba3123a0c0c0b3871881a311bc1ee8037085633f424a8477083a10b43e280a502fe124c0ca8193005a034401080c7191e0f840f9820c81a300dc0c4819308ee107421687c508de33f4079817101860f6411f80de814b01e45074073836203ac035c1910e9e1d64125874c80d306c414c4037984e0294016806b059201cc245854f18f60ad45f78ba3091a13042b080371782034409381450222045430489cf00d10346035802d006e2f040528073091a0b24245854f17de05e45d18cd518f613040dc80d102e2192c1ea83b081a30ad41f581470236273c028828103861024207840d02ca18b405f85ab0866118c2cc87750e0e03443b04073806e11bc016806b01821a9406e8267014a01cc0a282590c12067a08cc2710232168c2cd87aa833f07fc4e64073806e00b435280a50c0601ca065c0cb00a104663d185990f4d01ce01b846f005a01ac06086a501ba0a441158bc100e6196438f87150e421c4438985a3090101ce01b846f005a01ac06086a501ba0a44052807306f2125c09c8a7280e700dc237802d00d6030435280dd0536099c05282c90aaa12f403981fe814b0294016803704562f0403582c908de04640a2819f022a19ac08983850362123c14c82910316069c0e7429981d60a363a78d7f0eb1067e0358119028a0294016803704561a945e0827905920304237812b033e22b40b18125003600a40d0829110662e0c18782fe833f123c1464119814a00b401b822b178201ac1648477053206c433581190cb2067a14cc0eb1b1e05e438a8723030a0b2c388411984561a945e0811902420de4456828d8aaa06140d881f301d508ae37083b107ae148a0bcc0eb1b1e1c3a08cc6a504f211bc0958119115a048c00d802903420a44419825b177a06a427e82d282331a945e0848f030a2e8c0f981190aaa03ac0bc86e1036102962378499070e00dc016806b01821a9406e829105360a741338bc1041a07cc33582b3097a080428584fd03fe363c1df8059011e0ac408780a4841b014429b80eb09d203a63d287a30b3e1df201bc06b059200dc07482af02de03a40b5803701d201ac1f383d507ca0d4c25781b101d6363c1a340e9806e01ac074820d091a32f2106c0e902da03a4016806b006e13040b3822b0cb224fc106819b0e22123c5d182b70e260b0c15e420d83560832115c609062e0a6428183f70c5604740a488df035608ac68d8d8f08b20a3422b876b058e1e6a146c76f058e1ea2115c0510a6e0a340de8983129a271a106c6591a3503a6074806b033606ac3a940e980d600dc115814500f20abc09384c108ee123c5d18115029203a40f981ab0322093419081b1095e0832190c127013602c422b882e849b09343a240e981d2014216ec74f0b3e1d62115c06b006e08ac15782c980f224fa115c06b02e20b240d5822b115a067468d8659024617dc16e422b80d600dc247822b0cb201e40aa8ba3180e0b760d88d94859301ac01b817101820f740cd8b23091e116c115865900f205545d180df05a20f641f185348457130438a872304560af6028814901d10abe246848b1246066a115c67708de0b04389870f0236123c1c241fb942a156415781b5129100de01b83e7097500de01b816d006e07ec40484ba83f700dc016806b08de12641bc81fb04560a6608f8121051e237a0fdc23f065e0a6425d4037805a01ac2378cfd07ba00dc0a281fb04b2030415e80790a5e2fbc49282d10aa6067409242bd80d600dc0a281fb018201e42378cfd07ba066c24b8ba305a2149425d425988de08fc0a98b95036a17ec25e41fb80d607ec2378499070e0de40358037028a00b446f8b23048e182409280bf142a156421b8258848f049c08781f302bf01442d680e8806f00b42378171047e00dc5cb81b5097a0c84016806b08de33f40af8cc1033606745f78553024608aa0afc3dd092e0b740ff8ba3048e140201bc06b03f611dc035846f09320e1c1bc8037005a05c411f8cfd1646037c1f1815f040219ac22340df817e10dc1aa80df07a60a82115c659075d029638180a483f706ac25d403789ee00da09cc01b12cd030623b88cb008a17cc43988c10cce2502034c051038601a4513894d162d01ce01686a50c062f0413c86bf08de33f40dc856100d6272442f81e503f60fac2a88833045631ec039835b081603046c780cb0b5a0e6c313862d181a)) (q (ReplayFast.packedGroup 6 0x44e16e875681f314fc5f38bc706b20f1c1e2827d0b0e144a066c03700ea2f94014824f090e13ac026802d06f2078423780a1033a2f9c22d80bf036210dc25880cd1a3602d458f86ae819b0b640b5816319060c5413e40b5900602b45324075806e121c275802903c2066c03a8297063e073a03ac037090e00a40f0819b05ee0bbc15185f700e902863528279039e2e0c0d484be80eb00a409f8127006e13ac11581b9098200b41c3817b036202d42c9839b0c4e30342ef80750002000c0508ad71536292c5b888cf13e102d65678a9313d22d944678a4281431fa4066838906e226d201bc02903c2126c21580b5031a0284463803681bb117c05680310c9a29aa050c46f005207841bc8387005a126c20e80b5049e063405080dd048233f423b85f717ca0bcc093844302260c44107803909c6036407c411395c61f2405f80d3096e083c27180f982e62bb206eccfd036a12f41208be50402038c093880305e6035c184827d1a8e14ac4da840715b5028601481e1093602d40cb8183031a093c120841d08de33f4016838706fa28b46498ae30f92360c01580e101420bfc25b8be504020316069852b1006146c0428a64816b00a40f0849b083a11bc0168387016a0304062811b0d4a037417b82ef053a049c2fb80e281bf03641b189c4818b00a40f0849b0856031419486a1006d03161c380df06b600a40f082f7024e0bbc24d841d005a17dc06240df8a4600a40f082ef016a11bc2fb80df0979038e100811081bf0784177830905ee34e40ff40d993760d8457640b5816a071c01481e1093605f40c7820b020210742378cfd005a0e1c1be832b10ee049c05e84bd01720d6c062c3e30402034a05ec32b05de0c342ac80b6817307dc6c18ae301c20d5205bc32b126102d66528028813f2b8c361402d8052050c0164069876a0ea201bc7570e6611743aa402d80520df41bc802d04aa078403482f505ee0c0401b84eb090e19bc36682b904f20a5c0ba8948806f00dc034c02904aa0784248837a806f11bc67e802904aa078427c82f7006e046c03540378052078412a82f705ea0c04453402d84aa00fc04e8141188e1bbc33683df09ee03643788c2c8053309c01b842b005a0f742378029009a121c034812b014a05140348659006e00a4244870e80d300b4034851d005a00a403480370a4e12142438489009a10ac1ee80a502da2f040358253051e0cbc18380730a6e03ac3878459037a23da039c4490e1d01ae00d80b880d300b4237812b006e00a405e8127091201a412980b70cfa00b4014804d17ca00dc1ee842b090e0294242848908ee2e8c30082b715c601cc2c384af1a7a0e8c1a9835b00d602d2034c0370052121c026848509120314012809f174634f42ab8068818b0f7401b842b0052121c02680a5090a12241468037005200fc242848901d603140138bfd0332031e6ad8692818b00b401b8029007e1214243848908ee2e8c062802303321a946ad82b7180e01ca062c0370052121c5d18485091210ac23b82b7018a1a841e680f8818b01cc25780be817b00dc0148485005a02f429e853f10c606c401c888b12b60dcc45840bd806e00a424284870912013423b80bd004a027c5d18d3d0aba155c0348be500e501a600d8d5b00d102f61ee8037085600a4243804d014a1214244802d01722f9405e81790e1e19ac0d880ba817b121407586dd090a03ac0d88253009a18045718313050902e601f80c707be323c291864b0332008c6374029806e10ac01683dd08de33f401480df01721ed406280c1028a2fdc08d81610036182405e8d7481a720bc06b40d18792038a062c02d005202e4237816901be00dc01f8dc5023603440b28199004e0312068c02901be11bc01680b9007e371408d80d30f6a33f401b8ccb06fa28ac01480df08de034409e817f0eb21d2c162874c81a702dc00d40b981be00a42378cfd006e10ac21683dd08ee02e406082c9028a0b4436380d101a606ac0c681150226064412682dd06410456016803701a602e4164860100b210ac12d826507ba11bc67e80c10052051416880bd021d044606b8593105d043e0b1812481a7034401b802d01720b241ee846f19fa03042158029028a0b4436380df1036043c0898609036602f633583c28173037c014802d007e371406980b90cfa00b406f8dc508de33f41ee80370856044205cc0bd016e02e4129846f19fa00dc665837d0c022b8c353834f06a222ea069c0df005a00fc6e2846f19fa00dc21583dd01a61244052817f139e0342069c0df005211bc068881b027a05fa062c03f08de33f424886c70a9e241c06980c481bf00a40b6846f07ba00dc2158cfd08ee107421687c5092a02940bf8493032607cc068c037085a00a4093802d02bd00a606880df006e10ac0148bf708de00b4060811b003633f41ee8114822f1c3c167874a822b1c3c32c81670381006e00d88f08053037c16480c108de33f401b842b07ba00a4088c4910d8e0294280402981be00dc0888533032e00b416480c101a20dfc08a870f02e2196401481170475045601680d10301044601680df05920304068846f19fa00dc21583dd022a044424886c7014a0ada08ac02d01a2200407a40df805a045406f816588de1ed4129832e81bf00dc08a80d1005a00fc6e280df02ca1adc0c0c0f502f31c3c3a682bf0e9d) (q (ReplayFast.packedGroup 6 0xa02012c3db07c60094035828100a613942d680d880a71df41658764805b014c24d801b01ea00b40c6828c805b126c00d805301ea10ac2128019017a007c01683ad017102f602980190072080c10740b98d420314133852880a7126c2158425085a006c00c86ad1a7e08d40e38547031a037c13a80530402176c1184053893610741bf801901d6026c40d82cd0616034c17d802308762dac0f78a42804705cc51c8b530cd22b1200ec35907ae0d5a00dc01d03c2126c21686f108b6014c1ad853f04f609dc21584250032008c027820700360312011c53f0a7a2214195820111ae24f45e5896a803b078424d842b084a006401183830bba02e410180dd06520c8c57180bd00360da400e40dd8172038205ec5390ca62e0205cc02308e6078424d842b0bba0e0c212842d003222141958d3f0172037c05b8c93032e093c66c820915c60d641d2866c8047038c191832915c6078405e836900460d5c0d6801c817b00640f0849b017a038c191820306522b8c212801b0a7202fa00dc019165a078424d842b118e10b420e837f041e00e40b3816d02de1fd40e6845f01d2037408f8121051e006a06ec0dd0a5503a61b180d881c702f4070c1e1093610ac212842d00320384139826508721a8410180e3083e1a92071c41d018a0eb42a582ef101e049c0cb8c7f003e0442070c1e1093610ac212842d083a00642c78203018a14e42a3818d05ee049c0a1841f01c50316107803904021a8413383d307c6326205ec1e1093610ac2168885065634fc06280b98656126c20e82650d420384116818d017a0bbc10082ab01710386132827506560c242ed82f3040204fc05c40c583c2127c1be849b08561094216841d06fe006406f80c51925037e0be81c70a722adc0c780e105fd03162c7820919b2099c02e83570d420bfc1ad8201078a0314200851281b71b1448040d19b8e0ef2066c35f0b8d01e603c886080c700bc03140c788d218fa060c3db1a2902960d588df013e043c091409f8cb205142f3407582763212037c50917dd013e135827b039d007601d806f003a013a035c7890ec61e2c3b985490b2a0922016cbe5118e206a014c03517a9009e343869505961a12012c7310ece1c2c37c878e8033309c00c402380a6116c1b4809e803f03a400f85a10b461ea200fc77f0b3a1e0200cc02903c211bc00c802302ce0c8c1948609014a00dc1e883b1039e007c1718b95033612141e1401f8046006401481e1005a0ca419180a5006e0f441d881cf029200940b3816d02de030423784a1199610742608527004e02e400f855508b21fd429580dd006a1b6c05681bd133100de29186f1013d00961ad86f10f91007e012801f044e02fc6418b82804f0954035402380320cac014401980520784016846f006e03040a48023093a1284260817b0ac215dc00c83eb07f20e8c1d88027101e031c1d88027101e130412782e9039e2f9c1aa835b0e1e14ac06680751b26011c49b40cd873635bc31340c799aa066c17683550372049c1ad80c7019a0342063c39b0c4e303431b840309461cec5188a8113ae233c55e402785be0b6c0cd86a504f2192c11b401988de07842508385044a0062011c02903c200b40a480370182107401180f9017203cc407841b0aba241a011c42b005200dc0f0802d014a052406083dd08de009c2bb8017090a089467e8ba30a260fac45483a707460e7c01180591a72061c3008bce8047089420e80df00460f8c1a78119170218042c185f7096e0bb41078127018d008e1aa87850ee6008c2d180db02261e1c5f282ec81bf0d6c1aa802301b6044c176818d17ca046425b820f01bd044e16d85f7033201a635f8118804f10ac01481e1005a00dc0608027174601a45f28112818f05cc5768855081e2bc2034c2ef0bee01a2013c22717fa031a00cc46f03c212841c28019004e133c0d080b505d219da07cc02903c200b4237867d0709030601481e107ba11bc03c8ba302560fd41fb80a505a234f450c40a583c20914131826f0182073c47740698baa2f9435082ef04ca157415c4037805200b41ee846f041613ac512889d046631d40808cfd1a7a107421580a5078a00dc0128381044a01a405cc09b018900de1ee846f09d633f4119842b014a227469e8c7503c22e8c45483a7073e00dc1a78b81046900de23784eb19fa34f41e2801703c20d5401180db006e12f40fb80b90572093c17640db85d205ac0cc86bf07d100de0f08b950bee17e4516402d8052078401b85790922028c245802d172a28a405940d193aa278c4f0863913310336032802f147615cc64240a1969a1b4c5444075815a364c01a8a8d14ba2134545402d88de00dc2458cfd005212442bb8579005a0de40f083dd036a02840608513078a01d413c86a5106633541aa83d902720ea203ac379033a2f9c03a40a397ca151c0cd40a188de00dc24584bd036a33f401484910aee15e41bc83dd041616940fb810115c609f428983c9014601d61aa83d9075100de014846f006e01342758075049e033409580a1095e0c1c57180be814311bc01b84eb005201d406682d50256093c12b8487009a0de40f083dd0142157c0ce8be70a2605bc1918167017e03446aa40cd806e01d4014824f04ae121c275804d005a07841ee80cd0a7e12cc25785f705e603e40c586a5039e0bfc0d3813f01b5) (ReplayFast.packedGroup 6 0x640ac858f0f4d027e1f6846b0cad026e265802480eb0164268838f0b0a18b431284a70cb6187c2198c2106b20dd44b9406f88d607a419c873e804f005c00c806f004e0092039c1bf1a4225e4666406180c2005a037c58f1ace3342030c86300bd017669d8a68804b0184012806100322d0c02e8b5d07da00645ae806f10fa2a440a1871f026203cc45a8acc80df0064105801a80c3017400b801900c213a41c4806f09d22c7418e83990c4e18b460685f5152a32c410d89dd12c62a1a030c019002e01741c484e900c201be01a883c80c32d2c1cc8627181a01640f0893b08ee011469d8a8704aa2a544ee80fb176e2ca4374405d8032040402e8aff00c200960288019004a2d0a030c019002e255c02fc8db03ea07c417c83b280bb005c02e801900be0184583863d0a6d01860df838900c227bc31e89d080c334643138c0d1886348442e405f95ea0774062405d802e006402f80610b5a017466789c280bb00d41c4835f11d6107448f805c80c300640ef832b11b608d46b3835d1676189c309806080d3107448f4061903a1074034849a80bf040400c8af505f2055a00bc05f00c201bc33988a1002d01be23b85f3002d018602f801912a6005a02fc477008a005a02ecb0712ba29b2029c21d1529013e2b68074804f134464b402580a62d7200ecb51146e27744058ac2802f309c00b401b8b5a007200bc0170036009c02781e10926335c00c83fd004a018408c86bf0da22f9407f80c0809f052401380170032080c00d83fd004a0174404804f123e017a027c01907fa017416b880902da05bc13f804f17f61544066404f885610942bb8255039a106c061804f0742144a02ec1190d7e1b445f2820f04ca01cc29b8603139d009e00b80190036009c0f0849302920ff4012805d00c3202402fcbc10975017608c85250d7e15f42a985510149009e0a480170032006c1fe805d083a017c01281190d7a066c66a80b304f20a5c5c180be804b080c01c80270049017e29280a280bb017c02e88090d7a0b5c2d6816d02ce05bc41887a30eca1c7c3968709019e0a0a02fc20301ae00743ae8623101a017a02ec20300ba009c01c405d84060ff408c85ad0d7e1b443ae8741041e03fc311805d0e1200d44758061138901ae09f812080cf00bc01a89d48047019c642836d0045019e0178035138e204c43c89dc8047088c6428cc707e2134456c4021905a21042cc8842802f052403380bd03ba006c00c806b002e30a401281dd0032026c0698754802f006400b8bfb0a0a008c192832d004101ae07581dd003234fc035809b004a034c0118cc1013e01bc0dc80d91a4e189c3128c0d01ba02846d980bb188502866ca8c4280df066c03780b8813f154c428860317de0c2c0cd82fb0372365406c8d270c4e18946068c4301b9008e012809b01d610745fd809f0aa615446d980bb0045019e05e81dd065634fc04d801b003201ac01280b101a602d40dc80d90716349c312862901ba16e403380e5122e028401a8cfb14a228343fd8a4a81b3295c5ab89fd006a178a05accc10aee19bc0cd819d05b60a5409180b5079d034e2668b7d14ae2ddc5ab89fd01a600d41c487fb0c16114c550833d15bd02c62bb8017016100965b58a43004a2d12058c41d03ba0cac69f80d3099a349c31286290b72037406f814304aa203c05885d301b1037e1c580a1006a1eda06ec9f113be12ac4fb40d9845a06641848c7c81a72df40148b56817b077400c801b07fa02f416b832b1012036466080d281b3006c05e880906560b5c0ee801907fa2fec2a880d3818a03360b68167024209b4390871f0b2e1c92062c4e30ea902f60ee801900360ff40358118817308b466c825e816309544078c8f018636b415c83a104ee34f2039c0f3039901ae35f828b0da1017e5ae89e70cce2a4202ec36d1a3e21f434e402d815a2a640988a62804f009c01681e90eb9014e31e8b62805b1354013ca5716ae26444fe402580be27a2010c1c902de313200ec4cb09ca2bfa00dcc270032006c012801d004207745e084bb00420774012801b1782185c00c801d165a107421681930bae009c22280b901e60f640b680c2804f197c22c40218032006c012801d0936107421680270a0a1bc422d8021005a06e40c6862b00a622c44ad893d019a222a029cb2d02da059c0b783d9023a030c32c87f4805b09ac13b832f04f60064104822e804f126c2128025003600640138bc10d5a0c9406f40278032006c01280270c2e21ec107853702da01cc1478116804f0094196832515c6126c2128019045e336405f401d97ca231c27f842b093607740138617178210e4591801c804b006c00c80250a7a14fc10088b112d6256c4bb80eb12fa0e3409d84cd198e252c01a83ab056a24f2012cc270049009e28b854706d213fc29c8d4e804b00b40ee801b004a0614352827900ba083400f802703e6264c159884f0ab60574622809b016216b402987a480bb077437081ad00ba02fa012c02509762f945918bda804b00b40ee80190406006c24a8483084a064c012820d003e009c0f98039042201ac13984390cbd01ae4c98384804b00b40c9842b085a10740ee801b003211dc350829f04d209942c7806b02ba009405cc09b013f3654069406b84ca213c0f983e3050201aa012c09f004a091c2f380cb07c616b403587a500a6)))) (q (q (ReplayFast.packedGroup 6 0x1b4c4db40b786ca1bc409f8073084e10bc16881c111c23152039c365008616941a4803706f201aa032c01d00ca01cc529836319ae282c3fd8a4e80e70d8c00c8a4d16761fec3138a09181a010407983bb0e6a315c50b406589b2019403980a9871236fa039ca0711d208a40e1406586c6136462e8c0d0c4e0e6a02fc02f008e0e341b185ff09b20dc419f86270c4a30345c78c5d0349015e2668cc6803b007402b805f00ca26144e3813b00e6277415384cd071a0e62039c0d7138d019602f8d210c1201cc4d4814712d1017e032805f015204ec06e40a9871600bc0548911144624341408047099a090c1b8833f10321892032c05f01b2006454a85c5181a194431380b7027601940a740d9963a04ec05b405f80c6017a05dc1dd00b2055c4358ccd065a071c0788253175a0a8450e80aa80c70e2c266851080bf00bc6208b1d00b234845dd888f1585015e00e80570176018c4cb8c5d181a189c266805e817702ec4e389dd01af00644ed808513b102ee05d80b79886303431385c50ca20d8c68e8b3b016e00645ab40b7969e01962ff84d90a1a288a02bc01d00ae265c019807280af015c031c0bb01b9015e6208a871a42037a00ec01d00ae076c442832b0ac2203c151809900c626144d4838d026201944ed801913ba277c235884b020901962348b2109b20014376406380c6090c3138625181a2e3c39a80d880c722142b081430152018c00c87b3037200bc1b180b700ca178c09884d9158102de0178a3509b228146df4063927224d451b836300c5015e0ed88850656348440785531aca333200ec101003a035c02b81db016e2a1423484c70cfe226454140b798ba303431384cd0486330c69b8ce480af076c05b805718822a1a02bc86300ae037e56188dd0c1102de00e832b01ca02dc4d483f11a0502de06f80b71b7e28d205bcc5d181a189c2e085b90b7a2e3c02380b681af3484080801d01ae03965428a01132e038e1c68dbe81af035c06fc38d071228ca06bcc5d181a189c44d89db09b2017e69b89d8803b007406f805f01ae04dc500899701c30ee42e8824281af035c62e8c0d0c4e041412189de81bf00644ee8a870656317469085bd0b82303451b8b8f0b72189c023838d016f08e40f283631a921bf426081b91925007629580b7003903764328c42816f11ac1c5805f01ae31742e285bd181a17b45c7862701b20fc42d3801303aa07bc05b40d993520ee450840d7940211b44cb40b78486261202fc32b03b601dc431805f02ae099412785a5090e121423f8dc9197602da00ec01913ba2a1c5618c4307e216f42a28b8f028e182400e40bd871202f2030c06100f9034e27a801909e5033601981351769031609b856918ba1ff42e183750809030e26c85a880130ca4191827c800704c40848003001103061aa8d510739018603085c4817f274c2f840bd871a35e201dc1eb072611ac19c865d0b9600ea05dc13b089902e60a58ce11a6d02d65e4847c80bb136467c805c816711a405c807c814b050c08540978212025c07b40a1801600e2045c4c3123102161f680a080cf35ac54a40618cb6018201ec7dd0b7a2f0a005c0a500ce2d5403380a5001611d44388b5a807700045d0400b8016019c61381bb0175002e01e81bb00ce28fc1c8803500fa079c2e285bd0bea17b45c78db1186602240458acb13ca002c0a3803b03a60a8c42c8c7f151e06e40428bcb08a212b204fc57f0f49019e04f86b900cd027e04f8067007a02941c480b5199e183c518409f80ce1ae401e8067014a13841c480b50a22275a033c067014a00f46a28ccf012628ba033c0a5007a02cc033807d0b82185404f86ff168902ce26d81bb00b222944ea40a5814a02cc01e8b7509ce0e241cc8d3b0c4e3034322814f11d22a7a05dc9fb06e6295205cc0070c3502d6270838907da34dc07e8627000e31a2059c51f014a00f42708389016627c467a8d3b0c4e268c60688e90c8a03aa059c389005e0d8c44b40b182861bda052cb6909b6147c4f48365037a1d543c2874103121e5c21f84550f3e1e8c0d686e081470e3c1a1886e814304ec6a081a280d70554155806a813f261c049c3910c1d00f601c8b65007a01bc4fb403d807a2d9404f8b4f09ce024a04fc03d16ca00ec1b486d90d721054519403d807a2d9404f8bdf09ce293463f81b903ce085c1b3860c813f10545ef8a50812706ec1ae803510ae293203ac3650ea101be3678a9480c3132423381eb072616fc0e584410951009e2518c0d0c4e16d2012c3fb1875008e02c85850712189403a84a70c3e0794219809308220d6200bc0231a42005a011c025002e008c59f8ac916b2009c0e180190ff22d8a013cb5900322d8c098802715f6134c0f08d390f9d009e4a3894500bd008e01280170032009c0e187a1004613a418e807f0b8a17d445f821880471e840e1802300c213441c58035066211ac04086210b7a169c0378b03037e27aa037c7f9102606fc555406196de2b642b6889080471e840e18af1168e06fc2b68022804f009400c802709d2018401a807d181a189c42440619a662d1c55f8d3b02622a0c0a1871e804f009c2358027071611dc022802500c22c0c578885b1555009e23b8045004a00640308b0c804b009401384d300dd026e19c8654804f026c01380250b0a005c02c80a1013e2be2050c0590b0a) (q (ReplayFast.packedGroup 6 0x26f42d88006803b00740038337005a1b5c1c68389107100b6003801d00720cdc00c84f3002d00ae0a8815c804b0cc446985b480472dbc00c8b6c803b001c00e835f003231041f7401d804600740038101005600fc1af802510c6348402f8627181a128c05d802c80bf2cec4248b7c804b00c41c5835f066216d43138c0d0c26128c012833a807f0d7c015803f10c60164690815702b209a455b805f09da329202fc215004d00fe6908b7915ba23f459d402b8056218c01f8d210c122dbc56a814707e6151405d8a98807f0e2c1af8ccd03ca13341cb862d0cb612e42198c9a80572dcc018835f06623484666860916da2b4c0f2814707e611ac0eb85450c0a053c54b861103b60292011c0070046017c4c8835f07de02f41af8bcb141600ac079803f00620d7c1cb88eb19ba189c20e83ab181a247c62b892d0945017e4c88a488047001c1c584cd0c41007630e80078046007400389bc803b008c003801d15dd016e03280c0803b008c003801d00322c140548b028047016c011800713ad01762358d9880b7008c003805d00b6017c4cd8033003227b426c86f280b7017402d805f9882262202dc28911d2016a02ec05d00c6262402f899a80c701744cd803313de0e2c6dc405d80ba335c4f6405d80ba266c482898900bf34844f5860917a626b202ec9ef0842030c4c4405b939626b401e89ea80af1a0404440238046310401180070032015c52380a91489015e1b1838d005e1b52011c007003a015c5a5838b099a35242668b4700462d3202bc007003a28c40708b4a803b007402c80771a42333402183650162030200ec007003a02f46df402b899a138c52b401d817a05245b98a47005e36e2003c02b003a001c00c89c100c626fa003c01d0056270c4dc805b1382015c4d283f10262001a02bc9bf00ae272402c89c307da001c03a845e80b7007401589b9137e270c66b845f099a036202bc9bf1302270c10181ef08d61a0c266861a805700ac00e805700322bcc01784d915e20e2466384fb00b9015e015801d15e200ac00e805f005e2bd41c5805b00ae2a9202dc05b102a29a202dc0591912054c47d810101e6244c04e805b0612057202fc02b003a02dc50d801915e623e447a805e816f00740158af50056007450d8af1071a02dc5348d3b09a200e205bc047005e2134552806d028e17945c78625020a00e2036c13d01e621640b8828f1aa500ae00e802b010a0d9429187db015618240808863028e0f1c1e0801900da002400c8ccd096212dc05083d3023101b629b80b70c4e19040368b0b09b200bc6a48571140902de3e08c8a810b0d944594075922601e40d788f28057007401540578262015a015c02b003201d450f80e31615018e03180b280eb00bc1c483630da9018e26084dd014100ae0a488c909de01d2008c13107e2004200ec01d00c60214620802a814f0e2c40980b88057040400e8063010a055c6908ccd0c1209a40a380d1014e00ac1e080b7134227d44b089b2816f3484666815704d20344053802b078218240a381e5071602dc06b8365015610cc2dd865b0c5a34aa06bc9f31362191c4cf40b7816e0a1a068c609028e348406889f5136627441c48133187a27e466b89a081a33484304814710260e2c061865901a202e426380d7134e15144ca40d78ae2100c31d86510a1903466668269005633341b280ab0796035a061cccd01630d9405880aa8173053c4d888f7002311ac1528011107d021e2bd82ad05d9021604380d101720404043808501a2030c06f898d01cb02cc4c540c9981a032411e807e81bf037c059838d01ca26bc06486270731039643f88ff133a04dc3738072816734dc3138c0d0165037e441838d13e6037469b86251b6223fc4d840c3810a263c4fa838d111234dc69d8625134236c447f89b2810b021406880b989b2138c4fd408581a202e44c1898d010a262a05cc38d01be0a2406189a7038623dc05c40c3871a037c1448003010a030a001c38d0005037e072822901bb34ec4cf40d18032263c06e80d10032138c4fe40d1871a00644448d3b01a2268206ec0dd09820064444834c81bb00644e8813b01b227d2061c1c313e604cc4d7408786ca021c47489150716030c06f8d3b098e037206fc421133d030e1c58bf912fd021e043838b01be131c06180e59a76265206fc14901bb267c2668c5d181a189c69b89f281b3252c1d582b4810f021c14480c311ee269c1f88007898e0e2c4298007198d021e144838b19ae2634001c9b113e6052c00140658de2021a031c06300c902de6668d2100ee336420b80b6814f0eec0ab80ff104d00ae02c80770fb60d6466c8419082e143c1b58385014e0d0401540d7870e0d1205bc36b1889021e1c38429010d02c61b2804107762eb41a54097813a02c2043c5dd0845019600e80650202310403b802f10c6021c02c8ccd0c1234840ac81e5028e02a456c83f103ae15140e180971539021e431802f199a18240ab8d2103ca051c0438b7915b210b405d83f10a8a075c2d28a7a810f3484431836316761fec3138c0d0e6a2b7405d8a6280db0e240364065803a019404388ab01c605244bd80d716fd021e08080e306c6006406c802f0032011c1c6884d16761fec3138625181a2e3c62180870276051c0a788e9016e298206cc97112da2dec06bc363005e0e342718d1d0fa6) (ReplayFast.packedGroup 6 0x20c34d415f803203220acc02f0239052e08e80c0828b135c050413385fa04ca0a0c019028203240a28141017505160a080c7022e030205ac0b5040905060a280e702820d845e580dc828b249c0a0411788d2045a062c4df018905060a08c2701e20334053802d11a232c20a0cc81021d04f65d383fe8273130426f80a0825715ac2b880d8824b030c0fe806e8247309c0164121984e034208ec4690ad2135c376411b808e242a08cc02f0ae202d437a411789ae1ff208ac4d7100d015e396872704261ca2000c39303de1c04002800100ad023661380cc801b052c0f685b3001a0232051c4c90145041e09781068227075c028411187ee2382035c2d100d50186016806101e1043e0788b870199000e001826c8197000c065410b800618ba084c00312a90416001887281fb000c5b340fb800621d207cc003129d03de001894280a3000c02840f580062512079c003128d03c600189e481d7000c5b040e980062da2073c003151d03960018afc81c7000c57640e180062bfa06fc00315f103760018b5a81b7000c4a040d980062d7a06bc00316b103560018b6481a3000c4f140cd80062752064c0031681031e0018b3c8187000c59f40c180062d1205ec003145d02ee0018a7e8173000c49440b7800624aa059c003151902c60018a908153000c54540a78006266204ec0031525026e0018a6a812b000c5a1408980062d8a042c00313cd01e60018b5c80ef000c5b5406f80062bea034c003157501960018a5c80c7000c509405f80062b2a02ec0031599016e0018ac88097000c563404980062b3a022c003135500fe0018aa68077000c4f04031800627a2016c003137500a60018a02804f000c5204023800628f200ec0031475005600189868017000c51f40079486000e613801d000600544eb800b000e138405989d8803b00741c4836f0006001c00a800b09c227ac37a81c3008623a4451801d06de0db400180070016138429d401d8006001c00a800b01fa33d40118033003a0a244cd8003000e005400584e10c1e039200ec627181a01fc00a823d0cc60072011c003000e002c67a8627181a17ac00a80c913920794063402189de028200ec0150006001c005841513110056001806f000d002e00e800b13da00544c6838d0006001c44189db008a00844fc84e713e6037469b86270c4a30346d886451362053c2f0843502ed008600e800b0006001c00a803b1319007600a800b0292000c0038019130a00ec4ee401580b2218c0058003000e007400a89f909ce27b44f983890006276c0228d3701ba189c606807f0c8a198c093814f1362095404a821f00f1007600c8003000e00741058084803b0064001800713ba005604d801c8017000c003800b002a0dcc017807d181a189c2738d37149900560a480148017005402c80270046000c003800b04160d9405585230052073c370829712de02841b18021096e2eea014c015004e008c001800706ca002c1b181bd0ffd009e0118003000e341400585108047005400c804500860d943ed83c519ae0e1c02c807700b60d2200ac003000e005454a8c0d0c4e33fc69b8b4e803b0e2c26a80230d2d00560018019002a34cc28840158006139c0034003800621c400a801d0006082c0dd86b913190076018801d0d6a0074013803106be193a013c015003a082c0dd8a4d07121884005c20b098213a4005402386b620a4055401586ba009c00c8023002a27bc01a8bcb134227d40348bd4804f0d7400c8015004627bc4e880650c89009618e80cc80470d744498002802b009400e8477002a25940114015804a00541af8bcb00322bac54a8661083a30341d5862716761ef454e4025804a007200ac01d004a259400a835f003211dc0e1802312ea19145e584e7037a300c2e086cb06360c642dc804b00920984073888c804b0d7c4494003800600b400e8007005200941ae8019004d00961ae8025004f34841f7402586ba348405e8027072a189c31686130cb62074691841d123e233447184cd004a27ac02e89f0805300b4003802918820d7400c83ee8053000c016801d000e040401f806300522e1c02f838d1319017e5c389b1116e27e2014c0630c12055c02f8147071200a41ad87db078201d45c380d68053169420e802880eb050c07882510a4100fe001802d003a001c1ae803f0112050c0ef803500ea27bc2f7868f0215022604489ef17962682044c03f006a16d43138c0d0bde0c9c4cd4075871600d426687b719ba10743e1405f970e27ca001c05f005a001c0018d211b81000e003801d005a017c0318075170e000c4c64075800e0074016805f00c62e1c03a8c4113f101d600e8007005a2e1c0534063970e27b202fc01d000e0d740318089003201d401a801901522744266802700be230c093809d183102a600c813b004d02266908063803223dc03189cb13de27ac4d6869d07e60a9423580d480c7018c0e180190b622742031c01900c6204c47b8035003202244d989f503ae0a941c4808101aa16f40e88c60811300d419880890d6626ba044c38b002101d64f78673131100961fd8024804f128c0138065981a308c4fa405f81b6017a031c03f0fd6128c01385bd13de263c6d889f480bf2cbc01388e2807f26cc11e8026805b00b400e89c1000e06ec3388980805b007400c89c3000e0cdc4df89c5003a))) (q (ReplayFast.packedGroup 6 0x140e385a505f2350c44083d701550016000820b0202055c666805906b22eb42d24003800201440158ccd03ca008c0018001037e0034017802308d6075c040805b0096171400285ed18d500ae0008ccd03ca06fc006802f004601740898001011218240a3820b0202055c07f802b0162050c12881b68057008c61e805c8053039c04e80b30a2a02a2013c4d7099603f2011cd21000100762b68569029d0056000805502b6023a005c7090e0e084c3824007984e0032000c01d000e309c00080190016056400a400180460034013803b006600f40008c43026e04ec098802900a2025c015403d8b8a19440038569098a0812019c331006500ee01183ed001a00bc003803b009e014201dc0230016009c0068149000e000400b836101a625640ef8029095600bc30880a4800b0e3c1f6846b000a1aca00acc270029006e0728039005e006c2348d6c806f02b402980a8806b03fc0b84031854a00c2019c6ff17321842018c4690a1a0fc4077402d89be134c0af8094801f003c071802d006211dc09c4031805a13040648017018100b600088bf184e033400786eb01c5003e016800f019200c40348c27019a00bc06180c7071e119c00081310bde16f46438c4e801f030c61380cd005e00b4018800f00d2031c09885ef0b7a0fcc195800101722e340ab86090b4a093c17c8147090a33c46e4400f80d20144085812f010217142de85ed171a2544007810d07e6030a018cd21000100b6000802d017600c412e847a806302540af8469184e033454a85c50ca200b405d8001006200cc2608479083a076c12a8220806700c404a800103f202dc05c81db060900c60348095184e033454a85bd171a17142f6800100a232dc083402d812a000461b814702a6030c61e80688003000405e402b8002018a014c0010051009e000802680470004011401d8002007200ac0010029002e000800a800f0004003401b80360064008c4e509ae0392006c00d0022000400a80cd021e06ea006c0d1002200ec0188001019a0cc400c8085071e0fb423583770c860054643800c802300440a480f0802300d401d800101a200ac00a810505120114620881702ae021403a838f00220142015c3bb008200ac1b2834a805700cc015801901e21074234802d003203c409c8c0e80670a24476402b800200b406883ed002a021402c836519ae0d5c0788433014500066138001197200aa006c3ed19d10006015800101e200340538cd70ce60332015c03700f200dc01e8033005600dc232802f0112042404a881100ba0d8428c813b01320142019c02b006e00bc0238033008621340444043806e01e201ec00d016100ce02e800d051202c2015c0370109003601b802b009200340a480fc801b00ac0068047006601f42e285bd0b8219442f685b9008611a401b810908ca011c044803d00f100ae0f7802a809300ac0f78037001a02541b08bcb00f100ae0068049072630cc2e58c0d18ba00ac00080dc809300dc00680491816172c606805e809300dc044402b801a006401580610b7a2e3c02440618032017e62e8078805700341c98c330b96303462e802b0292031a024cc0b011100ae1b08033186615042e58c0d0c2636d4251400d984e00ac066814900ca00cc252805f190200ec0328033094a017c0248c8108ce0e4c0688061008a07bc006406180ca00cc2528049011601442618137027e018427686aa80c300cc0328049094a017c6408061017d01960158037010a147c04a406187da0342015c673066e00ac613808480bf309c030808480a704dc0988064800b00146324013805e0e3c1f681c500fa004c2ec403d823215942b78b8f005e011c2e6884d0bca004c19a8333029a0aa40ec4037806e006401e805f005603ac0298ab901e2011c017884d01b9014e00c803d01d600dc02f80e7119e012661380f0807b01b40288037000601fc2e285bd0bda2e3401e805b0266035a01ec06d00a200f4015804900da2ae40288037009601142b88047005e014a036c04911d200aa024c037184e012403680b3014e046c054406d80e2035c019811d01a9012602d8065009602b441185c3174a1454024406b8e3e0bac3d2406791d2014201bc037184e00ac144801900d6006401b806d00ce00bc06980a1028a01ce2b4812880cf00dc033406d806e048c049812080d703ac07380dd01ca16bc078406781ae024c06f403780560d9401b405380fa17042dc85c50ca2010e23480b4806f00ac10581030512006460b803701d603e407380dd01e20e4409b82e1028e03a409b803300f6170c5d283ed008623546778051075604fc08886310696315408f4037982e00ac1448019006e0144065846900560a2401a807f008e019c2e285c10ca216e408c40378de2082c081813f00a601cc01b842f084e01aa033c4690056082c08182890152036426b8115196a014420e8072806b00ec01a80a680a7076c19585a5049e10bc0438876806b045c018402b80560234017815f0296031a015c0350282006407d80470106014c07c886701d60374426802b00bd014e07d8083024a03ec041814100a6019c0238035109a0a4c01f406781ae019c025405380da051c0aa815100a603cc07a815c810703ec00c808281f700640a081610242309c08280fb1a1a00ec2de8db1008a00ae036815500550586617810e8107) (q (ReplayFast.packedGroup 5 0x402487548007000c01881370002014c38740038ad211a400d400180120014008800f0066002402a80030982009c26f800110ce03e402c832900150026004800f000e000c01781370062137c039400f801e078401d400f83c2001c62185c3174a00640048005000601442b688d50e46123438f84d3011100260028003001200640f0805100760c7438a807901ae161459687248013004c00280dd00b6003c0288009007e01e438f803701ae00e42c285890f4d0026002801301ba003c02880f701b60c7c00e8037002a002402c80230069007600280dd00b60046024871e801f0aec09a812b0afe1c8a002c007024e001406b8c430b8a196c0078033000a001c06b81271886171432d801f001f000c00c807909a61b92002c0050032000c007802b0112134c0f481e1004a0142007c007024e310c2e18ba5000a23540f08050800b00cc007804d05ce0bac00e8011063e049c0038003152a1d9c2e18ba5000a332407580f3018a013c05780ed0e15007600e801f8092003e1728007001e049c0054011800e003c093803f00220074172800a802300fc013812700d600fc013809e8017002c2b082eb00d61c542f385a30fda1c82005c01f00060f8c1ed80290a0e0b9c008800a8053356c371400b8006058c0b583e307b61b8c6ad878d0016015c06782f10ec9006e00d8002800b00140144001805a000201dc005019500de00280368073008c0884031800a039a015c0050165004e00280a8801b001404e4003984e010c000800d000a199c0204001808e00040a4804a8003004c01d84770006011401e8005008200fc00880210b0a207c0288001027e359c3f981370085004e0018045007a00140208043025a004c025803f0022008428a863500a61aac5cc40138292011a001c043000a010409b80190006017a002c01300220014613800d0056004c01c82890086012c01d81310062019a015c6eb03ca00aa01ccc27001a003e02a800e80231304008805c8027335c01c8c27001a0064024801701b201dc00980d48073011c02a8049002e00e2007c00f0185006e613800d005e0184376400f80aa006c00780c701822a541d5813c8037015406440038006006a008c00300210086001802080c3000c09c405f8006048a02ec003014100064e4800080b7000c4224039800600e202cc0910001015600080030375014e69c8000809f334c000404b80060392024c00301a5011e00180e2808b000c07040438006037a020c003013500fe00184f0807b000c037403b800600fa019c00303c500ae5dd80008047054c000400580b20002001c001188200041058101000633340ab80ff065a) (ReplayFast.packedGroup 1 0x300020064024805c8007000c003800101b2003433380c0800700040a48020800301240008149002d000600180dd00b6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22352 : (runProg 6 (evenMask 217) (s22352,get4 s22352 0) p22352).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.H2 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1055 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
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
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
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
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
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
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 42, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [24, 58] 0 1 (by decide))
  have Z5882 := (m.poolC false [6] [24, 58] 0 1 (by decide))
  have Z5887 := (m.poolC false [9] [24, 58] 1 0 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6165 := (m.poolC false [6, 63] [24] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6213 := (m.poolC false [9, 46] [24] 0 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6229 := (m.poolC false [9, 63] [24] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 54] [58] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6661 := (m.poolC false [45, 53] [24] 0 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6663 := (m.poolC false [45, 53] [58] 0 0 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6677 := (m.poolC false [46, 53] [24] 0 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6679 := (m.poolC false [46, 53] [58] 0 0 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6683 := (m.poolC false [46, 54] [58] 0 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6703 := (m.poolC false [53, 54] [58] 0 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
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
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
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
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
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
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h6 h8 h21 h22 h38 h52 h72 h80 h82 h85 h99 h103 h108 h112
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u70 := (R u6 Z247 6)
  have u16 := (R u80 Z777 80)
  have u18 := (R u82 Z883 82)
  have u27 := Z1360
  have u91 := Z1361
  have u35 := (R u99 Z1765 99)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u48 := (R u112 Z2435 112)
  have u111 := (R u112 (R u108 (R u80 Z2468 80) 108) 112)
  have u110 := (R u112 (R u108 (R u80 Z2474 80) 108) 112)
  have u104 := (R u112 (R u108 (R u80 Z2479 80) 108) 112)
  have u128 := (R u112 (R u108 (R u80 Z2480 80) 108) 112)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have u97 := (R u101 (R u99 (R u65 Z1698 65) 99) 101)
  have good : Claims4 f s22352 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5379,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1196 u85 85),Z7043,(R Z1196 u85 85),(R Z1196 u85 85)⟩,(R (R Z2351 u38 38) u48 48),Z3596⟩,⟨⟨(R (R (R u6 (R Z272 u5 5) 6) u22 22) u38 38),Z6018,(R (R (R u6 (R Z272 u5 5) 6) u22 22) u38 38),(R (R (R u6 (R Z272 u5 5) 6) u22 22) u38 38)⟩,⟨(R u27 Z1396 27),(R Z7251 u110 110),(R u27 Z1396 27),(R u27 Z1396 27)⟩,Z2784,(R (R Z3994 u8 8) u72 72)⟩,⟨⟨Z621,(R Z6470 u110 110),Z621,Z621⟩,⟨(R u91 Z1580 91),(R (R Z7666 u104 104) u128 128),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u121 Z2933 121),Z4730⟩,⟨⟨(R u82 Z916 82),Z6736,(R u82 Z916 82),(R u82 Z916 82)⟩,(R u101 Z1902 101),(R (R Z3210 u110 110) u128 128),(R (R Z4857 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z5463 u22 22),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1234,(R Z7117 u128 128),Z1234,Z1234⟩,(R u52 Z2553 52),Z3668⟩,⟨⟨(R u65 Z443 65),(R Z6138 u104 104),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1446,(R Z7292 u128 128),Z1446,Z1446⟩,Z2804,Z4118⟩,⟨⟨Z668,Z6522,Z668,Z668⟩,⟨(R Z1629 u16 16),(R (R Z7706 u104 104) u110 110),(R Z1629 u16 16),(R Z1629 u16 16)⟩,(R u57 Z2955 57),(R (R Z4765 u8 8) u72 72)⟩,⟨⟨(R u82 Z934 82),Z6762,(R u82 Z934 82),(R u82 Z934 82)⟩,(R u121 Z2100 121),Z3279,(R (R Z4895 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5783,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z7150 u104 104),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,(R u52 Z2651 52),Z3752⟩,⟨⟨Z507,(R Z6202 u104 104),Z507,Z507⟩,⟨Z1504,Z7359,Z1504,Z1504⟩,Z2859,Z4310⟩,⟨⟨Z703,(R (R Z6606 u104 104) u110 110),Z703,Z703⟩,⟨Z1751,(R Z7745 u104 104),Z1751,Z1751⟩,(R u121 (R u91 Z3040 91) 121),(R (R Z4795 u8 8) u72 72)⟩,⟨⟨(R u82 Z1016 82),Z6826,(R u82 Z1016 82),(R u82 Z1016 82)⟩,Z2170,Z3375,Z5083⟩⟩,⟨⟨⟨Z161,Z5958,Z161,Z161⟩,⟨(R u27 Z1377 27),Z7185,(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u52 Z2667 52),Z3841⟩,⟨⟨(R u91 Z558 91),Z6254,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1537,Z7633,Z1537,Z1537⟩,Z2875,Z4550⟩,⟨⟨(R u80 Z806 80),(R Z6663 u110 110),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u52 Z1834 52),(R (R Z7809 u104 104) u111 111),(R u52 Z1834 52),(R u52 Z1834 52)⟩,Z3158,(R (R Z4827 u8 8) u72 72)⟩,⟨⟨(R u82 Z1139 82),(R (R Z6857 u104 104) u110 110),(R u82 Z1139 82),(R u82 Z1139 82)⟩,(R u108 Z2265 108),Z3446,Z5151⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z5408,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1200 u85 85),Z7050,(R Z1200 u85 85),(R Z1200 u85 85)⟩,Z2401,Z3613⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z6024,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u27 Z1401 27),(R Z7256 u128 128),(R u27 Z1401 27),(R u27 Z1401 27)⟩,Z2792,(R (R Z4010 u8 8) u72 72)⟩,⟨⟨(R Z640 u5 5),(R Z6490 u128 128),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u91 Z1590 91),(R (R Z7677 u110 110) u128 128),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u121 Z2939 121),(R (R Z4747 u8 8) u72 72)⟩,⟨⟨(R u82 Z922 82),(R Z6742 u110 110),(R u82 Z922 82),(R u82 Z922 82)⟩,(R u37 Z1960 37),(R (R Z3258 u111 111) u128 128),(R (R Z4866 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5599,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1245,(R Z7123 u111 111),Z1245,Z1245⟩,Z2584,Z3691⟩,⟨⟨Z459,Z6158,Z459,Z459⟩,⟨Z1470,(R Z7337 u110 110),Z1470,Z1470⟩,Z2829,Z4174⟩,⟨⟨(R u6 Z676 6),(R Z6538 u104 104),(R u6 Z676 6),(R u6 Z676 6)⟩,⟨(R u80 Z1644 80),(R (R Z7711 u104 104) u128 128),(R u80 Z1644 80),(R u80 Z1644 80)⟩,(R u121 Z2976 121),(R (R Z4773 u8 8) u72 72)⟩,⟨⟨(R u91 Z967 91),Z6769,(R u91 Z967 91),(R u91 Z967 91)⟩,(R Z2112 u97 97),Z3322,(R (R Z4901 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5854,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1329 u18 18),(R Z7161 u110 110),(R Z1329 u18 18),(R Z1329 u18 18)⟩,(R u52 Z2655 52),Z3763⟩,⟨⟨Z511,Z6221,Z511,Z511⟩,⟨Z1512,(R (R Z7372 u104 104) u111 111),Z1512,Z1512⟩,Z2863,Z4382⟩,⟨⟨Z738,(R Z6617 u104 104),Z738,Z738⟩,⟨(R Z1761 u97 97),(R Z7756 u110 110),(R Z1761 u97 97),(R Z1761 u97 97)⟩,(R u57 Z3106 57),(R (R (R Z4799 u8 8) u22 22) u72 72)⟩,⟨⟨(R u82 Z1027 82),(R Z6831 u104 104),(R u82 Z1027 82),(R u82 Z1027 82)⟩,(R u99 Z2211 99),Z3382,(R Z5090 u22 22)⟩⟩,⟨⟨⟨(R Z167 u8 8),Z5982,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u91 Z1381 91),Z7228,(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R u37 (R u21 Z2710 21) 37),Z3866⟩,⟨⟨(R u80 Z592 80),(R Z6270 u110 110),(R u80 Z592 80),(R u80 Z592 80)⟩,⟨Z1545,Z7640,Z1545,Z1545⟩,Z2879,Z4586⟩,⟨⟨(R u80 Z815 80),(R (R Z6670 u110 110) u128 128),(R u80 Z815 80),(R u80 Z815 80)⟩,⟨(R u108 (R u99 Z1853 99) 108),(R (R Z7816 u104 104) u128 128),(R u108 (R u99 Z1853 99) 108),(R u108 (R u99 Z1853 99) 108)⟩,Z3172,(R (R Z4838 u8 8) u72 72)⟩,⟨⟨(R u21 Z1152 21),(R (R Z6862 u104 104) u128 128),(R u21 Z1152 21),(R u21 Z1152 21)⟩,(R u108 Z2273 108),Z3517,Z5180⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5432 u22 22),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1210,Z7058,Z1210,Z1210⟩,(R Z2407 u48 48),Z3632⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z6105,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u91 Z1422 91),(R Z7270 u104 104),(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2796,(R (R Z4034 u8 8) u72 72)⟩,⟨⟨Z648,Z6495,Z648,Z648⟩,⟨(R u91 Z1597 91),Z7685,(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u121 Z2943 121),(R (R Z4755 u8 8) u72 72)⟩,⟨⟨(R u82 Z926 82),Z6748,(R u82 Z926 82),(R u82 Z926 82)⟩,(R u37 Z1973 37),Z3265,(R (R Z4877 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5748,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1251 u72 72),(R Z7131 u110 110),(R Z1251 u72 72),(R Z1251 u72 72)⟩,(R Z2588 u116 116),Z3713⟩,⟨⟨Z478,(R Z6168 u128 128),Z478,Z478⟩,⟨(R Z1494 u85 85),(R Z7345 u104 104),(R Z1494 u85 85),(R Z1494 u85 85)⟩,Z2839,Z4214⟩,⟨⟨(R u6 Z680 6),(R Z6550 u111 111),(R u6 Z680 6),(R u6 Z680 6)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z7724 u111 111),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R u121 Z2980 121),(R (R Z4782 u8 8) u72 72)⟩,⟨⟨(R u91 Z977 91),Z6776,(R u91 Z977 91),(R u91 Z977 91)⟩,(R Z2140 u44 44),Z3339,Z4910⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5870,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1345,(R (R Z7166 u111 111) u128 128),Z1345,Z1345⟩,(R u52 Z2659 52),Z3816⟩,⟨⟨(R u27 Z522 27),Z6225,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R Z1521 u22 22),(R (R Z7383 u110 110) u111 111),(R Z1521 u22 22),(R Z1521 u22 22)⟩,Z2867,Z4466⟩,⟨⟨(R u80 Z751 80),(R Z6621 u104 104),(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R u99 Z1811 99),(R Z7761 u111 111),(R u99 Z1811 99),(R u99 Z1811 99)⟩,(R u121 Z3137 121),(R (R (R Z4803 u8 8) u22 22) u72 72)⟩,⟨⟨(R u21 Z1055 21),Z6837,(R u21 Z1055 21),(R u21 Z1055 21)⟩,(R u112 (R u108 Z2254 108) 112),Z3390,(R Z5100 u22 22)⟩⟩,⟨⟨⟨Z191,(R Z5997 u104 104),Z191,Z191⟩,⟨(R u91 Z1385 91),Z7238,(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R u101 Z2732 101),Z3879⟩,⟨⟨(R u80 Z603 80),(R Z6289 u128 128),(R u80 Z603 80),(R u80 Z603 80)⟩,⟨Z1549,(R Z7647 u111 111),Z1549,Z1549⟩,(R (R Z2909 u104 104) u128 128),Z4638⟩,⟨⟨(R u80 (R Z824 u72 72) 80),(R Z6679 u111 111),(R u80 (R Z824 u72 72) 80),(R u80 (R Z824 u72 72) 80)⟩,⟨(R u37 Z1882 37),(R (R (R Z7836 u110 110) u111 111) u128 128),(R u37 Z1882 37),(R u37 Z1882 37)⟩,Z3178,(R (R Z4847 u8 8) u72 72)⟩,⟨⟨Z1180,(R (R Z6873 u110 110) u128 128),Z1180,Z1180⟩,(R u37 Z2285 37),Z3545,Z5188⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5450 u22 22),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1225 u8 8) u22 22),Z7107,(R (R Z1225 u8 8) u22 22),(R (R Z1225 u8 8) u22 22)⟩,(R u121 Z2529 121),Z3641⟩,⟨⟨(R u1 Z411 1),Z6125,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u91 Z1427 91),(R Z7281 u110 110),(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2800,Z4070⟩,⟨⟨Z657,(R Z6504 u104 104),Z657,Z657⟩,⟨Z1608,(R Z7692 u111 111),Z1608,Z1608⟩,(R u57 Z2949 57),(R (R Z4759 u8 8) u72 72)⟩,⟨⟨(R u82 Z930 82),(R Z6756 u104 104),(R u82 Z930 82),(R u82 Z930 82)⟩,(R (R (R Z2035 u8 8) u38 38) u48 48),Z3271,(R (R Z4891 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5752,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z7136 u128 128),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,(R Z2642 u116 116),Z3746⟩,⟨⟨Z497,Z6189,Z497,Z497⟩,⟨(R Z1499 u85 85),(R Z7352 u128 128),(R Z1499 u85 85),(R Z1499 u85 85)⟩,(R Z2853 u103 103),Z4290⟩,⟨⟨Z690,Z6563,Z690,Z690⟩,⟨Z1726,(R Z7731 u128 128),Z1726,Z1726⟩,(R u57 (R u27 Z3014 27) 57),(R (R Z4788 u8 8) u72 72)⟩,⟨⟨Z989,Z6819,Z989,Z989⟩,(R u108 Z2157 108),Z3353,Z5003⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z5882,(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨(R u82 Z1353 82),Z7177,(R u82 Z1353 82),(R u82 Z1353 82)⟩,(R u52 Z2663 52),Z3823⟩,⟨⟨(R u91 Z550 91),Z6245,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1532,(R Z7390 u111 111),Z1532,Z1532⟩,(R u52 Z2871 52),Z4534⟩,⟨⟨(R u80 Z758 80),(R (R Z6626 u104 104) u128 128),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R (R u99 (R Z1817 u97 97) 99) u103 103),(R (R (R Z7803 u104 104) u110 110) u111 111),(R (R u99 (R Z1817 u97 97) 99) u103 103),(R (R u99 (R Z1817 u97 97) 99) u103 103)⟩,(R u121 Z3144 121),(R (R (R Z4811 u8 8) u22 22) u72 72)⟩,⟨⟨(R (R u21 (R Z1067 u5 5) 21) u22 22),(R Z6843 u111 111),(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R u21 (R Z1067 u5 5) 21) u22 22)⟩,(R u112 (R u108 Z2260 108) 112),Z3433,Z5138⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),(R Z6006 u110 110),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u91 Z1390 91),Z7245,(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R (R Z2776 u22 22) u38 38),(R (R Z3982 u8 8) u72 72)⟩,⟨⟨(R u108 Z607 108),Z6455,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u27 Z1554 27),(R (R Z7661 u104 104) u110 110),(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u57 Z2925 57),Z4698⟩,⟨⟨(R u82 Z910 82),Z6701,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R u101 Z1891 101),(R Z7846 u111 111),(R u101 Z1891 101),(R u101 Z1891 101)⟩,Z3202,(R (R Z4853 u8 8) u72 72)⟩,⟨⟨Z1184,Z6881,Z1184,Z1184⟩,(R (R Z2325 u110 110) u111 111),Z3564,(R Z5313 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5403,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1197 u85 85),(R Z7045 u104 104),(R Z1197 u85 85),(R Z1197 u85 85)⟩,(R (R Z2353 u38 38) u48 48),Z3598⟩,⟨⟨Z300,Z6020,Z300,Z300⟩,⟨(R u27 Z1397 27),(R Z7252 u111 111),(R u27 Z1397 27),(R u27 Z1397 27)⟩,Z2786,(R (R Z3995 u8 8) u72 72)⟩,⟨⟨Z622,(R Z6473 u111 111),Z622,Z622⟩,⟨(R u91 Z1584 91),(R (R Z7673 u110 110) u111 111),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u121 Z2934 121),(R (R Z4733 u8 8) u72 72)⟩,⟨⟨(R u82 Z918 82),Z6737,(R u82 Z918 82),(R u82 Z918 82)⟩,(R u101 Z1903 101),Z3211,(R (R Z4858 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z5506 u22 22),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1236,Z7118,Z1236,Z1236⟩,Z2573,Z3670⟩,⟨⟨(R u65 Z447 65),(R Z6145 u110 110),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1447,Z7332,Z1447,Z1447⟩,Z2805,Z4142⟩,⟨⟨Z669,Z6525,Z669,Z669⟩,⟨(R u80 Z1635 80),(R (R Z7707 u104 104) u111 111),(R u80 Z1635 80),(R u80 Z1635 80)⟩,(R u57 Z2956 57),(R (R Z4766 u8 8) u72 72)⟩,⟨⟨(R u82 Z935 82),(R Z6763 u128 128),(R u82 Z935 82),(R u82 Z935 82)⟩,(R u121 Z2102 121),Z3282,(R (R Z4898 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z5785,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z7151 u104 104) u128 128),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,(R u52 Z2652 52),Z3754⟩,⟨⟨Z508,(R Z6209 u110 110),Z508,Z508⟩,⟨Z1506,Z7360,Z1506,Z1506⟩,(R u52 Z2860 52),(R Z4314 u22 22)⟩,⟨⟨(R u80 Z709 80),(R (R Z6608 u104 104) u110 110),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨Z1752,(R Z7746 u104 104),Z1752,Z1752⟩,(R u121 (R u91 Z3041 91) 121),(R (R Z4796 u8 8) u72 72)⟩,⟨⟨(R u82 Z1018 82),Z6827,(R u82 Z1018 82),(R u82 Z1018 82)⟩,(R (R Z2194 u35 35) u44 44),Z3376,Z5084⟩⟩,⟨⟨⟨(R Z163 u8 8),Z5961,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u91 Z1378 91),Z7186,(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R u52 Z2672 52),Z3854⟩,⟨⟨Z560,(R Z6261 u104 104),Z560,Z560⟩,⟨Z1539,(R Z7635 u104 104),Z1539,Z1539⟩,(R u52 Z2876 52),Z4574⟩,⟨⟨(R u112 (R u80 Z807 80) 112),(R Z6665 u110 110),(R u112 (R u80 Z807 80) 112),(R u112 (R u80 Z807 80) 112)⟩,⟨(R u52 Z1837 52),(R (R Z7810 u104 104) u111 111),(R u52 Z1837 52),(R u52 Z1837 52)⟩,Z3162,(R (R Z4828 u8 8) u72 72)⟩,⟨⟨(R (R Z1145 u70 70) u85 85),(R (R Z6858 u104 104) u111 111),(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,(R u112 (R u108 Z2266 108) 112),Z3447,Z5153⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z5409,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1201,Z7051,Z1201,Z1201⟩,(R Z2403 u48 48),Z3614⟩,⟨⟨(R (R Z324 u5 5) u8 8),(R Z6028 u128 128),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u27 Z1402 27),(R (R Z7266 u104 104) u110 110),(R u27 Z1402 27),(R u27 Z1402 27)⟩,Z2793,(R (R Z4014 u8 8) u72 72)⟩,⟨⟨(R Z642 u5 5),(R Z6492 u128 128),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u91 Z1591 91),(R Z7679 u111 111),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u121 Z2940 121),(R (R Z4749 u8 8) u72 72)⟩,⟨⟨(R u82 Z923 82),(R Z6743 u111 111),(R u82 Z923 82),(R u82 Z923 82)⟩,(R u37 Z1961 37),(R Z3259 u128 128),(R (R Z4867 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z5613,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R Z1248 u72 72),Z7125,(R Z1248 u72 72),(R Z1248 u72 72)⟩,(R u82 Z2585 82),Z3692⟩,⟨⟨Z471,Z6161,Z471,Z471⟩,⟨Z1476,(R Z7338 u111 111),Z1476,Z1476⟩,Z2830,Z4175⟩,⟨⟨Z677,(R Z6540 u104 104),Z677,Z677⟩,⟨(R u80 Z1646 80),(R Z7720 u110 110),(R u80 Z1646 80),(R u80 Z1646 80)⟩,(R u121 Z2977 121),(R (R Z4778 u8 8) u72 72)⟩,⟨⟨(R u91 Z970 91),(R Z6771 u104 104),(R u91 Z970 91),(R u91 Z970 91)⟩,Z2117,Z3326,(R (R Z4902 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5857,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1330,(R (R Z7162 u110 110) u128 128),Z1330,Z1330⟩,(R u52 Z2656 52),Z3799⟩,⟨⟨Z512,Z6222,Z512,Z512⟩,⟨Z1513,(R Z7374 u104 104),Z1513,Z1513⟩,(R u52 Z2864 52),Z4410⟩,⟨⟨Z739,(R Z6618 u104 104),Z739,Z739⟩,⟨(R Z1762 u97 97),(R Z7757 u110 110),(R Z1762 u97 97),(R Z1762 u97 97)⟩,(R u57 Z3112 57),(R (R (R Z4800 u8 8) u22 22) u72 72)⟩,⟨⟨(R u82 Z1029 82),(R Z6833 u110 110),(R u82 Z1029 82),(R u82 Z1029 82)⟩,(R u112 (R u108 Z2250 108) 112),Z3384,(R Z5091 u22 22)⟩⟩,⟨⟨⟨(R Z188 u72 72),Z5985,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u91 Z1382 91),(R Z7230 u104 104),(R u91 Z1382 91),(R u91 Z1382 91)⟩,(R u37 (R u21 Z2716 21) 37),Z3868⟩,⟨⟨(R u80 Z596 80),(R Z6273 u111 111),(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1546,(R Z7642 u128 128),Z1546,Z1546⟩,Z2889,Z4606⟩,⟨⟨(R u112 (R u80 Z816 80) 112),(R (R Z6672 u110 110) u128 128),(R u112 (R u80 Z816 80) 112),(R u112 (R u80 Z816 80) 112)⟩,⟨(R u108 Z1859 108),(R (R Z7817 u104 104) u128 128),(R u108 Z1859 108),(R u108 Z1859 108)⟩,Z3173,(R (R Z4843 u8 8) u72 72)⟩,⟨⟨Z1158,(R (R Z6869 u110 110) u111 111),Z1158,Z1158⟩,Z2276,Z3519,Z5183⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5439 u22 22),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1219,(R Z7060 u104 104),Z1219,Z1219⟩,(R u57 Z2490 57),Z3633⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z6106,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u91 Z1423 91),(R (R Z7271 u104 104) u128 128),(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2797,(R (R Z4038 u8 8) u72 72)⟩,⟨⟨Z650,(R Z6501 u104 104),Z650,Z650⟩,⟨(R u91 Z1598 91),(R Z7686 u128 128),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u121 Z2945 121),(R (R Z4756 u8 8) u72 72)⟩,⟨⟨(R u82 Z927 82),Z6752,(R u82 Z927 82),(R u82 Z927 82)⟩,(R u37 Z1974 37),Z3266,(R (R Z4880 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z5749,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z1252 u72 72),(R Z7132 u111 111),(R Z1252 u72 72),(R Z1252 u72 72)⟩,Z2594,Z3724⟩,⟨⟨Z484,Z6169,Z484,Z484⟩,⟨(R Z1495 u85 85),(R Z7347 u110 110),(R Z1495 u85 85),(R Z1495 u85 85)⟩,Z2841,Z4242⟩,⟨⟨Z681,Z6558,Z681,Z681⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z7725 u111 111),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,(R u121 Z2981 121),(R (R (R Z4784 u8 8) u22 22) u72 72)⟩,⟨⟨(R u91 Z979 91),Z6777,(R u91 Z979 91),(R u91 Z979 91)⟩,(R u108 Z2145 108),Z3341,Z4917⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z5871,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨(R u82 Z1347 82),Z7170,(R u82 Z1347 82),(R u82 Z1347 82)⟩,(R u52 Z2660 52),Z3817⟩,⟨⟨(R u91 Z541 91),Z6226,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R Z1525 u22 22),(R Z7385 u110 110),(R Z1525 u22 22),(R Z1525 u22 22)⟩,Z2868,Z4502⟩,⟨⟨(R u80 Z752 80),(R Z6622 u104 104),(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R (R u99 (R Z1812 u97 97) 99) u103 103),(R (R Z7762 u111 111) u128 128),(R (R u99 (R Z1812 u97 97) 99) u103 103),(R (R u99 (R Z1812 u97 97) 99) u103 103)⟩,(R u121 Z3138 121),(R (R (R Z4807 u8 8) u22 22) u72 72)⟩,⟨⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),(R Z6838 u128 128),(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,(R u112 (R u108 Z2255 108) 112),Z3415,Z5116⟩⟩,⟨⟨⟨(R Z192 u72 72),(R Z5998 u104 104),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u91 Z1387 91),(R Z7240 u104 104),(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u101 Z2734 101),Z3881⟩,⟨⟨(R u108 (R u80 Z604 80) 108),Z6449,(R u108 (R u80 Z604 80) 108),(R u108 (R u80 Z604 80) 108)⟩,⟨Z1550,Z7649,Z1550,Z1550⟩,(R (R (R Z2910 u104 104) u116 116) u128 128),Z4678⟩,⟨⟨Z830,(R Z6681 u111 111),Z830,Z830⟩,⟨(R u37 Z1883 37),(R Z7840 u110 110),(R u37 Z1883 37),(R u37 Z1883 37)⟩,Z3179,(R (R Z4849 u8 8) u72 72)⟩,⟨⟨Z1181,(R Z6875 u111 111),Z1181,Z1181⟩,(R u37 Z2291 37),Z3546,Z5189⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5452 u22 22),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1227 u8 8) u22 22),Z7108,(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,(R Z2537 u97 97),Z3661⟩,⟨⟨(R u65 Z434 65),Z6126,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1428 91),(R (R Z7282 u110 110) u128 128),(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2801,Z4082⟩,⟨⟨Z660,(R Z6509 u110 110),Z660,Z660⟩,⟨Z1617,Z7694,Z1617,Z1617⟩,(R u57 Z2950 57),(R (R Z4762 u8 8) u72 72)⟩,⟨⟨(R u82 Z931 82),(R Z6758 u110 110),(R u82 Z931 82),(R u82 Z931 82)⟩,(R (R (R Z2037 u8 8) u38 38) u48 48),Z3273,(R (R Z4892 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z5778,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z7146 u104 104) u110 110),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,(R u52 Z2648 52),Z3747⟩,⟨⟨Z502,Z6194,Z502,Z502⟩,⟨Z1500,(R Z7354 u104 104),Z1500,Z1500⟩,(R Z2855 u103 103),Z4294⟩,⟨⟨(R u6 Z691 6),Z6564,(R u6 Z691 6),(R u6 Z691 6)⟩,⟨(R Z1734 u38 38),(R Z7732 u128 128),(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R u57 (R u27 Z3015 27) 57),(R (R Z4789 u8 8) u72 72)⟩,⟨⟨(R u52 Z999 52),(R Z6821 u104 104),(R u52 Z999 52),(R u52 Z999 52)⟩,(R u108 Z2158 108),Z3359,(R Z5073 u22 22)⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z5887,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨Z1356,Z7178,Z1356,Z1356⟩,(R u52 Z2664 52),Z3824⟩,⟨⟨(R u91 Z554 91),Z6246,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1533,(R (R Z7391 u111 111) u128 128),Z1533,Z1533⟩,(R u52 Z2872 52),Z4538⟩,⟨⟨Z761,(R (R Z6628 u104 104) u128 128),Z761,Z761⟩,⟨Z1818,(R (R Z7805 u104 104) u110 110),Z1818,Z1818⟩,(R u121 Z3149 121),(R (R Z4814 u8 8) u72 72)⟩,⟨⟨(R u82 Z1132 82),Z6845,(R u82 Z1132 82),(R u82 Z1132 82)⟩,(R u112 (R u108 Z2261 108) 112),Z3437,Z5139⟩⟩,⟨⟨⟨(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38),(R Z6009 u111 111),(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38),(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38)⟩,⟨(R u91 Z1391 91),Z7246,(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R (R Z2777 u22 22) u38 38),(R (R Z3986 u8 8) u72 72)⟩,⟨⟨(R u80 Z608 80),Z6456,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨(R u27 Z1566 27),(R (R Z7662 u104 104) u111 111),(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u57 Z2929 57),Z4714⟩,⟨⟨(R u82 Z911 82),Z6703,(R u82 Z911 82),(R u82 Z911 82)⟩,⟨(R u101 Z1892 101),(R (R Z7847 u111 111) u128 128),(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R (R Z3205 u110 110) u128 128),(R (R Z4854 u8 8) u72 72)⟩,⟨⟨Z1193,(R Z6882 u128 128),Z1193,Z1193⟩,Z2336,Z3570,Z5329⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5404,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1198 u85 85),(R Z7047 u110 110),(R Z1198 u85 85),(R Z1198 u85 85)⟩,(R Z2354 u38 38),Z3602⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z6021,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R u27 Z1398 27),Z7254,(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2790,(R (R Z3998 u8 8) u72 72)⟩,⟨⟨Z628,Z6482,Z628,Z628⟩,⟨(R u91 Z1585 91),(R Z7675 u110 110),(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u121 Z2935 121),(R (R Z4735 u8 8) u72 72)⟩,⟨⟨(R u82 Z920 82),Z6738,(R u82 Z920 82),(R u82 Z920 82)⟩,(R (R u101 (R Z1904 u97 97) 101) u103 103),Z3219,(R (R Z4864 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z5507 u22 22),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1240,(R Z7120 u104 104),Z1240,Z1240⟩,(R u82 Z2574 82),Z3689⟩,⟨⟨(R u65 Z450 65),(R Z6146 u110 110),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u21 Z1455 21),Z7333,(R u21 Z1455 21),(R u21 Z1455 21)⟩,Z2806,Z4146⟩,⟨⟨Z670,(R Z6530 u128 128),Z670,Z670⟩,⟨(R u80 Z1640 80),(R Z7709 u104 104),(R u80 Z1640 80),(R u80 Z1640 80)⟩,(R u121 Z2973 121),(R (R Z4767 u8 8) u72 72)⟩,⟨⟨(R u27 Z941 27),Z6767,(R u27 Z941 27),(R u27 Z941 27)⟩,(R u121 Z2106 121),Z3317,(R (R Z4899 u8 8) u72 72)⟩⟩,⟨⟨⟨Z88,Z5829,Z88,Z88⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z7158 u110 110) u111 111),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,(R u52 Z2653 52),Z3756⟩,⟨⟨Z509,(R Z6213 u111 111),Z509,Z509⟩,⟨Z1507,(R Z7361 u128 128),Z1507,Z1507⟩,Z2861,(R Z4354 u22 22)⟩,⟨⟨(R (R Z722 u70 70) u110 110),(R (R Z6610 u104 104) u111 111),(R (R Z722 u70 70) u110 110),(R (R Z722 u70 70) u110 110)⟩,⟨(R Z1759 u97 97),(R (R Z7747 u104 104) u128 128),(R Z1759 u97 97),(R Z1759 u97 97)⟩,(R Z3075 u44 44),(R (R Z4797 u8 8) u72 72)⟩,⟨⟨Z1021,(R Z6828 u128 128),Z1021,Z1021⟩,(R u108 (R u99 Z2198 99) 108),Z3378,Z5085⟩⟩,⟨⟨⟨(R Z164 u8 8),Z5962,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u91 Z1379 91),(R Z7187 u128 128),(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2700,Z3859⟩,⟨⟨Z565,(R Z6262 u104 104),Z565,Z565⟩,⟨Z1540,(R Z7637 u110 110),Z1540,Z1540⟩,(R u52 Z2877 52),Z4578⟩,⟨⟨(R u112 (R u80 Z810 80) 112),(R Z6666 u110 110),(R u112 (R u80 Z810 80) 112),(R u112 (R u80 Z810 80) 112)⟩,⟨(R u108 (R u99 Z1846 99) 108),(R (R (R Z7811 u104 104) u111 111) u128 128),(R u108 (R u99 Z1846 99) 108),(R u108 (R u99 Z1846 99) 108)⟩,Z3166,(R (R Z4834 u8 8) u72 72)⟩,⟨⟨Z1148,(R Z6860 u104 104),Z1148,Z1148⟩,(R u112 (R u108 Z2267 108) 112),Z3449,Z5154⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z5412,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1206,(R Z7052 u128 128),Z1206,Z1206⟩,(R Z2404 u48 48),Z3619⟩,⟨⟨(R Z326 u5 5),Z6101,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u27 Z1404 27),(R (R Z7267 u104 104) u111 111),(R u27 Z1404 27),(R u27 Z1404 27)⟩,Z2794,(R (R Z4026 u8 8) u72 72)⟩,⟨⟨(R Z643 u5 5),Z6493,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u91 Z1592 91),(R Z7680 u111 111),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u121 Z2941 121),(R (R Z4752 u8 8) u72 72)⟩,⟨⟨(R u82 Z924 82),Z6745,(R u82 Z924 82),(R u82 Z924 82)⟩,(R u37 Z1962 37),(R (R Z3260 u111 111) u128 128),(R (R Z4872 u8 8) u72 72)⟩⟩,⟨⟨⟨Z35,Z5713,Z35,Z35⟩,⟨Z1249,(R Z7127 u128 128),Z1249,Z1249⟩,(R u82 Z2586 82),Z3694⟩,⟨⟨Z472,(R Z6165 u128 128),Z472,Z472⟩,⟨Z1483,(R Z7342 u128 128),Z1483,Z1483⟩,Z2831,Z4178⟩,⟨⟨Z678,(R Z6546 u110 110),Z678,Z678⟩,⟨(R u80 Z1649 80),(R Z7721 u110 110),(R u80 Z1649 80),(R u80 Z1649 80)⟩,(R u121 Z2978 121),(R (R Z4780 u8 8) u72 72)⟩,⟨⟨(R u91 Z971 91),(R Z6773 u110 110),(R u91 Z971 91),(R u91 Z971 91)⟩,Z2122,Z3331,(R (R Z4903 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5863,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1331 u18 18),(R Z7164 u111 111),(R Z1331 u18 18),(R Z1331 u18 18)⟩,(R u52 Z2657 52),Z3810⟩,⟨⟨(R u27 Z515 27),Z6223,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨Z1516,(R Z7375 u104 104),Z1516,Z1516⟩,(R u52 Z2865 52),Z4430⟩,⟨⟨Z744,(R Z6619 u104 104),Z744,Z744⟩,⟨(R Z1763 u97 97),(R (R Z7758 u110 110) u128 128),(R Z1763 u97 97),(R Z1763 u97 97)⟩,(R u121 Z3132 121),(R (R (R Z4801 u8 8) u22 22) u72 72)⟩,⟨⟨Z1032,(R Z6834 u111 111),Z1032,Z1032⟩,(R u108 Z2252 108),Z3385,(R Z5093 u22 22)⟩⟩,⟨⟨⟨(R Z189 u72 72),Z5986,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u91 Z1383 91),Z7236,(R u91 Z1383 91),(R u91 Z1383 91)⟩,(R u37 (R u21 Z2720 21) 37),Z3874⟩,⟨⟨(R u108 (R u80 Z598 80) 108),Z6282,(R u108 (R u80 Z598 80) 108),(R u108 (R u80 Z598 80) 108)⟩,⟨Z1547,(R Z7644 u104 104),Z1547,Z1547⟩,(R (R (R Z2906 u104 104) u116 116) u128 128),Z4610⟩,⟨⟨(R u112 (R u80 Z819 80) 112),(R Z6677 u111 111),(R u112 (R u80 Z819 80) 112),(R u112 (R u80 Z819 80) 112)⟩,⟨(R u37 Z1879 37),(R (R Z7834 u110 110) u111 111),(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z3174,(R (R Z4845 u8 8) u72 72)⟩,⟨⟨(R u21 Z1162 21),(R Z6871 u110 110),(R u21 Z1162 21),(R u21 Z1162 21)⟩,(R u37 Z2278 37),Z3524,Z5184⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z5441 u22 22),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R (R Z1222 u8 8) u22 22),(R Z7062 u110 110),(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,(R u121 Z2516 121),Z3635⟩,⟨⟨(R Z352 u103 103),Z6121,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u91 Z1424 91),(R (R Z7278 u110 110) u111 111),(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2798,(R (R Z4042 u8 8) u72 72)⟩,⟨⟨Z654,(R Z6502 u104 104),Z654,Z654⟩,⟨Z1603,(R Z7689 u104 104),Z1603,Z1603⟩,(R u57 Z2947 57),(R (R Z4757 u8 8) u72 72)⟩,⟨⟨(R u82 Z928 82),Z6753,(R u82 Z928 82),(R u82 Z928 82)⟩,(R (R (R Z2033 u8 8) u38 38) u48 48),Z3268,(R (R Z4889 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z5750,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z1253 u72 72),Z7134,(R Z1253 u72 72),(R Z1253 u72 72)⟩,(R u99 Z2632 99),Z3742⟩,⟨⟨Z488,Z6185,Z488,Z488⟩,⟨Z1496,Z7350,Z1496,Z1496⟩,Z2845,Z4250⟩,⟨⟨(R u6 Z688 6),Z6561,(R u6 Z688 6),(R u6 Z688 6)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R (R Z7726 u111 111) u128 128),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,Z2998,(R (R Z4785 u8 8) u72 72)⟩,⟨⟨(R u91 Z980 91),(R Z6778 u128 128),(R u91 Z980 91),(R u91 Z980 91)⟩,(R u108 Z2147 108),Z3351,(R Z4956 u22 22)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5872,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u82 Z1350 82),(R Z7171 u128 128),(R u82 Z1350 82),(R u82 Z1350 82)⟩,(R u52 Z2661 52),Z3820⟩,⟨⟨(R u91 Z544 91),(R Z6229 u128 128),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1527,(R Z7386 u110 110),Z1527,Z1527⟩,Z2869,Z4514⟩,⟨⟨(R u80 Z753 80),(R Z6623 u104 104),(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R (R u99 (R Z1813 u97 97) 99) u103 103),(R Z7767 u128 128),(R (R u99 (R Z1813 u97 97) 99) u103 103),(R (R u99 (R Z1813 u97 97) 99) u103 103)⟩,(R u121 Z3142 121),(R (R (R Z4809 u8 8) u22 22) u72 72)⟩,⟨⟨(R (R u21 (R Z1065 u5 5) 21) u22 22),(R Z6840 u104 104),(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22)⟩,(R u112 (R u108 Z2256 108) 112),Z3417,Z5123⟩⟩,⟨⟨⟨(R Z193 u72 72),(R Z6000 u104 104),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u91 Z1388 91),(R Z7242 u110 110),(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u101 Z2738 101),(R (R Z3974 u8 8) u72 72)⟩,⟨⟨Z605,Z6453,Z605,Z605⟩,⟨Z1551,Z7650,Z1551,Z1551⟩,(R (R (R Z2911 u104 104) u116 116) u128 128),Z4682⟩,⟨⟨(R u82 (R u65 Z859 65) 82),(R Z6683 u111 111),(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨(R u37 Z1885 37),(R (R Z7841 u110 110) u128 128),(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z3180,(R (R Z4850 u8 8) u72 72)⟩,⟨⟨Z1182,(R Z6876 u111 111),Z1182,Z1182⟩,(R u101 Z2320 101),Z3550,Z5190⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5461 u22 22),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1231,(R Z7110 u104 104),Z1231,Z1231⟩,Z2541,Z3663⟩,⟨⟨(R u65 Z437 65),Z6130,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u91 Z1429 91),(R Z7285 u111 111),(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2802,Z4110⟩,⟨⟨Z665,(R Z6514 u111 111),Z665,Z665⟩,⟨Z1621,Z7695,Z1621,Z1621⟩,(R u57 Z2953 57),(R (R Z4763 u8 8) u72 72)⟩,⟨⟨(R u82 Z932 82),(R Z6759 u111 111),(R u82 Z932 82),(R u82 Z932 82)⟩,(R u57 Z2067 57),Z3275,(R (R Z4893 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5779,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z7147 u104 104) u111 111),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,(R u52 Z2649 52),Z3749⟩,⟨⟨Z504,Z6196,Z504,Z504⟩,⟨Z1501,(R Z7356 u110 110),Z1501,Z1501⟩,(R Z2856 u103 103),Z4298⟩,⟨⟨(R u80 Z698 80),(R Z6568 u128 128),(R u80 Z698 80),(R u80 Z698 80)⟩,⟨(R Z1735 u38 38),(R (R Z7742 u104 104) u110 110),(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u121 (R u91 Z3029 91) 121),(R (R Z4793 u8 8) u72 72)⟩,⟨⟨(R u52 Z1008 52),(R Z6823 u110 110),(R u52 Z1008 52),(R u52 Z1008 52)⟩,Z2163,Z3372,Z5078⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),(R Z5922 u104 104),(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨(R u27 Z1367 27),(R Z7180 u104 104),(R u27 Z1367 27),(R u27 Z1367 27)⟩,(R u52 Z2665 52),Z3835⟩,⟨⟨(R u91 Z555 91),Z6249,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1535,Z7395,Z1535,Z1535⟩,Z2873,Z4542⟩,⟨⟨Z764,(R Z6661 u110 110),Z764,Z764⟩,⟨(R u52 Z1830 52),(R (R Z7806 u104 104) u110 110),(R u52 Z1830 52),(R u52 Z1830 52)⟩,(R u121 Z3150 121),(R (R Z4822 u8 8) u72 72)⟩,⟨⟨(R u82 Z1134 82),Z6846,(R u82 Z1134 82),(R u82 Z1134 82)⟩,(R u108 Z2263 108),Z3441,Z5142⟩⟩,⟨⟨⟨(R (R (R (R u6 (R Z270 u5 5) 6) u8 8) u22 22) u38 38),(R Z6010 u111 111),(R (R (R (R u6 (R Z270 u5 5) 6) u8 8) u22 22) u38 38),(R (R (R (R u6 (R Z270 u5 5) 6) u8 8) u22 22) u38 38)⟩,⟨(R u91 Z1393 91),(R Z7247 u128 128),(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R (R Z2778 u22 22) u38 38),(R (R (R Z3990 u8 8) u22 22) u72 72)⟩,⟨⟨(R u108 (R u80 Z609 80) 108),(R Z6462 u104 104),(R u108 (R u80 Z609 80) 108),(R u108 (R u80 Z609 80) 108)⟩,⟨(R u27 Z1570 27),(R Z7664 u104 104),(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R u121 Z2931 121),Z4722⟩,⟨⟨(R u82 Z913 82),(R Z6712 u128 128),(R u82 Z913 82),(R u82 Z913 82)⟩,⟨(R u101 Z1893 101),(R (R Z7848 u111 111) u128 128),(R u101 Z1893 101),(R u101 Z1893 101)⟩,(R (R Z3207 u110 110) u128 128),(R (R Z4855 u8 8) u72 72)⟩,⟨⟨Z1194,(R Z6883 u128 128),Z1194,Z1194⟩,Z2348,Z3572,Z5377⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5405,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1199,(R Z7048 u111 111),Z1199,Z1199⟩,(R (R Z2355 u38 38) u48 48),Z3603⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z6022,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u27 Z1400 27),Z7255,(R u27 Z1400 27),(R u27 Z1400 27)⟩,Z2791,(R (R Z4006 u8 8) u72 72)⟩,⟨⟨(R Z639 u5 5),Z6485,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u91 Z1586 91),(R Z7676 u110 110),(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u121 Z2938 121),(R (R Z4740 u8 8) u72 72)⟩,⟨⟨(R u82 Z921 82),(R Z6740 u104 104),(R u82 Z921 82),(R u82 Z921 82)⟩,(R u101 Z1937 101),Z3252,(R (R Z4865 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5508 u22 22),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1242,(R Z7122 u110 110),Z1242,Z1242⟩,(R u82 Z2577 82),Z3690⟩,⟨⟨Z455,(R Z6150 u111 111),Z455,Z455⟩,⟨(R u21 Z1461 21),(R Z7335 u104 104),(R u21 Z1461 21),(R u21 Z1461 21)⟩,Z2827,Z4150⟩,⟨⟨Z671,(R Z6532 u128 128),Z671,Z671⟩,⟨Z1643,(R Z7710 u104 104),Z1643,Z1643⟩,(R u121 Z2974 121),(R (R Z4768 u8 8) u72 72)⟩,⟨⟨(R u91 Z964 91),Z6768,(R u91 Z964 91),(R u91 Z964 91)⟩,(R u121 Z2109 121),Z3321,(R (R Z4900 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5853,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z7160 u110 110),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,(R u52 Z2654 52),Z3757⟩,⟨⟨Z510,(R Z6214 u111 111),Z510,Z510⟩,⟨Z1510,(R (R Z7371 u104 104) u110 110),Z1510,Z1510⟩,Z2862,Z4374⟩,⟨⟨Z724,(R (R Z6612 u104 104) u111 111),Z724,Z724⟩,⟨(R Z1760 u97 97),(R (R Z7754 u110 110) u111 111),(R Z1760 u97 97),(R Z1760 u97 97)⟩,(R (R Z3100 u116 116) u128 128),(R (R Z4798 u8 8) u72 72)⟩,⟨⟨(R u82 Z1026 82),Z6829,(R u82 Z1026 82),(R u82 Z1026 82)⟩,(R u108 (R u99 Z2205 99) 108),Z3380,(R Z5089 u22 22)⟩⟩,⟨⟨⟨(R Z166 u8 8),Z5965,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u91 Z1380 91),Z7227,(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R u37 Z2703 37),Z3863⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R Z6269 u110 110),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨Z1543,(R Z7638 u111 111),Z1543,Z1543⟩,(R u52 Z2878 52),Z4582⟩,⟨⟨(R u112 (R u80 Z813 80) 112),(R (R Z6669 u110 110) u128 128),(R u112 (R u80 Z813 80) 112),(R u112 (R u80 Z813 80) 112)⟩,⟨(R u99 Z1848 99),(R Z7815 u104 104),(R u99 Z1848 99),(R u99 Z1848 99)⟩,Z3171,(R (R Z4836 u8 8) u72 72)⟩,⟨⟨(R u21 Z1151 21),(R Z6861 u104 104),(R u21 Z1151 21),(R u21 Z1151 21)⟩,(R u112 (R u108 Z2268 108) 112),Z3462,Z5179⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5431 u22 22),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1208,Z7057,Z1208,Z1208⟩,(R Z2406 u48 48),Z3620⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z6102,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u91 Z1421 91),(R Z7269 u104 104),(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2795,(R (R Z4030 u8 8) u72 72)⟩,⟨⟨Z647,Z6494,Z647,Z647⟩,⟨(R u91 Z1596 91),(R (R Z7681 u111 111) u128 128),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u121 Z2942 121),(R (R (R Z4753 u8 8) u22 22) u72 72)⟩,⟨⟨(R u82 Z925 82),Z6746,(R u82 Z925 82),(R u82 Z925 82)⟩,(R u37 Z1972 37),(R (R Z3262 u111 111) u128 128),(R (R Z4874 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z5747,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R Z1250 u72 72),(R Z7129 u104 104),(R Z1250 u72 72),(R Z1250 u72 72)⟩,(R u82 Z2587 82),Z3696⟩,⟨⟨Z475,(R Z6166 u128 128),Z475,Z475⟩,⟨Z1489,Z7343,Z1489,Z1489⟩,Z2837,Z4186⟩,⟨⟨(R u6 Z679 6),(R Z6548 u110 110),(R u6 Z679 6),(R u6 Z679 6)⟩,⟨(R Z1654 u128 128),(R (R Z7722 u110 110) u128 128),(R Z1654 u128 128),(R Z1654 u128 128)⟩,(R u121 Z2979 121),(R (R Z4781 u8 8) u72 72)⟩,⟨⟨(R u91 Z973 91),(R Z6774 u111 111),(R u91 Z973 91),(R u91 Z973 91)⟩,Z2135,Z3337,(R Z4906 u22 22)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5869,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u82 Z1344 82),(R Z7165 u111 111),(R u82 Z1344 82),(R u82 Z1344 82)⟩,(R u52 Z2658 52),Z3813⟩,⟨⟨(R u27 Z518 27),Z6224,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1519,(R (R Z7376 u104 104) u128 128),Z1519,Z1519⟩,(R u52 Z2866 52),Z4458⟩,⟨⟨(R Z749 u16 16),(R Z6620 u104 104),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u99 Z1801 99),(R Z7760 u111 111),(R u99 Z1801 99),(R u99 Z1801 99)⟩,(R u121 Z3136 121),(R (R (R Z4802 u8 8) u22 22) u72 72)⟩,⟨⟨(R Z1040 u116 116),Z6836,(R Z1040 u116 116),(R Z1040 u116 116)⟩,(R u108 Z2253 108),Z3388,(R Z5098 u22 22)⟩⟩,⟨⟨⟨(R Z190 u72 72),Z5990,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u91 Z1384 91),(R Z7237 u128 128),(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R u101 Z2729 101),Z3875⟩,⟨⟨(R u80 Z602 80),Z6285,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨Z1548,(R Z7646 u110 110),Z1548,Z1548⟩,(R (R Z2908 u104 104) u116 116),Z4618⟩,⟨⟨(R u112 (R u80 Z822 80) 112),(R Z6678 u111 111),(R u112 (R u80 Z822 80) 112),(R u112 (R u80 Z822 80) 112)⟩,⟨(R u37 Z1880 37),(R (R Z7835 u110 110) u111 111),(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z3175,(R (R Z4846 u8 8) u72 72)⟩,⟨⟨(R u21 Z1164 21),(R Z6872 u110 110),(R u21 Z1164 21),(R u21 Z1164 21)⟩,(R u37 Z2281 37),Z3525,Z5187⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5443 u22 22),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1224 u8 8) u22 22),Z7065,(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,(R u121 Z2525 121),Z3637⟩,⟨⟨Z406,Z6122,Z406,Z406⟩,⟨(R u91 Z1425 91),(R Z7280 u110 110),(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2799,(R (R Z4046 u8 8) u72 72)⟩,⟨⟨Z656,(R Z6503 u104 104),Z656,Z656⟩,⟨Z1606,(R Z7691 u110 110),Z1606,Z1606⟩,(R u57 Z2948 57),(R (R Z4758 u8 8) u72 72)⟩,⟨⟨(R u82 Z929 82),Z6754,(R u82 Z929 82),(R u82 Z929 82)⟩,(R (R Z2034 u8 8) u38 38),Z3269,(R (R Z4890 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5751,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1254,Z7135,Z1254,Z1254⟩,(R u99 Z2639 99),Z3743⟩,⟨⟨Z491,Z6186,Z491,Z491⟩,⟨(R Z1498 u85 85),Z7351,(R Z1498 u85 85),(R Z1498 u85 85)⟩,Z2850,Z4270⟩,⟨⟨(R u6 Z689 6),Z6562,(R u6 Z689 6),(R u6 Z689 6)⟩,⟨Z1712,Z7730,Z1712,Z1712⟩,(R u57 (R u27 Z3003 27) 57),(R (R Z4787 u8 8) u72 72)⟩,⟨⟨Z985,Z6818,Z985,Z985⟩,Z2152,Z3352,Z4980⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5874,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u82 Z1351 82),(R Z7172 u128 128),(R u82 Z1351 82),(R u82 Z1351 82)⟩,(R u52 Z2662 52),Z3822⟩,⟨⟨(R u91 Z546 91),(R Z6232 u128 128),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1530,(R (R Z7387 u110 110) u128 128),Z1530,Z1530⟩,(R u52 Z2870 52),Z4530⟩,⟨⟨(R u80 Z755 80),(R Z6624 u104 104),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R (R u99 (R Z1814 u97 97) 99) u103 103),(R Z7768 u128 128),(R (R u99 (R Z1814 u97 97) 99) u103 103),(R (R u99 (R Z1814 u97 97) 99) u103 103)⟩,(R u121 Z3143 121),(R (R (R Z4810 u8 8) u22 22) u72 72)⟩,⟨⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),(R Z6842 u110 110),(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,(R u108 Z2257 108),Z3432,Z5134⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),(R Z6005 u110 110),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u91 Z1389 91),(R Z7243 u111 111),(R u91 Z1389 91),(R u91 Z1389 91)⟩,Z2753,(R (R Z3978 u8 8) u72 72)⟩,⟨⟨(R u108 Z606 108),Z6454,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1552,(R Z7651 u128 128),Z1552,Z1552⟩,(R u57 Z2918 57),Z4690⟩,⟨⟨(R u82 (R u65 Z866 65) 82),(R (R Z6688 u111 111) u128 128),(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R Z7842 u110 110) u128 128),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,Z3193,(R (R Z4851 u8 8) u72 72)⟩,⟨⟨Z1183,(R (R Z6877 u111 111) u128 128),Z1183,Z1183⟩,(R u101 Z2322 101),Z3563,Z5192⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5462 u22 22),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1232,(R Z7113 u111 111),Z1232,Z1232⟩,(R u52 Z2544 52),Z3666⟩,⟨⟨(R u65 Z441 65),(R Z6137 u104 104),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1430 91),(R Z7291 u128 128),(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2803,Z4114⟩,⟨⟨Z666,(R Z6516 u111 111),Z666,Z666⟩,⟨(R Z1627 u16 16),(R Z7696 u128 128),(R Z1627 u16 16),(R Z1627 u16 16)⟩,(R u57 Z2954 57),(R (R Z4764 u8 8) u72 72)⟩,⟨⟨(R u82 Z933 82),Z6761,(R u82 Z933 82),(R u82 Z933 82)⟩,(R u121 Z2096 121),Z3277,(R (R Z4894 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z5780,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z7149 u104 104),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,(R u52 Z2650 52),Z3750⟩,⟨⟨Z506,(R Z6201 u104 104),Z506,Z506⟩,⟨Z1503,(R Z7357 u111 111),Z1503,Z1503⟩,(R Z2858 u103 103),Z4306⟩,⟨⟨(R u80 Z700 80),(R (R Z6605 u104 104) u110 110),(R u80 Z700 80),(R u80 Z700 80)⟩,⟨(R Z1737 u38 38),(R (R Z7743 u104 104) u111 111),(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u121 (R u91 Z3038 91) 121),(R (R Z4794 u8 8) u72 72)⟩,⟨⟨(R u52 Z1009 52),(R Z6824 u111 111),(R u52 Z1009 52),(R u52 Z1009 52)⟩,(R Z2168 u110 110),Z3373,Z5082⟩⟩,⟨⟨⟨Z141,Z5957,Z141,Z141⟩,⟨(R u27 Z1369 27),(R Z7182 u110 110),(R u27 Z1369 27),(R u27 Z1369 27)⟩,(R u52 Z2666 52),Z3840⟩,⟨⟨(R u91 Z557 91),Z6250,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1536,(R Z7397 u128 128),Z1536,Z1536⟩,Z2874,Z4546⟩,⟨⟨(R Z776 u111 111),(R Z6662 u110 110),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1831,(R (R (R Z7807 u104 104) u110 110) u128 128),Z1831,Z1831⟩,Z3155,(R (R Z4826 u8 8) u72 72)⟩,⟨⟨Z1136,(R Z6847 u128 128),Z1136,Z1136⟩,(R u108 Z2264 108),Z3443,Z5144⟩⟩,⟨⟨⟨(R (R (R (R u6 (R Z271 u5 5) 6) u8 8) u22 22) u38 38),(R Z6012 u111 111),(R (R (R (R u6 (R Z271 u5 5) 6) u8 8) u22 22) u38 38),(R (R (R (R u6 (R Z271 u5 5) 6) u8 8) u22 22) u38 38)⟩,⟨(R u27 Z1395 27),(R Z7249 u104 104),(R u27 Z1395 27),(R u27 Z1395 27)⟩,Z2780,(R (R (R Z3991 u8 8) u22 22) u72 72)⟩,⟨⟨(R u108 (R u80 Z610 80) 108),(R Z6469 u110 110),(R u108 (R u80 Z610 80) 108),(R u108 (R u80 Z610 80) 108)⟩,⟨(R u27 Z1572 27),(R Z7665 u104 104),(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R u121 Z2932 121),Z4726⟩,⟨⟨(R u82 Z914 82),Z6731,(R u82 Z914 82),(R u82 Z914 82)⟩,⟨(R u101 Z1901 101),(R Z7852 u128 128),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R (R Z3208 u110 110) u128 128),(R (R Z4856 u8 8) u72 72)⟩,⟨⟨(R Z1195 u85 85),Z7042,(R Z1195 u85 85),(R Z1195 u85 85)⟩,(R (R Z2350 u38 38) u48 48),Z3578,Z5378⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22352 ok22352)
