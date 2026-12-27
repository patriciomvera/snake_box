import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s12847 : Store4 := (node (node (node (node (node (lf 57349) (lf 15101304993) (lf 8191246166121964421146) (lf 57349)) (node (lf 33537319477261) (lf 70926889492541) (lf 1062946276331094064) (lf 33537319477261)) (node (lf 3825541145) (lf 3178861) (lf 3825541145) (lf 3825541145)) (node (lf 5704933395) (lf 74772159692808) (lf 5704933395) (lf 5704933395))) (node (node (lf 9740205152083657170948) (lf 1080990369708572840) (lf 7305703374689027883040) (lf 9740205152083657170948)) (node (lf 1319067) (lf 3260681) (lf 8707863105269526151228) (lf 1319067)) (node (lf 70922862567457) (lf 1026906483658686492) (lf 70922862567457) (lf 70922862567457)) (node (lf 16443482325) (lf 891787501600555016) (lf 16443482325) (lf 16443482325))) (node (node (lf 5570256915) (lf 17047617766) (lf 1062937480238071840) (lf 5570256915)) (node (lf 1843361) (lf 3277089) (lf 1062958370958999622) (lf 1843361)) (node (lf 14362935495) (lf 16576544804) (lf 14362935495) (lf 14362935495)) (node (lf 16846135515) (lf 8117360102938608271372) (lf 16846135515) (lf 16846135515))) (node (node (lf 1319065) (lf 974951) (lf 120952453726244) (lf 1319065)) (node (lf 33538393350157) (lf 3342661) (lf 33538393350157) (lf 33538393350157)) (node (lf 13490495625) (lf 6936669400828223897608) (lf 13490495625) (lf 13490495625)) (node (lf 9298167940976408625308) (lf 6493974574551758274586) (lf 9298167940976408625308) (lf 9298167940976408625308)))) (node (node (node (lf 872488965) (lf 59930162274341) (lf 999883785980477466) (lf 872488965)) (node (lf 10805813403) (lf 139105067180221) (lf 999895882890199088) (lf 10805813403)) (node (lf 2056347) (lf 3309933) (lf 2056347) (lf 2056347)) (node (lf 1531287651155091538) (lf 7231916385199915925512) (lf 1531287651155091538) (lf 1531287651155091538))) (node (node (lf 147337511018500) (lf 200118431940652) (lf 7305793446681575456800) (lf 147337511018500)) (node (lf 1269911) (lf 3195149) (lf 8707755023276515573828) (lf 1269911)) (node (lf 1613893) (lf 1008911876090232876) (lf 1613893) (lf 1613893)) (node (lf 14967038151) (lf 74775381278728) (lf 14967038151) (lf 14967038151))) (node (node (lf 14228553880) (lf 1974449) (lf 990888681219162148) (lf 14228553880)) (node (lf 10773348927599370608644) (lf 3375401) (lf 990900778263347270) (lf 10773348927599370608644)) (node (lf 1646665) (lf 135802840023108) (lf 1646665) (lf 1646665)) (node (lf 14967070875) (lf 882782498147827724) (lf 14967070875) (lf 14967070875))) (node (node (lf 12416393353) (lf 2023639) (lf 1062971565098647588) (lf 12416393353)) (node (lf 59927477723173) (lf 3293521) (lf 59927477723173) (lf 59927477723173)) (node (lf 14832738501) (lf 8117261021547782684680) (lf 14832738501) (lf 14832738501)) (node (lf 1144037465621479638) (lf 8191075029336124031002) (lf 1144037465621479638) (lf 1144037465621479638)))) (node (node (node (lf 4630618117) (lf 134156258156740) (lf 846764694902702112) (lf 4630618117)) (node (lf 12684894365) (lf 1139548160517701820) (lf 8117459208518689669180) (lf 12684894365)) (node (lf 11658900736126696718380) (lf 3187075) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 14295916741) (lf 846751502105542664) (lf 14295916741) (lf 14295916741))) (node (node (lf 1155209) (lf 1135039063399366860) (lf 882793496485330976) (lf 1155209)) (node (lf 1318945) (lf 3326221) (lf 1062957271447371844) (lf 1318945)) (node (lf 1459221260487139332) (lf 1112473779482869768) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 15101141145) (lf 693631313797922828) (lf 15101141145) (lf 15101141145))) (node (node (lf 1253401) (lf 2056403) (lf 891820483057057828) (lf 1253401)) (node (lf 26940786647049) (lf 3277117) (lf 999920069864292432) (lf 26940786647049)) (node (lf 44535120437257) (lf 1112518863621029958) (lf 44535120437257) (lf 44535120437257)) (node (lf 1567305453124878364) (lf 8191246158425383026700) (lf 1567305453124878364) (lf 1567305453124878364))) (node (node (lf 1794203) (lf 17114833147) (lf 882802289357127728) (lf 1794203)) (node (lf 1369129474381414440) (lf 3408215) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 14832738445) (lf 720650709586149384) (lf 14832738445) (lf 14832738445)) (node (lf 70925010329633) (lf 7305703371390492999706) (lf 70925010329633) (lf 70925010329633)))) (node (node (node (lf 40134926082057) (lf 16175128805) (lf 990879885126041632) (lf 40134926082057)) (node (lf 14832345229) (lf 3162371) (lf 990895278289190972) (lf 14832345229)) (node (lf 16980091037) (lf 7379454319987958022172) (lf 16980091037) (lf 16980091037)) (node (lf 16443416773) (lf 891787498379329544) (lf 16443416773) (lf 16443416773))) (node (node (lf 1450121) (lf 138554371768524) (lf 8707755003485306273824) (lf 1450121)) (node (lf 1297089473536073756) (lf 3162395) (lf 8707863109667572662340) (lf 1297089473536073756)) (node (lf 125358554284229) (lf 135799081926668) (lf 125358554284229) (lf 125358554284229)) (node (lf 1117015867253129368) (lf 76971182948364) (lf 1117015867253129368) (lf 1117015867253129368))) (node (node (lf 10268893321) (lf 16712114357) (lf 990900775847247908) (lf 10268893321)) (node (lf 101166882300040) (lf 3195205) (lf 122054381387856) (lf 101166882300040)) (node (lf 13490512009) (lf 630578719991365640) (lf 13490512009) (lf 13490512009)) (node (lf 8265136760400524181660) (lf 999876089399083020) (lf 8265136760400524181660) (lf 8265136760400524181660))) (node (node (lf 51129505521691) (lf 2089211) (lf 8707755012281399296048) (lf 51129505521691)) (node (lf 16443187381) (lf 3293533) (lf 16443187381) (lf 16443187381)) (node (lf 778311) (lf 8707583853505326350344) (lf 778311) (lf 778311)) (node (lf 70925010214945) (lf 7305793443383040573466) (lf 70925010214945) (lf 70925010214945))))) (node (node (node (node (lf 155653) (lf 123709958095008) (lf 8707755000186771390490) (lf 155653)) (node (lf 51129505521677) (lf 70926889361469) (lf 96765613834288) (lf 51129505521677)) (node (lf 16711622837) (lf 3195245) (lf 16711622837) (lf 16711622837)) (node (lf 119861130461395) (lf 990866690986508296) (lf 119861130461395) (lf 119861130461395))) (node (node (lf 109962438312073) (lf 1117024664285675688) (lf 792721500716531744) (lf 109962438312073)) (node (lf 14966595739) (lf 3293449) (lf 891820483728162884) (lf 14966595739)) (node (lf 70922862469153) (lf 1134992876326191132) (lf 70922862469153) (lf 70922862469153)) (node (lf 12618104422856248672278) (lf 990866690986868744) (lf 12618104422856248672278) (lf 12618104422856248672278))) (node (node (lf 10109185075051814371347) (lf 2080998) (lf 87969520812064) (lf 10109185075051814371347)) (node (lf 10773132750418941878276) (lf 3326241) (lf 108860241739846) (lf 10773132750418941878276)) (node (lf 15436677319) (lf 103359462211635) (lf 15436677319) (lf 15436677319)) (node (lf 14832853147) (lf 7305757406889440149516) (lf 14832853147) (lf 14832853147))) (node (node (lf 12416393353) (lf 974935) (lf 122052099571748) (lf 12416393353)) (node (lf 59927477755949) (lf 3162439) (lf 59927477755949) (lf 59927477755949)) (node (lf 1646729) (lf 7231817306008113594376) (lf 1646729) (lf 1646729)) (node (lf 1826911) (lf 7231844337501482516506) (lf 1826911) (lf 1826911)))) (node (node (node (lf 2483101701) (lf 16443613413) (lf 1062934181703188506) (lf 2483101701)) (node (lf 121506840682651) (lf 139104664527069) (lf 7305793462074738245692) (lf 121506840682651)) (node (lf 16778756250) (lf 3342701) (lf 16778756250) (lf 16778756250)) (node (lf 14832804051) (lf 7305703361494888349704) (lf 14832804051) (lf 14832804051))) (node (node (lf 147337511141389) (lf 200119438647340) (lf 882793493264105504) (lf 147337511141389)) (node (lf 1826971) (lf 3244301) (lf 891820486949388356) (lf 1826971)) (node (lf 55531042054213) (lf 1135012667535654956) (lf 55531042054213) (lf 55531042054213)) (node (lf 14967038103) (lf 8707863076682223829000) (lf 14967038103) (lf 14967038103))) (node (node (lf 14228553884) (lf 16175177905) (lf 882808885621522468) (lf 14228553884)) (node (lf 88255274414894044227608580) (lf 3211569) (lf 8707863110767084290118) (lf 88255274414894044227608580)) (node (lf 44535120453701) (lf 135802840416324) (lf 44535120453701) (lf 44535120453701)) (node (lf 1810525) (lf 8191237151226128269324) (lf 1810525) (lf 1810525))) (node (node (lf 1269787) (lf 2040053) (lf 7305757426680649449520) (lf 1269787)) (node (lf 59926403915789) (lf 3342673) (lf 59926403915789) (lf 59926403915789)) (node (lf 15906480325) (lf 8191047997842755108872) (lf 15906480325) (lf 15906480325)) (node (lf 1843297) (lf 8707583863400931000346) (lf 1843297) (lf 1843297)))) (node (node (node (lf 4630814725) (lf 1892455) (lf 882793492458536992) (lf 4630814725)) (node (lf 14832378013) (lf 1139544861982818492) (lf 8191246184813662093372) (lf 14832378013)) (node (lf 11658900736126696652828) (lf 3219847) (lf 11658900736126696652828) (lf 11658900736126696652828)) (node (lf 14832804037) (lf 7305793433487435923464) (lf 14832804037) (lf 14832804037))) (node (node (lf 1319053) (lf 138554573168868) (lf 891800692518862880) (lf 1319053)) (node (lf 53330676293657) (lf 3358995) (lf 107760730112068) (lf 53330676293657)) (node (lf 1026937276964864197) (lf 1112497968739041288) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1008923978503880856) (lf 7305631306099873546252) (lf 1008923978503880856) (lf 1008923978503880856))) (node (node (lf 18143619768329) (lf 137455464251602) (lf 107757508788260) (lf 18143619768329)) (node (lf 10920724719606218145828) (lf 3309885) (lf 1062970465587003472) (lf 10920724719606218145828)) (node (lf 13490512069) (lf 135805524607056) (lf 13490512069) (lf 13490512069)) (node (lf 1567320846489067548) (lf 8707754992490189996044) (lf 1567320846489067548) (lf 1567320846489067548))) (node (node (lf 1286173) (lf 16980599003) (lf 891809488611885104) (lf 1286173)) (node (lf 131954281685160) (lf 3178845) (lf 131954281685160) (lf 131954281685160)) (node (lf 15906480269) (lf 7305631303900850290696) (lf 15906480269) (lf 15906480269)) (node (lf 70925010313297) (lf 792718202181648410) (lf 70925010313297) (lf 70925010313297)))) (node (node (node (lf 9740205143286557491204) (lf 15504023721) (lf 999887084515000352) (lf 9740205143286557491204)) (node (lf 14832607389) (lf 3252619) (lf 999902477678149692) (lf 14832607389)) (node (lf 1581121) (lf 864776894657429532) (lf 1581121) (lf 1581121)) (node (lf 1745093) (lf 8117459179931387346952) (lf 1745093) (lf 1745093))) (node (node (lf 1450145) (lf 17047617766) (lf 891800695740088352) (lf 1450145)) (node (lf 1297089473536073752) (lf 3195163) (lf 999906878006476868) (lf 1297089473536073752)) (node (lf 125358554316997) (lf 135800423743520) (lf 125358554316997) (lf 125358554316997)) (node (lf 1117015867118911640) (lf 999876089398722572) (lf 1117015867118911640) (lf 1117015867118911640))) (node (node (lf 1253527) (lf 16980549861) (lf 999907975236206628) (lf 1253527)) (node (lf 33538393350181) (lf 3227973) (lf 129750962896976) (lf 33538393350181)) (node (lf 13490512009) (lf 5903651732698609958920) (lf 13490512009) (lf 13490512009)) (node (lf 9298167940976811344028) (lf 1062926485121794060) (lf 9298167940976811344028) (lf 9298167940976811344028))) (node (node (lf 33537051025421) (lf 2056411) (lf 891809491833110576) (lf 33537051025421)) (node (lf 134153036562613) (lf 3342685) (lf 134153036562613) (lf 134153036562613)) (node (lf 6510223433) (lf 846751500763168776) (lf 6510223433) (lf 6510223433)) (node (lf 15101321437) (lf 882790194729222170) (lf 15101321437) (lf 15101321437))))) (node (node (node (node (lf 155655) (lf 6913040483) (lf 891797397205205018) (lf 155655)) (node (lf 51131384602653) (lf 68726792364093) (lf 8707854091473201627184) (lf 51131384602653)) (node (lf 1548443) (lf 3244397) (lf 1548443) (lf 1548443)) (node (lf 1744981) (lf 999873890375467016) (lf 1744981) (lf 1744981))) (node (node (lf 1155085) (lf 1941613) (lf 7305757417884556427296) (lf 1155085)) (node (lf 1319063) (lf 3326217) (lf 8117459212916736180292) (lf 1319063)) (node (lf 106115557171377) (lf 1080987066340999196) (lf 106115557171377) (lf 106115557171377)) (node (lf 14967038163) (lf 999873890375827464) (lf 14967038163) (lf 14967038163))) (node (node (lf 12080873624) (lf 1974509) (lf 891809487940616228) (lf 12080873624)) (node (lf 10773348927599370633253) (lf 3227941) (lf 8191345269503022563398) (lf 10773348927599370633253)) (node (lf 126458200129735) (lf 135802303152188) (lf 126458200129735) (lf 126458200129735)) (node (lf 14967070931) (lf 846753701128798220) (lf 14967070931) (lf 14967070931))) (node (node (lf 1253513) (lf 2089207) (lf 129749620490276) (lf 1253513)) (node (lf 59926672416781) (lf 3211601) (lf 59926672416781) (lf 59926672416781)) (node (lf 1794253) (lf 7305604282303086018568) (lf 1794253) (lf 1794253)) (node (lf 17114603743) (lf 7305631313796454940698) (lf 17114603743) (lf 17114603743)))) (node (node (node (lf 4630585349) (lf 15906676933) (lf 84670985928730) (lf 4630585349)) (node (lf 10537361549) (lf 139104664527037) (lf 882808886426894396) (lf 10537361549)) (node (lf 1548349) (lf 3285391) (lf 1548349) (lf 1548349)) (node (lf 14295916741) (lf 792708306576998408) (lf 14295916741) (lf 14295916741))) (node (node (lf 1206988891270258692) (lf 1639378441399468076) (lf 8117450185926272122912) (lf 1206988891270258692)) (node (lf 1826967) (lf 3260685) (lf 990899676335702084) (lf 1826967)) (node (lf 1459212463588810756) (lf 131956428505132) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 9076798001593970114710) (lf 5903651734897633214476) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 116560313417880) (lf 2056437) (lf 891816085010481188) (lf 116560313417880)) (node (lf 6912548903) (lf 3309873) (lf 999907977518104646) (lf 6912548903)) (node (lf 40136939708425) (lf 135802974240838) (lf 40136939708425) (lf 40136939708425)) (node (lf 68725987057749) (lf 891789697402585100) (lf 68725987057749) (lf 68725987057749))) (node (node (lf 155033018785810) (lf 16712114361) (lf 846773492338098224) (lf 155033018785810)) (node (lf 59927477723149) (lf 3375445) (lf 59927477723149) (lf 59927477723149)) (node (lf 13758931085) (lf 8707556831907562078216) (lf 13758931085) (lf 13758931085)) (node (lf 70925010329693) (lf 891797393312612378) (lf 70925010329693) (lf 70925010329693)))) (node (node (node (lf 4764803079) (lf 1612353544697692198) (lf 891800691847495712) (lf 4764803079)) (node (lf 121508719763613) (lf 17114816735) (lf 8707755018878469062716) (lf 121508719763613)) (node (lf 95509714830349899516968988) (lf 3416479) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 16443482325) (lf 882780299124572168) (lf 16443482325) (lf 16443482325))) (node (node (lf 1450125) (lf 131957302001868) (lf 8117459193125526880288) (lf 1450125)) (node (lf 1297071879269613592) (lf 3391763) (lf 8191345268403510935620) (lf 1297071879269613592)) (node (lf 116561924391109) (lf 135798813491208) (lf 116561924391109) (lf 116561924391109)) (node (lf 1117015867253227672) (lf 720652911562194956) (lf 1117015867253227672) (lf 1117015867253227672))) (node (node (lf 1261038683667218440) (lf 8389566549) (lf 999906875724562468) (lf 1261038683667218440)) (node (lf 12416589993) (lf 3350935) (lf 120954869743696) (lf 12416589993)) (node (lf 13490512069) (lf 7231754255613330292744) (lf 13490512069) (lf 13490512069)) (node (lf 12839492374438441811996) (lf 891789700623810572) (lf 12839492374438441811996) (lf 12839492374438441811996))) (node (node (lf 18143888236557) (lf 2072827) (lf 8117459201921619902512) (lf 18143888236557)) (node (lf 1482805) (lf 3195229) (lf 1482805) (lf 1482805)) (node (lf 663623) (lf 720650712538939400) (lf 663623) (lf 663623)) (node (lf 53332555735073) (lf 7305757414586021543962) (lf 53332555735073) (lf 53332555735073)))) (node (node (node (lf 9740205152082650513412) (lf 16711999657) (lf 1062937480237711392) (lf 9740205152082650513412)) (node (lf 121508719730829) (lf 3211529) (lf 1062952873400860732) (lf 121508719730829)) (node (lf 35738221944865) (lf 900805692213264412) (lf 35738221944865) (lf 35738221944865)) (node (lf 2007253) (lf 8191246156226359771144) (lf 2007253) (lf 2007253))) (node (node (lf 96767761809544) (lf 1966310) (lf 990879885126402080) (lf 96767761809544)) (node (lf 10625756967207516209176) (lf 3211553) (lf 990900775847329862) (lf 10625756967207516209176)) (node (lf 1630279) (lf 1112497970349654048) (lf 1630279) (lf 1630279)) (node (lf 14967087323) (lf 7305703363693911605260) (lf 14967087323) (lf 14967087323))) (node (node (lf 10268893321) (lf 16443547861) (lf 1062958370958917668) (lf 10268893321)) (node (lf 26941055082509) (lf 3260741) (lf 8707863122861712195676) (lf 26941055082509)) (node (lf 1646789) (lf 693629111821877256) (lf 1646789) (lf 1646789)) (node (lf 9298167940976811278492) (lf 76974404534284) (lf 9298167940976811278492) (lf 9298167940976811278492))) (node (node (lf 51129237069837) (lf 2072701) (lf 990888681219424304) (lf 51129237069837)) (node (lf 1515671) (lf 3318163) (lf 1515671) (lf 1515671)) (node (lf 184724396580936) (lf 882780298319003656) (lf 184724396580936) (lf 184724396580936)) (node (lf 123710025212065) (lf 891797393983979546) (lf 123710025212065) (lf 123710025212065))))) (node (node (node (node (lf 141838207991812) (lf 1876069) (lf 990876586591518746) (lf 141838207991812)) (node (lf 51131384569869) (lf 139105067180253) (lf 8707863098672456384560) (lf 51131384569869)) (node (lf 2056381) (lf 3260781) (lf 2056381) (lf 2056381)) (node (lf 51132995625029) (lf 74775380918280) (lf 51132995625029) (lf 51132995625029))) (node (node (lf 147336437276676) (lf 200119438647396) (lf 846764696245076000) (lf 147336437276676)) (node (lf 1826977) (lf 3178765) (lf 8191246189211708604484) (lf 1826977)) (node (lf 106115489988768) (lf 1080973873006575656) (lf 106115489988768) (lf 106115489988768)) (node (lf 14430134471) (lf 1062924286098538504) (lf 14430134471) (lf 14430134471))) (node (node (lf 14228357272) (lf 16175177905) (lf 96762392346660) (lf 14228357272)) (node (lf 10773348923201055662084) (lf 3309861) (lf 8707854103567829532742) (lf 10773348923201055662084)) (node (lf 15436792007) (lf 1112497972765573188) (lf 15436792007) (lf 15436792007)) (node (lf 16846151899) (lf 7305793435686459179020) (lf 16846151899) (lf 16846151899))) (node (node (lf 1515673) (lf 2023655) (lf 8590589988) (lf 1515673)) (node (lf 33538124849165) (lf 3244369) (lf 33538124849165) (lf 33538124849165)) (node (lf 1786060) (lf 693629114774667272) (lf 1786060) (lf 1786060)) (node (lf 17114587351) (lf 720660608143589402) (lf 17114587351) (lf 17114587351)))) (node (node (node (lf 2483134469) (lf 16443547845) (lf 8707863086577828479002) (lf 2483134469)) (node (lf 14832345243) (lf 139104127525053) (lf 891816085681651772) (lf 14832345243)) (node (lf 11658630518499183001628) (lf 3252619) (lf 11658630518499183001628) (lf 11658630518499183001628)) (node (lf 1745107) (lf 7305757404690416893960) (lf 1745107) (lf 1745107))) (node (node (lf 13691486349) (lf 1639378441399468076) (lf 8191237162221244547104) (lf 13691486349)) (node (lf 122056529363094) (lf 3293453) (lf 999906875724660804) (lf 122056529363094)) (node (lf 1459221259681832964) (lf 9298167925027583557696) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 15101255881) (lf 7305604284502109274124) (lf 15101255881) (lf 15101255881))) (node (node (lf 1761431) (lf 2007251) (lf 103359462211620) (lf 1761431)) (node (lf 1384489) (lf 3178813) (lf 1062958372301406278) (lf 1384489)) (node (lf 44535120453641) (lf 1112510067527876678) (lf 44535120453641) (lf 44535120453641)) (node (lf 1567320846489067604) (lf 8117459182130410602508) (lf 1567320846489067604) (lf 1567320846489067604))) (node (node (lf 18924929051) (lf 2039993) (lf 7305793455477668479024) (lf 18924929051)) (node (lf 1450033) (lf 3391829) (lf 1450033) (lf 1450033)) (node (lf 15906611405) (lf 693629117995892744) (lf 15906611405) (lf 15906611405)) (node (lf 53332690051105) (lf 84667764342810) (lf 53332690051105) (lf 53332690051105)))) (node (node (node (lf 1122313) (lf 1892551) (lf 87966299226144) (lf 1122313)) (node (lf 12684861581) (lf 140204511772894) (lf 891816088902877244) (lf 12684861581)) (node (lf 16980091061) (lf 3383707) (lf 16980091061) (lf 16980091061)) (node (lf 1810645) (lf 8191237149027105013768) (lf 1810645) (lf 1810645))) (node (node (lf 1319049) (lf 138554573168844) (lf 8191246169420499304480) (lf 1319049)) (node (lf 1297089471455658008) (lf 3408153) (lf 990899678751719492) (lf 1297089471455658008)) (node (lf 125358017413317) (lf 1112497969007476748) (lf 125358017413317) (lf 125358017413317)) (node (lf 1117010369560772760) (lf 891789696731217932) (lf 1117010369560772760) (lf 1117010369560772760))) (node (node (lf 10805780631) (lf 7852564565) (lf 108857020432420) (lf 10805780631)) (node (lf 12416524425) (lf 3178821) (lf 1062971565098647632) (lf 12416524425)) (node (lf 1646791) (lf 7305541231908302716936) (lf 1646791) (lf 1646791)) (node (lf 9298167940976811344076) (lf 990868890010124300) (lf 9298167940976811344076) (lf 9298167940976811344076))) (node (node (lf 33537319477275) (lf 17114816731) (lf 8191246178216592326704) (lf 33537319477275)) (node (lf 12685090997) (lf 3277149) (lf 12685090997) (lf 12685090997)) (node (lf 778321) (lf 8117288043145546956808) (lf 778321) (lf 778321)) (node (lf 70925010313249) (lf 846761397710192666) (lf 70925010313249) (lf 70925010313249)))) (node (node (node (lf 9740205152083657170950) (lf 16711983273) (lf 87969520451616) (lf 9740205152083657170950)) (node (lf 8117414157133615939724) (lf 3227913) (lf 103362683600956) (lf 8117414157133615939724)) (node (lf 70922862567473) (lf 1008892084880769052) (lf 70922862567473) (lf 70922862567473)) (node (lf 14832804037) (lf 8707754990291166740488) (lf 14832804037) (lf 14832804037))) (node (node (lf 1812127763) (lf 2081008) (lf 999887084515360800) (lf 1812127763)) (node (lf 1319069) (lf 3244321) (lf 999907975236288582) (lf 1319069)) (node (lf 12027736550504451858438) (lf 135800424103968) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 14832853203) (lf 792710505600253964) (lf 14832853203) (lf 14832853203))) (node (node (lf 12416458905) (lf 16443416757) (lf 108860241657892) (lf 12416458905)) (node (lf 59926672416805) (lf 3293509) (lf 59926672416805) (lf 59926672416805)) (node (lf 13490495625) (lf 6493947543058389352456) (lf 13490495625) (lf 13490495625)) (node (lf 9298154428528259072156) (lf 720660605190799386) (lf 9298154428528259072156) (lf 9298154428528259072156))) (node (node (lf 51131384569883) (lf 70926889492573) (lf 999895880608383024) (lf 51131384569883)) (node (lf 16510288022) (lf 3359079) (lf 16510288022) (lf 16510288022)) (node (lf 5839167571) (lf 891787497707962376) (lf 5839167571) (lf 5839167571)) (node (lf 15101321377) (lf 8117459189826991996954) (lf 15101321377) (lf 15101321377))))))
set_option maxRecDepth 524288 in
private def p12847 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x10fa00fc30d0541000e01f84950006007c248827f092d007e01f848f02ee124c0fd803f091e05dc24984b7014e007a010c16902cd007e24b848f01de10940938123065100060108001003d0106284802c807f000c0bd8003007e06a42678285099100fe0bb8003007e010215bc2d5058500fe01f82b1837a09560b88166807f000c01f837d03530a0414184c680ab047405c403f80060154053800300aa00fc12a843905620f4c001827d035109560018281007e0ac413e843b07aa06a608e83c3037a10bc1548313057a02e40f5819703ad01560bd800302ee01062658281099900fe0b482b1007e010426083cd0866020402a4041856205dc21b83d109960204020403f800600fc0bdc4c10502130a01fc3c3007e0594158800304fa05ec21c83d3023a00ac0d482a906260af405c417b81de0f0c01f82b100060a0421d811d024e0c6a01fc169056201cc01f8055098202ce0bb84ca80ab01041e684a300560abc17e83090452082422b404182ee0f44253802b055e0bf418482290412116a01fc07301de00f400b816903960ac400180b3098210e41e984a9023a00ac15782a705520bf41888313059a0ae415e80f1015602d405c8403020205ec036850b007e010412a818900aa0adc17740b381de00f4001828100e60ac421d811d07aa00ac15782a905fa0c4c16682bd016a02e40b180b2871f0144023437d87aa133c29784c8869705a427f430381a21172088c1ed03a5032e07a80ca8007000c01981108007000c247811100060e3c1e6807b01420ff2088c003091e000c088830307950446001848f00060ac41c7807308660474040808507a60f3c1158307061a0b4408880f506f90c0e1fa834b023a0c0c18982cb01e2115c068803107310fd607184c08797000c21943c3815614b41f2807b07650e3e00183cd0562000c01582af05fa0c241a5c22b09810ac607180e107a5045616a82b081770544006812c8033014400d400382ee000c05380a109260d2c20080330a860f42001c4b702ee02ec2498495084a02ac11583f500320e3c00180310785000e03a8002803308ac181831305ca0b2c15e849703f2048c00c40bb896e05dc05d843706960c2417e82af022a0e74018842f07a1045605d8177086e0d2c08e84b706060c4c16580f101a2116a05dc4b7015604541e5811d07fe01dc2018405045607e41818313057a0b2c1728019817603c400c817c87ff04741ff8403080a08ac0fc8307017210b618682c087ff0ffc2a3822a87ff047426781f901720af418982bb00dd0f2e08a84f5079614dc29f8301037a05c418882b900de07ec0398524822b12dc0558545022a10b403b83fe885b00c41b243ff8a8e08ac018839e822b047425b852d022a10b41158547075e14bc1ff442d87a6131c0fa842c8a5b020403b83ae822b04541d7852d080504562a3822b07a600ac15782a905fa0c4c16982bd022a02d407a8051032e01222a3c53b060115161e583730a6e00c41d9854380f6000a2a0c31305e914fe1e58537086a0c0403f853b86220ae40374525832e076227ac017097703bc01e44b7896e125406f844c896f036c071845c88ab02140e94431801214ca194c1f9065110be040802a885b021c27a434b89960d2c24943cb887210941a5c0e3045507760048028835305ec0f581dd03b606a40c2850a82b3056427e426d849208f20f4c027054e0aa4188831305720a740368005003906a60d485270a7506a629d842d02ee07ac0d481f90a6a149421784b902e20f2c0f481710796059401b80bf072e002401482af05fa0c24115827d032e076a0f4c0eb08a906a6218853b02ee07ac0b284b7069612ec0d481e9015a0a5407f819700ce06d4136853d8306094a218c53b02ee072c29384310a4914ee0ba81770a7607cc0fa84cd014e10ea29dc17502ee14ec25384ab03f2029c214453b82ea05dc0b484c5099207e405384348a73002400e4537814e02ac1f2453582ae13f2001c30106120c4417e82b9055e000a299c529005114c6030819b008d14be14280ed010e14b611584e5005514ae28b82f88a5313941154527842e05540a140b380a202cc01180cf01e110b60b7816b02ee149421884b703f2029c216443183e607d405384308a4b12ec0f984b48a470bf4166450b8022142a290c173005d147e07f806381ae018c011450d82d2143228ec16f02cd146e05280fe840b0334102451983ea05f228bc2fd061114560b6802e84f3099413c429784ca0a5a289c15f02710c3e16c82e485d70ac416a82ea853f0c3c14f451186260c0a287c5070051000e013800300d90b6618982d88a1b064c09a450b804e1426096850785620b54170450580fa0d6a281c18b04a5140618a82ee86fb065c025435586260af215bc315056d09e613c829685ff0e040a5837c85930194011429385fe0c5c164429186b20d540a58356849b0a4c126829089ff024c0cfc19f03b113f60d4814089f70c1416dc30f05b513e61548313059513de014829b85560a6c16d812e89eb00ac0e984f3855a13c618682f689df0824009812e89db0b7c163c2fd058d07260e4816689d7003c2718028845b0a1411644e9802603440a6801500390b8e18882e289cf0c4415c44e586120bf415744e3818e0aac162c30f0589138613c810a89bf05b409b421581aa03fa102c2050429) (ReplayFast.packedGroup 6 0x61c0188006830f14d40c341a389da031a0c3c48f034212740038173030e12341c8814d001a026424c82d3084e00d4236844f09d20a7416c8541025e081c11c827d04a90686003819f006a11b20cfc2250005062627482090581061e00380d382da034a095c1c702cd040600982090261034e0ae8328813f066c04f40cd825a0b3c021409f82a604d2034c16d0326057409a4053841208a2003c3c5000e0b4c213805300e6020c0d2849880a7001c1e2844f001e009c156842d00d2027c24c816300a5027e047800680d30b4c0038069013e01940b18063080901a622783c5001e01a401382af058e113c1e2846d01ba001c00780cc811f023c0d240cd80ca065c0b180230092033c07a80c280d300e40034053800e0d14054805301ae0144011405980d20162035c0ad01fd010e0f781d0800f0e44021800700d612340a6812a80d7113c1c880d300860622029c2d3084e02ac05b81ef0935001e021812b078a113c16984270722010c0698189091a0a4c24e80090106009c15582db025e081c0968187053e0a9c1718343002a13a417b80cd003611b4067806b00a6092c00382210532084c178810083130f1400482d3084e020c01382af0a2e066c11a8139093a04fe103813e83030e3c05b417f841204fe075822881a70e44021812b0932034c0a6828a81a712641698427078a1434246844f07860a4c236849d049605bc069807507ee070c0b340d3802a00242858027054e0aac171829f05b60bdc00d812f019e014c10382570442084c069813e8087010c2484101827e05e40d140438292010c0ae848d019a02ac0bc849a819b0b4c2138391078a0024041802705560a7c00a801b00a2142c0c281cb013e011a021c49109320e441e282d3084e0d14066816f008601cc03a83f70386065c0d081d903be06bc143853c80870e4400a8149078a0024169842706860574246850b004e0a9c15584e7053e0b6c00d812f00a6095c003818103120bb40378042819b12640a482d3084e0f1424e80cd00e601d41fb81c302021234149844e8203065c0cf81b1008d03361e2849d002a052400482d3084e009c15382ab05c60a7c16d82f700360404029815d091a0a4c285812f04ae0334069c17902fd033609e813f00060334069820482ff05fc0d181890a020bc224fc16b065d125e11f82190485016e033805b01fd016602c80fe8517143424641a5832e01940234183834a060a0d0c16f051606840ef449182ae123a14dc29b004d10be06e802884bf011412f8046881b09d40854407832e0132202c045008e097c07d440184fa073a095c263091d032e0c2812b019601321ffc3ff018508d60b5823485fb091417e43ff81ea01321fac16f04620a2c1e5c1c102cd0f0e06e84e905a207721bec20b04a508d6106819b026506661228234831b06340cc825286ab0454013432f83360c6a13dc27b0215097613f822e826f04dc09a818d04ba094a194c19b02690c6e0af8134862f09fc11542c1858204ba044c089008d0c560ae81328623002401342d3814e126c0bc82d2861b05a418642fd842e08f202fc0e503b9015e02b805f01fd0b4e24782b5842e055c0a14263842e050a130c01109ed081613082048347098c0d14299862a0a62021c31700850ace17e82d2800f0c4400340438566010a14cc2b50085001e14c8006835b09a40d642c185b20a720e0c1c10581067e0b4819e8627083c129430d832604ea184c15d0a190a4e00880eb041213da069c29301a50b5609784fb04510a9616a82a486030a140e942f7802a14e217ac0a901fd0b060df825281af035c07f42bb86260aea00fc0bd0002007c16042ef817a0b761aa82f485a30a74154c31305510b3e17b830d05b90b36140843085730a1411541e9801207a20d4c1f703a501fe0fb832e807f03d40244003800605e40ba803f00fe029c24d407f807e00cc01f800302f205d405380a1081201fc1ec807b02f600aa03fc0e3059900fe0018175007e127403f811381be113a03fc113000605d401f842702f2126c03f8073035212640de817103f614920d4c079035101fe0018175007e109c24e82cf09320ae40ba849902ea01fc24e42cf8226000c0bc8175007e0ac424d42b984560c1c18682f704ab074c0fb849e8227000c0ba803f084e05e424d83c5022601d40d4c0ab07ed044e0018175007e0f1424e80e502f2126c01582a706220ae4055806f07ed01fe13f849e807f000c0bc8175007e01fc26884d7087e0a1404280e3022501fe01f800302ea01fc2698441010a047416680ab08160954001817500fe00fc269828309b501fe01f800300fe05d405581a900ee021420341a981c605d40d4811384560c1c18682d1023a044a0d4c281050a135203fc0e3007e000c0ba843d050a08ac1808311057202ac1f3807f00dd00fe001803f02e205e40ba81a909b2135c140811f01c608ac183830d05a2044c039802e859b036c2324255822601bc27382ce835306f412a803f835205e40ba83d909b2135c07282810a5200fa0d4c175059a0bbc1ed80ab0352102a177c11d02ea038c05582ef050208ac1838309061a0bf416882af085e0ec403b811285df0f740d4840c859b110422183b501c60a04115830905fa0abc015807b01560f9a161c1610a1906a603b80e1085e05ee29d82a6807f05e40ba83d9085e)) (q (ReplayFast.packedGroup 6 0x40e10480df01a2040a174c53508ad01b60c78441056201b426942a38a6a000a036c0ab081602b4006846501a20a8c16b82e109ce0a9400ec01d000a01b2151c0d1001a04b40c282b5098213a4151852305d20c7400342e986a60a2e1a2806701fd063e0c782df071a0a2c1d28179056a0e62145c2ff074d063e1d384ef0701060e0c781828177051402c826501760a2c15a834c85cf0b9428c428b851602ec29a82e702ea1082173c2e702ea11ea173c1f902fa0b940ba82d909de1112145c0bb04cf05d423c81770a6a121a06cc2b508f102ee06c80bb02af01fc0ba82b50829036605d8175056a10e205dc2b504ce073c05d807f01b205d428c845881b3099c0e780bb01b20b9415d854100fe05d422d845905ee113408281d707d9036605d82e50a8201fc0ba845903ea02ac1f6807903a609fc22f40bb817605dc06c813d06f602ec29a80d98a3205d426340bb85ca0ba41738523053e0a2c18180d10002014416c80d101760c7429a818502ee13742508105012e055c207804d00f203dc06c8318860714d40bb846885170b9416c80bb030a0b9c14f82e90a460c0c14584e900a2034418e834509290c0e0ba845c85170a2c181800086f70ad42654379856a1252133c26706f201fc1b8426784ce01fc1c382e50a22073c1c182b906f60aec08281d706b90e1e0be81f9070d099e0bb83ab02ea14d41cf4265828a00f2121c26504ce090a0a2c145081a00c41df440d806205141dc840d00b201fa206c14500620f6a1a6c175064705dc23b414580620512190c079016d0b5615d806c828b056c0a2817507a509a6056821181ae04a20a2c15b028a05d41de414582ea056c02c807f076d04a60b182c880ff004c10480df05a9015603b805480b3016403f848d02520cd40a6834c825305440a5833280ff016403f8031067101fe1348267029205140a58031066d0166094807f00b20b7c28b81c30522084420642ff8a2e0e0410480df05620e8c12e83a8842308440a6805308ad0ae607182b88423014c1c041d780f201ba0b8c1c303ad04a6018807f00b20b7c28b83db077e014c1dc407f80b20b7c28b8151029601fc0e1839f0716031e029837e80ff00c40e1814b00b20b7c28b83d3077a014c1db4059838605c402c81d7081a031c03f814d08660ac425e8291029a115c068820901be130c091849d04b901fe20680c7052204a41cc837505fe082406f80ab06ce0ac41d180790422001c08e828506420e8c1ba83a9049a049c03f432183d6074c1d482f904b7145c12e4211874604a417f80df0412025c190844f0646096c108444f84fe0ea2206c4c1029a0e9a063c291018e05340bc83a4845f0be428b822e818f0e6422b800d01a2082406f81cf097a031c12e84c285230e340a6847283af0d640a683cc80b300c40a4817107b6075c1dc810107b60efc0c2829107ae07ec02c81bb036609bc20241d7838605c40eb831f82f20f62148c0df0412004c16480cf018e09741ee41e5824607c405c41d780620f320b8c1c3025205440a584b709a20a4422780ab07160e7c1bf8101030a0e7c1bf80df04120d940b8839b03ea01e4001809706420c7c0f2849682e307ec0b881bd013a10340eb409d83f605c40de809d03b113460a484b7099302b428f44b983f20f5225bc151038611b4018814b038612c60bb83d0893b127407840c7860a0b14063449d8a220b2a24dc08d008d126604281ef05ee0b7402a4121824202e2248c4f30059123e03e81d2891b099c134814688db05d40bb839c889f05440a58372885f07940f381b4884f106403e83de861f070428e42d1861e05f20efc16f05a1062e0c581de880b09a402780fe840b085c10243f784fa08ca081c013020504de0ae8136822f045c2064183838a060a1e2c16d02750b46147823883fb07f40ec428b802a0a2a029c0df00a509ee1688000839f05c40e7425982ea001a0d1c20d033605ac18a407180e209ea081c1a3025d03ee081825901f50e4607884f900550d56041802a868b025c0234343801e10ba194c4b1065212c40bb853509710cbe06880dd01e10c7606d831c865305d4254431d823a03c2036c07900d90c6e0b6831a85ef02140f7830085e3039401442ed81ca14ca171c1d306aa0bea169c12501e5076e0ed802a826b05b409a42cf82ea1252160c2a905ca05f214dc07300990a66073802c805f05c404e802e85170544006801a850f0044014425f80220a6a12bc0110a1e04b211dc26704ca08ea115c17d04520524103813883c3039411541db89e607420b2c1db02ca078212ac0110361092e03e8011004d08d6139816682a7054c11a415b82b6098a110c1bd02cd084e00780eb00510816123823c839f026401741c7801206c60418026835f13c40e741a18a2e08a20c3c009021308a42728028800f001c08480310721044e0b6832e8213044c039800705a6109c1a2818702e205b424c848d00f20fdc0d08149029a123c08480a90282069c07f825300ce097a0d0c007030e05b4246800d02e612742278209025e0b7c163803508da037c06880c6830f044c03981b08227061c00381af0342044c0e1c14904c5044e0d081870386001c01a811308d9070e0ab831c836300bc00341a1830e001c0d081af8a4212720c4c14d001a06220c3c2b5030e126c0bc848e834b08340ae84de830f) (ReplayFast.packedGroup 6 0x50c03f83e282870f9c14b814302b60d6a0a1c251075a055426f82a307c2050c10d821905210946151814504a20f9a151c3e7019a0a5e0ba83e484a305dc1f4817502b20f920d6c27d05c5013e0f3804f052e09440d6412f82a204ba12cc4ad02ea129429a81770969088e0a6801c842b0854111411184fe0442115c00704b211ac0bb822a8543025c290429d812e14520cac19703290a6614c847b02ea120a14cc2990a6a122214cc177090504ae0b6812a8177082405d412b825604da148c0d1064d032e053803c8027004c065428b8516001a044c06103360222145c2cf027a0de2115c5350515076e0ed82af0552061428b82e504550a2e0038175056a124a0c0c0e5030106a604381a8822f004408b802c84f70614200427580fa0c42110c169044109b603d80e1005902f60fb80bc84cf024c030840684cb00e4001423182d60834118425581de000a116c19b0269027e0b6809e83fb095415482e68367080c0d941e984160c3a05dc0eb0176084a0ddc203037507960a8801c83af0abc28b822903ab081c08c404b8a0e012a098c14b003904660cd815d0271045e09882aa809704bc0258207023208ca025c12f025a081c0c28233022e012a0e6c079018106a6007829882630b6c09841a18106109a085c1b5037e06b2022c275022e042c08c804482130424041807506d102a6048828f015106560de809303f9063e1418110831303ec0dd417f850607520abc2d1025d04561fb81d2821314141bb40d78306094a00ec03901ae007401d837502120e0400884ef05c20454016808100ea001c08283668213007406b80eb0701035e149801d0682004406b802905560a7c12b8185049208fc02a8015003605e40288463085e0406137806a81af035c149801d0202033c06a834105ea0fbc03a81e882030074076800705260d04124823f01e60494035827881af007401d8293082d007600e80cd02020a4c06b801100520aa417283868203007401d829306e1035e075817506fd00760808293002200a40ba82b501ae0aa4172801d08bd035e15a80d6820303b414980cd01ae05d42268293020a0fb403a80d982f60c4206bc293007605d420a40cd842e09b2063c1950a05030613f81a880a712341a7400581a209ec1a14003856a03040018053090200142238293006e0a42060c00300a6120400280c101d6111a060c005004a000c0298481007a04a40678447041213aa029c2b500a502a6100819702c9014e06380050152000c00882f105560b6c0298243019a115c0608102819b0624053817908c5014e002801105e20aac16d805300060cd41c08293018304040308185029203040dd826f0a35031e0028053028902a60298003000a0e9c26083c308c9014e01b82b50006001406380a9082e014c1858115068502f609180bc8153019406680050022031c17882ab05b60abc16380e50006035c097813101520364039807507de04a406780ca8153058c05482430a3d036617882ad085a07940728129019e13ac23340d7841205e402a40cd800a004406382f1055e145c00180d7015a014c066812881af014c23140cd8682035a063c003098205e400184d700060d4c1344003856a000a04ac0eb0889000e00280030296025406c8011088a082407581088177068415740958006070c00280030296025401b815100220e7c17882af0a2e031a04ac2b5012a001400880bb05e20abc28b8003029605440bf837e812b0ad4002801101760bc4157851700a6001400880bb05e20abc29180030296039420a845f0246025205dc0030296054400280110176033406e82b508b9033601482af0a460ad421c80950246133a04ac0f1019e04a2001c0050006099c1498175056a1112001c00500220334072829305e2095c154818505ca05d40be82ed03d609f40e68157056a000c04a845882af0014066801105e20aa4172817d02ea0a4c0ab81f9056a117a0b8c09302c9025604a8164819b033415a81708303037422e417182ea05dc05384ca828b009401e40cd856a00140668145052605d4222414582ea11e2066c0050022033414982f105520b940ba817d082a07e422f40cd800a05d421c80cd05ca0aa41a1845c819b133c00ec1f902f900160028033003a0334002803702e103360028033003a00141ed83bf006e0d6408183b881770ad41cf401d800a00cc00e406d81c608b202cc1f302f90076002817702ea029c15a83d0800b01640a280bb04ca00142408423088e13bc10482df0a2e073c23e801d01d208b200ec007003a04141f9401d89de0b5c27381d6800b063c002828b088100160c7806d003a040c2318005000e073c24c8460800b040c231800d005e11840f78005053a0a8416c842d025a0614082834507de0144190400583de040c006810507de01e400280cd00a206141a24055856a115a00fc1ef05ee0214177400580f2006c05b800505aa0af200ec00d09ae119406881cf09a607bc0c08007023a02140668185003a102c046804700a2007a00ec1ef00aa0af415f82bb053e00720c0c1cf09a60604082840a8303025c0f7800d00f203340c282a3054210b40c042a381a2000402883448517040c20b406d831e01b414582e1054a0a8c0c18103001a0ba41a08015003601441a2819d05ff041c129428b820602b41a0800d025a061429a828b0005))) (q (q (ReplayFast.packedGroup 6 0x9040a3817703ce0e5a07fc00502ea03fc15a84a881ff05d4066845101d603fc255413382ea0f3a098c27f001e03ac299412d84b60aba08ac177094d04060df831281d312341a3406d826214ac03640d7812214c200fc11d003d02fe02883fe80e3003c248405985060162033c14b09e604fa032c0ef01d10116070804480c709ac06b4059810e0b8a02ac04b086501060088040800b0164002806300ca0152031c071000a018c03282fd07320f340338473097a03740ee82a709ce02fc08283fd00fa01ba05fc00500c6019417e8067097a001c01e83cd010e0e6423980dd03ba0ab427880a7097e063c261406785fa001403284bd079a018c1cc803b0866020c0e382a709ce01bc0e183fc800b01c4031800500ce01941bf81770a6a0e12033c00500ce019417e845880cf05dc002806500ce0edc03183bb040a032a033c2fd000a019403381a308a1019e032806700ca117c0a881fd0096028c1f681f302fa0bac13a406782ee116a002c2fd00c60194033800f02020e6c08a847501a20d0c06e82af05560b1c16d81a3094a05440968005030a014406180f5017d04560298247037213140aa806b05a602ac0d2410180c6019c0808115026605440bb800f02d603441a180dd000a0abc12b8051058e061406180f500c602fe02680bf007905ae0a8806508ee029c0fe804a8267018c033810100ca05dc09981f3034612aa099c063022a003c032824502d603441a180dd055e0ab429184f1032a052409984a7095603c4091804b03fe0cb20cac2c1068505ae122846f08ee05ac0ca81c9038106760f983a0822b01940bb80cb073904060078247022a05dc0ce815100760404025419d848e08ec032803b009607d40d88083055a13c40ca84a70956055403582d3091602ac141848f07f106560d68230822b091c11f823b001e01940bb839d014e0a54025806b01fa06541378101029208540c1837c820306c415684f1010607d408a825e80cf018c032806702ee032c1e8406780ca0cdc123823f03720f4414a806b030604040338253033a10ba0dcc1e3037106560d18392822f07d40ca4115840e0452064c00f022e03240c2803e834f039c0d341c180fa0fc20d3c0dd045501960328247034e070411d81c582aa0b4c03541c3815606e20d3c1a70156070603281b9848e06be13c823e824307c409041a780ca069612381a189c208fa0a2c175063d019602c806502ea05140bc80cb07b10516018806502ea0ce4134831e80cb0194031c07100c501960a28245047e029c13c4063848a08ec01b806502c604a41348063047a087420282030371066609181f7017106560418355055a10b409180b8803b01f400e4173812201320aac0d500d5050e14a823e827f021c0c7413382d60834118827b026503a60748142826b07d40254071848a08ec038410782ba041c09a4131850a1152084c085021104be10783ca81f3076c015404b809605d41b9833d02ee09a421b40ad83ae0d0a03fc07d00fd01c612280ac80b30a84038404b82ea012c2148059029203e4286843481f304c41d9841501f210e407580ff0875040e043830081ff09fc21840f98096068c214405980b2012c184842880b3012c2148131086a0ecc20a81a30872084c15482e500b1012e09883b30206092420a833d02a20a4c21c80ad009610d2056c1e907e9012e09883b302a2105414984390206092411f800b067a012c12b81dd030a0aac15682db09e204bc0bb8233086e09f41388183015a10ec12980ff03e603e4033829b03a5012e149843901ce1094082807f0096092a098c03502071054005842102060544214815507660d0c1578517034610e40988435027e0c320aac10302a210a40a4841508420cf40d284df026a01a421c8207030a10d406f812b086e055421d4103882a108400b81730872040c214803d067a06460b6818d82ce05b40ae813709be09dc24b4173802e00f40b98167067a06640c6823502ee0df40e2843680b3016421d4131826210ea097c009040e083409784288287038c22540e981d2050a0bfc17508dd008e0af80228297003c0738028826309fc176410983ee05fa022c11d01020e4200ec367008a01fc084808106c20c241b1801d0662062a00ec36d000604c400e81c306c901160d08191008a0d740ca8363040e037413081490296098c1b24195841a01160228245046501161988057008906460d0819106d20db41b7827f06ba003c1764191832205bc0ca817706d506460c881a180760d7a0c8c0ef0612000c1b1418d848a08da0c5c1e903bd050607a80c480e301c40a0414f84fe08bc088414381be08aa0a0c17302cd041e083818c827704ec07280dd083904ee07080dd027608342098411082e050419d820b05fd050608282070282093c19d8073084e05bc14781c10315050612f8149029610540d381408277037407081430822106409d823902d6105c2098011029e0b941548027020a06820a7c1770836107c0f9817d02ea052427e84148277037407081430822107c146828904fa106408284270676094c0a782e30022104c0b581910275053e0f681830835050e0ef841080ff0f7c1f3817507ca01fc17e83ea80ff01fc0a4814306b60f9c0a7826307c9055612e827f03da06bc183414380fe052412883ad07ce056c1f2814b045a0f8a03fc2a307c2) (ReplayFast.packedGroup 6 0x32c04181db005a0ab427880c101d1007603880f902da01b401a81c1003a032406b80b3000e019c07440c9819607bc00281a50166076c0078103005a001c153810509ce01bc098406d833605b40648005034a048c0e081e7078a032c10381ef00da075a091c119003a032400281a501ca05b4103814f01d10076041801d0112032a038c0ab01f2048c0e080a70196020c00281a503b604c407480b300e20732091c00d025502b60568183007203e2056c0f9024607a4112803104ca027c12c80ad0301048e07c817d03d209640188181050e0abc2918129006e050c067812301e105f624f817e8247048c0be41e981f207a406e809e83d300c40c041e5821202e2047c075010604d4047825880cb001c194816b00ca02fc06881e483cf00dc01981c083cb0ae408e849c826f09dc09b41df800a0ca203fc08300fd06660cc8156822304440ab4127800e0934093832b05020a140be41db81d602ca081c1a909e6040a0ccc079039a0b740cc41d7853a001a0eac079010606f20e9c105000d0006005800081db03b401641c981a2028a006c00d066907160068352800f003400341c3801a0f6a0e0c00d06b106fe00683b4837b00341d841b9801a0f720d6c00d067d069600683a6833f0034232419d801a13020cac00d09ad064600684da831f0034220418d801a12020c3c00d08e1060e006847c830300341eb417f801a134a0bec00d09a905de00683d882eb003421f416d801a0e920b5c00d0729056e00684a282b300342574157801a12ca0aac00d0855054e006834882a3003423f414b801a108a0a3c00d0885050e006843c826b00341fd4133801a1022098c00d06cd04be00683fc823f00341f9411b801a12fa08bc00d08ad045600683cc8227003425e4107801a11ca07fc00d098503e600683a281d300341d440cb801a0dd2064c00d071902fe00684528177003422340b9801a119a059c00d0701028e0068416813f00342304095801a0ee202cc00d0791014e00683be8097003419c4021801a00dc211400d800a012c15a802102ea03a4006817704d2129a025c2650019008605980050096008402c404b80a6003400280a3013e05d40108479006e02540258181022e133a04fc17500420034002815900620f4a04ac00d02b205d405c80218166003401b80bf02ea012c010809f05860d3c0bb82690989008605180bf02ea003401b804b0176025401040bb814605d405d800c817f00340898175096200340ba8161066e132205dc2c308e902e600680050586131a059c15b0019028e01c800c813f0394010c1f50041014e0ac800c80430d5404181da801b00340108053056a04ba029c2b5004205d4236805304420e6a029c02102ea0ad40ce8021056a11b40538021014605d415a83730106003402980a3013e039407c40a38a4e00840ba8357014600840ba8333020d028e04f800d033e014a010c1750146008405980b90a4e12c2059c00d01a600840ba82b50229008629a80b3037a02ec01080b881770ac4059c0a302ea02cc1e780a7013e00340298175014602ec1d983d502460edc06880f10596144418b40b3806600340298175013e015405f84a508a202cc06f80d101e20b2c2888317095502fe121812a8177037c1db40a3804a027c006805301ca028c05cc00d00a605d404f82b5078e114402f82af0a460cbc08a80b3014e012a059c175024612aa04fc00d02ea027c00284a9016605d40b68351031902ce002800d00a605d404f80ef02ee032c265409f801a0014293832880c7047c197400d800a0954031800d056a00140ba8357073e02ec1bf400d800a0954006400181a202fc0004063806a018a034c05b01910036006806380a60014001400d806a0014029800d02ea0334059817503ca12c2006c06900a614d4055817502a200341e9840306a201d42858185049208fc14a806300b610ba006c17503ca12e40064069807614d4025405982ea02ca006c175001a05441db820902ad014e02980b900a6016415a817e80b303fc03480ff00a6016404f40ff80a6149c1a6822100a6016422480ff090a05d40a9847481ff014c02c80ff0781027e0ba809f08e9014e08d8053028d04be0ba8392823700d402982b5023605d408a411b823605d40298059056a1294053804b03f600140ba84a9049212ac09780ab07f104be0fc817500ea0c94097809b091504be07682cc80a70164293805302d20924186823b025d014e0ba805302ee1312029c17500a609240a1817c823701640a58309056a04ca07fc0eb014707540c340598146016405cc38902ea149c1c540a380b20ad40bf80d302ea00141de84790012028c07f804a81470ef4004800508f2028c1f8807d0171028e051832281ff020c05cc16b0531016602c80b9006a05d41ab8005073e0dfc09883a08173149c07f405981fe149c07f80b9007601640bb804b02ea046c124823b03220ebc1ea827f039a0be428b81d5044d046e0ba82490476064405583d0817303fc01d805902ee012c09a8009010605ac0ba81c7055a10b40418249047613340aa80b9023603ca02cc03b0a4e001409a817500b200d41e9405982ea00140048183051601642674183800a05d40bb84cb06a209240e2417d83060c4c08c416b83e609fc17140ff806a03fc0a5c175019a0f1a07fc0ff028f05d41c98249042e)) (q (ReplayFast.packedGroup 6 0x5040264009806e00340538009034605fc0188195033e034406e8343055e0b1c0cd811900c2081c0c880c500ce03d40b98006801304641038037001a0024010809f0172017c072812c801300dc00680a704260ab4278800901a200bc01c802d011209fc0f6848f0051002610980eb006e003400484e2801700ac00f8025007606fc09d8011001a002c0a181dd055e145c0d18119031e081c12e81468017002c051830d040e0074106818e8023007c008403b803e034c012401f800a000a005c00b003d00e600582988007002c0014035801600f2018c00b031900be0058182805b002c0a8402b8016052a014c00b023d009e00581068043002c05d40198016014a00ac0eb029d002e01d8019001600540ba400b8032002c002818e8017002c0f18027003206b412482b5047e0154010802500560574014805b02d2066c20281b28033006401382b5025e00540bc8132805704dc0b34019801601d401c80d900190056124823b00d603540798125004e0682005c249006a0ad408a81450072003415a8115002a00140e1804b005607ec11f8095052a08840058059018e01ac0a684ef009e09bc17081b5054a0062015c1b90302029c0df80050386009c0de81cd05e6139c03c802700de06f2014c0fd015d009e0558249035d008601c82230019007607584ea801b00a4002801d0042000c0b58169001e032c006802702e20c541a58273020100a6014801c804f0084002801d0006009a010c03b004100a600782010195009e0c9816a8043003c065401f8392052a008c02503360082007c00f004202c40028026801f02c40148025001e001c00881050261004600f81a5005600d40e081db002201d40bd802c8057007c0588003004a00a6184801c803f003c003801d001a062a007c01f001e02ca00fc01f032e008200fc00f013e007c0188094804f09940cd8024803f00e405d8021030a03841aa82ad09e20792007c005004e065c010801f038202040d280b1001e03b415782c7032e0084073800d061200941048068803f009c0588099006a14840018309003d009e056801d004202140c280390062009c0148053023a058c16480cf005605dc021807105f100ae0b1804b099100a601c80b10042066c0128031004e02140c281a900820ab40a484f10592042406780450531009e08681a701b6014a012c0bf003f007c01280ef032e00aa012c02502aa009c01e81df030e041401780470269009e0188059004e01d40828134804f061c0188059001e077c06f8029054e139c01f4025804e0094015c187007205ac002806c804f065c00f4025803e00940cb8258804b00140aa80070396036c08e80ef024e0ca200fc02702aa00ac00f8135030e077c012804783320962012c15500360164013802b03be00940c381590036016424c81cf04b1007e00d8059011a007c2908328803f006c02c849b00a2073c12c818702b2007c0e940278036016401380468057006c01a8058804f006c02c80ab004e025c0154047806a061a015c02702aa006c02c8021000a019404c8258804f006c02c8027000e077c071800502aa047407782b1024d009e0aa813502ae006c02c802705420ca2013c027005609640e682fb056e0e3c05e402b8036027402c40278036016403c807704b2009601780068037006c0ac802b014e055200dc01b030e00840b580270652017c15684f100920174023801b030e00940aa8201030e00840b5832900be0abc28b805702e1017609a815300ea01f403d815504b2001c13380f70a35012602480a102aa02040e940498036061c010816b004e0ca402f82ad09e20abc28b802502aa0124045820102ca015e13e81e080930ca4023c11104b1009e0138135005602840aa4027804205ac00480470092096401382ad09e2015c003813f02ad015e00d802b02aa011c010816b0012009c15782c7030e054c02b805d01a202fa02ec02102d60024048804d017e03d406e80c28093006c0c3802102d600240a9818b000e09b415785230036061c003802102d6055c03180be808f054c03e807b04b2062c003402b803600940c3401b804205ac02e81dd055a10b4155829f000a03bc004815300760554036802b00fe04d403a80cd02b6005400d814900b6012405b804703d6026c0c4407f804205ac02e803b02aa0774156842d020a02ac0038159010204840ab406d80da0962015c249047e03340ad805102f200ac0ac826f085d01760ef80eb017d00960588025004212ea015c15300d6008e0bc8158804300c4010800504ca016401b8155011e008401c800504ca061c01880590652039401582a709ce008c003803f820a01bc09a402380620084002826500b200e40c3832901ca00dc0aa802b055a10b415782b3023a02d4028803f021d008618d807f004600e401b849f02c204e41038021014602ec0cf80950106039401582af0a2e0172010c02100960842010c20702c2127c01c800f010e00840c681b101d60abc28b8039093e08a40c64087868603741578517040e08a40e2851e80ff0b0c00b80ac80bb08a40cf4023858600dc289815f00ba008c10f81bb02be01740d581b680db05541948187006a01b402c81c7055a13c4060815680e3148c078406d806a01b40df81d5010a074a036c08703a601fa00ec0f9003a05ac0028003034a00d40e0803b0022) (q (ReplayFast.packedGroup 3 0x67407f807d0029000615a800300320ad40028009022a009c01b800d014e046c0898061022e03741a182af05560ab4163829f09e2004400580010122001c03380fe8003061406880130001004603e80a1025d002e0e881ed01fd0026019803a800b002406980050016003e007801700690026002801f0049001609e800500220024001801982de024c05381970402018413380a903b2029407d810a80230c240024009800a00cc02c8197003500160048011000a000c19440118012029c11280030045002601b800d014e00cc004801902ee02540c080d10346070c06f819b0232018410381b904ba053c1828073058a) (ReplayFast.packedGroup 1 0x15a80050012000400780548003001415a8009022a029c08d800102b60c2408c80890346044c1038117025e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12847 : (runProg 5 (evenMask 217) (s12847,get4 s12847 0) p12847).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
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
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  intro h8 h38 h39 h56 h71 h74 h85 h86 h104 h108 h116 h119 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u87 := (R u119 (R u85 (R u71 Z1190 71) 85) 119)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u33 := (R u39 (R u37 Z1878 37) 39)
  have u45 := (R u39 (R u37 Z1879 37) 39)
  have u53 := (R u39 (R u37 Z1880 37) 39)
  have u5 := (R u39 (R u37 Z1881 37) 39)
  have u103 := (R u39 Z1958 39)
  have u44 := (R u108 Z2223 108)
  have u52 := (R u116 Z2647 116)
  have u117 := (R u119 (R u101 (R u85 Z2742 85) 101) 119)
  have u55 := (R u119 Z2806 119)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have u81 := (R (R (R (R u85 (R Z1091 u69 69) 85) u86 86) u87 87) u117 117)
  have u93 := (R (R (R (R u85 (R Z1092 u69 69) 85) u86 86) u87 87) u117 117)
  have u89 := (R u121 (R u93 (R u91 Z1293 91) 93) 121)
  have u29 := (R u93 Z1447 93)
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u97 := (R u81 (R u65 Z33 65) 81)
  have u72 := (R (R (R u71 (R (R Z349 u67 67) u69 69) 71) u87 87) u103 103)
  have u79 := (R (R (R u71 (R (R Z352 u67 67) u69 69) 71) u87 87) u103 103)
  have u15 := (R u79 Z724 79)
  have u17 := (R u81 Z830 81)
  have u82 := (R u85 (R u81 (R u65 Z862 65) 81) 85)
  have u83 := (R u85 (R u81 (R u65 Z868 65) 81) 85)
  have u113 := (R u85 (R u81 (R u65 Z875 65) 81) 85)
  have u95 := (R u93 (R u91 (R u79 Z1591 79) 91) 93)
  have good : Claims4 f s12847 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u108 Z2474 108),Z7365,(R u1 Z3 1)⟩,⟨Z685,Z3173,(R Z7664 u104 104),Z685⟩,⟨(R u27 Z1402 27),Z3810,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u57 Z2074 57),(R (R Z6798 u82 82) u104 104),(R u57 Z2074 57),(R u57 Z2074 57)⟩⟩,⟨⟨(R Z167 u8 8),(R u116 Z2696 116),Z7425,(R Z167 u8 8)⟩,⟨(R u79 (R u71 Z752 71) 79),Z3355,Z7724,(R u79 (R u71 Z752 71) 79)⟩,⟨Z1622,(R Z5096 u86 86),Z1622,Z1622⟩,⟨(R u74 Z2162 74),(R Z6855 u128 128),(R u74 Z2162 74),(R u74 Z2162 74)⟩⟩,⟨⟨(R u1 Z424 1),(R u119 (R (R Z2857 u87 87) u103 103) 119),(R Z7465 u104 104),(R u1 Z424 1)⟩,⟨(R u79 (R u72 Z812 72) 79),Z3472,(R Z7773 u104 104),(R u79 (R u72 Z812 72) 79)⟩,⟨(R (R (R Z1813 u67 67) u97 97) u103 103),(R (R Z6372 u82 82) u104 104),(R (R (R Z1813 u67 67) u97 97) u103 103),(R (R (R Z1813 u67 67) u97 97) u103 103)⟩,⟨(R u101 Z2310 101),Z6976,(R u101 Z2310 101),(R u101 Z2310 101)⟩⟩,⟨⟨(R u108 (R u74 Z604 74) 108),(R u57 (R u27 Z3014 27) 57),(R (R Z7540 u82 82) u104 104),(R u108 (R u74 Z604 74) 108)⟩,⟨Z1109,Z3641,Z1109,Z1109⟩,⟨(R u116 Z1860 116),Z6768,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2381,Z7295,Z2381,Z2381⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z2560,(R Z7372 u104 104),(R u1 Z36 1)⟩,⟨(R u74 Z698 74),Z3193,(R Z7681 u128 128),(R u74 Z698 74)⟩,⟨(R u93 (R u85 Z1493 85) 93),Z3816,(R u93 (R u85 Z1493 85) 93),(R u93 (R u85 Z1493 85) 93)⟩,⟨(R (R Z2140 u10 10) u44 44),Z6819,(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z2776 u38 38) u53 53) u56 56),Z7444,(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u79 (R u71 Z761 71) 79),Z3373,Z7738,(R u79 (R u71 Z761 71) 79)⟩,⟨Z1712,(R Z5457 u86 86),Z1712,Z1712⟩,⟨(R u108 Z2201 108),(R (R Z6862 u104 104) u128 128),(R u108 Z2201 108),(R u108 Z2201 108)⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),(R u119 (R u116 Z2892 116) 119),(R Z7506 u82 82),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R Z908 u17 17),Z3508,(R Z7786 u128 128),(R Z908 u17 17)⟩,⟨Z1818,(R Z6540 u104 104),Z1818,Z1818⟩,⟨(R u101 Z2317 101),(R Z6993 u104 104),(R u101 Z2317 101),(R u101 Z2317 101)⟩⟩,⟨⟨(R u108 Z611 108),(R u121 (R u91 Z3041 91) 121),(R Z7558 u82 82),(R u108 Z611 108)⟩,⟨Z1113,Z3694,Z1113,Z1113⟩,⟨(R u101 Z1936 101),Z6773,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R Z2429 u103 103),Z7302,(R Z2429 u103 103),(R Z2429 u103 103)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z2592 u82 82) u113 113),(R Z7400 u82 82),(R u1 Z42 1)⟩,⟨(R u74 Z709 74),(R Z3208 u128 128),Z7699,(R u74 Z709 74)⟩,⟨(R Z1522 u29 29),Z3866,(R Z1522 u29 29),(R Z1522 u29 29)⟩,⟨(R u74 Z2152 74),(R Z6831 u104 104),(R u74 Z2152 74),(R u74 Z2152 74)⟩⟩,⟨⟨(R u72 (R u71 Z380 71) 72),(R Z2800 u117 117),(R Z7452 u128 128),(R u72 (R u71 Z380 71) 72)⟩,⟨Z777,Z3380,(R Z7745 u104 104),Z777⟩,⟨(R (R Z1737 u33 33) u38 38),Z5968,(R (R Z1737 u33 33) u38 38),(R (R Z1737 u33 33) u38 38)⟩,⟨(R u108 Z2267 108),(R Z6924 u104 104),(R u108 Z2267 108),(R u108 Z2267 108)⟩⟩,⟨⟨Z565,(R u121 Z2940 121),(R Z7522 u82 82),Z565⟩,⟨Z1001,Z3602,(R Z7803 u104 104),Z1001⟩,⟨Z1831,Z6592,Z1831,Z1831⟩,⟨(R (R Z2351 u38 38) u45 45),Z7004,(R (R Z2351 u38 38) u45 45),(R (R Z2351 u38 38) u45 45)⟩⟩,⟨⟨(R u93 (R u79 Z660 79) 93),(R u121 Z3132 121),(R Z7644 u104 104),(R u93 (R u79 Z660 79) 93)⟩,⟨(R (R Z1227 u8 8) u56 56),Z3718,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u101 Z1940 101),(R Z6779 u82 82),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2445,Z7334,Z2445,Z2445⟩⟩⟩,⟨⟨⟨Z161,(R u116 Z2674 116),(R Z7405 u82 82),Z161⟩,⟨(R u74 Z715 74),Z3317,(R Z7706 u104 104),(R u74 Z715 74)⟩,⟨(R u93 Z1536 93),Z5078,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u108 Z2157 108),(R Z6848 u104 104),(R u108 Z2157 108),(R u108 Z2157 108)⟩⟩,⟨⟨(R u72 (R u71 Z385 71) 72),(R (R Z2804 u86 86) u117 117),Z7458,(R u72 (R u71 Z385 71) 72)⟩,⟨(R (R Z801 u8 8) u15 15),Z3441,Z7760,(R (R Z801 u8 8) u15 15)⟩,⟨(R (R Z1762 u66 66) u97 97),(R Z6072 u104 104),(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R u108 Z2274 108),(R (R Z6951 u82 82) u104 104),(R u108 Z2274 108),(R u108 Z2274 108)⟩⟩,⟨⟨(R u74 Z593 74),(R u121 Z2976 121),(R Z7533 u82 82),(R u74 Z593 74)⟩,⟨(R (R Z1036 u82 82) u83 83),Z3633,(R (R Z7811 u104 104) u128 128),(R (R Z1036 u82 82) u83 83)⟩,⟨(R u108 Z1853 108),(R Z6723 u104 104),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2377,(R Z7011 u104 104),Z2377,Z2377⟩⟩,⟨⟨Z675,(R u121 (R u93 Z3144 93) 121),Z7657,Z675⟩,⟨(R u74 Z1349 74),Z3747,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u39 (R u37 Z1969 37) 39),Z6790,(R u39 (R u37 Z1969 37) 39),(R u39 (R u37 Z1969 37) 39)⟩,⟨Z2455,Z7353,Z2455,Z2455⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R (R Z2485 u104 104) u128 128),Z7367,(R u1 Z5 1)⟩,⟨Z686,Z3174,(R (R Z7666 u104 104) u128 128),Z686⟩,⟨(R u91 Z1424 91),Z3811,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R (R Z2112 u73 73) u97 97),(R Z6800 u82 82),(R (R Z2112 u73 73) u97 97),(R (R Z2112 u73 73) u97 97)⟩⟩,⟨⟨(R (R Z191 u66 66) u67 67),(R u116 Z2699 116),(R Z7426 u104 104),(R (R Z191 u66 66) u67 67)⟩,⟨(R u79 Z754 79),Z3357,(R Z7733 u104 104),(R u79 Z754 79)⟩,⟨Z1626,(R Z5100 u86 86),Z1626,Z1626⟩,⟨(R Z2193 u44 44),(R Z6857 u104 104),(R Z2193 u44 44),(R Z2193 u44 44)⟩⟩,⟨⟨(R Z429 u10 10),(R u119 (R (R (R Z2858 u87 87) u103 103) u117 117) 119),(R (R Z7467 u104 104) u128 128),(R Z429 u10 10)⟩,⟨(R Z904 u17 17),Z3475,(R (R Z7775 u104 104) u128 128),(R Z904 u17 17)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u103 103),(R Z6501 u104 104),(R (R (R Z1814 u67 67) u97 97) u103 103),(R (R (R Z1814 u67 67) u97 97) u103 103)⟩,⟨(R u101 Z2311 101),Z6983,(R u101 Z2311 101),(R u101 Z2311 101)⟩⟩,⟨⟨(R u74 Z605 74),(R u57 (R u27 Z3015 27) 57),(R (R Z7541 u82 82) u104 104),(R u74 Z605 74)⟩,⟨Z1110,Z3642,Z1110,Z1110⟩,⟨(R u116 (R u108 Z1864 108) 116),Z6769,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨Z2382,Z7297,Z2382,Z2382⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u116 Z2578 116),(R Z7374 u104 104),(R u1 Z38 1)⟩,⟨Z701,Z3201,Z7688,Z701⟩,⟨(R (R u93 (R Z1496 u89 89) 93) u95 95),Z3817,(R (R u93 (R Z1496 u89 89) 93) u95 95),(R (R u93 (R Z1496 u89 89) 93) u95 95)⟩,⟨(R u108 Z2144 108),Z6820,(R u108 Z2144 108),(R u108 Z2144 108)⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z2777 u38 38) u53 53) u56 56),(R Z7445 u104 104),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u79 (R u71 Z765 71) 79),Z3375,(R Z7740 u128 128),(R u79 (R u71 Z765 71) 79)⟩,⟨Z1726,(R Z5462 u86 86),Z1726,Z1726⟩,⟨(R u108 Z2203 108),Z6875,(R u108 Z2203 108),(R u108 Z2203 108)⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),(R u116 Z2898 116),(R Z7512 u82 82),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨Z909,Z3546,Z7788,Z909⟩,⟨Z1819,(R Z6568 u128 128),Z1819,Z1819⟩,⟨Z2329,Z6996,Z2329,Z2329⟩⟩,⟨⟨Z618,(R u116 (R u108 Z3092 108) 116),Z7634,Z618⟩,⟨Z1114,Z3696,Z1114,Z1114⟩,⟨(R u101 Z1937 101),Z6774,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2435,Z7304,Z2435,Z2435⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z2594,(R Z7401 u82 82),(R u1 Z45 1)⟩,⟨(R u74 Z710 74),(R Z3210 u128 128),Z7700,(R u74 Z710 74)⟩,⟨(R Z1524 u29 29),Z3868,(R Z1524 u29 29),(R Z1524 u29 29)⟩,⟨(R u108 Z2154 108),Z6839,(R u108 Z2154 108),(R u108 Z2154 108)⟩⟩,⟨⟨(R u72 (R u71 Z381 71) 72),(R (R Z2801 u86 86) u117 117),(R Z7453 u104 104),(R u72 (R u71 Z381 71) 72)⟩,⟨Z796,Z3401,(R (R Z7747 u104 104) u128 128),Z796⟩,⟨(R Z1759 u97 97),Z5996,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u108 Z2271 108),Z6937,(R u108 Z2271 108),(R u108 Z2271 108)⟩⟩,⟨⟨Z570,(R u121 (R (R Z2945 u89 89) u113 113) 121),(R (R Z7523 u82 82) u104 104),Z570⟩,⟨(R Z1011 u52 52),Z3603,(R Z7805 u104 104),(R Z1011 u52 52)⟩,⟨(R u108 Z1846 108),(R Z6620 u104 104),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R (R Z2353 u38 38) u45 45),Z7006,(R (R Z2353 u38 38) u45 45),(R (R Z2353 u38 38) u45 45)⟩⟩,⟨⟨Z671,(R u121 Z3137 121),(R Z7652 u104 104),Z671⟩,⟨(R (R Z1249 u86 86) u87 87),Z3742,(R (R Z1249 u86 86) u87 87),(R (R Z1249 u86 86) u87 87)⟩,⟨(R u101 Z1941 101),Z6784,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2449,(R Z7335 u104 104),Z2449,Z2449⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),(R u116 Z2677 116),(R Z7406 u82 82),(R Z163 u8 8)⟩,⟨(R u74 Z716 74),Z3322,(R Z7707 u104 104),(R u74 Z716 74)⟩,⟨Z1606,(R Z5091 u86 86),Z1606,Z1606⟩,⟨(R u108 (R u74 Z2158 74) 108),Z6850,(R u108 (R u74 Z2158 74) 108),(R u108 (R u74 Z2158 74) 108)⟩⟩,⟨⟨(R u72 (R u71 Z387 71) 72),(R u119 (R (R Z2853 u103 103) u117 117) 119),(R Z7460 u128 128),(R u72 (R u71 Z387 71) 72)⟩,⟨(R (R Z802 u8 8) u15 15),Z3443,(R Z7762 u128 128),(R (R Z802 u8 8) u15 15)⟩,⟨(R (R Z1763 u66 66) u97 97),(R Z6296 u82 82),(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R u108 Z2275 108),(R Z6954 u82 82),(R u108 Z2275 108),(R u108 Z2275 108)⟩⟩,⟨⟨(R u108 (R u74 Z595 74) 108),(R u121 Z2977 121),(R Z7534 u82 82),(R u108 (R u74 Z595 74) 108)⟩,⟨Z1106,Z3635,(R (R Z7816 u104 104) u128 128),Z1106⟩,⟨(R u116 Z1854 116),Z6764,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2378,(R Z7013 u104 104),Z2378,Z2378⟩⟩,⟨⟨Z679,(R u121 (R u93 Z3150 93) 121),(R Z7659 u128 128),Z679⟩,⟨(R (R Z1355 u82 82) u89 89),Z3749,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨(R u39 Z2016 39),(R Z6795 u82 82),(R u39 Z2016 39),(R u39 Z2016 39)⟩,⟨(R u108 Z2462 108),(R Z7354 u104 104),(R u108 Z2462 108),(R u108 Z2462 108)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u57 Z2490 57),(R Z7369 u128 128),(R u1 Z9 1)⟩,⟨Z687,Z3178,Z7675,Z687⟩,⟨(R u93 (R u85 Z1481 85) 93),Z3813,(R u93 (R u85 Z1481 85) 93),(R u93 (R u85 Z1481 85) 93)⟩,⟨Z2117,(R Z6801 u82 82),Z2117,Z2117⟩⟩,⟨⟨Z247,Z2753,Z7435,Z247⟩,⟨(R u79 (R u71 Z755 71) 79),Z3359,Z7735,(R u79 (R u71 Z755 71) 79)⟩,⟨Z1643,(R Z5174 u56 56),Z1643,Z1643⟩,⟨(R u108 Z2197 108),(R Z6858 u104 104),(R u108 Z2197 108),(R u108 Z2197 108)⟩⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),(R u119 (R u116 Z2886 116) 119),(R Z7503 u82 82),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R Z905 u17 17),Z3491,Z7782,(R Z905 u17 17)⟩,⟨(R (R Z1815 u67 67) u97 97),(R Z6504 u104 104),(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨(R u101 Z2313 101),(R Z6984 u104 104),(R u101 Z2313 101),(R u101 Z2313 101)⟩⟩,⟨⟨(R u108 (R u74 Z606 74) 108),(R u121 (R u91 Z3038 91) 121),(R (R Z7543 u82 82) u104 104),(R u108 (R u74 Z606 74) 108)⟩,⟨Z1111,Z3690,Z1111,Z1111⟩,⟨(R u101 Z1891 101),Z6770,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u79 Z2418 79),Z7298,(R u79 Z2418 79),(R u79 Z2418 79)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u116 Z2579 116),(R (R Z7376 u104 104) u128 128),(R u1 Z39 1)⟩,⟨(R u74 Z702 74),Z3202,(R Z7689 u104 104),(R u74 Z702 74)⟩,⟨Z1500,Z3823,Z1500,Z1500⟩,⟨(R u108 Z2145 108),(R Z6821 u104 104),(R u108 Z2145 108),(R u108 Z2145 108)⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),(R (R Z2778 u38 38) u53 53),Z7447,(R (R Z272 u5 5) u38 38)⟩,⟨(R u79 (R u71 Z768 71) 79),Z3376,(R Z7742 u104 104),(R u79 (R u71 Z768 71) 79)⟩,⟨(R (R Z1734 u33 33) u38 38),(R (R Z5490 u56 56) u86 86),(R (R Z1734 u33 33) u38 38),(R (R Z1734 u33 33) u38 38)⟩,⟨Z2222,Z6917,Z2222,Z2222⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),(R u121 Z2931 121),(R Z7513 u82 82),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u27 Z945 27),Z3550,(R Z7790 u128 128),(R u27 Z945 27)⟩,⟨Z1822,(R Z6572 u104 104),Z1822,Z1822⟩,⟨Z2341,(R Z7001 u104 104),Z2341,Z2341⟩⟩,⟨⟨(R (R (R Z640 u5 5) u15 15) u45 45),(R u108 Z3094 108),(R Z7635 u104 104),(R (R (R Z640 u5 5) u15 15) u45 45)⟩,⟨Z1115,Z3707,Z1115,Z1115⟩,⟨(R u101 Z1938 101),Z6776,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2438,(R Z7311 u82 82),Z2438,Z2438⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z2616 u52 52) u55 55),(R Z7402 u82 82),(R u1 Z92 1)⟩,⟨Z713,(R u119 Z3251 119),Z7702,Z713⟩,⟨Z1526,Z3875,Z1526,Z1526⟩,⟨(R u108 Z2155 108),(R Z6840 u104 104),(R u108 Z2155 108),(R u108 Z2155 108)⟩⟩,⟨⟨(R u72 (R u71 Z382 71) 72),(R (R Z2802 u86 86) u117 117),Z7455,(R u72 (R u71 Z382 71) 72)⟩,⟨(R (R Z798 u8 8) u15 15),Z3403,Z7754,(R (R Z798 u8 8) u15 15)⟩,⟨(R (R Z1760 u66 66) u97 97),(R Z6000 u104 104),(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u108 Z2272 108),(R Z6938 u104 104),(R u108 Z2272 108),(R u108 Z2272 108)⟩⟩,⟨⟨(R (R Z589 u10 10) u44 44),(R u57 Z2952 57),(R Z7526 u82 82),(R (R Z589 u10 10) u44 44)⟩,⟨(R u116 Z1033 116),Z3613,(R (R Z7807 u104 104) u128 128),(R u116 Z1033 116)⟩,⟨(R u116 Z1847 116),Z6721,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R Z2355 u38 38),(R Z7008 u128 128),(R Z2355 u38 38),(R Z2355 u38 38)⟩⟩,⟨⟨Z673,(R u121 (R u93 Z3138 93) 121),Z7654,Z673⟩,⟨Z1307,Z3743,Z1307,Z1307⟩,⟨(R u39 (R u37 Z1959 37) 39),(R Z6785 u104 104),(R u39 (R u37 Z1959 37) 39),(R u39 (R u37 Z1959 37) 39)⟩,⟨Z2450,Z7344,Z2450,Z2450⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),(R u116 Z2682 116),(R Z7408 u82 82),(R Z164 u8 8)⟩,⟨Z717,Z3352,(R Z7709 u104 104),Z717⟩,⟨Z1620,(R Z5092 u86 86),Z1620,Z1620⟩,⟨(R u108 (R u74 Z2159 74) 108),Z6851,(R u108 (R u74 Z2159 74) 108),(R u108 (R u74 Z2159 74) 108)⟩⟩,⟨⟨(R (R u72 Z405 72) u104 104),(R u119 (R (R (R Z2855 u87 87) u103 103) u117 117) 119),(R Z7462 u104 104),(R (R u72 Z405 72) u104 104)⟩,⟨(R Z803 u8 8),Z3470,(R Z7770 u104 104),(R Z803 u8 8)⟩,⟨Z1765,Z6316,Z1765,Z1765⟩,⟨(R u101 Z2304 101),Z6973,(R u101 Z2304 101),(R u101 Z2304 101)⟩⟩,⟨⟨(R u108 Z600 108),(R u121 Z2980 121),(R Z7536 u82 82),(R u108 Z600 108)⟩,⟨Z1107,Z3637,Z7834,Z1107⟩,⟨(R u116 (R u108 Z1858 108) 116),(R Z6765 u82 82),(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨Z2379,(R (R Z7015 u104 104) u128 128),Z2379,Z2379⟩⟩,⟨⟨Z680,Z3158,(R Z7661 u104 104),Z680⟩,⟨(R u91 Z1381 91),Z3756,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),(R Z6796 u82 82),(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,⟨Z2465,(R Z7362 u104 104),Z2465,Z2465⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z2541,(R Z7371 u104 104),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z691,Z3192,Z7679,Z691⟩,⟨(R u93 (R u85 Z1482 85) 93),Z3814,(R u93 (R u85 Z1482 85) 93),(R u93 (R u85 Z1482 85) 93)⟩,⟨Z2122,(R (R Z6805 u82 82) u128 128),Z2122,Z2122⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z2774 u38 38) u53 53) u56 56),(R Z7436 u104 104),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u79 (R u71 Z759 71) 79),Z3372,Z7736,(R u79 (R u71 Z759 71) 79)⟩,⟨(R (R Z1656 u95 95) u128 128),(R Z5378 u56 56),(R (R Z1656 u95 95) u128 128),(R (R Z1656 u95 95) u128 128)⟩,⟨(R u108 Z2198 108),(R Z6860 u104 104),(R u108 Z2198 108),(R u108 Z2198 108)⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),(R u119 Z2889 119),(R (R Z7504 u82 82) u104 104),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R Z906 u17 17),Z3495,Z7784,(R Z906 u17 17)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u103 103),Z6536,(R (R (R Z1817 u67 67) u97 97) u103 103),(R (R (R Z1817 u67 67) u97 97) u103 103)⟩,⟨(R u101 Z2316 101),Z6992,(R u101 Z2316 101),(R u101 Z2316 101)⟩⟩,⟨⟨(R u108 (R u74 Z607 74) 108),(R u121 (R u91 Z3040 91) 121),(R (R (R Z7545 u82 82) u104 104) u128 128),(R u108 (R u74 Z607 74) 108)⟩,⟨Z1112,Z3691,Z1112,Z1112⟩,⟨(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103) u117 117),(R Z6771 u104 104),(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103) u117 117),(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103) u117 117)⟩,⟨(R u79 Z2427 79),(R Z7299 u104 104),(R u79 Z2427 79),(R u79 Z2427 79)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u116 Z2581 116),Z7389,(R u1 Z41 1)⟩,⟨(R u74 Z704 74),Z3204,(R Z7697 u104 104),(R u74 Z704 74)⟩,⟨(R Z1521 u29 29),Z3854,(R Z1521 u29 29),(R Z1521 u29 29)⟩,⟨(R u108 (R u74 Z2147 74) 108),Z6830,(R u108 (R u74 Z2147 74) 108),(R u108 (R u74 Z2147 74) 108)⟩⟩,⟨⟨(R (R (R Z298 u66 66) u69 69) u86 86),(R (R Z2779 u38 38) u56 56),Z7448,(R (R (R Z298 u66 66) u69 69) u86 86)⟩,⟨(R (R u79 Z773 79) u95 95),Z3378,(R Z7743 u104 104),(R (R u79 Z773 79) u95 95)⟩,⟨(R (R Z1735 u33 33) u38 38),Z5736,(R (R Z1735 u33 33) u38 38),(R (R Z1735 u33 33) u38 38)⟩,⟨(R u108 Z2254 108),Z6923,(R u108 Z2254 108),(R u108 Z2254 108)⟩⟩,⟨⟨(R u91 (R u79 Z557 79) 91),(R u121 Z2933 121),(R (R Z7514 u82 82) u104 104),(R u91 (R u79 Z557 79) 91)⟩,⟨Z989,Z3598,(R Z7795 u128 128),Z989⟩,⟨Z1825,Z6580,Z1825,Z1825⟩,⟨(R (R Z2350 u38 38) u45 45),Z7003,(R (R Z2350 u38 38) u45 45),(R (R Z2350 u38 38) u45 45)⟩⟩,⟨⟨(R (R (R (R Z642 u5 5) u15 15) u29 29) u45 45),(R u116 (R u108 Z3098 108) 116),Z7643,(R (R (R (R Z642 u5 5) u15 15) u29 29) u45 45)⟩,⟨Z1201,Z3708,Z1201,Z1201⟩,⟨(R u101 Z1939 101),(R Z6778 u128 128),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2439,(R (R Z7312 u82 82) u104 104),Z2439,Z2439⟩⟩⟩,⟨⟨⟨Z141,(R u119 (R u116 Z2626 116) 119),(R (R Z7403 u82 82) u104 104),Z141⟩,⟨(R u74 Z714 74),(R (R Z3260 u95 95) u128 128),(R Z7704 u128 128),(R u74 Z714 74)⟩,⟨(R u93 Z1533 93),Z3881,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u108 (R u74 Z2156 74) 108),Z6843,(R u108 (R u74 Z2156 74) 108),(R u108 (R u74 Z2156 74) 108)⟩⟩,⟨⟨(R u72 (R u71 Z384 71) 72),(R (R Z2803 u86 86) u117 117),Z7456,(R u72 (R u71 Z384 71) 72)⟩,⟨(R (R Z799 u8 8) u15 15),Z3433,(R Z7758 u128 128),(R (R Z799 u8 8) u15 15)⟩,⟨(R (R Z1761 u66 66) u97 97),Z6068,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u108 Z2273 108),(R Z6950 u82 82),(R u108 Z2273 108),(R u108 Z2273 108)⟩⟩,⟨⟨(R u74 Z592 74),(R u57 Z2954 57),(R (R Z7531 u82 82) u104 104),(R u74 Z592 74)⟩,⟨(R u116 Z1035 116),Z3632,(R Z7809 u104 104),(R u116 Z1035 116)⟩,⟨(R u116 (R u108 Z1852 108) 116),Z6722,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨Z2376,(R Z7010 u104 104),Z2376,Z2376⟩⟩,⟨⟨Z674,(R u121 Z3143 121),Z7655,Z674⟩,⟨(R u74 Z1345 74),Z3746,(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u39 (R u37 Z1960 37) 39),Z6787,(R u39 (R u37 Z1960 37) 39),(R u39 (R u37 Z1960 37) 39)⟩,⟨Z2451,(R Z7345 u104 104),Z2451,Z2451⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),(R u116 Z2688 116),(R (R Z7410 u82 82) u128 128),(R Z166 u8 8)⟩,⟨Z721,Z3353,(R (R Z7711 u104 104) u128 128),Z721⟩,⟨Z1621,(R Z5095 u86 86),Z1621,Z1621⟩,⟨(R u74 Z2161 74),Z6853,(R u74 Z2161 74),(R u74 Z2161 74)⟩⟩,⟨⟨(R u1 Z417 1),(R u119 (R (R (R Z2856 u87 87) u103 103) u117 117) 119),(R Z7463 u104 104),(R u1 Z417 1)⟩,⟨(R u79 (R u72 Z805 72) 79),Z3471,(R Z7771 u104 104),(R u79 (R u72 Z805 72) 79)⟩,⟨(R Z1789 u33 33),(R Z6320 u104 104),(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u101 Z2307 101),(R Z6974 u104 104),(R u101 Z2307 101),(R u101 Z2307 101)⟩⟩,⟨⟨(R u74 Z603 74),(R u121 Z2982 121),(R (R Z7538 u82 82) u128 128),(R u74 Z603 74)⟩,⟨Z1108,Z3639,Z1108,Z1108⟩,⟨(R u108 Z1859 108),Z6767,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2380,(R Z7293 u82 82),Z2380,Z2380⟩⟩,⟨⟨Z681,Z3172,(R Z7662 u104 104),Z681⟩,⟨(R (R u91 (R (R Z1393 u83 83) u89 89) 91) u95 95),Z3784,(R (R u91 (R (R Z1393 u83 83) u89 89) 91) u95 95),(R (R u91 (R (R Z1393 u83 83) u89 89) 91) u95 95)⟩,⟨(R u57 Z2067 57),(R Z6797 u82 82),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u108 Z2468 108),Z7364,(R u108 Z2468 108),(R u108 Z2468 108)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p12847 ok12847)
