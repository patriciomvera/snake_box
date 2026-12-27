import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1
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
private def s29295 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309929) (lf 57349) (lf 57349)) (node (lf 130304007577765) (lf 1026943869671735392) (lf 130304007577765) (lf 130304007577765)) (node (lf 16040714439) (lf 7305550241306580729868) (lf 16040714439) (lf 16040714439)) (node (lf 9372026984762365821102) (lf 990882084149657636) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1155211) (lf 1135014318682636312) (lf 1155211) (lf 1155211)) (node (lf 33538661720085) (lf 8265006128515753967656) (lf 33538661720085) (lf 33538661720085)) (node (lf 16711950549) (lf 8117459182130410602508) (lf 16711950549) (lf 16711950549)) (node (lf 2056315) (lf 8191345257408394657840) (lf 2056315) (lf 2056315))) (node (node (lf 102815008776339) (lf 1008900883859898412) (lf 102815008776339) (lf 102815008776339)) (node (lf 68723570860085) (lf 1080987067951611956) (lf 68723570860085) (lf 68723570860085)) (node (lf 8265145767599913156766) (lf 8117459183229922230286) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 9408965512754617893054)) (node (node (lf 55528357437477) (lf 954868683447631936) (lf 55528357437477) (lf 55528357437477)) (node (lf 11953940565910645915652) (lf 12013633548) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 6913040457) (lf 8117306067439661121562) (lf 6913040457) (lf 6913040457)) (lf 3227941))) (node (node (node (lf 1335435) (lf 3375481) (lf 1335435) (lf 1335435)) (node (lf 131404458762415) (lf 1117018061242564708) (lf 131404458762415) (lf 131404458762415)) (node (lf 14430134419) (lf 6051225687487578062860) (lf 14430134419) (lf 14430134419)) (node (lf 111830139851395718072385586) (lf 13153894460) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1450127) (lf 963877533244899358) (lf 1450127) (lf 1450127)) (node (lf 1515699) (lf 9150620980841263448104) (lf 1515699) (lf 1515699)) (node (lf 6376104027) (lf 6051198666989325418510) (lf 6376104027) (lf 6376104027)) (node (lf 9372081034554964132026) (lf 891820483728162884) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 172045) (lf 1035923581135798318) (lf 172045) (lf 172045)) (node (lf 8523358271) (lf 9150593972437638709312) (lf 8523358271) (lf 8523358271)) (node (lf 15101321437) (lf 8117261028144852451348) (lf 15101321437) (lf 15101321437)) (lf 141304359002337)) (node (node (lf 125906229469349) (lf 1144019867797536832) (lf 125906229469349) (lf 125906229469349)) (node (lf 8486466154191170060422) (lf 98416223453204) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13355992209000642732130) (lf 7305703371390492999706) (lf 13355992209000642732130) (lf 13355992209000642732130)) (lf 3359031))) (node (node (node (lf 10000375941) (lf 3441023) (lf 10000375941) (lf 10000375941)) (node (lf 1369129474381430824) (lf 138554572824700) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 121510330785941) (lf 8117306059743079727116) (lf 121510330785941) (lf 121510330785941)) (node (lf 8389566565) (lf 120959567364166) (lf 8389566565) (lf 8389566565))) (node (node (lf 117110136283283) (lf 878297596123529256) (lf 117110136283283) (lf 117110136283283)) (node (lf 4362543157) (lf 9371810775139363586092) (lf 4362543157) (lf 4362543157)) (node (lf 1810525) (lf 90169483231246) (lf 1810525) (lf 1810525)) (node (lf 141304224768221) (lf 1071965570347958342) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 52228882915343) (lf 1008913530995081268) (lf 52228882915343) (lf 52228882915343)) (node (lf 17114325151) (lf 9371954905720602493000) (lf 17114325151) (lf 17114325151)) (node (lf 7315693605) (lf 122055723565076) (lf 7315693605) (lf 7315693605)) (lf 141303956119745)) (node (node (lf 11745435815) (lf 1144024264971190283) (lf 11745435815) (lf 11745435815)) (node (lf 1679555) (lf 16577511494) (lf 1679555) (lf 1679555)) (node (lf 139104396091621) (lf 1062934181703188506) (lf 139104396091621) (lf 139104396091621)) (lf 3227973))) (node (node (node (lf 10134610055) (lf 878307490654584856) (lf 10134610055) (lf 10134610055)) (node (lf 12953460905) (lf 1080973871932833816) (lf 12953460905) (lf 12953460905)) (node (lf 14430134471) (lf 8117360102938608271372) (lf 14430134471) (lf 14430134471)) (node (lf 991351) (lf 130857722298476) (lf 991351) (lf 991351))) (node (node (lf 10671546515) (lf 1035920282600914984) (lf 10671546515) (lf 10671546515)) (node (lf 16711688377) (lf 1080969475362652206) (lf 16711688377) (lf 16711688377)) (node (lf 1826911) (lf 7231916388498450808846) (lf 1826911) (lf 1826911)) (node (lf 115457138711704186634747998) (lf 8781713150650979549278) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 794655) (lf 1008908580441292858) (lf 794655) (lf 794655)) (node (lf 140750441922744) (lf 1144046261780856928) (lf 140750441922744) (lf 140750441922744)) (node (lf 9003074083391570215076) (lf 8117450179329202356244) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3178765)) (node (node (lf 101716705222821) (lf 1144030862913814612) (lf 101716705222821) (lf 101716705222821)) (node (lf 13758931085) (lf 990899682174271556) (lf 13758931085) (lf 13758931085)) (node (lf 1957999) (lf 8781442902787499622436) (lf 1957999) (lf 1957999)) (lf 3539285)))) (node (node (node (node (lf 548871) (lf 3244397) (lf 548871) (lf 548871)) (node (lf 129754184655012) (lf 131956428857440) (lf 129754184655012) (lf 129754184655012)) (node (lf 16040714383) (lf 8781289767206029213708) (lf 16040714383) (lf 16040714383)) (node (lf 132507192107185) (lf 9445723847825856102436) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1206988890263601156) (lf 878294296917508126) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 93091568007182266614972436) (lf 8412616109902717845544) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 16711852185) (lf 9445624755439914237964) (lf 16711852185) (lf 16711852185)) (node (lf 8389615675) (lf 891820483057057852) (lf 8389615675) (lf 8389615675))) (node (node (lf 981886983751221386) (lf 1035935128222482476) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 35738221977645) (lf 9298023806540972556346) (lf 35738221977645) (lf 35738221977645)) (node (lf 9371950412022486253726) (lf 9445624756539425865742) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 70927023841345)) (node (node (lf 88255274414894044227608610) (lf 1008911878976176192) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 8412670170696942895236) (lf 1112497969007476748) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6912811049) (lf 9445471640749164757018) (lf 6912811049) (lf 6912811049)) (lf 3408175))) (node (node (node (lf 1597603) (lf 3506553) (lf 1597603) (lf 1597603)) (node (lf 855780697969049742) (lf 1144039659006836836) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 46734814781461) (lf 7231817308207136849932) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007251) (lf 14898937916) (lf 2007251) (lf 2007251))) (node (node (lf 10403094675) (lf 1035914785042776094) (lf 10403094675) (lf 10403094675)) (node (lf 2023609) (lf 6862999537914772619308) (lf 2023609) (lf 2023609)) (node (lf 6107586587) (lf 7231790287708884205582) (lf 6107586587) (lf 6107586587)) (node (lf 70926889492573) (lf 8781541999571487998020) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 761869) (lf 1116988374428614702) (lf 761869) (lf 761869)) (node (lf 4228243487) (lf 9298185939426093072448) (lf 4228243487) (lf 4228243487)) (node (lf 140752589668572) (lf 7231862348601457147924) (lf 140752589668572) (lf 140752589668572)) (lf 141304358969537)) (node (node (lf 125906229436549) (lf 1008916277022687304) (lf 125906229436549) (lf 125906229436549)) (node (lf 4899528773) (lf 16577151002) (lf 4899528773) (lf 4899528773)) (node (lf 16040943843) (lf 8781442897289941483546) (lf 16040943843) (lf 16040943843)) (lf 3522871))) (node (node (node (lf 13221666949) (lf 3309953) (lf 13221666949) (lf 13221666949)) (node (lf 106114751783081) (lf 1135043458626453624) (lf 106114751783081) (lf 106114751783081)) (node (lf 16443416773) (lf 96766418878476) (lf 16443416773) (lf 16443416773)) (node (lf 7852433461) (lf 140750776959046) (lf 7852433461) (lf 7852433461))) (node (node (lf 954846693886673028) (lf 864783496760524840) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 4362543145) (lf 9371846803936382615596) (lf 4362543145) (lf 4362543145)) (node (lf 8389402717) (lf 8117306060842591354894) (lf 8389402717) (lf 8389402717)) (node (lf 141304224653533) (lf 9445723866517553774662) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 122606218076303) (lf 1035935128759353396) (lf 122606218076303) (lf 122606218076303)) (node (lf 8657575999) (lf 9371972920119112007752) (lf 8657575999) (lf 8657575999)) (node (lf 107598678076771388835266596) (lf 7305703368091958116372) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 9482770506747171569856)) (node (node (lf 15503515811) (lf 1008922874092453972) (lf 15503515811) (lf 15503515811)) (node (lf 1695939) (lf 14899634270) (lf 1695939) (lf 1695939)) (node (lf 139104396091565) (lf 96768029491236) (lf 139104396091565) (lf 139104396091565)) (lf 3162439))) (node (node (node (lf 13356032135) (lf 963877532842246168) (lf 13356032135) (lf 13356032135)) (node (lf 8855301943827497320616) (lf 7379562407478526738462) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 9076798001593970114710) (lf 882782497342455820) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2040055) (lf 882802289357127728) (lf 2040055) (lf 2040055))) (node (node (lf 14429642887) (lf 1116985075893731368) (lf 14429642887) (lf 14429642887)) (node (lf 94905178124558541550665754) (lf 7379535397975390371892) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 69825364451415) (lf 8707655914397899292686) (lf 69825364451415) (lf 69825364451415)) (lf 141304358985967)) (node (node (lf 532505) (lf 1035930178205564986) (lf 532505) (lf 532505)) (node (lf 1597507) (lf 1080990369707769956) (lf 1597507) (lf 1597507)) (node (lf 6913024039) (lf 8117459186528457113620) (lf 6913024039) (lf 6913024039)) (lf 3293453)) (node (node (lf 1417261) (lf 1026938372113596502) (lf 1417261) (lf 1417261)) (node (lf 1695823) (lf 135802974240838) (lf 1695823) (lf 1695823)) (node (lf 13503516619794991923246) (lf 990882084149493796) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3473751)))) (node (node (node (node (lf 1204357) (lf 3285391) (lf 1204357) (lf 1204357)) (node (lf 1433647) (lf 1135030260728823904) (lf 1433647) (lf 1433647)) (node (lf 184724396580942) (lf 81373255860236) (lf 184724396580942) (lf 184724396580942)) (node (lf 132507124990128) (lf 107763951239216) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 9961593097067773902854) (lf 878304192522305566) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1098979476296319140) (lf 9371846801737359360040) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 16711753881) (lf 8191345237617185357836) (lf 16711753881) (lf 16711753881)) (node (lf 16980599019) (lf 1153029265336860732) (lf 16980599019) (lf 16980599019))) (node (node (lf 499739) (lf 1116999921515298860) (lf 499739) (lf 499739)) (node (lf 68723839311917) (lf 9298167921729048674362) (lf 68723839311917) (lf 68723839311917)) (node (lf 6510338141) (lf 8707863079980758712334) (lf 6510338141) (lf 6510338141)) (lf 70926889590881)) (node (node (lf 99517145063587) (lf 1035933476740448320) (lf 99517145063587) (lf 99517145063587)) (node (lf 98531217821735768226848834) (lf 12013649934) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 8120770601) (lf 108861986488346) (lf 8120770601) (lf 8120770601)) (lf 3211569))) (node (node (node (lf 4630618117) (lf 3375485) (lf 4630618117) (lf 4630618117)) (node (lf 8781505959783715618958) (lf 1117019164512288870) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12544200348022960848916) (lf 8191048000041778364428) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 2056403) (lf 108864805060676) (lf 2056403) (lf 2056403))) (node (node (lf 14161240211) (lf 1116999920575774750) (lf 14161240211) (lf 14161240211)) (node (lf 1564839) (lf 7084387488397454164012) (lf 1564839) (lf 1564839)) (node (lf 16846135515) (lf 8781316789903305113614) (lf 16846135515) (lf 16846135515)) (node (lf 68726792364093) (lf 8191345268403510935620) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 6241624085) (lf 878304193998700596) (lf 6241624085) (lf 6241624085)) (node (lf 12953575599) (lf 9298276011418640646208) (lf 12953575599) (lf 12953575599)) (node (lf 15772459235) (lf 8707601874500905631764) (lf 15772459235) (lf 15772459235)) (lf 141304224751857)) (node (node (lf 8412526037914533249156) (lf 1035937874786959432) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13490512069) (lf 135800692375588) (lf 13490512069) (lf 13490512069)) (node (lf 68726792429613) (lf 999883785980313626) (lf 68726792429613) (lf 68726792429613)) (lf 3350935))) (node (node (node (lf 2617368583) (lf 878294296514854936) (lf 2617368583) (lf 2617368583)) (node (lf 132504104607919) (lf 1144052856904466556) (lf 132504104607919) (lf 132504104607919)) (node (lf 121510330671253) (lf 9395896332) (lf 121510330671253) (lf 121510330671253)) (node (lf 16712114357) (lf 15972810832) (lf 16712114357) (lf 16712114357))) (node (node (lf 954862087250813060) (lf 954855489308098600) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 8120639529) (lf 9298167914032467279916) (lf 8120639529) (lf 8120639529)) (node (lf 139103322218709) (lf 9529950222) (lf 139103322218709) (lf 139103322218709)) (node (lf 1153060609606975708) (lf 999920069864292432) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 855771350710796430) (lf 1116999922052169780) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4362543153) (lf 1117024662405972040) (lf 4362543153) (lf 4362543153)) (node (lf 134706081079493) (lf 8707655917696434176020) (lf 134706081079493) (lf 134706081079493)) (lf 3162371)) (node (node (lf 8486285992611741450374) (lf 1035944471856726100) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1794243) (lf 107764152565820) (lf 1794243) (lf 1794243)) (node (lf 130307497500845) (lf 11006509092) (lf 130307497500845) (lf 130307497500845)) (lf 3178833))) (node (node (node (lf 1253509) (lf 1026927927625547800) (lf 1253509) (lf 1253509)) (node (lf 417827) (lf 1080973872335487006) (lf 417827) (lf 417827)) (node (lf 14430150809) (lf 7305793435686459179020) (lf 14430150809) (lf 14430150809)) (node (lf 2039929) (lf 8781532981377116962864) (lf 2039929) (lf 2039929))) (node (node (lf 10268893333) (lf 1144006673658003496) (lf 10268893333) (lf 10268893333)) (node (lf 137451504287898) (lf 7822284277342989189172) (lf 137451504287898) (lf 137451504287898)) (node (lf 105784551419033653416149022) (lf 990869989521588238) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 141304358887615)) (node (node (lf 1297089473536049176) (lf 1116994971498381370) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 1630403) (lf 1135043461646352504) (lf 1630403) (lf 1630403)) (node (lf 131407143526567) (lf 8191345242015231868948) (lf 131407143526567) (lf 131407143526567)) (lf 3244303)) (node (node (lf 33538393350157) (lf 131955757768790) (lf 33538393350157) (lf 33538393350157)) (node (lf 5436465167) (lf 129754385449040) (lf 5436465167) (lf 5436465167)) (node (lf 140203907735783) (lf 882795692287361060) (lf 140203907735783) (lf 140203907735783)) (lf 3277149)))) (node (node (node (node (lf 1204359) (lf 3391859) (lf 1204359) (lf 1204359)) (node (lf 11142328850567662002214) (lf 1035953267949748324) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 14430150867) (lf 8117234002149041668108) (lf 14430150867) (lf 14430150867)) (node (lf 1007733) (lf 122057602613296) (lf 1007733) (lf 1007733))) (node (node (lf 13892837519) (lf 900827138461597726) (lf 13892837519) (lf 13892837519)) (node (lf 516153) (lf 8486529186987256873000) (lf 516153) (lf 516153)) (node (lf 1117010369560772760) (lf 8781650055176219508748) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 17114816731) (lf 1071965570347876412) (lf 17114816731) (lf 17114816731))) (node (node (lf 6241345557) (lf 878307492130979886) (lf 6241345557) (lf 6241345557)) (node (lf 8389107765) (lf 1080980471687053376) (lf 8389107765) (lf 8389107765)) (node (lf 70925010313297) (lf 693635710502256660) (lf 70925010313297) (lf 70925010313297)) (lf 14167680482238421270592)) (node (node (lf 125906229436579) (lf 1116998270033264704) (lf 125906229436579) (lf 125906229436579)) (node (lf 127007083520135) (lf 12013699092) (lf 127007083520135) (lf 127007083520135)) (node (lf 1621361843262521384) (lf 129752707727386) (lf 1621361843262521384) (lf 1621361843262521384)) (lf 3375413))) (node (node (node (lf 1155205) (lf 3539325) (lf 1155205) (lf 1155205)) (node (lf 35737416622121) (lf 1144040762276560998) (lf 35737416622121) (lf 35737416622121)) (node (lf 14832804051) (lf 6493992581253686394892) (lf 14832804051) (lf 14832804051)) (node (lf 2007157) (lf 129755526299716) (lf 2007157) (lf 2007157))) (node (node (lf 5704458261) (lf 1144021518340046878) (lf 5704458261) (lf 5704458261)) (node (lf 2023591) (lf 8265006130714777223212) (lf 2023591) (lf 2023591)) (node (lf 14967070875) (lf 693632411967373326) (lf 14967070875) (lf 14967070875)) (node (lf 114852675792889672121417788) (lf 8781650085962545086532) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 6375596059) (lf 900827139937992756) (lf 6375596059) (lf 6375596059)) (node (lf 12819325087) (lf 9371909869724328706120) (lf 12819325087) (lf 12819325087)) (node (lf 8634112179769926238370) (lf 107762072190996) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 141304224686273)) (node (node (lf 3154452519) (lf 1117002668079775816) (lf 3154452519) (lf 3154452519)) (node (lf 876623) (lf 1466428) (lf 876623) (lf 876623)) (node (lf 13429788191944845590572) (lf 8117450182627737239578) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3522881))) (node (node (node (lf 1171591) (lf 810731505138958360) (lf 1171591) (lf 1171591)) (node (lf 132503030833321) (lf 9150395792063801491480) (lf 132503030833321) (lf 132503030833321)) (node (lf 12618104422856248672278) (lf 130851279847436) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16443547861) (lf 130856648556636) (lf 16443547861) (lf 16443547861))) (node (node (lf 5838725143) (lf 1008898684836642856) (lf 5838725143) (lf 5838725143)) (node (lf 12416622745) (lf 1080990365949673516) (lf 12416622745) (lf 12416622745)) (node (lf 1135030266232520916) (lf 120955809267726) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 2089087) (lf 8707863122861712195676) (lf 2089087) (lf 2089087))) (node (node (lf 999903581552427150) (lf 1144021519816441908) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 141300197744817) (lf 1080987070233313366) (lf 141300197744817) (lf 141300197744817)) (node (lf 1099008066820260036) (lf 990873288056471572) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3449251)) (node (node (lf 3825606697) (lf 1117009265149542484) (lf 3825606697) (lf 3825606697)) (node (lf 1925259) (lf 1112497972765573188) (lf 1925259) (lf 1925259)) (node (lf 8855504637150434525356) (lf 130852890460196) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3342673))) (node (node (node (lf 900812294652477572) (lf 131954482806808) (lf 900812294652477572) (lf 900812294652477572)) (node (lf 1466531) (lf 7084324435803647606824) (lf 1466531) (lf 1466531)) (node (lf 16711868617) (lf 8707745985290935238668) (lf 16711868617) (lf 16711868617)) (node (lf 17249018101) (lf 8707755012281399296048) (lf 17249018101) (lf 17249018101))) (node (node (lf 1253525) (lf 878304193461829676) (lf 1253525) (lf 1253525)) (node (lf 4362575931) (lf 9371810779537410097204) (lf 4362575931) (lf 4362575931)) (node (lf 123710025097375) (lf 8117450176030667472910) (lf 123710025097375) (lf 123710025097375)) (lf 9445881521099734106334)) (node (node (lf 15235063971) (lf 1144016569262653498) (lf 15235063971) (lf 15235063971)) (node (lf 55531042054213) (lf 639588120886624268) (lf 55531042054213) (lf 55531042054213)) (node (lf 1108012517094375590) (lf 738675005310926874) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3490073)) (node (node (lf 59927477723173) (lf 1135024763170685014) (lf 59927477723173) (lf 59927477723173)) (node (lf 7449862223) (lf 78074720927756) (lf 7449862223) (lf 7449862223)) (node (lf 140203773452463) (lf 8781532974780047196196) (lf 140203773452463) (lf 140203773452463)) (lf 3318163))))) (node (node (node (node (node (lf 90117) (lf 3391851) (lf 90117) (lf 90117)) (node (lf 130304007577741) (lf 1026943873429831776) (lf 130304007577741) (lf 130304007577741)) (node (lf 13893165199) (lf 8117206980551277395980) (lf 13893165199) (lf 13893165199)) (node (lf 9372026984762097385646) (lf 8191345250811324891172) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1171595) (lf 1143997877564981272) (lf 1171595) (lf 1171595)) (node (lf 93089501971846011145191444) (lf 1080969474959999016) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 15101239449) (lf 8191246158425383026700) (lf 15101239449) (lf 15101239449)) (node (lf 8523849851) (lf 8707854091473201627184) (lf 8523849851) (lf 8523849851))) (node (node (lf 837756402512576650) (lf 1026915282369413164) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 4094124077) (lf 9298167918430513791028) (lf 4094124077) (lf 4094124077)) (node (lf 9371954918371161194654) (lf 8191246159524894654478) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 2105473)) (node (node (lf 55528894308389) (lf 954870336271843392) (lf 55528894308389) (lf 55528894308389)) (node (lf 125908377215173) (lf 16577036300) (lf 125908377215173) (lf 125908377215173)) (node (lf 6913040425) (lf 8191093043734633545754) (lf 6913040425) (lf 6913040425)) (lf 3309861))) (node (node (node (lf 1597579) (lf 3408249) (lf 1597579) (lf 1597579)) (node (lf 131403519221903) (lf 1117018065000661092) (lf 131403519221903) (lf 131403519221903)) (node (lf 14698569875) (lf 84671790792716) (lf 14698569875) (lf 14698569875)) (node (lf 2023669) (lf 13288128572) (lf 2023669) (lf 2023669))) (node (node (lf 1450125) (lf 1008893187278503966) (lf 1450125) (lf 1450125)) (node (lf 1564857) (lf 1117024660258488360) (lf 1564857) (lf 1564857)) (node (lf 6241869907) (lf 81373390077966) (lf 6241869907) (lf 6241869907)) (node (lf 2072701) (lf 8117459212916736180292) (lf 2072701) (lf 2072701))) (node (node (lf 499733) (lf 1035935128356700206) (lf 499733) (lf 499733)) (node (lf 4228341807) (lf 9298167925027583557696) (lf 4228341807) (lf 4228341807)) (node (lf 141302345490653) (lf 8191048004439824875540) (lf 141302345490653) (lf 141302345490653)) (lf 141304359002305)) (node (node (lf 125905424130181) (lf 1144021520621748288) (lf 125905424130181) (lf 125905424130181)) (node (lf 8486466157489704943750) (lf 990873288056397844) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040960235) (lf 8117360110635189665818) (lf 16040960235) (lf 16040960235)) (lf 3408183))) (node (node (node (lf 11074117765) (lf 3473791) (lf 11074117765) (lf 11074117765)) (node (lf 1369129474381414440) (lf 139654083993726) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 14832804037) (lf 8191093036038052151308) (lf 14832804037) (lf 14832804037)) (node (lf 8389566549) (lf 122059079008326) (lf 8389566549) (lf 8389566549))) (node (node (lf 99516071190661) (lf 810740301231980584) (lf 99516071190661) (lf 99516071190661)) (node (lf 3825639465) (lf 8412616112101741101100) (lf 3825639465) (lf 3825639465)) (node (lf 68725718605909) (lf 6493992582353198022670) (lf 68725718605909) (lf 68725718605909)) (node (lf 139105067180253) (lf 1153030364848586822) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 87421577519247) (lf 1026919680415924276) (lf 87421577519247) (lf 87421577519247)) (node (lf 1581121) (lf 8486529204579442917448) (lf 1581121) (lf 1581121)) (node (lf 7852564549) (lf 129752305074196) (lf 7852564549) (lf 7852564549)) (lf 141303419248833)) (node (node (lf 11342766215) (lf 1144024265844047944) (lf 11342766215) (lf 11342766215)) (node (lf 1794253) (lf 1466448) (lf 1794253) (lf 1794253)) (node (lf 132507057823949) (lf 1071941381092147226) (lf 132507057823949) (lf 132507057823949)) (lf 3260741))) (node (node (node (lf 11208351879) (lf 900827138058944536) (lf 11208351879) (lf 11208351879)) (node (lf 132504104607913) (lf 9371846792941266337816) (lf 132504104607913) (lf 132504104607913)) (node (lf 14967038151) (lf 8191147079233580695564) (lf 14967038151) (lf 14967038151)) (node (lf 1040503) (lf 140753327095916) (lf 1040503) (lf 1040503))) (node (node (lf 14429642899) (lf 1035935127954047016) (lf 14429642899) (lf 14429642899)) (node (lf 16711622825) (lf 9371846805035894243374) (lf 16711622825) (lf 16711622825)) (node (lf 69825498701911) (lf 7305703364793423233038) (lf 69825498701911) (lf 69825498701911)) (lf 115457138711704186634747966)) (node (node (lf 4362330137) (lf 1008913531397734458) (lf 4362330137) (lf 4362330137)) (node (lf 140750441922736) (lf 9298276029010826690656) (lf 140750441922736) (lf 140750441922736)) (node (lf 1099008066820014244) (lf 8191237155624174780436) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3195149)) (node (node (lf 11879653541) (lf 1144030866671910996) (lf 11879653541) (lf 11879653541)) (node (lf 15906611405) (lf 1112511166905303108) (lf 15906611405) (lf 15906611405)) (node (lf 69826438324271) (lf 882795691481989156) (lf 69826438324271) (lf 69826438324271)) (lf 3359063)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309933) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1062946280693858444) (lf 131956429316192) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1513262256791076936) (lf 9445372553860781031436) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 141303419363505) (lf 8707863092075386617892) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 13758734477) (lf 810734803673841694) (lf 13758734477) (lf 13758734477)) (node (lf 101716973625493) (lf 8486403086197690269736) (lf 101716973625493) (lf 101716973625493)) (node (lf 16711950537) (lf 990868890010124300) (lf 16711950537) (lf 16711950537)) (node (lf 8523833435) (lf 990899676335603772) (lf 8523833435) (lf 8523833435))) (node (node (lf 8043618172539877081226) (lf 131952939196460) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 4362575925) (lf 9298059835337991585850) (lf 4362575925) (lf 4362575925)) (node (lf 1843297) (lf 8191345238716696985614) (lf 1843297) (lf 1843297)) (lf 70927023808609)) (node (node (lf 88255274378863047984037892) (lf 1008913531800387648) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8412670172895966150788) (lf 98415686582284) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8121000009) (lf 96767358402586) (lf 8121000009) (lf 8121000009)) (lf 3440943))) (node (node (node (lf 7158066364012550996100) (lf 3539321) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1071961176731410598) (lf 1144039662764933220) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 51132995510293) (lf 7305604284502109274124) (lf 51132995510293) (lf 51132995510293)) (node (lf 2007219) (lf 15838576700) (lf 2007219) (lf 2007219))) (node (node (lf 14161191059) (lf 1035935127282958366) (lf 14161191059) (lf 14161191059)) (node (lf 1564851) (lf 7084360466799689891884) (lf 1564851) (lf 1564851)) (node (lf 8255135771) (lf 8117234003248553295886) (lf 8255135771) (lf 8255135771)) (node (lf 70926889492541) (lf 9445624786226239815748) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 761917) (lf 1116999921649516590) (lf 761917) (lf 761917)) (node (lf 8523341871) (lf 1117024661869101120) (lf 8523341871) (lf 8523341871)) (node (lf 6913040483) (lf 7305649324896429572116) (lf 6913040483) (lf 6913040483)) (lf 141304358904033)) (node (node (lf 6641602578041397330052) (lf 1008916280780783688) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5436416071) (lf 1112497969947000858) (lf 5436416071) (lf 5436416071)) (node (lf 16846282987) (lf 882790193923850266) (lf 16846282987) (lf 16846282987)) (lf 3359035))) (node (node (node (lf 13221798021) (lf 136352529055755) (lf 13221798021) (lf 13221798021)) (node (lf 11879702697) (lf 1144050654123114616) (lf 11879702697) (lf 11879702697)) (node (lf 14295802005) (lf 9395732492) (lf 14295802005) (lf 14295802005)) (node (lf 16980582645) (lf 14764703824) (lf 16980582645) (lf 16980582645))) (node (node (lf 954862087250813074) (lf 878307491728326696) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 4362543129) (lf 1080980470344876076) (lf 4362543129) (lf 4362543129)) (node (lf 8389369941) (lf 8191093037137563779086) (lf 8389369941) (lf 8389369941)) (node (lf 139104664527069) (lf 8707863110767084290118) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 122608365592731) (lf 131953476067380) (lf 122608365592731) (lf 122608365592731)) (node (lf 4362575921) (lf 1080990367828721736) (lf 4362575921) (lf 4362575921)) (node (lf 130307497681093) (lf 792714903646765076) (lf 130307497681093) (lf 130307497681093)) (lf 9482770506746634698944)) (node (node (lf 11745419399) (lf 1008922877850550356) (lf 11745419399) (lf 11745419399)) (node (lf 1794255) (lf 16577839214) (lf 1794255) (lf 1794255)) (node (lf 132507057627309) (lf 11006345252) (lf 132507057627309) (lf 132507057627309)) (lf 3227975))) (node (node (node (lf 1253511) (lf 1008889888743620632) (lf 1253511) (lf 1253511)) (node (lf 1466419) (lf 7822284265248361283614) (lf 1466419) (lf 1466419)) (node (lf 15101255893) (lf 891789696731414540) (lf 15101255893) (lf 15101255893)) (node (lf 2089207) (lf 8117450194722365145136) (lf 2089207) (lf 2089207))) (node (node (lf 7895918115861830975622) (lf 1116999921246863400) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 104466155454618) (lf 8264979113515059462196) (lf 104466155454618) (lf 104466155454618)) (node (lf 69825364451359) (lf 8781442890692871716878) (lf 69825364451359) (lf 69825364451359)) (lf 141304358985951)) (node (node (lf 794649) (lf 1035935129162006586) (lf 794649) (lf 794649)) (node (lf 565315) (lf 9150621013826612281444) (lf 565315) (lf 565315)) (node (lf 7449927751) (lf 990873288056635412) (lf 7449927751) (lf 7449927751)) (lf 3326221)) (node (node (lf 33538393350181) (lf 1026938375871692886) (lf 33538393350181) (lf 33538393350181)) (node (lf 5436465223) (lf 1112510067527876678) (lf 5436465223) (lf 5436465223)) (node (lf 13503584176538449985582) (lf 1062939679261163556) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3490135)))) (node (node (node (node (lf 1335429) (lf 3309935) (lf 1335429) (lf 1335429)) (node (lf 61026184060943) (lf 1135030264486920288) (lf 61026184060943) (lf 61026184060943)) (node (lf 184724396580936) (lf 666609714691473420) (lf 184724396580936) (lf 184724396580936)) (node (lf 1153054011731837104) (lf 108863462883376) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 9961593105863866925062) (lf 864777999202385950) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1098979476296319124) (lf 1080987067146305576) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1117015867253227720) (lf 8707854071681992327180) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 16980599003) (lf 990900775847247932) (lf 16980599003) (lf 16980599003))) (node (node (lf 761883) (lf 1135014320024813612) (lf 761883) (lf 761883)) (node (lf 8389140541) (lf 8412616123096857378880) (lf 8389140541) (lf 8389140541)) (node (lf 70925010329681) (lf 8781650056275731136526) (lf 70925010329681) (lf 70925010329681)) (lf 70926889590849)) (node (node (lf 125905424130211) (lf 1035935129564659776) (lf 125905424130211) (lf 125905424130211)) (node (lf 98530627489893313900199942) (lf 16577052686) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1621361843396968520) (lf 10335420442) (lf 1621361843396968520) (lf 1621361843396968520)) (lf 3260721))) (node (node (node (lf 2483200005) (lf 3391869) (lf 2483200005) (lf 2483200005)) (node (lf 1450033) (lf 1135033559263707238) (lf 1450033) (lf 1450033)) (node (lf 12544308438262509879316) (lf 8707556834106585333772) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2056371) (lf 13153992772) (lf 2056371) (lf 2056371))) (node (node (lf 7748434236364146507923) (lf 1134993976845107230) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564823) (lf 7379535393577343860780) (lf 1564823) (lf 1564823)) (node (lf 14832853147) (lf 9445399576558056931342) (lf 14832853147) (lf 14832853147)) (node (lf 114852675792889672658419804) (lf 8707854102468317904964) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 6241624077) (lf 864790093830291508) (lf 6241624077) (lf 6241624077)) (node (lf 12953575583) (lf 9372062987713613070400) (lf 12953575583) (lf 12953575583)) (node (lf 15772475619) (lf 8781388850795878055956) (lf 15772475619) (lf 15772475619)) (lf 141304224751841)) (node (node (lf 8412526040113556504708) (lf 1035937878545055816) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1646791) (lf 1112511164757819428) (lf 1646791) (lf 1646791)) (node (lf 1639378441399517284) (lf 1062934181703024666) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3375425))) (node (node (node (lf 4764852231) (lf 774702708119928856) (lf 4764852231) (lf 4764852231)) (node (lf 16174686383) (lf 8412490000317058220056) (lf 16174686383) (lf 16174686383)) (node (lf 134705007206549) (lf 120955675049996) (lf 134705007206549) (lf 134705007206549)) (node (lf 16980549861) (lf 17180917840) (lf 16980549861) (lf 16980549861))) (node (node (lf 1237015) (lf 954870334661230632) (lf 1237015) (lf 1237015)) (node (lf 8120639513) (lf 9371954890327439704108) (lf 8120639513) (lf 8120639513)) (node (lf 139103322218701) (lf 107761669537806) (lf 139103322218701) (lf 139103322218701)) (node (lf 1153060609606910172) (lf 1062970465587003472) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 999886538786652302) (lf 1135006071473012788) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 8657575993) (lf 1144046260170244168) (lf 8657575993) (lf 8657575993)) (node (lf 134706081079461) (lf 8781442893991406600212) (lf 134706081079461) (lf 134706081079461)) (lf 3252619)) (node (node (lf 1384489) (lf 1035944475614822484) (lf 1384489) (lf 1384489)) (node (lf 1925315) (lf 135802839924796) (lf 1925315) (lf 1925315)) (node (lf 139104127393965) (lf 120957285662756) (lf 139104127393965) (lf 139104127393965)) (lf 3211601))) (node (node (node (lf 1384601) (lf 1035911486507892760) (lf 1384601) (lf 1384601)) (node (lf 417811) (lf 9371846796239801221150) (lf 417811) (lf 417811)) (node (lf 15101255881) (lf 882782498147827724) (lf 15101255881) (lf 15101255881)) (node (lf 8658034805) (lf 891809488611885104) (lf 8658034805) (lf 8658034805))) (node (node (lf 10268893333) (lf 1144021519011135528) (lf 10268893333) (lf 10268893333)) (node (lf 1126004372998078618) (lf 8265006135112823734324) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 105785658228184424664121374) (lf 999877188910546958) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 141304358756543)) (node (node (lf 1335331) (lf 1116999922454822970) (lf 1335331) (lf 1335331)) (node (lf 1728707) (lf 1144050660901109880) (lf 1728707) (lf 1728707)) (node (lf 131407143297191) (lf 8707854076080038838292) (lf 131407143297191) (lf 131407143297191)) (lf 3326223)) (node (node (lf 59927477755949) (lf 131955758227542) (lf 59927477755949) (lf 59927477755949)) (node (lf 6375989319) (lf 5460875833932270125068) (lf 6375989319) (lf 6375989319)) (node (lf 132507192058031) (lf 8117450188125295378468) (lf 132507192058031) (lf 132507192058031)) (lf 3162463)))) (node (node (node (node (lf 1335431) (lf 3506547) (lf 1335431) (lf 1335431)) (node (lf 91277957943850287122137102) (lf 1035953271707844708) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14698586323) (lf 8191020978444014092300) (lf 14698586323) (lf 14698586323)) (node (lf 958547) (lf 129754184122416) (lf 958547) (lf 958547))) (node (node (lf 7600842271574514024582) (lf 954849991749959710) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 466967) (lf 1080989266169593896) (lf 466967) (lf 466967)) (node (lf 1117015867253129368) (lf 9445732841830971326476) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 17114816699) (lf 1153030364848504892) (lf 17114816699) (lf 17114816699))) (node (node (lf 4093861901) (lf 900827139535339566) (lf 4093861901) (lf 4093861901)) (node (lf 8389107757) (lf 8412724209487914467392) (lf 8389107757) (lf 8389107757)) (node (lf 6510321745) (lf 7231817312605183361044) (lf 6510321745) (lf 6510321745)) (lf 14167680481138641207360)) (node (node (lf 99517413531813) (lf 1116999922857476160) (lf 99517413531813) (lf 99517413531813)) (node (lf 8486466157489772093634) (lf 16577101844) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1925227) (lf 130852219371546) (lf 1925227) (lf 1925227)) (lf 3391797))) (node (node (node (lf 1220741) (lf 3359103) (lf 1220741) (lf 1220741)) (node (lf 35737416605737) (lf 136355549110392) (lf 35737416605737) (lf 35737416605737)) (node (lf 14295916741) (lf 738667308729532428) (lf 14295916741) (lf 14295916741)) (node (lf 8389599349) (lf 130855037943876) (lf 8389599349) (lf 8389599349))) (node (node (lf 46732801155093) (lf 774711504212951080) (lf 46732801155093) (lf 46732801155093)) (node (lf 2023575) (lf 8412580083304722071596) (lf 2023575) (lf 2023575)) (node (lf 14698569883) (lf 7231817309306648477710) (lf 14698569883) (lf 14698569883)) (node (lf 114852565098911132447113276) (lf 9445732872617296904260) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 2080563215) (lf 954862086377865268) (lf 2080563215) (lf 2080563215)) (node (lf 17114325179) (lf 1080987069293789256) (lf 17114325179) (lf 17114325179)) (node (lf 1876069) (lf 108861583835156) (lf 1876069) (lf 1876069)) (lf 141304224555201)) (node (node (lf 6912548903) (lf 1117002671837872200) (lf 6912548903) (lf 6912548903)) (node (lf 876635) (lf 2023484) (lf 876635) (lf 876635)) (node (lf 1639378441399468076) (lf 8191237158922709663770) (lf 1639378441399468076) (lf 1639378441399468076)) (lf 3547567))) (node (node (node (lf 1237127) (lf 878300893584719896) (lf 1237127) (lf 1237127)) (node (lf 12953460909) (lf 7822284261949826400280) (lf 12953460909) (lf 12953460909)) (node (lf 12618104419007622332438) (lf 140746884644876) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16443547829) (lf 140752253354076) (lf 16443547829) (lf 16443547829))) (node (node (lf 10268893331) (lf 1008913530189774888) (lf 10268893331) (lf 10268893331)) (node (lf 16711622837) (lf 9298276000423524368428) (lf 16711622837) (lf 16711622837)) (node (lf 1135030266232520908) (lf 122055320911886) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 70927023825007) (lf 8781650099156684619868) (lf 70927023825007) (lf 70927023825007))) (node (node (lf 8191210140077751713934) (lf 864793392365174842) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 141300197695665) (lf 1080990369439334496) (lf 141300197695665) (lf 141300197695665)) (node (lf 1099008066820260004) (lf 1071938082557100052) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3514795)) (node (node (lf 10920724719606218145828) (lf 1117009268907638868) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 8634058124478226382986) (lf 107764152664132) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 9298240007368015970476) (lf 140748495257636) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3375445))) (node (node (node (lf 106507) (lf 1116976279800709144) (lf 106507) (lf 106507)) (node (lf 1466515) (lf 8412490009113151242280) (lf 1466515) (lf 1466515)) (node (lf 14430052505) (lf 8781532961585907662860) (lf 14430052505) (lf 14430052505)) (node (lf 16712114361) (lf 990888681219424304) (lf 16712114361) (lf 16712114361))) (node (node (lf 12416393365) (lf 864785695783780396) (lf 12416393365) (lf 12416393365)) (node (lf 68723839311931) (lf 8412616116499787612212) (lf 68723839311931) (lf 68723839311931)) (node (lf 140202833862815) (lf 8191237152325639897102) (lf 140202833862815) (lf 140202833862815)) (lf 9445881521099734106302)) (node (node (lf 1017911383462019235) (lf 1144021520219095098) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 11953940565910847266882) (lf 1112467182681440268) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 1108016365720617126) (lf 7231862351899992031258) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3277089)) (node (node (lf 59926403915789) (lf 1135024766928781398) (lf 59926403915789) (lf 59926403915789)) (node (lf 6375989263) (lf 6493893502061884063756) (lf 6375989263) (lf 6375989263)) (node (lf 9372026984762366017742) (lf 891802891542118436) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3514795))))) (node (node (node (node (node (lf 286725) (lf 3178861) (lf 286725) (lf 286725)) (node (lf 130303739076749) (lf 1035951068926492768) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040845519) (lf 8190993956846249820172) (lf 16040845519) (lf 16040845519)) (node (lf 9372022478413690945710) (lf 8707854084876131860516) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1269899) (lf 1144021517937393688) (lf 1269899) (lf 1269899)) (node (lf 93091568025198314593337380) (lf 9150449844055423057960) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16711852233) (lf 8707754992490189996044) (lf 16711852233) (lf 16711852233)) (node (lf 8389615723) (lf 8781641067768174051376) (lf 8389615723) (lf 8389615723))) (node (node (lf 981871590588432522) (lf 1026927928967725100) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 68723570860077) (lf 8265006138411358617658) (lf 68723570860077) (lf 68723570860077)) (node (lf 9371954918371161129118) (lf 8707754993589701623822) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 70927023841401)) (node (node (lf 55528894341157) (lf 963875882702389312) (lf 55528894341157) (lf 55528894341157)) (node (lf 7822338331541218279556) (lf 76969840893964) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8121016393) (lf 8707601877799440515098) (lf 8121016393) (lf 8121016393)) (lf 3375401))) (node (node (node (lf 1335443) (lf 3424633) (lf 1335443) (lf 1335443)) (node (lf 131403384938639) (lf 1135032459752079460) (lf 131403384938639) (lf 131403384938639)) (node (lf 8043744303020015894674) (lf 6493947545257412608012) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2056437) (lf 655420) (lf 2056437) (lf 2056437))) (node (node (lf 11812323468) (lf 1008913529518686238) (lf 11812323468) (lf 11812323468)) (node (lf 1515687) (lf 9298275998224501112872) (lf 1515687) (lf 1515687)) (node (lf 6376087635) (lf 6493920524759159963662) (lf 6376087635) (lf 6376087635)) (node (lf 70926889607261) (lf 8191246189211708604484) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 761877) (lf 131953073414190) (lf 761877) (lf 761877)) (node (lf 4228341791) (lf 9371954901322555981888) (lf 4228341791) (lf 4228341791)) (node (lf 17248821471) (lf 90169885884436) (lf 17248821471) (lf 17248821471)) (lf 141304358969585)) (node (node (lf 99517413499013) (lf 954873085252239432) (lf 99517413499013) (lf 99517413499013)) (node (lf 1646665) (lf 990873289868673044) (lf 1646665) (lf 1646665)) (node (lf 15906726115) (lf 8191147086930162090010) (lf 15906726115) (lf 15906726115)) (lf 3424567))) (node (node (node (lf 13221601413) (lf 3211649) (lf 13221601413) (lf 13221601413)) (node (lf 97318524526761) (lf 139654084452478) (lf 97318524526761) (lf 97318524526761)) (node (lf 16443482325) (lf 8707601870102859120652) (lf 16443482325) (lf 16443482325)) (node (lf 8389566517) (lf 129755660517446) (lf 8389566517) (lf 8389566517))) (node (node (lf 117110136316053) (lf 878300894658461736) (lf 117110136316053) (lf 117110136316053)) (node (lf 3825639449) (lf 8486403088396713525292) (lf 3825639449) (lf 3825639449)) (node (lf 68725987057749) (lf 738668408241160206) (lf 68725987057749) (lf 68725987057749)) (node (lf 141304224719085) (lf 8191345269503022563398) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 122606218076311) (lf 1026927929504596020) (lf 122606218076311) (lf 122606218076311)) (node (lf 4362592317) (lf 1080989268317077576) (lf 4362592317) (lf 4362592317)) (node (lf 6778560549) (lf 130851816718356) (lf 6778560549) (lf 6778560549)) (lf 9482770506747171700960)) (node (node (lf 15503532199) (lf 1144024264971190339) (lf 15503532199) (lf 15503532199)) (node (lf 1925325) (lf 14765416540) (lf 1925325) (lf 1925325)) (node (lf 132507057823917) (lf 1153006175592775706) (lf 132507057823917) (lf 132507057823917)) (lf 3293509))) (node (node (node (lf 13355835527) (lf 954870333587488792) (lf 13355835527) (lf 13355835527)) (node (lf 16174686377) (lf 1080987066072563736) (lf 16174686377) (lf 16174686377)) (node (lf 14967038103) (lf 8707655913298387664908) (lf 14967038103) (lf 14967038103)) (node (lf 974951) (lf 882802288551755824) (lf 974951) (lf 974951))) (node (node (lf 10671546503) (lf 131952670761000) (lf 10671546503) (lf 10671546503)) (node (lf 16711622809) (lf 1080987067548958766) (lf 16711622809) (lf 16711622809)) (node (lf 53332690001951) (lf 8117360104038119899150) (lf 53332690001951) (lf 53332690001951)) (lf 115457138711704186634616894)) (node (node (lf 6509813785) (lf 1026922978950807610) (lf 6509813785) (lf 6509813785)) (node (lf 1153027620231119024) (lf 9372063005305799114848) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1892455) (lf 8781532965983954173972) (lf 1892455) (lf 1892455)) (lf 3244301)) (node (node (lf 12416524453) (lf 1008923973604081750) (lf 12416524453) (lf 12416524453)) (node (lf 14832738445) (lf 1112519962998456388) (lf 14832738445) (lf 14832738445)) (node (lf 69826438291503) (lf 891802890870947876) (lf 69826438291503) (lf 69826438291503)) (lf 3408215)))) (node (node (node (node (lf 1106053) (lf 3342701) (lf 1106053) (lf 1106053)) (node (lf 129754184654988) (lf 1117015862219309152) (lf 129754184654988) (lf 129754184654988)) (node (lf 1513262256791076936) (lf 5682263784414951669772) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 141303419347121) (lf 9445732855025110859812) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 918828891447050372) (lf 878300893987373086) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 134702322458773) (lf 1080973873006575656) (lf 134702322458773) (lf 134702322458773)) (node (lf 15101141145) (lf 999876089399083020) (lf 15101141145) (lf 15101141145)) (node (lf 8523833403) (lf 1062957271447273532) (lf 8523833403) (lf 8523833403))) (node (node (lf 221205) (lf 131954482970668) (lf 221205) (lf 221205)) (node (lf 68723839311925) (lf 9371846811632964010042) (lf 68723839311925) (lf 68723839311925)) (node (lf 53332690051153) (lf 8707854072781503954958) (lf 53332690051153) (lf 53332690051153)) (lf 70927023808577)) (node (node (lf 88255274414894044227608580) (lf 1026926277485690944) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1630279) (lf 1112510063635562508) (lf 1630279) (lf 1630279)) (node (lf 8120999977) (lf 10335256602) (lf 8120999977) (lf 8120999977)) (lf 3457327))) (node (node (node (lf 1409392645) (lf 3187075) (lf 1409392645) (lf 1409392645)) (node (lf 1071953480082833550) (lf 131956831969382) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 64327135043605) (lf 693631313797922828) (lf 64327135043605) (lf 64327135043605)) (node (lf 2056439) (lf 15972810812) (lf 2056439) (lf 2056439))) (node (node (lf 10403111059) (lf 131951999672350) (lf 10403111059) (lf 10403111059)) (node (lf 1466535) (lf 7379508371979579588652) (lf 1466535) (lf 1466535)) (node (lf 14967087323) (lf 8191020979543525720078) (lf 14967087323) (lf 14967087323)) (node (lf 70926889361469) (lf 990899676335702084) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 4093812749) (lf 1135014320159031342) (lf 4093812749) (lf 4093812749)) (node (lf 8523341855) (lf 1135039060378615872) (lf 8523341855) (lf 8523341855)) (node (lf 7181475939) (lf 738671708118220820) (lf 7181475939) (lf 7181475939)) (lf 141304358904001)) (node (node (lf 8412526040113757855906) (lf 1026930675532202056) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 5436416069) (lf 98416626106394) (lf 5436416069) (lf 5436416069)) (node (lf 1941613) (lf 891797393312808986) (lf 1941613) (lf 1941613)) (lf 3391803))) (node (node (node (lf 1105927) (lf 711652313336627224) (lf 1105927) (lf 1105927)) (node (lf 132503030849705) (lf 1144050657881211000) (lf 132503030849705) (lf 132503030849705)) (node (lf 16443416725) (lf 107761535320076) (lf 16443416725) (lf 16443416725)) (node (lf 16712114405) (lf 14898937936) (lf 16712114405) (lf 16712114405))) (node (node (lf 7822230218758660702340) (lf 900812293779554344) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 8120705081) (lf 1080987067414741036) (lf 8120705081) (lf 8120705081)) (node (lf 12839492374438441861204) (lf 8707601871202370748430) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 9445872513900345131228) (lf 8781650087062056714310) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 122606218043535) (lf 131954483036212) (lf 122606218043535) (lf 122606218043535)) (node (lf 70922862567473) (lf 9150620998433449492552) (lf 70922862567473) (lf 70922862567473)) (node (lf 130307497681061) (lf 8117360107336654782484) (lf 130307497681061) (lf 130307497681061)) (lf 9482770504547611443392)) (node (node (lf 15503581351) (lf 1026937272601968724) (lf 15503581351) (lf 15503581351)) (node (lf 1925327) (lf 1112497971423395888) (lf 1925327) (lf 1925327)) (node (lf 139104127590605) (lf 107763145932836) (lf 139104127590605) (lf 139104127590605)) (lf 3162443))) (node (node (node (lf 1384583) (lf 1008913529116033048) (lf 1384583) (lf 1384583)) (node (lf 434227) (lf 8412580075608140677150) (lf 434227) (lf 434227)) (node (lf 14430150857) (lf 990868890009960460) (lf 14430150857) (lf 14430150857)) (node (lf 2023655) (lf 8191237171017337569328) (lf 2023655) (lf 2023655))) (node (node (lf 1253401) (lf 1134999474403246120) (lf 1253401) (lf 1253401)) (node (lf 137451705688242) (lf 1080966177230372916) (lf 137451705688242) (lf 137451705688242)) (node (lf 69825364418591) (lf 882783596854083598) (lf 69825364418591) (lf 69825364418591)) (lf 141304358985919)) (node (node (lf 794689) (lf 131953878720570) (lf 794689) (lf 794689)) (node (lf 581699) (lf 1117024664285020260) (lf 581699) (lf 581699)) (node (lf 6912794663) (lf 1071938082557263892) (lf 6912794663) (lf 6912794663)) (lf 3162383)) (node (node (lf 26941055082509) (lf 1035945571368353878) (lf 26941055082509) (lf 26941055082509)) (node (lf 6376005711) (lf 1112511167039520838) (lf 6376005711) (lf 6376005711)) (node (lf 13503584176538181550126) (lf 1071946878650122276) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3539287)))) (node (node (node (node (lf 1597573) (lf 3482023) (lf 1597573) (lf 1597573)) (node (lf 61027123585039) (lf 1144037459983581280) (lf 61027123585039) (lf 61027123585039)) (node (lf 5839167571) (lf 7231790286609372577804) (lf 5839167571) (lf 5839167571)) (node (lf 140753663541424) (lf 11811815472) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 9961593105864873598986) (lf 878307491057238046) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 9002839869819446395028) (lf 9298167911833444024360) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1008923978503880856) (lf 8781641047976964751372) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 16980598971) (lf 999907975236206652) (lf 16980598971) (lf 16980598971))) (node (node (lf 1812111373) (lf 1144008872681259052) (lf 1812111373) (lf 1812111373)) (node (lf 4094074925) (lf 1080973874617188416) (lf 4094074925) (lf 4094074925)) (node (lf 6510338129) (lf 84672327663636) (lf 6510338129) (lf 6510338129)) (lf 70926889394241)) (node (node (lf 99517413499043) (lf 131954281373760) (lf 99517413499043) (lf 99517413499043)) (node (lf 98531217785703672605851654) (lf 891811142040076302) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1621361843396968488) (lf 120956614574106) (lf 1621361843396968488) (lf 1621361843396968488)) (lf 3309873))) (node (node (node (lf 4630683653) (lf 3416479) (lf 4630683653) (lf 4630683653)) (node (lf 26941189365801) (lf 1135033563021803622) (lf 26941189365801) (lf 26941189365801)) (node (lf 12544308434414017740820) (lf 8781343810401557757964) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1859795) (lf 120959433146436) (lf 1859795) (lf 1859795))) (node (node (lf 1220629) (lf 1135014319085289502) (lf 1220629) (lf 1220629)) (node (lf 2023615) (lf 9297996777246626889772) (lf 2023615) (lf 2023615)) (node (lf 14967070931) (lf 6051225688587089690638) (lf 14967070931) (lf 14967070931)) (node (lf 114852675792889672658419772) (lf 8781641078763290329156) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1302559) (lf 878307492533633076) (lf 1302559) (lf 1302559)) (node (lf 17114341567) (lf 9372081002112122585152) (lf 17114341567) (lf 17114341567)) (node (lf 15504007331) (lf 96766955749396) (lf 15504007331) (lf 15504007331)) (lf 141304224751809)) (node (node (lf 8412526040113757855876) (lf 131954818244680) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1646789) (lf 12013928496) (lf 1646789) (lf 1646789)) (node (lf 1639370194860933164) (lf 1071941381091983386) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 3408193))) (node (node (node (lf 4764917767) (lf 783709907374686232) (lf 4764917767) (lf 4764917767)) (node (lf 106114751766697) (lf 7084360455804573614104) (lf 106114751766697) (lf 106114751766697)) (node (lf 9003002017000365523092) (lf 122055186694156) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16980549845) (lf 122060555403356) (lf 16980549845) (lf 16980549845))) (node (node (lf 2080579607) (lf 963862688562855976) (lf 2080579607) (lf 2080579607)) (node (lf 12953526453) (lf 8486529189186280128556) (lf 12953526453) (lf 12953526453)) (node (lf 9298167940976811344076) (lf 108861181181966) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 1139548161054703836) (lf 1153042459476590672) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 999903581552459926) (lf 1135014320561684532) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8657575985) (lf 9372081006510169096264) (lf 8657575985) (lf 8657575985)) (node (lf 130307497435301) (lf 882786895388966932) (lf 130307497435301) (lf 130307497435301)) (lf 3318163)) (node (node (lf 3288670245) (lf 131955623551060) (lf 3288670245) (lf 3288670245)) (node (lf 1925339) (lf 135804450734140) (lf 1925339) (lf 1925339)) (node (lf 9298240007368016167116) (lf 122056797306916) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3244369))) (node (node (node (lf 1646745) (lf 1035935126880305176) (lf 1646745) (lf 1646745)) (node (lf 1482931) (lf 1080987066475216926) (lf 1482931) (lf 1482931)) (node (lf 16711950551) (lf 8117450174931155845132) (lf 16711950551) (lf 16711950551)) (node (lf 8658034745) (lf 8117459201921619902512) (lf 8658034745) (lf 8658034745))) (node (node (lf 1253527) (lf 810742500255236140) (lf 1253527) (lf 1253527)) (node (lf 35738222026805) (lf 1080969475765305396) (lf 35738222026805) (lf 35738222026805)) (node (lf 105785658228184424395685918) (lf 1071934784022216718) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 140204578824415)) (node (node (lf 2617548835) (lf 1135009370007896122) (lf 2617548835) (lf 2617548835)) (node (lf 1859779) (lf 1144052859924365436) (lf 1859779) (lf 1859779)) (node (lf 1108016365720846534) (lf 90170288537626) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3375385)) (node (node (lf 59926672416781) (lf 1117010364661170262) (lf 59926672416781) (lf 59926672416781)) (node (lf 7449731143) (lf 5682236762817187397644) (lf 7449731143) (lf 7449731143)) (node (lf 140203907735759) (lf 8191237164420267802660) (lf 140203907735759) (lf 140203907735759)) (lf 3211615)))) (node (node (node (node (lf 1597575) (lf 3539315) (lf 1597575) (lf 1597575)) (node (lf 11142328850567594819598) (lf 131956697292900) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14295916691) (lf 8707529812508821061644) (lf 14295916691) (lf 14295916691)) (node (lf 1007699) (lf 130853695766576) (lf 1007699) (lf 1007699))) (node (node (lf 1171597) (lf 954870333990141982) (lf 1171597) (lf 1171597)) (node (lf 516119) (lf 9150611973642008690728) (lf 516119) (lf 516119)) (node (lf 1117015867118911640) (lf 8781713105571002810380) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 16846250171) (lf 1062970465587003452) (lf 16846250171) (lf 16846250171))) (node (node (lf 6241345549) (lf 954870335063883822) (lf 6241345549) (lf 6241345549)) (node (lf 1564735) (lf 8486511185782886891584) (lf 1564735) (lf 1564735)) (node (lf 8657838173) (lf 7305604288900155785236) (lf 8657838173) (lf 8657838173)) (lf 141304359002361)) (node (node (lf 95119098552453) (lf 1135012668542779456) (lf 95119098552453) (lf 95119098552453)) (node (lf 7896134315035445444742) (lf 1112485874916261908) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7449976939) (lf 792718200839471130) (lf 7449976939) (lf 7449976939)) (lf 3506485))) (node (node (node (lf 1351813) (lf 3383707) (lf 1351813) (lf 1351813)) (node (lf 1369121227842879528) (lf 136355549569144) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 14295916693) (lf 7305649320498383061004) (lf 14295916693) (lf 14295916693)) (node (lf 8121131093) (lf 140750642741316) (lf 8121131093) (lf 8121131093))) (node (node (lf 5704687637) (lf 878296496611885096) (lf 5704687637) (lf 5704687637)) (node (lf 9076653869361316282518) (lf 9150449846254446313516) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 16846119067) (lf 8117261024846317568014) (lf 16846119067) (lf 16846119067)) (node (lf 114852675792886373586534460) (lf 990900775847329862) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 4228112399) (lf 954870335466537012) (lf 4228112399) (lf 4228112399)) (node (lf 12819226783) (lf 9150593976835685220424) (lf 12819226783) (lf 12819226783)) (node (lf 6778806341) (lf 9932767252) (lf 6778806341) (lf 6778806341)) (lf 141303956250849)) (node (node (lf 6912598055) (lf 1135017066589290568) (lf 6912598055) (lf 6912598055)) (node (lf 12175328519692063621130) (lf 13154803780) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 139104396091627) (lf 8781532969282489057306) (lf 139104396091627) (lf 139104396091627)) (lf 3178821))) (node (node (node (lf 1368199) (lf 878304192119652376) (lf 1368199) (lf 1368199)) (node (lf 132504104607917) (lf 8265006119719660945432) (lf 132504104607917) (lf 132504104607917)) (node (lf 12618104422856248573974) (lf 7231916387398939181068) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16443416757) (lf 129757271130206) (lf 16443416757) (lf 16443416757))) (node (node (lf 10671562903) (lf 1026913083346157608) (lf 10671562903) (lf 10671562903)) (node (lf 12953526441) (lf 9372062976718496792620) (lf 12953526441) (lf 12953526441)) (node (lf 1135028616763703500) (lf 129751902421006) (lf 1135028616763703500) (lf 1135028616763703500)) (node (lf 70927023824991) (lf 9445732885811436437596) (lf 70927023824991) (lf 70927023824991))) (node (node (lf 253977) (lf 878307492936286266) (lf 253977) (lf 253977)) (node (lf 106115624272048) (lf 1117024664016584800) (lf 106115624272048) (lf 106115624272048)) (node (lf 1062975421309026468) (lf 7305793440084505690132) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3547567)) (node (node (lf 97318121824421) (lf 1135023663659057236) (lf 97318121824421) (lf 97318121824421)) (node (lf 14832738501) (lf 135802840023108) (lf 14832738501) (lf 14832738501)) (node (lf 9298226494919463764140) (lf 7231916400593078714404) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3391829))) (node (node (node (lf 122891) (lf 1116999920173121560) (lf 122891) (lf 122891)) (node (lf 1482805) (lf 7084360464600666636328) (lf 1482805) (lf 1482805)) (node (lf 16711868569) (lf 9445615748240659480588) (lf 16711868569) (lf 16711868569)) (node (lf 17249018041) (lf 999895880608383024) (lf 17249018041) (lf 17249018041))) (node (node (lf 1515673) (lf 878307491996762156) (lf 1515673) (lf 1515673)) (node (lf 33539064504365) (lf 9298059832039456702516) (lf 33539064504365) (lf 33539064504365)) (node (lf 140202699579551) (lf 8707745986390446866446) (lf 140202699579551) (lf 140202699579551)) (lf 9445881521099733975230)) (node (node (lf 1351717) (lf 900825487919087680) (lf 1351717) (lf 1351717)) (node (lf 11953868501719538221060) (lf 1112479277309526028) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 9076870067985174806694) (lf 7305649328194964455450) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3326241)) (node (node (lf 59927477723149) (lf 1144031962425442390) (lf 59927477723149) (lf 59927477723149)) (node (lf 7449731087) (lf 639588116927201292) (lf 7449731087) (lf 7449731087)) (node (lf 9372026984762366017710) (lf 8117459195324550135844) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3539301))))) (node (node (node (node (node (lf 90119) (lf 3195245) (lf 90119) (lf 90119)) (node (lf 96768634421388) (lf 1035951072684589152) (lf 96768634421388) (lf 96768634421388)) (node (lf 14966972559) (lf 8707502790911056789516) (lf 14966972559) (lf 14966972559)) (node (lf 141303419363565) (lf 8781641061171104284708) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1155085) (lf 756691608145297438) (lf 1155085) (lf 1155085)) (node (lf 93091568025198314593337364) (lf 9371810772940340330536) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14295834777) (lf 8781541968785162420236) (lf 14295834777) (lf 14295834777)) (node (lf 8389615707) (lf 8781650074967428808752) (lf 8389615707) (lf 8389615707))) (node (node (lf 981886983952621706) (lf 1035922481624170540) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 8389107771) (lf 1080969476167958586) (lf 8389107771) (lf 8389107771)) (node (lf 9371954918370892693662) (lf 8781541969884674048014) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 70927023841377)) (node (node (lf 55528894275589) (lf 963877535526600768) (lf 55528894275589) (lf 55528894275589)) (node (lf 8412634141899923931268) (lf 135799081762828) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8121016361) (lf 8781388854094412939290) (lf 8121016361) (lf 8121016361)) (lf 3359023))) (node (node (node (lf 1597587) (lf 3449251) (lf 1597587) (lf 1597587)) (node (lf 131404458745999) (lf 1135032463510175844) (lf 131404458745999) (lf 131404458745999)) (node (lf 1744981) (lf 693631312455745548) (lf 1744981) (lf 1744981)) (node (lf 2007267) (lf 14764703804) (lf 2007267) (lf 2007267))) (node (node (lf 10134659219) (lf 1026907585788018718) (lf 10134659219) (lf 10134659219)) (node (lf 1515671) (lf 9372080988917983051816) (lf 1515671) (lf 1515671)) (node (lf 6376087579) (lf 666610814203101198) (lf 6376087579) (lf 6376087579)) (node (lf 68727732019293) (lf 8707755023276515573828) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 499725) (lf 131954482987054) (lf 499725) (lf 499725)) (node (lf 8523341883) (lf 1080989267780206656) (lf 8523341883) (lf 8523341883)) (node (lf 17248821469) (lf 738671706776043540) (lf 17248821469) (lf 17248821469)) (lf 141304358969569)) (node (node (lf 125906229502117) (lf 963880284506996808) (lf 125906229502117) (lf 125906229502117)) (node (lf 44535120453701) (lf 12013748250) (lf 44535120453701) (lf 44535120453701)) (node (lf 16846266603) (lf 8707655920994969059354) (lf 16846266603) (lf 16846266603)) (lf 3506487))) (node (node (node (lf 11074183301) (lf 3277185) (lf 11074183301) (lf 11074183301)) (node (lf 106114751783085) (lf 1135043454868357240) (lf 106114751783085) (lf 106114751783085)) (node (lf 14832803989) (lf 8781388846397831544844) (lf 14832803989) (lf 14832803989)) (node (lf 7852564565) (lf 130855172161606) (lf 7852564565) (lf 7852564565))) (node (node (lf 810731505810817156) (lf 837761898996252712) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 8120639541) (lf 9150485875051465343020) (lf 8120639541) (lf 8120639541)) (node (lf 6510321749) (lf 7231862345302922264590) (lf 6510321749) (lf 6510321749)) (node (lf 141304224719069) (lf 8707854103567829532742) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 105014032031887) (lf 1035926879670681652) (lf 105014032031887) (lf 105014032031887)) (node (lf 4362592305) (lf 9150611991234194735176) (lf 4362592305) (lf 4362592305)) (node (lf 59930162274341) (lf 7231916391796985692180) (lf 59930162274341) (lf 59930162274341)) (lf 9482770506747171700928)) (node (node (lf 11745419427) (lf 1144024269602144328) (lf 11745419427) (lf 11745419427)) (node (lf 1679499) (lf 16577691740) (lf 1679499) (lf 1679499)) (node (lf 139104396091597) (lf 8707854079378573721626) (lf 139104396091597) (lf 139104396091597)) (lf 3342661))) (node (node (node (lf 13355901063) (lf 963853892469833752) (lf 13355901063) (lf 13355901063)) (node (lf 16174817457) (lf 1080959578684112926) (lf 16174817457) (lf 16174817457)) (node (lf 14430036119) (lf 8781442889593360089100) (lf 14430036119) (lf 14430036119)) (node (lf 974935) (lf 7305793455477668479024) (lf 974935) (lf 974935))) (node (node (lf 14429708439) (lf 131954482937896) (lf 14429708439) (lf 14429708439)) (node (lf 11585104751533025091634) (lf 7084387492795500675124) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 69825498701855) (lf 8191147080333092323342) (lf 69825498701855) (lf 69825498701855)) (lf 115457138711701987074490430)) (node (node (lf 6510092319) (lf 1026927929907249210) (lf 6510092319) (lf 6510092319)) (node (lf 140750441873584) (lf 9372081019704308629600) (lf 140750441873584) (lf 140750441873584)) (node (lf 6913024071) (lf 891794095449096212) (lf 6913024071) (lf 6913024071)) (lf 3260685)) (node (node (lf 828759099802173604) (lf 1008923977362178134) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 15906480269) (lf 108863664291910) (lf 15906480269) (lf 15906480269)) (node (lf 13503584176538450182222) (lf 90165322678308) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 3424599)))) (node (node (node (node (lf 1138821) (lf 3162479) (lf 1138821) (lf 1138821)) (node (lf 129753983254668) (lf 1117015865977405536) (lf 129753983254668) (lf 129753983254668)) (node (lf 184723389923400) (lf 6051198665889813790732) (lf 184723389923400) (lf 184723389923400)) (node (lf 140753663541484) (lf 11811651632) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1171471) (lf 837756401438113822) (lf 1171471) (lf 1171471)) (node (lf 828761849185206420) (lf 9150485872852442087464) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 16711950489) (lf 1152998479011381260) (lf 16711950489) (lf 16711950489)) (node (lf 17114833147) (lf 1071964470836232252) (lf 17114833147) (lf 17114833147))) (node (node (lf 221197) (lf 1116987274916986924) (lf 221197) (lf 221197)) (node (lf 4362575917) (lf 1080987068354265146) (lf 4362575917) (lf 4362575917)) (node (lf 70925010329693) (lf 8781641049076476379150) (lf 70925010329693) (lf 70925010329693)) (lf 70927023611969)) (node (node (lf 95119098552483) (lf 1026927930309902400) (lf 95119098552483) (lf 95119098552483)) (node (lf 56630687899719) (lf 1112511163147206668) (lf 56630687899719) (lf 56630687899719)) (node (lf 6778593321) (lf 107762474844186) (lf 6778593321) (lf 6778593321)) (lf 3178801))) (node (node (node (lf 2483134469) (lf 3219847) (lf 2483134469) (lf 2483134469)) (node (lf 1071961176731410574) (lf 1117019160754192486) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 12544308438262509879364) (lf 8117261023746805940236) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2056419) (lf 17180917820) (lf 2056419) (lf 2056419))) (node (node (lf 14161207443) (lf 1116979578335592478) (lf 14161207443) (lf 14161207443)) (node (lf 1466519) (lf 9297969755648862617644) (lf 1466519) (lf 1466519)) (node (lf 14832853203) (lf 8707529813608332689422) (lf 14832853203) (lf 14832853203)) (node (lf 68727329366109) (lf 1071964470836330564) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 6241296397) (lf 1144021519413788718) (lf 6241296397) (lf 6241296397)) (node (lf 12953575611) (lf 1144046259633373248) (lf 12953575611) (lf 12953575611)) (node (lf 15504023779) (lf 8117306064141126238228) (lf 15504023779) (lf 15504023779)) (lf 141304358772929)) (node (node (lf 8412490009117514285188) (lf 1026930679290298440) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13490512069) (lf 12013830180) (lf 13490512069) (lf 13490512069)) (node (lf 68726792478765) (lf 990876586591354906) (lf 68726792478765) (lf 68726792478765)) (lf 3440955))) (node (node (node (lf 1543626759) (lf 756688309610414104) (lf 1543626759) (lf 1543626759)) (node (lf 12953460911) (lf 1144052853146370172) (lf 12953460911) (lf 12953460911)) (node (lf 134705007206597) (lf 108861046964236) (lf 134705007206597) (lf 134705007206597)) (node (lf 16712114389) (lf 15838576720) (lf 16712114389) (lf 16712114389))) (node (node (lf 954862087049461892) (lf 900827139132686376) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 3825541145) (lf 9150593961442522431532) (lf 3825541145) (lf 3825541145)) (node (lf 139103322218715) (lf 96766553096206) (lf 139103322218715) (lf 139103322218715)) (node (lf 1153060609606975724) (lf 9445732873716808532038) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 122608365592719) (lf 1116991672963498036) (lf 122608365592719) (lf 122608365592719)) (node (lf 8657575997) (lf 9371981927318366765128) (lf 8657575997) (lf 8657575997)) (node (lf 125909316706469) (lf 8191147083631627206676) (lf 125909316706469) (lf 125909316706469)) (lf 9482761497348356702400)) (node (node (lf 15503515783) (lf 1026937276360065108) (lf 15503515783) (lf 15503515783)) (node (lf 1695883) (lf 1112510066051481648) (lf 1695883) (lf 1695883)) (node (lf 139104127590573) (lf 108862657576996) (lf 139104127590573) (lf 139104127590573)) (lf 3195211))) (node (node (node (lf 1646727) (lf 1026904287253135384) (lf 1646727) (lf 1646727)) (node (lf 483379) (lf 1080969474288910366) (lf 483379) (lf 483379)) (node (lf 16711868629) (lf 1071933684510588940) (lf 16711868629) (lf 16711868629)) (node (lf 2023639) (lf 8707746005082144538672) (lf 2023639) (lf 2023639))) (node (node (lf 1261038683667218452) (lf 1135014319756378152) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 1126004372998078618) (lf 9297996781644673400884) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 105785658228184424664186958) (lf 891790796243042318) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 141304358887647)) (node (node (lf 6510092313) (lf 131954483085370) (lf 6510092313) (lf 6510092313)) (node (lf 1614019) (lf 1117024664419237990) (lf 1614019) (lf 1614019)) (node (lf 131407143526599) (lf 1153002877057892372) (lf 131407143526599) (lf 131407143526599)) (lf 3211535)) (node (node (lf 59926672416805) (lf 1035945575126450262) (lf 59926672416805) (lf 59926672416805)) (node (lf 7449747535) (lf 135804584968272) (lf 7449747535) (lf 7449747535)) (node (lf 140203907735787) (lf 7305793448880598712356) (lf 140203907735787) (lf 140203907735787)) (lf 3195229)))) (node (node (node (node (lf 1138823) (lf 3359091) (lf 1138823) (lf 1138823)) (node (lf 11142112670088899641358) (lf 1144037463741677664) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 6107619411) (lf 7305577262904345001996) (lf 6107619411) (lf 6107619411)) (node (lf 140753663525040) (lf 120958090969136) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 11745353871) (lf 900806796221415454) (lf 11745353871) (lf 11745353871)) (node (lf 1098977826827436180) (lf 9371954888128416448552) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1117015867253227672) (lf 8707863078881247084556) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 17114816747) (lf 1062958370958917692) (lf 17114816747) (lf 17114816747))) (node (node (lf 4093861909) (lf 878300895061114926) (lf 4093861909) (lf 4093861909)) (node (lf 68723570810925) (lf 9371846814931498893376) (lf 68723570810925) (lf 68723570810925)) (node (lf 8657838175) (lf 6493947549655459119124) (lf 8657838175) (lf 8657838175)) (lf 70926620958785)) (node (node (lf 125905692565667) (lf 131954483134528) (lf 125905692565667) (lf 125905692565667)) (node (lf 127008023060679) (lf 1112497969141694478) (lf 127008023060679) (lf 127008023060679)) (node (lf 1621351947657871400) (lf 122056126218266) (lf 1621351947657871400) (lf 1621351947657871400)) (lf 3326257))) (node (node (node (lf 4630814725) (lf 3441021) (lf 4630814725) (lf 4630814725)) (node (lf 35737416622125) (lf 1144040758518464614) (lf 35737416622125) (lf 35737416622125)) (node (lf 12544308438262509764628) (lf 90169349013516) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 9224480056518695862450) (lf 122058944790596) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 3556974613) (lf 1144001176099864606) (lf 3556974613) (lf 3556974613)) (node (lf 1368215) (lf 7379562415175108132908) (lf 1368215) (lf 1368215)) (node (lf 16846151899) (lf 84671925010446) (lf 16846151899) (lf 16846151899)) (node (lf 114852675792889672658288700) (lf 9445723865418042146884) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 2080595983) (lf 900818890849321012) (lf 2080595983) (lf 2080595983)) (node (lf 12819325103) (lf 9371900862525073948744) (lf 12819325103) (lf 12819325103)) (node (lf 15772442787) (lf 9932603412) (lf 15772442787) (lf 15772442787)) (lf 141304224686305)) (node (node (lf 1368103) (lf 131954818703432) (lf 1368103) (lf 1368103)) (node (lf 745551) (lf 491571) (lf 745551) (lf 745551)) (node (lf 1639378441399517228) (lf 882790194729222170) (lf 1639378441399517228) (lf 1639378441399517228)) (lf 3440961))) (node (node (node (lf 4765048839) (lf 878297595049787416) (lf 4765048839) (lf 4765048839)) (node (lf 11879686313) (lf 1080962876816392216) (lf 11879686313) (lf 11879686313)) (node (lf 1761367) (lf 129751768203276) (lf 1761367) (lf 1761367)) (node (lf 16980549813) (lf 129757136912476) (lf 16980549813) (lf 16980549813))) (node (node (lf 5838675991) (lf 963877533915988008) (lf 5838675991) (lf 5838675991)) (node (lf 12416622761) (lf 9150611975841031946284) (lf 12416622761) (lf 12416622761)) (node (lf 1008927827197329612) (lf 9530114062) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 1153060609204256988) (lf 1071978764487606352) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 999903581552459918) (lf 1144013270727770164) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 96718788228421268288241712) (lf 1080987070099095636) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 134705543946405) (lf 891794094777925652) (lf 134705543946405) (lf 134705543946405)) (lf 3416479)) (node (node (lf 3825541157) (lf 131955624009812) (lf 3825541157) (lf 3825541157)) (node (lf 1794187) (lf 891820490371940420) (lf 1794187) (lf 1794187)) (node (lf 9298240007368016167084) (lf 129753378816036) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3293521))) (node (node (node (lf 1646761) (lf 131951597019160) (lf 1646761) (lf 1646761)) (node (lf 1532083) (lf 1144046257351671838) (lf 1532083) (lf 1532083)) (node (lf 15101255833) (lf 8191237151226128269324) (lf 15101255833) (lf 15101255833)) (node (lf 13872528070710259515448) (lf 8191246178216592326704) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 12416393365) (lf 878300894926897196) (lf 12416393365) (lf 12416393365)) (node (lf 35738222026797) (lf 9298023803242437673012) (lf 35738222026797) (lf 35738222026797)) (node (lf 140202833862871) (lf 7305793436785970806798) (lf 140202833862871) (lf 140202833862871)) (lf 140203773386943)) (node (node (lf 11208532131) (lf 1135014320964337722) (lf 11208532131) (lf 11208532131)) (node (lf 1613893) (lf 639588116323221516) (lf 1613893) (lf 1613893)) (node (lf 1108016365720846502) (lf 6493992588950267789338) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3408153)) (node (node (lf 33538124849165) (lf 1117010368419266646) (lf 33538124849165) (lf 33538124849165)) (node (lf 5302181903) (lf 6051171644292049518604) (lf 5302181903) (lf 5302181903)) (node (lf 140203907735727) (lf 8707745998485074772004) (lf 140203907735727) (lf 140203907735727)) (lf 3293535)))) (node (node (node (node (lf 1204363) (lf 3252619) (lf 1204363) (lf 1204363)) (node (lf 131403519221927) (lf 131956697751652) (lf 131403519221927) (lf 131403519221927)) (node (lf 14698602707) (lf 8781316788803793485836) (lf 14698602707) (lf 14698602707)) (node (lf 679987) (lf 140749300564016) (lf 679987) (lf 679987))) (node (node (lf 11879440525) (lf 963857191004717086) (lf 11879440525) (lf 11879440525)) (node (lf 93696104730989123072213014) (lf 1080990365681238056) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1794139) (lf 5682263785514463297550) (lf 1794139) (lf 1794139)) (node (lf 16846119099) (lf 1071977664975962172) (lf 16846119099) (lf 16846119099))) (node (node (lf 6241624091) (lf 1026916381881040942) (lf 6241624091) (lf 6241624091)) (node (lf 4362592315) (lf 1080987068756918336) (lf 4362592315) (lf 4362592315)) (node (lf 8657838161) (lf 693635711844433940) (lf 8657838161) (lf 8657838161)) (lf 141304359002353)) (node (node (lf 125905692598437) (lf 1135014321366990912) (lf 125905692598437) (lf 125905692598437)) (node (lf 8486430125394151096454) (lf 135799618633748) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8255283307) (lf 7231916395095520575514) (lf 8255283307) (lf 8255283307)) (lf 3522869))) (node (node (node (lf 1613957) (lf 3408255) (lf 1613957) (lf 1613957)) (node (lf 1369129474381430828) (lf 138554572365948) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 121510330785989) (lf 738667310071709708) (lf 121510330785989) (lf 121510330785989)) (node (lf 8121131061) (lf 13288210502) (lf 8121131061) (lf 8121131061))) (node (node (lf 99516071190675) (lf 783718703467708456) (lf 99516071190675) (lf 99516071190675)) (node (lf 1515577) (lf 9298023798844391161900) (lf 1515577) (lf 1515577)) (node (lf 9224371956933029675162) (lf 8781343811501069385742) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141304224768237) (lf 999907975236288582) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 6375596047) (lf 1008905281906409524) (lf 6375596047) (lf 6375596047)) (node (lf 17114325167) (lf 9298167929425630068808) (lf 17114325167) (lf 17114325167)) (node (lf 7315693637) (lf 120956211920916) (lf 7315693637) (lf 7315693637)) (lf 141303956250817)) (node (node (lf 11342766243) (lf 1135017070347386952) (lf 11342766243) (lf 11342766243)) (node (lf 1695949) (lf 13289021510) (lf 1695949) (lf 1695949)) (node (lf 139104127639781) (lf 990876586591518746) (lf 139104127639781) (lf 139104127639781)) (lf 3195205))) (node (node (node (lf 1630343) (lf 864774700667502616) (lf 1630343) (lf 1630343)) (node (lf 16174686381) (lf 1080969473886257176) (lf 16174686381) (lf 16174686381)) (node (lf 14967038163) (lf 7305703363693911605260) (lf 14967038163) (lf 14967038163)) (node (lf 9298276040562678857908) (lf 130856782774366) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 14429659287) (lf 1026927928699289640) (lf 14429659287) (lf 14429659287)) (node (lf 12953526425) (lf 9372080991117006307372) (lf 12953526425) (lf 12953526425)) (node (lf 1135030266232471756) (lf 130851414065166) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 70927023726687) (lf 8781713149551467921500) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 532511) (lf 954870335869190202) (lf 532511) (lf 532511)) (node (lf 1153027620231119024) (lf 1135039062526099552) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1099004218327990436) (lf 882786896194338836) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3383707)) (node (node (lf 11342766245) (lf 1135023667417153620) (lf 11342766245) (lf 11342766245)) (node (lf 15906480325) (lf 990899676335603763) (lf 15906480325) (lf 15906480325)) (node (lf 9298240007367613317292) (lf 8117360116132747804708) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3490133))) (node (node (node (lf 221195) (lf 1134990678310223896) (lf 221195) (lf 221195)) (node (lf 33538930286613) (lf 7084387486198430908456) (lf 33538930286613) (lf 33538930286613)) (node (lf 15101239497) (lf 891789697402585100) (lf 15101239497) (lf 15101239497)) (node (lf 1153058410315284664) (lf 1062946276331094064) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 3959676955) (lf 900827139401121836) (lf 3959676955) (lf 3959676955)) (node (lf 4094124085) (lf 9371846808334429126708) (lf 4094124085) (lf 4094124085)) (node (lf 9371954918371161194702) (lf 8781532962685419290638) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 9445881518900173848766)) (node (node (lf 29140078370853) (lf 900827140743299136) (lf 29140078370853) (lf 29140078370853)) (node (lf 11953940559313576148996) (lf 9395658764) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 8121016421) (lf 738675006653104154) (lf 8121016421) (lf 8121016421)) (lf 3195173)) (node (node (lf 97318390243469) (lf 1144031966183538774) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966972615) (lf 7231763265011608305676) (lf 14966972615) (lf 14966972615)) (node (lf 8855513644349823500462) (lf 8781541981979301953572) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3228009))))))
set_option maxRecDepth 524288 in
private def p29295 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x27245258707148e27761488293088e1b5c2e085c9035d272619a82d5137b099c1af457b88ae26644218f3d0be228bc2bd887b0d4b121c2c489b88af705bc50642f381a60f3c01180170cd20bcc22b86a511ea26f4242864f09020e7449b867f127e0a9417085891266251c387857b129617c44ab49bd91ea1a9417984570cd2034c1eb83cf010a020c4de893f1392193433f82a3054e0b8449989e50e1e3d2c4ab49c991ea24fc22b8023003e0f5c212866907b200844a189c90cfe0a8415182e112662794387894b12ae1a3c31b86fb0be214e24e4c6690c4a192c4f289530e0e252c4ab83350df617c42c18946937b23d422b83cf0046005c245839d126e16244a389850b1e250a4c2c6690c9a3d6c152867e91eb19a432882db0cfd1a9600b800f1eba1a9244dc6090ae91a96010827d001e19a444d867f0c9a06c4327864b0c72189406982f31e6a1a9447a89dd139a1c1c4ea89e1066a1bec2f8858313a123d606982f30cd2226c33f86390c9a192c327802104fa003c0d886a51e6a0f1c1eb84d50c4a0b0c22b801f130a28943838a1d14520cd437e8f1b019a21bc4e488f504ba0d924c2c3c707ae135422b86690b1e261424889bd0e0e270c19a8f54930b060c161827d003e003c06689c9130a0cd437d88770b0617c443949c984da199c06b80bb051234bc3cc850f0ebe3d82352c3c707ae1354011800f07160b0c13e826d0cce007c4e48a01142210540c1858f13521244066886b01760a246978d290f321a9429e88169e6b0b0c1368f631ece27245008a1103060c34142879b0eae1ddc2c789a909223cd406b80bb01dd3d9e7b18715144a05bc79a84910b1e26f27b2c8350eed3d8e1e383d709aa008c007838b04fa007c4c08989131a26740c184c51be60de44be8491019a3cd405d8d2e902f1d7c40b86209ec31f8c77a49f9845e1dd244dc2f308ae0f5c4fc848509160b9417082a70546034c1618669079e02140418f6111363cd4435870f11063d2e3478f4b0df9226e15182c31136035c1368667010a105432480bb01de1dd43bb875f0eae1f8c3cd87dd1dea0a1c21982f50a1e2a1c4b04f618cce26044c4885f082a192405d80d701de1dd43bb875f0eae1f8c3ee8ef50a1e10ca7adc52f0af13d1e2f8857a9e6f20d43cd4eff854e0a8c042808302a127f634d86fc91370a9c15180850106058c0a8889a90cf1d7c3d0829e85e719a400b800f10ce19fc1728f5b0cd2219c33f82e505c227f423c82f293fb19a4433867f13f30b9400b800f00f127964a987151265219e007801710ce11e423e8078930b220c383887e91d3008400b86fb0dfa17dc2f884651e8d219e326864b0c4a19a406989e913f23d844f287150e0e26144f889fd066a160c37d85f113d90bce4c2886702de2792069c8e90cd23d8446c80d311923cdc325867f05ca05bc42740d39ec223644728669010a008400b82e10cfe189431586390c9a192c327865111ba23b446888c30e0e09b447883350dfa1bec17984e10bee17c446388e103a21a24332852b057a034c23288d5082a3bfc77a4f61802e003c7ae4f5f839a17cc2bd4f5d891e3d6e24580789eb3192c33f4f57866a1a3c7aacf1b0df93d4e04288b7122a25e407f83031b193d4631982bc9e9f1a3c31b4f1b87ae0f3c04280830046008400b800f0a023c6c0a84f4d816e349a7a5c1510a013d2607582bc9e8f074415e4f45803e003c0644f43825230327a0c10f022630623bcc75b0ef13cfe27e815a9e7b28341eb83cf1332210c38a866b1e793bc613b8ef09e7b291c34786f90df60d042804f3b84ee19ac34d863691eb23d40c0817f128523d6481818311e93ce613a8290852b09d414a4f3791da232438a88d89e6b21ac43f871510bd3cce07c80789e63372470d81fb18910b9e13782e69e5f020c04080a4845f20f43f1422d845a0ac41174f2d82ee0742795c4b3020929fe13b82ed0c5a0af2147c275051d1b5e36b86250da529f653e82ff14fd3ca613b869505e1297e16682c714f9295e52f830b14ad2a1e13b82ea8ac7195436a455d8cda072429a857686cf1574313856286c70d9c1518362950b2a1c540870b15092dc65958b710e122dca793c0a902093c9632c85589e472ae43868ad29e431cbc19a86fc9e3f0d6c1ac82bc9e3b118c1ce48018f8a165c3aac75510011f0640f87c088bb199c22e4eeb808a3baa10dc21b053e1e2c41387a4873f0dc41cf4843949628343878998902b210c3c6c8150f193c6e06e80db0a020f5c0154f198b0a164447049b1919a161c4d84907920e161c45d4f17805e07b4044823d1e2b1d8c41787908ea702243b287530f820dfa789c53f0b693c4616a83608fe320443f84f0f86d6151c01b837e9e1b07240e385fe9e17168c1ed47838ff21e0a784c4b50c6d3c1e10980929e0b12e41ed408980f60222049c07d01253c0e01b81d50a8a062a780c2df06c93bfe31087e5106a20623e4c82d0f913bf602980928e430d0434787208edb20b43b64efb90161fe43b44781903e1e0277cc5410b693bde26286430d6d3bd620a84588e4319ac27d87210df93bce33681c505793bc619d8eef8d360bba776c4090135068e0c981a300553bae1f083869dd307342be4ee796de160c5514ee58b022d42771c1c50aed067623480df0939063e0c7819d0055296616082cb14b1) (ReplayFast.packedGroup 6 0x97445d820c92a70b443c2866112da09bc191829f0f421d7c3cc8a3f129618ec18080b7050d22ee0408021001e09742e281b1040d1b4e06980810042003c4dc89531176240448386d310f63d8419a825d041a081c1af85c505aa06c2369c901120e1a3c50485c90da5241e5088f5d141122ee4a989b901a61c443858f431176241c48a89e51ecd22ee47688bb11ca3d762e486d6920f034c388890702d621fa483cf4312a626e4010800f0d1e241c48587850dae1b444b685cf0cae06c450e894b05fe060c7ae4f718caa1b42483cf43066a19ac34786fb0be2254c4dc80d30dae17244834f69817a131c07f8d209e87034c38b870b12a626e443d88fb132a26842e4868f0da5254e06989531e823d0c50ac9a10e2e28527a1c0d312a621ec4dc86711ee2236450485910b1a3da44d48a01092e0e0c7a14f738f6e209641388249ee3034c43d868f0e2e26547b7c8c91edb19ac2c3858d132226347b5c5f10a5e15dc15886fa9ed319ac2c885870b1a26a45028a010be214bc1cb857494233d9c50a870514213d9e388870b149d3cf604182511e793d8e01080170be217dc0e84f6194121c4451f495381a626e44a94f4b8b0e251a461c8c312eb02dc079495383d2008400787851e961c443858f5712a623b446388f10dae1a3c2e086d1035e237432b88c3060606147ae495383d23d2c388870b1eae1e144a9897512f20cd47b1495383d23d2c388870b1eae00840078f61066a3d8c181826706be0b540d5895302fe3d7604280811eb93d8e33586d70d1e170437d85f10b0e163450c4f6183d202140408021001e293c18186d70b8206bc51481811ebb37a46bc811d18753d5e1ec83c7148628fc36b868f0bb23d5632986d09e9b0d7c19988a301fe36327a5c36304ce282248ac70b1486097448a49b993720f1c1eb84d69053059444947798ef220a214bc275052d26e60698447088611144dc4f418e161c344c44f3d8bee08b23c2c08504ee1e1278dc0850102349c6bc811518753466133890a93cb020452189e5122928be13a82d505251a9651786a493cb172410649b987ae0f1c04284db1e5226e44f28d19145e0d8c0b58de790a6097443b4d19810a020449f886b12c202dc17f8c13148f043c68c49e584ea0a4c16a89e5145f1c2c38b89a111f6265434785c90d9d26e61e383d709b6008400781e9137209d414b8293035e0b544f2870b0e2e26844ca868f13eb170436749e593ea21aa4dcc1e9078e0f5c26d8021001e06ac4dc88d9127e21ac0bf83151e9926e60f48021001e06ac3858717145e26e452389e493731b0c4dc4a4786c61b3c523817f0a3e0c546f34a479296255c304866b066a1bea517c16b109d27d60b4898893cb05ac42f49b98b1a0d9c0b5886e92a724fc388895293333cdc411487b8d4a284438989888d4b1c4438b899c85e703741a0815082af007c0078447019d034e17980d3010a020c0ab86a5141a05ac0b0816d10f622bc4cc80dd11370ccc0a846a5802e003c24182cf88fe01e20abc3d7078e0214041808109ae14840a988af02be3d020a9c1530566055a0edc25f0c2d034e17981db129e0b3c06980f3016e21ec2418a0d010a020428e8f1a81e7021404089e51135034e06982f303b60b3c4dc83d7079e0214041801f001e031c241847101e628344fa847109063cf44218a3b0be21a9451749f593b213fc0a98161115d27663358f569373007c0078a47018e120c07d8a0d0e0e1c54525899912530cd41b042cf85e6076c167894f13b224a400f800f019d24a605e89f511350b3e17981db059e291c4ec894f003e003c06780bd0996226a167c0d305e626e400783c700460e14167865312513d0e32985c10ab218bc36649dd868227723dcc6570da115ee3ae87b883b7076c00f800f0af63cd607c80c88af70bcc2bd89b903b60f5c1e3808301023cd426b848d10f605a47a0ca3b13323cfe13380a49e6b0bcc2bd89b903b62764042808113ea226c78dc121021a30ba44dc0850102226a4fac0850102131c506848d10f602e44f2cf411e85226e7a08d208af70bcc0ed80d3078e008c00783a5070a15ec43d82d9113628342c78a3b1442196c4948a470e2a1c1c4cc8a4b04ce278619a836491370bcc06981db0af621ec1d2800f002e0f1c0118385079e11dc1ce8f2f0b12163c51d8a2f144219b4297865b11361562494c589147628bc2e087758a5e15622bdc00f074a005c076807883b70bcc06983cf0046005c2bd847f08d626e41ce8589145e1dd40ed4785865e0baa3bac66d0b1e28847ad82b11e21076e17980d30af611ac4fa847f13720f3c00b8023073a120c43d8589145e19b433380d70cba26644f08a4b0e120c8451d8a471ebe134449481b90472076c36685c1059f163c51041db8cda0b3c31786950af225c4152826f053e1e843af87750f0a03bc0ed80b502fa0a524f0c2f301a611ac23f89b9079e005c011839d0b1228bc33689e113ca17c437d862f0ae927961798a3a93c319b41588f47147515ee32e827505e6034c506857b13ea19bc2368419137227844cc88430e2a291c34786370b12163c517852f14412786179857b13ea11c443d8a3b141a2724523870714960cd44ee8165115d2776042808301ce3cfa4e4c2d50cba09d4010800f13b915ee1798a3b05e6283432e827501a60084007857b05aa)) (q (ReplayFast.packedGroup 6 0xb74040870b1486098c1af820d06663d4a3afc65508f6005c367875f04d709ac352c93f0e16255a135c0851e52008400786a50e16290c4bc82630b82172417f89e5036609ac51446a5810a3ca4010800f12c20bfc352475f802e0b7419a826106bd11ee427868f0da2055c23d893f0e2e24ca23dc84f0d1e1b3c0428f290042003c23d896113120bd4352ca090b8217240d98a0104d6240223dc021001e1c5c352899503d20c542e0898d064706cc135c1851e35086e1eb83c704ea195c16c82930da2031426b40d38ebe1f8a00bc0d306461c5c385879f002e086c42a847b04d623c42c885870b1a270c51b8a290a5e194c2e083b50ab111ee4728a4312a611ec4ec485590aa213a191c79f002e034c010800f11b2216450483230b0e16345028a010a5e194c2e0855b117606aa191c01701a6086c3cf88d910b221cc50482df07ae0f1c010800f04ea195c4e483630522135c3d18323035d21ce4ec847b0b2226a242cc0d3002e23643cf884f0d1e282433585870b1a28147b58a0090ab26543478f6e909f3d0450a47a383d2245448347a1826230ba135c3350f3503ce13580f28f3f034c00b887b14220cd410d879b85be0d823aec33b10a91d6e3ae879e850f09b41434017802e086c24680d301f21d6a3bcc66b0d1e1be23adc085010603cc29081530eb6221c2c888968eb70214040875b1836043c691475b810a020c09f8139193d1d6641186d3906a1f7200bc21b021a0214041826b0a42054c241800f078e008c246838508ee0f3c00b839d010204846188bf5185630b4614813f074e225a135c08501021d6a10dc0d3043609ac3698a4f0e26268418e8a428eaf1de407746d381a609ac3868705147e267418ec26706c509ae135831d0eb221da18ec0d305a609ac369801f001e0c743ab80b5018e032407782d508d60d84199889e8eaf1b4c13580d305a60c74319875701de02140418017001e03cc290807902a611cc44f475784d61d5c77f877786660d823adc121021a04946174757816e222a18ec0d304d61b4c3bb87570f361f7418e863d084e0b4c00f800f019218cc3d0863d11ca1d6c4a58953098202ec2398433082a27c23d0c427003e003c064808501061d6c2908153111609b405d828706c622ec18a8d188eb7109c4ba87a0863b09ac18e89d50eb3020c0408f3e8c6709d416a865705250c7618e80d304d61b4c23f895308fe134400f800f1392031c4ba8591126d0c7613586d3003e003c46884d111ca272446142cf8cda3d6a135c21b0da6034c1358f4508fe0b3c38688f10b22270a167c8c908fe16444be426b84d6005c007831d10be03cc05c82cf13010c763868169110509ae04280830a42054c135870d1106058c45b426b810a020c0a9885f02ba224a10dc6d301a619ac319868f04d6086c29088e91e4222b418e815d10bd086e06986d30c6609ac10d84fb0eb21d6a3d0cd7712751d6e13586a30db2020c0408995014a096c7ab4759915a0c760b1887684371a3c3358f210dfa1be418e833b06820cfc2f088ad11ca21dc06a82d30cc202143ac86530d9a173c134899512da249413781b90472086c6c581411c311d662c68a1c8647170436b426b84d623a4347866b0eb2148437c85f106461e8c0ae87a08eb309ac474875906470c8c42747598eb21d6c37b85288eb70ac433585910b0e163430785c1135a28641d98f468eb309ac474868f0cd6215437d86fd0be217dc27084f710e60b4c44f83230eb609bc4ad8163111d0c8e4648163110d09ae474868f0cd619840418081066a3c8479e88550df613dc2f085f110e60b4c44f826b118e22fc470826f064606f414f87a50eb21e2c10c885384660292135c66b1e4213dc79e833510aa138437d85f110e6227c169875b04d609b442c82d51e951d6e3308587124225a44f681b906460a7c3d3875b0fd63bd42c889d108fe26c23afc83d104118ce33586d301a621fc19a885310aa130429088e91e421bfc319868111663cf42f88f6311da18ec3af8873909e1e8e2c388728ebf1d7c44387a18b0e22a23afc75f118e161c4b4475f81aa0b4c330826f064a1d7c45f88e1037a0a7c3d187a70eae1d6c40c87eb1e32233423f847311a2235420a86210ace116a3afc2d30cc2242c3af87a1053e06ec0dc89209217007c00b87db0b22161c4d8847f08e6274407589ed082a10cc15e80bb05aa251a459c0d312da28fc13788e505a21984041808110ee22b406a83251bce02940dc825b053e242c3d183050eae1eb4173487f81a621fc51f8713132921fe369899110fe26740b188e9116526460698713119219ac7b685910b0e18bc4be89910be20ecc2ba48ed91da161c5194de7810602046f38f3f1249379e041824f1e85214e3698853002e003c03c8083010211fc052826713aa3d146bbc0b901e5254e2c889b491d3021404184fb02a52166335801f002e1bec37e88e91ec613ec7a44855810a09dc777485392a60cd443b8f3d10aa214c427823504ce214c427808501060084007836505aa3bfc0d58859109a05fc66181371aed222e0ae888a9187031c4614953866a379c4a988e504ba3d726f3c1e910ee379c7aec8bb13bb0b541af495381a60cd47ae8f1112a5227e06b80d5113d254e45d89250372254c06b80d513e227744564f5d8106091c7a1c22913730a941af48bb8102) (ReplayFast.packedGroup 6 0x6d400981ac954f0d7416fc2d505be031a552c143057925d625786368f7725d41f983f51dad1ea614f87bb0f51293e16e835c9497290c613811318d9290e08781291b5d28fe0fa8c4a8ec720bc3b14a3786e60f6a519ce8b0d523a4250cca19023e04c464f4a199956045c65e494b810a252a50ac98b13461c2c4cd4a118d320baa506caa5152a1c2c5534a098de2089c30049f5866627d40ac4a05824e04440958c2e93fb18bc2d585790c090bbe13b82ee93eb0a9c1ae49f18c6e26741ba83da93cb0d2c11f47978f621e5a4e4c4190c6d1f8e29087e28117022c1f589c91c49206640c8620939327244f2808a93db04440958dbe93cb0fdc1f5809d19ad276600d81ae93ab006c0d549b1824e26c24e8c1110246347a4e4c08b07d6270e0938c509363044461649ad806214fc3a9408b8116388a403c807105e1f4a4d4c2b306b92656227843f133926463a5874505c20d723f3c8270fcd148e0e0822a85db09dc176408b9c7e022c2918e450d6239024a9c6ef12a5148e29189909193149c26d477d8f621df2291c8c907ca0fc404586a3095a265468286ab0a4634224d0c3db133b16ac2d48636932b027446449578106255a4c8c3ed1c85256e2378748919323244ad498985aa0d724c0c36f007e0ed41c348c9919238fa291c52309b523261f888c9024e30024bec1b112f30a2c15e495b92b6049c63f495b87da256a4bac9711d820fe475f497187de0fb476647dd9eca1f724b6c6ef0c0125a634a82ec92c30dd431b493f85be0d72045c08b1c7d2326041893f0292232249fc1271192048c25c8f27182d1dae3d8876a8117022c1f88cd48117022c1f6893f1d2a05246d6810f013a31aa49fc3ed127e02744adc12719051dee408877a927f022c0a4809d1193049c422c11118551fbe41787ee81170fc41f7884507da0fa4045893f1a0e340c6848cef1192258249fc3ef108a022c1f683e9010624fc74a8e9b1d32232474983ed1d2a044c0928dad1296355a49fc845013a24fa4a9c5250a0924fe04183e90696256c1dc88070b6e254a464c4ad0dde148c28248459c4607cc722408b8772022c2db83f1119233bc1a683f107da340c403882f108a0fa428f87190db224fc4b0c12b1a0124fe256893e929f02144a748c98772022c2db8807105e1e441f488c8929f02a479548c98106016404d82110c270d5411f408b87e2341474b834d07d225844a7808307da3b2c381823306c6147c464898b15723b1c04584ad0c2525864a98e9692b720bc3c8823f0422255e02c809a92a7049c642494f87da3b2c46485211d8d252e05484b90209232674b8133190a0fc404e8d048c27141458f88c90c25251e3ca87d6927f1484282493b8cde19ac28449378cde19ac27f493383ca01e2400c80106fd249628f8edc9243182c3004915807e01e2487c05f07620e7a485c2290c09241e0ea8f169203112c06448f187820f1c476c27b04f200aa474c44b11cb04846b848e18d4616da3cac7f90f29236600f801107ce023246ac04907ba11441c248d18a36104a405c7f91015141e1f0808c8a07141c1e58502919b0f341ea8500919317d42f783da8dfb19ac19d89fc85d719ac37e429184ee0a4c14882eb008e0654054802a918f00fc1da83889167021413b88b291871efc3e948bf806222ee044840d116f1dac3d887d891670ce417548938106213a43fc229039a17ea435c82f100d055e381815690bf02140418892909b0214041833301ce0542414c829131221fc43548299052213442f482982de20a244dc3d7010a0f3c041850509fe119444d48af866a1cb41b248ad8252368a174c26f01fe0ba2454c26f05d1228e15382a302a120ee41e883a913f14840a947bf905e1efa44bc76b0f621f1a449c33d04520adc0a8488f8f96207c3b8488b8fe620b43e8488781060292441c0bb050d1eae41e87aa909b059c426487f82c605bc451487b838208a415181e690ef0cf4114411d823a346a0abc01702ae09947974873838a15e20abc157002e21cc4ca887b0902120c51d88770e1a290c3908163115921ee00b815710e62654042808310fe14840a9887a90ff005c0ab8873132a007c00780f30192123c51d870d14861c8443dc15f115921ce1308362909f0cc44274859982a043c68d485581b2105422d484f8382092411448438cd23d6233fc4630a01086e2e08616841b10e431b415782ae23d400b815704ea0b5c32b8293041a1a3c10d86d1088e19fa106c20d002e055c13a82d70cae0a440d0819b05260f641eb83c70bb21b5c3f1c44709ad1e8e33482e31eb11e7e19f85fe8ebf194c4fa415782ae0f5c1e3801f001e135c06780f28cff01dc24e432385ba0cd4131835e841b005c106826b84c60d8a106c84f1085055e32a80851e52005c010800f041a09ac34786d10d9e055c33f8971129e0bfc51d85c10b922884191890e8cff19ac33f426b802e09ac42186a58cd219fe171867e84d7005c16e826b08f719a433f426b85ba0f5c1e78085141a25c44a78a4b05fe28ec131835f066622bc28284e701fe36c2106c655010a3ca400b83d7079e020c00f800f08f60834063815708e2276427f83630f46054c1318f530e162822106c65508f6005c10686d10dae1a3c135420d802e195423d82dd010a3ca43af868f0d861a94106896105fe28241318f4c841b))) (q (q (ReplayFast.packedGroup 6 0x10147714f578bbe17643488f56889f07ec715443f8b4e1694227843f0c6d1dce3b987d89fe71d443e84ff1826e02427f7c51b08193fb636484d48f971f2c3ea4efb8b6a3bec0444feb905e3fa645b80889fcf00b40444fe58eda1e3a499c0f7126526861b889a09fc7006403c4fe1897205627efc1a701953f762d1860081330f2c04c89709f97196c7e5418f83ca077c0c78fdb814e0af27ecc2ed0d3a0f6a7ebc69505dd3f561f08ee49f7312dc25a8fb89fa71ea44154fd180a60fdc0484fcf88ce0e727e6c50b09391f8e25687e29f97069c79c4fc988963ed27e3c4f108ae0e724d0c40113413f1610980949f8704247ba81049033017c1b883b310313c1e1fe8f068ee3084c74b87710f9626b2115c2b704553f0629983a29f7f136c26b86550d2218da19dc69b06761bea7dec33902113c1601a8f049f7712f425d8fb98a96154431b4fb788863ed61d783849f67072429a817a9f6300ec22889690192033c32d80f71e713ebe29084d49f3f16742da4eeb807e0dbc1ef8e95070a152c7758f9f1dd103d607e80f505793eb621286369f570b641494fa9919e16344dd4fa7844a089c15e4fa588823d627d1c4ad0a42135a7d0c14d029e0af27cfc4bd07b53e7605481089f370f6c084869d05d906660cc802a9f33149c26a4f97844e255a7b6c06100c60af2552c3df1ed912ae0a38aa4895312a425584330f4f1f7c3d346d3882a116421986d30fc93e561ef8ee49f2701247c8c3df08960e127c7c01b03613e364ce8ecc81f703ec7c44f6386e23d8a799c03b1e653e2e01e807903c602927c4c0f105793e1e03482bc9f0b0fec09f80909f0702a47c0c03b088e3cd27bfc33905d93df622f84249ef70f8c365845309b93de62d18ecd810a3b327bbc4dd02123dd619c87ba9edf3cfc31b4f6d8aaa3bb27b5c55512d116e629d85b89ecf143c2664f6587ce0814021808c9ec7168c65e4f6183da02227afc0850152031c0c8802a9ebb031c32e80c895b315ac56c4f5b87ea15ac1c84897806207b42a28089112e0dfa7acc5a71eaf169431b4f4387c63d0a7a9c0c70192197479c4f4d835606bc2a982929e970e5410885650bfd3d1e4ba86370b4e0f6a3fac3bd0fe93d161b783df07b53d0e2ec85dd0d9218527a0c4610849240602489009e330f7c78c4f3f81561092447c025035d1d4e3a9829281a30e544478e968197034400880ca9e4f0f8c2a9854d1e4d0e0e1ef854b0aa20e0c4ba84dd0b7e0f6a79ec4bb0c6d28de36586c312ea28dc31b4f2b808e06bc01280c89e4f25d426d84d70d860832776c5a304023bb2642c04b0aaa3212790c3a91e2d3c7636485d49e370f7c1d88f198aaa3a5278bc54506fd3c16215837c9dff012c2aa838a9dfb0cec34d87009deb1c7436849ad87ea26b2777c3bf079a1762776c6090bb13bae2d385a51dd310ec22486369dcb00fc2258ebe9dc71bbc27f4edd81c2039401545b98d4616e276bc6a90b753b362028f049d970e14763c6590ab53afe1da838497eb017c0154a3f88e20e72504c40300ca084404d49fd82ee00aa2a7c54f0aae18da4d6c56b072925c6054810492d30f74024845107152156200839c9093100c032809a908f02a4064483d8d360cec176483584263a5a2f5c59d042617aa400c36b100120ce31689fc833b19bc0ce482f87d62fd2416c1f3147d207e1b589ac8a8f0dac2a3481d8812282240dc66710a920661ff8f1c86fb0dac1be438186d60e021bdc36b06f50dfe1b5837e88b3199c22c48118cce3bd233bc6610ced116e333845a8dcb198c37246e78cc61b9a370c6630dc11b8e33186e287230db41c8439586da0e523fdc57f1dc9025603e8094850709b4141428584da0a12144c26d0511024603e809087270db41c947bb84ee25a23d8c7bb07d625c23b9c7b10ee50ef641783bc8eff20bc3bf47eb8ff61faa3efc7fb0fbd203e41a88188b4320d42d04803906a20ca3d6c8350f591e1e41e87868ff31fe442447ff9022211a3f9c81f0ffd1f2e40f87ca8ea320b43a8400b905a002a3e7c82d101d1f3641687f28c43207431047a7903618822d0c8030b410ef63e783bc8ea31f341de429f8f4e0a7a005c75100153a6e042808302a53a5e1fb807d1df93a5601f8386918f0dbc46345078102141a439c66d10e53a463368f5e86471cb41914de7810a3caa52fc2d114bd041e0428106820702140814109810a0422085c08502150e8e1b883a287370dc41cd4db181063bb204dc08301351be633586f894b30b3452c42f184ee0bc2380c66b0e011bee33586fa820b0214082442586e61092046c08101190e161b783848dff19ac37f40b384f602ca149c275052515e633685789b4719b4774457d8cda15f22bac66d0ae935de3368ee28aef19b42bb43a186e20e821cec371073914e61ba853887170dbc1c5438986de0e221c3c36f070d05ee13c817a88d319bc2344cef86de33ba46ac36f11a9346639887a2802f1c0c00b4d0386de3baa680c42709ad33be02583dd089e155c1c54cbd88020f6a4bac4b112e919fe1ff867e993f0efc1e584d690271fe44094c8587ba0dbc221838a98571b7c2f54c17844617fa413c03f07ba0dbc22183b507091d4e02381ae8a8f00c40fd85470ea5016e02d805d0579164e2b585928f4b0a7c3d288270f1608625fac3ab081d06d6292874c835b) (ReplayFast.packedGroup 6 0x288431d86768f6b0b341658a21091e21ba107c311041e240a370ca0104b2056c4c6816f07b301cc437420f861a083c4a14263801e056c3518749140228a44c683210e06098c4e686e106ae059c1ec46e19452056c4c683210d06003c38187b30f6a20ec40190cd1dee139c1ecc2fb114e22cc4b2426387ae0f3c237848904c509660ad83d7079e096431d86431442273423784890902098e27f882884b323740ad898d04720b2412c8a2114520c84341800f0e060c4c1ab87b510061adc50e84c90e7a280212cca2902b62634190800f0e0619dc415857b06260d5a0adc25902b6247a12cca290d06003c38180850106224c19888dd04b21cfc1288a21045a08a431d82d10bc20adc33b882110761b8c370832d09c2432212cc331049e0f641e7808310fe08b20adca29143a0cac341800f0e06021404187430e7e2804510863b04b223741688677104220ec37284e109ce138c45389e90666039c0ad425984c63cba007cddb02ae289400b83d9078e43844b290e3131a1c4c50e8a211e5e23d412c85dd001d438e8718a291bb6005c1918a1ca1c7376c0ab8a25002e1c2450e826b131943860ab8a250eba1e145148709131942ee85d8964a1bf12240634ddb9bb6240c86ecf2f04be287286dc7ab0f31376e0408c5b1bb6434e70f81f11c5d376e0f490db21a6376a86dc08118b607dc717485f90be229a86cc645050d435e16a90d58cae3ce2007c94301020084007890303660bf4227cdcb089e312a7c3c63f1f0d434e010800f21a3078c0d750bb810a42ea867c33f0dfd433638490cb8d061b92864c15b114d431e33b86b71006208a426c0850106054c1eb83cf109a1cec39184fea18b137429d84270701430e34686e495631824558429585ae196c0d08294a1831a3427386e490533a6c41450bf85b60a4a85ec2db0ca23ce27a5c3f71e95083e1ec83c701020b5c0cd8207041e3ce412c865b0cae175285dc337150d42e617089e18e52278285bc6d908ae13fa85ac64d0d49408e41790230fa1025604a8fe5047d401e803882e9d1b3a340f88c78a16707ac4f24f61805e3d82858c065005542be2338573057942b60f5908ca1573f9411e50a98a361042853c3d30c09429616c828e926700f449945ed80ca1f5c2f688130776179a83dc46320f5428e02989ac9fe7137423f84da82773fcc205404f809e04ec04849d9801a2762850c01b0aba0e7a84fc05f073d42762978574a137077c0bb81aaa133154c2a686368bdb100c3eb87d110261f3427984ef026a115c04d83a3042215942f650978a1a42561f684109fff0f0c7ff4389807e0e22137c26f064a1ea2849c40900ca15bc1cf509187de1042811c3f72045423e1d6904520ad3d2e029876d0f923d2c049508d8696090a75fc03907c23afa816c8070b693f1e018837c8a2312843e6876d0a223e1409f804d1f8d408e3e4876d00a6408c04884572059422e1f183d50b7a1372844c1f50111421e1dc81fb0b693fb605884248c3712b421bc3e31fd910c621b861b0861421606c8810a10713143218436a1031a0c3704f87858e19da033c0671f0d41fe1f08384a0fb147c209507b895a0ffc27f5079808a0e2a83bc58d157932f620a843295e30ccc3cd4a5594aa02e405b8af094b70dc465e4a5594aa02f452d507580ca100c1ce507383620822838c00d1f1d41be4cc8288a0db096c1b14f7f82123dfc082506b808e0334834c0250361419e1fb9022a0cb0eb4207506389a21954366506189f62ad61a086fe861f0c3c18a830315cd2aa655482f905fe2aaa558c20120212aa6554830b15612abe8308abf155e0bd455a5061a0c22ac41808aaaa0c30bec1868aa8a0bf1394369505d9186103282dc031011141660ea82810319415e29f83ad06fd41563039010a0a7038c015505187aa0f2c827c66d0cd618126f5c1f103da37aa826c75b0c41412e2718810a0930fc404a4b0b86320bfc585504787e2103a822c8c3081d40de2078035203d40ce81b9032a0870f541e186070ba941063228319050e1af43ad8838a07f0fac207503d87e2338a81dc66d0cd617ea81cc047018d3f6e02380cb019209d47ed5037a06e2a8c2c78b6ca06f16442c58a9aa06b016c03c5033951a2d142c68b50872f11a41cb849ca06316741f7875092431bbc490502f826a115c27a502d826a1402815c4a107da0ef2814c46f0739409e3b287630f821f4c1be840d084e142c26c44df80a60e5226cc4d90786137a812c6df09e5408e0298392a04322dc208501f91860df27bac019096604246f38f7509b540761d9807908fa0e722efc8f50355175e2eb83c50bbd406e2f981cd0aed40660e081e6a02f12e408341c7805623b40e382bc8d271a4434983da9f2301241d78f90a02b0cac3714f73874e103277dc02f0a823bea5a6c68d11512d0e34186e2951f190c165830d11052a2e31e870d1ee619da544cb43151e2a2c2bf8a8896872d342c6858716852d365a68583168d404e1f8840f0ee6024a808c5a30bb5403e34782eaa01b12b420283daa01700bc0fd8088a0130fbc20750078ee63a5a802c50d081507fe0ff808c8e030d043805003884a3d5a7f6c5271fd940063a888050b6d233646684ff06821bea7decfbd12e13ffe1ea85d89ffb12cc26b4ffb87aa135a7b9cf7306ad3fe6020808c9fef10e42228f589feb)) (q (ReplayFast.packedGroup 6 0x2792001cc490506000c627882f0fae1e54108882d047e0d2c62540038506016487c800312ae36c41f4840f211e1f4400087c9189e26b462c4003850643e4001850b0a3e145428d8c4f07d620bc84787d100021f244d6839308ae314c62d8c5518b2101c2568ee2800714fc14190f906d6104c3e987d110d61efc3e487cd20ae0dec0008003006a313c1f589ad07260e5433384150aca159c2cb85b3077a190c34384c3197a1f6c5bf88168b2f04d42cd83bb18b2102430285ff0db2185c27986ef18a90a0e04e859721f20a0c62280370a8a287440c8c968507165c87c828318723c3c3e087d51de50a0e2cb837706ce016487c9101016a100c1d98f33073e07140f382e305ba0b5c29f8565057e2d1c5898afb22320d2c1aa8283133326647c351018b2e100c02c90f9076620641cf85650a7e446460791011885446601b81d51001165e04e85969de71a3440c8c628b2f165c62b44ab880601641d9839f0ae60e7423383711ade00f47cb807903ca3bcc2558932a22f13f43a45107807a07948834a09826a282288ac0250355440601a8a1c829f053c499c22710912136041894f0152033c0a181471099165e1b88d6f0806016487c83b310320e741cf846708c2165c3e287d708264024207850b07da3264468851f0ade324464d853f20ae0dec01a842718363ccc07c89331de6127411386f10cf2212431b899d12ea0ce48804597a1f21d541d9840300b20e7c2b288190b2d444e19f83310e91165e62a83ed0a7e423c2cb803503a63ccc60850eb880643aa888c3ad07522fa2881c35522063b5a800c59d20011ed622387b4a21f0f94046510d844e053c6d8510b844e089407a5109896613727cbc0fd01ea12ac7cb5107851606aa882c139094e13c2881c2430f2321ac3c850f38966041a864c52721e501fe03f90c89ff312e47fc51018d821a8287fc3ad21fb0ea471f50fb86660d7287cc3ad013a3142565cacd08d62b2a87bc355048540b68169078a1eb43cc3638974a1e7136c26c844512e943c62598f9c9adf020c02c803d11d9291e6b7810d1b8906a608781291a4106660d48198911f00444474a43824e04845234a05810e281452150ef829236c400c810aa1db0f0c1ea85daa1d719b433780650745422e1f185d721161772874c3ef07da3b6a873c5131ca943967f4840ea1c713ec27e8496a1c319b41d14f4787c63d1a86ec3e30baa0f5426a4a8b877e2a2a868c3ef0815287650e868ca19b04346c950c9894e1d4272dc51b0a3e396a861c51b0a2a3952860c27b04ee0422070c0e101ba40e2492c515124942ee1d3840ea1370e9c81f50958c021b642794f3d897a3cf283fc3ad082541e628a9094a0b30fbc854501d9186104a802c7d3212d3ff600a802903553fe6054810a9f930efc1e685dc9f6f196c79c4fb58c4a18bc2af4faf8cde039c15e4f7d8a8a27a2615c3f918553dde329855e9eeb00c441783a714393d7e1bf88c310bd25e61dc89789e4300cc82c4f03808e3d7a554c3e51ee90c3e1878aa89dff017c80e4efb83f63bea0adc64102b53bde01b8f209bb700f484d4d778642433226fc3f709bd0c9e19390c29a0312d47be47e387ca1f8a024c0491f9133ce1f28ff8976f011483f4b4d87c241e2545c3cd0bb5292e29d89e894530eb4512ca1d081d1d4e3a981ac9443049c5db4a1d91860dfa500c1e90a7617724fec7690f063c0a4f4c3ad06fe230c80449cd875a40224c6c4a109e125e6250850d0bc6425c44584f292cb196c2ac479f8f3e17ea4b0c03d21a1250e01d8371010a02a4850802a923f14bc6bb490387663cca46ec519082122ce6808fc68a0f011428348a787623a5244dc4ad1f5d1dc60298770912703d403c487f87fe0f6a437c0bf0055133e26783da90bf0fb4802468d87da1a32426c2f312f120fe0fa881e90530f6c3dbc37312c11ed61f280a909663ddc4b847b3840a17721dbc3b7081914461fd85108f5b0f7c77f47ab807e3ed23aec3dd1f6d1b861f28ffc8d1b1454206460387e23fba2fec3ab13590f6630183cd0bf90c7e1f3808c860702a408142f386e201a44fe42e7810a0204165ca05149509662729084841f19740628faa82b70c5c0c28284801f02140ad8a25001e3ca44b290dd0606240a007cf2f041e2634042815b144a3ca44b2831f046609643d987ab001e28a434682e6801f056c512800f0e3e2872131c4470525083e0ad8a25001e020c39d8723140228a41318965064e083c426889b107e229c3d684e7169a04dc6794263810a3ca212cc08502b628947948965001e1c0c18f835705920b3446e8a211a322872107c15b144a003c381873b0e4621345008a29114e0c9c860415b801e056c107898d0e5a2872107c20f140209640b7886e84b3083c500815b010a020c0b382f3114d083e0ad875d12ca0c7c17d800f0e061c9c3da825914421edc31d88250ced056e0ad898d041e247c13182fb2175098e0ad898d04c60b2416583d911b9098e3708a01041e247c0ad898d04c608cc0b3885e8dc3083c48f8a2902b626341908683001e1c0c04185250f6a3a6c45382590f6620ec37190cd0bc213b411689e9046611ac23a89cd1516288212cc00f0f6a1c0c040808310fd083e514815b131a0c8400787030102020c12c820f0dc21ed4414887f90a60d5a414c00f0e061edc4128a1d0e7a) (ReplayFast.packedGroup 6 0x19fa5dac135021612e45e44b8180722fd2157c2ad05560a841578bb5178a043c5c04fe185560abc13b827b02063f848604bc5976a2f1415582ad05420abc0908b80978b09dc5e28b9921e22e9a8b3c27904ea15540d94bc5855a0aac15082af170204a45e24bb581462ed28b2c3e31ec5458e15682ab05420abc5c051618dde14943a54bf584f209ec1b88bf4a2bf01648aa5031807603e469643e9806a0fa2003c007001240c28aec127021e36aa2dbc1fd0b6d456e28d8515192114ce2998576a2b3196c31b512d875a207a79fc46101612336356834f0e31109622b8f3e816302c4212445f85b244b21e6c3cd0a42117c46648c38a36230c78250dd8c1a45627fbc60d0a4e1b241f190dd1fee17528acc6c90bad455e35485b2a2ab0dbc01f88eca2a71f4c83c51518a3e10424d6d03f0f9626b28a7cdcd03f631328a6c8f7030624126fdc8071f3d2e0e1d683a91bf5217e42f8c5297032e0c5c082bc9eef0dd41e083d30bb63ddc2ec4f7d806e3df256bc3bb09e52b561f783ed193129ee56a8a7b0b0e2b5a8a5c1151b5d452606e8f52a28f19bc24b508b80621efc1bf908b06f945160908129024e35627d1c3e31f45249628d8924a28714747684d1d8242043c68e4f518c5a3d42885d10b1c4944fe81080889e473c8c5674cf18252049c6784b51888202ac0644a8d96a22d2c2c38a8c9b67043c0938db2a2733f84084467fa27e048489c4425887210920f0c4ad0cfd07760f081dd057944fe40f81271d3a043c7c18db29d3b049c0948e9ca11714ec213908a9ee70fac7b941c7838e072c15e4d259a6e07dc692513d99a207dc660513b87c643b426d5139903e350a88dc05f076601e4352849ca217147c7174f6f87c63dec26e86c31edd3ffe7ab80ab1ffd2e5e1f190f1129e0ce45cb50258a3e22fa5cbc2ed0f76169c2ea4b95972a2e5c31b500387aa1372689c3ef1a253ffe7ff9002a03b03e406344a7a03a0dfa0a0c3fd094e050481250fd827e3f4287cc1e31207017c481481f903e07f471280a10062446c0fe904719a143be19a8600a1a30ce40824fe98242049c6534d2d84f63fa24bece01025e34b2030c0471dc6006c030897c94c309d45304ff58a4a3fd2866c83b0dc935d64a78d74a15f12fc1ed45b78d5616da80fc05f074116ce2ce85b29f9b12842664f978cd219ac3a64ef387e24392378c4010e9e1d2c33e86f100ce0e74857839e9c170bcc15e4dc180622aee1f8908e94a70d043a64a47a03e103a459c7bf11650836222820c928743ac5f548c3918643423bdc4b921dd1d9e2ce8f128007250c0018e148ec3111c29383968957029c87c4071865e1eea001c003128601c4727803121121da440581f50a7e3e7c728407180063bcc4a1808706ee1d8452981f509560d9c10580fd0766100c02c839f0ae6079c29f90eb06e2020c89c8071219a23b47cb44ab806242243b3877b0ed2202c0fa8403076601641ce847708fa03e407e80ed073e15cc233881921d60dc42558d6f1c9a0af48858849026a0d0419990fd0a7e291c3a486a30b75294e1d9840300b20e7c2b990eb17e23e5c0878dc08ec3000c70589431de61d8429f837706ce07d41d9840300b20e7c2b980871f9a0ecc1058a532272079c16e8169157544e67998a7b03aa34b27e6c12100051d8601890890eca1f043b087cd0ed21d5440581f50766100c02c839f0aca0e7422b881921d600f4255807903a6393429f8f13070216541dc8d93084e19c47e69104a24b0dd40bc802aa1fb145c1aa81709fd309d40664ef38006382c4a181f521fa207a760c3a91d81382e7278943875a250a6c2c6530ac134c607c844709392bee7f4903e94c30b5415e4943800644e44a1913d103244948a04943800620fc7058003227220641d9840300b22bec3e987631ec22984090810f1a62250c6c24a61a27220647058403076601641ce846706e235bc00190eb080618448508a610fa62bea530c03d00621d8c3df808906fe07a429d81af0b2e01cc530816902ba2c541998a709c1744e400188191de6382c1f6840f0fa61d8c89d4e0b912e382a89dcf61024204a40878d311c0a3e0c89d4ef3a272100c1d98059073a115c40c90eb095639746cc83ed0a2a3bcc3465139800644e489e913f1c254506018908ea27f00c41f4513d821e04840948da71aa23e0c7415139800620fc89c8e44a277225c6c25139800644de1f5803120ca1f4c3b1808903e238aa03fc3f900fd44d622b8135131944ce14580caa26307cc35885baa25f1efc1bd505da0ba3c12896c20f0526195c26c512b900e16ea894c33106bd449e19a86fe9a4310f4690484d808e2132822d0451e1d44961f68e18a2471a3474050f981520552690c0ab1a01238667990f903d22382254cba5174612a4690512183e6423288fc1790a71447622b9104a2371f4c3df9056a2330d5436f87188f4f10543d38cbca2031f4c3df89e48b6f16742db50f987ca13721f4c3eb211d000e04e8b83013a000a07bc0f707d1000e0018c5084570acc1154ef38fa21f348824ee384ea09e40d84ee187d60fb473b4b7f8b3a38725a3c51b1d012c4e01a908e800702740014afba0121a3477041b58dde06d24f2c0371e2d20b601d80f1014e0322343c82f11863bda2cbc1e503be0af2001c00318ad130e3468c6287d30a2c81c428383e6)))) (q (q (q (ReplayFast.packedGroup 6 0x93c1308399051a2a6c03a80c3041e40cc17387fb0a5e15641b7838503ba0efc1e28a610c0215da54dc399051a2a341338261153601d481988d50ee92a6e13380750ff52a3612d826705b203e414986330cb6175a3fdc7fb151a16142c88a9e95330dbc2e0855894c319ac19a8a6095130dc42bc47fb951a2dbc2c48aa28f371e6c0a847a18ff629fc5a547858f0a28f2096c1111865045e0968117181a047c60c4117822e1e82096c12d0351113e54c8a8887af0a4c31480b28733083c86b8399078e0f5c26e82e687330b6479c8627214a42f47db844f04c20e6254cca990b02163c2c58aa095332a642c2858915392a6654c859116d52a1e5a28b690b0a2db253fc58b16dd0e6653f857906e2099c81983991f66070a227c2d91e72189c85280bf0186435c85e8fb70396113c0df81dd14ff099c34e479ba272040a0eec1c903b9113e1308029003a113c0e882510d39113e1b882b10aea113c305879a889f0f4c1e085d504b6023451e878512ce24145138305089d1e162c688e683970b6419781cb236a3ce234eca9b1dce2db2123c4cb0992272a0eec1cf0385072e19782d904ea0bb4316805b03961e1416c832f05da3d441ae91ab150e0404312829301860bcc13a862d03ba1a74317883d0f3629fc0e181d10792091c3008574848f0974305909d0ea5072e16c832f05da3d44312829304ea0d7431681dd0d3a18bc3dd8a7f0f0a091c0e582510ea6070c1b783c1171b176c2ac4b8797aa2e340958b8697ab04a40938bd4a35746dc19791ab12e22a1a8d5c3cb07a246aa8dcc32f05d946de16c832f052646d631282ec9d1b3a340f981f518d129fe0bb8a7e90df06647db41c3818621ba0dfc1c3037d08c60e080970461419e1d5882f0f96419a8d9c5ab07b546c60008f84a34346848cc51ab878646aa823c0530756411c2fe40d180a60fdc06851af827e3f1286ac3ab080a3d2c3e8882ea15f388471290af103e312a857c3ab075a3a227fdc19b21a906fe0df802a9e171a5c37c4b23874e207a581c08308123c2a379c6c909b10636379833d0a0906261e28ffa800b063400281888c6b2c0c17a8b228a6f00a40bd86350c5e14dc85751ad827e04e465b4a9ba35a2a6c2bf8a9ea35b16342c38b68a3572a1c17680a9097a3e6a7ecc4b912e23e740a58fd8a353142c8d3cfd10ee63dca414c6c30b7a1b2c41451a58b4610147a251a387be1eaa8d0c001211d0e0e1e58382a33f014c7c250478f96411a6fdcdfb21214676222889aa2e7089c6d850d585ae435235ec1c122e51ae635c86190d7945be199815896eb066c85e4ae7862e0c145734aef85ee0c441848aee96e345bc5b88b75165d466e48f901e9f0b1a343b98f84a3333e143b99078a32f00fc1d8805f00f145d609481211ab145be36c9174a1771c348b74f7786de3dda2f5c3fd0bd514e62a685389f7b0b8485d4f3f81523ef2144c649051102c625780b0897712ec79f4bf181162fc27cdc0851f350e0e1b783828bdb0fe42f64fbf87aa3efa8cac69707b5464e3b6915ea32302a425c81350209463e02986ef080a034630085fb04221594068518d87f601f43b6875100123e128c5c59d07f217a2490c405124136766ce80a1197146261d68e24a30f00c41d38afa947f229c1c483bf147d46161f89101875a44048325183806e0eb42a284a68a7305e42b78538a303027c001517f840a17620c5c1ef031545f63cf8228a2f70d547174fc587fa3f126f5c1f51bd50fd62b5859d07ea17a28bcc5f7067e1bea8bbc1ed03ea38128bacb7116ea45d2118c33d04612dd63868b74a2eb1c145964b758e262dd28b9c33d1f5d45c63838b20a2df1c143858b22a2db092416e9128a15714fc2a28c44a03342ac049424d849a40627d8c0a91f61232636488c8a2d711a424b4b4d969a141c2e784dc8ab700fc74a83850cb214c42ad5169880a18142ff86ef0c2d459e109823e90ff12e4042837110fd3bae0428eea932b26548135163914e3b1c3d54535839214d42bc515f826e3f4285dc73f08f50a2616280bb0511309e6368c130232309a29cc5a50a7140a62429028a1631c742fd502786de0f748064f8f807a3e3c03c4bbf87c61b2482a4953880a254a5dec42101c602ca0ffc04303fd2ee60458bda83f700bc0fd8efb077243925dac06508060e7a5d7c44701952e66100855e972310144b64279810609e413d837121610abe2d183e32019081e050800281170abc11982070116000c5de808322bd022e157808b10a52aae04780a494fb01646d84613928e184a443c5790c090a0601890270111081e1578bb9011608cc140820705560a841ae80a5055e0d2c13b82751ade24d44ae8301133e17244cb4281855e022c53e823305560a841ae827904ea09ec5dc834b110e23f455580a500b235bc0158baf00760a045cc4a7d81160abc8b181f11771022e5c0808b177a2efc53e809d172129f61f5805314fa2e9e3b687d1217529f613b827b1f0a02445da8ba694bb1db43e8906491db05740b08a5c811723b402c8b81055e29f4026808b1fc2459c5d38b90a2cf1db43e8840f07562efa5d3c091026e2e9a878cfe5050529f687882af04660aac150835d055a2ebc5dc834b03ce075413b827514f943c6022820522cd43061d6867e970302045c048ed81020dbc02288ec9793112c5db4bc5874e) (ReplayFast.packedGroup 6 0x2cdc05d826d0c9a2d243258b5502c60c3454787990f3a1d6c11787df07e611d45a084c50e2a3aca06ac48f168210cc53980d502ce2c5a06ac64f166e194457f843314e6192c5aa8679091e2d04262847d167218e406a905f04b21f9479b87eb09ca140c333826d0c9a2d248e78ae3065209fc0ad829f159206e47738a9084ff09fc71444338cf210cc5788b168867193c59b84330c962d543288aff0c9a2d241608619030601cc548443388fa2ce420a864b16aa123c5a084c50c721e743ad87df107210bc33c864d1692194457f864b16aa2bc458b830d239a14fc35c41b7a39e2b8c3288aff04da19345a48b550c86298c05d82c5050e1e643ce875b045e1f7c41c81b707e611d45a084c5210610cc29f86ba87e7298c32184271382271459c84950cce105406b881108b632f4285852d07e612843fa84f2836f08bc3288aff058a09b431391c102ca2d3c5a084751672199c40d8867071a06dc2bc40d581aa0364531847d1671473e19882e12006189c32691cf152247461248364a39f2d242c18b5320362d3a8e6c2e5091e210c5a0871516a9095616e825506bd472e16e825506b947263268fbca38f019c1d151c58c9e400a7b6cf6d0135216e05e80b910b5216642c8121021a30a28e0c6652381470e13382e1115d47060de8866a37f20947c351bd9462238c8ddc58d143546de396906ca36b228c87d41cd8bf6073430051ab87be15542ec4c13824a04ac60949f18a6a15e41ba802a88a7110422989f09fef1b241f1860d04023fdc2ed90ed0aa63d6421c8436a34b07b462651779c222b761098e3a87332a1c1cc8c56950f0e645434abf957e2b72403c519100e3b5a8a7c5a307c6102481d87b712ea2c0a89fc3f1227d452e5ae8b5f0e262c7a89cc3b30ade427a810d0211ec142fe2f88748a11340848444f078eda16743a880091e0d0e6e337866d0735045609781151b292d9e0f690e496cb1f4c0f4908a964b2d945b3871316492b7e304901095b70a9c1518158957f2b6c55f870515792b6e386870915b52b7656f8ac10e262b727dccfb92349429e16a82dd036142964f49085800226b2794cfc31e51414e24780789ecf1afc36287b68fe312843548f668c43195c149452d8c821a1429686208f870fc404887730c050ede3e187c10fe21f541db84cca02f080c18f4fa58b3a3bea7bdc4f304221b6430049ad875626b2551c4b301523f0a4b6cfd10ee620ba2b9c3d51ef63e92034c0690ae60e7a41fc3ad107d134e202860712d9133e26984ce81a718f455180d30ced400e170847a9ea318f420a880e8c33191418682848867186430e84329e63194485f40e981d2414a773c25506c503be06b80ee93f3035c20a80bb08b627e40774eb38c860a1c3ce875b0fbe20e4219861d0d6d37ae78587790bb52e665cc85d49b8f109c4634a85890a11fc3a745fd80a617f2506ca85141a1c24389871516c92f0e0458bc29b6716145114daf87da144c208888b09e1201e403841089fb13f41a080e705d618c423448678652035443346fb8bfe1bea68fc36f06ea157a613c035094d30361b9836f0782136c22a4b6f8d421eda5b6c1211a7d0946198825106c92dae13388ae96d3314c70b81ed1ba504666148c75023230521c5c03d07152a1e79881ef186d298609481211ac11e8610380a48aef45dc64981ef18810f5e8a78e38873337ac798438b83be2d2a192c039063d0ba61f69100841f0f041e985dc83970f7c1c54103883a1152006c2d907320034158835c81e70c9417440c389ce0cb4865406b8792429a021c4b309a900365b6833316d629841cc81cb05b203cc1b187430e8200341818103020e0a4c23b801907960f54313865b091a18041ce857d00271e84543400d817e2dbc040804307a60f14035808d001a004c1eb406b80860f4c5b78081184e01ac5b4404385b20e6407983630e861cec5b787410186010c7e5820f0a4e18a2107c3e70ba9010e05f804281870e6407983630e862dbc05f8741181a010e16c80810186010c04683c100e601ac43785768187020416c90a51e72030c313808d02f60f041074c0d87323034613c2d91f960e6407983630e861d040cd848d206530362d6820896df2dbc5eac111024e308a5b7cc4b021e3632096c12d1c5518a63148a19825638aa314ce2b0222371a079c0f901e5083e03581c2833b38840958e3481e70e645b6833316d629840e582d905261944852803d08be03cc314820f00ea01ac2498b6f033a21240528a19020e0f2c5ea8c0d1c4d2f560958e251a3e04946534a19a14a0dc401e80f3017e0f5c0ca808d077e309c5ea8a190256347e7148c33a12e14443e84c27981a35640868dae981b048c69f4b6f88be429480b8b6f017e045c046819500560f241e8850494332864653811919712f567128131023e347a5b7c3bf078614125b6c2d907320d725b5c39905b20cc41ae4b6985b2429479c81c30c4e05ea1ebc1c3005600f485240bf85b202fc1eb4b4b82ee06ba0d4c3c107a2135a096cdb30259045e08b8b4b035204bc8a54b4b822e309a5a2c3c5200526c64d88e24954713b48424aa1a03e0e74200855c953f19a43358744953b2a745198e2a953b1ab43558eb2953707f471c439987320b6432880f905252a361b7855887330b64130826707320a4c32d857780ea40ca1ccca8d04ce)) (q (ReplayFast.packedGroup 6 0x3ddc5dc9098836f19ac34787b6830f06dc43d8187041e1e8c35d452b933615fc4c7418790f606dc2b2824511fa17240c3857f144e1c4c30a8fbd131d061e43d81b70d7636cc43d8187033617240db88fd06de0dc42958a27128a1c541868a031d12389424583ab135d14ae43d86a50c7236cc0c3819b0b9205f40db85ad0b0214ac2a487fd0eb601dc59b89390c330b0430c4db38aca21ec0c382450c2a3ef40cd817d036e266c4c785810a5636ca7ded16d064601aa6d9c2450b5a0f4c1e486a50c72193c2a487fd0eb636cc85c916d0c0936ce49a897f13060a242488860966f289c2c089be830f21ec0db81870d7701dc27e425186460b74128860489fb13f46d989ae89fb160482f4187848a21ec0db83d3078234642ee82e303ce0ac412686a50c9e189431c8d1911ea159447e83c1002a00741e4802706e2185403582eb113601dc8d98187128a2cdc35d88711f7a44a427e809a966f0dbc2478b371405061e1b785811272061c431848f166e26aa0c3c1e906de0054013837101da02ec35d8d291aba357c894818707d6439404e8c14a36726942c089cea2530dbc1b882c5017635746af8ca901de419a7dec945139e21c44f58b53858a3ef243dc1b710f617245a985830b0e16245138a23135e23d42428945139e0b0c3228479092227ac7de887096a700a400a88df0b0215fc46788eb090a23d40d888c511a623bc1e883c106de0054013848b0922135446d86bb10a2131405d8d6090f706dc122836f0052005410781af10f62d4c46f857f11d623d442188c505c206144658de38612378a5a9c36f0b06161c51188f510862514170817f131e08ec6ee487b920a160c45e41b78b8a15940db85df1e521704122837506de0054013861510f6157c7da86390cb619645a985871be225444ed807502fe21f406680bb1a512d4e2b288fd11de23ac68088c511a61c1438885850cea23cc46d8b53066a0bac27b807511ae21447dec0bb01dd37c62c38589137521ee2e28565036e177c79485c1048a23f41b7887b00d637c468083f31c1308d47084df19ffa091416a88ae90f706dc2e28ffd0bbe170412288fd0bee21ec16a912890f734042c38a491c1229320dbc5c10b8a159447e83d3079242d48d9887b22ea37c40db86049be3159403b8fbd064637c45a441b791fa01dc8e8858503ca29245268709036e266a8bac36f06e238c27decfbd11fd21ee1b7837110f638c26f8c58507564704712487b848a46cc85a85c10b8a159447e887b22ea0eac03b89bb137e1c4c191897e90f70f4c1b783c90c0a21ec126809d05ba2afc03b91d11be20eac8d28e68a3a326ec4df8705138d473e1b7837117b215ac5f243f387e624628e6c36f06e239c42b58e669a03340447751c194920c444cd51b386de0dc4718856b1c75177e1ba836f005200542ef8ee78c9a157a122c2451dcd417e2bf89ba9eaf0dc41ba857506de2f645f2856b1459305e2f28e3a973328f45168adf8b0e239a122c24507920f4c304903b07820dd41b7837111ea0a8431582a505c619ec2bc87b712de17ec3478b9892df0f041ba836f06e63ff42af8f568c570f4c1e0884308f619342ea42a1854218ac23d42458792182482f856507a617ec41e8c170bfe40ec1e0836f147a25bc2bf8587143e239c122884f15be24344cb8ff305ee2f4282fcbc320bd45d61b78e32a0bf0f241e98609207623f41ba8371145a21cc2bc8785054a0ac40e68a1f1fe60d8458b4ff387a60f041ba8023079228dc3478f5499ff33fc51a4fbd922216144844df186de0dc46f883ab1bdd3b9e0508ee69e532444484858711793b9e1b7837119a638ec71990471c613826384899a9a03232c38988ea99ff28c4389899298db28d42c488ee982728d45aaca490b0e23ba5a9c8cf13762d3e2c389b2969325fc4dd8713137d2ce65228a3d0e1a265a59bc51d0a3e3ab258bca41147a1c4c4cb4b0d948a1c2452048fd91fa316c0938e2e95ff21cc4654af1838a15f2571c3ad1d552b7632b81b091fb23f47294ac987a2009c18c8f29133d258e49a830112b9244e09b896c91fb2b240518e1e860b0c1417b82fb12250c1647e8305133d23de47b88fd05fa24d247bc2f705ea23da448c89112c6059442e4ac986de38f4564823315ba185a485c66d056a0ae4335890a95bb38bc56e8ae31eca04ac3438e0895c72b7456483a704660d8c717834b12fe0f441e08015011a17247f94add86e23922564c2331c5e0d8c1a589969523194c2ac4757880e020c25b91b2834b06540d2802a81af035c16987570ced156e1e2855a951f0214259916494e7009c7e14a6380be28ee1d98f8a823b0a941498dda822b045408e8d6084ff09fc093812b024630624e2c1cd059e17ea3fac66d0fe9270625a9098936b12dc84c493fa132219e1068d0090732b7467f44938cd2124a3fac6690ff51f7615885790f3d1e667dc83df070d1aee85e80cc801f003c4da858b14750a7602f81cf0af108be271883b045e432c14e904a8d731ce416a82508a5b0cc4127893e886b1a5436a44338c9a15621f9c92d0e2624aa13fd175182631b2077c41501de1f7421a42598c761c4433b41b7866247420b3c7352005056e06a8fbd16a503563288aff0c9e2cdc3258b550cf219ec06a815b162e06dc1808b0d065e0d820adc65115fe035453182c50c9e) (ReplayFast.packedGroup 6 0x267c5268db90e421b3408a4721953625ec6dc8935133623f44d18705133e285400a802709a2033c3904db991fa2a6c4bd899b13461c148bb899e949b03541e0801503b602324bdc8fd1536285401383d1048a042406a836f06e220e4526870d12f6291417c8e391b7226e445c85210c2e42bc04f81529b7345dc366895e949b23f441c8a9b142a09144b982f905b303541b78015004e1b5c16c84d112a2033c4ed80bd1aa9091654d80d511fa0dbc00a8027048a285452688390d2a3ce483180cf12be276c4a880bd06163552526c8fd1536091450a80d5002a009c4cd89a30e0a267c34a8f3920c624d406787210dad28565268a14848b2a6c47e837506e63cec6dc91d3041e266c122899ea3a703541e883c10caa135c36b4db99b463bc207fc95d07a20f041b780ff1b7213740ae848310c1368e1e880270212368c082483990721c4c3868a50a2ef035479c802707a204241b78d8f06de2d4e0888e209593033c22386cd802a009c06786551536035447e86cd16a61a3c526917713151c8647e8a9b17860dbc39089a30e16262c2688983017a355417f8ac912b91c86347866b07a20f041b780270f6e19544c184d7017a1c846aa810505fe3bc44ae495f91fa0dd41b783730e1a257c32a845509a22934335868f178608324afc0d512be1b5a8e8c36f1a71257e47e83d107820dbc26b895f069e35524afc3d106de009c8e48721020a3bc444689b9126202f44af49b985f226e2446c88d017a22728e4c9e3017a256216cc8fd1536266c8e084d113b603541b78f3912e60be416c91c910fa02e46aa51c98cae3eaa16cc015004e0b640644f398cae1a5436742d985b2195c1e883c106de009c084897305f23ce46d5824d03fe043c63451c187a20f041b78015004e2934507866b0d1e2f0c3db86550cae135c06789db12a2131c05e8d6092cb0dd41b7896488670dd41b78432a36f282c38b8a3c91b7163446d4a4d949a285c3868a0e949b1c5c3878a4ca36729143878a0aa2ef1c2c4d1514d871e28b2894c1ef20bd43be1b78dcca0bf028c708501b8cb615827f9c0d50dad2a361ba8a8c9f7b28f4522870514813d5e3858a3c981b0f443278c0c95bb00a400a865315b939961e983c91c130cc48774de38782005412d808c9b670cc41144905917a16344824da389f61bf260bc36f10b22d4e00a8027018e120c06746bb86ea0dc435d4a9ba0da0c7406a836306de24340518c4d1536388259bc8ef137e163c5134aff921a287c2d88a408f0b1e1450f411986ea0dc415282dd0af22e6208ac11502312b7e1ba83710be6368a4dcc0ff1b5506068a6817f03022512460c8c114a21c3c50948c18e2a1c2450b420f841e292438b8a12907329343848a4886cb45dc669424d869e0d5473242458e22262a107c7130e2a283a0c3c87d0e2621820c1c8e306de00741e48331066a0ccc46088f300d6026c2f2883881ab09141ba8371030e083c06a81830b92170435c8365049a16342c587fd936621cc46746b986ea0dbc014801506e228c451189110aea21cc2f988eb035e24ac0c082351bb909361078183030e09141ba837106ca163412686b90d7717c42ba46b980ee238a126c5c10b9223f435d870d0c561ff4471824d00d61852126c2dd0052005435c81b304991ff61ba83710ce615e235dc37506e228e443988f28c570dd41b88aff13250d962e088fd06ea0dc450d85750af217c415282b114560d7c386898e830703541078187048a23f41ba8371030618ac2ba85790be21aec1b2858d144e1c14515436585620a9447e8a49149a1c241b2899a8df7163c2c88a228d770dc41ba8245030e083c06a81830c5615d42f985c50af217c447e836f0ce60fcc7048abe8ce70ac44dc462b91fa28c467f8a350cea19cc2c887050e2226cc51c8a07066a123423f847310ea274c4f780ef06ca02ec16a8948830703541078187048a23f40c18a3119fe28d4471870505ba22bc51c418386ea0dc40c185748a930dd41b88a1b10e6237a0c1c37506e221cc2f888eb11de1c1447940d5841e091447e837506e215242ba88730af2406c2f88985054a0ac4421847b01aa0d944cf88cb131e268c2c7870712fe122c4c540d591ea005401481b111fa0dbc31580d5144e24b411c8ddd0306255206ac8fd0e2a1c2450b8a2b0916163c06a462b91de1c24479454991ea083c0c3836f005200544a485490b9217043d1864b035e2424471816702fe378c4c9454991ea061c4a488fd146a19142a48a390e0e281c247848108ea21d44e98b5313dd15260c38a35041e09141e983c10a92264c8e491b70bb9152647a894911fa0dbc00a80270e2a281c247848110ea03344e980bb06aa351a107c187048a0dd41b88a2d10e615e415282b10c561e141078365132d061e0c385490ffa1aec0c38b370a921ff44b78565048a0dbc50f8a3d132e0b7437d8bb915bd1bee47e83d307820dbc1e485db1482067c3828fb503ce291415881c10df52cde1e983c920763d5a56fc3d306de0f241b88ff322da27145228c17124d25be56f8a3c8ffb18ac17089968a93061c47e87fd0cd223d4150862b0a9219ec4b7887b143e239c2e78589148226dc38a848b141521ee2c188e68ffb061c10786bb8afe28f2107c20f14791526171862a841f0d0c47e836f06e619c43868b17143e29142e7866b0d1e))) (q (q (ReplayFast.packedGroup 6 0x6ee05c899b11fa03fc4d18663126a191458b82c70e22262c0dd86fd12ba0c041368589169109b62398529130e1304246847f10c2260c05d8883197a1f7c3ce41bb817223f44cd87111316198c49a82c70c8a09b407f89a309c213dc27d8987112a036414f895d0d120c042b4886103762d2419d881104dd0cee05c899b058e1f9479b888304df11fc4c141bb8172266c13682c7053e257406c866111fa0cec3f6826f03761614315433b81b203541d4845c853f036405c899b0cc223f458b80ff13460dd41b9869b1e760cec8bc85f107e633fc19481bd053e1fac2bf8811131e19644c14569817203fc4d188fd13361c444c584f7130e13ec44a80d909c2198c49a82c70cc22c5c1368483130620443f287ed1ea209bc35d856919fd198e47a80b911fa2c5c07f89a30cc6196c35d852b19fd198e33582750f6e2c5c4cd86bb19fe14ac1b78fb50342161c68045898d7616222d8c20f131e0354244898306f212444bf431b86360c1c47c458f8b8a09ae0cf836681ff03fc05c88fd04d61c144cd86d9063a3ef2254c3d307a20ad41978b6e84d709ac2548a3501fe2d52135c0b9133e23f407f86d904d63ef2254c0ff0172267c47e86d91f7a0dd41b8857905620a944de43138b1a289a07fc6d9095203fc144c2750d9903fe47e8289062612044eb80d506e2253423a848b091e27cc4db887901fe0b144c2838f14590c4e520870714150a2636c88fd07a20f0400a83c9004e0a241898491091612144408479142623d44ef84d513f613fc4aa80cd09c602ec28e8d708627083c1448313137d0a261078bc309521b6447e87070512280c366848f041e25142458481139e21c416289af08ea27ac2c78549071f0e3c4fc458f802a00740e9807885131a0c47e87070cc60354320858f0922122c242886d08f223d44e589e7051225022c7c8fd0e0e12a42d886cf0b1e47144e5458f89020dd41b8858f11a621cc2c089d28d9f26ac24089a48b631a0c47e87070cc603541bc85b113551b3633483d307a21944342c7b70d420cbc78845df81923cc22d8c0d506f2190424788f508ea218c49c89a70513105413685450a7a413414444a98db202e406a88fd0d9e12044cb898306d3083c245898f06f225fa05cc0d511fa0d0c05c86d90e121b3c41c8b0d0916120410789bf13be0de451340b981720da452488fd068612a45a485b10b2234020ddcb17037606e467f8adf07e516c652488fd16920dd41b888730b13161467f44a981720da452488fd06862c5c52886bb19fe161c03b8d0086d302e41b4820f14810da605c8a2701aa0da4509848b137e0de424089de86d302e418989bf092205bc4404313944e03541d2837913be193c3528b36849b237c2c48a1a848b271c515837913c5083e0c390b50bbd061e2e284328277005400e9052817b0dd41b887fc817302e400a8027017a04ec47a90de8277061c05ec015004e3cd205cc8fd0e2a1c4c1a180d507a20f041b48371017202f458b820f1072212c6d1818709ba276c26586430d762e8c6b48ba519fe0ea42b38b491ad611cc1f584a913ee04ec34287a6830f23f43898245041d03fe50f837913ad02f605c80d506e203fc24580bd07520eb46b340ff8d9a03fc18982471ab102f647e87151356123c0b48862817302f447a88fd0e260d0c06a820f049a0b644ed80b9030e3eac32d8a2306f212345a442d986de0dcc32e8454849b23f410783d107821374122c48302d221f205ec8fd0e2a091407f8115091e250405e89ca848b1c4c1a1820f12a202dc05e81870906276a08ac85b127a02dc43240ff8902303206ac8fd06de035454d80ff05b204542d8824d0d9a1b3c71c824514a21aa46b084812391091647e824d0e4216c408a870912aa2164122888090b303fc47e82d9049a2a6c24786ce8e4303fc12685b10d9a045454d80d511fa0dbc4cf89351c721aa46b080b7017a218424489828d9f23044d1899f0e0e262a126c5b1022a0b6407f86691536035447e83d107820dbc0148015004e192c1268bc30f6e1a540848859011a134468c843304be41ca268d1b3132d09367f984d101fe123c32585b1022a2a6c06a88fd07a20dbc01386cf0d2a042442c885d14aa1c84126809f113d21766aa81111a351c8601383d1020a0dbc52a888d137224c405b885c8b63045407f8015004e437c06742d9953616c416c899f01fe035447e836f0d9a2a722d8c0ff0c960a8615081b685b303fc06a83d107820dbc16c848909ba16c400a8115004e03fc16c8489019e25544ef80bd23a10b6616c80ff0d9a03541b785b18b6238e2366c3d10782136c24084dc8b630c4c1b78a3285b3045400a8027018e22044aa8245816e474208ac8f501ff2a6c06a88fd06de091407f811505b22c5c5248e39149a1b344b28a230b62076c48846cd841e009c1e88109182d0b6607f8245022a25cc17c88fd05b2470208ac0ff022a1c84366895f04ea195c0db472181fe23f43898115004e0f4412281091536035458b820f0d76293467f857f144e259460b40ff822a009c1e8824502122a6c06a88fd06ea0dbc4cd8721162e267c71c86bb0d521c4467f898b01fe22541a084fb05d618942ac852a8e432a6c4cd8115178606dc329898f0b1a15fc31546cd802a009c8bb8ac8822b009c1e8824502122a6c47e836f12f6266c4cb89a30e0a) (ReplayFast.packedGroup 6 0x311461e8c0f07d230fa0edc5c903b52296431807705422f0c12c8784914327c45cc42a18c961c74150489f87a20f2437584fe913b267c18c8934913327b4712487786de097c132860d06ce25947fe4863801a21761b890fe85570aac1f9432d92ca0dbc01480150659034e4cd8983130e268c44a8a5f01a5216e469898304722472265c89d099622d22bdc3d1004e15ec082482b853628f237dc65311f1152642e8a4489fb141423444ed913e1d3447e44e786ea0dc437d84fd0b121524439858b11d513962738a1709ca22e2273c4e7114a138c45044e789ce13b44f34165942e22140b288b88d7b265c0b488788b030dd41b988de85370dd41b885910b0a0a6c473457b812e21da196c1ab06cd0a6e4398a2c852b074407a42598ca606da09dcbc30e4a216c05c400d8276003405e40df9356037c4bf40bd817a25fa06fc16f10c502f60b689aa801b04ec00680bd01be0cd43918f01178606dc32a864b0939037e006813b1356271c4db873911fa1c2c0b389ba818b02343d040bd84ce26da006c9bf0232003439689b6801b26fc08c813b001a233c06280bd1365031606289bf0232037c4e389ab134e138c4df868302321c0c4dd874505a22b7c12c891b10420cac86640c5937e271c34181190e0626ac06289b301be26ec3a282d115be096448d8821065620ec37280c309c2039c44c40df8e7e212a062c9bf023202f66f8873f136d00364df89c70d060464381813b1356074c16e89b717861cfc05e89bb0c760314006882110761604061891b0d7a2262006cf870c6224e443180df001903164dd863b02321c0c4d384e3065a210441287e704b23e1c318829b09fa24e4431904b052a03144d2432d8d0604643818581065a420448d88990bc208c209dc13b136d0d5e0cf85da865b0cb427690ca827724f4467813b13760b4448887030e861cdc395897f137e271c190863b0cee20ac2bd8fa9135e24b41ab4911927a233c09d89bb023226fc488858d135d24f649e89bb0e7a346408c89be927b074c05e86710dc604644df891109f91b8e0e980bd0e061d0c39b872b12fe26fc4e382cd0c761a0c1908677104220ec6bb86e30b02178448d8231113213b44d3847702c6218a496c911137e04643a1897f0472246c56f8b4e86af0d5c188830d11fe24e42e2879c925316b4792491197861cdc32988fd036e271c386831d12fd18ae18589508a57266c295898f0b1a18aa47cc3751531237e13a86570c6d235e18488f8918719a48a348c18d1e192c77a48bd93b6274c2bf89ce915f3e1c33b863d127915861ba836f0b82158244fd1b7132d22364c384e3134520e641c88f285bf005401382de91130aa415a835c91070f4401386950d820424165485d9eae282a42dc64b036d216632a81b690970dd41b887b30ae9179652285e5145920e641c84e71111211e15c82ad1ecd12a6511858714350a1646588ef06de23ac32282cd0afe19dc46f882306ce259479b817d118a12a4142483989c2138c07388d68ffb24b456f8a348fd723ac2bf88de8f3b069c3ce47df87a60f042ea8fcb0bb51a1631f8684895312a447747b387a60054011801d0792009c1b881cd13e217ea3cec37506de406a390c37506e609d48ac469b90c224d44cd89870d36260a27bc4f712c51c56334866b0e8d1c1e51e89f310f2253434d89d68de328f4516857f143d1b3e1ba8a888d9b0dd41b88af08d3702ec06b4685858e41bc7c3466382321c0c50789db12a21314160830d1d65039e1b9837101ce11a2322c37506de18e431d86410ab2288a318c2d30ced16c675483ab1d5d162627e85491366162c51845818bca40522b4c0b906e60dc407384690a4a445a05cc0b90232267a07fc11901fe294227dc3d307820dd41b7845d0c9a067c5c644e589ca27fa27bc30d05f624c2254c8c5061a232a22ec37506de3b9a031c4af00c50fce19a84a8845f1c1c11742c5858a220a1e6c3e70f650e3e02f8aa086d3160453f433b86222b9a061c7070185036e2009138817f036c05f41e18a420782161c041108d08c6125823082cf192c0b34069880201a208cc6a302310a7e7cb86f085130fdc8c7427d878643d2031c63107990186031806084df0ed4775426d878a3efa12ec3dd169909361f79150848b0eb4461420f875a3b020ddc1eb1e41056e1ba837110e504660dd831d01fe29140dd833506c2056c08c81ba830b1614471415b841e122c0ad41818302237c46281851179056e1078481037603fc06a8371049a0a240ad824513c6256485a898508ea123c4798a3913fe2214161838e849b06ec10782e113c2098409d420f83760b8407f820f12522912107c1bb01fe23f41e883c1002a0f24013820f049a09f48e18a1702b61244242888508f213544f180cd017613fc26285171ae109360dd82e104ba03fc47a8958841f06ec17083a5049a2dac1078bc30cd206ec07f80d507a60f4412289590c9e1a1212ecb6b037509361d281bb041e03fc06a825d084e0de412283230d76093212ec1bb01fe400c13e83a5041e0b8406a8029002a0dc43278245115e0c8c12e81b111a606045c141bb81fe02e44d181bb132e083c35d898f1326160405c81bb11fa09b44c589970b622184331893507a20f0400a802712fe12144c184d5019a131405d851f1ad509b60dd80b9132e12044c1836901a9)) (q (ReplayFast.packedGroup 6 0xb6600a806b0e06008c00e802706e216b44f880c5117a034c26388c511de045482042b387820054046827e84cb03fc3a2826707a200541b983c9004e0dc406682d506ba0acc19982638a0a45aa12cc62500d603fc1e883c109aa06043a2826706e60f240138371092e09fc04e91b9021246d42828469054e26a2115c505045611a20c0c06b01fe19e41d2806b01fe1cfc03b825303020b84155835c830301ac1e983c10052005412d80a30bb610cc0d98aff030219fc622425381fe1cfc79882e1005200540138d2d019a19443ef90bd151a0fcc1ae826104b61d4a0d4c37506e21bc44398784831b02ec342416f86ea0dbc548416582de21d2096c2770d2a1cea079c0c51072034e254858d0b0628c2062ca0311b6283a038c07710c501ae079825910c60e941e883c9004e0dc4132806b018a034c2768bc300e2378c7e18883059604b44d886c7103e1edc0508b7b171224dc8cf8b8e80e303cc12c806b01a613b4431807706ea0dc403882b11cca15f45cc407181e6096403580d309da0d7416f82a704ca000c03883d106e60f24013837102121e6c282846909ca38a409181111a45034e062873500d603cc505816d132d031603580f304b2218c1e883c1002a009c47e854909a241b42428491011a135c064827e80d7099412c83c906e22f0c035864b0e621cec23d860f0c2e0a94129883280d7099407982590782005403588fd142a41b413380c480d70994079825910c60f4400a83c9004e1ce41318075040e01ac32b858111f21a54360810901a6032423684ff02a618a4272853f0a5638a417c896681a70f441b983c906e20b643108497054e228c27e406b84c62f0c079837500d606a4360820c80d7218c03a83730e7203cc12c83d107920dc406982b300d60cf419b818d08d21394714830b11da2252035c0d30562218c03a8259004e00540638265004600741b889f100d622e430840d390c603cc12c80770e72009c13282070e060f441e480d302ca14142328fc302a10c9e0b689a2863b1b9c1a2832b12310596431825901e611b403a802707a2039c082831d1c520fa452f88af104220ec0b283271fae224218ec3d1004e041418e851511310c7643682c582d2262a069c86300ea03cc12c802704ca081c39c870300ee0f441e484ff01a60b1427240d387a20f2427f80271c52034c162c15302121a542b1849681a7009c00a80c707a2041406986390c4a195434d82ef0615034e1b78373086a115418580d284c7218c31188f901e618b4154826504b21b540d4826307a20f2449b82b5057619bc03b8029002a0dc40d882c5230205642728bef17da1a1c5d942c58052005403b81b1074a1e8412f81810cfe2df2132c3c1002a09945e185c9011a0b143648b871ecd0b16162826501e6096447e831d14290b16431826500ee172400a80290b8206bc1e08bc3074a1a8c1e880230792009c33487310e7620a40b3848511ea23f434a807501920604162885911ee0edc6f4426581e60964132856111fa059c26845618cd20a4e5e18f6684cb03cc12c84ed0a9223f43648bc31ece22246f18b8683b70f4c1e0837500460f2451b87b70d8223f430b854881e7009c07988630916099432b847f091a005406481db1ff61cdc14b81a70f09076e079886308fe123400a802703b6032431041db91fa03cc431848b04ca096416a81db16710996431825901e60994013848d002a11fc06486330782023432b83d1167223f414982a90b021a5436082b98212045a132c027091a005423f80c90cae00a447c8077035e0a5a10dc99b047623aa08fc9ff13ee1c347c340f390c6123415c88a510c6005401380c708fe045410d80f311fa1b0408b80a31a2e383c08f8d4c81e7086c4318027002a031c23f811505721a543408625114a1c7c285825906e218f43af848b122203cc1328d491a2e469c0898ca51a9a1b0c001426584be09947fe856111ed18f66a582c504be1d7a162c8591c49086e38f86bd0466218c38f8737091623f41aa821b0a5503ce46f899b126a2574430863d05fe03cc86d82c491bf0c2c52c88df0e1a058c44248df92a225cc324828721b603ca3afc48b16710ae64318015004e0ae424680c708fe04540458ba085731c7c12c873b057223f459c88df114a218c1e883c1002a008c1e4802700ea01dc063875f0b92170404688591ffa060408b8bb110511d7e013801510c601d406380770e3e096439d82b911fa2ce446f9063022a076c3af88f69223278c4ed870d130523de0148015036221640c08d268573096439b87b30e7623dc15c87b70ca61cdc43180770f0923de1ba83710afa1cdc39d88d710c5239e329837506de00a400a85590abe173c7a648df914a0bc246bc077173122961e88a728e7719a432587b68e3f0f44013871f00e2042238fc73b20da1c7c39d906d06c6099c1308ffd1eed1c7e2858863074a0f0400a808d0f4209847fe871f030202843d083710cfe30fc61e8bf7184204dc8d3485991ee257446b89308e3f0dd41b78d848c5724d44628239122d0c2e18582f912610fa6315899a876f10ac7828519076d0a864be8c3e84b319ac347858110c60e941e08015004e01dc03a82a117861edc42c825915ba0334452871f0d76076c0c08f29117a0fa436588b9011a2da42158d25181d22e6051827e87d30dc430b80a30cfe) (ReplayFast.packedGroup 6 0x3cc11583c9055603fc00680d5056619e43db813b0aea26dc117836f002a0074125829b0dd60a5424a807901ce13ec132809b04ae0d944934257801a0dbc1b8825703c6028c57f83d715b23a9a14ac029003a01cc14a424b81e608ac15580ff001a035415986790f6e04ec125874b0a5a093c00a801d0a4601e2125c0f304560aac00680d5056619e43db813b002a007415c80f500f2092c29142b987820aac079822b001a035415986790f6e0dd41b98f3b0e520dc407f813b0aea26dc1e88f99003a07047998c6d1e6200341b784f7048e3a2a159c82b136d0aae4db800d06de0dc45eb83ab17b508ae337849281ff26dc07f87b70e76194c27340ff86e6003406a83751ece0f244db80f307a20dbc00a801d06e2189434785590f66212c07f849500f208bc14d8231049608aa14dc5e5124d08be006836f06e216c207fc07302bd03ce4db822f06e200341b780f317ae03fc1ba8015003a120424184e700f2196479282650f6d08be1b8800d06de03cc14d8bd701fe03547508a3d0c9e11bc3db889f1d4a145450540f386ea0dc4079848900e608bc09d85750ff508be07f800d06de03cc5dc8489045e1eda079c3ab01e5099600680d507a60f041ba836f0d7e176c2ea819f0abd03ce00a801d00f20f0407f800d01aa0f4c1ba836f17b6099422687b701e63c942af86bf06ad03ce1b7800d17b603fc132844d0f6e005400e807902761b340798a1f08de0da209dc00d02760352132c0ff06de00345ed826504cf003406a836f06e6195422a86c10f6d0996006836f1abe2f6c06a83c106ea04948648eac845f1964273413b8dd21eca07fc00d06de0dc45ec89b707562f72079d14d13e501c6006836f17710036038800c81730fac7b9806b8f960e52006c0ff02762174006806b09161e12035c06b01e602e409d871501fe0dd41b8874f0e9619e40af85790aea0ab437487b682bf287c43d8a2c827704ec0b5806b01e602e40af873d058a04ee03580f30172057c39e813b01fe1c0c431849108f21214440886d110a21c443488650c8613141178683106214fc359415f90c601d403b80ff02be21f4438858d10a1057e07f80f302d214aa08cd1991fe2360a07fc06b01e602e4381837506de03fc22e855f10c618e432c865b02321d3c24684730e0d0466013837506de03fc2af86590cb600544318075019a01ac07980b907a20f041b38f990b8a0aca07fc06b01e602e41b980ff10c6099c08c8bc310ee057c292807511861d2437786eb2132184208cc26710c601ac07980b901fe0f441e08f9906ea0dbc1b9874f0e8e1234239807704ca069c15585591e760462155c1a700d603cc05c87030c721c1a132c3d30782176c196418193b61314524415f90c601d403580f30172099c07f83d107823e6400a802701920604239826504fe218c03a826701fe01ac07980b90e060f041ba836f002a023404e8f650f3a156431c86250d360aac0a9815f09950aae1e880271efd099603580f3017203fc43183a504ce0dbc03a81810a16009c00a80c907a20f047cc853b06ea4514132808d1eca1e747138559113a189418582ed21a20bc2132cc8b184e30620c0c027002a032403580f301720f441e08f990e92060415583d1004e0414035824701e60f0400a808d1eca3bc43ce8e2709ee0992155c3d1004e041408b426790c603fc0148015004e124403b8267030e177c0d542a7806a2892133c8630916124403580f3017219f433c8a8d01fe0f441e08f9907a60dd41b9874b0bb63cec7e58119840a009c00a80cd07a20ae207fc36f06ea3c9432c84270a7601ac07980b906e60dc4431847f090a1d243a78bc30cd63cec30385c50f6e1bac3d8806b10c60e94079837b0f821f542078e2506360c144bb40f380d60dd41b78029002a03fc16f826710c601dc07986591e4a157c15585c5131206aa079c2d902320b7c39f886301fe11b415380770e5a0c4c27280f3054e0f4416c811905be1cb41e4886301fe0dc423684ff04ce0dd42bc8575056e181c001916e86270a9c1e8806b0782136c18982d902320b7c43182a707a21cb41e480ff08da13fc72a4313854e0b6408c82df0e7e218c03b84c90189035e31d80d685bf218c16f81a901fe0a9c431806b05b2046416f8745066a0dc4189825b23960d7415282cf17310c4e1e983c106ea0dbc2ed8f2485bf121407f42d981fe01ac16c8a49090a218a16cc06b01fe218c16c807711de0b7c189826706ea0dbc01483731e4a171432c855f05561154883835c85bf0f44153806b0782136a16cc06b14810a9e07f847f10c5060624b90e301cd03fe07f818105b21cb415342d981fe0b7c0c082d904c2096c17cc32d03510b7e19a82e10e520d8216cc0ff066a0054011801d004e0dc485c835d054a0b744504247848e277c2638a12854f099c30b418180d6098c0c0426587a2009c08283c109aa277c4bb8a13116a3da44aa426387a60f04133825b0bb50606431807701fe42e403581810e5a1aec08c8c12830303fc85c833506ea0dc45cc8579054a0d7207fc06b01fe06043a0874310c601dc12cc84b17310606431807500d60f441e084d50302099412c82ab01fe1d14133807717860f241b88a2f11120d743db82a7054a0afc159827f013a098c2bd88330c22171416c426381fe1d1413383d106e60f241b891b504c5))))) (q (q (q (q (ReplayFast.packedGroup 6 0x452061c0bd00ea031400680d506ea0dc406185750c0e212a061c0c301ae034c43a80b71291030e1b880c504c6034c00680d50e060dd416a80e70c0e1d0c2ba8a31146a28e443a8a070c7618c4410883b018643ec45540d7818a034c00680d50e060dd41b880df01ce181c3a1857501ae28c451a887513a6281c31d86310eb2420a073c2d50fbd037e06f80d7818a034c05e800d01aa1c0c1ba837108fe11b43a286070aea28c451a887501ae27ba06fc0c501a602f400680d507a60f041ba8015004e0dc406680df0baa01dc30385752379037e00680bd01aa01dc06f874304b1037e06280d3001a03541e883c106de0dc43a284d50c0e35846af909d0a36281a062c0bd001a03541e883c106ea0dbc00a802701ce01d406f80c50df61e7479280cd1f3203bc3a180f3822a091c6b040ef86de039c05e80ef018a0d9c0be83751e4a037c3ce86fb01a601dc006837101aa15d4305818d00ea178435d8adf0e0603cc315885b1f0e1a1441080bb107622040c18856818b034c07380bd00ee00341b7837101de03541ba85750c16063403a8015004e007401189f1056e178435d8adf0cda2f0c381837303521ce439b80f30372031c31582671f0e125c08a882108d2355441d84e1018a0c7419341b981ce2f0c077866d001a03541ba81a90e6e0dbc1b885750c161aec32b81db033906a606980e7017a01dc006837101de03541ba85750c1606340d481b903821ff20dcc0f301a6039c05e8077001a0dc407780d506ea15d4305818d0bc21aec56f87030c8a06e442088250cee0b3429541b9801a03543818183125e24641908b428307003406a870303061a0c80a40f381a6039c05e8077001a0dc407780d506ea15d4305818d15be03ca0d4c37101ce03bc00a8027003a008c4f882b1054a003406a83750aea182c1ae40df81ce03bc00a8027003a02f4011837113e2034c03b800d01aa0dd42ba860b031a06a406f89050d7106a6006836f1c7202f403b801503d207bc06f8b4b1b99063605e83a5001a0dbc1b88e671cd20fac20787d10f92137c670809d18ba03fe0938e0e81df00341b780e7017a034c1d2837101de242412f80ff1cce39a41f5840f0fa21f2426f839519c2000404e8afb18b903fe0698a3101fe28d431d80e701de02f403b88e305a21984006836f074a035438183d107820dc40c683430e861cb45038a3909b613247518ead17be0fac20787d70fa21e543e4823f072a19dc0dc832b00aa3f4a0c6c0d301fe039c077890904be02f403b88e3132608e4491818d0bee18420c6c0d3132602f400680d50e920606246816910e903fe07380d3146202f403b88e30df646ea077c0bd00ee00341b78e39005200540f480df0301039e07380ff05f1039e07380ee82df028473340ef817a01d403b800d01aa1c0c1ba836f0f0a0d9c7928a3d129a21e44eb817d0319039e3ce81a881a7034c006836f01de38e2069c0d301ce159405e816f00ee1714794421b817a005401380cf090e031a08fc3d30782195432c85d481df1594073821b01a602f437d800d01aa21dc2d6836f06ea3c944b280750456156431c836702fa01dc38182850b0e29244cd895113b621f4164861902c602ec79b88b10cc603bc41185690e56047a115c00d01aa0f441e0836f06e23e642d6861107a60f241a187430e5a181410882471cd63a8c756823f128e20ba10dc0d30b5a039c486896f06de09aa0e0c8ef0472267a0c1c8f30472268a073c0e701a506060d7800d06de0f5c89490ee81a7159405e80d300ee1faa073c1e9001a03541e983d107820dd41b7818303a6039c0e0822b0bb6415443b91cd043608d43a1892b141e444c117855f0cb2196c21b818112a205fc6f9422f87a60f040f485db001a035443b89891ff908ae0c181d30df625ba0e0c5870305061600680d506de2f445e98f668307159405e800d01aa1c0c1ba836f01ce05bc5e180770df621dc30388ef11d647348e780750c76214431882d310463cdc40181830abe196432d88d3118a02ec18b90d8830716b40f4800d01aa1c0c1b98ffd21321a0435a83111196060c4c4416f92de03fe03b80bc81cf07a406fc0bd00ee0cb205ec0e7001a035407f80df0e7e1cf405e40df81ce0dd41b8816f10e6074c2c486fb02de039c07f89bb001a035437180ff137605bc0e980e706ea0dc4439858906de163c0c28939058e23fc4df83170c76037c4e38683001a035438186771046200c03986b51252127206fc0ff01ce05bc00680d50e5a1cac03980de81ff03fc1d5800d22e9061632d81a11a3d05be07f8015003a07040b784e7075601e479980fd11ce08ac0b781850b2237c45184185830a23aa115c36f001a0dc406a80e702de139c6ae83d107820dd484e86071e4a3e640928ea282df039c00680d50e060dc446789bb1be216344d989af15be1aec84e891b138e1784303832b02de25944df8939168646fc42041c181ce003406a873f0e7a02f400680d501ce1cf439880ff07a20f041b78015003a0dc41d5807909123e641238ea281ff0dbc0068e3281e723ac49582391335039e4db882b0556039c4db800d01aa0f4c1e88015003a009c33486790cfa123c23a87270e661edc42587b30d4201e4117829b038208c419b8f4881cf03cc00680d504560aac07f82b30cf21edc07386ed07e61d2a073c37506e2) (ReplayFast.packedGroup 6 0x1db474b821101ba0f0c1e289711b2e45a46cd40dd80a626b410380dd025638b206ece970422010404681e901ba0c0c2cd83d51e2625c46cc43038c0a45a441e83031b2d037604083cb080a03746cb43f79eca0fac7f787d30f7e3bdc1fb809d19810fde1f58fef0fa21f242fe8f6507d63fbc3e887c909be15943b68e970422014c7c281130fae1fe428d83e71bb2168c6ea8405038a09f43028d891af21b64466413d9fde1f443b687c320263e14027813d102208643c687e887e744cc7ed41b7880a06da1e0c40507810fa625b825e87b702740958cd087a738840018cd087a3014c7c283eb081e1f443b68e5522be3f448c88d94879312e47fa43c1896e16ac12f42bb840e31e215ac2bb056a054449d420b84162b321dbc08304ee081a1cad0b70bcd0dd609a8374870730d44a78c1e86eb30844a78c0e86e7147c28a8c9a830702040c143718b3633cc2288969168a07a42dc436f880a12b449b83e5010209ac2d5845303110da622988e086af168c78e4345a3262012104c209221d0cde6eb82771ba90cb6228825c85730ae470f834f1c1d0c9e365919c8643147c28a8e0c863b028465a431b8a76371a18bc13521290c4e66380a11bb90c466fa820719950c2e65a82071af50c1611483d885f333f40508e6e85e333341038df685db037428342df8e061aac1b186d716590b661f583a720890b4e332866707210b4641a821321e10b360508d0c859300447f142c59c0e377c0e08cc885730d2c8bd42b3880a40ec157cf0904bd0ab666c90c3038a396a155c1111b010a6e1d68f16834b00c41d690e4831b0634490400d801a069214ac00d0ead0a4e00684ce8523003476e41c7801a071a074c00d01d10a260068fd8837f00340df41c3801a070a142c00d10dd077600681dc85030034581427d801a3de213bc00d055d0666006819884eb00346b74273801a3d1a138c00d0d2509ae006900c831f00340c74267801a3e32132c00d1d99098e0068f02834700340d1425f801a0f6a015c00d005509661da8f1884af095c0f4918684af422c3e9909a84a7419c22084248497151451242478b460e9c1f5909b144a1f4429d8eef1e9508fe29a860484733ba475f41c187e2070211ac82f0a8244aa118d0c904fa1b0410684d6845f166c2da422b869a2ae210dc035075a291a0edc83d07b1073e07c82c2838b168c0e241c98a7e44ac83241c58c0e0a220e0cba7106906062a081d5030106e634f82f0836f1bbc4e241a99f423db20c6c3d512a5061e67984511fbe25a20c2c34d0485060e46a845112d20e0c12e41818b760014186824282cb1274082849a82bf20f43a6400b84e209cc005415b838a0b3a09dc6c9227607a4140412d9d963a5208fca6914da0de45354115810a12f44d041058cb22722079ccf3010212cc06e40ef9cda000c67340dd801a02a40208f9d020a3cfc0ac8adb01ba03947ae8291018d039e07780e71ba103be09a81371ae9039e3f18dd50a2a469c06b40df8ee646ba04cc00d096602a47e18f3f129e0f940208f9b09b6026427c8adb2292056206bc8271b9903560938dca81a7255c05240cd801a07240e7802a818b20dc4188825107619dc14c86e481870034508919505d501ae1f5806b105d02f63268449071101c681982cf0ff5017608788ac805301740e8402787ee013c7e88e97027a1e92011d0bf0e9d00564b69067200e036400a401d876241d200ac3290f49003600a8029001a035405e801d00e201dc39884850046061c22e80270355008e01180c3144e191c4ef40c38046190c32089ce80e3008c31c801d0cd202f400680d506de2ee43db8071143e2a3435f84851482190c4eb40718046007405e8647090a275a011c01d001a035401180710e6a1cc44cb4071803a02f400680d5018603143a08729090a094c03840c58046267c062801d0cd202f400680d507a20f041ba836f06e60dc4242848b0cf211e426a898313161d2c4c38415098a3cec333842f1d462f845ef895d0fb61edc34488170276159c2ba8992818b007405e800d01aa0f441e0836f0792122c39f87251316267c242847909aa260c44684ff098a3ac2061c01d092202f2011c0c30686003406a801d0e62031438e80bd1096008a062c01d0c9604b4334800d01aa2a3435f81850b9e160442c40c38186009e00e80bd090a124400a80270bbd030e00e80bd090a122c2488071804e005406683d107821354006836f01e5008e03b815e803b02f40698023003a003406a80d70e8e11cc1b880c307820f4c06285d508fe01c4336909d0dd21edc31c848d0e061c8438340d78186031400680d506ea0dc4303857481a7030c011801d001a03543a786bb0e91030e00e80d3017a264c0618a0700ea0592061c0d3003a264c0c080bc8047007406280d3030a008c4c980c304ea09dc4a482f512d5030e06980230186281c062800d01aa1b141e8836f07923d9c0db866f126e28e44f784e317c5030e0698023001a035439b8a2c8047031400680d5108e1b3a00ec0c5001a03541b8801d0e72211c011815b059e1e12011c00d01aa007439c802304c22e62011c00d01aa007406288890525007605e800d01aa030c39688d701860f04062800d01aa1cb4073872f0cd602f41e8837506de0054011801d004e0dc42ba89f10dd20ab43db811f09aa091c10d8d6100ea)) (q (ReplayFast.packedGroup 6 0x3e7c2d9859303f6179c00381f90c761a2c38280c50d6d08d64138c7a83f720bc3e887c90fae204c1d583eb0ad616744d68f5b0bce13a400341818016024c0c0826b03b731844138c5c8303002c0498687030206f4649418183aa0eac417854103de08d43e987d710d61dfc3ca8755030216d400282430b32167c31f82c10e26431a0dec82718f1042e2b281db0215035686a8e2880f7049c6f4400b80160352013c5270de5002e1f583ab00f608e40058299037a009c1d581fb025202841da8d0d1f260484655429987d60eac03d8239001606f4013823901420fac1d5812900f607ec14c8cf91a1e3bdc3e087d5055a103214ccbc505f106f601383eb075601ec0fd81bd02523a0c1ef8ee504bb04846a641bd804e06f4049812916d106f61f583ab00f600bc04488bb0eca1f0477b851b1cd501ee0178b66804f209c162825d046608e4005c3ab00a63e1401781fb00f60fac1b6882f200e419c03587d1037a199c2b3876d0016009c027829905510b1612e802f07560fac1258302855308643c587890fce116430e84170b421d4212ec82701260aa40f68e1104ba0e62154c02f1fd508e682381210252043c16682390552028418e8f83194108e61668127025208e44138de884730eac4d6800102520fac872809316d20b341d590090fa626b4000810f024e04a409083eb21ca07a43e887c91eb61f5c3fc87bf00aa411c2f082c5066e0df41bf823905be150c12b850b0a4e1b4c3518e0f223238ba19bcd7b1f0634a2166c3ab20121f4c3b18127025204848238f7d03f63d8470780a119a6209c1668f9519550c2e6cf8d471f0639aa16fc37d06fe08e4213853b03123d0a162d14103ea209c18942a981423322135c09305b2319212ec3a707d6095c3648e0f1c3e07dc812423980063332117d02b2009061e0538fa681cf3e0c18540b58b46134a049c0a30756024c05a8f65030e039c083c1231c55039e049822f013a061c1f58b1319a502d611783690127014c05a8f65020e024c07389ad07a9041e05a8f650126039c3b88dd90d0e38ea049c0e7016a09ac04983e504fa3d942d680531f0a024c0408e370d0e0cda073c0b504d6024c259844304b902d605a8e2b0246039c05ac09304d612cc4b68135020e20f4833845700a63e1405a83eb0472350458988271c6d08e62908502845f209c04940b980720822049c0a304720b141d5823900a6024c05c89ad1d0902e63b88e5881270eac154809307ce08e413e80531f0a3952049c3ab012608e472b40938146024c11c80b88127024c11c82c4812720bc3e887c90eda08e42d682a91c6a43f4029896d2026419c85184df026a084422b856501263a147078e81097245a420285090dde17bc70f82b905bd024e41787d10f92137c2b282390b5a014c809821121461db487e87d70f2a1f4c43580931cb239540f9912122d2160c1174239824a04ac217409387c220bc3e887c90eda0eac04585ad01020fac87e80530126137c8518e29042215947168bbb047110be05a8d36882b04ac707432d824a0cb21eacde107aa39c2135c0a304d6362c051826b0222383a1eacf7d1c390f4e6618f7d19d50dc62a28a1c84d709ac41382a8865b0fac20787d70eaa1e543e9877f03de1052135c3eb065a09ac5898d8f07d62c4c48983d084d70fac20787d10eda09ac05a915f02220274653432d865a366404e8371196e1dc46cd43718552020413b8cb700a63e146cb436f9b5644046bc432d821a0cb21b4c09d19821a1c669432d9226061a154c2a91b2a0aa404e891319b10b1e3e8907c84730f048b485a904710aa61548113026236320c3c0b5030d0aa605a81131a2902e61f58b13017109ae05a8d14830f027465141838d6207cc0e440e7816a350a05ccd3f016b0eac051809d016a333c05180b500a63e1405c87e31c3102d605c87b5030602e407380b5013a061c66940b587d6103c3eb87550f2a1f4c3bf80b90306039c67981e9016a027466989690a760b1c66041c18f2a14543eb841281cf060c05c808107d6014c0739013081e084c3e987d110d61db47c2915f1b1e365c6cd8371204d061e46a8075030d039e02980e701723e143f18e5c8307039c05c918107ca02040c184b301e602a44a782891f8613e426d418381ce46041bb823303060f4c0888cb6830702e41f2808b01ce020402981c11f0a060c84d87d30fa221ac3b6915f1752366c6cb826b080a0f04256859b06d1060e05c8d991cc2397409b91a906dd039e21780e70172010480b808b1c223d9446a845112d2060c03a80cb05523eda073c09d0172039c05c842f01160cb46698b9303050cb605c8f6503aa10bc04c808b19e607a41f580530ee2406410883d5065a060c8288bca87ab38841ea8d8e885f02e4343809d01cf3d940738cc081730eac05c43038142334a05cc0b906063f541e844158a820b1e0ea908d000a1664121863f058e0a1c1aa899887a30274669430386060f421fbc79521590f6e0ea90ac87ab42b47f2915e8607014c4b681351f0a044c0958e291296363206ec5a30c122a947a584051b7502e605c80dd040e336405c83d081bb02e406e82c5813a336206ec3e7014602e40298f850d0e3d9404783eb058a380c832827d0fa2464c6c040b987b6028c02989ad07ee0fac28d8fef0f86044c7c280b90fa61f4409a856510d6) (ReplayFast.packedGroup 6 0x461c06ac127021e032e07c80cb1d163e0c6d540cb876a112c48080cb118e068416440c98216018c0948121104e34fa02ac06301ba0eac06a81d70192001c10080a1046601540318127021e001c7b580632012411c3e98ced1b3a2a8c84541d783ae07e6707812700c5075e1d583eb00c6015400380d501923dac04581d71c4226b40f8800121c9075e03190090fa21f241f583e30bc200c412b9187148e3dd436486cb03d207c4213853b0c2a2eec7ff84571eb503260fc80c8838b04a471a40d581aa01540e280a1208e328a0e2c0630242001c0858f19074a1eb42aa821700aa1784045806307d626b400090e503d23d0c5cd843e8217018c0908d391a6a018c01883a707d643940f88d3681ab0484031405580c6015406a80dd824e38aa06ac00704b2018c06a80dd0216049c0878e8f00c60e9c12b8aa31b69042e06a806301cb049c0eb40dd81aa06f403140d5800e018c06a83e31dda14ec06e80e5024e043c7ba8daa81bb001c1f18eed0a76018c09381211eea355206ac063024e042c0e280530c12168c06e83a71f0a03520e2c00700c61824085820114c200c4123410b814233c206ec0530c12168c1d58f8501ba3ac420281c51e960b1c75b40dd8226014c30480070b46180c7c287c30fa204d43b687c901ba3d2c74b84df01520f2c108810a80ab0154413805503f23a7403140cb889603e406541f984b2001a0ebc1211ab506f609481271d3d01ae0f88e2c80ab015403181271c410156064805500d6018c0de810f0242369c7c18d50837b44dc031406b8116018c07f83a700c6095c36586c90d460f8c029800707d620bc0d290071eea01ac3e987d703e2434c11b853b0aca15fc3fc81bd0e362eec4ba850b11650156064805503ad03962d183e304ca039202ac3a700c6095c36486a3144200c426083eb105e06947ba8a470fae1f44869853d0a861fe43e483eb05a6018c15c81210a3e1c6c38c857f00d60e4402a87a70dba1b4a0ebc00319b903261d580c91c6a04f609480628193018c81f87d302421efc0038fc70252109c69f803d01f203240548a0480c7075c82382a9104e024c5fc8063012604f41298c77012607e40fd8c7a84a716b4103413d827a018c050809305760aa404982531f060b62129c1d704a60fac1d382a903f2024c13386c90a4e0ab481b842709b1099e1b9861505720d8c58f8b15164e01dc2458a830b1a2caa129c53b2149075e0fc81d680c70aa4290806301260eac15484ad03f20fac41787d70fa2204c3e4825317fe3024842908e84a716b41f5840704a6081c63d42538ad616741ca8f5a80c7024c1d584e103f20aa4260808b07d6018c6038bff181227344d687d100aa1f247ad82530002289452385430da5094e4e687d70ff20f8c5bb8b7909c200d481b8a25084e10b4214853d0c36226c60586a31022147c5fe87e5069e203c36d871880c7148425680830576101c1f18327126e097c7ac80630872186a0fcc25303f108e625683dd010a099c4ca8fec83f308e402983ab03f20aa404983eb054e0b144b68f85026a04dc63b8c311626253c60d42c59f0a325a153c2390756101415484ad0a42408a11cc09317f202840498bf90472094e41382a88473024c11c81f987560b1402982a907c6022c003809307d63e140fc86091dda2ac42a9854d0d860b345c782a712ea42641298c1a859b15342d1840504ee40ec00f893e854f14ec2aa82a718ed07e60fc82c585520f8c045800701260fac1d582c50c122a941008eed15622efc29d85530a9a1b0c8a78b7b17fe302c84c897520fa147c3e987d1094e1efc3e48001006a0dec1c98bf3084e1092162c00705520b3404982c501ca024c16ccc230222312a072c5a307c60214259894f0152097c1408f3f02b20394070800d03323f0c7e442cd81260aa41668c11021a308a166c3e309660a045fc42c587c612b414080a48583168c30385fa855b024c60841d983b20d4412142a98126314c049812b18950a661f1860706ad09ae2868fcc8473000c6264235802241a210cc5a707d106f62d2911e818b00d460d400b819a27c2003c0070016024c61b4007818a001c0de84c107be3b9410bc09304fd07e604780930149075e0498c5881b3075c30380d918f9075e20491a5047a084418b8db0837b002c0498687189906360928c1e8303209c626413d8126313206cd1a521ed03160058093105e1f4c3df8ef7189a015e4138c52802b0f7c4c04007800e024c0058c56800f001c0c680c500a60eac80981810a8220bc3e980570fa21f2426f856d12da0ca410c878b0fce209483380d90cce01f43b687d70eaa1dfc3f783eb06da146c87e813d08b2187c2518015077a13340eb86a90b5e16647c3800480af20bc3e887c90fae204c3e9886b07560fac2b590a30b3a26b40fd85b322ae0fd42f380570d4e0cac3728815042d063600381810016024c624418187560cb2062c00b012602845fc40078016024c0038c930d0e06f2003c1810016024c16c8007018a314c2a0882f0fa21f243eb875505b208cc00583ab012608d40fc900720ce25b426f82110cce036409a83290ada08643c587e708b2187c00a81d70b3219d44138c77031a31f211ac00b012607e4029919883f3209c0508bfe818b08d464a4007905e1f5c3aa88130fa621ac3e8854107560fac2b5859d135a))) (q (q (ReplayFast.packedGroup 6 0x91c06c4149816a04641238149076e0dbc640414985d2320a05ac1190112052412380a1189e020c0dd8f610ed21e540f68059221a022c2048083048e168c48381d521ee084453e904f016a053475582d3002906ee13b805c8293091c08c8089189e05247b087630fa641e47214149989e028406cc10f1b41022608c824701b2052440c80a105b200dc14d87c70ed60224627414981b2046415d80370a8a0eb414d87c10faa052444b8a1d11a232420a4c3ad0142448c09483ad0142130a06cc1190142091c06c814914fa084440c85a304ca0f7c63889071ccd036608c8059014210242d181bb023e384406c8f610ec61f4c83c8e3681b30aec70881d50b4631d463b851b07da128484b87d70fa21e543e680d88377091c04584090b4606ec0e089071ec208443b1904f0fa641e41378ea4838306ec0ea82bb0116028420480830b462e246388c8319020f7c01f8f4503f6425c0e582d90fa61f5c21387ef0f2a09ac87b86a3208632220ddc08b014210247338bcd04dd046608c81c11c4a06ec54782b28383046444c82a703760464200805f1c4a048c0e08d6a854f046415341f7821e36fa0c0c10f1afd04f60948eac823f021402f83df22aa07dc7a241198376060404080a3027a04641558a8f04ee047c1c083ad006e151414d81d5143a1f141fb8e28855706ec0c0813d02320aac40c8371070333140888cb486e30eb401b85452306287428d8d0a85570f9c13e82ab1996342c1b7c51b23050aae1f69101198a04ac664411f875a330c1b88ce6823306ec1558a8f0302020413b815307e204f405183ad220241943e8876d023200045128a470a76109c14c82b906c6047c09b813f1b05047e1d9811e855704f41c083f106ee44041b782ab1bd10dbe1f8811302560dba1c0c3f1027a06ec2d1818107ce020452d849f00be09f488090650fa21f341c98e030702115c1d5c3b310a90e4e09e83f103020f9c13e90650fa20e4c1d3c12b1c510e4e0dd8401076614420e0c38d1f6606761d9909e827b06ec0c0819d027a2a3c4138392827b028c045813d198e33e467081d503820e4e65d811119d907060518ce107ce09f46768cfb215a251c84b419d837606040ce85a307ce020452d882704ee2a3c24f80a300be07041d2885508ae0e9c5a98dbb07260e043e6878e874f383c0888d9e838302044138277151e0e9c5a98dbb03820e4a1d3c82720bd06760dd8181011604f40ce43939af60f6c6d5438187e204fc28a84f0827b168c1f3808114b600e420081f7027a10041d8839b0f3104f62d183e70102296c01c840100be0ec442a80691792119c09e41f7914e0ec41cd8fba830306ec0fb818107022a3c1c9439587da14543469105074a115c42a4393821e049c65c4181870206040dd81f7151e0c0c1c8c10f024e35e21c0c1bb103206ec0fb8a8f03020e041c4cc21022230ea1c0c3ad006e151450e8c54830306ec0fb81810702043c54781271b550e0641381f6830306040fbc1bb10320e040fb8389006204a466483911a150e260fb838117ee0ba46024371806e0dc21c0c1f70702334a0fbc1bb103207dc1c48393075a0e543e9868d024e38a21cac7bf13ca01ea1c9cc4105d232421c8c545075a28721c4c1f7037604a41c4438d807608da1c4c40107660eb430187d30fa21efc28889e5188507de0dd881903ed0dfe01d837e83ef06ec1c4838d07023a2c7588df303ee1454017913e87030e040dd438d870231d21c4c129037610041d98381186631da1c0c3df009209fa1bfcfb3046d0df61ef81fb114d0db656d877686d346c450e43578c2623721a8c51f0a2a3b3a19bcbeb02262eaa0ddc247037638fa196c8271c8106ee1238dcf048e3354123832d07e206ec8808e3083770ed400a8f93104e14ec7098e231c8234ec0dd83f10f061f5c854432d848e028c62781271c450b6616c8c4e865700c47b087650f8215141c08e4b085634f2194c03107e20eb418b8a0114490c9e5b481a4863b0eb445f431780620eb47794303875a0fc4018824a85f31d943e0829a85bf0b3c1ec42d983da384a169c3df0b4607ec7dc8154859b016c057802a859306fc0f342c78ba60b1613887b885770f8c2598280848f0aec123429787c60a5c32e86cb09b90aee15d80071f06389400381231a790aee0038e25000e0ace0888d92855b0f8c14084b10532181c2a68553229d0aa61e082b2854f04ac712426791821a72098ce25026234f212bc3550a3a2c7a04dc81d0812020c2ff8b91013612ac0054253957e08ec59891711665091e00382399c4a04ac7254237810a02a40154217a2fa17fa0fec063142107ee0428fbb04bd025e04b800b0bfd01860bc80470106018489281b1038603041f941f9903a102481d8047010601840fc8195051600340e180ab014e03041f986371f4e15c479641f98362068429a90b083af26241ae82e1034306c429a869c827b14dc015810b884602ca06acac70afe2b12064c409010617dc061834101a5024e14082951381018e15882cf0f3d01560fe8e2680a7169c106400780aa018c02980c91646001c09480d480a7042c02980931786001c03183ab208e419c22b8121024e45145218f8501ca2e7c67782391c51042e064806301423fa206ec44b0711024e03180550192024c1c68127215d03260fc80c9027a001c031805503ea) (ReplayFast.packedGroup 6 0x3b3c01883ad1ebd0a4614882a79c4a31ac7498e291d1200c48c48f5e854303a4234429191ea400c0aa428d9c4a31ac7498e291d1203860188f5e801f20645e180e1051a003c0448363055a2efc0dcc205014903861468f2f0b4602242008539001e2a3c14683e300be052451b8a5b096212bc84c82990baa0a442ee81b903d20f344ba849f1e360ecc106909f10aa17cc22b8849026a03840e9819b0cbe11d415081ed05560acc64782b9054d0ace09383728557147c15c82a70a2e3232153ce151c66090c78a905a854338947148daf1c5d03862d1800f07c6175420083b3213e17cc2ee8089079a017c01e8a8f1dfe3ccc070865e852312c402f8149095e42641e680a4851b003c1f180890802168c3048eed207602242a983e30a7210042d18ab117861b0c51b89752132083400f8f408383070428f8517228509ee200805f02920ecc034889283772d740dd8b5e84cb0a8c152803d00be23c41e3840102920ecc1324275896a26d2137c40100d20e6c033425391ea1a940d6423b957e03ec506826f04a608ec85d8711166909ce28c90e684df09bc28785191cf909be74085131cf509ae28a8b4684cf2d845af8709163d019e0338fcf057907064928e52801f02247b2800e829b070458a4117956e2ab417a8ab2801f003c08b840100be0524044800f029a168c052808304ea03c41d9806904cb03d4200805f029200f403c8855032603a42cb4117811214e42a9840100be05242e18bc3022e0b2a0fbc011222906ee3828b60822f021408b41918b92171c16281ac83032c1c57a83011659053e5de802a81c302240ca80a501a6020c14880e0828f14642898c911a160c5c758410b96162ba41838afc801f003c13f40f1880203c449940e18106172c006810b0501033e1d18473073d03065688acf0e262ae2023c14722e5003e0708089001e181c067814d051a011c481819100be02940398083029e00ac29480c1223503ee59290bb16c61c2459040e18802017c0a480cf01120a2c5e1814d01c2100405280d301063e9c05380fa829319bc87040e181120a2c5e1890303be01dc0a440cf829a03840dd80e1029a022429c80471786168c0fb82cb067202a40c0844d019d03862d1814d011203840fbc40121d6242a0c0c0a91e7a0422007c05f029a168c200800f01e20602007c089008e10042d1903b00be240c0ef81e500ee215423382bd17ea40c4237800e83db07b431a8b1083db07b41868301160907b657582fb15e5076e2ea85d7078e00320e5c1cd045218020e0c30905ee2bb2070c0470382077c0f280e1057a09ec80e40e180be03820e0c0471dc606c40128177018e03dc7c441bb80be06068b980a481e30d0419e860081d719547a740e1814e119c07880e101d505ce5b08b5d0e1a2c7a0a6c0890302154c0b98401014205342d18609207608045e1811d01ea298a0c0c1730142182404482010bae078c4ec81ad0cae3eac51d40fb808e0bcc07d414d811208040f1814c81f70af4033846701f603aa0aac155155e0cec57b82fd161105ce87c8088829b1824110814c82ab0d0c5778aae829b3f7419a826882933ebc0338854827b04fc66b411f8b46181c40e899081b30364540411980820c7a08bcf3d1ec5036654a8709152d035e22b84ee816b0fc43b687cd1ef64122059c2670581022608c809d0112046406b82bb022e060408b80b501b2046406b80b301123d843b4879503da020c8b284af04ee0aec87580590812075444b90f7074a21540349093021e2eb46e2827308ce052205ac119011202d206cc11701ae046441382bb0112043c6db40d7822e022406b81f70252045a06bc11701ae022408c80d9023e04f40948e00827b01641c6817303da27f47b0412f85ae079a08fc11701b2035c044832b0541036608b80b3011204640508e7b025e03646a541178112314206bc0d70166022408b8f910279045e08b80b3011204642d18409023e38ca06bc119016643ac04484090b462e2c6458c7306fa044c61640b581423852059c2471c7e022608c809d0112046405982bb07220aec1c440b3811202d408c80d7029a02cc094815482f70fb40d240b3875a01646208c210a3623443e887cd10320ecc62180b310a90536050814d103204a470183ed064d05366208125181e036602c838d0766036c034817a81af035c06c814d188205560878d80829b036409481131841036620485a3023e373205ac2470112373a059c3ed2239022608c809d02320284041808901b200bc059814d0169052622285a30c0e20742938155029102d60178545075a287402e810f04ee3692059c0d9023202d404481bb1ec21d8c3e987690f2a07b402c83b310aa119c230806901b6206405084090106241c0ea821120f243dc424815505460d040f38fdd02f6240c30380b31d7600fc01541bb8232022406c80a102520174090810f104e0c2a0a4c05914fa45cc7d380f50cf6127206cc0b51032052408c80b501120eb44f280d90f821f543de87cd00b20284612839518c5052605a88190232022405a81490376209c63b851507da30a405081db00b207541d9885508ae44143fb8795215a31a20ddcc75185e0ec47c9810d183105262608c4d07623e4c08b40d9806e15141d681d5100215941d98bb4816b052405a803701b2053617c8f6081b3046405081490112)) (q (ReplayFast.packedGroup 6 0x17541f1806305b20f0c1e38093012e2dc441e869d0bf21dec165409780b200f420288f508f2122c11a80970a01024e04d8059221a02242d185d5078e101481d803d00f203d40bb81cd044a06c4015883d0ef602fa031c0890b46005c1e685d704020292014cec31a123aac18b8c88802f026c0078089048e005c0498083080a168c81d89c50dea4264690854d0aa6061c13b827e802f02242aa800f0052026c12385a300c6170c0e180c904a201dc00b40638136101400780890b4640ec4e280630dea42640ca809b011215342a981870aaa003c12385a301c6174406082a881c7022404d800f20220f8c20285a32076271437a90991a4215342a9818704fd00a604d800f0112091c07180290127170c5e080928053026c0718059221a020c04485530a9a00f4202800f0b4640ec4e282a90dea174484c819300f203d415281771bb6089401481dd1e99038e04d80e30b8606e40e1c27d0112101400782470b46020413b825f066e09d20dcc0e3032f182405240c98112154c2aa854d0136101400782470b46097c1e084b5019209d2071c0890aa6153404d818701c506560cf8193078e40420c3c5a301020f9c15440e3814a022404d84050b4640ec00789c50dea426455883e31a4209fa060c01704a1026e00780890b46030430380e3040200f40cb85d5077e026c70491cb03ad042e83882350362002c0bb82168137042c03b80c10c0e168c0cb85d5001e042c54280890532038c0dc8059077e40ec1e39043007a080410281870e8e1d3c3748473032a076c13f828b0135065611a865f04a5061e30385a30baa0efc81d83c7208611e433c867d0916047c3748253046a3cc404dc1870135042e04480c1032e0a6407181b90c0e168c40e8059040a17541df903b078e042c0c7c18f04fd042e0dc80c10c0e065c8198059011200f403c80c10c0e168c0cb85d5078e038c085819503863cc2085c059011200f406086070b46065c2ea83bf2076038c40e8247001e07a410283df05e60f1c11a81b1001605dc16080d9107a042a129d1251f59065e044803d01c60304303800f0b4615342a981970ba206e4041840900b20ab4140802b2076094c4e2429185620cd419882de8373022407182010371094e34c8f3d084612fa071c0c10c0e003c04485a3177e175c82a8a8b078e0f9c17c903b00c61ba484c82530326038c1ae82d503ee03dc13f4193807a07940c982cd0b2d094e04480c10c0e168c545903b0bae003c82a82f90dd2426403183c7007a078c071835b049e016c2ff823f801614d40aac0ab1e99038e044800f0182181c2eb905505f220f42d18a8b20761ba484c806307ce0f1c29d91ab177e091c153815504fe02ac14580e281f73cc416d80ab01c7016c0cc40d9874a03d433e9034818302247b280c10112321406c400d81f2111c698849700ee11a4071800d20d5036606c81e9018203ec18341ed9ce6144c73b40fb848e003c15d8bd505e5036606083e3001e022412385a30bba15342a982f7060d03265ca8b8917b20ca45f440c18182030e7b2808881830aac0078089048e168c06183070a5207041b180c107be1eb478c85d50192121407d82d881830aac06083070382030c123800f03d202240bd81850a5208ec1a68b1f01b2172c06480fa81b323d406c86fd03d908ee63581291d2506167398c5f1cce3b8418e40d9869a19c406c81d3030a1e4c3ca87ff0fae1c6c3568ebd20fe3a8a06cc8f5007a06c429a823b01b22c742c18b1a847723d4247848b1f1d03061558363048e003c15580c3060e0b640e08529011201642eb823b0bee36c41a082eb0c4a094c08180c084770b640e0852902062b4c55c870915a1051e0a3910b18fe04cc75e41b38b4606cc427823e820708ec71140fd80560bf40818498818702242a682ab001e168c07e82910ba21714052808308121f7406142cf869a0602148c0fd0dfa02242a985550a760aac007824705220c1c29481c105b20b3c1b1914a859f170c064428d807a40d403c82d513a908ee1468e12845319ac34c8637083e106c24c40fd81121554155800f048e168c11480fd03d217140bd89c516e2102433982cf1b660f6207ec22901fa01dc00782ab048e14a411d82d8858b317c0948e74851b07c462742519d86322475583291a1108a604485530556003c2d1898508f60a9415182510b8a27141ec8409045109460448553200623d4123800f0a76155407e83a505660be42a682ab0b460a3416280a481fb003c17c80890aaa0aac12385a301fa0c248088307081214a40e082d305f60c3407d815b04a10b4e16982d8861b02240078529048e0aac07e83090aaa0bec11dc36304750c262aa81e90b8a067c0bd8b710ce601c2183c2ab01490c068c48e8885fb108415042fb95c63b0a17cc5a3077e170c4e240fd8aa600f44c288f5216a11ec15282a301fa01e400d805903561714182417b9d863224755817b1d9d0bde1408bc112e90bd6641851318fd0bce7128c6b1c5205ec74442d99d9232240998e2e858b0a0479e82c485a72d0459f870516790b1620486fd0d3e0bbc1588227110d0ace5c48bd917d22fac0708bec851b055414642ab801e022412385a30c122a941008ab11516175c1f383e30a76154c03189c50dfa14a40e082910556093c2ff854d0af20a941b042aba2963b0c7648c891d56) (ReplayFast.packedGroup 6 0x155400f86bf0042020c204881d0502016481d81030f764264179842303320c3a010c0a5003f028c0448201048e003c031801700361b1430385a3003e1c8c1ad80211dde17ec7ee853504921d4a010c01b003e091c0078063002e1c8c0b3808904022a9435f86070b4614ec01e81b7138a00a41e780c3074a02fc00d8247001e018c00b87230b46181c4e283cf0052022401e835b06b2080435f9099049e016c11f83d8803f006c30380890402007c7778247001e018c00b86c903c6258429a80b2803f006c303800f0b4606dc0448247001e018c00b803d0a760804552801b0d7e1b2430381e304d2088410f87bb012e0a9c84c801f00ea09fc21e83f2803f0b9c03880fb01b2024a00dc01b003e028c1b1401f848e003c031801700360224060802107c6006c044809b01aa09dc00f8405048e003c03180170d8602242d1854d0b8240ec49f40d59dda0d8a061c7f500e21fec84c82a502ee055406640218112091c0078063002e006c01080c186c6102404185a30c1208041118e091e221804130900f01c206b2010c01b048e003c03180170112026c20280d5007a03f401081df018617248b6832310661ee40d9402181fa00f420280210b92171c08b4021807a168c70480c113ba038c01081b081fb10142d185c1138a1bd47aa40e18b4615342a985c10b9a0aa206ac09b080a006c00780890b4618241008e09007a078c1278f110bfe14d40d540c385ba030c8b68255066a042c1ec40c38b463bbc704835e8137026c05240b19e020a3204dc01b0112168c304820103c6026c77781ad1c123c4204dc08903c600f410086090036091c0078063002e0a448078f11035614d412783d88053056c12483d88037030c00d80150136006c123800f00c6005c04480b107c609dc77681030106055c01440b18136101400d8247001e018c00b80890b4602c401e80fd01060164070910d0236047c2e3827d052a0a0425a82ef0b92077c0f2806300ee05340a3865701aa0c3c180414d928604a45c44147835218dc748911e823f038403b810b0025046e20281910d3a068429a82c7035d045e20285a3035a06bc32b890b004205e410c82ae821721cc313862f0da103f605880a481c7168c163810a81ab172431388730206035456140e191ea1e8c32581ad0da2174c14a40b18036003c04486090402078c4b081ad0a6a23d434e409b81123d940708247001e018c00b809b0f46006c2d180e301fa020c20482bb0526392405885c9023e26c41a881728163091c0078063002e02241f18eed0206020c2d18409052602c207ec01b0112038c1f18eed014902c61f185a30bb202247768247001e018c00b82f301fa07b4058834d0cd617d42f888fb223e28da07ec22b0309038e123800f00c6005c04d87a30036038c08b81e90b9205ec08d852901f9046e0bd82f30f46051c0c2834d164e2cac2c580771629045e0718247001e018c00b809b0f46045c72481030a52070408f8f2281fb070408f817280db01b403b80fc822f0294071c09b03c6022204dc08904b202247b2809a81630d3455e870b1581026e044801b048e003c0318017013617244ec888f0b8e02c42d180e30106102401e91250206064417982bb146e2e2408d8baa813702c400d8247001e018c00b80890b46032407081170106102481d809b020605ec08f81cd1fba17ec2bc82270c4e18bc03086d105760a4c0b98d1d05e9047e8078341067e29f204dc4090106168c0448247001e018c00b88f5108608d483882a30135045e2d1808900360324071c0b10149038600d801481930f9c8bf40c1807a168c77785d9111e27641e3838b0016085a058c01b048e003c03180170112168c30482011dda09a4777888f13b20f1c110809ba01e17ec01e800a80370224123800f00c6005c2d185c10b9a15342a9801b055210144e286f52076426400f88670da1025e5ec91110565006e007824700c6005c2e085cd012e006c0448f650149025e2d18409050207f44e2401b848e003c03180170b8202242e785550a9a14ec2d180a303c609a4110821f201e27141e583cf00360e9403787bb012e026c36180bf041a426479384731ede02c468e8c4e817f2f645f48bed171200c450e409b8a5207040b98ec31d9e3aac64480e11d91025e2aa803d0b9e154c29d80630cd223d404b86c3061e0a9a04bc8f5090a11e40fb82528037173c2e081e30142028c01e80630fea03d47c5801b035623d40384093829a045a031c08b17cd005e00780890b46026c20280170126181c3778e09138a018c0e58525023d024e044809315620d8c00b4093802e0224049806306c5024e00b836301120f1c04d800f05f21bdc33586f52132064c00b85530b8617442a6803d080a168c12785ff0a6a0a7400581ab015628ba031c6090402175a00bc09b002e181c8b040178136024c04182770112018c2d18017079a003c1238097017e0f0c5e081df03ca016488684050b2e06a47d084650bee142204bc09b012602242d18017079a020c13b8097017f09f41654097848e003c04d80930112168c00b83cd00c61824041827705b2172c0d688f5007a0164041888f00160b14081823b069a29ec83b8a788127022400b85a3079a065c031c0890b46005c1e6809b080a40ec2ea85d7078e0f8c0318059221a063c123800f013602242d18017079a)))) (q (q (q (ReplayFast.packedGroup 6 0x25e421816705ca2c7c0b48a648077002c00a85130e0600ec036c8270a5100ee381808900d61b640dd82e100da00ea044c703018101ae381806a80db1c0c12d806b80da099a01dd003108615442eb4015802a39340358015007638a404487b502463502044c0151c5204446cb403b8a3e00ec042c7030a520362035c0151c52049c62a403b81460054726806b002a002c04480851c52025c0938123183602a45cb894f026a38a41a7851f000e093464187d90efa05c407680a10076017c56d80e2812f38a40938c98811300547148127022230c2035c0a3002a38a4093812b192101361d68b3a802b1c0c0058015009a0f8c044806b1c4a0d8c15c809b1eca0c9404c809f0dbe025c0918d4a813f048c6b6409b8e060ae471283e30016026c72886df012e385204dc3e30e06002c6f58cf301361b7c597409b9b8604346b640978e062cbc37f8efd1e1602ca044c04d002a1c0c0058e25069e01ac72886df013e0f8c00582031bd633cc7128089096607fc46c82971bce2b6c3bb8ac1062a2be2044c9d11c4901ae00a89c31c49013e22b85650741013600a87030a521c0c0058e25069e145c04d86df012d0056381800b009a08cc1aa8007002a1b7c0678529009e0d8c5978efd219e41844248a6f21e604e46c8404f8a5208cc0058363165e3bf48308a6f21e646b200ac04f013a0052027c04d06aa005411985130e06002c06c852906c641e43ec877d009e29bc0b8815315b603cc7b2828f15ea02dc6a2404f827204fc65f8cf501e6048c6584015809a08cc289804f000e029400a90790fa61f5c3b187bf0ff201ac05791190d46313c1f1803120b607a42eb90ed218901ae83c87d30ec608cc1aa80a50106001c1f185130e06002c0288c87080601ac1b18c6f022230d41d984b320ea2c5412f847508d6022478585bf16e101ae38180d880a301ac82d4015809a08cc027800b014a022c00a800720f202bc71840158106001c1f183ed0a2631ec7548be52042100c6fc8121021e35946de84b3002a15cc12f404f8e06002c29480cf0dbe06f462c404d818601341f187030016387436f8e0f06c60ae459786ff1dfa3c2c3bc8deb054617547e580d4809b028405180c307c60144381800b01d20134100804f0dfe3bf478591270ef20a8c2ea8fb7189603561a78180809f1b7c027825b17fa0d3c59740cf8a261c0c06a404d87c61c0c36f8513001637ac1f684110fae1fe40278bfd069e1c6435185db15160132027c6df0e0604fc02780e1069e2e12026c59b16c20fb400384110fae204c2f38565009a0674600404da33201340678c4e81d30fb42898c090822466409f87d9009a1df4637834f02e2048c08880ed183e0e0c61a803b1d362b6c5cb80a901c70a1481c8f5281c329dc1b68b2e81870144381800b0a52030a06cc36305722c7a06acb61012e1bfc77e91270df21de41a7834906822c3c340914b01b229d2061c5130e06030c06a40d98272058c454800714ca1ebc23e84890fce2d6440d8b5681ab02fc20a8e84817f028c62c405180a2028407f40af8806019436f83ed0a261f4405785ed0f9a08442b28849205e0e8a028c0bf07c60fb428987030016035406c8a21021e104409387d30ec6416c0f48deb009e32e47c18fe8809f0fb428984110fa21f343b680070dbe1c0c8cc813f009e014453b904909e613d456d8777042a1294333845b165e1fb41a987a881b302fc06a83ed0a2610443e887cd024203640938cec81b305040938dab1f06355206bcf83195103560058127021e03947c18db48193049c74740bf8a261c0c0058529017e030e36f80c196c2449c3bc806d80da452a05fc00b037902f6213903681671de415182cf1f961752057c40300ca144c1fc86df0fae1f442f688130f9a159461583a30776035a055c0071c61029e0038e668137002c728409796c2449c58f401f803e400a049c7ad23561a447b84089964e0de458c4077961e0bfc580407182e601c438b870f16e501c60b98b2f0e162caa037cb5d0b0a2d6a036c6ff0df20a8c312847a80c70fbc872401180220bf2030c66b01d500a6337810480430f8c464401f876a02f200dc07d1e0d005e2d68a86802b43ac426401380163d0a007c0850511002e009801b048e003c031801700161c8c00f86070112168c204881d138a17ec29a803d214e0d72009c0130112007c2d1801b0c0e024a009c01b001e002c00f86070522293c1238089001e018c00b801b0c0e1afc00f800b02ce168c39189c5079e0a4401e85cf0d8a030c037835d00e20a94182400b8052005400d8607012e06d400d86070b460084204903b011201840ef8247001e018c40e80f50b2e005c0148097007a1b14364807700b2020c00985350016029c0364097811201840ef803d048e003c031801700361b1436486070b4619a4399871d04b200840418409103a01642fd859701ea002c29a80af01d2029c22a80770929018601480610042022400d86070b46091c0078063002e032435f86c50d9200f434e8535035e07e413f409381920292030c029048e003c03180170036181c04485a30cd21c7401e8021081220740e685fb0a6a15e40d880611e61008600d85a30112181c01480c9004100a60448f65005101c62a6866d0af2002c84c80ab023900a62d1800f0036181c0db824700c6005c2e685cf0112) (ReplayFast.packedGroup 6 0xc2938e2b0a2a04fc1a58a7513ea2c7a026c51500cd00960068003007600940269079000e1f5c68487951c5e07cc84681d31206048c659404d804a003400d803b000614540038527009a0ecc66a40258076026c0064019800e3002006ce4f0076005c00d8e530006003466b401192e23cfc4168158801b02cc3d08003001a2e041f28527013e08b40088153027a39441098a66802338941f284b301e61b8426d86c11f8602b40088adb22de0404380862100ee1d34244816b14ad004671290f323720222006ce2500ea0f94040803d07f60dac046802513a200f4293807d088e03e47c08baf09b2327c0c484d716a2006400881a70d46127c006849520021c741d28e5101a238fa012c3e5007a02340408527096603cc37084db0d823f0c0568025090a01bc879916f14a60562037d1b902bd00962598fc3004a1114712803d0a4e02d4039819b00de1cd452b8089020205ac03b40b5803200f403c845f091208d43ba87fa816702e43d0409f80be149c06d8401029208c200dc01b1cae006c50c406781be424200dc017013e38d401d8239013e005c03383d1212e1f4400384a10a1a0fb400d8e311c7604fc8c684010b3602d204fc2390076000c04f809b19b1027e11c803b00060fb40c18cd101370fb48d0406f893a126c20c82a080db001c63840678f42005c62680170389007600e801a802f019c00b809f000e3912033c0170076027c03780450eba0ec403383e10f563a5404d91630a5e01b480f409b80ce0f841d88e950f56196428381a7033e38ac8cb8483160201dc18c843516bd01be4138017013e00ec03780a51926425c3e887cd0fae1e5428a83b107da02ec0598399013502ce5f880b3024a3072037c09f002e2fc401d83ed00de14548108e05024235cc059c0b3014901be00b81331c55019e2868e56802f209c033801700de027a067c1251aad01be1f08ee5000e39040928d3a80cf005c022875d00cd01b6235846f00de2cea033c017013e00ec28a83e1114e14ec024806703e604ac6fd8bc700d63962033ce27024a34da00ec5eb09d63f1200bc09f00da0304052803f0eba005c033806d013e00ec1f6801d08ae145420887d10f9a1f5c3ca87d310d615dc62084030136034c09a84f107763be200bc0a50076027c286806707620fb484b87d70fa21e543e680bb002e026e00e8211047a074c8cb84770415019e036809f0076019c01f875d18a5019e05284a10a1a0ec400e8bb508ae159484b87d101363164045806680db027c01d83ed000e033c0368515025240848448dfd005a043c6958fb11af901b6052803f0eba0ec45da803b013e033c0fa812900be454c3b18f6100da043c1bf8d80819f027c003803b07da033c28a8129211200b4087812706ee209c0658d68819f029404f803b02520fb428a9089005a022c41380b31a7d030e0ea8541031503060038c4e817741d489a884880db3d847f38d2e8097020c1d7804b070e0e142ab806c816f3cf4176402b80be107420c838f005502ce1d88bb500be3ccc033844b123e231a036d0eb04f2100c0329075176a40a423584710a5e01b40b2406b87c21eac21d83b11792229c5c080450102036c035812c813f027c41383b5179204c4725409f904e392c0948c5081370fe43e687cf09e228248c54089827e0d2c537407583e63892008c025002100ee01d8e1880c315046fa403b9cba00ec0308e4d000e027403a8e29069638dc1d680890766390a044cb1513ea05845384075800e022471480750696149c75d8ecf06c60eb41d98b14811338dc29f83ad094e104c00080350fa61f443df876d06f6109c66d8e551a820fc47f8812b01f20b0c6c640759c520d2c58f89f51c6e29d41d6815d167601d453240619c9a018401d40719a062edc5da852f1d8d0186413807121860182035c54f00be196442a8115012d0186030808900d5025e02f8471177a068c8cb406b80be0ed4681853b1d7e109c6fd8e5f10aa11c4565819f232d01861da8d030a760f848b180db1cbe37ec0f78dd48077397401d80610f4231da030ce4d007620fc71b403b9c9a209c01d8061014a31541da8bb5104e01ac04b88c7123e240c4724097904e23a2035c51b03ea209c1da812921d23b6c8448dfb005a14ec06e8d7080c3029472688270076022c033806100d5019e02f83b510aa119c23084010736019c2248471133a465c078859680cf0ed4200839b00d21eac46383c504ca03c403340619c9a0ed401f88270076100484f856500be215423384610736036c034808b02fa156c078827b04de03d40e982e3057e0b7404b8c550116241c81082110a160704300839700c2008a04bc54103de0ee477c8efb101232443c087f3000a165409580938c7e3e1c4118f37024a0a1a044c1f31c5101c60038e4280db09c423587450d2e08a412f406b9c0604a4621403b800e3b140948c82802b005428987030076036200ac0150e0601b200fc70316be02240358705003e2d7201dc513002a1c0c005803b0dbe01b4044403b802a1c0c005803b0ef201b400385130126025c5ae807104b609845668a9308861eb486b8b0102fe37fc2c883af1675025e26083770e0623d4421816716020afc1728b1f088629945ab8649017610c43f0875b069e0a1a049c5130e06025c038825b04c22b340498a9321ae2c040bf83151bd9)) (q (ReplayFast.packedGroup 6 0x1004487856f011e021402f83b100ce2154045803f00ae00a604083e11a062edc2ab802b0052045404b4057811e012c05240498092015a05fc0870149025e5e48096810b007c200890f0ade0ec4025800b007e04b41f080a48107002c4138e568097012c0948083104e389a041c1270095015e003832c8097028c0508bf900aa2064051804b0a36007c0508071076a100420880570fa101f609a80e118a9015e2888c548097028c02b401f904e007c025808c80ab028c060404b803e012609580071c4500ee0938e98803f00fc04580550092012c00f81051032012c01d8e55009a336201dc03b0096385a02ac04b0076206400f8edf1db2020c40c803b0096007c76f8e831db234348d786110eda005c3e8824c8097022c01f805500920ec41ef8e950aa2152c01d881900be019c052807d0116044c092812b1b6a012c6ad407d8a3600ec1d883df1d2a029403e80850b8a141a042c22d15ca04ac707821319a101f61d883df1d2a468c02f848308d6466c48a40559032146c01d8611010a005a01dc0550076049c7134055821a00ee09480a3003e00ec64e8f910146063401dc8190146028401d812b17f900ee82c87d101b2315200fc07d103200ec00f85ad00aa09ac20887d30fde21ac0528611002e02fc3818e851d02339429486df027e29d455a8b60817f16b4308801707622edc21380bf0fe23a1a05fc5ad0762340c308853b22ae005a02ac0bf1cb202fc051881900fa0ec402f811f1f1603ac29d8c530b3a395402a902c823f047c05f8fa51ba5047e05f810d8146314a05fc10d025202fa086c12900fa206401d90a90fa2028c62a80d917f103ae02f83b1147d01f600f85ad0142027440c810d0c2209ac208801701d601f40948e8480fb028413584110fa616b400b886b0b6e383a00fc233023e0294119811f00fa206401d85ad0762340c308853b002e1c0c139852908221f4c43585b30d46007a03ec11f0466029440c811f007608cc2d683b11a0614ec30880171cb201f4403411f813a206408f8ad5025243a208fc3b110320274119811f0b5a04a40978e55010702bc041412f90320ec404e81bd023f314c5da85650a3610443eb87d110261f3462c859d0bd2047c62a40838c22005a00ec76d003901960f78ef880930ebc83a84611f220f7c0328403010601241c3411f842202ea080c10107da32b204ccf650131018e018900916ca018a059c031016504767be8cc08237002c66f40f18dde03c208bc037145102e600180b9000e423c73c40ef87e20fb4077410d87de0fb474340538c1a1b2486e85270bb643b454f84d50a62014a085c0071b9d041672b800b1cb104068478cae81fb3df461b40e39efa2fda024c0e3009103ee07e80fa81ff4664000913e81fb12cc25d83e507fe118c290887f155224dc7e0826c81f70f9404083ff08c612b415a81e101e2097c4518341238e054415b853281eb04d409f81e11d7103c6290907a80cf19bc03340af815e0932075cc67015e318a06cc76d027e03644bc904881c70e6c07140e991160382071c3df0aa23d640fd40e187da14344c640159c5e005471440df800e391a06ec00719a9036e683800b1a090366250918c81ab402c3b187d30ed2202c2a090872151034e19783331ff103463f7886b0fe20c6c76b40b987d640f205bc00b07a500ee1f6803a816b00dc5fb40b383e2018a04fc61700161852046c0071c8102260038c3c80e30fc41f68c0480d7001c40c8c4e80930e74850814e808b001c643403b87e2344a012c3ad0275005e00b800d1cfe009402480450076003470f8017004a012473f80071cf20fb404f8d5100d604346d3406b800e39e404f8d510a4e39bc3708427043501260248e828097020405b40499cfe001c73c81251aa201240898da68093017c01c8081120603e405481bf018e098c0974045808a001c3ae8e78804b003400b8025104e1e847374025801a005c63281291d05005e0248017011a003470f802501120f841d7804b00e101260468827004a0124006826b002e02340038e75075e340c29d8bcf00d63a146fd807d83d2141a024c00d002e0234012808907c2012403e8125194901f600680250112023400b803b001a04941f08049173a01ac03e408d8076003470f80170166023405a8e6b013e02e46a340b5800600ec0068e1f002e02cc0468e1507da02d404f809b1626329205cc1231c1d02d604d8ce4813f0ecc29380f9120633cc6988b75175d023670a809f011a3852059c00d082901f68cc800900f902b604d8cce80fb01f45bf822e814f017c1d5409f8006029a046c0071cce026c6714089800e384a03bc8b7201500960068e14802f003400b80251c1e209c0938c5c80cf19b41d0402581fe383c0958c608037026c5fd4017801a00ec70a8c4907da4502006c067013a0094003801b00ce022c1f2803b001a005c28a8e311c7a149c04f822d06ca2b92039d0eb17b1019e03380250076003400d8017014a01cc8ae8c69022230a2039c08301163a34003803d07da12cc28a84110fa61d8c03990eb00ee253c0548f3f028603dc705407780ee31a40918c1480ef3f9c0938d5480eb165c13d406780ce0274012800d002e00ec1f68515189a40846e6407398e201be0938e8880cf029401c82090035009600b8e33001b00940018cdd0076006c00680251cc6) (ReplayFast.packedGroup 6 0xd6002802b025238d4002810f1b1e04847c18d3880071f5c3e888130f9a2b5c00140338002002c107824a805b00146e6402b8146005a006c0a3186d000600680330466000404387a0800300e401580011c5600d402f802d0246011c48180f904c600043144047800204ac6b9402d806a011c0168cf3120603e40cd8bae808f000408340398002001401c82f1001a081c00080071a0a20641748d10807300348c280011bad00ce0008e1b001a43040194035800e00047224033814600aa016c0011a8500ae0008c56801b001471c80018056000441f800c805700040068031040e00b4043803300be00ac40c83b31f1603e40908100805700341d68001001a00b440f8547005500ce000800d006244b405c400d800a000401a8007009e01cc02c808b006600f401c840307660e74233800d00ea011c0908005024e043c09480cb1a350036006804b0001003601c8819000a000401a804f04661784308800d015e38da01cc039000100ce000802d006a013c02c8233000a0154201881907660e7c1ce846108ce015c019806900da01bc3b4876310161f4c83c831100c2358c84380d522a23ccc07c8eb11d76079c171876080df000401a802d000a3d8408781291be6039c694406d82420002019c0051bf23ae428a803280af000401a804f00aa20640fa8233000a1784308800d015e147c0308dfa80ab001c0fa80051bde3d8401981d50ed21e540b68242809f08cc05f404b800a032201cc007000a01ba01ac02d0002001401c803510320ecc02580a120ea39b4077812920f2115c28a87d10f9a0484882830a8097001467081e3007f240c0908ca8807300b40008005062600d440c8039014200fc7364039800a00b46694035805a00be003800502de33da016c08f0002021c429808f0002021c05280011b8200bc0f1802d0002240c00281211a7100be00083f1228200bc016800107e200146ee900b0ec61f4c8a88e1f20161d8c3e980051f4a035483c8e711cd603c4736402f80020fc48a08035007200b45e18001005e00146fa851501fd00be02f83b300ce0fc480587630fa645443b4880b005e00147d28541227e16ec83c850b0d463aec75c80a700d2182c2338f1f053d00e640c802c806b0004043800507ad00b6000800707e24504025401b87ca006a015c0050626081c66140239bda04440918d8701e634ca00dc4b309b5000e2f3804f09e900060018023040e006c0518001013600ac668809b02563362015c09b015a334429f83ad0d1a1f4c1f287bf06f6109c04d83ed03e604440e486a3221232da000c2070146336c1f88abb20ca00043e8876d1fe200ac714812b1ca900ae1d6853f20ca1f4c3df837b084e2c4c1f28e29005607cc0e486a32212365a015cd4f01e6369200dc023005a008c10380030056006c631402b8006008c103802b03c600d403880071626320c4818c1a806b026c5fc402d84661e82015c023075a000c0118207215600ac0168c371e1e1f043ea885e805b01c408b8c428057008c8558207000601c41d68a25005602d2011c003005a005c011809d006a00e403590790fb21df43eb87950a2a0ecc02f8005069644840e9890300f203b40b8813f024632a201ac0051c6d00b600b800520bd000e016803500aa000c40c808d075a23443e9812b0f7e001c82b800119aa044c3e18135000e015c4a58dac80d700147104065800a334a02bc007019d00d6016806b00aa000c01a881901b900d602a88190fc60fc40038b131a7500ae1f88a25081e000401a803700561f4202ac0071032012e0028e3080930014708402d90320152015c76d01223fc41ba4029800a001c7444023800a02aa00fc00500d9005e6268005800a04a400b4005803e00140414017820a0014015804b0116007c00580eb098200b401180590812025c1d8885500ce243c04e8457192e01241f69079026a1f5c42489330f2a08442f98029002e1c0c1aa83570a5209040f4825703a602c2014cc4503aa0e6411e4023800e00a4011402d98ca02746744029800a00ac045801f00161784603802901b5008e002802b003e178404280da800b00140948023000a015c413837700ca0fb428a9089005a049c08780cb1a7d019608288271ca9008e00281290045012607490968047209c6e9800500ae07d400f81050092209c200890f0aca3d843b4880b0f2a1d540ea85410066090c2ca85bb0a1624941a186710d46008a02bc0050252012c4138e16807f01dc83c40339df60ee481040058092015c04e805f0762007c42a845700ce022c01f800501d6041401987d10f9a119c03a807d22e500ce02b809d020a41e462a4005809203ac070801f0802243c2b2802b0bc201943e987d710d61dfc3ca87550256024c0f781d50a82076487b8243047a16ec0028595068e1abc7c3882110461e1c79b821d050e05d401980c281271f443e687d30096012402b809d01d6041428d83b1003e1004487800b18860fb405d85f30732034400b40658092015c04e80eb020a038400f8401121e159483c90a918860ee40f781d50a8204ac0329103101220343c087f30f2e00142ca81d90125041640c804881d7015c413809d18a5038602b809d0096312202bc0570091025e060809d0056037202bc0850096007c04580a500531004487856f00be0ec40338855007e00a2015c01f0092))) (q (q (ReplayFast.packedGroup 6 0x1dbc29f912e8023023c01c8447002200ee00d81110059007e00b8125003d00e600f8123005900de0198035824e00b2019c0a30005009635586b1004900c602080a901a62a9a00ec7cf0039008e00290fd004500761fe801c805f07cc14187910ecd004625980108003000444c402d80023892015c0011c9d00a60008c8a804f0004769402580023b52011c0011da100860008ea0803f000469e401b8002364a00cc0011c29005e0008e4a802b000471f4013800238ca006c0011c9900260008cd6800f0004728400580023af2001cc5100030014000800b000e06f400280010016000c00380a100120eb400688190026005420987d30ec6014200ac0010016145472f40138002002c0878da91f0604846a9400d800a000400580de801300140064007800a00040058003013a3162001c0050006046c00040058012001400383ad016604a47138009000a001c1f78031075a291c21389e90a7606940f480b3002e0284000806300263e8c01385bd0029001e0108008800b005c050805900120fbc000800b000a00c41d680070766100c5da90a1003227a4872853b03d20e2c299801300ba0e3400d4019800e206400283ad001200c400b80a107de0064135840b0fa61efc14d81291bbd00660038819000a005c050800907de011a003c005075a002401880170142021c1f790e5000e040a002c0170142016400483ef0002002c00280071cce20641d984031cda41d4850851520f2115c3e887cd024244146a3838d1b3d005e004808710a6002400b800319e1005e00480870006006400b802300be0ecc7c580f9003e0484652401f80be0ecc0338009006200040458ff71496007a011c017075a0024018801907de000c872800713d207a4671853b03c6223c7c08fe8802f00640048003000a33840f1803f002d006600483ef0006006401883ad227a439200cc009000600140878cbb0242035a00bc003005d0026004809d002d002600c8059005a00241f7800100160eb4015803d018220641d9840322b641d4850840b08ae1f443e6802318aa08dc8828c228033214c00c809d0032028c0018cce803300a4016800907de000c6018bfb075a00940f180191032240c8ad905d17e500960128008805b005c04e801700020f8c00483ef075a27343e887cd018220641d9907508ae315428a80af220a316c61186c90a4e3e0c02180bd182100ae07e80088053028462440178012000400b8233014a3d94001811c802f000400480171eca00040518003016d00660018018802f000c5fc40098012027400b40258006038a010c12700d5002603280038012000c047805f0042021c1d98f8b01f20092004c021000e0024000800b0075009601080090002002c0724021800600047b2802104662aaa010c00300023d9400480030002002c0028c6718f6078c10083ad008a20641d989031932307c1b481250a76325486e801e801300240038003000227343e8876d004a00a41028021009a3f1409a81370056206472a824502323502015ce411c863644122894b1a75008601080071c2e384c06c88191c310096001803d00020094014c02115550096102910e8013023c01080bf004200240008f65000500860148021004a00c400080030402078c1f883ad13d204a4523853b084e00ac07c8f2a80572db401040298002022c1f180030402014c01080250062078c00389e90a760484093888f003e3e041d98d56804b008400181e3000e00140908d39120638c2010c02b0042000c05181e3000e008c4818c4e804730441228c528043008400180a303c6001c4818f83108a31aa010c02b075a000404583e30006080402980a3018220641d9801f0a7627a41b480c4803f000410081e3001625840d6855d11ea113a006c0010016001471d40038006003400f9185001a000c000800b1c0e04ac6f6401f8002002c0028eb502563a3a006c00d011e02fc0109185003e000c04780010016008c6234021804a000c006800707e2023c000800b000a3aa46fc80f50041009600f8003001a000400580051d0e37841748e7080433a3c1a581eb06ca025200fc003000e0fc4000800b000a20646ff8ea9006e00ca00dc12904b9000e00d8f7d000600e4026810b10320e9c701401b8006003401680490426006c40c804e8037001c1f880051d4642a43eb8795216600a2001c003011e003405f400380063df400f804d1baa00040068003004a007c1098007011e002c40c84ad0a4237941a580351afa0c9400d80210b9208b41b18ae0806b0fc409b8a5d1f89009604488190069007e0018f7d0071000e0068005000600240258007000a20643f1802902463572004c01f10320092001c00518ba0014000808b0016023c0038e6701f639b409f85150766017c1f8907923321f4400180090eda1b7c8248e1f0bc61b24293807f0036367a027c0050097013471b4047806200041d689cd13d243943e9853b03d2422c00986c90b7a049c00a4039801a372201acc39009a310a012c00518ba013463b400d8002002c01a800d007204a401283031c0d009601a8039060600d40128039801a00d400080a30016311c022881905d23262006c0351efa00e4006812900f500e601a8f7d006a00e4012c03107e2042c40c8025064244fc0908127021e34947c18d78804b00043068527004900e601a8f7d0019) (ReplayFast.packedGroup 3 0x2c2258ebf000a00a4007c12b0059002e00f8005904e000601a8013001600040198003000a00e401588190fc600b400c8017002a14fc89883450035001601c800506ce12e4054810900821f8c07c8f5d018e00c40168435217a0044007812b004d003e29f800e802314943778748801f00b415c80251651001601c808f1fc2101400783c5129605140a584b90152042402087e3010203e40e780f71eba00c421a8005013e1494377895b0791001681d8597057a016c0e380cd1e1a0742000c00b0022000c0518001005600e40e7842701f2010405480c7010200b4002890300be098c16b82c8800b04ac00280230752)) (q (ReplayFast.packedGroup 2 0x340028001104e001c005881905a20082006c005005a001c109802f00150006000800c800f00dc00c40018002001c01680030022028c00c401180160d2c0f9800b22ce00743c7400b8006002c015400f801e005a005c00f002e00ec04c8038800700d40014005800e000600281290002209c00b40058002) (ReplayFast.packedGroup 0 0x60274004800f005a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29295 : (runProg 6 (evenMask 217) (s29295,get4 s29295 0) p29295).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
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
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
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
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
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
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3962 := (m.poolC true [59] [4, 32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 50] [4] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 50] [4] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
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
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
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
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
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
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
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
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 20] [24] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 29] [24] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [58] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 29] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6211 := (m.poolC false [9, 45] [58] 0 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 20] [58] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 29] [58] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6408 := (m.poolC false [20, 29] [58] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 45] [58] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 54] [58] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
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
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h14 h16 h21 h38 h52 h56 h68 h72 h80 h85 h94 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u78 := (R u14 Z671 14)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s29295 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3799,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1134,Z4650,Z1134,Z1134⟩,⟨(R u101 Z1996 101),Z6892,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2856,(R Z7540 u104 104),Z2856,Z2856⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z4116,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1324,Z5366,Z1324,Z1324⟩,⟨(R u108 Z2261 108),Z7003,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨Z3105,Z7673,Z3105,Z3105⟩⟩,⟨⟨Z656,Z4342,Z656,Z656⟩,⟨Z1507,(R Z5634 u56 56),Z1507,Z1507⟩,⟨Z2430,Z7139,Z2430,Z2430⟩,Z3263⟩,⟨⟨Z896,Z4518,Z896,Z896⟩,⟨(R Z1737 u38 38),(R (R Z6050 u21 21) u85 85),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u52 Z2650 52),Z7314,(R u52 Z2650 52),(R u52 Z2650 52)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3858,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1183,Z4682,Z1183,Z1183⟩,⟨(R u121 Z2106 121),Z6918,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2929 57),(R (R (R Z7578 u21 21) u85 85) u94 94),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u72 (R u68 Z385 68) 72),Z4224,(R u72 (R u68 Z385 68) 72),(R u72 (R u68 Z385 68) 72)⟩,⟨(R u91 Z1378 91),Z5409,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u37 Z2278 37),Z7039,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3155,(R Z7733 u104 104),Z3155,Z3155⟩⟩,⟨⟨(R u16 (R u14 Z682 14) 16),Z4402,(R u16 (R u14 Z682 14) 16),(R u16 (R u14 Z682 14) 16)⟩,⟨(R u27 Z1560 27),Z5735,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u108 Z2462 108),Z7182,(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3293⟩,⟨⟨Z924,Z4550,Z924,Z924⟩,⟨Z1815,(R Z6202 u104 104),Z1815,Z1815⟩,⟨(R Z2722 u21 21),Z7334,(R Z2722 u21 21),(R Z2722 u21 21)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3883,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1226 u8 8) u56 56),(R Z4716 u56 56),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨Z2150,Z6953,Z2150,Z2150⟩,⟨(R u57 Z2951 57),(R (R Z7599 u21 21) u85 85),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z495,Z4260,Z495,Z495⟩,⟨(R u27 Z1395 27),Z5463,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2329,(R (R Z7082 u21 21) u85 85),Z2329,Z2329⟩,⟨Z3187,(R Z7774 u104 104),Z3187,Z3187⟩⟩,⟨⟨Z739,Z4444,Z739,Z739⟩,⟨(R u91 Z1598 91),Z5773,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u52 Z2554 52),(R (R Z7222 u21 21) u85 85),(R u52 Z2554 52),(R u52 Z2554 52)⟩,Z3309⟩,⟨⟨(R u91 Z967 91),Z4585,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1890 101),(R (R Z6416 u21 21) u85 85),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2790,(R Z7374 u104 104),Z2790,Z2790⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4080,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u72 Z1244 72),(R Z5017 u56 56),(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R u108 Z2198 108),Z6976,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7630 u21 21) u85 85),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u91 Z550 91),Z4294,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1427 91),(R Z5538 u56 56),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2382,Z7108,Z2382,Z2382⟩,⟨Z3232,Z7846,Z3232,Z3232⟩⟩,⟨⟨(R u16 (R u14 Z781 14) 16),Z4486,(R u16 (R u14 Z781 14) 16),(R u16 (R u14 Z781 14) 16)⟩,⟨(R (R Z1655 u80 80) u94 94),(R Z5849 u56 56),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨Z2592,Z7251,Z2592,Z2592⟩,Z3372⟩,⟨⟨Z1026,Z4618,Z1026,Z1026⟩,⟨(R u101 Z1938 101),Z6546,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2806,Z7510,Z2806,Z2806⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3813,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z1143 u85 85) u94 94),(R Z4658 u56 56),(R (R Z1143 u85 85) u94 94),(R (R Z1143 u85 85) u94 94)⟩,⟨(R u101 Z2000 101),Z6899,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2889,Z7556,Z2889,Z2889⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z4192,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1331,Z5376,Z1331,Z1331⟩,⟨(R u108 Z2265 108),Z7008,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u57 Z3112 57),(R Z7688 u94 94),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R Z669 u78 78),Z4352,(R Z669 u78 78),(R Z669 u78 78)⟩,⟨Z1511,Z5661,Z1511,Z1511⟩,⟨Z2434,Z7144,Z2434,Z2434⟩,Z3268⟩,⟨⟨Z905,Z4526,Z905,Z905⟩,⟨Z1762,Z6068,Z1762,Z1762⟩,⟨(R u52 Z2657 52),Z7319,(R u52 Z2657 52),(R u52 Z2657 52)⟩,Z3538⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3863,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1195 u85 85),Z4690,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2126,Z6922,Z2126,Z2126⟩,⟨(R u121 Z2933 121),(R (R (R Z7583 u21 21) u85 85) u94 94),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z437 65),Z4234,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u91 Z1382 91),Z5431,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u37 Z2294 37),Z7043,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨Z3172,Z7739,Z3172,Z3172⟩⟩,⟨⟨(R u16 (R u14 Z686 14) 16),Z4410,(R u16 (R u14 Z686 14) 16),(R u16 (R u14 Z686 14) 16)⟩,⟨(R u27 Z1570 27),Z5741,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R (R Z2485 u80 80) u104 104),Z7205,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3297⟩,⟨⟨Z929,Z4562,Z929,Z929⟩,⟨(R u52 Z1821 52),(R (R Z6244 u21 21) u85 85),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u101 Z2738 101),Z7341,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3891,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1232,Z4724,Z1232,Z1232⟩,⟨(R u108 Z2157 108),(R (R Z6959 u21 21) u85 85),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u57 Z2956 57),(R (R Z7604 u21 21) u85 85),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z507 u78 78),Z4270,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u27 Z1399 27),Z5472,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u14 Z2345 14),Z7089,(R u14 Z2345 14),(R u14 Z2345 14)⟩,⟨Z3198,Z7786,Z3198,Z3198⟩⟩,⟨⟨Z765,Z4452,Z765,Z765⟩,⟨(R u16 Z1616 16),Z5778,(R u16 Z1616 16),(R u16 Z1616 16)⟩,⟨Z2566,Z7229,Z2566,Z2566⟩,Z3313⟩,⟨⟨(R u91 Z977 91),Z4594,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1894 101),(R (R Z6430 u21 21) u85 85),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2794,(R (R Z7489 u21 21) u85 85),Z2794,Z2794⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4092,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1249,Z5258,Z1249,Z1249⟩,⟨Z2222,(R Z6982 u94 94),Z2222,Z2222⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7644 u104 104),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u91 Z558 91),Z4302,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1470,Z5588,Z1470,Z1470⟩,⟨Z2394,Z7115,Z2394,Z2394⟩,Z3239⟩,⟨⟨(R u16 (R u14 Z789 14) 16),Z4494,(R u16 (R u14 Z789 14) 16),(R u16 (R u14 Z789 14) 16)⟩,⟨Z1659,(R Z5853 u56 56),Z1659,Z1659⟩,⟨(R u52 Z2598 52),Z7259,(R u52 Z2598 52),(R u52 Z2598 52)⟩,Z3378⟩,⟨⟨Z1095,Z4626,Z1095,Z1095⟩,⟨Z1958,(R Z6572 u104 104),Z1958,Z1958⟩,⟨(R Z2829 u56 56),(R Z7516 u94 94),(R Z2829 u56 56),(R Z2829 u56 56)⟩,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3823,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1148,Z4666,Z1148,Z1148⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R Z6904 u21 21) u85 85),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R (R Z2908 u104 104) u116 116),(R (R Z7568 u21 21) u85 85),(R (R Z2908 u104 104) u116 116),(R (R Z2908 u104 104) u116 116)⟩⟩,⟨⟨(R Z322 u8 8),Z4208,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R Z1355 u94 94),Z5381,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u108 Z2269 108),Z7022,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u121 Z3136 121),(R Z7696 u94 94),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u16 (R u14 Z674 14) 16),Z4360,(R u16 (R u14 Z674 14) 16),(R u16 (R u14 Z674 14) 16)⟩,⟨Z1515,Z5691,Z1515,Z1515⟩,⟨(R u16 Z2439 16),Z7164,(R u16 Z2439 16),(R u16 Z2439 16)⟩,Z3276⟩,⟨⟨Z911,Z4534,Z911,Z911⟩,⟨Z1786,(R (R Z6118 u21 21) u85 85),Z1786,Z1786⟩,⟨(R u52 Z2667 52),(R (R Z7323 u21 21) u85 85),(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3873,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1199,Z4700,Z1199,Z1199⟩,⟨(R Z2139 u44 44),Z6927,(R Z2139 u44 44),(R Z2139 u44 44)⟩,⟨(R u121 Z2940 121),(R (R Z7588 u21 21) u85 85),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z450 65),Z4244,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1387 91),Z5443,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u101 Z2310 101),Z7051,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3178,Z7754,Z3178,Z3178⟩⟩,⟨⟨(R u14 Z690 14),Z4424,(R u14 Z690 14),(R u14 Z690 14)⟩,⟨(R u91 Z1584 91),Z5750,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u121 Z2519 121),Z7212,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3301⟩,⟨⟨Z933,Z4570,Z933,Z933⟩,⟨(R u68 Z1848 68),(R Z6360 u94 94),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2771,(R Z7348 u94 94),Z2771,Z2771⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4060,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1236,Z4732,Z1236,Z1236⟩,⟨Z2161,(R (R (R Z6963 u21 21) u85 85) u104 104),Z2161,Z2161⟩,⟨(R u121 Z2976 121),(R (R (R Z7610 u21 21) u85 85) u104 104),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z511 u78 78),Z4278,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u27 Z1403 27),Z5492,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2367,(R (R (R Z7096 u21 21) u85 85) u94 94),Z2367,Z2367⟩,⟨(R Z3207 u94 94),(R Z7803 u104 104),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨(R Z771 u80 80),Z4460,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u16 Z1623 16),(R Z5783 u56 56),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨Z2584,Z7235,Z2584,Z2584⟩,Z3317⟩,⟨⟨Z985,Z4602,Z985,Z985⟩,⟨(R u101 Z1898 101),(R Z6494 u94 94),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2798,(R (R (R Z7493 u21 21) u85 85) u104 104),Z2798,Z2798⟩,Z3689⟩⟩,⟨⟨⟨(R u72 (R u68 Z178 68) 72),Z4100,(R u72 (R u68 Z178 68) 72),(R u72 (R u68 Z178 68) 72)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5273 u56 56),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2253 108),Z6992,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨Z3052,Z7650,Z3052,Z3052⟩⟩,⟨⟨(R u68 Z593 68),Z4310,(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R (R Z1498 u85 85) u94 94),Z5599,(R (R Z1498 u85 85) u94 94),(R (R Z1498 u85 85) u94 94)⟩,⟨Z2404,(R Z7122 u94 94),Z2404,Z2404⟩,Z3246⟩,⟨⟨(R u16 (R Z802 u8 8) 16),Z4502,(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5869 u56 56),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2633,Z7278,Z2633,Z2633⟩,Z3385⟩,⟨⟨Z1109,(R Z4634 u56 56),Z1109,Z1109⟩,⟨(R u37 Z1962 37),(R Z6618 u104 104),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2837,(R Z7523 u104 104),Z2837,Z2837⟩,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3835,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1170 u21 21),Z4674,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u121 Z2093 121),Z6911,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2915 57),(R (R Z7573 u21 21) u85 85),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u72 Z335 72),Z4216,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R u27 Z1363 27),Z5403,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2273 108),Z7029,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u121 Z3143 121),(R Z7703 u94 94),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u14 Z678 14),Z4380,(R u14 Z678 14),(R u14 Z678 14)⟩,⟨(R u14 Z1519 14),(R Z5721 u56 56),(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨Z2449,(R Z7177 u94 94),Z2449,Z2449⟩,(R Z3288 u56 56)⟩,⟨⟨Z918,Z4542,Z918,Z918⟩,⟨Z1801,(R (R Z6182 u21 21) u85 85),Z1801,Z1801⟩,⟨(R (R u52 Z2673 52) u56 56),(R (R Z7329 u21 21) u85 85),(R (R u52 Z2673 52) u56 56),(R (R u52 Z2673 52) u56 56)⟩,Z3563⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3879,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1206,Z4708,Z1206,Z1206⟩,⟨(R u108 Z2144 108),Z6947,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨Z2946,(R (R Z7594 u21 21) u85 85),Z2946,Z2946⟩⟩,⟨⟨(R u14 Z472 14),Z4252,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨(R u91 Z1391 91),Z5457,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u101 Z2317 101),(R Z7057 u94 94),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3182,Z7761,Z3182,Z3182⟩⟩,⟨⟨(R u16 Z728 16),Z4432,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨(R u91 Z1591 91),Z5767,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2537,(R (R Z7217 u21 21) u85 85),Z2537,Z2537⟩,Z3305⟩,⟨⟨(R u27 Z941 27),Z4578,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1880 37),(R (R (R Z6406 u21 21) u85 85) u94 94),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R Z2778 u38 38),Z7356,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3619⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4070,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1240,Z4988,Z1240,Z1240⟩,⟨(R Z2193 u44 44),(R (R Z6969 u21 21) u85 85),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2980 121),(R (R Z7621 u21 21) u85 85),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u27 Z531 27),Z4286,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1423 91),(R Z5499 u56 56),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2378 u78 78),(R (R Z7101 u21 21) u85 85),(R Z2378 u78 78),(R Z2378 u78 78)⟩,⟨Z3211,Z7834,Z3211,Z3211⟩⟩,⟨⟨(R Z775 u80 80),Z4468,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1641,(R Z5819 u56 56),Z1641,Z1641⟩,⟨(R Z2588 u116 116),(R Z7242 u94 94),(R Z2588 u116 116),(R Z2588 u116 116)⟩,Z3333⟩,⟨⟨(R u52 Z1007 52),Z4610,(R u52 Z1007 52),(R u52 Z1007 52)⟩,⟨(R u101 Z1903 101),Z6536,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2802,(R (R Z7499 u21 21) u85 85),Z2802,Z2802⟩,Z3696⟩⟩,⟨⟨⟨(R u68 Z191 68),(R Z4108 u56 56),(R u68 Z191 68),(R u68 Z191 68)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5316,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2257 108),Z6998,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u108 Z3090 108),Z7657,(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨(R u108 (R u68 Z606 68) 108),Z4324,(R u108 (R u68 Z606 68) 108),(R u108 (R u68 Z606 68) 108)⟩,⟨(R u14 Z1503 14),Z5607,(R u14 Z1503 14),(R u14 Z1503 14)⟩,⟨Z2417,Z7131,Z2417,Z2417⟩,Z3258⟩,⟨⟨(R u65 Z866 65),Z4510,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1726,Z6031,Z1726,Z1726⟩,⟨(R Z2644 u116 116),(R Z7309 u94 94),(R Z2644 u116 116),(R Z2644 u116 116)⟩,Z3437⟩,⟨⟨Z1113,Z4642,Z1113,Z1113⟩,⟨(R u37 Z1972 37),(R (R Z6888 u21 21) u85 85),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2850,Z7529,Z2850,Z2850⟩,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3803,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1137,Z4652,Z1137,Z1137⟩,⟨(R u101 Z1997 101),Z6895,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2857,Z7552,Z2857,Z2857⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z4118,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1328,(R Z5369 u56 56),Z1328,Z1328⟩,⟨(R u108 Z2262 108),Z7004,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u57 Z3106 57),Z7675,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R Z665 u78 78),Z4346,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u14 Z1508 14),Z5636,(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨Z2431,Z7140,Z2431,Z2431⟩,Z3264⟩,⟨⟨Z898,Z4520,Z898,Z898⟩,⟨Z1752,(R (R Z6052 u21 21) u85 85),Z1752,Z1752⟩,⟨(R u52 Z2651 52),Z7315,(R u52 Z2651 52),(R u52 Z2651 52)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3859,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1184,Z4684,Z1184,Z1184⟩,⟨(R u121 Z2109 121),(R (R Z6919 u21 21) u85 85),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2930 121),(R (R (R Z7579 u21 21) u85 85) u94 94),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u72 (R u68 Z391 68) 72),Z4226,(R u72 (R u68 Z391 68) 72),(R u72 (R u68 Z391 68) 72)⟩,⟨(R u91 Z1379 91),(R Z5412 u56 56),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u37 Z2281 37),(R (R Z7040 u21 21) u85 85),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z3158,Z7735,Z3158,Z3158⟩⟩,⟨⟨(R u16 (R u14 Z683 14) 16),Z4404,(R u16 (R u14 Z683 14) 16),(R u16 (R u14 Z683 14) 16)⟩,⟨(R u27 Z1564 27),Z5736,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2464,Z7183,Z2464,Z2464⟩,Z3294⟩,⟨⟨Z925,Z4552,Z925,Z925⟩,⟨Z1817,Z6209,Z1817,Z1817⟩,⟨(R u101 Z2729 101),Z7337,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3884,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z4718 u56 56),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u108 Z2154 108),Z6954,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u57 Z2952 57),(R (R Z7600 u21 21) u85 85),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z499,Z4262,Z499,Z499⟩,⟨(R u27 Z1396 27),Z5467,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2335,Z7083,Z2335,Z2335⟩,⟨Z3192,(R Z7775 u104 104),Z3192,Z3192⟩⟩,⟨⟨Z761,Z4446,Z761,Z761⟩,⟨Z1606,Z5774,Z1606,Z1606⟩,⟨(R u52 Z2555 52),(R (R Z7224 u21 21) u85 85),(R u52 Z2555 52),(R u52 Z2555 52)⟩,Z3310⟩,⟨⟨(R u91 Z970 91),Z4586,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 Z1891 101),(R (R (R Z6418 u21 21) u85 85) u104 104),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2791,(R Z7375 u104 104),Z2791,Z2791⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4084,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1245,Z5020,Z1245,Z1245⟩,⟨(R u108 Z2201 108),Z6977,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7631 u21 21) u85 85),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u91 Z554 91),Z4296,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1429 91),Z5550,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2388,Z7109,Z2388,Z2388⟩,Z3233⟩,⟨⟨(R u16 Z783 16),Z4488,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R (R Z1656 u80 80) u94 94),Z5850,(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨(R Z2593 u116 116),Z7252,(R Z2593 u116 116),(R Z2593 u116 116)⟩,Z3373⟩,⟨⟨(R u68 Z1027 68),Z4620,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R u101 Z1939 101),Z6552,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2821,(R Z7512 u94 94),Z2821,Z2821⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3816,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1144 u85 85),(R Z4660 u56 56),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R (R Z2032 u38 38) u56 56),Z6900,(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,⟨Z2894,Z7558,Z2894,Z2894⟩⟩,⟨⟨(R u72 Z289 72),Z4202,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1347,Z5377,Z1347,Z1347⟩,⟨(R u108 Z2266 108),(R Z7010 u104 104),(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u57 Z3117 57),(R Z7691 u94 94),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z670,(R Z4354 u56 56),Z670,Z670⟩,⟨(R u14 Z1512 14),Z5670,(R u14 Z1512 14),(R u14 Z1512 14)⟩,⟨Z2435,Z7158,Z2435,Z2435⟩,Z3270⟩,⟨⟨Z906,Z4528,Z906,Z906⟩,⟨Z1763,(R Z6070 u104 104),Z1763,Z1763⟩,⟨(R u52 Z2661 52),(R (R Z7320 u21 21) u85 85),(R u52 Z2661 52),(R u52 Z2661 52)⟩,Z3539⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3864,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1196 u85 85),Z4692,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2135,Z6923,Z2135,Z2135⟩,⟨(R u121 Z2934 121),(R (R (R Z7585 u21 21) u85 85) u94 94),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z441 65),Z4236,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1383 91),Z5432,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u37 Z2296 37),Z7047,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨Z3173,Z7740,Z3173,Z3173⟩⟩,⟨⟨(R u16 (R u14 Z687 14) 16),Z4412,(R u16 (R u14 Z687 14) 16),(R u16 (R u14 Z687 14) 16)⟩,⟨(R u27 Z1571 27),(R Z5747 u56 56),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u57 Z2490 57),Z7206,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3298⟩,⟨⟨Z930,Z4564,Z930,Z930⟩,⟨(R u52 Z1824 52),Z6260,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u101 Z2740 101),(R Z7343 u94 94),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3962,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u72 Z1233 72),Z4726,(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨(R u108 Z2158 108),(R (R (R Z6960 u21 21) u85 85) u94 94),(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u121 Z2973 121),(R (R (R Z7606 u21 21) u85 85) u104 104),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z508 u78 78),Z4272,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u27 Z1400 27),(R Z5477 u56 56),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u14 Z2348 14),Z7090,(R u14 Z2348 14),(R u14 Z2348 14)⟩,⟨Z3201,Z7788,Z3201,Z3201⟩⟩,⟨⟨Z766,(R Z4454 u56 56),Z766,Z766⟩,⟨(R u16 Z1620 16),(R Z5779 u56 56),(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨Z2573,(R Z7230 u104 104),Z2573,Z2573⟩,Z3314⟩,⟨⟨(R u91 Z979 91),Z4596,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1895 101),(R (R Z6444 u21 21) u85 85),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2795,(R (R (R Z7490 u21 21) u85 85) u94 94),Z2795,Z2795⟩,Z3645⟩⟩,⟨⟨⟨(R u72 (R u68 Z172 68) 72),Z4094,(R u72 (R u68 Z172 68) 72),(R u72 (R u68 Z172 68) 72)⟩,⟨Z1254,Z5259,Z1254,Z1254⟩,⟨(R u108 Z2250 108),(R Z6983 u94 94),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7646,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z560,Z4304,Z560,Z560⟩,⟨(R (R Z1494 u85 85) u94 94),Z5591,(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨Z2398,Z7116,Z2398,Z2398⟩,Z3240⟩,⟨⟨(R u16 (R u14 Z790 14) 16),Z4496,(R u16 (R u14 Z790 14) 16),(R u16 (R u14 Z790 14) 16)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5854,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u52 Z2600 52),(R Z7266 u104 104),(R u52 Z2600 52),(R u52 Z2600 52)⟩,Z3380⟩,⟨⟨Z1106,Z4628,Z1106,Z1106⟩,⟨(R u37 Z1959 37),Z6580,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R Z2830 u56 56),(R Z7519 u94 94),(R Z2830 u56 56),(R Z2830 u56 56)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3824,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1158,Z4668,Z1158,Z1158⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),(R Z6906 u94 94),(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,⟨(R Z2909 u104 104),(R (R Z7569 u21 21) u85 85),(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R Z323 u8 8),Z4210,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R Z1356 u94 94),(R Z5399 u56 56),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u108 Z2270 108),Z7024,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u121 Z3137 121),(R Z7699 u94 94),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u16 (R u14 Z675 14) 16),Z4364,(R u16 (R u14 Z675 14) 16),(R u16 (R u14 Z675 14) 16)⟩,⟨(R u14 Z1516 14),Z5711,(R u14 Z1516 14),(R u14 Z1516 14)⟩,⟨Z2443,Z7165,Z2443,Z2443⟩,Z3277⟩,⟨⟨Z913,Z4536,Z913,Z913⟩,⟨Z1787,(R (R Z6120 u21 21) u85 85),Z1787,Z1787⟩,⟨(R (R u52 Z2668 52) u56 56),(R (R (R Z7324 u21 21) u85 85) u104 104),(R (R u52 Z2668 52) u56 56),(R (R u52 Z2668 52) u56 56)⟩,Z3548⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3874,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1201,Z4702,Z1201,Z1201⟩,⟨(R Z2140 u44 44),Z6929,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u121 Z2941 121),(R (R (R Z7589 u21 21) u85 85) u104 104),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z455,Z4246,Z455,Z455⟩,⟨(R u91 Z1388 91),Z5444,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z2311 101),Z7052,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3179,Z7756,Z3179,Z3179⟩⟩,⟨⟨(R u14 Z691 14),Z4426,(R u14 Z691 14),(R u14 Z691 14)⟩,⟨(R u91 Z1585 91),Z5751,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u121 Z2525 121),Z7213,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3302⟩,⟨⟨Z934,Z4572,Z934,Z934⟩,⟨(R u108 (R u68 Z1853 68) 108),Z6384,(R u108 (R u68 Z1853 68) 108),(R u108 (R u68 Z1853 68) 108)⟩,⟨(R (R Z2774 u38 38) u56 56),(R Z7350 u94 94),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4062,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u72 Z1237 72),Z4960,(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨Z2162,(R (R Z6965 u21 21) u85 85),Z2162,Z2162⟩,⟨(R u121 Z2977 121),(R (R (R Z7611 u21 21) u85 85) u104 104),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z512,Z4280,Z512,Z512⟩,⟨(R u27 Z1404 27),Z5493,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2369,(R (R Z7097 u21 21) u85 85),Z2369,Z2369⟩,⟨(R Z3208 u94 94),(R Z7805 u104 104),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨(R Z772 u80 80),Z4462,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u16 Z1625 16),(R Z5785 u56 56),(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨Z2585,Z7236,Z2585,Z2585⟩,Z3322⟩,⟨⟨Z989,Z4604,Z989,Z989⟩,⟨(R u101 Z1899 101),(R Z6496 u94 94),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2799,(R (R Z7495 u21 21) u85 85),Z2799,Z2799⟩,Z3690⟩⟩,⟨⟨⟨(R u72 (R u68 Z184 68) 72),Z4102,(R u72 (R u68 Z184 68) 72),(R u72 (R u68 Z184 68) 72)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5276,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2254 108),(R Z6993 u104 104),(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u52 Z3063 52),(R Z7652 u104 104),(R u52 Z3063 52),(R u52 Z3063 52)⟩⟩,⟨⟨(R u108 Z595 108),Z4312,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R Z1499 u85 85),Z5601,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2406,(R Z7123 u94 94),Z2406,Z2406⟩,Z3247⟩,⟨⟨Z830,Z4504,Z830,Z830⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5870 u56 56),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2639,Z7280,Z2639,Z2639⟩,Z3390⟩,⟨⟨Z1110,(R Z4636 u56 56),Z1110,Z1110⟩,⟨(R u37 Z1969 37),Z6884,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2839,Z7525,Z2839,Z2839⟩,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3840,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1173,Z4676,Z1173,Z1173⟩,⟨(R u121 Z2096 121),Z6912,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z2917 57),(R (R Z7575 u21 21) u85 85),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z352,Z4218,Z352,Z352⟩,⟨(R u27 Z1365 27),(R Z5404 u56 56),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2274 108),Z7030,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u121 Z3144 121),(R Z7704 u94 94),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u14 Z679 14),Z4384,(R u14 Z679 14),(R u14 Z679 14)⟩,⟨(R u14 Z1520 14),Z5732,(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨(R u16 Z2450 16),Z7178,(R u16 Z2450 16),(R u16 Z2450 16)⟩,(R Z3290 u56 56)⟩,⟨⟨Z920,Z4544,Z920,Z920⟩,⟨Z1812,(R (R Z6184 u21 21) u85 85),Z1812,Z1812⟩,⟨Z2700,(R (R Z7330 u21 21) u85 85),Z2700,Z2700⟩,Z3564⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3880,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1212,(R Z4710 u56 56),Z1212,Z1212⟩,⟨(R u108 Z2145 108),(R Z6948 u94 94),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u57 Z2947 57),(R (R Z7595 u21 21) u85 85),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z475,Z4254,Z475,Z475⟩,⟨(R u91 Z1392 91),Z5458,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u101 Z2320 101),Z7058,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3183,Z7762,Z3183,Z3183⟩⟩,⟨⟨(R u16 Z729 16),Z4434,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u91 Z1592 91),(R Z5770 u56 56),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2541,(R (R Z7218 u21 21) u85 85),Z2541,Z2541⟩,Z3306⟩,⟨⟨(R u27 Z945 27),Z4580,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1885 37),(R (R (R Z6408 u21 21) u85 85) u94 94),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R (R Z2779 u38 38) u56 56),Z7357,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩,Z3620⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4072,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u72 Z1241 72),Z5003,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R Z2194 u44 44),(R (R Z6970 u21 21) u85 85),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z2981 121),(R (R Z7622 u21 21) u85 85),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u91 Z541 91),Z4288,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1424 91),Z5506,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2379 u78 78),(R (R Z7102 u21 21) u85 85),(R Z2379 u78 78),(R Z2379 u78 78)⟩,⟨Z3213,Z7835,Z3213,Z3213⟩⟩,⟨⟨Z776,Z4470,Z776,Z776⟩,⟨Z1650,(R Z5843 u56 56),Z1650,Z1650⟩,⟨(R Z2589 u116 116),(R Z7246 u94 94),(R Z2589 u116 116),(R Z2589 u116 116)⟩,Z3337⟩,⟨⟨(R Z1010 u4 4),Z4612,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨(R u101 Z1904 101),(R Z6538 u104 104),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2803,(R (R Z7500 u21 21) u85 85),Z2803,Z2803⟩,Z3707⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z4110,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5321,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2258 108),Z6999,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u108 Z3094 108),(R Z7661 u104 104),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R u108 Z607 108),Z4326,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1504,Z5611,Z1504,Z1504⟩,⟨Z2418,Z7132,Z2418,Z2418⟩,Z3259⟩,⟨⟨(R Z878 u85 85),Z4512,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R Z1733 u38 38),Z6032,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R Z2645 u116 116),Z7310,(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3472⟩,⟨⟨Z1114,Z4644,Z1114,Z1114⟩,⟨(R u37 Z1973 37),Z6889,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2853,(R Z7531 u104 104),Z2853,Z2853⟩,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3810,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1140,Z4654,Z1140,Z1140⟩,⟨(R u101 Z1998 101),Z6896,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2858,Z7554,Z2858,Z2858⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z4120,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1329,Z5370,Z1329,Z1329⟩,⟨(R u108 Z2263 108),Z7006,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u57 Z3110 57),Z7676,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R Z666 u78 78),Z4348,(R Z666 u78 78),(R Z666 u78 78)⟩,⟨Z1509,Z5656,Z1509,Z1509⟩,⟨Z2432,Z7142,Z2432,Z2432⟩,Z3265⟩,⟨⟨Z901,Z4522,Z901,Z901⟩,⟨Z1760,(R Z6057 u94 94),Z1760,Z1760⟩,⟨(R u52 Z2655 52),Z7317,(R u52 Z2655 52),(R u52 Z2655 52)⟩,Z3508⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3860,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1193,Z4686,Z1193,Z1193⟩,⟨Z2112,Z6920,Z2112,Z2112⟩,⟨(R u121 Z2931 121),(R (R (R (R Z7580 u21 21) u85 85) u94 94) u104 104),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u104 104),Z4228,(R (R (R u72 Z403 72) u80 80) u104 104),(R (R (R u72 Z403 72) u80 80) u104 104)⟩,⟨(R u91 Z1380 91),Z5415,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u37 Z2287 37),Z7041,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨Z3161,Z7736,Z3161,Z3161⟩⟩,⟨⟨(R u16 (R u14 Z684 14) 16),(R Z4406 u56 56),(R u16 (R u14 Z684 14) 16),(R u16 (R u14 Z684 14) 16)⟩,⟨(R u27 Z1565 27),Z5737,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u108 Z2467 108),(R (R Z7202 u21 21) u85 85),(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3295⟩,⟨⟨Z926,Z4556,Z926,Z926⟩,⟨Z1818,Z6211,Z1818,Z1818⟩,⟨(R u101 Z2732 101),Z7338,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3888,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1228,(R Z4720 u56 56),Z1228,Z1228⟩,⟨(R u108 Z2155 108),Z6956,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u57 Z2953 57),(R (R Z7602 u21 21) u85 85),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z501,Z4264,Z501,Z501⟩,⟨(R u27 Z1397 27),Z5468,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2341,(R Z7084 u94 94),Z2341,Z2341⟩,⟨Z3195,Z7782,Z3195,Z3195⟩⟩,⟨⟨Z763,Z4448,Z763,Z763⟩,⟨(R u16 Z1609 16),(R Z5775 u56 56),(R u16 Z1609 16),(R u16 Z1609 16)⟩,⟨(R u52 Z2557 52),(R (R Z7225 u21 21) u85 85),(R u52 Z2557 52),(R u52 Z2557 52)⟩,Z3311⟩,⟨⟨(R u91 Z971 91),Z4587,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1892 101),(R (R Z6426 u21 21) u85 85),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2792,(R Z7376 u104 104),Z2792,Z2792⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4088,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u72 Z1246 72),(R Z5038 u56 56),(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨(R u108 Z2203 108),Z6979,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7633 u94 94),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u91 Z555 91),(R Z4298 u56 56),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1430 91),(R Z5568 u56 56),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2389,Z7112,Z2389,Z2389⟩,Z3234⟩,⟨⟨(R u16 Z784 16),Z4490,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R Z1657 u80 80),Z5851,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2594,Z7255,Z2594,Z2594⟩,Z3375⟩,⟨⟨(R u68 Z1029 68),Z4622,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R u101 Z1940 101),Z6564,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2824,(R Z7513 u94 94),Z2824,Z2824⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3817,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1145 u85 85) u94 94),Z4662,(R (R Z1145 u85 85) u94 94),(R (R Z1145 u85 85) u94 94)⟩,⟨(R (R Z2033 u8 8) u38 38),Z6901,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨Z2900,Z7560,Z2900,Z2900⟩⟩,⟨⟨(R Z298 u78 78),Z4204,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1353,(R Z5378 u56 56),Z1353,Z1353⟩,⟨(R u108 Z2267 108),(R Z7011 u104 104),(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u57 Z3118 57),(R Z7694 u94 94),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u16 (R u14 Z672 14) 16),(R Z4356 u56 56),(R u16 (R u14 Z672 14) 16),(R u16 (R u14 Z672 14) 16)⟩,⟨Z1513,Z5671,Z1513,Z1513⟩,⟨Z2437,Z7160,Z2437,Z2437⟩,Z3271⟩,⟨⟨Z909,Z4530,Z909,Z909⟩,⟨Z1765,Z6080,Z1765,Z1765⟩,⟨(R u52 Z2662 52),(R (R (R Z7321 u21 21) u85 85) u94 94),(R u52 Z2662 52),(R u52 Z2662 52)⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3866,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1197 u85 85),(R Z4696 u56 56),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2137,(R Z6924 u104 104),Z2137,Z2137⟩,⟨(R u121 Z2935 121),(R (R (R Z7586 u21 21) u85 85) u94 94),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u65 Z443 65),(R Z4238 u56 56),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1384 91),Z5433,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u101 Z2304 101),Z7048,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3174,(R Z7742 u104 104),Z3174,Z3174⟩⟩,⟨⟨(R u14 Z688 14),Z4416,(R u14 Z688 14),(R u14 Z688 14)⟩,⟨(R u27 Z1572 27),(R Z5748 u56 56),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u57 Z2493 57),(R Z7207 u104 104),(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3299⟩,⟨⟨Z931,Z4566,Z931,Z931⟩,⟨(R u52 Z1830 52),(R Z6262 u104 104),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨Z2753,(R Z7344 u94 94),Z2753,Z2753⟩,Z3591⟩⟩,⟨⟨⟨Z88,Z4054,Z88,Z88⟩,⟨Z1234,Z4728,Z1234,Z1234⟩,⟨(R u108 Z2159 108),(R (R Z6961 u21 21) u85 85),(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u121 Z2974 121),(R (R (R Z7607 u21 21) u85 85) u104 104),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z509,Z4274,Z509,Z509⟩,⟨(R u27 Z1401 27),(R Z5490 u56 56),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2350 u38 38),Z7092,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3205,Z7789,Z3205,Z3205⟩⟩,⟨⟨Z768,(R Z4456 u56 56),Z768,Z768⟩,⟨Z1621,Z5780,Z1621,Z1621⟩,⟨Z2574,Z7232,Z2574,Z2574⟩,Z3315⟩,⟨⟨(R u91 Z980 91),Z4598,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1896 101),Z6460,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2796,(R (R Z7491 u21 21) u85 85),Z2796,Z2796⟩,Z3661⟩⟩,⟨⟨⟨(R u72 (R u68 Z173 68) 72),Z4096,(R u72 (R u68 Z173 68) 72),(R u72 (R u68 Z173 68) 72)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5262,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2251 108),(R Z6986 u94 94),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7647,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z565,Z4306,Z565,Z565⟩,⟨(R (R Z1495 u85 85) u94 94),(R Z5594 u56 56),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨Z2401,(R Z7118 u94 94),Z2401,Z2401⟩,Z3241⟩,⟨⟨(R u16 (R u14 Z793 14) 16),(R Z4498 u56 56),(R u16 (R u14 Z793 14) 16),(R u16 (R u14 Z793 14) 16)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5857 u56 56),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u52 Z2604 52),(R Z7270 u104 104),(R u52 Z2604 52),(R u52 Z2604 52)⟩,Z3382⟩,⟨⟨Z1107,Z4630,Z1107,Z1107⟩,⟨(R u37 Z1960 37),Z6584,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R Z2831 u56 56),(R Z7520 u94 94),(R Z2831 u56 56),(R Z2831 u56 56)⟩,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3830,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1168,Z4670,Z1168,Z1168⟩,⟨(R u57 Z2067 57),Z6907,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R (R Z2910 u104 104) u116 116),(R (R (R Z7570 u21 21) u85 85) u104 104),(R (R Z2910 u104 104) u116 116),(R (R Z2910 u104 104) u116 116)⟩⟩,⟨⟨(R Z324 u8 8),Z4212,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1357,Z5401,Z1357,Z1357⟩,⟨(R u108 Z2271 108),Z7025,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u121 Z3138 121),(R Z7700 u94 94),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u14 Z676 14),Z4366,(R u14 Z676 14),(R u14 Z676 14)⟩,⟨(R u14 Z1517 14),(R Z5713 u56 56),(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨(R u16 Z2444 16),(R (R Z7175 u21 21) u85 85),(R u16 Z2444 16),(R u16 Z2444 16)⟩,Z3280⟩,⟨⟨Z914,(R Z4538 u56 56),Z914,Z914⟩,⟨Z1788,Z6134,Z1788,Z1788⟩,⟨(R (R u52 Z2669 52) u56 56),(R (R Z7326 u21 21) u85 85),(R (R u52 Z2669 52) u56 56),(R (R u52 Z2669 52) u56 56)⟩,Z3550⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3875,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1202,Z4704,Z1202,Z1202⟩,⟨(R Z2141 u44 44),Z6930,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u121 Z2942 121),(R (R Z7591 u21 21) u85 85),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z459,Z4248,Z459,Z459⟩,⟨(R u91 Z1389 91),Z5452,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u101 Z2313 101),Z7054,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3180,Z7757,Z3180,Z3180⟩⟩,⟨⟨Z724,Z4428,Z724,Z724⟩,⟨(R u91 Z1586 91),Z5752,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u121 Z2529 121),(R (R Z7215 u21 21) u85 85),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3303⟩,⟨⟨Z935,(R Z4574 u56 56),Z935,Z935⟩,⟨(R u108 (R u68 Z1859 68) 108),(R (R Z6402 u21 21) u85 85),(R u108 (R u68 Z1859 68) 108),(R u108 (R u68 Z1859 68) 108)⟩,⟨(R (R Z2776 u38 38) u56 56),(R Z7351 u94 94),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4066,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1238,Z4980,Z1238,Z1238⟩,⟨Z2168,(R (R Z6966 u21 21) u85 85),Z2168,Z2168⟩,⟨(R u121 Z2978 121),(R (R Z7618 u21 21) u85 85),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u27 Z518 27),Z4282,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1421 91),Z5494,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2376,(R (R Z7098 u21 21) u85 85),Z2376,Z2376⟩,⟨(R Z3209 u94 94),(R Z7807 u104 104),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R Z773 u80 80),Z4464,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u16 Z1626 16),Z5788,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨Z2586,(R Z7238 u94 94),Z2586,Z2586⟩,Z3326⟩,⟨⟨(R u52 Z1002 52),(R Z4606 u56 56),(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R u101 Z1901 101),(R Z6512 u94 94),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2800,(R (R Z7496 u21 21) u85 85),Z2800,Z2800⟩,Z3691⟩⟩,⟨⟨⟨(R u72 (R u68 Z185 68) 72),Z4104,(R u72 (R u68 Z185 68) 72),(R u72 (R u68 Z185 68) 72)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5294 u56 56),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2255 108),Z6995,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u52 Z3070 52),Z7654,(R u52 Z3070 52),(R u52 Z3070 52)⟩⟩,⟨⟨(R u108 (R u68 Z600 68) 108),Z4318,(R u108 (R u68 Z600 68) 108),(R u108 (R u68 Z600 68) 108)⟩,⟨Z1501,(R Z5604 u56 56),Z1501,Z1501⟩,⟨Z2407,(R Z7126 u94 94),Z2407,Z2407⟩,Z3251⟩,⟨⟨(R u1 Z833 1),Z4506,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5871 u56 56),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R Z2641 u116 116),(R (R Z7307 u21 21) u85 85),(R Z2641 u116 116),(R Z2641 u116 116)⟩,Z3432⟩,⟨⟨Z1111,Z4638,Z1111,Z1111⟩,⟨(R u37 Z1970 37),Z6885,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2840,Z7526,Z2840,Z2840⟩,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3841,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1174 u21 21),(R Z4678 u56 56),(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u121 Z2100 121),Z6914,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2924 57),(R (R Z7576 u21 21) u85 85),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R u72 (R u68 Z380 68) 72),Z4220,(R u72 (R u68 Z380 68) 72),(R u72 (R u68 Z380 68) 72)⟩,⟨(R u27 Z1372 27),Z5405,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2275 108),Z7034,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u121 Z3149 121),(R Z7720 u94 94),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u14 Z680 14),Z4388,(R u14 Z680 14),(R u14 Z680 14)⟩,⟨Z1553,Z5733,Z1553,Z1553⟩,⟨(R u16 Z2451 16),Z7179,(R u16 Z2451 16),(R u16 Z2451 16)⟩,Z3291⟩,⟨⟨Z921,Z4546,Z921,Z921⟩,⟨Z1813,Z6188,Z1813,Z1813⟩,⟨(R u37 Z2703 37),(R Z7332 u94 94),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3569⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3881,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z4712 u56 56),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u108 Z2147 108),Z6950,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u57 Z2949 57),(R (R Z7596 u21 21) u85 85),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u14 Z478 14),Z4256,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u91 Z1393 91),Z5461,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u101 Z2322 101),Z7062,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3184,(R Z7770 u104 104),Z3184,Z3184⟩⟩,⟨⟨(R u16 Z732 16),Z4436,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u91 Z1596 91),Z5771,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u52 Z2544 52),(R (R (R Z7219 u21 21) u85 85) u104 104),(R u52 Z2544 52),(R u52 Z2544 52)⟩,Z3307⟩,⟨⟨(R u27 Z954 27),Z4582,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R u37 Z1888 37) u38 38),(R (R Z6410 u21 21) u85 85),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2781,Z7360,Z2781,Z2781⟩,Z3632⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4076,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1242,Z5005,Z1242,Z1242⟩,⟨(R Z2195 u44 44),Z6972,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u121 Z2982 121),(R (R Z7624 u21 21) u85 85),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4290,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1425 91),Z5507,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2380 u78 78),(R (R Z7104 u21 21) u85 85),(R Z2380 u78 78),(R Z2380 u78 78)⟩,⟨Z3214,Z7836,Z3214,Z3214⟩⟩,⟨⟨(R u16 (R u14 Z778 14) 16),Z4472,(R u16 (R u14 Z778 14) 16),(R u16 (R u14 Z778 14) 16)⟩,⟨(R (R Z1653 u80 80) u94 94),(R Z5847 u56 56),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R Z2590 u116 116),Z7248,(R Z2590 u116 116),(R Z2590 u116 116)⟩,Z3339⟩,⟨⟨Z1016,Z4614,Z1016,Z1016⟩,⟨(R u101 Z1936 101),(R Z6540 u104 104),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2804,Z7502,Z2804,Z2804⟩,Z3708⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z4112,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1307,Z5341,Z1307,Z1307⟩,⟨(R u108 Z2259 108),Z7000,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u108 Z3097 108),(R Z7662 u104 104),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨(R u108 (R u68 Z611 68) 108),Z4328,(R u108 (R u68 Z611 68) 108),(R u108 (R u68 Z611 68) 108)⟩,⟨Z1505,Z5615,Z1505,Z1505⟩,⟨Z2427,Z7134,Z2427,Z2427⟩,Z3260⟩,⟨⟨Z883,Z4514,Z883,Z883⟩,⟨(R Z1734 u38 38),Z6048,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2646,Z7311,Z2646,Z2646⟩,Z3475⟩,⟨⟨Z1115,Z4646,Z1115,Z1115⟩,⟨(R u37 Z1974 37),(R Z6890 u94 94),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2854,Z7533,Z2854,Z2854⟩,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3811,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z1142 u85 85) u94 94),Z4656,(R (R Z1142 u85 85) u94 94),(R (R Z1142 u85 85) u94 94)⟩,⟨(R u101 Z1999 101),Z6898,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2887,Z7555,Z2887,Z2887⟩⟩,⟨⟨Z247,Z4190,Z247,Z247⟩,⟨Z1330,Z5372,Z1330,Z1330⟩,⟨(R u108 Z2264 108),Z7007,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u57 Z3111 57),Z7680,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R Z668 u78 78),Z4350,(R Z668 u78 78),(R Z668 u78 78)⟩,⟨(R u14 Z1510 14),(R Z5659 u56 56),(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨Z2433,Z7143,Z2433,Z2433⟩,Z3267⟩,⟨⟨Z903,Z4524,Z903,Z903⟩,⟨Z1761,(R Z6060 u94 94),Z1761,Z1761⟩,⟨(R u52 Z2656 52),Z7318,(R u52 Z2656 52),(R u52 Z2656 52)⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3861,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1194,Z4688,Z1194,Z1194⟩,⟨Z2117,(R Z6921 u94 94),Z2117,Z2117⟩,⟨(R u121 Z2932 121),(R (R (R Z7582 u21 21) u85 85) u94 94),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z434 65),Z4230,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1381 91),Z5417,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u37 Z2291 37),(R Z7042 u94 94),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3166,Z7738,Z3166,Z3166⟩⟩,⟨⟨(R u16 (R u14 Z685 14) 16),(R Z4408 u56 56),(R u16 (R u14 Z685 14) 16),(R u16 (R u14 Z685 14) 16)⟩,⟨(R u27 Z1566 27),(R Z5739 u56 56),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u108 Z2473 108),(R Z7204 u94 94),(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3296⟩,⟨⟨Z927,Z4560,Z927,Z927⟩,⟨Z1819,(R (R Z6242 u21 21) u85 85),Z1819,Z1819⟩,⟨(R u101 Z2734 101),Z7340,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3890,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1229,Z4722,Z1229,Z1229⟩,⟨(R u108 Z2156 108),Z6957,(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u57 Z2954 57),(R (R Z7603 u21 21) u85 85),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z506 u78 78),Z4266,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u27 Z1398 27),Z5470,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u14 Z2342 14),Z7085,(R u14 Z2342 14),(R u14 Z2342 14)⟩,⟨Z3196,Z7784,Z3196,Z3196⟩⟩,⟨⟨Z764,Z4450,Z764,Z764⟩,⟨(R u16 Z1614 16),Z5776,(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨Z2560,Z7228,Z2560,Z2560⟩,Z3312⟩,⟨⟨(R u91 Z973 91),Z4588,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1893 101),(R (R Z6428 u21 21) u85 85),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2793,Z7385,Z2793,Z2793⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4090,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u72 Z1247 72),(R Z5231 u56 56),(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨(R u108 Z2205 108),Z6980,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7643,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u91 Z557 91),(R Z4300 u56 56),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1469 u21 21),Z5587,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2392,Z7113,Z2392,Z2392⟩,Z3236⟩,⟨⟨(R u16 Z787 16),Z4492,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R (R Z1658 u80 80) u94 94),Z5852,(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨(R u52 Z2597 52),(R Z7257 u104 104),(R u52 Z2597 52),(R u52 Z2597 52)⟩,Z3376⟩,⟨⟨(R Z1037 u116 116),Z4624,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u101 Z1941 101),(R Z6570 u104 104),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R Z2827 u56 56),(R (R Z7514 u94 94) u104 104),(R Z2827 u56 56),(R Z2827 u56 56)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3818,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1146 u85 85) u94 94),Z4664,(R (R Z1146 u85 85) u94 94),(R (R Z1146 u85 85) u94 94)⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),Z6903,(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,⟨(R (R Z2906 u104 104) u116 116),(R (R (R Z7567 u21 21) u85 85) u94 94),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨Z300,Z4206,Z300,Z300⟩,⟨(R Z1354 u94 94),Z5379,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u108 Z2268 108),(R Z7015 u104 104),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u121 Z3132 121),(R Z7695 u94 94),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u16 (R u14 Z673 14) 16),Z4358,(R u16 (R u14 Z673 14) 16),(R u16 (R u14 Z673 14) 16)⟩,⟨(R u14 Z1514 14),(R Z5689 u56 56),(R u14 Z1514 14),(R u14 Z1514 14)⟩,⟨Z2438,Z7161,Z2438,Z2438⟩,Z3274⟩,⟨⟨Z910,Z4532,Z910,Z910⟩,⟨Z1773,Z6084,Z1773,Z1773⟩,⟨(R u52 Z2663 52),(R (R Z7322 u21 21) u85 85),(R u52 Z2663 52),(R u52 Z2663 52)⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3868,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1198 u85 85),Z4698,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R Z2138 u44 44),Z6926,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u121 Z2939 121),(R (R (R Z7587 u21 21) u85 85) u94 94),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z447 65),Z4242,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1385 91),Z5441,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u101 Z2307 101),Z7050,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3175,(R Z7746 u104 104),Z3175,Z3175⟩⟩,⟨⟨(R u14 Z689 14),Z4420,(R u14 Z689 14),(R u14 Z689 14)⟩,⟨(R u91 Z1580 91),(R Z5749 u56 56),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u121 Z2516 121),Z7209,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3300⟩,⟨⟨Z932,Z4568,Z932,Z932⟩,⟨(R u108 Z1846 108),(R (R Z6350 u21 21) u85 85),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2762,(R Z7347 u94 94),Z2762,Z2762⟩,Z3593⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4058,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u72 Z1235 72),Z4730,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨Z2160,(R (R Z6962 u21 21) u85 85),Z2160,Z2160⟩,⟨(R u121 Z2975 121),(R (R (R Z7609 u21 21) u85 85) u104 104),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R Z510 u78 78),Z4276,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u27 Z1402 27),Z5491,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2358,(R (R Z7095 u21 21) u85 85),Z2358,Z2358⟩,⟨(R Z3206 u94 94),Z7790,(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨Z770,Z4458,Z770,Z770⟩,⟨(R u16 Z1622 16),Z5782,(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨Z2577,Z7233,Z2577,Z2577⟩,Z3316⟩,⟨⟨(R u91 Z982 91),Z4600,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1897 101),Z6472,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2797,(R (R Z7492 u21 21) u85 85),Z2797,Z2797⟩,Z3663⟩⟩,⟨⟨⟨(R u72 (R u68 Z174 68) 72),Z4098,(R u72 (R u68 Z174 68) 72),(R u72 (R u68 Z174 68) 72)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5264 u56 56),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2252 108),(R Z6990 u94 94),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7649,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R (R Z589 u4 4) u44 44),Z4308,(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,⟨(R Z1496 u94 94),Z5596,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2403,(R Z7119 u94 94),Z2403,Z2403⟩,Z3245⟩,⟨⟨(R u16 Z796 16),(R Z4500 u56 56),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z5863 u56 56),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2632,(R Z7271 u104 104),Z2632,Z2632⟩,Z3384⟩,⟨⟨Z1108,Z4632,Z1108,Z1108⟩,⟨(R u37 Z1961 37),(R Z6612 u104 104),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2834,Z7522,Z2834,Z2834⟩,Z3743⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3833,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1169 u21 21),Z4672,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u57 Z2076 57),Z6908,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R (R Z2911 u104 104) u116 116),(R (R Z7572 u21 21) u85 85),(R (R Z2911 u104 104) u116 116),(R (R Z2911 u104 104) u116 116)⟩⟩,⟨⟨(R u72 Z334 72),Z4214,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R Z1358 u94 94),Z5402,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u108 Z2272 108),Z7028,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u121 Z3142 121),(R Z7702 u94 94),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u14 Z677 14),Z4372,(R u14 Z677 14),(R u14 Z677 14)⟩,⟨Z1518,Z5716,Z1518,Z1518⟩,⟨(R u16 Z2445 16),Z7176,(R u16 Z2445 16),(R u16 Z2445 16)⟩,Z3283⟩,⟨⟨Z916,(R Z4540 u56 56),Z916,Z916⟩,⟨Z1799,Z6136,Z1799,Z1799⟩,⟨(R (R u52 Z2670 52) u56 56),(R (R Z7327 u21 21) u85 85),(R (R u52 Z2670 52) u56 56),(R (R u52 Z2670 52) u56 56)⟩,Z3551⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3876,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1203,Z4706,Z1203,Z1203⟩,⟨(R Z2143 u44 44),(R (R Z6946 u21 21) u85 85),(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨(R u121 Z2945 121),(R (R Z7592 u21 21) u85 85),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u14 Z471 14),Z4250,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨(R u91 Z1390 91),Z5454,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2316 101),(R (R Z7055 u21 21) u85 85),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3181,Z7758,Z3181,Z3181⟩⟩,⟨⟨(R u16 Z726 16),Z4430,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨(R u91 Z1590 91),Z5760,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u121 Z2532 121),(R (R (R Z7216 u21 21) u85 85) u94 94),(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3304⟩,⟨⟨Z936,(R Z4576 u56 56),Z936,Z936⟩,⟨(R u37 Z1879 37),(R (R (R Z6405 u21 21) u85 85) u94 94),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R (R Z2777 u38 38) u56 56),(R Z7354 u104 104),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4068,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u72 Z1239 72),(R Z4987 u56 56),(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨Z2170,(R (R Z6968 u21 21) u85 85),Z2170,Z2170⟩,⟨(R u121 Z2979 121),(R (R Z7620 u21 21) u85 85),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u27 Z522 27),Z4284,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1422 91),Z5496,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2377 u78 78),(R (R (R Z7099 u21 21) u85 85) u104 104),(R Z2377 u78 78),(R Z2377 u78 78)⟩,⟨(R Z3210 u94 94),(R Z7810 u104 104),(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩,⟨⟨(R Z774 u80 80),Z4466,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1628,(R Z5798 u56 56),Z1628,Z1628⟩,⟨Z2587,(R Z7239 u94 94),Z2587,Z2587⟩,Z3331⟩,⟨⟨(R u52 Z1004 52),(R Z4608 u56 56),(R u52 Z1004 52),(R u52 Z1004 52)⟩,⟨(R u101 Z1902 101),Z6534,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2801,(R (R Z7498 u21 21) u85 85),Z2801,Z2801⟩,Z3694⟩⟩,⟨⟨⟨(R u72 (R u68 Z186 68) 72),(R Z4106 u56 56),(R u72 (R u68 Z186 68) 72),(R u72 (R u68 Z186 68) 72)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5309 u56 56),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2256 108),Z6996,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R Z3075 u44 44),Z7655,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R u68 Z605 68),Z4320,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨Z1502,Z5606,Z1502,Z1502⟩,⟨Z2414,Z7128,Z2414,Z2414⟩,Z3257⟩,⟨⟨(R u65 Z859 65),Z4508,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1712,Z6029,Z1712,Z1712⟩,⟨(R Z2642 u116 116),Z7308,(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3433⟩,⟨⟨Z1112,Z4640,Z1112,Z1112⟩,⟨(R u37 Z1971 37),Z6887,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2841,Z7528,Z2841,Z2841⟩,Z3755⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3854,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1181,(R Z4680 u56 56),Z1181,Z1181⟩,⟨(R u121 Z2102 121),Z6915,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2928 57),(R (R Z7577 u21 21) u85 85),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u72 Z382 72),Z4222,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨(R u27 Z1377 27),(R Z5408 u56 56),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2276,Z7037,Z2276,Z2276⟩,⟨(R u121 Z3150 121),(R Z7721 u94 94),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u14 Z681 14),Z4398,(R u14 Z681 14),(R u14 Z681 14)⟩,⟨(R u27 Z1554 27),(R Z5734 u56 56),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u16 Z2455 16),(R Z7180 u104 104),(R u16 Z2455 16),(R u16 Z2455 16)⟩,Z3292⟩,⟨⟨Z922,Z4548,Z922,Z922⟩,⟨Z1814,(R Z6192 u94 94),Z1814,Z1814⟩,⟨(R u37 Z2708 37),Z7333,(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3570⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3882,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z4714 u56 56),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨Z2148,(R Z6951 u104 104),Z2148,Z2148⟩,⟨(R u57 Z2950 57),(R (R (R Z7597 u21 21) u85 85) u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z488,Z4258,Z488,Z488⟩,⟨Z1394,Z5462,Z1394,Z1394⟩,⟨Z2325,Z7066,Z2325,Z2325⟩,⟨Z3186,(R Z7771 u104 104),Z3186,Z3186⟩⟩,⟨⟨(R u16 Z733 16),Z4442,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨(R u91 Z1597 91),Z5772,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u52 Z2553 52),(R (R Z7221 u21 21) u85 85),(R u52 Z2553 52),(R u52 Z2553 52)⟩,Z3308⟩,⟨⟨(R u91 Z964 91),Z4584,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 Z1889 101),(R (R Z6414 u21 21) u85 85),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2784,(R Z7371 u104 104),Z2784,Z2784⟩,Z3633⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4078,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u72 Z1243 72),(R Z5008 u56 56),(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨(R u108 Z2197 108),Z6973,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨Z2998,(R (R Z7625 u21 21) u85 85),Z2998,Z2998⟩⟩,⟨⟨(R u91 Z548 91),Z4292,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1426 91),Z5508,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2381 u78 78),(R (R Z7105 u21 21) u85 85),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3219,Z7840,Z3219,Z3219⟩⟩,⟨⟨(R u16 (R u14 Z780 14) 16),Z4480,(R u16 (R u14 Z780 14) 16),(R u16 (R u14 Z780 14) 16)⟩,⟨(R Z1654 u94 94),(R Z5848 u56 56),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R Z2591 u116 116),(R Z7249 u104 104),(R Z2591 u116 116),(R Z2591 u116 116)⟩,Z3341⟩,⟨⟨(R u68 Z1018 68),Z4616,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R u101 Z1937 101),Z6545,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2805,Z7506,Z2805,Z2805⟩,Z3713⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z4114,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1319,Z5352,Z1319,Z1319⟩,⟨(R u108 Z2260 108),(R Z7001 u104 104),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R Z3100 u116 116),(R Z7664 u104 104),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R u14 Z621 14),Z4332,(R u14 Z621 14),(R u14 Z621 14)⟩,⟨(R u14 Z1506 14),Z5616,(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨Z2429,Z7135,Z2429,Z2429⟩,Z3262⟩,⟨⟨Z894,Z4516,Z894,Z894⟩,⟨(R Z1735 u38 38),(R (R Z6049 u21 21) u85 85),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u52 Z2649 52),(R Z7312 u104 104),(R u52 Z2649 52),(R u52 Z2649 52)⟩,Z3489⟩,⟨⟨Z1133,Z4648,Z1133,Z1133⟩,⟨(R u101 Z1995 101),Z6891,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2855,Z7537,Z2855,Z2855⟩,Z3795⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29295 ok29295)
