import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1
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
private def s37177 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9482770504547611443392) (lf 57349) (lf 57349)) (node (lf 8265006124671624773784) (lf 6862999526919656341528) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 139100905906333) (lf 135800423710734) (lf 139100905906333) (lf 139100905906333)) (node (lf 70925010313249) (lf 792718200033984526) (lf 70925010313249) (lf 70925010313249))) (node (node (lf 7379454317793297612932) (lf 3359035) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 97318121824393) (lf 1144024267119116318) (lf 97318121824393) (lf 97318121824393)) (node (lf 125358554284164) (lf 990882084149420068) (lf 125358554284164) (lf 125358554284164)) (node (lf 13429734148749317144620) (lf 6936768489915630878746) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 10671546515) (lf 3506547) (lf 10671546515) (lf 10671546515)) (node (lf 35737416605737) (lf 1144024268595511348) (lf 35737416605737) (lf 35737416605737)) (node (lf 132506252353743) (lf 76974940848136) (lf 132506252353743) (lf 132506252353743)) (node (lf 1728691) (lf 8707655926492527198244) (lf 1728691) (lf 1728691))) (node (node (lf 121506840682637) (lf 963864887921655852) (lf 121506840682637) (lf 121506840682637)) (node (lf 4362543129) (lf 9372081019704308629600) (lf 4362543129) (lf 4362543129)) (node (lf 16846135515) (lf 9445795890026731372552) (lf 16846135515) (lf 16846135515)) (node (lf 141304224719069) (lf 122059750096976) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 89070240841860) (lf 3195149) (lf 89070240841860) (lf 89070240841860)) (node (lf 29140078338083) (lf 8855401009271242670104) (lf 29140078338083) (lf 29140078338083)) (node (lf 12953575611) (lf 122057803939854) (lf 12953575611) (lf 12953575611)) (node (lf 1013431976714698912) (lf 10737680398) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 43433863667727) (lf 3162443) (lf 43433863667727) (lf 43433863667727)) (node (lf 128654538801314) (lf 9150593959243499175976) (lf 128654538801314) (lf 128654538801314)) (node (lf 14027399305) (lf 990895284127760444) (lf 14027399305) (lf 14027399305)) (node (lf 9298226494919463764140) (lf 8117504225823265783834) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 101715631349897) (lf 3383707) (lf 101715631349897) (lf 101715631349897)) (node (lf 132504104607889) (lf 8855401031261475225664) (lf 132504104607889) (lf 132504104607889)) (node (lf 102157552558725185994768402) (lf 7305604282303086018568) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16443547829) (lf 129753378816036) (lf 16443547829) (lf 16443547829))) (node (node (lf 86441664369572614550798358) (lf 864793392700719162) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 94905178124558541550665754) (lf 846751500763291656) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12839492374438441811996) (lf 8707556834106585333772) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 115457138711704186634616894))) (node (node (node (lf 1543577607) (lf 3162395) (lf 1543577607) (lf 1543577607)) (node (lf 125906229502117) (lf 7084333436405832597532) (lf 125906229502117) (lf 125906229502117)) (node (lf 70922862469153) (lf 891797393312735258) (lf 70922862469153) (lf 70922862469153)) (node (lf 64328745918501) (lf 891816085010481166) (lf 64328745918501) (lf 64328745918501))) (node (node (lf 792721505079361672) (lf 3195229) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 12685025453) (lf 1008916279237279788) (lf 12685025453) (lf 12685025453)) (node (lf 14832771277) (lf 13959299123) (lf 14832771277) (lf 14832771277)) (node (lf 7584194641) (lf 7305703374689027883040) (lf 7584194641) (lf 7584194641))) (node (node (lf 981871590655615122) (lf 1080987063388209219) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1482805) (lf 1117010368754810966) (lf 1482805) (lf 1482805)) (node (lf 5839151175) (lf 7674584199774221926408) (lf 5839151175) (lf 5839151175)) (node (lf 8523849851) (lf 8707854091473201627184) (lf 8523849851) (lf 8523849851))) (node (node (lf 35736342749213) (lf 1117015862554853472) (lf 35736342749213) (lf 35736342749213)) (node (lf 33539064504349) (lf 9127223304) (lf 33539064504349) (lf 33539064504349)) (node (lf 69825364418591) (lf 90169349013516) (lf 69825364418591) (lf 69825364418591)) (lf 70927023808577))) (node (node (node (lf 1188972292462395396) (lf 3260709) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 15503515811) (lf 8855392004271011168284) (lf 15503515811) (lf 15503515811)) (node (lf 141300197630113) (lf 936847139521822752) (lf 141300197630113) (lf 141300197630113)) (node (lf 135255433986214) (lf 1153042459476590606) (lf 135255433986214) (lf 135255433986214))) (node (node (lf 5704491033) (lf 3424615) (lf 5704491033) (lf 5704491033)) (node (lf 130304812884133) (lf 7084387489496965791790) (lf 130304812884133) (lf 130304812884133)) (node (lf 5302181903) (lf 1062971569863491678) (lf 5302181903) (lf 5302181903)) (node (lf 140753663295664) (lf 9445669802431304302624) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 4093911069) (lf 963856091828633628) (lf 4093911069) (lf 4093911069)) (node (lf 1515671) (lf 9150593983432754987092) (lf 1515671) (lf 1515671)) (node (lf 8120967253) (lf 8117459179931387346952) (lf 8120967253) (lf 8120967253)) (node (lf 68727732019261) (lf 8707800060372300988486) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 88521357598865) (lf 8264843990133075312664) (lf 88521357598865) (lf 88521357598865)) (node (lf 95509714816837451367415836) (lf 1112497969007476748) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1843297) (lf 9445624755439914237964) (lf 1843297) (lf 1843297)) (lf 141304359002337)))) (node (node (node (node (lf 155655) (lf 3227907) (lf 155655) (lf 155655)) (node (lf 1335331) (lf 7084387477402337886232) (lf 1335331) (lf 1335331)) (node (lf 9298023808194401632412) (lf 135800692178958) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 70925010214945) (lf 990876586591076366) (lf 70925010214945) (lf 70925010214945))) (node (node (lf 122891) (lf 3309885) (lf 122891) (lf 122891)) (node (lf 101716705222793) (lf 9371954882630858309662) (lf 101716705222793) (lf 101716705222793)) (node (lf 12027664488512300269574) (lf 12013830180) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 132507057873125) (lf 8191147086930162090010) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 14429642887) (lf 3408249) (lf 14429642887) (lf 14429642887)) (node (lf 11216124835161333661736) (lf 9298167918430513791028) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 123709085524113) (lf 738665108095483912) (lf 123709085524113) (lf 123709085524113)) (node (lf 8121131061) (lf 7674737337554715590692) (lf 8121131061) (lf 8121131061))) (node (node (lf 990879889489084556) (lf 1135001673762045996) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12953526453) (lf 9372081032898448162936) (lf 12953526453) (lf 12953526453)) (node (lf 14967070875) (lf 891789696731037708) (lf 14967070875) (lf 14967070875)) (node (lf 139104664527069) (lf 140751448047696) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 2483101701) (lf 3326221) (lf 2483101701) (lf 2483101701)) (node (lf 55528894341157) (lf 9150593950447406153752) (lf 55528894341157) (lf 55528894341157)) (node (lf 12819325103) (lf 1466382) (lf 12819325103) (lf 12819325103)) (node (lf 1153045214430625952) (lf 891802890870751246) (lf 1153045214430625952) (lf 1153045214430625952))) (node (node (lf 9961593105864873598986) (lf 3342667) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1417261) (lf 6862999537914772619308) (lf 1417261) (lf 1417261)) (node (lf 647179) (lf 936857579513495603) (lf 647179) (lf 647179)) (node (lf 7584145455) (lf 8707854079378573721626) (lf 7584145455) (lf 7584145455))) (node (node (lf 101165338640520) (lf 3539327) (lf 101165338640520) (lf 101165338640520)) (node (lf 8855301943827497320592) (lf 9150593972437638709312) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14698602707) (lf 84671522357256) (lf 14698602707) (lf 14698602707)) (node (lf 974951) (lf 8707709976285125509168) (lf 974951) (lf 974951))) (node (node (lf 105014166282395) (lf 1116998270368809024) (lf 105014166282395) (lf 105014166282395)) (node (lf 16845873339) (lf 891787500996575240) (lf 16845873339) (lf 16845873339)) (node (lf 123709890928797) (lf 7674566187574735667212) (lf 123709890928797) (lf 123709890928797)) (lf 1153061709118619870))) (node (node (node (lf 2617368583) (lf 3326235) (lf 2617368583) (lf 2617368583)) (node (lf 8412490009117514285188) (lf 8264952078723155656732) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 96718788228421268019740704) (lf 936833392875012122) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 15369789605) (lf 990900775847247886) (lf 15369789605) (lf 15369789605))) (node (node (lf 936845490254913672) (lf 3342685) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 11611185293) (lf 8855392013067104190508) (lf 11611185293) (lf 11611185293)) (node (lf 1941709) (lf 1062963873282097232) (lf 1941709) (lf 1941709)) (node (lf 7583965233) (lf 96767761055776) (lf 7583965233) (lf 7583965233))) (node (node (lf 1286173) (lf 774702708455473176) (lf 1286173) (lf 1286173)) (node (lf 103916265447589) (lf 1135030264822464608) (lf 103916265447589) (lf 103916265447589)) (node (lf 122609976631447) (lf 8707601867903835865096) (lf 122609976631447) (lf 122609976631447)) (node (lf 17114833147) (lf 140749300564016) (lf 17114833147) (lf 17114833147))) (node (node (lf 53330676293663) (lf 1117024658647875696) (lf 53330676293663) (lf 53330676293663)) (node (lf 68723570860061) (lf 1062947927477813256) (lf 68723570860061) (lf 68723570860061)) (node (lf 123710025195735) (lf 7674638245168773726220) (lf 123710025195735) (lf 123710025195735)) (lf 70926889590897))) (node (node (node (lf 110511187370119) (lf 3178801) (lf 110511187370119) (lf 110511187370119)) (node (lf 8486285992611741450374) (lf 8855446047466539712540) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 9445602264933595480224) (lf 10737836064) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 16846266603) (lf 17180917774) (lf 16846266603) (lf 16846266603))) (node (node (lf 10182981059645553180690) (lf 3244397) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 1433647) (lf 8265105211006091182126) (lf 1433647) (lf 1433647)) (node (lf 14027448519) (lf 17181335680) (lf 14027448519) (lf 14027448519)) (node (lf 2056437) (lf 9445723845626832846880) (lf 2056437) (lf 2056437))) (node (node (lf 51131384602653) (lf 109961767157790) (lf 51131384602653) (lf 51131384602653)) (node (lf 1466519) (lf 9371954913417183887446) (lf 1466519) (lf 1466519)) (node (lf 1549291054145634328) (lf 9445624753240890982408) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 68727329366109) (lf 8707854103567829532742) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 123708011454623) (lf 6641539518842936737816) (lf 123708011454623) (lf 123708011454623)) (node (lf 103916399665325) (lf 999897532962947084) (lf 103916399665325) (lf 103916399665325)) (node (lf 53332690051105) (lf 8707800028486463782924) (lf 53332690051105) (lf 53332690051105)) (lf 141304358772929)))) (node (node (node (node (lf 548883) (lf 3383707) (lf 548883) (lf 548883)) (node (lf 1351843) (lf 1008916277895102488) (lf 1351843) (lf 1351843)) (node (lf 4362592315) (lf 135802302988302) (lf 4362592315) (lf 4362592315)) (node (lf 141302345490641) (lf 1153006175592333326) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 1206988890263601156) (lf 3440961) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 828755251310133384) (lf 8264952085320225423400) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1035945575865450695) (lf 1153019921904435236) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 132507057823917) (lf 8117414153830718210074) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 204823) (lf 3539321) (lf 204823) (lf 204823)) (node (lf 106114751783057) (lf 9298023806540972556346) (lf 106114751783057) (lf 106114751783057)) (node (lf 8265082710607389065360) (lf 936823494652575752) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16980582645) (lf 8117504231320823922724) (lf 16980582645) (lf 16980582645))) (node (node (lf 1302559) (lf 963865987433283630) (lf 1302559) (lf 1302559)) (node (lf 12953526441) (lf 806229004821676040) (lf 12953526441) (lf 12953526441)) (node (lf 68725718605853) (lf 1062926485121253388) (lf 68725718605853) (lf 68725718605853)) (node (lf 9445872513900345131228) (lf 9445732885811436437596) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 9463472261) (lf 3260687) (lf 9463472261) (lf 9463472261)) (node (lf 88255274414894044227608580) (lf 6641539521041959993372) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 17114325167) (lf 135805524606990) (lf 17114325167) (lf 17114325167)) (node (lf 15772459235) (lf 11006148622) (lf 15772459235) (lf 15772459235))) (node (node (lf 114908697043081) (lf 3260753) (lf 114908697043081) (lf 114908697043081)) (node (lf 33538393350157) (lf 9150395803058917769260) (lf 33538393350157) (lf 33538393350157)) (node (lf 1695949) (lf 999907980940656710) (lf 1695949) (lf 1695949)) (node (lf 8523669551) (lf 129752707727386) (lf 8523669551) (lf 8523669551))) (node (node (lf 17044376608787) (lf 131951059927051) (lf 17044376608787) (lf 17044376608787)) (node (lf 434227) (lf 9298239982621621616704) (lf 434227) (lf 434227)) (node (lf 6241820755) (lf 6936696422425988169736) (lf 6241820755) (lf 6241820755)) (node (lf 2023655) (lf 108863462883376) (lf 2023655) (lf 2023655))) (node (node (lf 122608365592731) (lf 123158725263456) (lf 122608365592731) (lf 122608365592731)) (node (lf 16845856923) (lf 990866690986631176) (lf 16845856923) (lf 16845856923)) (node (lf 8265136760400524181660) (lf 8707583855704349605900) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 1148555360443547838))) (node (node (node (lf 13355786375) (lf 3211553) (lf 13355786375) (lf 13355786375)) (node (lf 3154452519) (lf 8265006121918684200988) (lf 3154452519) (lf 3154452519)) (node (lf 106115691323553) (lf 1062947928685772826) (lf 106115691323553) (lf 106115691323553)) (node (lf 16443547813) (lf 1153030364848504846) (lf 16443547813) (lf 16443547813))) (node (node (lf 221203) (lf 3318163) (lf 221203) (lf 221203)) (node (lf 15906218125) (lf 9150593961442522431532) (lf 15906218125) (lf 15906218125)) (node (lf 15906480269) (lf 999920075568562268) (lf 15906480269) (lf 15906480269)) (node (lf 70926083956785) (lf 103364830920736) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 51129505521691) (lf 109961364504600) (lf 51129505521691) (lf 51129505521691)) (node (lf 1098981675520925874) (lf 1135039060915486832) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 1108003719927611542) (lf 8191147077034557440008) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 17114816747) (lf 120958896275516) (lf 17114816747) (lf 17114816747))) (node (node (lf 10625612834976808796184) (lf 1144050654458658936) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 35738221912093) (lf 806232303625043980) (lf 35738221912093) (lf 35738221912093)) (node (lf 140202833862863) (lf 7305757406889440149516) (lf 140202833862863) (lf 140202833862863)) (lf 70926889525313))) (node (node (node (lf 110511187370117) (lf 3375413) (lf 110511187370117) (lf 110511187370117)) (node (lf 26940786647049) (lf 9372026939125384740892) (lf 26940786647049) (lf 26940786647049)) (node (lf 811075) (lf 1062947929088426016) (lf 811075) (lf 811075)) (node (lf 1941613) (lf 87971265249306) (lf 1941613) (lf 1941613))) (node (node (lf 1677910035) (lf 3162479) (lf 1677910035) (lf 1677910035)) (node (lf 3154436111) (lf 8264979113515059462196) (lf 3154436111) (lf 3154436111)) (node (lf 1712209) (lf 5903588682303826657288) (lf 1712209) (lf 1712209)) (node (lf 2023651) (lf 129753110380576) (lf 2023651) (lf 2023651))) (node (node (lf 51131384569869) (lf 1144001176435408926) (lf 51131384569869) (lf 51131384569869)) (node (lf 1368215) (lf 9298239994716249522262) (lf 1368215) (lf 1368215)) (node (lf 6241869907) (lf 8707800026287440527368) (lf 6241869907) (lf 6241869907)) (node (lf 114852675792889672658288700) (lf 9445732873716808532038) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 106113677893777) (lf 6346436649659320827928) (lf 106113677893777) (lf 106113677893777)) (node (lf 139100906021021) (lf 16577036300) (lf 139100906021021) (lf 139100906021021)) (node (lf 70925010329681) (lf 8707854071681992327180) (lf 70925010329681) (lf 70925010329681)) (lf 141304224686273)))) (node (node (node (node (lf 1335429) (lf 3260681) (lf 1335429) (lf 1335429)) (node (lf 1351717) (lf 7896161310237346398232) (lf 1351717) (lf 1351717)) (node (lf 4228341791) (lf 114361222430734) (lf 4228341791) (lf 4228341791)) (node (lf 123709890896033) (lf 891800691847462926) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 918820095555379332) (lf 3211591) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 15772016813) (lf 1008916278968844328) (lf 15772016813) (lf 15772016813)) (node (lf 1035945575865442438) (lf 12013928496) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 9298240007368016167116) (lf 8191246166121964421146) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 270361) (lf 3391869) (lf 270361) (lf 270361)) (node (lf 106114751766673) (lf 9298239979323086733370) (lf 106114751766673) (lf 106114751766673)) (node (lf 8855446076609772716176) (lf 1062924286097997832) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 16980549861) (lf 8707854084876131860516) (lf 16980549861) (lf 16980549861))) (node (node (lf 18144022421519) (lf 864790094165835828) (lf 18144022421519) (lf 18144022421519)) (node (lf 16711622825) (lf 806234502379896840) (lf 16711622825) (lf 16711622825)) (node (lf 12839492374438441861204) (lf 7305604284502109274124) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 9335178535360133824700) (lf 129757271130206) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1155205) (lf 3195157) (lf 1155205) (lf 1155205)) (node (lf 99517413531813) (lf 6641602571436743295004) (lf 99517413531813) (lf 99517413531813)) (node (lf 35738221944865) (lf 1112479278249050138) (lf 35738221944865) (lf 35738221944865)) (node (lf 15772442787) (lf 990888681219162126) (lf 15772442787) (lf 15772442787))) (node (node (lf 97317584773257) (lf 3227993) (lf 97317584773257) (lf 97317584773257)) (node (lf 59927477723173) (lf 9297996777246626889772) (lf 59927477723173) (lf 59927477723173)) (node (lf 1925327) (lf 1153057307581481030) (lf 1925327) (lf 1925327)) (node (lf 13503584177088205799470) (lf 8117306070738196004896) (lf 13503584177088205799470) (lf 13503584177088205799470))) (node (node (lf 85232590957988797898440714) (lf 1080956277062172683) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1482931) (lf 9372081002112122585152) (lf 1482931) (lf 1482931)) (node (lf 14832804051) (lf 87970057289736) (lf 14832804051) (lf 14832804051)) (node (lf 1153058410315284664) (lf 114361021104176) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 999903581619609750) (lf 139651399680126) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 35738222026797) (lf 999873890375589896) (lf 35738222026797) (lf 35738222026797)) (node (lf 9298167940976408625308) (lf 7305649320498383061004) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 70927023841377))) (node (node (node (lf 1122313) (lf 3391779) (lf 1122313) (lf 1122313)) (node (lf 11745435815) (lf 1008916278163537948) (lf 11745435815) (lf 11745435815)) (node (lf 141300197728417) (lf 846775146974248992) (lf 141300197728417) (lf 141300197728417)) (node (lf 13208400238163494748198) (lf 1153035862406725646) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 14161207443) (lf 3391845) (lf 14161207443) (lf 14161207443)) (node (lf 103915728511117) (lf 9298239971626505338924) (lf 103915728511117) (lf 103915728511117)) (node (lf 663631) (lf 14898937907) (lf 663631) (lf 663631)) (node (lf 141303419117745) (lf 8117504229121800667168) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 33537051025421) (lf 1143997877900525592) (lf 33537051025421) (lf 33537051025421)) (node (lf 93696104730989123072213014) (lf 8265105231896812109908) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 5839167513) (lf 8117414143935113560072) (lf 5839167513) (lf 5839167513)) (node (lf 16846119099) (lf 140750105870396) (lf 16846119099) (lf 16846119099))) (node (node (lf 10625756967207516209176) (lf 6346382606463792283672) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 68723570810925) (lf 846775145632071692) (lf 68723570810925) (lf 68723570810925)) (node (lf 9371954918371161194654) (lf 8117459182130410602508) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 70926620958785))) (node (node (node (lf 110512261243017) (lf 3359031) (lf 110512261243017) (lf 110512261243017)) (node (lf 10920724715757726105608) (lf 6641602572536254922782) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 15369674885) (lf 846775147242684452) (lf 15369674885) (lf 15369674885)) (node (lf 68726792478765) (lf 7305649328194964455450) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 10268893331) (lf 3482023) (lf 10268893331) (lf 10268893331)) (node (lf 104465417232550) (lf 8265006135112823734324) (lf 104465417232550) (lf 104465417232550)) (node (lf 1513271053890756686) (lf 7305541231908302716936) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 2056403) (lf 7674638258362913259556) (lf 2056403) (lf 2056403))) (node (node (lf 103914386186381) (lf 1080956279210246184) (lf 103914386186381) (lf 103914386186381)) (node (lf 4362543157) (lf 9298240000213807661152) (lf 4362543157) (lf 4362543157)) (node (lf 8255135771) (lf 122054918258696) (lf 8255135771) (lf 8255135771)) (node (lf 141304224768221) (lf 8191345275000580702288) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 123705863905425) (lf 6641602569237720039448) (lf 123705863905425) (lf 123705863905425)) (node (lf 139101174472861) (lf 98416625664014) (lf 139101174472861) (lf 139101174472861)) (node (lf 8657838173) (lf 129751768203276) (lf 8657838173) (lf 8657838173)) (lf 9482770506747171700960))))) (node (node (node (node (node (lf 155653) (lf 9482761497348356702400) (lf 155653) (lf 155653)) (node (lf 8265006124671624773776) (lf 7084360455804573614104) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 7084401006900703232156) (lf 90163376324622) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 8657838161) (lf 846761396367736846) (lf 8657838161) (lf 8657838161))) (node (node (lf 7379454317793767399558) (lf 3391803) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 101716705222821) (lf 8265105202209998159902) (lf 101716705222821) (lf 101716705222821)) (node (lf 125358554316932) (lf 990890335318802468) (lf 125358554316932) (lf 125358554316932)) (node (lf 13429788193594314407980) (lf 7305703371390492999706) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 14429642899) (lf 3539315) (lf 14429642899) (lf 14429642899)) (node (lf 62126769446953) (lf 8265105214304626065460) (lf 62126769446953) (lf 62126769446953)) (node (lf 123709085573265) (lf 8707493781512778776584) (lf 123709085573265) (lf 123709085573265)) (node (lf 9224480056518695862450) (lf 7305757420083579682852) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 121508719763613) (lf 1008900884195442732) (lf 121508719763613) (lf 121508719763613)) (node (lf 8120705081) (lf 9298276037806919712880) (lf 8120705081) (lf 8120705081)) (node (lf 14832853147) (lf 720652908340822028) (lf 14832853147) (lf 14832853147)) (node (lf 141304224653533) (lf 8707863116264642429008) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 1089541) (lf 3244301) (lf 1089541) (lf 1089541)) (node (lf 29140078370853) (lf 9150548914451132366872) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953575599) (lf 122053777408014) (lf 12953575599) (lf 12953575599)) (node (lf 1153045214564941984) (lf 1062937480237678606) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 9961448981879698046982) (lf 3195211) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 128655344124076) (lf 9371954888128416448552) (lf 128655344124076) (lf 128655344124076)) (node (lf 114362699792520) (lf 1112510066856788028) (lf 114362699792520) (lf 114362699792520)) (node (lf 9298240007367613317292) (lf 114359544709146) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 828750302635278472) (lf 3408255) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 7084346957107568115856) (lf 9371909865326282195008) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 14430150867) (lf 7674539163777948139528) (lf 14430150867) (lf 14430150867)) (node (lf 16443416757) (lf 140748495257636) (lf 16443416757) (lf 16443416757))) (node (node (lf 86441664369572614550765582) (lf 1080966174814896186) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12819341499) (lf 846775145363636232) (lf 12819341499) (lf 12819341499)) (node (lf 123709890978005) (lf 6493974566855176880140) (lf 123709890978005) (lf 123709890978005)) (lf 141304358985951))) (node (node (node (lf 2617319431) (lf 3195163) (lf 2617319431) (lf 2617319431)) (node (lf 125906229436549) (lf 6862999529118679597084) (lf 125906229436549) (lf 125906229436549)) (node (lf 96718788228421268288241712) (lf 891811142845382682) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1603345245797105700) (lf 990895278289027086) (lf 1603345245797105700) (lf 1603345245797105700))) (node (node (lf 936836693155217544) (lf 3244381) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 11879686285) (lf 1080973873275338796) (lf 11879686285) (lf 11879686285)) (node (lf 15906513101) (lf 13960110160) (lf 15906513101) (lf 15906513101)) (node (lf 7584194609) (lf 7674638256163890004000) (lf 7584194609) (lf 7584194609))) (node (node (lf 981886983952629915) (lf 702645114417414168) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 3825639461) (lf 1144031966519083094) (lf 3825639461) (lf 3825639461)) (node (lf 6376054855) (lf 8117306057544056471560) (lf 6376054855) (lf 6376054855)) (node (lf 8389615707) (lf 122057602613296) (lf 8389615707) (lf 8389615707))) (node (node (lf 53328528793629) (lf 1135030261064368224) (lf 53328528793629) (lf 53328528793629)) (node (lf 68723570860085) (lf 12013600776) (lf 68723570860085) (lf 68723570860085)) (node (lf 105785658228184424664186958) (lf 8707601870102859120652) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 70927023743073))) (node (node (node (lf 1188972293469052932) (lf 3309861) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 11745419399) (lf 9298113862040845713436) (lf 11745419399) (lf 11745419399)) (node (lf 7121298999747529801888) (lf 936836691409895456) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1925227) (lf 14898937870) (lf 1925227) (lf 1925227))) (node (node (lf 5704687641) (lf 3457383) (lf 5704687641) (lf 5704687641)) (node (lf 130303739076749) (lf 9298023799943902789678) (lf 130303739076749) (lf 130303739076749)) (node (lf 778319) (lf 1153043562411065438) (lf 778319) (lf 778319)) (node (lf 1007733) (lf 8191345248612301635616) (lf 1007733) (lf 1007733))) (node (node (lf 6241394717) (lf 1080949682140479516) (lf 6241394717) (lf 6241394717)) (node (lf 2023609) (lf 9372026969911710318676) (lf 2023609) (lf 2023609)) (node (lf 6510256153) (lf 8191246156226359771144) (lf 6510256153) (lf 6510256153)) (node (lf 70926889492573) (lf 9445669823322025230406) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 106113677910169) (lf 8855139800492854706200) (lf 106113677910169) (lf 106113677910169)) (node (lf 95509714830349899516968988) (lf 936847138179645452) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 6510338141) (lf 8117504218126684389388) (lf 6510338141) (lf 6510338141)) (lf 141304359002305)))) (node (node (node (node (lf 286727) (lf 3326211) (lf 286727) (lf 286727)) (node (lf 6644080675) (lf 900825488791437336) (lf 6644080675) (lf 6644080675)) (node (lf 9298010295745849426076) (lf 103358119960590) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 123710025212113) (lf 999883785980035086) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 221195) (lf 3350935) (lf 221195) (lf 221195)) (node (lf 6789194545579406164104) (lf 6641602578033813061672) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 12027736546106338197510) (lf 11006828580) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 139104127639781) (lf 96767358402586) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 7895918115861830975622) (lf 3424633) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 97318524526737) (lf 9298239976024551850036) (lf 97318524526737) (lf 97318524526737)) (node (lf 132505178546321) (lf 792708304429236232) (lf 132505178546321) (lf 132505178546321)) (node (lf 8389566565) (lf 8117459195324550135844) (lf 8389566565) (lf 8389566565))) (node (node (lf 990895282853224602) (lf 810743600102408238) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 12416622761) (lf 98415686901772) (lf 12416622761) (lf 12416622761)) (node (lf 14698569883) (lf 936825693675831308) (lf 14698569883) (lf 14698569883)) (node (lf 139104664527037) (lf 9445795929609149972560) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 106501) (lf 3162383) (lf 106501) (lf 106501)) (node (lf 88253503491431971867082756) (lf 9371954879332323426328) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12819325087) (lf 974862) (lf 12819325087) (lf 12819325087)) (node (lf 6913040483) (lf 936838887815544846) (lf 6913040483) (lf 6913040483))) (node (node (lf 81605370723245044522893318) (lf 3178833) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 33538393350181) (lf 7084360466799689891884) (lf 33538393350181) (lf 33538393350181)) (node (lf 745539) (lf 936857586157355078) (lf 745539) (lf 745539)) (node (lf 8523751471) (lf 122056126218266) (lf 8523751471) (lf 8523751471))) (node (node (lf 828750302635278472) (lf 83572547936280) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 8855301943827497287824) (lf 9298167925027583557696) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 14430134419) (lf 8707556831907562078216) (lf 14430134419) (lf 14430134419)) (node (lf 974935) (lf 7674737344151785357360) (lf 974935) (lf 974935))) (node (node (lf 122606352326811) (lf 1135012668878323776) (lf 122606352326811) (lf 122606352326811)) (node (lf 138001394393243) (lf 936823494652878856) (lf 138001394393243) (lf 138001394393243)) (node (lf 139103322218653) (lf 8117288045344570212364) (lf 139103322218653) (lf 139103322218653)) (lf 1153061709118619838))) (node (node (node (lf 4764852231) (lf 3440927) (lf 4764852231) (lf 4764852231)) (node (lf 8412526037914533249156) (lf 8855247889082935050268) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 96718788228420168508112928) (lf 990890334647713818) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 16443613413) (lf 999907975236206606) (lf 16443613413) (lf 16443613413))) (node (node (lf 7674638256168252833928) (lf 3162463) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 15906218149) (lf 8265105209906579554348) (lf 15906218149) (lf 15906218149)) (node (lf 1679501) (lf 1112518864292118608) (lf 1679501) (lf 1679501)) (node (lf 70926084186193) (lf 8707655924293503942688) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 2214830107) (lf 810731505474502680) (lf 2214830107) (lf 2214830107)) (node (lf 134702859460773) (lf 1144037464077221984) (lf 134702859460773) (lf 134702859460773)) (node (lf 122609976533143) (lf 7305703361494888349704) (lf 122609976533143) (lf 122609976533143)) (node (lf 16980599019) (lf 8117459208518689669180) (lf 16980599019) (lf 16980599019))) (node (node (lf 53328528777241) (lf 1135039057157390448) (lf 53328528777241) (lf 53328528777241)) (node (lf 35738221977645) (lf 1112518859460280328) (lf 35738221977645) (lf 35738221977645)) (node (lf 140202833862875) (lf 8117360102938608271372) (lf 140202833862875) (lf 140202833862875)) (lf 70926889590881))) (node (node (node (lf 110512261111943) (lf 3211569) (lf 110512261111943) (lf 110512261111943)) (node (lf 1384489) (lf 9150593952646429409308) (lf 1384489) (lf 1384489)) (node (lf 9445602263833815416992) (lf 12013797408) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1941739) (lf 1153051255569743886) (lf 1941739) (lf 1941739))) (node (node (lf 10182981059645284696068) (lf 3260781) (lf 10182981059645284696068) (lf 10182981059645284696068)) (node (lf 3288719399) (lf 8855401021365870575662) (lf 3288719399) (lf 3288719399)) (node (lf 14966989007) (lf 1153051258992459884) (lf 14966989007) (lf 14966989007)) (node (lf 2007267) (lf 122056528871456) (lf 2007267) (lf 2007267))) (node (node (lf 4093878285) (lf 963857191340261406) (lf 4093878285) (lf 4093878285)) (node (lf 1564839) (lf 8855464093750886432854) (lf 1564839) (lf 1564839)) (node (lf 1549304248956256280) (lf 8117504215927661133832) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 68727329235005) (lf 9445723866517553774662) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 88521223381137) (lf 6862900447727854010392) (lf 88521223381137) (lf 88521223381137)) (node (lf 103916399665309) (lf 9395658764) (lf 103916399665309) (lf 103916399665309)) (node (lf 6510338129) (lf 9445669791436188024844) (lf 6510338129) (lf 6510338129)) (lf 141304224751841)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178761) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15235063971) (lf 1080973871933161496) (lf 15235063971) (lf 15235063971)) (node (lf 4362592303) (lf 108863664209934) (lf 4362592303) (lf 4362592303)) (node (lf 123710025113761) (lf 738678302235164686) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 1206988891270258698) (lf 3522881) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 828759099802173576) (lf 7084387486198430908456) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 963883583378350214) (lf 846775148047990832) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 139104396091565) (lf 103364428267546) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 18143619768329) (lf 3187075) (lf 18143619768329) (lf 18143619768329)) (node (lf 132504104607919) (lf 1144024268998164538) (lf 132504104607919) (lf 132504104607919)) (node (lf 8855378520966094717072) (lf 990866690986328072) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 16712114405) (lf 114360215797796) (lf 16712114405) (lf 16712114405))) (node (node (lf 18144022454287) (lf 1008901983707070510) (lf 18144022454287) (lf 18144022454287)) (node (lf 12953526425) (lf 720650710592782344) (lf 12953526425) (lf 12953526425)) (node (lf 68725987057749) (lf 1152998479010840588) (lf 68725987057749) (lf 68725987057749)) (node (lf 9445872513900345131196) (lf 129757136912476) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 11074084997) (lf 3293455) (lf 11074084997) (lf 11074084997)) (node (lf 125905424130211) (lf 8264852999531353325596) (lf 125905424130211) (lf 125905424130211)) (node (lf 17114325151) (lf 140749501890574) (lf 17114325151) (lf 17114325151)) (node (lf 15369789603) (lf 1062939679260966926) (lf 15369789603) (lf 15369789603))) (node (node (lf 97317584773261) (lf 3293521) (lf 97317584773261) (lf 97317584773261)) (node (lf 59927477755949) (lf 9297969755648862617644) (lf 59927477755949) (lf 59927477755949)) (node (lf 1794253) (lf 13289021510) (lf 1794253) (lf 1794253)) (node (lf 13503584177088205996110) (lf 140747824168986) (lf 13503584177088205996110) (lf 13503584177088205996110))) (node (node (lf 50031738740763) (lf 131951059927107) (lf 50031738740763) (lf 50031738740763)) (node (lf 483379) (lf 9372026958916594040896) (lf 483379) (lf 483379)) (node (lf 6241820755) (lf 7305631303900850290696) (lf 6241820755) (lf 6241820755)) (node (lf 2023639) (lf 8707755012281399296048) (lf 2023639) (lf 2023639))) (node (node (lf 855771900802187414) (lf 131954818285680) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 9224227824150620029082) (lf 990890333439754248) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9298167940976811344028) (lf 9445453618654073847820) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 2105473))) (node (node (node (lf 13355901063) (lf 3244321) (lf 13355901063) (lf 13355901063)) (node (lf 6912548903) (lf 8855301932278463594524) (lf 6912548903) (lf 6912548903)) (node (lf 141300197744817) (lf 1153057304628690970) (lf 141300197744817) (lf 141300197744817)) (node (lf 1099008066820260004) (lf 990906273405468686) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 679955) (lf 3342687) (lf 679955) (lf 679955)) (node (lf 103915728511141) (lf 9298167914032467279916) (lf 103915728511141) (lf 103915728511141)) (node (lf 1695823) (lf 14765416540) (lf 1695823) (lf 1695823)) (node (lf 141303419347153) (lf 8707709967489032486944) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1946378253) (lf 1008889889079164952) (lf 1946378253) (lf 1946378253)) (node (lf 1098979476296319140) (lf 1144046260170244208) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1108007568553853078) (lf 96766150443016) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 17114816731) (lf 8707854098070271393852) (lf 17114816731) (lf 17114816731))) (node (node (lf 10625756950164884652056) (lf 1144052853481914492) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 68723839311917) (lf 806234502648332300) (lf 68723839311917) (lf 68723839311917)) (node (lf 122610245099679) (lf 8117414146134136815628) (lf 122610245099679) (lf 122610245099679)) (lf 70926889394241))) (node (node (node (lf 92919001391241) (lf 3391797) (lf 92919001391241) (lf 92919001391241)) (node (lf 31338833158153) (lf 9298275991627431346204) (lf 31338833158153) (lf 31338833158153)) (node (lf 15369609417) (lf 1112518861070893088) (lf 15369609417) (lf 15369609417)) (node (lf 68727060930667) (lf 8707583863400931000346) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 2080579607) (lf 3211631) (lf 2080579607) (lf 2080579607)) (node (lf 4228243471) (lf 8855274923874838855732) (lf 4228243471) (lf 4228243471)) (node (lf 1513271053890756686) (lf 6051162634893771505672) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 2023635) (lf 140748226822176) (lf 2023635) (lf 2023635))) (node (node (lf 88521223397517) (lf 864783497096069160) (lf 88521223397517) (lf 88521223397517)) (node (lf 2023591) (lf 9372026971011221946454) (lf 2023591) (lf 2023591)) (node (lf 8255152219) (lf 8191345235418162102280) (lf 8255152219) (lf 8255152219)) (node (lf 114852675792889672121417788) (lf 129755660517446) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 123705863938193) (lf 8264898033328603856920) (lf 123705863938193) (lf 123705863938193)) (node (lf 139101174472885) (lf 1062947927746248716) (lf 139101174472885) (lf 139101174472885)) (node (lf 53332689952801) (lf 122055186694156) (lf 53332689952801) (lf 53332689952801)) (lf 141304224555201)))) (node (node (node (node (lf 1204359) (lf 3293449) (lf 1204359) (lf 1204359)) (node (lf 24741763391523) (lf 8265096191712208519192) (lf 24741763391523) (lf 24741763391523)) (node (lf 4228243487) (lf 114357195898894) (lf 4228243487) (lf 4228243487)) (node (lf 141302345474209) (lf 936836688792256526) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 918828891648401540) (lf 3227975) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 15772115117) (lf 1144024267790204968) (lf 15772115117) (lf 15772115117)) (node (lf 14027399367) (lf 16577331248) (lf 14027399367) (lf 14027399367)) (node (lf 9298240007368016167084) (lf 108861986488346) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 204809) (lf 3416479) (lf 204809) (lf 204809)) (node (lf 132504104607917) (lf 1080973874617516096) (lf 132504104607917) (lf 132504104607917)) (node (lf 5704933395) (lf 6051225685288554807304) (lf 5704933395) (lf 5704933395)) (node (lf 16980549845) (lf 122056797306916) (lf 16980549845) (lf 16980549845))) (node (node (lf 34636831121423) (lf 1008905282241953844) (lf 34636831121423) (lf 34636831121423)) (node (lf 16711622809) (lf 1112479277041090568) (lf 16711622809) (lf 16711622809)) (node (lf 12839366271999406669852) (lf 7674539165976971395084) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 9445872510601273245884) (lf 140752387571806) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 1351813) (lf 3227925) (lf 1351813) (lf 1351813)) (node (lf 125905692598437) (lf 6862963500321660567580) (lf 125905692598437) (lf 125905692598437)) (node (lf 70922862567473) (lf 1112485875318915098) (lf 70922862567473) (lf 70922862567473)) (node (lf 1053968771944571042) (lf 999895880608120846) (lf 1053968771944571042) (lf 1053968771944571042))) (node (node (lf 114909770817673) (lf 3277145) (lf 114909770817673) (lf 114909770817673)) (node (lf 59926403915789) (lf 8265006130714777223212) (lf 59926403915789) (lf 59926403915789)) (node (lf 1925339) (lf 990906273405468723) (lf 1925339) (lf 1925339)) (node (lf 13503584177087937364014) (lf 8191093047033168429088) (lf 13503584177087937364014) (lf 13503584177087937364014))) (node (node (lf 102815008792731) (lf 1080956277062393896) (lf 102815008792731) (lf 102815008792731)) (node (lf 1532083) (lf 1144030867007455316) (lf 1532083) (lf 1532083)) (node (lf 16443482325) (lf 8707583853505326350344) (lf 16443482325) (lf 16443482325)) (node (lf 1153058410315284664) (lf 8707800048277673082928) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 999903581552459926) (lf 1135023663994601556) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 35738222026781) (lf 999897532694511624) (lf 35738222026781) (lf 35738222026781)) (node (lf 1826911) (lf 7674584201973245181964) (lf 1826911) (lf 1826911)) (lf 70927023841345))) (node (node (node (lf 22541666164743) (lf 3522851) (lf 22541666164743) (lf 22541666164743)) (node (lf 11342766215) (lf 1080973872201596956) (lf 11342766215) (lf 11342766215)) (node (lf 106115288670369) (lf 1112492472791433248) (lf 106115288670369) (lf 106115288670369)) (node (lf 127008828350631) (lf 999920069864292366) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 14161240211) (lf 3539301) (lf 14161240211) (lf 14161240211)) (node (lf 130304812916909) (lf 9372026947921477763116) (lf 130304812916909) (lf 130304812916909)) (node (lf 5436465167) (lf 14899634270) (lf 5436465167) (lf 5436465167)) (node (lf 140753663525072) (lf 8191291205416773091360) (lf 140753663525072) (lf 140753663525072))) (node (node (lf 51129237069837) (lf 711654512695427100) (lf 51129237069837) (lf 51129237069837)) (node (lf 1515699) (lf 8855401042256591503444) (lf 1515699) (lf 1515699)) (node (lf 8120967255) (lf 8191201120230085984264) (lf 8120967255) (lf 8120967255)) (node (lf 9372081034554964132026) (lf 8117504250012521594950) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 88521357631641) (lf 6420169582758764707864) (lf 88521357631641) (lf 88521357631641)) (node (lf 68723570810909) (lf 846753703746043916) (lf 68723570810909) (lf 68723570810909)) (node (lf 9371954918371161129118) (lf 8191246158425383026700) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 70926084087873))) (node (node (node (lf 6198790635083801870468) (lf 3408183) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 10920724719606218145800) (lf 8264916051025648255006) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 125358554317000) (lf 891811143516471332) (lf 125358554317000) (lf 125358554317000)) (node (lf 68727060930605) (lf 7674584209669826576410) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10671562903) (lf 3359091) (lf 10671562903) (lf 10671562903)) (node (lf 1450033) (lf 8855301945472603127860) (lf 1450033) (lf 1450033)) (node (lf 1513271053890756686) (lf 7674476113383164837896) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 2056371) (lf 8117360116132747804708) (lf 2056371) (lf 2056371))) (node (node (lf 121506572230797) (lf 1134999474738790440) (lf 121506572230797) (lf 121506572230797)) (node (lf 3825639449) (lf 9372026976508780085344) (lf 3825639449) (lf 3825639449)) (node (lf 104576584825608357357961242) (lf 8707863076682223829000) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139105067180253) (lf 120960238452816) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 123708011454609) (lf 900814493674995736) (lf 123708011454609) (lf 123708011454609)) (node (lf 103915996946589) (lf 135800021008398) (lf 103915996946589) (lf 103915996946589)) (node (lf 6510321697) (lf 140746884644876) (lf 6510321697) (lf 6510321697)) (lf 9482770506747171700928))))) (node (node (node (node (node (lf 548869) (lf 3162371) (lf 548869) (lf 548869)) (node (lf 8265006124671624741008) (lf 8264952076524132401176) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 9298023808194401697964) (lf 98417296834574) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 6510223393) (lf 891797393312530446) (lf 6510223393) (lf 6510223393))) (node (node (lf 7379454317793767399556) (lf 3522875) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 97318121808009) (lf 9371909846634584522782) (lf 97318121808009) (lf 97318121808009)) (node (lf 1630279) (lf 990882085961695268) (lf 1630279) (lf 1630279)) (node (lf 13429788191944845590572) (lf 7674638252865355120666) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 10671546503) (lf 3252619) (lf 10671546503) (lf 10671546503)) (node (lf 11216124826914795126824) (lf 8855401024664405458996) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 132505178579089) (lf 693629111150690312) (lf 132505178579089) (lf 132505178579089)) (node (lf 8389599349) (lf 103365099356196) (lf 8389599349) (lf 8389599349))) (node (node (lf 121508719730829) (lf 1080958478233501740) (lf 121508719730829) (lf 121508719730829)) (node (lf 3825541145) (lf 9372063014101892137072) (lf 3825541145) (lf 3825541145)) (node (lf 14967070931) (lf 738667307118739468) (lf 14967070931) (lf 14967070931)) (node (lf 141304224653501) (lf 9445732879214366670928) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 872488965) (lf 3260685) (lf 872488965) (lf 872488965)) (node (lf 55528894308389) (lf 8486511163792654336024) (lf 55528894308389) (lf 55528894308389)) (node (lf 12953575583) (lf 135804584968206) (lf 12953575583) (lf 12953575583)) (node (lf 9445746397716005126304) (lf 792723697592205326) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 9961593097067773902854) (lf 3244363) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 128655344107682) (lf 9150666016837537234984) (lf 128655344107682) (lf 128655344107682)) (node (lf 745551) (lf 12617932860) (lf 745551) (lf 745551)) (node (lf 8523751531) (lf 8707800036183045177370) (lf 8523751531) (lf 8523751531))) (node (node (lf 87971199107208) (lf 3441023) (lf 87971199107208) (lf 87971199107208)) (node (lf 8855301943827497320616) (lf 8412724209487914467392) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 14698586323) (lf 8117261021547782684680) (lf 14698586323) (lf 14698586323)) (node (lf 991351) (lf 9445795905419894161444) (lf 991351) (lf 991351))) (node (node (lf 86441664369572064459407374) (lf 1008911879311720512) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 105016045559963) (lf 1112492471180820488) (lf 105016045559963) (lf 105016045559963)) (node (lf 139103053766813) (lf 6936696424625011425292) (lf 139103053766813) (lf 139103053766813)) (lf 141304358756543))) (node (node (node (lf 4764803079) (lf 3244315) (lf 4764803079) (lf 4764803079)) (node (lf 6641602578041397330052) (lf 7084360458003596869660) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 96718788228421268288241696) (lf 1112497969947000858) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15906676963) (lf 12616957966) (lf 15906676963) (lf 15906676963))) (node (node (lf 936845489248239752) (lf 3277149) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 15906250925) (lf 1117002670294368300) (lf 15906250925) (lf 15906250925)) (node (lf 14027432077) (lf 13959618640) (lf 14027432077) (lf 14027432077)) (node (lf 8657969233) (lf 8117360113933724549152) (lf 8657969233) (lf 8657969233))) (node (node (lf 981886983818403986) (lf 711652313672171544) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 4094074917) (lf 1080987069293920352) (lf 4094074917) (lf 4094074917)) (node (lf 5839052823) (lf 8191093033839028895752) (lf 5839052823) (lf 5839052823)) (node (lf 8389615675) (lf 8707863098672456384560) (lf 8389615675) (lf 8389615675))) (node (node (lf 35736342749209) (lf 1144037460319125600) (lf 35736342749209) (lf 35736342749209)) (node (lf 33539064438813) (lf 9127780360) (lf 33539064438813) (lf 33539064438813)) (node (lf 105784551419033653416149022) (lf 9445471633052583362572) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 70927023743041))) (node (node (node (lf 110510650499207) (lf 3375401) (lf 110510650499207) (lf 110510650499207)) (node (lf 15503581351) (lf 8265105201110486532124) (lf 15503581351) (lf 15503581351)) (node (lf 9445602264933595545776) (lf 1112503467907874848) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 893035) (lf 1062971565098647566) (lf 893035) (lf 893035))) (node (node (lf 10182836931263069306884) (lf 3178861) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 130304812884109) (lf 1080973873409556526) (lf 130304812884109) (lf 130304812884109)) (node (lf 6375989263) (lf 15839158380) (lf 6375989263) (lf 6375989263)) (node (lf 111830139851395718072385586) (lf 120957017227296) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 33537319477261) (lf 1116978479159509020) (lf 33537319477261) (lf 33537319477261)) (node (lf 1564851) (lf 8855446079352376918102) (lf 1564851) (lf 1564851)) (node (lf 8120868889) (lf 108860778528776) (lf 8120868889) (lf 8120868889)) (node (lf 70926889492541) (lf 8191345269503022563398) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 123705863954585) (lf 9371648634557661675544) (lf 123705863954585) (lf 123705863954585)) (node (lf 106115557187765) (lf 1112503466565697548) (lf 106115557187765) (lf 106115557187765)) (node (lf 53332690051153) (lf 8191291194421656813580) (lf 53332690051153) (lf 53332690051153)) (lf 141304358969585)))) (node (node (node (node (lf 548871) (lf 3416479) (lf 548871) (lf 548871)) (node (lf 10699552943005363372067) (lf 8265006119719660945432) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 9298023808193998979228) (lf 103366105989134) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 141302345490653) (lf 10334978062) (lf 141302345490653) (lf 141302345490653))) (node (node (lf 1155085) (lf 3375425) (lf 1155085) (lf 1155085)) (node (lf 828759099802173604) (lf 7084324435803647606824) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 118211393167559) (lf 16577232932) (lf 118211393167559) (lf 118211393167559)) (node (lf 130307900350637) (lf 8707655920994969059354) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 1253401) (lf 3449251) (lf 1253401) (lf 1253401)) (node (lf 97318524493969) (lf 8265006138411358617658) (lf 97318524493969) (lf 97318524493969)) (node (lf 132506252353681) (lf 846751500762988552) (lf 132506252353681) (lf 132506252353681)) (node (lf 8389566517) (lf 108862657576996) (lf 8389566517) (lf 8389566517))) (node (node (lf 990895282651873420) (lf 837765197866680366) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12416622745) (lf 806221308240166920) (lf 12416622745) (lf 12416622745)) (node (lf 16846119067) (lf 990868890009583628) (lf 16846119067) (lf 16846119067)) (node (lf 139104664395965) (lf 122060555403356) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 2483134469) (lf 3211535) (lf 2483134469) (lf 2483134469)) (node (lf 88255274378863047984037892) (lf 9298239960631389061144) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 17114325179) (lf 2023438) (lf 17114325179) (lf 17114325179)) (node (lf 6778806307) (lf 990882084149297166) (lf 6778806307) (lf 6778806307))) (node (node (lf 88520417976457) (lf 3211601) (lf 88520417976457) (lf 88520417976457)) (node (lf 26941055082509) (lf 8264952087519248678956) (lf 26941055082509) (lf 26941055082509)) (node (lf 876635) (lf 936857582130823238) (lf 876635) (lf 876635)) (node (lf 7181492271) (lf 8707863086577828479002) (lf 7181492271) (lf 7181492271))) (node (node (lf 101165808427144) (lf 94567664214060) (lf 101165808427144) (lf 101165808427144)) (node (lf 8855301943827363070096) (lf 9371954901322555981888) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 981902380739747986) (lf 6051252706886319079432) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 2040055) (lf 8117459201921619902512) (lf 2040055) (lf 2040055))) (node (node (lf 122606352326807) (lf 1144019868133081152) (lf 122606352326807) (lf 122606352326807)) (node (lf 12819325083) (lf 936847137911209992) (lf 12819325083) (lf 12819325083)) (node (lf 139103053717661) (lf 8191075021639542636556) (lf 139103053717661) (lf 139103053717661)) (lf 9445881521099733975230))) (node (node (node (lf 10134560903) (lf 3490079) (lf 10134560903) (lf 10134560903)) (node (lf 8412526040113556504708) (lf 7084387479601361141788) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115691421873) (lf 1112511164086730778) (lf 106115691421873) (lf 106115691421873)) (node (lf 134706081079461) (lf 13288128526) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 1204243) (lf 3211615) (lf 1204243) (lf 1204243)) (node (lf 12684992653) (lf 8855401020266358947884) (lf 12684992653) (lf 12684992653)) (node (lf 15906611405) (lf 1153035862406725683) (lf 15906611405) (lf 15906611405)) (node (lf 70926084186161) (lf 8117414157129253093408) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 18143888236557) (lf 837753103238774808) (lf 18143888236557) (lf 18143888236557)) (node (lf 846777897163571364) (lf 1144039663100477540) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1108007568553951430) (lf 7674638242969750470664) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16980599003) (lf 108864268189756) (lf 16980599003) (lf 16980599003))) (node (node (lf 53330676293661) (lf 1144046256412147824) (lf 53330676293661) (lf 53330676293661)) (node (lf 35738221977629) (lf 98415686041612) (lf 35738221977629) (lf 35738221977629)) (node (lf 140202833862871) (lf 96766418878476) (lf 140202833862871) (lf 140202833862871)) (lf 70926889590849))) (node (node (node (lf 110510650499205) (lf 3309873) (lf 110510650499205) (lf 110510650499205)) (node (lf 22542605918217) (lf 9371954881531346681884) (lf 22542605918217) (lf 22542605918217)) (node (lf 581699) (lf 10738393120) (lf 581699) (lf 581699)) (node (lf 1925347) (lf 6936696432321592819738) (lf 1925347) (lf 1925347))) (node (node (lf 10182981059645553131524) (lf 3309933) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 4228259887) (lf 8855446057362144362542) (lf 4228259887) (lf 4228259887)) (node (lf 14966972615) (lf 630578715562180616) (lf 14966972615) (lf 14966972615)) (node (lf 2007251) (lf 8707863089876363362336) (lf 2007251) (lf 2007251))) (node (node (lf 6241361933) (lf 1008893187614048286) (lf 6241361933) (lf 6241361933)) (node (lf 1564823) (lf 9150621006130030886998) (lf 1564823) (lf 1564823)) (node (lf 1794139) (lf 8191291192222633558024) (lf 1794139) (lf 1794139)) (node (lf 68726792364093) (lf 122059079008326) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 106113677893785) (lf 900806797093486616) (lf 106113677893785) (lf 106113677893785)) (node (lf 139100906021045) (lf 12013633548) (lf 139100906021045) (lf 139100906021045)) (node (lf 8657838175) (lf 8191345237617185357836) (lf 8657838175) (lf 8657838175)) (lf 141304224751809)))) (node (node (node (node (lf 1106053) (lf 3211529) (lf 1106053) (lf 1106053)) (node (lf 1368227) (lf 1117002668952191000) (lf 1368227) (lf 1368227)) (node (lf 4362592287) (lf 135802974158862) (lf 4362592287) (lf 4362592287)) (node (lf 141302345490593) (lf 792721498568917006) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 9887652997285959254020) (lf 3547567) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 828759099802157192) (lf 8265006128515753967656) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 1035941177416278150) (lf 1112497971423395888) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 139104127590605) (lf 7674737332057157451802) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1677910025) (lf 3219847) (lf 1677910025) (lf 1677910025)) (node (lf 132503030849681) (lf 8855446063959214129210) (lf 132503030849681) (lf 132503030849681)) (node (lf 8855446076609906966672) (lf 999873890375286792) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 16712114389) (lf 8707800041680603316260) (lf 16712114389) (lf 16712114389))) (node (node (lf 34636831121435) (lf 1080959577745129518) (lf 34636831121435) (lf 34636831121435)) (node (lf 16711688377) (lf 720650715156185096) (lf 16711688377) (lf 16711688377)) (node (lf 68725987057693) (lf 6493947545257412608012) (lf 68725987057693) (lf 68725987057693)) (node (lf 9445872513900345000124) (lf 140752253354076) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1122437) (lf 3326223) (lf 1122437) (lf 1122437)) (node (lf 125905692565667) (lf 7084306414808068325404) (lf 125905692565667) (lf 125905692565667)) (node (lf 1581121) (lf 806232304564568090) (lf 1581121) (lf 1581121)) (node (lf 15772475619) (lf 891809487940616206) (lf 15772475619) (lf 15772475619))) (node (node (lf 114909770817677) (lf 3342673) (lf 114909770817677) (lf 114909770817677)) (node (lf 59926672416781) (lf 7084387488397454164012) (lf 59926672416781) (lf 59926672416781)) (node (lf 1925325) (lf 16577511494) (lf 1925325) (lf 1925325)) (node (lf 13503584177088205996078) (lf 6936714450018637217824) (lf 13503584177088205996078) (lf 13503584177088205996078))) (node (node (lf 85231410240267290920763402) (lf 711654507528044572) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 417827) (lf 9298276011418640646208) (lf 417827) (lf 417827)) (node (lf 7852499029) (lf 7674566185375712411656) (lf 7852499029) (lf 7852499029)) (node (lf 13872528070710259515448) (lf 8117504237917893689392) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 999887088878043286) (lf 136352864796792) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 1548349) (lf 990866692798906376) (lf 1548349) (lf 1548349)) (node (lf 9298167940976811278492) (lf 6493992581253686394892) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 70927023841401))) (node (node (node (lf 13356032135) (lf 3277089) (lf 13356032135) (lf 13356032135)) (node (lf 6912598055) (lf 9298023790048298139676) (lf 6912598055) (lf 6912598055)) (node (lf 106115557105825) (lf 806234503990509600) (lf 106115557105825) (lf 106115557105825)) (node (lf 1892455) (lf 13959299086) (lf 1892455) (lf 1892455))) (node (node (lf 5570224147) (lf 3514795) (lf 5570224147) (lf 5570224147)) (node (lf 97318390243469) (lf 9371954890327439704108) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436465223) (lf 16577691740) (lf 5436465223) (lf 5436465223)) (node (lf 141303419347121) (lf 108862389141536) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 4093878299) (lf 1080947483117223960) (lf 4093878299) (lf 4093878299)) (node (lf 1098981675319574692) (lf 1144050658216755320) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 6510272597) (lf 8707655911099364409352) (lf 6510272597) (lf 6510272597)) (node (lf 17114816699) (lf 122058407919676) (lf 17114816699) (lf 17114816699))) (node (node (lf 10625756967207516225564) (lf 5829873772398985314328) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 68723839311901) (lf 1112479277309526028) (lf 68723839311901) (lf 68723839311901)) (node (lf 9371954918371161194702) (lf 103363488743436) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 70926621089889))) (node (node (node (lf 110511187435657) (lf 3424565) (lf 110511187435657) (lf 110511187435657)) (node (lf 31339370061833) (lf 9372062967922403770396) (lf 31339370061833) (lf 31339370061833)) (node (lf 15369674953) (lf 1153019921635999776) (lf 15369674953) (lf 15369674953)) (node (lf 68726792478821) (lf 6493992588950267789338) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 2080563219) (lf 3285391) (lf 2080563219) (lf 2080563219)) (node (lf 11879702695) (lf 9150422829054728552500) (lf 11879702695) (lf 11879702695)) (node (lf 184724396580942) (lf 6493884492663606050824) (lf 184724396580942) (lf 184724396580942)) (node (lf 2023603) (lf 6936768495413189017636) (lf 2023603) (lf 2023603))) (node (node (lf 103914654638235) (lf 109962438246440) (lf 103914654638235) (lf 103914654638235)) (node (lf 2023575) (lf 9372062999808240975958) (lf 2023575) (lf 2023575)) (node (lf 6241869851) (lf 120955406614536) (lf 6241869851) (lf 6241869851)) (node (lf 114852675792886373586534460) (lf 140750776959046) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 123708011454621) (lf 8855193843688383250456) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115557073053) (lf 1112518859728715788) (lf 106115557073053) (lf 106115557073053)) (node (lf 70925010329633) (lf 8707863078881247084556) (lf 70925010329633) (lf 70925010329633)) (lf 141303956250817)))) (node (node (node (node (lf 1335431) (lf 3326217) (lf 1335431) (lf 1335431)) (node (lf 29139809902627) (lf 9150539907251877609496) (lf 29139809902627) (lf 29139809902627)) (node (lf 8523341871) (lf 135803645329422) (lf 8523341871) (lf 8523341871)) (node (lf 141302345375905) (lf 990879885126008846) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 918828892453732493) (lf 3260743) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12550791331) (lf 8265105207707556298792) (lf 12550791331) (lf 12550791331)) (node (lf 13490512009) (lf 1062947930162167856) (lf 13490512009) (lf 13490512009)) (node (lf 8855504637150434525356) (lf 8707755000186771390490) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 2214797321) (lf 3539325) (lf 2214797321) (lf 2214797321)) (node (lf 132503030833297) (lf 1117002671636545600) (lf 132503030833297) (lf 132503030833297)) (node (lf 6107619411) (lf 6493947543058389352456) (lf 6107619411) (lf 6107619411)) (node (lf 16980549813) (lf 8707863092075386617892) (lf 16980549813) (lf 16980549813))) (node (node (lf 52229017165839) (lf 1080962876280012852) (lf 52229017165839) (lf 52229017165839)) (node (lf 1531963) (lf 792708304630841352) (lf 1531963) (lf 1531963)) (node (lf 12839492374438441861148) (lf 8117261023746805940236) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2089087) (lf 9445795937305731367006) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1105927) (lf 3277077) (lf 1105927) (lf 1105927)) (node (lf 125906229469349) (lf 7084324429206577840156) (lf 125906229469349) (lf 125906229469349)) (node (lf 70922862567457) (lf 846775146571595802) (lf 70922862567457) (lf 70922862567457)) (node (lf 1876069) (lf 11811553294) (lf 1876069) (lf 1876069))) (node (node (lf 114910844559497) (lf 3490139) (lf 114910844559497) (lf 114910844559497)) (node (lf 59927477723149) (lf 9298023798844391161900) (lf 59927477723149) (lf 59927477723149)) (node (lf 128657491869900) (lf 990906279244038224) (lf 128657491869900) (lf 128657491869900)) (node (lf 1974385) (lf 90170691190816) (lf 1974385) (lf 1974385))) (node (node (lf 120407194837147) (lf 864785690951942188) (lf 120407194837147) (lf 120407194837147)) (node (lf 1466531) (lf 1008923977697722454) (lf 1466531) (lf 1466531)) (node (lf 134155184283858) (lf 6493992579054663139336) (lf 134155184283858) (lf 134155184283858)) (node (lf 136905708437688) (lf 8191345257408394657840) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1318945) (lf 1080981567977685078) (lf 1318945) (lf 1318945)) (node (lf 68723839311931) (lf 999873892053663752) (lf 68723839311931) (lf 68723839311931)) (node (lf 53332690034775) (lf 8117306059743079727116) (lf 53332690034775) (lf 53332690034775)) (lf 70927023808625))) (node (node (node (lf 9740061028098481635332) (lf 3195173) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 15503532199) (lf 1117002669220626460) (lf 15503532199) (lf 15503532199)) (node (lf 141300197695665) (lf 1112497970349654048) (lf 141300197695665) (lf 141300197695665)) (node (lf 135255434215622) (lf 14764703758) (lf 135255434215622) (lf 135255434215622))) (node (node (lf 945853788618670227) (lf 3359079) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 130304007577741) (lf 9372062976718496792620) (lf 130304007577741) (lf 130304007577741)) (node (lf 6375989319) (lf 14899142750) (lf 6375989319) (lf 6375989319)) (node (lf 140753663525040) (lf 114359947362336) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 51131384569883) (lf 774704907478728732) (lf 51131384569883) (lf 51131384569883)) (node (lf 1564857) (lf 9150548947436481200212) (lf 1564857) (lf 1564857)) (node (lf 6510272537) (lf 103363220307976) (lf 6510272537) (lf 6510272537)) (node (lf 2072701) (lf 8191291226307494019142) (lf 2072701) (lf 2072701))) (node (node (lf 88521357631633) (lf 7084252369413516525592) (lf 88521357631633) (lf 88521357631633)) (node (lf 68723570745373) (lf 891789696731340812) (lf 68723570745373) (lf 68723570745373)) (node (lf 9371954918370892693662) (lf 108861046964236) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 141304359002361))) (node (node (node (lf 7379382255801213173892) (lf 3424567) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 97318121824421) (lf 8855211861385427648542) (lf 97318121824421) (lf 97318121824421)) (node (lf 116561924391044) (lf 1112497970618089508) (lf 116561924391044) (lf 116561924391044)) (node (lf 68726792429613) (lf 8117306067439661121562) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 10268893319) (lf 3391859) (lf 10268893319) (lf 10268893319)) (node (lf 35737416622121) (lf 9298023803242437673012) (lf 35737416622121) (lf 35737416622121)) (node (lf 184725470445649) (lf 8117197971152999383048) (lf 184725470445649) (lf 184725470445649)) (node (lf 1859795) (lf 8191147092427720228900) (lf 1859795) (lf 1859795))) (node (node (lf 121508719730843) (lf 810742500590780460) (lf 121508719730843) (lf 121508719730843)) (node (lf 8120639541) (lf 9298276029010826690656) (lf 8120639541) (lf 8120639541)) (node (lf 14967087323) (lf 129751499767816) (lf 14967087323) (lf 14967087323)) (node (lf 139105067180221) (lf 8707854109065387671632) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 7084274890716363292816) (lf 8855211858086892765208) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 139100905971885) (lf 98417028366350) (lf 139100905971885) (lf 139100905971885)) (node (lf 70925010313297) (lf 9445795892225754628108) (lf 70925010313297) (lf 70925010313297)) (lf 9482770506747171569856))))) (node (node (node (node (node (lf 90119) (lf 3195139) (lf 90119) (lf 90119)) (node (lf 8265006124671490523280) (lf 9297969744653746339864) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 9298023808194401697948) (lf 90167939727374) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 8657838113) (lf 936833390257324046) (lf 8657838113) (lf 8657838113))) (node (node (lf 106507) (lf 3277117) (lf 106507) (lf 106507)) (node (lf 101716168319113) (lf 8855446048566051340318) (lf 101716168319113) (lf 101716168319113)) (node (lf 12027736550504854511682) (lf 11006271524) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 13429788193594314358828) (lf 8117360110635189665818) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 14429708439) (lf 3375481) (lf 14429708439) (lf 14429708439)) (node (lf 11216124835161333678124) (lf 8855446060660679245876) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 132506252353737) (lf 720650709317566472) (lf 132506252353737) (lf 132506252353737)) (node (lf 8121131109) (lf 8707709969688055742500) (lf 8121131109) (lf 8121131109))) (node (node (lf 846764701413228684) (lf 1116987275252531244) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 8120639529) (lf 9372081028500401651824) (lf 8120639529) (lf 8120639529)) (node (lf 16846151899) (lf 792710503452491788) (lf 16846151899) (lf 16846151899)) (node (lf 141304224522429) (lf 129756331606096) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 73733) (lf 3293453) (lf 73733) (lf 73733)) (node (lf 55528088969221) (lf 8855446045267516456984) (lf 55528088969221) (lf 55528088969221)) (node (lf 17114341567) (lf 417806) (lf 17114341567) (lf 17114341567)) (node (lf 1153045214564843680) (lf 846766893925957646) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 9961593105863866925062) (lf 3260747) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 128655344124066) (lf 9298239969427482083368) (lf 128655344124066) (lf 128655344124066)) (node (lf 876623) (lf 1062952878165819452) (lf 876623) (lf 876623)) (node (lf 7584178223) (lf 120956614574106) (lf 7584178223) (lf 7584178223))) (node (node (lf 101165808427158) (lf 3506559) (lf 101165808427158) (lf 101165808427158)) (node (lf 8855234388183685070992) (lf 8855446067257749012544) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14295916691) (lf 8191047997842755108872) (lf 14295916691) (lf 14295916691)) (node (lf 1040503) (lf 103365904662576) (lf 1040503) (lf 1040503))) (node (node (lf 88521357615255) (lf 1080969473349779520) (lf 88521357615255) (lf 88521357615255)) (node (lf 12685107355) (lf 891787497708085256) (lf 12685107355) (lf 12685107355)) (node (lf 139103322218709) (lf 7305631306099873546252) (lf 139103322218709) (lf 139103322218709)) (lf 140204578693311))) (node (node (node (lf 1543626759) (lf 3277083) (lf 1543626759) (lf 1543626759)) (node (lf 8412526040113757855906) (lf 7896017197248293535772) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 96718788228421268288176160) (lf 936847139119169562) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 130307497681061) (lf 936857579513495566) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 936845490254913676) (lf 3293533) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 12684992677) (lf 1144024268058640428) (lf 12684992677) (lf 12684992677)) (node (lf 1810637) (lf 16577593424) (lf 1810637) (lf 1810637)) (node (lf 8657969201) (lf 8191147090228696973344) (lf 8657969201) (lf 8657969201))) (node (node (lf 981886983952621714) (lf 756688309945958424) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 93091568025198314593337380) (lf 1117015866312949856) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 122609976631495) (lf 90169080578056) (lf 122609976631495) (lf 122609976631495)) (node (lf 8523833435) (lf 129754184122416) (lf 8523833435) (lf 8523833435))) (node (node (lf 53328528793625) (lf 1080989264559079524) (lf 53328528793625) (lf 53328528793625)) (node (lf 68723570860077) (lf 16577003528) (lf 68723570860077) (lf 68723570860077)) (node (lf 105785658228184424664121374) (lf 7305703363693911605260) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 70927023611969))) (node (node (node (lf 92919001325703) (lf 3457321) (lf 92919001325703) (lf 92919001325703)) (node (lf 15503515783) (lf 8855401011470265925660) (lf 15503515783) (lf 15503515783)) (node (lf 9445602264933595545760) (lf 990890335050367008) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15906726115) (lf 15838576654) (lf 15906726115) (lf 15906726115))) (node (node (lf 10182981046451145162756) (lf 3195245) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 8707709976289488437388) (lf 1144024268192858158) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 647183) (lf 16577822828) (lf 647183) (lf 647183)) (node (lf 2023669) (lf 8707854082677108604960) (lf 2023669) (lf 2023669))) (node (node (lf 51129505521677) (lf 1134992877669023772) (lf 51129505521677) (lf 51129505521677)) (node (lf 1466535) (lf 9150593984532266614870) (lf 1466535) (lf 1466535)) (node (lf 8120967193) (lf 8707754990291166740488) (lf 8120967193) (lf 8120967193)) (node (lf 70926889361469) (lf 120959567364166) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 106113677910161) (lf 6346391613663047041048) (lf 106113677910161) (lf 106113677910161)) (node (lf 139101174472891) (lf 990890333708189708) (lf 139101174472891) (lf 139101174472891)) (node (lf 70925010329693) (lf 114358605185036) (lf 70925010329693) (lf 70925010329693)) (lf 141304358904001)))) (node (node (node (node (lf 286739) (lf 3547567) (lf 286739) (lf 286739)) (node (lf 11208532131) (lf 963880281621315608) (lf 11208532131) (lf 11208532131)) (node (lf 1564735) (lf 103362079457294) (lf 1564735) (lf 1564735)) (node (lf 123710025212065) (lf 1062934181702746126) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 1206980094170578948) (lf 3408193) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 792726454291169416) (lf 7084360464600666636328) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 127008023044231) (lf 1062947929356861476) (lf 127008023044231) (lf 127008023044231)) (node (lf 139104396091621) (lf 7305757414586021543962) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1677910025) (lf 3473785) (lf 1677910025) (lf 1677910025)) (node (lf 132503030849705) (lf 8855301948771138011194) (lf 132503030849705) (lf 132503030849705)) (node (lf 8855446076609906966728) (lf 891787497707782152) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 7852564533) (lf 8707755005684329529380) (lf 7852564533) (lf 7852564533))) (node (node (lf 990895282853224588) (lf 864786795630952494) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 16711622837) (lf 98415417606152) (lf 16711622837) (lf 16711622837)) (node (lf 1810525) (lf 9395355660) (lf 1810525) (lf 1810525)) (node (lf 139104127525053) (lf 8707863122861712195676) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 303109) (lf 3244303) (lf 303109) (lf 303109)) (node (lf 88255274414894044026257412) (lf 9372026936926361485336) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12819226783) (lf 129754385448974) (lf 12819226783) (lf 12819226783)) (node (lf 15504023779) (lf 999889283538255886) (lf 15504023779) (lf 15504023779))) (node (node (lf 97316510998665) (lf 3244369) (lf 97316510998665) (lf 97316510998665)) (node (lf 59926672416805) (lf 8855247897879028072492) (lf 59926672416805) (lf 59926672416805)) (node (lf 12175328519692063621130) (lf 1112503470458011718) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 8523702319) (lf 9445732849527552720922) (lf 8523702319) (lf 8523702319))) (node (node (lf 1269787) (lf 123154966773827) (lf 1269787) (lf 1269787)) (node (lf 1466419) (lf 9150666030031676768320) (lf 1466419) (lf 1466419)) (node (lf 1744981) (lf 6493974564656153624584) (lf 1744981) (lf 1744981)) (node (lf 2089207) (lf 8191246178216592326704) (lf 2089207) (lf 2089207))) (node (node (lf 122608365609119) (lf 117661167124566) (lf 122608365609119) (lf 122608365609119)) (node (lf 16845889723) (lf 936823497270362120) (lf 16845889723) (lf 16845889723)) (node (lf 9298167940976811344076) (lf 87970325725196) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 1153061708849987774))) (node (node (node (lf 11208302727) (lf 3178785) (lf 11208302727) (lf 11208302727)) (node (lf 8412526040113757855876) (lf 8855274910680699322396) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 106115691421857) (lf 12013748250) (lf 106115691421857) (lf 106115691421857)) (node (lf 15906676901) (lf 1062958370958917646) (lf 15906676901) (lf 15906676901))) (node (node (lf 188435) (lf 3277151) (lf 188435) (lf 188435)) (node (lf 15906349229) (lf 8855446056262632734764) (lf 15906349229) (lf 15906349229)) (node (lf 14832738445) (lf 1153035862407045200) (lf 14832738445) (lf 14832738445)) (node (lf 62129722499121) (lf 8191201133424225517600) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 33537319477275) (lf 864774701003046936) (lf 33537319477275) (lf 33537319477275)) (node (lf 9002857885867424759972) (lf 1117024662405972080) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1108007568553951382) (lf 8117360100739585015816) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980598971) (lf 114361826410556) (lf 16980598971) (lf 16980598971))) (node (node (lf 53330676293657) (lf 1135043455203901560) (lf 53330676293657) (lf 53330676293657)) (node (lf 68723839311925) (lf 806229005090111500) (lf 68723839311925) (lf 68723839311925)) (node (lf 123710025162911) (lf 8707655913298387664908) (lf 123710025162911) (lf 123710025162911)) (lf 70926889525345))) (node (node (node (lf 92919001325701) (lf 3326257) (lf 92919001325701) (lf 92919001325701)) (node (lf 26940786663433) (lf 9298239962830412316700) (lf 26940786663433) (lf 26940786663433)) (node (lf 680003) (lf 16577200160) (lf 680003) (lf 680003)) (node (lf 2056427) (lf 7305631313796454940698) (lf 2056427) (lf 2056427))) (node (node (lf 10182981059645553180676) (lf 3342701) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 3288719375) (lf 7084387492795500675124) (lf 3288719375) (lf 3288719375)) (node (lf 122059751022790) (lf 5682227753418909384712) (lf 122059751022790) (lf 122059751022790)) (node (lf 2007219) (lf 9445732852826087604256) (lf 2007219) (lf 2007219))) (node (node (lf 6241624093) (lf 1080950781652107294) (lf 6241624093) (lf 6241624093)) (node (lf 2023615) (lf 9150666042126304673878) (lf 2023615) (lf 2023615)) (node (lf 6376104027) (lf 114358336749576) (lf 6376104027) (lf 6376104027)) (node (lf 114852675792889672658419772) (lf 8707863110767084290118) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 123705863938201) (lf 8855148807692109463576) (lf 123705863938201) (lf 123705863938201)) (node (lf 103916399599773) (lf 9396215820) (lf 103916399599773) (lf 103916399599773)) (node (lf 6510338081) (lf 120955675049996) (lf 6510338081) (lf 6510338081)) (lf 141304224686305)))) (node (node (node (node (lf 1204357) (lf 3227913) (lf 1204357) (lf 1204357)) (node (lf 1859747) (lf 1144024266716463128) (lf 1859747) (lf 1859747)) (node (lf 8523358271) (lf 114354578415630) (lf 8523358271) (lf 8523358271)) (node (lf 141302345474257) (lf 846764694902669326) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 95118293082253) (lf 3162439) (lf 95118293082253) (lf 95118293082253)) (node (lf 12550791341) (lf 8855301938875533361192) (lf 12550791341) (lf 12550791341)) (node (lf 1035945575462789254) (lf 1112503468981616688) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 139104127590573) (lf 8117459189826991996954) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 2214797321) (lf 3375485) (lf 2214797321) (lf 2214797321)) (node (lf 97318390276241) (lf 9298167921729048674362) (lf 97318390276241) (lf 97318390276241)) (node (lf 8855446076609906933904) (lf 9126920200) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 16712114357) (lf 120957285662756) (lf 16712114357) (lf 16712114357))) (node (node (lf 52229017165851) (lf 837768496401563700) (lf 52229017165851) (lf 52229017165851)) (node (lf 12416524441) (lf 1112477078017802248) (lf 12416524441) (lf 12416524441)) (node (lf 68725718556701) (lf 6936669403027247153164) (lf 68725718556701) (lf 68725718556701)) (node (lf 9445872513899808129212) (lf 9445795936206219739228) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 11074117765) (lf 3178773) (lf 11074117765) (lf 11074117765)) (node (lf 125906229436579) (lf 8855193845887406506012) (lf 125906229436579) (lf 125906229436579)) (node (lf 35738356162593) (lf 806234503587856410) (lf 35738356162593) (lf 35738356162593)) (node (lf 15504007331) (lf 936845484885409806) (lf 15504007331) (lf 15504007331))) (node (node (lf 114910844559501) (lf 3277139) (lf 114910844559501) (lf 114910844559501)) (node (lf 33538124849165) (lf 8855274919476792344620) (lf 33538124849165) (lf 33538124849165)) (node (lf 1794255) (lf 1062958375723958342) (lf 1794255) (lf 1794255)) (node (lf 13503521123394619293742) (lf 7674584212968361459744) (lf 13503521123394619293742) (lf 13503521123394619293742))) (node (node (lf 85232590831888008332066826) (lf 774704902311346204) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 417811) (lf 9372062987713613070400) (lf 417811) (lf 417811)) (node (lf 761941) (lf 8191075019440519381000) (lf 761941) (lf 761941)) (node (lf 140754200477940) (lf 8191291214212866113584) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 999903581619609754) (lf 138551888052348) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 35738222026805) (lf 1112510063367127048) (lf 35738222026805) (lf 35738222026805)) (node (lf 9298154428528259072156) (lf 6936714439023520940044) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 70927023841393))) (node (node (node (lf 891803995751907463) (lf 3326241) (lf 891803995751907463) (lf 891803995751907463)) (node (lf 11342766243) (lf 963880281889751068) (lf 11342766243) (lf 11342766243)) (node (lf 141300197728433) (lf 1112479278651703328) (lf 141300197728433) (lf 141300197728433)) (node (lf 6913024071) (lf 1062963868517138446) (lf 6913024071) (lf 6913024071))) (node (node (lf 10403111059) (lf 3375461) (lf 10403111059) (lf 10403111059)) (node (lf 130304007577765) (lf 9150666019036560490540) (lf 130304007577765) (lf 130304007577765)) (node (lf 6376005711) (lf 1062970470351863900) (lf 6376005711) (lf 6376005711)) (node (lf 132507057660081) (lf 8707755003485306273824) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 6241361947) (lf 1134990678645768216) (lf 6241361947) (lf 6241361947)) (node (lf 516153) (lf 1144052857240010876) (lf 516153) (lf 516153)) (node (lf 8120885333) (lf 7305757404690416893960) (lf 8120885333) (lf 8120885333)) (node (lf 16846250171) (lf 129754989428796) (lf 16846250171) (lf 16846250171))) (node (node (lf 10625756967207516225560) (lf 6198808653873847435288) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 33538661785629) (lf 846753699786547212) (lf 33538661785629) (lf 33538661785629)) (node (lf 8265145767599913156766) (lf 7674737324360576057356) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 70926621089857))) (node (node (node (lf 110512261177481) (lf 3522869) (lf 110512261177481) (lf 110512261177481)) (node (lf 10920724719606218145828) (lf 9372080982320913285148) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 15369674957) (lf 1112485875990003748) (lf 15369674957) (lf 15369674957)) (node (lf 59930565189677) (lf 6936714446720102334490) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 5838725143) (lf 3309935) (lf 5838725143) (lf 5838725143)) (node (lf 12819243183) (lf 9297996781644673400884) (lf 12819243183) (lf 12819243183)) (node (lf 184725470322766) (lf 6936606350433440595976) (lf 184725470322766) (lf 184725470322766)) (node (lf 2056419) (lf 7305703376888051138596) (lf 2056419) (lf 2056419))) (node (node (lf 121506840682651) (lf 954855489643642920) (lf 121506840682651) (lf 121506840682651)) (node (lf 9076653869361316282518) (lf 9150666047623862812768) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 6376087579) (lf 8707854069482969071624) (lf 6376087579) (lf 6376087579)) (node (lf 141304224768237) (lf 9445795924111591833670) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 106113677861009) (lf 9371702677753190219800) (lf 106113677861009) (lf 106113677861009)) (node (lf 139101174472877) (lf 84665818103822) (lf 139101174472877) (lf 139101174472877)) (node (lf 6510321745) (lf 9445732841830971326476) (lf 6510321745) (lf 6510321745)) (lf 141303419248833)))) (node (node (node (node (lf 1335443) (lf 3178765) (lf 1335443) (lf 1335443)) (node (lf 55528088969251) (lf 8265105198911463276568) (lf 55528088969251) (lf 55528088969251)) (node (lf 8523341855) (lf 122052099334158) (lf 8523341855) (lf 8523341855)) (node (lf 1153045214564942032) (lf 999887084514967566) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 918828892453707908) (lf 3342663) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 102266259734690) (lf 8855446054063609479208) (lf 102266259734690) (lf 102266259734690)) (node (lf 114912455614601) (lf 1112518862144634928) (lf 114912455614601) (lf 114912455614601)) (node (lf 9298240007368015970476) (lf 9445624763136495632410) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 88520954929289) (lf 3359103) (lf 88520954929289) (lf 88520954929289)) (node (lf 132503030800529) (lf 1144024269400817728) (lf 132503030800529) (lf 132503030800529)) (node (lf 6107586579) (lf 6936669400828223897608) (lf 6107586579) (lf 6107586579)) (node (lf 16443547861) (lf 9445732855025110859812) (lf 16443547861) (lf 16443547861))) (node (node (lf 52228882915343) (lf 1135006071808557108) (lf 52228882915343) (lf 52228882915343)) (node (lf 11585104751533025091634) (lf 792708309194244104) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 12839492372788973043740) (lf 84671790792716) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 8658083935) (lf 140753327095916) (lf 8658083935) (lf 8658083935)))) (node (node (node (lf 1006706695) (lf 3326229) (lf 1006706695) (lf 1006706695)) (node (lf 125905424130181) (lf 8855211860285916020764) (lf 125905424130181) (lf 125905424130181)) (node (lf 35737953509409) (lf 1112492472388780058) (lf 35737953509409) (lf 35737953509409)) (node (lf 59930162520101) (lf 1062946276330831886) (lf 59930162520101) (lf 59930162520101))) (node (node (lf 114910844690577) (lf 3178845) (lf 114910844690577) (lf 114910844690577)) (node (lf 11879686309) (lf 963880282963492908) (lf 11879686309) (lf 11879686309)) (node (lf 1712333) (lf 990906275217506384) (lf 1712333) (lf 1712333)) (node (lf 8657969261) (lf 9445471644047699640352) (lf 8657969261) (lf 8657969261))) (node (node (lf 837756402579759250) (lf 1080987063388209163) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1466515) (lf 1080981571735781462) (lf 1466515) (lf 1466515)) (node (lf 1761367) (lf 6936714436824497684488) (lf 1761367) (lf 1761367)) (node (lf 140754200477880) (lf 120958090969136) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 18144022470681) (lf 1080987065535823968) (lf 18144022470681) (lf 18144022470681)) (node (lf 33539064504365) (lf 1112511162878771208) (lf 33539064504365) (lf 33539064504365)) (node (lf 69825364451359) (lf 8191093036038052151308) (lf 69825364451359) (lf 69825364451359)) (lf 70927023808609))) (node (node (node (lf 1188963496369373188) (lf 3227941) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 11745419427) (lf 1144024266984898588) (lf 11745419427) (lf 11745419427)) (node (lf 141300197695649) (lf 936836688792412192) (lf 141300197695649) (lf 141300197695649)) (node (lf 135255434215590) (lf 1062970465587003406) (lf 135255434215590) (lf 135255434215590))) (node (node (lf 3557007385) (lf 3408231) (lf 3557007385) (lf 3557007385)) (node (lf 103915460010125) (lf 7084360467899201519662) (lf 103915460010125) (lf 103915460010125)) (node (lf 647239) (lf 16577708126) (lf 647239) (lf 647239)) (node (lf 132506990543024) (lf 8707800039481580060704) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 2214830093) (lf 810733704497758236) (lf 2214830093) (lf 2214830093)) (node (lf 1515687) (lf 8855446078252865290324) (lf 1515687) (lf 1515687)) (node (lf 8120885273) (lf 7674737322161552801800) (lf 8120885273) (lf 8120885273)) (node (lf 68727732019293) (lf 114362497499206) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 123705863954589) (lf 900805697581842456) (lf 123705863954589) (lf 123705863954589)) (node (lf 95509714830349899919622172) (lf 891811141905858572) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 9371950412022486253726) (lf 8707754992490189996044) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 141304359002353))) (node (node (node (lf 7379454313395251101828) (lf 3473719) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 92919941079177) (lf 1080973872335814686) (lf 92919941079177) (lf 92919941079177)) (node (lf 125358017413252) (lf 936847139790258212) (lf 125358017413252) (lf 125358017413252)) (node (lf 13429788193594314408036) (lf 90170288537626) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 14429659287) (lf 3424627) (lf 14429659287) (lf 14429659287)) (node (lf 62125695688745) (lf 1080973873812209716) (lf 62125695688745) (lf 62125695688745)) (node (lf 132505178595529) (lf 8190984947447971807240) (lf 132505178595529) (lf 132505178595529)) (node (lf 1859763) (lf 96768029491236) (lf 1859763) (lf 1859763))) (node (node (lf 103914654638221) (lf 837764098355052588) (lf 103914654638221) (lf 103914654638221)) (node (lf 4362543145) (lf 9372063005305799114848) (lf 4362543145) (lf 4362543145)) (node (lf 14832853203) (lf 140746616209416) (lf 14832853203) (lf 14832853203)) (node (lf 139105067049149) (lf 9445723872015111913552) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 8264866511433774596240) (lf 8264925054926368129048) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 139100905971869) (lf 87968916439054) (lf 139100905971869) (lf 139100905971869)) (node (lf 53332555735073) (lf 738675003700232206) (lf 53332555735073) (lf 53332555735073)) (lf 9482770506746634698944))))))
set_option maxRecDepth 524288 in
private def p37177 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23161ef90f111da139c25384a51c9e1a0c47588f5118a43d48798e48a1eb02d42628ffaa1e705bc86f50f189b2139c72350ed8b12050a86ec217054d23b627388eca1ab00cc09082870109431e250851091db393c86e8d8887bf0f7c0b090ea910f00dc86343df87be0acc87343df91da13641ef90eb0872139c2538e471c9e435c3418e2911d623d4443834507c50f7e47684d921d610e486a80b121da0ba427384a71c9e343c34188e711d6245447a886b110e0c241ef8271073a38a416490ef84220a7a876c439094e0c1c435891511ce1a0c87350d58872129c7b0868311ce23ac48a88f510d6221c18483e304d60d041a290d4a1d7139c70c4da784220912476cda7219612a425390e70d0623b44688827012643a62738d88a1cf139c72750e58bce1672871c4e31ed943862718f5ca1bf14dc2cf50dd8056429a86dc0170289436625d82a6a1af0b247fb50d59e12434e01b90c184224302868c589028d433e30885149b4f05ac0b08da6a19b23d444350cb85660ac46ef50c9911620a285cc4a9217140fe25484a5207d431e164809e90ab23d442a50c5922a2302861c60509f943061648244a17f15f42ed50bd82d2167285dc60309f942e60b28092a16f16240a050b5918a23d445884fca16720a444588b509f942c655e8097135542be0c08098a15b009404850ab89fa0c24854d0791165429e2539088a14b1ccc39785dea14712cc25890a18e661cbc2ea509f8422008284ec3670dfe197a84dc183040d42660128060a12f0e9c0a1484791ea211a84ac211054d424e01a8080a123014424e8494a11f285c2b38b54a11b0b1c845c211049142268408090a10f0b4c1914fb38eda0af40b886831f66024a842d063118d420e19f833d004142067d98682a0ff09c4115507d8bee1814771507b8bee37b283cc8d110d941de45a88c909ea12942cd5075a0ea41dc2f585f71f2141de83a8f7f0bc63e1283ac5ed0c0617e47bc5073802e41c6268809ea0df3eb41bb8495092e095c27680210a56153a836c4cd1fb941ae043802b02be023a834c07f00fa0e5c0935067806a11fa832c02b012a3ecc340506391a223b2830c4cb013d17761cb812a8bb3177425b85d8a0bf12e425d85d6a0bb040c2a7501d8e5e10b480e47ad8e5e1eb282dc339071a0d4282cc1830a79415e02f882b9056244c409505586c20d740dd50538c1e16d2454c8a9095d4146048904f89ea4136414888b1169412e0308817920a205a7f8c72d1fe11cfe396873ea09320b4823c91511cd3f3e1cd8fce87430ccc1d0504586c20d740d94921911a247e490891ea08715dc0cf8136a08307c4234503f81a204da81ec78f0b6940ee09b90399f6e207a81bc5230aa140d64658913115521d648688749103248444050338e5a0e647e747398e5a1ce2818c72d1f9d40be38c868f0f2106de38c81b69f8b09dc1ac8fc510c940b638e835290ef05bc6ce480f901e21da815c72f0e921ea247cc33907e60e2438e8350901b2034441839e90cf23e4433490b9122243448550298e321e521aac33906a9409e3a48792a04b0ce41c48350836f1a3c3c941b5836a0db40db502383a62084810c91510a1224e4078892a03f3a9c6f7814d1dc9238e47c88e291f71cb438b838f0e71204640888fb0dc921ce48d8872a03b1d543d64879902221e41ac48dd9242237280dc7490e0540663908352a02f1cbc21887ae8217042c1bb501586761cbc3aa8702869f0ce41a7435386720d4a809c745073f0ccc1cf50118e921eaa807c66b152708441504a8f872e03fc094483d91ea20f23cdc58302810d3619c834c8f2f1e6c3748796946b28d454783c11525403639980ff0a46153a805c72d0e262872804c7190f32401e37b8652a0031cb480050058e361e6250dc3591f8a223231bc72d143511ae39882610c6e197a096c6e90df214f2092c12d06c20492234c46b06ba11a2801c783100616bc800c3990e2a1cf27ffcb2d16f61f5c5bf429186ba0dac1484ffd965e2e0c3dd8b849ff706047fcc03901311fa63f484270f593fde01b8fb088bb117422983769feb0b8c268803701353fce1b584649fe30e5439f4fa980723ea27f6c72d1fd93fbe01c84cb01353fb61cc873e9447288c1b687ae94530b5404d4a238e5e153c37c87a8852b0974330428f851e0d7c14a4a1d87321cf22abc557143a288c2aa8a289fd70e6c39f4a1b87361cf22abca19143e155c50d4a198ab6158450c4fe984ca18bc32f4fe78e261cda7f2c02d055a02447f1c305104224544354fe1904a3f7e47a88c49fbb19ac25e4fdb85a21a727ecc6d70a29218e46888629faf0e940d4813e9fab0bbc0534fd38eda1a12048c08701213f3605b8fcc9fa309c402280609f9f1c4439d40a78112029a7e6c2c31f613f2e48d88fc912f244c44b4fc98d861a027e3c35910e23f1649088789f870a1403f4fc1822e074a7dfc04b014d3ef640f8fbb922620aa7dcc11f06ed3ede48988409f6b210c48a882c9f6723b446888269f63131404d4faf9046217e482885e8a3312d425c85108a2f145c25885189f5b1cc412e83769f5710b43aa83b2847f08cc11f80209f53132c23f4fa7872e03fc2a88fa3025213b402880790929112620a81c908913e9612e865e84530de4198822907960d1a7d1c0ff0a9d2db6394872b16d93e861bc83b70885) (ReplayFast.packedGroup 6 0xa26140828906ed28660258488923700fc48cc81f1f76029a48ac2ef0151244e33288f4921b131c833490580a2427a481cfbb12030bbc7df48ff804a451a47ec4cd200523d6043906491e3148c7d348d9805640ea46ac4d509ed2346045904291431cbc51147358ace286232cc7290cb11c9639287348f431c9c3d04135811604d209cc08b0271121e2368486891711b42454137811604da054c08901510d1e19883468147022405140ab811202aa052c089014912262368488912b10447d0408f810e023a049c087012502560438094841b22541064885912a2212445c90d1141216e486885a9017222c40548499116212241fc88b107d20d6445883490fb245443e4013922a004a42ec91510b915ee46a857a9197246c47e48079236201a45ec91b123122ee48d88d89107246c441488991a22222290c8f50a4122e647a88ba9013241440448b7920a22e244dc905113521ee489887a900b244c40248a7922623c2452c91311951b9648186e49147240437248a191fe1b922bdc8bd0af5148645b8520895f229c257487f914a12ba43ec8a3095d21ee45084ae86b321fc1ac485b90fa0d6242cc87b06b1083642d820c900f21641064013900e004a405c80b002520264048012900b20140094fbf89c202247df4fcf8e5a3f3a3fac7f51fe14046295905c9fd71cbc808439987321ce23f4c72f0fd13fa63968fea9fcf1cb47f34a1d8e5a28723d8c7311fd10a5639882948f531cbc3d447af8e5e1ec23d5c72f0f551cf6396873c8e6f1cb439b470f8e5e1eba06ec33f01b90d4619c83508cbb1cc432e42298e1e08a27d2c7311f49197e398865e8cc31cc43304fa38e663e8a2a6c7330a99153e399854e8aa71ccc2a9509d8dea4272807c2cb201d2db63928b6c919f23d4467503b810e054c068903b0129458e0288033050a458624e807ea2bf0afc549515d857e09228adc2450e42409288dc0911043208448a911aa2b300ec263853b0ca2120a86ec58121b9427e019909ea2af150c25784891146245444c48f791a223da8aac4c7094611fa8a9c79f0d71087610e80e4a2a3116c8a6514f8e9e0a928a6c04d229944ee043913aa28b02b48a2514d809e0dda8a5c0b3215f133c85751498cca1ae28a3d09900be0e147e24ffb898e02cc7fd4085804e02128a2c4cf0302450e0188098a283156402f513b804a44ea89fc05f103b222c40e513d898e3fea89dc08f105320a444588b509ed44e60bb879aa26f208448a8815010b046c02f40838106005404251358e321e4a899c4c10c2e1452898c76d0b3944be08e85fb03b13f2e022910e849f0d643728fcb10f5091e1278019048d43762bf870291db137c4764843922a210a810c66d21b9230681088c0a25b12fc23e512b902a328e48a8820994332846518376a25304740928954a24f0114892c027221d448e01d847e9f570cec7d551218afa16c288fc7530f5944763b68682a237205402f43b3867610ac1d95119935a26943df89a8a22f0cec1d945518e66154288ac2990979210642080e7122620da889c439060d44464108915102a443e08e805e8143137c050510b85923fba884c2c9220b084415248e1921a238287dc16b02de378a437c88b10dd43e608680e6a163148c38148fd91fa1b9252ad0b114a943c600e8248909b235442650eb8a6e166a050c0a11e9943a608e8062a1cf065c2f78fc0a1c7046401380e6a1731104303811903b135a62cd8af5a18a22b2504c63d0a5e120a473c8e7122a22b241cc81507bf245441c40a19ee60f7c050876d1ecd028605090e290db209442a81d89077046451346398076120a050d0f109820f7c3ae860b0afa16d40a480a1030205ec31c8e4f1dae3a740c98439207e2104489884f0232074231cc60b09821d742be85b502f606040a484d30eca43ac21c86391ca23a7c0c990fb1ad21cee05890c68c731d7430584c10afa16bc2da818121d610e40bd814909a6442c01c853b0a72046431c819121f118e685285d70aa2040c31c44a98232039a050c3df21e2432c873875d0c1613042be85af0a5e16d40a4873b087212a425390e9217200ac8328119104e2084411863d11a22454482886d10a220ec184830703a203bc13580a106820d14714803b22091f962ea8733020e154231cd0a50bae176c2a887a306d2042438184bd0c72008239dc75d0c1613042be85af0a5e16d40a484d321d605dc29d85390e7606440ee8ff7094212a4885903f01a22104489881f106e1f9404a80e7023633e23f2c02b004e33e239dc60b09821d742be85b502ee1d9417d84d3214a175c2ed855106c20da41b680ff06a23eac3f2873b08ca2bd41028a090176046c6b447e589a6182c2be85db22120ef41e78af50fca2bca886c9051075442e2738e04a213134c305857d0bae42943ae84c10b5e148c2a880ff0bb616d488480bb03e2282408d84e71a1d282650183c31411442628a87e704092bd61de83cf15e228042b38af4a20f046c031c02700c54416108824aa20719b425e51018cde43f287fc4bd21fb19b438150fb822e43e681f81d121ef2104489884ea0a715f482950f383b2438645a88579116215a81bc733206d42de26d84d71c9523b626c90e087bf0f7c2738e40918b06ac85b43df89b20f7c47688c49fef130430c851091db0aa415582b321963d8478780b51fed)) (q (ReplayFast.packedGroup 6 0x22d2995c19301494ca62ff84f4a64f22ac2795325903a22d294cc02525314c8e3c185aea643226c457531fa09a023a57acaf50b414c76340931b91ce235298cc8b309ed4c5e46a9315a09a0242989c57510f94c4618280a9261f3eec434530d8c6618bc0108497092a13b4808530b8c1a16d2984c4ed20194c1e2768494a60b3eec977530380360202980c58903714bfe41a88a8a5fb11f424992fb8a72153a97cc74f222d4bde0149196a40b134490252f584d60c9a979c00900b94b2e2c392caa5e3161c2c292d0a5df012c27080a490ff226c43f52ed906a49f2960c11d25814bae2a59068a57300c495c4fd589ce3f52974c4cf02f60262973c7630c021682972c37d0e494b8697080e6a5c716d42d8871b0e961c0a970c00900bd4b7e068929ca5bb177c30692db8eaa10b43d5526ba2d249ac41752d9917a1dba45cc0af05ba026a44ec8b91139286e50d8442a5af148c29e52d5833a17a494652d38b1a162c968c6450c961c0a967cfdf095d4b368ea927d106a2322965c66f097940fe01f903ea593009c01f910f102a204c4218fbb207d4b1e2aa8488a58b064c8b452c382f64af2960c03f251d4afe2658886a57b0b0c04f4b3f8a862cfa95dc03909964ae605792b78586026a95ac89b10894ace266869c9f9319947e452b18e32194a957c57d20d94ab6271887aa55720fc46452a98cd60b2c917521d84224872953c55903a54a962958550a3ab17a48ea52a3a53e3f2a8cbcfcb008a13748cb52a18afa16ba94fc815194645aa2a4c5490a5949be2a3852c910b00949378fca8dcb2214372529d832e4a6e2bb8136843b0874402529982be4a5e904910ea52b11ac24c5293a48612f2948c575032604dc87bd0f703a5444601f9110a37315d40c991b9026d09ee43c886504f512a629b84a8a51f06742f7928da4fa4a2e0e9928990aa20c2943c8131f7649f2942c03300fa020414280c6a50701541bb527d89ca49f2940c125128540fe0c9903f014949fe06880e6a4fb0674052527b8186045c0928950a4f349b44165277809613840c9814d24eb02947de808ea2bb08448ae5273803e0a82095c38d025549c608e9146a4df2054936cca320d549ae40b910ea4d30a84152825924cf10a417c52658bce1662931c03924c30b44830525f8072027a92ec031015a026292dc4d105c600dc04f525989a202cc16e809ca4af20f44125255a21a2112929c2ad0121494610b863a91b3067c46c524f85ea0a82926c4e5033e02a2925c0212493149c29e52478c3616d2922c2150041490e33492418cce1c0a917c4cd245d48fe8078211054a10a417c835f04b248e291ec72106a948ee068815311a148e612282490c9a0d4291bc6d50f061a7a91ac34101d548ce05c80350992193c16b82850906091c1248723003a01ec0908350a463132425e522f8d3a1a843c186e0a45b16341d88144a457139484f5229858a1a7290fc4c9243d489e8c7922590560172911c8131f76463a903c4e5240d488600f8248a43f193c89151d19f7647447df5215855a09c490a521d8596092290dc5810b06445a89bd1372159486617492178cd60b141505215a15a208c40b9106a42700fc90552118b161c0a907c15323314836022920b804a05b4410c11b1042023a89fd13f113d4826895808ea40f067c05251558076193c8aa520585a2026a901c543135d476e16591daa4030bbc8ffc0951f7a3efa8fecca30129470e01a91c2a3f70a2403d51f9899a1e0c34c48f1899212743279066850302e402884c9006a12748e1906708fa01fc32282810cbe23c28fbc82d1946024a8fac2d11fdd47ce1c5872306a147c605991ef85ba3fba8f6c03b0c9e120a8f5cfbd012947a6401880123cf1d243d751e5885a1d543d751e38c5e197a471c4b109721a721acc8e306b14786291854ea3bf09c4825d04b231f139c8c7504b807e009c825882ea3bb211c25751db8076193c33582112396093412491d987160d428ebc575027147562b7859a9f7304847dc51a78ade469a8e9d0c9011d23c64788496a3a30ba480751cf8852445a8e6c5c5119e22728e5c4c90c961a8438d8482a3932264493cca3011d213642689270f41471e2be84ed20d9471635085ad0905470e24e805100f947060688157026d46fe1bb91bd8202041401051bb9f7602928dcc847106202928dbc75d0d0946d63b186cd0d0d46ce1388029236300fc08d805ca35f20144098060a35b18f423f410f821e01728d5c47d23531c7c32951a78bc6166a118c02f0462282407651a58a6e03b28d1c0510041468606e8020a33f1d8c3668682a33b02b48c8519b905a210c8ccc0d1026d465e2a18813112e12228cad14d00f53fe62658ff8a32702cc8c8c2c31fdd088607682211015463e01f8fd4a31b02e423081fca317118405c8204a3131114441888ea30f083c01051858d06460e256859ca30319243288702a2ff14cc445517d823e0a228b0c03500a245828bacfb70aea45d409b517b82da024a8bcc56f10f945de7db8575027245d6008887aa2e714dc2d051718aea45be0688138a2db00cc142807aa2a311448a8516b804a023a8b4c03f0149459e15a90aca2cb0ad482e5147807e017a84fc03f014d4196651905d80560242821c0910002029a81dc04b2007150c2444fa7833e23447d0c0090149288e33282ef0d71) (q (ReplayFast.packedGroup 6 0x24aa53c28501720cb2326c2e10cd651ea323c64d0c8e1c0aa52d3a12725528e2f292e4a943116422a86e0a93f00d4240549d8eda1994840549b871a04a2a4cc2530cb318ac32c43f787ee1e5a9edc4d927b5525e7fa81f324b552561d382a2a927138450c54918c0a0474a1b548f85964412891c4bf2245523626c84f6a91724943d0548989a20b9404e52eda076012c976889ea90f131405b8a28a90b15d40a88136a90705a42f4856f2261520601882cd1f6151fe30184f4a8fb12fc24d847a9433225c7dd804b1432029429f93c8a8f708441d382a4a8f3011424554778c161442a3ac2b5012151ce9658702a8e3191432590dd0b5d51be25382bb0d0151b63038a10a8d70ad485352a3804a059c9515469820e153aa33c4bf093611f2a32c07d092603fc83451d38b3a474c4645463817e145a296c0db0a59518626186110da6143aa2fc71b0a7950fe302811d287e13f2a2ed039011d4c8e2be860d2645516e0b393c1a782024aa2cc4c522854a0e012943680a7014c9415457899611f2826c02b011e413446a45dd80e61772a2ac07503d6049227dc60309f5514e0928556a8a305ac0af8ed2a89f15f427685d4a89b00e4241544b808621e2a24c4df0911511e42a9445916213d2827d04f011d510e042932509f5510601f8084a87f4c94031543d861a0a7aa1dc4930a0613b431354398f121e047cf5437807e136ca1ad34100bd50ce2758510a8631364a10542f812250b665188ad2857136436484f6a85300fc88d5427898e120aa12c31908d1508e26a94218c0a13d2a0fc4c7283b00d4241541b8a7e50662708a18a82f136c27a5415833e45a2a09c16b28230adc04a540f898e11eaa06c5a70e361e42a05c4330e1d4ffe2678185013d4c1e2a893070a9d2ad68c08638947b0f441eb83c515dd28ee51d8aa914720edc51e4aa994760eec1e08aaa8b73135c2dc4a3b94762aa41e68ab4957b0cec19c93fe9573060c2044ab3a8162af455983b71571502ea058ab507862aaaa05c3bd079e2aa288dc025223503f607d81ba81f303f407c8020a813136c053540789b6415e01f9057014d304e01f804518255016602803f1731500e1ad8369025150060c187870b654ffe0c184590f0e101a9fec8ab09ed3e9e7db8fbb09ca3e9a9fdc84711614fe62b289c8a7ef49345ac882d000647f29fac10300413ca619e821721b93c1e108803304953bd6022808496831c8c1a94b3d857a0aec77a4987930e3ca415b8f00930f0ac41568f069307260c4c0855b130d285638a873c941f283c59e8a110ab6285259ec55f0aba2d1a507cb3d141e159c5a053f389b602a29f8c04b09c202aa9f7c5eb25cb135c27d4db7856a0abc1598db6923b1c24972480f901e24729f6c4db1c694fae025803f1a954fa62f58e64a7cf12ec259809f00320a929f0d3e1060d4f9626d84f6a7c7014c24a53e1a0ca21aa5b3c05721052d8618380a120f24c625aec0d102aa2d6692687359f6a23422abc5570e6a2d642ae855916c12d665ae856316cd1cd62b287350abe2d629efcc2f1f7e32da9eed14d01014f662638f17097e3c4c2fb93d9098e3c5c2658dc12726328c45684c91e4212fc78984a527b71b0427c53d9898e3c5c2658dc127af14dc9e153d58cca136443d53d38d9e13e29e8c67310f54f3e0b68f16a37700fc8dd881ea79b05d49ce53cb856a1b0c34153c98322175a9e3cfa1026d4f160c88204a78705b49c993c19fc2166a9dfc6c11e414ef6827906aa77715bc26b887ca773012c24545b98bd613d22d9c5b3096616e29dbc5f709e94b260a592c8a76b053415a8092a73f328c7dd939f011d041608280fb00f922e601888b8a76722fc2ce53b18f3e171a9d7c18505b202729d6c017013142068408094a757115419453a98b1206ac2eb51fb9f7247ea8e0c57523814e9e16893a58cd60a929d1c537234d4e8682684f8a3f702e48fd539f800202929cec4b509660e9c9cdc1452733007c1525397915a4e56651939380564e460b6808ea71f0114244503f822e052c06880e7106e3eec7db903ea71b0e9c0a248b989a222e2351c70f0f520d7437487388d371a6c25a86a2a717099432f425f8042420c12f83768e9b1d2c3a684bca71307840dc5387802a00741265385898e12f29c1c4cf030216c29c0d00b200212029bfc8010ffe1c4450e537d8982186428a51178842445a9bdc71d0e9e445c1ae8429201e0d3a9bcc7bb26ef105c2225375882a11129b9c4bf20cd4dc61ff905aa6df1b3c46a536d89b613dc99680a68f5b1d243d6536b816e02729b4c4c30a1d43962b790e4a5ff02240cf857725fe02929b3c0b301394d9601682bb01214d8e46a9361a65a3efa9afd32111a94d7615f82110976160c2c08a93054a0bdc88b535b85aa027a9acc167263e4ca29abc4330f5d4d562fe93538d8a13ca9a8c75d0b5d4d3e43d88e50d0528a601b8a28a69b12e482f85d508661eaa9a5c1770b0616c29a4c0cd0f354d1e8649076a68b00949a1c167011d4d0699284f4a67f160c0a2533da376204a99dc4af26733f7c2cc52418d461a743a59240a66f00ac0a980d1011e207c4118897221a1224963855d01cd4b3e8d3856f259d4cc66519331115a13d299ac5af0ccf19a4333853b266714e43815331808a207c4118897102e12242ae805ea65f1184196532d906a) (ReplayFast.packedGroup 6 0x4ca246cc57711b14d5626c935494471b0c5114fb3810e3ecaaf2c0272bc941fe014907eaac71314ab1554d87fe5532a98c6152a6140ee270903aa07f009c81f4b3d856a2cf29c4c42f2711083619a820c900f0cd4403452188de1482ae8c2cf2ba1573e26895ceab4712fcad154ad806652b2aabc4172aad4ee627093b8a8c313aca30547b858e51eaa40c0b12901500630d9400a75f133c9d7536b898a4daa9bdc3ed26f545c60ab9170aa37133ca8d548f8cd6523aa2bc03928ad5136265944ca4a319b49284b41871a2d029b8c71d26e1589607f9036a0231ccc80843998e260e62b11c4b90d3d5886381834b0499587e3cf961d93a226b43e689d2aa871334aa1561b81721154196561989d257027ecc0bf1fb1585e27586131fb15856274849f0a25584e2c181770b69570605e95c0ac231104183560f88460be2b06c8ad2c171814a0b56098f1e575aafdc0bb2bf5581e266878f0cd61a7ab02c56f0b89580e0c88146ac030e9c9cc813ea06b1aac2e346af8ade179435386af294640d42e355ff82b6475a7e1c0331f85475e19b833323ad57f60d48451040557ee274849f1fed57e63178fa4abef046c07255f5907a206404255f38afa183c2d855f18bfa13e2af7cca3115a4f92af6d10d10a557ae05b8feeabd302bcaf3c4cb1451418601c9060abcb0cdc19895e3822e0392af0c025226d577e24e9066a6e712849b955dd8c2e143a83fc335066241faaedc58125a1576626a9478abaf160c0be85b69faf05d47eb517dabae01f48be807eabaf013c0268fb90512020aae9c1ab2ba5575616083a305ee0a7aae9c58902ea0502ae8c66b07460a8aae7c2e5013557362b793c2ab970aec04a55c980122144ae3c3df01cd3f0e05e8fc2ab8b17bc2a184dd0b89570e3058514ab83130c36b8512ab7f00247ea55bd85de3f92addc39b0e7156e6335922eab6f136c9db5431a4da50c2adac60529c556ce2748492ab6322b486290eaa7f755dc9fd92dea8cb02c4018805109d2127ca324fdd8b1213b47ee55af85a23ec2ad6c4ed0979516605894589fb3130c7ec55ab8836094407988feab5313342d855a789ae179427a52b38cd64acaabbc4d72aed569601f927c922f15bc2ce47719022245c3b85287a50e443a96fc14b25bd4b8617186a0903b41dc40e883f25c149fe0a5927eab4713a424d8512ab431c5439b52f585d24bd2acfc0252b3b0aecacdc0912b33328c456959789b21b0427b5595913e207404255938c7a11eaac8c817115e4edaac7c0b723dd56360928946ab17011480155898afa13ac8365587a9f6208aa22cfdf288956169929106ab073d3c9a3c5f7272605b429b9346ab0319ac15051ed899247b2abfc6970b5d55f601a849d08f955ee01f9298aaf3126c28755778be613d2abac14925a955ce26d9328aae3139405252738cd649caab7c4eb0a2955b640f956b9f763f52a7ec03f29fa3f52ab4c5230a99559e2508512a55b15bc9565565855a0252946c19d2519539e27594e6a30f01548c3500389ba400aab1c61d016a1452ab0c16d02d63562aafc4c90ca5557607f81269d9f1c3c80e8427081139b6736819f1d9d1c963a287708e0f1c8c82d43878e0e0e1c39250318e3a0d3a3f6c7ed072a40c2aadc1832aa155663888736aaaf1eecaaac7410f41554e26d91bba37645aaa67c4e7299d3ebe7d7822eaaa31e1c2da529f804a00fc94f80608e2f0e2c390823d06a50e3e38b838eaa9f011c024885aaa9b16b40969004871f0e3c39e554b871e1c5c1a755498daa551e3c2869eaa8b495c04a55438f1e1a7aaa0c5e109f140f60c1903caa7f1814a9ec6c909f954ee651953982be0252a9bc17b03693ec60588fb0aa6b1c5431b553384ca0be2a98c7a5035e176aa97cfe91fda020aa96c83511a554ae1fa8468aa5302a49878306aa4f00cc1a48287048954962f085daaa470eb48765521860a0dfc183551f859a4ffaa8ec2ab2225546e0c294eaaa3305ec04f5517856205c404955158bee13e2929c02d24a5544e8c795119f7622aca15538d8b064e32a87c7870db954363c68702aa0b15f42759504a12f160c0be9096aa1709c41568308aa13136c2fe94a4a8970104a25550780820172a82c60b0bb5540e0b58094aa03463c17794f6a7fb3eec9fe54ff807e53f641794fb902e0212a0ac4e5282953e601494baa9ef4c3c18254f5816a53ce166809ca9d700dca7554f1898a02d404c54ef8bfe13e2879c11721e553b601b82df013553ae16f809ea9d34c9427e54b9808a52e2a73c6130a2152e6a5c88d4a9cb0e341a654e38232074aa70d26d09f1533ea6780a6a9bf0eb414f54dd8c0a13ca935c03f24d5536e93684fca9b349b427b54d7808e0664052533da67a017aa6ac191021a0802a69c03f2249534623086daa4db49b44564b1d8f8e2c72878c01521e1533e41988f70d71533600e846b0929532e019915ca99313a424f94c780a21252a62c62f0cb920e641c80e4a9870a7ca60c01f028952fe0c8810d03f952f61a2899ea977136c01f84f729734c9403054b7822e017284cc4f7264a4262a5ac8d5296722bc40b91249f6300c47d854b1828e007c14f54afa72a20b284dc45521351296267817b2285028e0c981d510a2213c4218fbb0152028c2528009026d069e06b81a7028152b613f820f048952ae2ce94a99fc2)))) (q (q (ReplayFast.packedGroup 6 0x5d763628f58ab67014424f95b2ac8b060c22a82db0f1e1034b2287172c355d6e1b8975986be049ababc0db02895d5612f826306ed016e115800900b60392b9ac15f2e695d3e8d882e904d65d3aa61c3a729855d4e1d38146ae575cac81d57518322425a87ec58303060e9c55c81450efe1e3400f80db21fa0a928a7d14f239d5be6275860b2df15d3e19281fb064d5d36162869eae970b6c34d878b24815d1e36b9746a1cb1d9c8725749832e381aba3c4c324512da62a185ed0f3e2da2998c4d526615d1625d85b6ae871d9c2d0574189ca4cf2890c60b2241585e05f9616ac1b328cb06573f85ee57420e5c1c303964cf297ad3e50d7a4bd2b9ec78f099a1a8297ad1b125ea427a9d8c2e904d60c92551c4e70aee067c9d84a95953e2a8c3e28a94ae7705140a0842b03715ce619c833d0489113617b844d06455cde98f93e4a71b05f49c651338db244ca354cfbf0d524ee2b9ac16b1a611dc628f8770a9830e9ca4a829f09765302ae1c4c12b855cce7e58f0cad630ce4b585731902e49c2b97c091194622b440f8fbb09b644ac8b481c7282d5cb6169817d24421e6ab95c897103d5ca69369576ae4f136c45688ab115e328c7dd881722d645a40df9146ae4b49b4acb57238f3a44643e087c713815c862d68798a9a35344191537f86760cf41534a1da3d24dfc50e86e90f5d5c663609718ae3f118436c8328ade31d94b78508788aa421a816c409205a100ab8ec7632de15c6e1698324acf759ec41357198d7e3e2282dc72120b55c5e7ef859ea3bb021c2bb91dd24755c560288496a9970a14a6557138d7a529ab88cbc717860ddab87c27d05ea0c8ab86c6650d7e19fab85c619098216d2b84c16b1ea15c1e0b58f4ea67b00fc99e57058ade1662b81c5070db55c0615d82bd1c4d5496a929596adff136c9f2932d01515bf62568598adf71d944e54d5b8ade356ab7cc57d29255bde35f86652de55bd636596e4ade71d9484456f18d7e5a0a895d0ad2256451ab77c2e906455b2622a96c8addb180c4df56eb8e5a1cbc40056e9a5de3c32b73d0831f715b9626d9314adc705ac72256e1835605d41d390ecadbf426cb6e949a91ff139c01f881f10463eec40b80a5014e23fc02f56dd840e03ec10156d78db25b5ab6dc75d2db31e743ff56d7817e5b3ab6ac6650d821a0ab69c6650d821a02b68c58d028d5b3e30e8516ad9b12c42eb56cb905e226c81d51959f724652b64c2d306594c360b8930c91ff03cc20d82f111fd5b1e15f8324ad8b284c4a8850d14215b0e39387290d655b062c1817d0b695afe3d28800a543130430592a0a54f5264aab86b4a28358ec02291408aab155495349178bd2245ab2dc1772cb558e622c8175040142060b687632101517626e9638a53b0534a2e929cad7b11040ec41d78bea11040eb56118d9a5842b5dc583028d4a760a6929ca7a34f442ce4fe39fc651d2b54c4d92d515ae606980d10af55ade0c185b29e1f0ab478756b582a63ac2b59c66f05415ac61c48376ad5f20a482e56ad8236055c07356aba8f60e9c0ba84bb02855aa633286b6ad4f421434356a58bee59f4993c6c109b24c9ab51d3ef2d434c84801569f8e661cbc2ec569d85661db4343569b858e1022b4cc76d02ba1672b4bc7e31fd55a563c38802ad27108c232480d901a2162b48c16101cd5a3e33284df10f55a3633284df10f9597e08c965ea69f0acc3b6934e9147109c387457b8af6228ab45d3411f955a2696f8e7ead0f053c0ec567d811659f2b42c5e51a6d4c2e2be930aad071994341508b806e0b24845568185661db48c2c169230959fe2f98df4ab8b15bcae2567d8aea4f52b3dd0630d0d59e606b8020acef0d74093567586720cf412556738bfe3cf21a6c23907160fec1a650a989ee42a41825671850e09fc1bb427990f2219413c566f81f60dda889c2b322254c6647b9318acdb1b2c7a4566b803e0912b34c9bd00ea288288ec2b3223946660a59198acc715d4b3148c183b223042d0534f8cca1b0c9a75667a73a1a1ab32c00f01d9598e0a8859aaa33133ca8c53e784224f9ab30c08b0aea53bca92d3d511551ae633288ad11e64f6c35c879d2a49597e0b081d8a7cf0e9c163829e9083045c96f814b01a221022e2c1970aee17129ced65f0611436e16683a702f24e749f390db013d597e823886aacbb05ecb2dc583028558e60459638acb30e9c2045657a5c612f2b2ac42508c5594e0b281d4aca310f40ea5221802e4882b27c4550819593625984bb0d3d592e26c947eac9315d42b78d26ac8f1b147ca564585b61e3c34d5315a62a13da914c66b24513bbe2f285fd1ddd590e0b68ee4ac831cc424c563f85b6550a8eac16723a958f62668699097616bab11c4b12c4558ee26f938eac7315dc43d5637867e0cec0a24f918be618247c855458cd61a62908d54501d916362c69210a39f0a948e782a0ac6b054c047537b849a4dec35052e58be64b92b00c66b2c0158ce25984bb0d4158c645694a2ac5f4e84047562d896212e4350434f8e420d3ab15c733020e0dda22ec45d064958a6266878f0306414aa4ec1530269454e27191528d5f129c357517d817245f2986c2bd29394bfe378930ca5db139497f51b982a246e2948c151252145de0459176a2eb022c8ba4ecfa0563b3a821c4db20852aa627092ec947b28f4554562789aa) (ReplayFast.packedGroup 6 0x72e4ad804b090a048c26d833d06760aa40e5825f18a22f249808c670292323c14f802d05d22464047425f85520af415d825f18ce30dc63c930102fa3344641425f86ce0d941ad833d0dea0da419d833f00ae2e6414f803b04bd072e04684db09e2016401280c32e4e4a7427a81cb22d5256e09189ef12b62e445d1c0252921256e4f7812309b60224980814920d6207c4128ca31f7621547ef88ad12b62e8c6588bbb001a2ecc0c895b497670cec19f8a79028e2ecc86cc56d0bfe4f44a774bbb86760cfc5dd4cb1804a5cba4adcbc9007e554c93e819112b52e8e15484db057a2e8c0be8cb11766334636097ca9963136c19e833b19612e8e19e833b174632c684f8c7b85d20a7a4f7c12313de207c61e93010292023c0498023005a0aa48d18c6718f530f66289365186e319c16982a9187a05940494a7986760cfcb5d49ef9f76136c19d833f3012029493e81912fe627ba4adc33b067e31448688ce08247256c95d812293df310c8688cb0824729e47dd89ef0246136c86c8bb3007e33448b450d992b629e426d833d067e4ebc86c803d0072008286ccfbb067a0cec19f80a5014e064417490d9028d4ebe0918b91007e52ccab94a7993de204c4558a792ae6534c5d94a79a576256a117c02f045d28c616c818a93df256c09197fd13aa5fe45c849d5899e4ae24adc12309b62f3cb1b93010292256c7dd80a522d2602a4adc84f2b6912be45584f48247136c09184af17ce19cec0188ab2ae512be1b28369025e06cc0c984db011227540a580d112b617fc2ba91b9290a00344238fb7116212bc45f867329dd27ae01891a292b7052c0c9812f25922ecc057895b2faa062a4f4d0c509b602242ff81510aea53bc43e86738ce616724f3cfbb1156582a4eaccd709b6034496491b91792012c01891a3196d048e1b28369025e06ccc0384cf02464b2495c8bc88247133c9d7819313aa28a495c835b06d20ce40918945022e2e8c5cc82c3146127560a5819306b60cf41b4833b015e048c4ea82d5006e50f4b9c49d5815e0cec19c89d5012e27bc5188b99022e27ac4f383bf13d127be057833d06762e8c14f8117062a1b044f74a31868a0ae453c49d5867228c44ea811717460d145cc53af867a0cec19c93af030a0b642018311053d601e5f9819309b6601c96280a530172e34c04c03d2f3d601e7dd8605264d6016bc28c98b0073eec7db8f52ac6f064419d833f179a2f3c0ce81470b122fa2980c36506d20cec19f813f260258da982d305103d5fde19e83390c9e0932668d27d0322312a5ddd27d014a5fdc5dd4c4b86760cfc62590d119a160062ae84f493771db44dd54bd8eda52f2bc2c33d06760b149d2559d857e319a97ac02d2b394a7601284db103e208c6518fbb102e22b497a4c67850a5e1261ac14902da054c63397eb18694a5e012929d029a002494b504f8056413abffc6211361468e19e833f23455ff60bd97eaa82f3eec4559416aff7135402294b326515fe60139490afef064486857f582fa5faabf9c0512f3d53ee01e802080db53ec457406580ca01b484157f189e218821d0c745111a22041d0812f03115fbe1729070afdb03448dc57eb8b0658dabf4c4cd24821e2434d4d5b9ab63562bf3c2bd2fb1001e003800d27a946de31e91b70b5d5f9642781d2af5305a4bd457e38f0e3d3abf0c2bd2de118d631a865e9f0b1acc45388be9eff3dfc2f48f84a9b31364a6c4fc583b2074c1bf84151f895f7e16094c2afbb00b498b57db9fc2168298dd31b2da95f66012959aa98b0a54a62846b04914c76332931cafaf490c34f531d8d824c72b18d3bb2c615f5616c8feea96b0114a5a57d3807a1222be8c52f28ad5f3e1f29024af9b00ec263847ea6a3131c8ac803b284e18f4324867f21ba4d42be5c5ff29495f263608d7caf8f1d742d057c58946487ab4ac4572d295f0e1a297c1858a28e2bbac4cd2ee94d569aa88e72e39576e2bf95daaf7f054c73857bd808a5eee04297b9a64a565ab45c0292d155e0e0cb92df0aee5e0abdbd0dd098e18342d787ff0a721e8c38157b58cd648c2bd9d3bd1a755ec630486c509f95a2e26f86052d154d4e304935290ff11b42b7887f2b155ebe3b1970caf5b0b04a4a57ab82de5ea63b685a0a987160c0be94c2af4f490cb9e5539805654e2bd2cca3115a16e22e2c5c525bd508e8358ca3115a508abd1c16d22f65e867f093a2af3f00d4841579d805a5042bcdc8b12945234e45f93a28b8b1714424c84911a55e668ba88beaf2f1364bcad3bd1d792c0e1a28b02a46f12e42589236af2700acacd5791805a4c52bc7c6f90f255e3601781612f170d14072578981fe154a117c345045d4ef630293bc9f5f05ac1a28faf01295e1e47396d2af0b00ccb9c5783908623342e35781831e0502bbfc5ff0bca36b2bbec1531d215b9ebbd86da80e301c4b73577b88c2186c103577983122572bbbd01908095276068949caeeb1e3cb6057738f0e5b02a86c77f2a193e462ff8f90aee318047bc4e6f82be054c737576f85820a82bb6d3a101215dae34585ae83fb41540fe5221a9be4882bb4d3010289456e14280330422456ca6557678a0e0cb2bb2d05b04895d8e1748328aec3139c99e54df850609f41bb4fa185ee537a7a9c1931f425212769ced302ca05c47734ed39da6059c7a9575fadf23ab2b0cc49f2c31)) (q (ReplayFast.packedGroup 6 0x136c84f4bd18b120cec19f8bf897931eac2ed4bbb8f1e5ada5d9c17f291128d61388fe4933305dcbf54997a8962232099c33b06720b645dd405b985228d40998c9d05de136c044805b00ca265c66b899917922ecc5f99393103e3eec8d193de97670cec05684cb228627ac5c7814902fe32dc9ef8c51194e11b441680d10aea21f41ef86632212323c1a2802f2349266651a8c290266544c64e4997985228d40998c9d05de265c14c8bc8932f30a451a8133193a0bbc02d8065228a468c5f993df005620b46518091095f0aa40e14299804e046ca034133946a30a402d806502660a6462884af132e131c8a58bf301a200ac0a9808f1046205c88689990a5e039c086811b23862f224ccd57d28822f224cbca3519ae14dc51a8cd700b60a6462884af13322fcc9c98823221a00ac0ab80d121f2265a4ccc4cb256d265e6148a35026612bc8e18bc9007e0a646288cd70aea136c03293932786207c2f085fd1f7633ac0528461278912be6148a3500ca02e45e4803f01662fcc14c8c5102a612ba14cc133053228d402d91a317920cf419f8021007a01940a4817317e612beac3916a853328d402d833d067e008401e8c2909b6019419d813f2fd606440d58cd7014a33847dd85e5095d04ce51a805b00ca0d9c19e836906720cfc5d982990042015c0998c51171e2fcc4cb895f2fd605b466b499786720cec4cb86fb0dde05d40bb8ca719ae1e644cf83bd0ece26642308cea971f132c0b9914282670d9c1b4805b067a0cfc0108057146a04cc95d8bf2826728d45d9833906760a644cb836706d230a402d833d067e008402b959d191e32dc025846d09b601940168133103e02441548b8f17a104ce0448fbb014e0294174813310f6198c9bf4bb380b601941b3836901722d9a14cca35196e016c1b3833d06d20cfc010805705320b0451a8ca705320d1415f8c8e853328d461484db00ca3fbc6338bf3191e0a645c7c02d00960cec19c845508060524047881f1f762ecc0534a3598522e3c51a4bfd86ce0d6cbfb8bfd05ae0a4a51acc2f007e136c19d948f146a283434982a905d2029c4168ca3191200a40488bec985f0d9c1b2835b06d25c425c7cb8f0676523c6444b8f946a2fb4bc28c991852016c929881f1f762e3c8d18cb2971f2e3c7df4c0da66e413a5fec33d0672193c1254299868a329a02dc05b05322944617429980b600ec01a806506760ce426d829914a22f246478bb3213e20b4651925320ba45ac64e82a902922eee22a840297670cf419d82e9053e0bbc1608c9c8533016c01c8a5117e5016e01c80230532016c5f98bcd02362e3ca03405b853200ec02d8c8f180a31e426d816b176645aa02dc29900462f4404888271046218c40b910d177630341a2816b00b602125fcc1ab028d016e005805a97772eec5e8c2ad056e324cbc28ca697770a6401f8023226d2ece40f8fbb213e2e3e17486938cd64dfa14cc03517920d9c1b297850cd60be49bf41c7868a2a2a091c5e52b9901be83288ac80cb071c091806f00ca0bbc5e6406580ca048c14c8bfd185e0ad434988ad1946024c9da814926022fe2349c12300ca0a6461786cf21862ff214cc06f05de048a037c065038e048c17d81c3055201bc5f98c71185e1b2414c406f82460bec0e182a90d9e01bc34989dd17f92a3645688ab19463eec82149dda6da0004b7246938c0a1a4c09186cf09f91a4e936806e8533136c14c90430152209c6519079115a0c1c0e484f8853320b44198fbb194641e44558093060e073427c406f82461b3c0e38bd1179a136c03780a91f7622aca6e406f979a064cb1b406594a20192033c06f00ce0082032cca50246277421c82fb06ca0d6c23181c709e20194063829880cb048c4ee8439141a0bec1b2835b08c61a4c0e3812305f613c436489a70196019458d4a79855228324eec9dd14a30b3c506c33d06764e924eecc590246071c5e882b1186a50b4049428b8592070a0e3c12305f6071c14549a182f24c024c7c14b2b6925ce36794b8838f0b340e1c36706ca0cf419d82f9053d06fe0e181c7037e29420e1ca0d0386277214cc33b067226644d083c313550a2e51a812318d60bec1b2835b08c60d9c19e833b151a2ecc14589eb05f20a7c15482990d9e29e41778c28853330bc36482ef14f10a2e09182fb09e22eec1648299024610e4154835b06ce0bec145897309e203244c782ef171e09c46024bb3946a048c5d98ca6977703247f74bb38d9e072c01e8c0d17330bbc9b64a8d946a048c63582fb06ca0d6c23181cb007a0cf419d82a705d22a3465386cf26da3032546c33d06760a9c17482a5055244240e5803d05f60d9c1ad8439151a0a2c4b98b99191e1b3c88988691f7650246024b99867a0cec15382e9007a09c45e486cf222621a47dd9409171d2a361748a8c97234c3c8894a8d93d629e43678c2f13ce4f7a53cc43916c128d619e833b274d25ce19d8339151a28d404b897293df0324885495b879e0ef4579491980720b8cbfb46f589b64ff4480425f895a167a091cc9918d6601409141cb8072420a091cc2909b6048c0e58193029a582c456939f1155072e091895b08da012c0e586f519622e4412f8bc88deb072c091960d187a024c0a4930084bf136c044833b067e4c040a48093103e20946518fbb1fbe22b4052927d032229e40a390d91895) (q (ReplayFast.packedGroup 6 0x16240ea881f253a3c4c275861327bd4a769ec866b11623c34936c1d51c6243ce65193ae94333c5c0ea8ca3115a49b2458c5892b5907564588f1703aa4e4c6e041d583aa026c50c8ebd015a43ca50cc1d511623c5c00180012602286473f91b91c6128660ea802327b24a7404f88b11e2e05e450c8f05004e3c4c9fe8d46a53b22c478b82a922f64a72879c0271a8d22c60ea88b105a243ca94ec2d11b8122c60ea88b121e700ac6e048b1a1e63af4011809b27b22864172809f1e263c140a4817b1162009c73f8d47015e38c477f82ef0c0a028a879c02327b200ac6e08181013d075604d93d9253a3c4c9c88f17287a37040ea80b3030245148298e311dfe351c3c1878f1e463c14368843b05de463c4199079060e0aa483048b1a7b23234644843d08723c8c77f91830f061b5429d85392fad0b9617293fe83ab07540c2948883ab3c4c75e94dd1e0a43cc0bd8e7f11623c8c8c1852f03aa10e477f88b91c6240fc6a341d59e0a39fc302852f01a2075442883df02325a42458d3010c1210f40ea885511624d4a0eac1d5032638c2879cf051d7a3c4c98093d929d61e0c79194250c1210f404f803126a643cc6a354eba7b24c2c83094259e0a3af4791843d1e26026c16e94251dfe1b443708a52a9bb0524a4481611e0952261729060a87b4e4478b808f287a41ac75e543d82924f640b590530f1e3c129c8d29d287a4e446e0543d9e2650f475e9477013602b46a38e3101663bfc73f866b05a25224416918ea913210c8b8839d054652161748298a8ef16240d581730282005c930543d85a23c4c2ff9061287a05e473f80d11c620464948543d9e2617fc78293fd1a8e045ca1b8e30903b14dc40e53fd8bfe026c98080af1dfe10e4b2f885511621b24a7753d18d923eec45594eea79f210c7dd8f52a53b4f3c6e08a1989d64a7404d80b51d7a058c50c52b7a56e20c250cc09b0162351c718803f016a3af4275930127a2126c28492c9224a3c3473f88130b1228629e8c09b1c6202d475e80b11a8e045c01f80b71dfe518479186012ad6213a9e7c08f2b124f3a9e2c16b1e094ed62768051092a57e403f53af905a226445693b4a39b1284a734ef592023c3204dd3d11e2e473477a8f13013637049e2939280ab005402a91e308fd3bd604d8dc11e2e4e4c4118817275e351c9fe849b1dea3c329fec4eb0136370478b9393104a2154411910d02da00ac9ec94e70a223af409285e1095204644a193d703a603340c4818f07de15b4b0153af89d64f6401a937309424ebc3488512a7a34f649e851cda7b2473478b93d1a7fa351ca0293d11e2550162509366a7fb15f49ec93d11e2613ac305936709363c34022808510264f7ea498e30a7a3026c6e0939f278b328c9e288ad27a14e7e015808f20d658d40b58ebd1cfe3c140d59096a39b4e7c04d8dc12726328c456802b190e322c9e293d11e26473433593af1a8e23fc71853afa7b212849b993af08f923fe40f8fbb11fd473604d8dc12726207c7db8fbb26024f6425e85891cfe47048b891cd073a351c15182e9213e38c29e8d30127b23234644942b2b2e13dc77f8f210d7a19ac91892f124514f1665188ad103e225c7dd84eb09da38c47898f0d276b1aa49f253af8e3e163c32986fd0a794e9e33593a58cda194a9cfc09b1b824e4c40f8fbb0056321c6458e31006a351c47fd18f11fd026e04d937f859a3fba479d0db1cfd09e60bf94f281373c149bf8e311e2e4f6413c90470072026c16182d11dfe3c84435c6650d86447213cc82d273e23cc435930127b2321c64593a5014e012401f80471a8e00c495c809b1dfe0aa41688f210d86288ca908305083e09e29d2c2ef23223bfa9cfd30127b202a405282ef007e3bfc95c8d46a6ff3c149ec857d227a3af49bf92e902f6005c04e8e31028206449d2537f9e0a44f475e93d91cfe4dfc0c88e31274a4e7c04d53a585524c0416182d11dfe3c8417784390d8654a29cfc0312592351a9bfce31227a3af40c992c912d2351c250849d1e263c349779289131d4d9e2759476a6bf06ac89c535b8c6e1ff2991c2b52a714c3e2ff86cf29de22b486290472d014c062738e30a5af577c8d4957c87270e4c09452b790aa44ba94ed2af1e2d49b626c93b6a39b4f642508e310326067c75e8f1b0176539a8d2c17929d5460e2669322a287064c97751378126209c41290631fbe44268c18684949b13942a191cd283129160568ff894871c5496b4a3d8c9e4dca51dca3b147a293452183b9148929361e583bf14991f6e88487db16521f145bf47db8f861f6c59b51098fae1f543de8b2c9ba7374c0ab8d96a1f31ed44d550d9ae462712832d2d12bbd3f963648fd5265a13f2675cceb2c8636ba675c16302be37ba670c64f0076092266bc03304920e2cb38914d2cf133460ad808e82b305641588094996f1314ab746018c025af2658c52b02060372653c03726b532761619366992700fcab84c59805a5b92628d35f2bb130f66148c3d18a20cf419d833f09b64f9445688ab19463eec62c8c9326da0294174819126fe0a7c25d82a90582051c0498c7902b230da649c03d2f3e501262ccc5905d2320e19e833b057e0a7a62cc03b27ca22ac7dd84db067a0cfca7d80a698a31b0402d4c3d80b61b0461e4c4b81da158c0724c3d80b60aec01696e518512fe60bf925a97e7) (ReplayFast.packedGroup 6 0x4f646468c89007e47540529415032239fc89c965b02ee160c00b801b01b65c2c2d8847f0e361d3c08d870325fe3c342a1913f271d4756a7f8e3093db026c78d8e311d7a067498089ed24d6351a4f6cebd01363c6c718819d113e027c78993d915523c342748051092600d4abe92fd201a046408389ec913f38c404f8f1301363c6c44f8ebd23aa351c24f925ca3ab026c78d8e311d7a067404f8f13192620bc40b93de913f227c718809f1e26026c78d80bb1a8e00fc24d91d51e19227e04f8f13106a126c78648359c62027c789809b1e3640ec2a18aa9113e3af441a861925de06440cf8e7f02ee44e4b2d858304064044b8583e7278a25829c8c04523ab5654ac5426584ca18d2782d1d502ce4b34464800121924d0a04fd3fd1b823c1404d8f1b013e3c5cad393911e430b348304f05a73e3c8404d8f1b013e3c5cad388ad218a15bc2f58f050eda05bc2ce539f81363c6c04f8f172b4e4ff46e08039273d4ff604d8f1b013e3c5c9dfc56f0bd64f5a9cfd261272322b4862809f1e2e026c78d814927454d86aef849d00a24bfc96b409f81363c6c04f8e7f0aee4d849fd8ebd1c6200fc0cf8d47191645146e0536181363c6c04f8e7f0bd64c04718819f282e0292907c153209d40e6b5084f4991700ac90790392c69027e7188c8b01363c6c2f5809f1a8e4d0627e9323915e4c8640b9440813f322c04d8f1b26024f6401a8e31264237042528fc502f602bc04f8ebd1dfe0aa40ce8aa91e1a0144aef849d25fe4b5c17282ef1e0a10e4a9453219c624f6401a8c8b0b06026c78d85eb09e24c046468c89005613e495b88ad1e1a328c028957d2bbe12748358091011e14e429d92ff1d7a0aa40a4816b0e064b5c7828669253e0a0494ec6e12a85408e08c815f204641aa645d3bf1916351c3648eff27b2497c6e0809b1e3617ac08d92831c61497e0bd82dd24bd322e6458dc1253a1b2477f529da602026c78d8e31256e3c34646929d05023af295bc5eb09ea4c8481d529f8f06491a94ed301277949765548f0c9f8b05cc92e4c8b8d821b2479088b91dfd321e31e944c9433026c78d818102f65a2475e49e7857a23ce0b588f483ab18149a0910e813738c404d88f31dfe07546a380b9015e370450c97971e25075650c8f1303aa3c5c4798eff01364c0402c803f276e279c45780b3102e449475e4a1983aa3c5c4798eff01364c046438c8b017e02f405b8ebd1a8e37040b393450bf6047401f8025103e208c4128fbb102e215484f94d700ba09447e249e79a8e00fc0ea8f1711e64c046438c8b1b8200940b6808f253e207c4118fbb102e427c05295ab228d075650c8dc1013623cc77f81d51e2602f46a38025017e3af44f393df0936204cb7c8f0c93cf28646e0809b11e63bfc0ea8f13017a351c05f8ebd023a182c27589e726024f646438c8b0a1e1b6418f81251e46057c83582f10c0e207c41289f31f762154a6b8fc483ab28646e088f31dfe0754790809b26024ef475e80b91a8e49e601f97ba943323cc77f809b015e351c01380b31d7a045c0ea8f21016e3c4cbdc914693cf23cc77f809b26024f6450c8f1324f24a7405c8ebd13ce3efc0548f0d032622c473f529da53a37049808d47213e20b4651939ea53b286478988f31dfe0754790809b015e351c01f86c126d949e650c8f1311e63bfc04d930124f202bc0598d471d7a00fc0538fbb1156508293cca191e2623cc77f809b24f23af405c82991a8d49e60ea8a191e26026c9ec81bd01863bd424e960b26c23c3277ac03520ce11f438f93a4943323cc77f809b260202fc05e80b71d7a351c6e09279213d23ce4798f17253a370404d8a1909d602c405a860b1a8e38c475e8ef51e1a00fc2be81d51e42463c17786650d86533c417879d1136506c2ea4ef5807e4f642be9103253a37040ea8f21191a322425e8663231e0bbc36194cf10661e7483c944f2226151c782818525c5286604d929d1b8228646a380ad1d7a38c40ea8f211e261b3c4798f170afa4c0430284f911563eec95b84ed1de94ade9ec910325ae3bd250cca19007e38c250cc1d51e423c4c3678b991c6123ce0ea8f2101364a746e088f31d7a02d478986cf260213dc4578817015a351ca208e3091e74a746e081d51e42026c98088f31e2602c46a38e31011200fc50c92b71cfe46e42ba80110cca21f250cc82d14314ade9918f05253a370404d88f31e2602c46a38e31231e05a494e8dc1013602c46a38439256d4c8e94e90db1b8123ce94e8dc103aa3c8498086cf261e53bc78288ad1156210c7dd8e311ea623ca50cd29d1b82026c0588a191a8d4a7671881d51e420ad494e8f130d9e277617789dca53b4a746a3809b01763af471881d51e424c049ec803509424dcc23e871f0ca618bca648f0d00964e44053882d19464c8a9c8c2ef1c614a760ea8f21056a42b440f8fbb1433463c71841d58136075440f8fbb14324a7475e80bb2c2e38c46a3918f1dfd4a7694e8e7f27223c5c0ea881f1f6e3eec9808f531c614f7e24d9732a723562450c526d8cd212e4028957d20ca148c2494a198cd63c4c9368f0d09da28642be9230a6a7225c7dd86a8a53b38c49a98f13253a3af49ec866b11623c340ea8823102e207c7dd804b12023bfc9c891251a8d4e4698093d925725e546e053538cd616242759230a53b4f6433588b11e1a))))) (q (q (q (ReplayFast.packedGroup 6 0x57260ce928f2b92026299bd10325c5483e99b920eafa305ec93053c981123eec43d80a50ada4f22ba0c19d2e815ee6b7c8812af4302d47fa579f8b065ba28dcc7371fce1c4434c486da68a059c43649e989b6064c8dc80a5002220b47dd88ab13d11dce0ce8914847308e43b9425784ae0082bcbc7510f515e560a49260aea7096417c573384220b247d496b323015cc601d821122be0afcb5984b50cda2ad68c08ab50e061c8c1264af58bfe2bd499452d98e12247496c8908ae5f19ac1515727805201723acc759239d401e03e8f3f04e235d2374c6e9200d5c7e58483b716554426862904722115c5eb8b88ea90ff137443f570f833a064c7554e6d9cda385ab74c4e90979123e8088021091e04242a956bd8db21cfa949d2f1252519ce26d8672a39300948e493b8ad7717dc27e4927924e4ebab54c4c92af94c9e9ea9326ad4300948cb5691994655c27dad23b1f6a5052a75c0d10aea009ca75528182fa4a02b47c1912ea55a26bc393daad03058c40e566d804e5cc44615643833a0262b1bc60b2c6b13ac287560381a205540735601823249faae6c01f028d479e238820b10091dd620a890a8ee70e2c81846e38ee61b8c3ba444b8862479a223c41920250d5e2258357088d57163e28b8095df0f641e38aee9ffb030406286190a1d242e221890b12392bde1dc83d307962bda41ac8411ffa20d4599557780a2127401a91c300fe4034afc9714a4fb55dc996927ca6c300d49b051af88da01148d755c380720b4493095ad9fde060406455aba4fa4cb49724fd180523f42832c4c920c9565601a849d00a20202abacd5d21ef09c403e4197832e43da39dc4bf0e7521063ce8840894b1f04252525f89a2497a94fc4cd253d2ff601d8bfca80b131ca025571805658d2226c2c1089955ae15f970eaaa702fcb8f545d88da5172a9cc6cf2cd954a616796009ddf17fc7774a2389ce288a9c1c60f270532de05a8cb6971f02b45c7413382fe04ca61ac15f18694d9e2609366a71313acae152a581f64e222e7c1070b9d040e08192a498c301946304cc980b63322837c67116c10876017821c80a7014c83748fdadd623f2971c4bb25c553fe3a884bca9f72bb480b8b7aa9e305cca784b5981a2055c5ac5223a44646c2a7bc119251d53ce2fd93c0a22344449a254eb8a6e43ac95596aca1d717dc87554e382922072a6ed5df29571c7c29e5489804e17dc08d9436a87b17ac7f24a4d833e15dc2f58a4ca7a313549e88900a86b0094998d33122d54e0e2be9382a84b17ac7aa52b789b64ada81cc4dd008a17ac81c4cb78c2632daa10c4e501123eec43d800d24f943de96f85f30296045c87b541b8d825aa2a0bc6111ea94ff6236968ea7bf056c273819322ea207c9a18001000646e28e6c4bf017647329ecc02b2dc94f3e7ea8001001212a60b184a8a79722b49e788aaa78b00c49304a33832628ca9cfc6d50f06593494f53019096068297ec4cf0302221a966c5ff004e045c96652d589ee4c948a3497384e225ca966c4d52869207601385f702362072935c6fd0ca549767e490491201482e28b86911f5147561648fb0a27f11047ac513d8cca4f2a882c4b90d3140b601c8fcc9e471bf4375853c9e370aec35f866521013c5e025920a9e2713a424d8ff6922b139c48a4f0f8936487a786c6310d1f1a3c958439389224f8c8f041ff83fe0e4c10145cf8b9e478277fc2b51e1d3af616391049cff210450c8b1e9c6305b4a554dc182e25e726a3c02d01213236a578fbe991310c43d54b3d802e006c03f4987967a261a5c4c42f01f92e1e00e801900fd2cd621482a4943320d47fe8845906a2112420ca191ffa20d44204a198f7a1f143db8b34919f10bc17c48458fa22e2241ac7d70f8220d2420c7bd0f6a2cc241ac7cd170d12963da87bf1655113e1b487010a9d075e1ae844f085240b204fd4f7014d026e2688fc4813317bca71407d813e3c4c41a8dc101323af405a807d09d23c3489e8e308133027c789807d1c6213a4786804b01363c6c0ce927d1062233c04c95c51e2d026641a8dc1013e3c4c04d8f1b00fa38c42748f0d009649f44168843143251646a38027232d01f641a8dc1013e3c4c04d8f1b26024f646468c8900fa3af401c88411cfe12946a38117108a3c34a33849b1f5238c40ce9169007e20c442a8099016e3bfc0eb8f23108e3c5c0bd85830a72185c9c2863125c5211e0b192d4813312946a393d9013620d46e080391c6200fc03e8ebd022e210473f8f1b25d20264aba8f16908b12946a3802700fa3af404d91971e3512964208e7f00fa3af441a8dc1013e3c4c04d8f1b016251642509465094a052471894571e1a3c5c297913e908301f475e88351b82027c789809b1e364b7c0cb8847106221046a394652dd238c2420c09b1e3601f475e92df108a205c41a8dc1013e3c4c013884127be5f4289fc04b259901f6718807d1e1a027c78988351b8202d489ec09b1e3644f47fc8f1702e639fc4f6c19f23823ed4977407d813e3c4c24d809f1e2620d46e080b527b21444718807d1a8e046c7fc88351b82027c78980b501363c6c0b981df03de39fc0cf894480fb02d4a2c803100a207bc03e4835906a3c5c04d8f1b113f4e4c0b697a0906b00ac04f8f1313da227c6a380bb2bf620d4786489f913e027c78989ed0c3238c404d8f1b2602) (ReplayFast.packedGroup 6 0x53dc671433b993225c459c84bf01e2093c377836706ca0d6c380836906760cfcb88807d004a00ec614803f15c244b45b3852f017e31ac4c6903f1966313c274813f0a1e16a429e4ae1897e03c4127849b253232cc5708c6a967325c459c8c98971718442874b67849e0d9c1b495a316cd2ce625f80f1049e0d9c1b2835b06d20cec19f8c292e222ce427495a30936143c05f85e118d62e2c66d963719a6059c9a2811d104a21540e98191032643446274b8b98d630d49604b3981e20d6c1b3836906ca5c4401684bf049e32cc4c68ae1817e26849c88cda9343184cab7498d985231ac4c6911124e25ee4669498d98d65a8466d498b987a03c24b8cc9901e230f4661479983e22cc2349ccd1067b208c886832f81a25ab2188c3452bed072e1b481ca8267054c904914681e303c40998bec83970d9c5b341338266072c265836706d24ae402b413380720cf419d833913d604ccbc282c323223f3414f8bad18323184188830d218231fc19792c9188d0cbe66486fb0dde0cec19c97fd13421e641978f4e8267093c37d86ef067202cc8f881331ff61a4cad18cc90f3232f47a794bd18fd03c6032919301e22f7cbf98b8d179a00fcbdd805a81e3016c032846d12e200e45e6808901e22f3c4cc8bd117ce2fa4ad3856f2d1a22b2078c97100722f340448035171a011401d8bd3004611b4242805b01a21b04acb80f1297222b410d801292e325c402d867100ca1bfc3778bed1ff6194cc094971a10612141b383692b3a015a349c0b32bcd147e4208a19167112be2609636865f0ae4559424f865e12bc127432f849e0cbc36b898d0a3e2fb415d8ce48a3f093c154851f063e2b8c03e451f865e1b5c12782a9067a0cec349851f191d1a4e19786d90dae1bec3778ae10f22093c154832f0dae1b64570898b0d260d6c377873906ca1bec3d5833d06d20cec19c97f5053e0c3c1898ae3080630140d98c9118aa30dc2d581932e4625c2570c24f05520cf419d851f15c12b8e19e833900760912570c98d049e0aa419e833b06722b842028313053d2636197824f055257aa197d785049e0aa419e833b065e2634664824f15c62e2c61e8bd29717093c66482bb17d92b8e63f82bb17c52b8657082bb057a31e2570cbd305722f62349c4550d25263612782a9067a0cec28f498b8df61bbc36b86d90f251a4e37d86ef06760ce4202840303061e4228fc03b15c5093e34986ff0dde147c12786d7131a319c4c5498d8d26093c570851f0dae2632127c24f1985147e127851f1985246e48d90ac8a3f147c01d8693067a0cec5708ae3ae720c3c14f4ae1857e1a4a28fc3670d260d6c36b86d906ca147c35e833d06d20cec570802319ca30a4b888bed19d21994273803f215a5bcc40f8ca51f76029c1608c7a95c312fc37786ff0ca60d9c1b4847f09362d9a28fc69305861a4c19e833b065f3fbc18a829e849f1a4c61e80650d26464c5f640f180b60d9c197836900ae072c5c68bcd17162f7c98e802918262354628808908da52e4320863f115a094c139821f26da4774823968d00260bcc07896d50e86147c1274adf82520812349cc990d7a0d9c1b2835b06d21a4c614971105de139c8c7803f013e20b46178ca3215a0a2c5f64a4182fe53d23f8c3070f76288a349c7f106ce0d9417c98170d26263637f86ef1317194c9b947f1b02e606c1b3836505f21bbc1ad8701006659d4b9c8691303a30a436e8ca505de12fc250847d131629043f887f708c602ec041851103da12dc2da853c93170cec19c843918d602ec4c583b71319290637d86ef06760ce456f8ae107860f04571972114816076c0d8033058e5ce2c0dc35b06ce0a34c0d823b0385606ec0b835b06ce4dcc149581985de139c04f548b89b2199447288a72d8623bc4378fbb05de288c7ea80a9060e548420b80070b7e553c3a3948a8e83136433296c31f760bbc5118fd501520c1ca908741082e001c2df954f291559d60199674917718ac46f88bb0c85605e661805b0ce21b7ac0ac49b1f515abe26a96aeb0271bbc380853d289960460bf8ff8985f43dc617580182364772949ca8d09f521e601293148837239c9e940f3883603cc43c4489807e136c40a8899115a451cc0084889d8f192c9494e739d8e39cc76253a58d124e92aafd7452a852986aaf847c8b272984534859314dd603e379853c841f00cc10752d59202495e7dd88369467054451952458056495a8eec4db25a9098e922821504c60a7a13fc03127fd083e13f820ea03f407cc078d9f02ce39c2272c4e523b9603e80f815102b636bac06c5f90bc637dac05c4c90905495e0b6939324ae03bac04c01f054d39ce2f485e51d85053e0a78f5702d20574739507d8bd641f20a7cf571dce053c754577d896212cc2ed4dd39eb23d542f88f4e94e729cc3e487b514e1083e107824890ef21dc6e9816d2ef9374e43b8dd2b00f37540b68f50ae8b12d4ba25805857e43ba53bc46b2e291fe6396872f0ff129ce5378a730f7a29dabb4c4bf0c7121de0b5815510ed04febb4813eb0070af43b6913684b70094828425784b6095ab56c0270a6e5ab2bf2c1931f4e5f929dad3b52aed5fde24d94670b521442888c02522215fae30886dca06b06742b784db0bfe20b445688cd015240d4a775787af0e565abebc857131d5dae26786672ed65132beac75d2da9)) (q (ReplayFast.packedGroup 6 0x51ac83186810eba18f482995df1d31431e36782b526293ff67f395a1284d3fdead08fe7283d30ee0a98e8a9873054c0b58e930292054c0af8e711d0253540158c3b059e1e3c61c96330d364a7c3704c39ac5219c402d8c390122328c4568ff70b7231327fbc78f0ce2016c7fb4c398c9e1e3c1568c391fef55cc335929f253930ee0af81531ce25354b14878f02923a04338805b099a00ac61d8e8909ae17ac82882a92ae616dc94f866725393a060b694bd02a62a4c7408d289d3b3eec332887b001a3f52740c1531c1a05240a9815f1ce23a0405d861902d64dcc250863d0a2e3fdc90484b72e163a74a878f269d3b054c0af8e711d3a02ec30c84a12bf600d489685390a9a5b5ca978a0f021a13040af81531ce21864aaf4e9d81765012740c15f02a639c40b581491d023ac474e878f1d253a7630c84c101765c2c25b90c69d03054c5498d2899c358cc2da4c438cd60b3caa14a93829205ac0a9802b02be39c4a6a811b24f650b47518c43191e338474e84d309723ff482b82e91526457c1638e809ffb00fcab74e9d80b249ec6218211029205ac0a9802b02be39c4a6a811b285a3a8c6478ce1007646848ac84c10c323ff48a388131d3a225c19d95812b06192423a90dd0b61560e8ac863924a214e47895581807619549dc8e8f058e53128d0c37506e61bcc02b91a09ffb456401d84c12f9a143c8968649049e14e4789873306ea0d8c3968129141d3c4e86e965699c3130430c8059011a13a4789849b224600ec8ac80bf1ffa1924670824f2ab6437497196e8aab71ccc3988490991f0b2c6474c43a9aa05240b5815302be39c4a16927b1d4600ac046955b188618642748fd90cd61304b7480591e26126c7fe824f299a560479391df1ced56062c0857f0f1e0b3cb19958125a2075c1b982f89887186408d914710263eec62193912df23efc6268f5505d21e3c16795812e165adc29d8f289887310c7478c450f1e0b3cb859573abb658caaadc1532ab649eaab7c0851d3b00ac40a8813194651d474e93912ebd556e015811b2ab5557e05f895113625b5ca7397891fd226bc2ad89b4aab7451c40a8ca300fa30bc758511b8576446aa94c0bf1e25543e3c7950ea9ef054c75154f58eba44f2a6ac16d297b054c753546981f204a2a16c15302da44ac75353f5a9aa029291acb7f17021f34596512ba25605ac0a9815f1ce248d40a48e8b285a51a49fa8f56a8d3131c154811b00564e7c7ac8603286e380aa16d42d2c52046c7558e0d0bd64a0aa16ceb127eb49e4706512b823600ac895927b82a6383291ad215023600ac26c86c928564c5445688af05520ad41ef8817010a018c004826b1d6201f48f6864f0a5e48d4123469580b206f493d468b8d161a5425e53b58f1e557a65ec2c9042232f4845439187120e44125537b895a19fa932c56f0ec6499299cc17905b24182149c36b06ba0a4a2e9c5d328d14c7612882fd04ed4c1e21d82ab060d4be60ba95288d771e7c8a986bb095a19542e1853f2e294b5e2be955aa583136c052932d2ae541c616e9070a533132c9b05291970e5d940414b8b89d62e2a91bc52f2b2548862c49780a4130ad47e488e511de3eec8648fd5000251d28ecc56f23a5466e162923720d9461e01a93b4a29f0abc793511f855e09c462a51118cce47e2868c8ab2b4d43068a7869ea10719ac26884bca07f13ac28284bc98ff096463f82929f8f00ec8c096209d9b35a49e94eb5a82a067c2bb919a9cff32c42494ce189d2126ca3385230a4a149c24896e9230e18d2506c2b5141a3bc266dc66f07523af2506ca0d055a193c03e4c5789d6161425e4a0d85520ab41588cdb0cd639fc75c8a0d0d42130c9a38eb6941b0aa415682b119b639fc75c8ce10cd61d743c28ebf141a525475a8e70941b39fc15682a90562336c6708eb90f0a3afc5068c570f161d7433582fb1d6a39c41d382a5003e085c10a88cf2da13ad60b6802b0aea17e48e94e7f85520ab41588cdb19c233a63268c8e99c319ac7668eb519c21a84261958299c71c741a84ce185f6316c3358211229e19ac549948f08520844506803b19c209341c5825919ae0a4a66dc4cd0cd61a84b9e87891d6a00ec1088ce1197b47641264ca5820a06e2648c5252461323e33584c9291e0844327803b26f5321e572901716a531fe1ae82f898f735a42794c7985d231d6168958098cf50b48564c61a67223aa62ac6c32a01313e17786cf11ca23bc831948b114e21bc4598a23060e1f1c9ed48e791ce50aa623c5f720a130de0578a30824f03e40934c3582d6413a518cfef14623fe2617c2bb2159304e15d95871a8d301625f93730c5e4b5a5f4c76d23a52f9e06b922086630cc420a8fc7179d2f7e0e09374872b0e5439c4bd9884e447a5e9c42f237d2f46217966e979f1c341e78346975b1c54add4b8d872e01cc2ee83710525042608493f496cf148c9834b3987e24be2570d79720561a7a539c76d2da9263692d84cf0c9e47b433385ad25c1262e2978c8692e313a424f850e92cb199443f48a981a24a421b4c66509ce22a219dcc9906760d9e4c58cc3006a03c412784bf017a4dcc2508513225a12e42759083007a1bec1b287af049e02f428b86ff0dde0d6c38083690e7a14f430c86170b52169c0938083050a194cb1f846706ce39fc6194367986a093c4b28a7318ea) (q (ReplayFast.packedGroup 6 0x54c26a804b181904ce4838e9b02663932483c045120e395488d84e723be415c7c392191e71241e89593308d2b131c23f80171f5224346808de71bba1a5402297bb1bf11a566f3811b004e363c26d9147267a1a5440a81911b5e0f7c89c8d9f01a2067c0738df302aa58a46ea48bd8afa14ec29c8e0291031bb4bc748738aea055c87548678cd60e9c16795cd05491c961d382cf27351c5e0ba8713835643b2384c5fd2e851c1e21e965e8e0b544448046e386be0d44a5645dd8a9e22c42a8456188c2030a282c5050ac22b543de8ad08b2b295c52e855b14b115863e187d515b9141656b8adb0f7e2b3a224c4b50d1a3bd2207d80902890ff6a2b8fa90a5e18f4b53859e87db1b0c15a981905de00047f143e98e261cf21e8d047218a17f43b196fd233d0f3616f906087771b0ca4596d4870f0844163952687070d741af835b06c60d848fd434d8fbe3faa143c2870066020c5c3838d04890c0e0269678852f01f416b8f8684731b8c4078346839b515c09ecf23235104ee1af91e281f72d5458f838301f62c0409d890f10ce0a5c0e68ac7027a0ed411c8b5707aa0ef452f8b13069a539454d8219263a4a7211cc38d076a0e0c9b882392062297c54d821907764d6a09ec1cd158e03ec580829716aa2d2c18183fd0e0e04f2181c1cd158e2d5407d8b010276242445e8b1f16961f645ab87fd0e0a3d641f483fb1626297c2ca8724839b0a5c5aa80fb160204ec4888893121222f44838881163e2d2c3ec838306060e1c5ab87fd1eb2073452f83eb1626104480941cd839a16541ab86e3060219f454d871716990e1e181838d06724dc452f81cd17be11141ab8a81082610441808ae716262a6c4dc8bd107da078462d430387a60f445ab937114bd0a5e8478b4a82772d2ca098b1f16961f642b08b3b0e460e345a0813b15360e1c5a68237048603e42ad942d024e2d0c0f081eb0a46403493d977d20a614f209dc55b02762d0a09ec561167504ee5478073137103ee5aa8b1f16961f6448e8b55163e2d2c2b38a17079a1c243ec8383121224444398893068e04ec52f81cd17be1114540841308222b9c58989b901f607842ee8a9b04460a5a09dc91111262d542b38a17079a1f641c1813d08920d5c2218895150206f4207813a827b2d541c18709079a242443983471222224c2b38a170fb20bec9ba81bd039226e45408b8d01f62a6c18182fd04462d4c5738ac7085e4a9404b80c7036613ac282813d22294dd69ba84451502103c20881db027703ec589813b03650f361e683cf14be4eec5ab546b8b5a40129ddc5611676156c2d6871b277550b62ad8129168601fc0289624885704ec2158b3884730ff411c54138ace285a9ddc53d0a462d0a14bc297158d4d6e98e8b13253b0a5c573527b8e3610d42f0820124f62d0c2ad863716a949ee38d9625201a148c27690bf0a790e661cc869aa4af15f42da51519052024a87fc71507293fdea7f87aa9b3b054c6ce4fcf82323abe8a1925724fd3a0682296548d3b1324327869c9cef00b4a094e03a59643fa353c05100fe041402946a5899211f22e3c56f09b602242ff903527761a9c35280a92a5a171a13dc4db279613e2128c41304a20dfc13d4c53806a44b2626c4b70966144220dc5fd083646d2622c57502ba0ae4b53859c97a309645e84c3f85c21a6a5c4cb89040530ee17097a697f7136cbb64a938cca42224d2cb7716f21f3459341539526054c0eb8d288f1b186caa844a78402415439e41d79d0253dc0b5815302be39c4a6a84a70172075c8e1878d187e2fec622909b256e183c626478d82be054c73884a70172075c0a4816b0056535417d833b187626947578e810f1a49ec84d478d8172470c7ab8f591c063a3c3659151262e45b415d8e7683af05ac0a98e93134a05ac0a9815f1ce253542538eaf1f9e131c05c845503ae1cbc6298bfb0c06436430785a7189a55f495b8c4483af129c0af81531ce2115417d833b03ae1e344d2816b29aa052461d8eaf023e00d405c828922fa12747068e9b02a600ac02596b526b64c549b682a92ddd1e3601a84db09aa2fec702849d22f9075e0a4816b02a600ac0af8e7129aa129c61d89a51d5e3a042288e0309b2057c0a98e711d02129c0a4816b29aa30ec01589a51d5e1e3409080b91fee024465188ad253a0d4c16081d6a6b71b2c75941d788a2075c201832908561af4aa08202a53b02e494e4ff788a202e41548ff7253b0a1436d96c89fef0d4c1d184029c073d5c7018f590d96136c30184f9115a328c0489365055239dc36d94a69d5f1e1c74949a5829205ac0a9815f1ce2535425382fb06764a744d280b90c36080c2d9977b098e14ec82980fd08664d6a4d2c14902a6057c73894d5094e02e44d28e11098e414c75792b71d3e55f4abb95de934b05240b5815302be39c4a6a84a705f60cec61d929d1fee269294ec45508a230fc70184c7006a414c8be8f55093a4adc7474ff79fee53524d2c0b90c06269493dc60f24f526964e189c10f9a269293dce0d1d56131c95b8e9b22c64d8261dc0b91d261e3cb14964508aa0b6c2068ab90daa47941c78eab2c3e3aca61cd3a124a5129e61d8c3929aa057c0a98e710056052425351a1898e55f429c853b2bbe014424e8035096e1604aad91a325fe1c0a253c4c71d621b3c15a9475218e209c25384d709aa) (ReplayFast.packedGroup 6 0x36bc71093af194642b48b58e770cd63b44b1f86bd010e00a4022846d11aa52e445588b504363eec40592ef019a04c49c68e709fd70c4476a8feb04aa420476a8ee51c4213246d78c6d18d24ebc07b8ca32c9639dc3358ef315a23b427f5cdb11dce388c9ca93ae870b5dfc6d5431184aa420476a83851fd60b0c02283109fd7420412a84cf05ba00e483884f100b238847f5866b0d3e16b425194569fd700a435e9800862357d401c802920c24ffca8c81491eae39c4068831098a3055475a438584aa3b5426a8ee51c4231b463493b701ef022401484d508da22b44558fbb112e4d4c7df92ef2bb24e3ca5c82f10d5a0bcc07b827310fa4ab442d8575260109561c28ef10d823b5484082fb18a21ca412a43859fd601f212ac8d511563eec6348e211f7e4bbc01380f398a20954a5c91dd070a03ca87ec57f0a7214b2851c6c1214543b6036936ea16305ac8b550af8c9e1a6a851d08f1da942067648ed5008a1b24840508f808a420603688d4a0af1b24764503b82e244c2818c3df01c93fce1aa81c78556071a7f5c05909e25f127f1c249048e084c3918702854f19ac1534335866a0cdc402438b8e460e2c1a949e18bc219c402d86d50f06191432587f9099a43742d786672e9907168869664838346ac83341bf837e07240e281c113c13f3e38f90b09f5f56cca6493730ba657e480695949f5b122408d95c6988b1db46224f13868a59941174ef58a5e527a763cf5b0bc63d72077c7bb0f82273a074c0ef000603a26a3c15f19d31814b174cd7a63e5ec24c4c5832b510f6e1ed83d71311258e4d1896307822672133d69321290986130826700411f763ee8fea97bf00ac5ef4c5b88da15bc8ab4c0d8a5e3f3a0f0c57d03c105360a68c0c827b4dcc09e85d298a74a942074c0da3ee450a134c04f04d12f7e0a9809489230ba49b1405589d212fc24d849300aa12425e8c4c1153613ac45e4bcfa1ee3d0a38cc3cf0e312e3622c880296af0d8c80c4b4d8572453a2e3c19d0b8d2d0e6bb8a231a9d203e7c986c31e7d1dbe6958d771a7619cc68c446586c60dbc23247198e1a1c64407876e967705e4bf74b1388b21ff2580d5370c41118e1b1836f08c52bbe5738f390d863e1a573c6c915bb1b047a348cf9afa35743b68d74873f10448c4839e8ff71cb439787fa8e8b10a4a47439f8e8a10441de839e84b309644674a5d805e297256dc4bb26991c9633587248f1b060c3c64ad185b655224c6c60d25ad246648c898c958f13449704ac587a62bba50bc435142d21163e288449583055ca75490f8056243a55fc2e119d12a6e26091208ba7128462945298a52174a213c4272d2d23fe00c920486730ce466b46b98d821ae21d0c3c3074101c601288fe80d301a40384a8f866e5ae2540c6c12cc1297e25a926c94bb0adc7d74999933243f252cc02b2101295e25a92e2943313349cf4a1790822862422c6bd1089261e9058fee923b009caf14911857e456a487c2bd2ded2426236968c920f067c73843e5871210841f28466913b0b347d54865816a42ba3d3c4331fd51d561af8ff28e330de45e746fb833a49d2353d5a10e6e1c442d746a58aea4ff234ac6c92629196e9a9881e8ba3009482b45cb82ca45422cad6270ad322bc40b94d284f717fc13d4277a79653ba079c0f310ca09da295c00f0455117644b855b283110c691d92b520750fa62648ec685130a2422e433f913a15a20f0c0350966161483394ab08f9075e6cd81571bc504ce1b38288823f01f415d82b91ba9014e029860f03de07940eb8595096a12cc258801f2a4632c40f085de80a70cfc08f8035239a016402984b109da419c23e8595020618f4293914501ba05dc0d5965b20a65a7c2ec87550eba10b43d5918125a245f43d992d700fa0fa42188dcd1e7204cc7984431a28a4734155843117d6379c6c783bb1bf110c62188d470d8659ea218d1cd00b23dcc0998f8687d33d5c7938dd524123912029c33f023e00d4029906708fa165429d85270afa4e1406e90a10c6205dc7894053803e12d402981af2efa0786216843080a7132485184b3067e006c0908035239a3ee48be85cb00a607ac0f081f70bae040c658852b092a43b432d86df0eaa40543d583e9090254d438d880287d30fa438c880280a71324851833f0036047c090803500fe014cb3881032752037437686fd0a4e194c24045cba14612cc19f81212efa17540f086a70205075e19f801b023e048401a860f03f201fc7d681d70b2a12c425985df298e040a2cac03520ce11f438f924883af047c19f8035003607e403f86150e5e17442e685cb2ce2075c3d584810d4a1ba223cc4b51de9075e2eb85df0c1e185409687aa826704cc29c96250d2a11e429c9535120e075c29c811f2a6a11e448380dd0a76183c2ca81eb03da16b40ed905f20b217647d5969f0f4e0d9437d824f10061eaa3d3c1211212243c3d38fb9229a095c03f490f8e061eac319843188620a9a484c7fd10061e943d1917d25a21b7a483c08d098e183c4cc81770356596c829969f0bb21d542168feb0f0e4604968917d05ce261c5608abf0ab62b1234ac4d5098e183ca018bc71a2e012c9078d2902ee06acb2d90530bb21d542168feb0f0e46049d78d5d00fa328c73b4133898e043429797cd08fe243400b802300324d7c03e8695026635bc6948d651a2e)))) (q (q (ReplayFast.packedGroup 6 0x20b441982270c7e190410f8727208e242483c80132daa1d1cb0883370ee125ce01489728a3b0d0c267821b14c2303403e851d257241dc01c811905864ffca8c8f571a56450c068882d07be5e3228ec51d1e8d4426166827e981b0d0c530821b09e244248c288b924be01f42518d2928ae00bc60651858096133c01c86051fca19ac1689519233e3a2c55584fca27f13c4ae151278c0a3f9228ec6c90a3a2402884c21b00fa41de0149271264a4cc2555d32d2285298673384cf043613c433582d100fa29843c1869f0d7a1b54302907709fa22d442b8aab04fe39149708e3c9557354c01c91cb05ca2aaa83bd4e9224d2986168866b043613c4530803923960b941aa8d17117239142348f1f0dc239a41a286c515f52986168866b099e086c2788059005218147e58817115e13f435e92b30d3e1e2401c90610c8a16b42518a609e3f44fc7a4843d1e4d30de3dd89cc8ce718242f98f1e8ad72aa46f943438686086c3398c370ad601f245bc2b90eda05a4884456b89aa1b04a7788ad208e4f44539856a8eeb0b041d394b08c034b6c15143438c020d0c6c7456b89aa4ca445a8857115e22dc45690c50bfe058c08c853720ee56d40ec856b25ce1dd261bc601068637ba37ad7d7116919ce30083431bf1165608181468687086c1a185950dea132c8c2807d0ce64f4426a8c368ce7086c33984cb27a249ee95c8e8aa30b132c37a821b0b2a0d0c26a807d230a49ec61bd2b921b63c9c5a686c1186d49ee26a930f21b639128c2c4cb230a135423692b915023a2a8c2c5ff09aa4f4c45690c524f530de3b685ff29de22b4862904723091bd62ca83430436399c03e93d1043619cc37a8c371d194b0645688b5218a0f7c42b85a101d20f3c0ec46f5a1b64b022cac3431cba3e4c26586f50af74ae479f451d9f7622ac861448b805e0aac28e422f8c0a5a22007c00f045d0d0e10d848b0bfe15ec2ca807d263a4f449ed88ad115622bc45a90c5208e3eec45b885725de066c53981630685242e99c817901923fe21a1c537023241dc2b592e703b20d0c485531d843601f43b793d11aaa4ce4960cf5702d20d1483bc5ff0a6e046483b883f01d115ee10d848b0bfe135423697fb0af62a049ed88ad208e34249608d0b1a0a4ce46868a73857229ca981cb4d14e63c9a960c21b09aa11b4540930f217b341486d8d0c9e27001c801476182c643aa395c76d2179121e394872b090d15ee10d848b2ff63462245c21b25824c0c98e968b091635da28ec1611e25122e02586c12b5619945d88bb5011213542369597115a22ac823887d1f76225c8a194490916349428e86572672356415c96d32daa19043b0857aa63b13c4064968b1a9e35dc3678fef059a35645c8c90105de2e42981cd431e324b5e36094b4a583086c716968b1a25488621c968681e7012cacb86c111564db47dd80f325dd180610d8601263a4b5c45c8d8f00962aa4adb8673258237cc45592211b3d4b6600b9302a44306442c48fbb1f7e0ba44339217003e488296bc21b263a180496c82dd043617fc26a84f100fa128c99488ad115643147dd889720c2515c0a4852f15ea598cb458d171a521aa499c92d7024a1b5408c8a12a53b14bc94e531d8c024c7445c8deea63b086c03e8d750052181498e8fcb263e3972998c6051f964c7e98084fc8eeb0d0c3ba531d9aea0114a5953178cd62b42892d12526034d4c40952d980fa5a2c680527b90e63832300c21b24f618046e693d11b1d180626a821b260200c403e9329115a0f7c30092d91d16498486d81491e4e4b8e1a2853725c54b669e58e3c8c03135499488b510ae22bc45b88ad07be43142ff867102c614dc08c90eb01d22bd42b586010ae60d1496c5313868a03a2980c21b0bfe13542789329115a431403e84a32d163ea4a2b8d530c9614bc36496631a520b4486d8aaaa5c7046407452e18872597a93dcf3f24f654fa96ec02f2c013f6e268866b1fb544fe21c913ea5af35743b38d7ea56b0644433529d8eba2bd293dc8ab1f76240472e4aab80fa35741aa843905560d145578aab155a1fdc370524982d2054468f51fb81924812890c08b26250c463648d4e84373b548fd9121043600d418882851b5e388495b8eeb009631bc03293471dca15f49248ef10d82565c9b688ab05d2457cc028fbb112e12e497794192926064429f92dca493131c16b91ed0c9e14e433386a10ef63f8a188d1211b5e01f40169249062249b415d8ef0a4db4c5c32d809086230c4471152499b5e01f47109249005a4ebc95b8ca31dd639dc047857d1da2052439297bea4934d1c7724c4789aa311a91dc5eb20a148661d28146a3f747ec76484d5141a1b2471082ef151a13da905c6c92fb90e361c68126a3f744846d751f792220c8a774ceef1dd1474626a93b6a35315bc63d46f58d9e1bd25ccc6c917311cd639a9206a24346a48c89120a3570ba435e936ca3534484057821aa33f1af4362869f0f063d228c4c0772115456e8e888aaa2af17dc766514f89ee22b4898d0c510e544868908ec8a25705bc79351219daa1c147105115915a22ac1ef8fbb2b7e03b23acc7590549428e01c951ea10315bc2f2859d1fbe5e6a7f5c3df10ba08c26c1c63d1979086e10d8d389017230c88680e8826b495409a4311a5ea360a12ac2d927fd086e8518ef11fd60c4412a90811daa) (q (ReplayFast.packedGroup 6 0x3bf47908b4c866f052c03d84f1090a31e419b8fad13d2383a19bcfad090a327410d83370296009c08b940705d2403c7584fad890a3a4464ecc791ff601ea63cc57b02963a3419b8059227e01ea19bc46300f6052c2678337091328a40578d28866f01ec2bd814b066e20e2231c57b02963a2a19bd1450302347492c8d2a8297052c24492d708c5052e0a58337091201ec2678c79145202bc68b414b80f6428c244846327f60cdc338857b00f6342cacb86c11c7622d442b814a98f306f441cc08d090a089a19bc337091301ec26784850436060464e807b090a086c8a2857b08c61224bde8d0a891301ec242821b0af620e463c925d004e03440aa8489270614bc7d64efd8d824c6a244c155004e060406884cf0912221c1a28efc98f3034439a815524b920e603d84850436060483082a9009645142bd8463099e11b4332959725da22b46a890472faa414a231c839037a01ec04684f1090a0d0c23189e9066e399a4f4d5e7015e4552231c839037a121404683430af601ec2318f46907301ec242821b0302133c4438485043601ec7fd857b24ba01ec242821b1ff645142bd84f11072570c71f4839890a086c03d8ffb228a15ec02580d102aa27a46aa8f01004e0d1441c49e99ff6451489f457b8af63f4426a86cf09ee22d442b8c7900f6121410d808d0686546c4f48e9298f33f442bd8c7900f5052e0a584f1023218140ec8f1f0c1a1b7c5138b4500ea26fa63cc4d50d9e13dc242821b11563eec8a18485043602341a1951b1c8a1b3c63c4fd18af60bec03d8feb1fa2118c7584feb8af6121410d82fb00f63f44231951b1eae135408c8605288e4882231d51b09e2496c8f6864f05c624642d485ad0e5a1cbc231869b0ffa1b827e8c4850af63a46046822698f3046430290c321c248822bdcc791fd615ea63cc07b228a1c1468b457b80f631e42bd8e0f228a544c695457b8af601ea63cc07b0302133c44381810072133c2bd80d11e423d5c0aa8c791fa2544c8604c7982aa03448a28d491a3200bc1a287351af64e0c29792d501d915ee8a2823185f644fa03dc08d090a1cac63c80ad1fde0b2403e919f1d4e31e4265919f0af603447488c79015a29140bf8149233e135436784f7115a22ac1ef885d112e3d44017803909960d1411880ed01ca09ac08685592fa601ea748cc79233e02b47f782d11f2520e6042811b107131e68cf8e9118f13fae02290ec9d235ef46ba4489823640c42444c79a32600e48cf8c791d5248147488e870072323c33582d11cfa472c14790071fe52a2e1aa8a8a98f3467c63c8d771e82544c72f4c7981a200e4265919f240a323c930814918f238e47168d131fa2390a63cd00701a2022c03e802f1aea46c48d78c7910253f461388fd105563faa8cfc08d090a1cac8c9919ea56705fc1e6527b8bfe086a8dac02f02de0aac1a2852b04630aac1a28230a33f46d48cf8e8aa4bb3c9c790c17f1e4148160bf97eea36b467c3828e0ca33f13548ad51858e4251328adc5f7288a21ca7f5c3451fd62052885c0ad22153fd60568ff48e6b012c39a5127815a4812860c8871c6541de168866b11fe4302462c173118931e67dd820918f23efa6fbc2af05563d5a6c1c5eb1f1d303671f8d191fa238ca504d047236a28241e84af58eda5bf488e4a8f8b0e12f24f4c60525c11dd629b92c08e570d0c10d8a8f0eea363c0258def0bfe27a436093d127b622b445590c5208e3eec7df82e915ea37346cf94cb27ce18f43958dd495eb1b04540d4b51a011dd610d806509962a040258af50bfe27a436093d127b622b445590c5208e3eec7df82e90eea49ec8d28ac725723c9a3bac5ff099600dc6068df7234a52d45e387752e621cac3768d829bef52d46944c0da96a354a57aca8115ea0cdc7534af58d82132c8d28f5117223cfcaf380af296a35d2540c4cb09aa11b472e86c1150217fca778e0d115a469486290471c8a2b1e395898b2f512a3e1a184d504362a3c6fc8def1b1e456c9944a8f84362a3c5638e6700964f447a395e7015e4b346be4ac789aa496c32791ed029214bc57a875d0cd62b1a547c21b1cba3e4c025921f151e22e48938f3e951f13c42514a1f8232287a38cc5730e3129862c497b48eeb13542368d5d15024694694472b8eda4dec39541b386ea0dbc0d990a48687089c1a1821b0eea29846f98aa91b1d298603e86c109aa181427a88b311ee1994b6188ab112e3eec45683df208e163c2dd8d8f0112450c97793b91212367c0c88657212e375408f81192d121a0cbc686410e871d0c5474775844e0d0c10d8a611bf22aa4302804b1fca37cc6e6857d0eea466c6fd4775955237cc2be860500963f946e697b1115622d47dd885722864bbc7df8d9f03220ba43ba87071ba929861138d8e84a3160c12847718c1217cc6fb451d8cd60b3cb9e425182fa1c92113c343099e163c26a846d0436147436086650ee20224025807d044e5a2cb05936d115a22cc45588b507be217447b8fbb10ae5b0c8a194d714c24ae43028039005e046419a951f1e4e2d341a2965f2f1a09442954a618072354c16195191a511dc610d84cf0ee218149ed88b510ae298495c8e3c95570aa49ff8b4c94c300e4970951f1c891dc610d807d2d16345a3a3d3fb1ea90cde555960a844f1994360804b011211b415782ef12022e44c0c925d299e) (ReplayFast.packedGroup 6 0x132436a845715a24ed43fd8666868713243c1861b2c9a1fe499a869e835f0ba4a60815281ef186cbba4069aae616da009c07b09aa1214009834300d201f40d78def276e01ec5f58bef037a03dc6c741af835e01f4034848500260d0c41780290c1e15f4022807b09aa0214bdd811b102637e444b938f0a7e363c14c933d29260ba40c884b90bb20b148cd8600835f004c03d81af1be50e0e068815501d90d3636086c51bf906be81c80688217187c4df406980fa01a42428013068620bc03d8d011bf2363c01a80b9035e37bcadb92b7115637cc7dd88971f7e4bbca0c82e9032214fc6f780b9006a2fc417d833b058a19acb9792172396007c00e821507061cf4085845108a610b4ae883af1bf61e546ea8767135603bc4e9410b9f72042a0d7c07b002612141a1882f035e183c2be96291baa0d14162866b2336472c6fd83550c06266a0d7c07b256e37ca034c48500260d0c03d8d011b1e01a46f795b7115a411c03d92b71be611b4b528a731b3e5b846ea4069802601ec95b8df3090a0d0c3078bf10ce220bc0d7807b256e37cc02580b917e219c427886c12b2e4db445582e91f76225c97794192772064429f86550bb201a46fd86db2dd901a68c587a500d201e410a8268835f131c307803505f60cec8be847d03820db40d782f7206e408421685d8841326640a94131a1e64172009c07d105e01ec016834d002604c415d82b7188e08240de8f931ea213243358ad11f2a33ac66b4c4789aa4d6472e4131869a311a009c02d105e121410d8c4705760adc74493470096021c26a846d1f263d4495b84c90cd63e3456896e11f2a3a9ca3f88ad1156328c7dd808f1f7e4bbc09882e900253a269a38e5c988f00b49368c4688a7185436a8452988f311c72e49e185b64eaa104d60d2685004e0098209242d114e22996be869b0d342428e88869b00b441784f1090a3f444f082a9056e3fcc02592b71d263d541a680b90afa35748cd975d30013a4e17d833b2c521e3c2778cdf131355cc836434d899a20bc26a84851eaa15f4307919b2eba3d64907904d0c063a4c0a489bf1312069c0d595fd20a640dc1a685d8a0631e3c33584ef2ae64e127f9c2a9105e3fcc81c90309fe73fcc818ce452c52398a7f9c4d50bd613d44568ca3011e052468b8a190b7602e401a8e451cd23ff422a878f1d9e587a4f0c02d0122328c9d7802d09aa4c5435e90511fa220bc17d833b0bd6180c6168e631cd2278488891829fa320bc26a8fd105520aec15b8ce71eae115473389990096483c7584fd19fa24bd47334feb8b061e327f2c34502d603a27e8c02d24d93a460a9962e905f01ec4178e911b993d169cb948c9d2320bc77a882f1d2201f42428e89005a3d1415d82b71e4e3d0cb148f469e8b024465193af1c793a46417807d090a00b474882a905760adc7938e89098e32642788c9b1e8e1e3c33595730d3e1e34370482f905e01f4156920a873f0ef41cf4f0185624172526d6e102a5226e2ff81672c5d20be7a2807d090a0d0c03d8f011bf2363c03d84d5009624045268fe5105a20bc6f9860307be226c2be96291bf650649638dd5253e15741a2814901d13c0603d8f012b2d3eb62a189bc9e8b01ec6f7807b09aa17dc27a8f0191563eec4808d8e84bf411c862876d223a05bc12f4efd99464d0a77ad3471e7d3a4626a923a993b1b44af84a4d809601ecb518a4d0da2367c64e8dfa9d13508c10d4e758d9e0ad4b574c9d8b0605dc94f4c7982e2439220dc2ad005a1b442fe8bfa87a317f49e988ad08360f4431e8ef4981b4e5cadb483989aa052e15a86cf22a103ae01590c680f701ec0758039099e4b0c0a540eb81d620e471e497380125e3241cc07b029605ec01c926100f6052c0bd84cf1072221c242807b228a3a4241cc07b029605ec267888701d6399c63c89731a2d03ae03d814b02f603ac9e2848509e201ec0a580eb02f6133c168883902f6160c168908320e64d7c277483981920272075c07b029605ec267888700f603ac8a2883881d701ec0a5817b099e221c03d814b02f613c47fc80c9009630343828f011aaa00a40429391023620547a28f2107be4d7c9c18f57019a14bc1a280ea981b01ec0a5817b0b0613c47fc80c920c20aa42678f210e0a3c9cacb88ad208e5b54b78875d248e3d2203dc08d090a01ec395422789e227ba03dc07b02e64afc1134337815e28a2113c14b011a1214395846302960234242872b181a089c19b8b8f1a250cde113814b181a38e464e89731cbe023424283370e5532761138c0d1c59118e0b98462981b052c113808d090a1cac64e81731ff202cc5c7803924c21354ac88c0c993b052c5c7812f18f25ef4acb88ad217a411c5394c79af7a34224f4c0272e81089e0468485044e1caa2bdd4891e31089e0a58173044e118e0598ff8844f118c93c822688c7089c0a58705171e34f46a79597115a436c8239302844f052c0b982270e0a498ca448f40844f052c0b98039171e1c14113433782e6498a113d2611aa9052e26a848500f6133c2bd814b066e089c01b84890436118c51480af1a0a011401381d48913452c7004337866e009c02584d5090a12240ea821a8913089c97e807a866f089c0a5807b099e12242314227866e01ec04684851ff6089a19bc337029615ec03d84cf1cea20e48a281811a3a4e4474490530eba))) (q (ReplayFast.packedGroup 6 0x43e44d443cb87962b1691a84a516fa1eec5944ab38e6659021e5c3cb1eb126b64fe8ad70abe2b321dec3bd2e3e2c5a1dec3bd079e0f0c58643bd95e20ef457c495b934e26a43de89ac876f256c58583b7163129ae38d901a908b1f6c7ff8b770f822c9a420ca6b0f7a29b241acaf715662b1457e83bf1621147e420851f106a21143e48b3687972b4c7c88b0907962caa7c8c3d907a62be2569caad15a60f3c55d4af7886a2bdc5594ee99f223ba21c4c40b08120e2480c4a8ba3962a2a415c82b014d42ae21c85f321554b5e5608eaaa5ab10ec36890aaa0ef41dcad3527d807e49f2895c2d1256d25de8958d4e8b2f165c4bb52cd8c063d2295bcfef20c205cc064526d8bfe5a123d6c4330f59499e3d9861ea4c70b3cab94a79855229e4ab95259833a059477a5247887617c4855523b8552581c89f5221823650a2907c15f22d5482e6c795a51b5d47de26d93b7264a46ca8e8cca3235f054c0474a7b886a5b62519c1931466025c53d484f90a2213c4218fbb278d46ae1568bfaa33f10e4b29427789b63cb413b8e82a31700c459d48d591aa22b2645c577033e322a8bfd08f1c4e0ac4712513fa11e3bdc1588f028a570d140b5852aa1e700ac876c2b12dc9423e15b908ea1cb4034863d595051a0d842a74d698bca15bc6b494a28247048c797508f855a3c9a83bc8ad218a3a4a82ac56f02de31ea826c3cf16a1408682a82048a6b14d48bf4a5d89920d54391864b283907161a28e7714ba0714411425784ae0a32295c52b01d93f467dd80aa813b13441688fd102e602727e8c4d120ed3bd62fa96509ceb13341aa87230f1216da483c19d120d339e0159502987f012c61f4c9b8212154a648c17f1e9d323e0ba8724987f5b2c9034c3d95523b0a5d2d2050192573a540c16729e50f8e1a083e2924f324429e48d587be21748da4339806a193c64782cb0422523c1d683388d2b05d4248d2d30e490c4696984bc841f55d479341319ade43dc79c401380261b04188407b8cd61a72009c01300f61214107888504360c4424884c7026205ac0a98f570b061e343628f9e89231a547c94311a11e004a0d7c06d09ed04c624880139502565c54088d5098e30fc03d8311187a004c01d8131090a22b44558ca31f763efc97782e9032200ac835905d011e084415f915f04360af40a996b3035e19b489c8ba501b62ad246acc9b2b2e249a188cce72b2e339c1888c3f026201ec26a88ad1156328c7dd8fbf05d203ac46a4ce7862230fc025813119ce13c424280130262455246ad05d2ae20aa438294c31a390c4609884d51936235427a85f70621339e5cc8d54993722b46518c3f026201ec015905d011e0aa40d79560987f04c468b4a8f857a4172540c927090a13c4009813122aa04c46be49278262135449388ad09ea083c2fb8d76924f04c403d8ca3041e4e4c6bb48398c9e30fa382c2bd056a3c9a0d7c07b005622b44558ca31f76023c7df8149035d1a5603d939723a11246a1a807a8263249c0a484910d2a19c403d801309e212143828a810a5a057c10d813101720a1401982a92996369c488883895031c1449396e300f520e682d96e7294d1c1638288388e570a143954839802612441698927050a1a54338807b09e212140b6815302be39742c1821b098e1e3436d961a8e0b012c41c801309220a1405c8704924f1a5403d86c1209920e6242821b00f641ac65188ad2b2e1a52382c2d32c3646ac84344918e0a20e434a807b002612140b6815302d6057c793821b124e3cfc26385830f1a54e424893e6924f1c1471e483980f6249c71e8695107201ea382c6951cea01ea34aca8f00260a1434a807b19362a0402d807b002612146738e6702a605ac0af92b71eae086c3828f98993701ec73389278056249a547c6951e8e1a54a1588ab1f7624047334a8182da3e4a417c1711e4d1a56009882f0d291cae05c90868d2b1cac02d807b002613c4242864f0d2a2a040b5815f02a63c9c10d80f70dc230fa540c01323da193c03d904d19361af4362866723f23d2234ac07b0056004c32784d509e21a5415495b88e571cac03d801302d6054c0b6864d1ea11cae009882f00f641343648ef48e0b06ac81045cb832214fe0b58153212e3d5a296c16d2e1103ce15885ca80f714b429f86c101e601ec540453f8a5a1cac009807b09e212147e8452d951e012c044872b01e606f4032801300f611b438290c70d82565ca92936d115615b45f882e91f76225cb989143283214e46cf853f0a59431e382807b002620bc6fc50c18cfe0f4cb2f4c3f8f1e30fa839c4cd2c1140e60818556a043160c263803b05a605f4b96879b0286192400f80db07562ad2395c48501e606f4395483b80ea20ea6cac5751b290ce619c824c9fe705dc82a4fd1a2aa37e2749c5e52e093a262ba969899af154c1088108988f05d41d5814281e7083c242821b00f6363c009870500f60bec6fc80f31a020a1405c86c1009613c49b682e9057e2fbea6883268e0b01ec3824beb857e47da079c07b17d62fbc0098219004e03ca547c07b1b1d29ce29c91ec93a7180c6c947058e0a3732107c485002613c4be28013041e20be32794ca841f004c32782cb201e523c10792668e0b01ec3828d8e8f2b3eac2ef46698cd22a3a298c5350a62232a300c66b059e5252229c8ad085b328c8b243af8f1e) (q (ReplayFast.packedGroup 6 0x186c2c0857f21ba200c8c08213071e40041254395a99a123a18cc0c5052f0b1c4c2422585f60cec16b9159076d088e11183c10f3e0a5a111c7b3044a40ac11188b923e200e48388149063216b42d2944d28ae1a2c277848d2ab2514a18cc0e10f66267c3cf8a8912163d3c76e8d6f156e3952111c22501c20e543cf85ed0f1e3d3c3c487b320560bec19d89c51bce331c1ed8edd087a088c5968319076e141415b807c87b71e3c7a782fb0676210403e82b7058a2b521dbc4c90c9e29cc92043958f3e1ecc112902b0eba0bec19d80e109923dec6f38cc70ade179c4e283951dba02e472a8d6f0fb6009475191d3149e48a40a484911e9d0e562b7816723a600b45a5807c844b0bec19d80e109921ecc11282dd23e21a7c1ca85f5133e319459b43958d36192c26487b315c20edc3dd839513550ede34d864b09921ecc57083db0fa20e543db42258f3e089414bc5ed1495089611282fb0676038426487b3198e0eda112c79f0f66089483a8a4a844b1e7c07086711ef6379c2b785e707b60b6c14b82251e9d0f6e26487b315c21a6c3e88b810c961f241ca8b7e876f0d3c33395a10d3e17b43e788a313850d3e26494712c7908960168a4e81c31ecc112834f0c4e40ac362879f139a07cc0fc8a71145e499c2d380e116c50d3e36287b3044a40ac2f8879f16f50a3626495df163a5aa2112c5f10d8a1e7c52582250f66101c39f862709921ecc1468b330c3d0a36a4b84c90f661ef438791e52f2e228c570836b06ba1a641ed8097069e0a3405683b7041e2a5c55287cd154d1cfe3d9862709921ecc9338b330f7a5e5c45186990c9e0f12351c0131b8e5e4477b43db8f66091c35183da880f1b142f887b30fda101c31387b316f2292c3dd87b514ea2dda203c8390d8a17c426487b30732060c39f87bd0e1e4794bcb88a306ba1a6480c84068fdb1b142f887b30c3e0e623dec51f03f6257a1ccc7b316f2292c3dd87b51fe22dda112c3990be21ecc362879f0c4e292a111c7b3139223ec81987ed00fa2a5457c822504462c9434b8aba8f6f1edc3de8b7c94eb43fc1ca864b2c790e663cf85f107310d3e327834e8e7f13243d995a11fce46e439f87371ffa507c4e0847b06c20d7c37680150946153c31a849894971ecc5bd88a320562c6a1ccc6c50f660e64525902b139a07e451792670f12169c39b8b630aca2e12525c6c5073213243d98b2b166629d45254b338d4656848dc89cd03e65d12595d2670731292e4e681fb0a3d0e663d9839914962caa3ddc7b30f752cae3d989bf06321eee3dd8b1b8d461f3a4e1c7d1063227143db89c28fa31f44ae28b2a9513273c0da8a88956f0674ad292891de90e663d98ab716f610d481590170f9e0e6419248a5a1b6273a3a9d7970f521d4c25e46bb916622ac47b88a50d752c562348f1f164d2c3e06389be960f056cb174af38026352a55bcb7b11462c9a557c02d235529d61628ae0949f1d9c5874a4ba0562dea422ce771fc231e2055c4e7033e2a8ca9680aa8fb7505437cd52d15450f5e062828f026225e21e2c4c9048e147c062870f2f2e1ea41b5835d0d321be43a991e3051a48c4277849d2b2a3e8cb8a43c18d8a1b1c79c43bf877e28fc55783c1156d0efe1df83d7078a2bca1dfca4f077e292a3ecca69162a0f0458347c78fb6211453a87d90f8e2e1253ac8450fb62ccc3df8b2e933b05d4bab414382ea050a420c78f05ae193c8f685392466238cbf491550fab0d8c5598ce3270d1f0658d8b4f0f822d4a3e1c8410faa1f0c53a43c9a0ea187c42243b7876e0f221e1c9a313960f0c4ce4e7385ae42ba70dcb1b209a2bfa65ed00f15a71d14ba949c9ab4247b24e0c4b1220925764e0895d13921efc4e649c1938a27043de89be84873f9c12146098f6618223e8c7d115a529ae3978a6a813b2ecc04e4c838e663f3a3acc4bb0eb130de2c2926e980b135485b4b4b957e476a06cc58501b11d0636187408d77138c35d4ab580762ad23fdc7fb2f6d1ae626c86b896931b3c8374b4781123a7245ec4c7117908e6386823886630de41984b3789765daa594c03719792c7623a918686d302241b44b19980a532258bcc832e61297e24e8a5e962307cc0f780828a933d9474b8fa71c9106ee8de81ba81b303642a44b0f82e2474a586cf551e9e35a47a544a582a61292585c16b2c5d2bee019807f050e4532529cf2b1c6a09dc760482f9b8e20bc79643c99662294c1e48b0e894b37640ab8d9882473cac6e381231e5903ee07d8afb094a2c7257dcb4b16921ed45a34af783e207ec2da499f961618244cf97711db5273e48397491c3526ae5bb8afb16f126a65938acf06022a7a123caf7048e1f443eb89ce848f26a43e489aa848723ec7f68246846f0d2411b8243237d2c2e7748f7f1dc1274688c972321b21f644e8499f8bea179c76c46098c123bbc2f88ee292cf39cc2f9967292bf27244e687b513951eee5bd8b790f762c9a4aec7d50f8627421eed4251e9d0f6e4d38c3713950f661ec83db133e0f744be43d992be25741ec89669613005cb354afb8f6a2dea4adc95b0f8b2bec3eb87c513a12bf687d8f4e95f727243e089cc95ef272c4e487cd134d2bc61db8b0f15f60f0c598452db00e14b40b78dee934b32c401047cf934a1f3c5be87d716551f3e3e887cf0f922ca2569c7b70f9e2cb2077d61d01de) (ReplayFast.packedGroup 6 0x94c6884661a2ce207c7dd918f1ca90c6618c8be31bd62f941094319856a0c621ebc6c300d604c411a83d7156e35bc62a8e5487af01ac1eb463b868a3c42035c6c300d511ce0b8847288bf55a42a686fd283d01ae03583a581ba06a2130c0ad161d06a624e8051006a4d8425884932122404413081a90a461bf4a4f41a99f46431a035c2350bce01ac5228b8f015a45140bf8fef059201e41d2944d025a401453e81a8874b3d3c31e9009035229d42a18f5b1d8e311474a41a99e9e2dc43b68f7a8103132c01a94571e46070203cd5690a9a1bf4a26406b846a179c04081a9074a01e4035941f08be18ec2a18f631bae186c15a8acf0ab6157456b953513f918ee5b58acd0cfa0ad41598b712fc637aa22fcf5f0bce08d404081a9074a01e4035845f1bcd158e1c790011e0d117e2a18b6b198e0aa4a0f845f1e9e00ac0b5809514ce207c0bb85ad1d462dc433a945c88bf3e24661821280d7179c11a808103520e9403c803508be158c1088249049a01ac391924a8ac7158c6eb82b50c75158e2a18acd056a273a22fc5e7010206a41d2845f058e3d3c6f3852f05523dec2b785e302e24f0222fc2a908be01d4330445f8552117c31d4473a95240ea22fc54312260e3c527407988ea194403c845f08e60aa415a82b315c637ac5f282131e9d11ce23a86510c9211cc31e87eb0a86158c08696688fd73d8c6558dd7195e186c86e934b0fd616ba2b1c543122628845ad8fe70ac627223f5c75d2cf62f7a22fc45f0fd60ad44fa47eb959a2b242ac89fd00ea261222fc45f00ea0aa4330cfad0c772a9c6eb445f848218f43308fe70e7a117c1638f4f0c76150c5108b5b160a2c842b183cf16ca1fac5b84661858e3d3c489863b9bae3d6c763856f2d3a421481d407980f2402c11d89ad056a244c6eb43a5806a335a0d4c2350bce25cc1d281a915760b9c7c48459114a131ca0f861b157a21043c6853b2dd61cf425d90dd1e520d7c330863a963701f472a802d2e5651d2452c97311492aee5668a7d8a863d7a420c61b0f0e2e320d4d569283e06a21d2c081046a11d437e854d12e6179c1d28f891ebe50042a182e715990e962f386fd0a9a21044e789730749293e5108b5b01c62c1248bcf5f1227150c5108b6f0aca2d6a37ec6ed24d502062f386fd12260204bc4891693eb375c4e7ca4f0a862d6a040c0350102007464d8916922700d4489823b0466326c4e782b51585273e59f8dd69227527cab489168dfb244c37e854d0bce245e59f8f5e922725cc01a85e70382131c452cde7074b5e8c7bd41a995f2379a0a1c1a9074a050a11ac6c31dba244c11a88a5024a046448b951b1e9e0acc16489fc922f0a3c0988125023227d2452c5e7046a032453e427f8cf2245a11ac6c3122600e426585e7157627ac028849d2bbe55f494c92ff046a2294632890505920844293812d156908d626595df093a014401c827f139e08d411d80212b2a404409dc12702765c52452c6210bde0b244524b0f89962b56abe8b1d2bbd2aee55d85e694fb188456a89be939f54644e781b514f9229656782b31e9e22948d281b5150d244e48980cb0d8604944aa8119023634d2489cde712262b842f38af9913e3dea570c49d098e2434abe80c716392b562f785e31db1244e6f385e712263b747af96a11add244e2f389a31226379c36195691dba3d7c2f7854302be2d942d48a6695773b747af8aa91ca9244e6f386c313460ad401a94270c7a3b740af89129347179c7bd89a31bcd2ade15482b319224182553d7a31eb52a5e3ae961293470ad4bd1439b873604a21cfc39f134525b60da89cf12d92a564cf89be9513058404c4a758a863c2213fc2a9056609fc7a741c582d60712538d52d2c0921064208f5a949f14dc6f149c98c362d921c5cb41071602024e2c5ef168925ce15782b51b7521066eb8eff2f45179e2f38f42835f00fc0d745e79f3225cc7c088410bce27146bc84cb0592221c95b818125ae3e324e2cf8112e61b3c6bc807d179e00a4a5d8e628bcf3e044b98df3056a179a4b9cf81002621044b980ad09963fbc4e28f6f22c2577c11d9298938b02b47f786cf059202b4c088b8f228a004c94c8f651d3202848ad49739f0225cc7cc40dd893a014401a890523464044b8a84930e6212c425c847f08fa18bc32887b123c6149c381909506e20ec406e49c3856a4f624b9c013006a3db46f98051093a398c4b989052022124c25891ad241125ce7318cd919ba01f492988fb904e207c83c88f71f76094a420c8411f31217e028900d196208fcaca484190823e040098f6d10be35e477584cb0d9e181408e943f04d643dc86188b510ae422c443863d02925a2418081d890bf0194265957d093a419c0288cdf26c224148088527092e1ec4b9948419f323e046f987ed856a5e4a2f3d7d91af10d6624e80c706b2131c2f3890c8b4b22cc2d288aa8fa317dc61c47c9824a1eee08c89548f6f003cbc647b585de506a3a0c0c90e7f188483e89be8d3704b46414699855e5a222f3cb1d2af916961dd907911ee1d02248c2b52fb10d66310907d161d094e15a86c30cca0bbc273920907da3f545118901122a548435b82532932011c20f8358891b25ccb934045808a5782203c86b11d2443442f91b487b73a24963859e876f03b4125d2ab0b3d084e3c391590076131c22c878d2802)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17ac10d8e35033a408a091c0cb0bce135c12d806b1e92048c41d85eb094e1b046e584f30ade22ac0038cf50d82510a41dc25b00d63d2425381230196179c12d806b1e9211649df8d4f004a17ac2dc88ad1156328c7dd916b0292353c0628e39286e52fc649412380d63d2412d812301951c560098dc68247048c253d40110821c5422c87870306186c26396132a6a129a091c3a500263cb429b81228197096c0358f490bce372441d8ec310a23534065889d02be41ac08b881f1f6e4b7c9408e84913b20ec2f3806b1e92096c4288d4d1d86372479a9345103e3eecad28e3690a33b0c6e488510f0e131c5708f2b0bde13742a1815f20d6046401585c510462094742910d10aa05f4aeb80990a5e06449a480e690a321446e4483b80d6096c7a485e708b220ec79a87870c36060ca008841098e14ecb098637094d20ee2b7883b1b91214644f8f349077178c9eb425b80d6179c41d8f391b9a1c1426b85eb04b6354a41dcf3910763c9c00984c710a2371c2f595df0c7a5a2415c80dd1b69125e398849690a3135c79385eb186920ee41d885090fb14dc82a483b9b9a3c9c41d8f3e90a337243828f271e6a15bc2f1847290771c142b785e508e520765678097137d16fe48a85bf168d1faea1c87028fc300fcad5473f8026362237ec2e71b6e2612371d18f265a54f233bd20b1a0103ae33b8b4680f35e94856406b81d601e4035821380263dca075c21301d6132c24e90672afa1c7c587805100721bf494c92ff2a364afc0bd809710be1b8c2a4c65f2e2903ae109854900f201ac2f3873f0bd61b246be84fd116a215c3f080eb287e3bc23f0d51b1eae4b84778473f8d92060426585eb0fc2360430d88870e7d1f8627e88af0e83205ca208e668e7f0a3c0758a9e8be7046c2e0c1191a75152603580790a9115668fb807c8a933e4c6be94891ccd084e1d280791bf2084c03580790bce1b242f594db1de109feb4888ac842701e46fc806b0d9201ac03c827f0bce135c2f593ef187222b46518213051e03ac2ac8f2484273e7c1098f011ead0e7e2f285f31dcd09fe03580791bf24d1c7c941f1a94a3c62075d0f71af901e603585e70e8207c407580792146451410d86cf25ca22d442b88ab1f76004c2f9877303df4b8472040798e8207c4075806b0bce09fc03c907d04361b3c310873f1076020203cc0eb0e82179c03581f104fe01e43678a45171e02b47f785eb037a26f44df81df03ea07bc30f896f134e25542e08381139a1f8444e839f139509fe01c84cb0d9e442c10d862120fa4b9400988b510ae221c164821102922b3c64d82b316ca09fc5868e41033a155213fd2e5115a43144558013127e250426591a504fe15223e4c6e7301d1d060f880eb0e82132cabe95df0e3e12740d4951b120a0b2480886e323c65c523a0c0eb03e21bf601c84cb2afa12741eb94dc8ac7004c7b343cd85663d3213fc27f2c6107c62b183cd01d601ac2f381f100721b3c0648d1725d2241c0da896e83e301ac0f88563051e1b3c87b80c912f1158e07583cd03e201ac36785e709ae0a3c2f593d3115a22cc455904720f223dc7dd856321ee345c0448d7f0c3625049938677944616fc48a45639e42060483082a90d9e2a7c51b83090c363d641ea96d48ab3186c54f43cd80d61b3c3a081f101d6179c03584d70bd60f3480393d3115e205c72e8d75004e46c21e6c56f051e3c8436794a3115a22ac86290470602083c49d893927a907c607589ef01d64acc265806b0d9e179c2f582c9110e19847f781f1159e26a41598293143a3d62180d69d13162bd216fc35f05f109fe16f83cd159e052413f40eb80d603ac180852d802637721acc4c726c103ae03580eb0bce135c180821b0be6114a180c30100d603ac367835881d7179c03583010a5a03aa22fcb47115503ae1d280eb0ab217ac3678ddd0a8637ec6f7861b08be2d922afcde10c3637622acc56f0d9e4fbc45588971e263772296c5e700d60c041d280eb0026378401a80130bd61b3c9f788ab0422326c26b852d1bb2186c4df8b4516ca01d451385590abe2d7c5bb84750ac514b66c4856f168d0c0603583010a5a1b3c06586770cf31f2467846779b5e1b3c0659128870b17cc1c246758bd630e2180c3011bf614b62f380eb00d50c0603585e7060203ac367828f0cea03144bc430180d61b3c2f383010c3617ac06289be860301ac2f386fd0bc21fac6f785e10fd6135c9e988ad218a1b3c180856f09ae14dc87588731d2641540a48cef0eba33dc1d384592d350c0636780c50a5a24cc180452d8a5a2072180c56f09ae17849e988af102e22b43678459058e03144988985134e21f433b86790602271c83b806312f2402c9fc47eb89ae114e22993d28dfb01ac2f380eb1bde1b3c2f2856f127e19f64a0952481d7135c0754675a1ee3402225c803089620021fec75d14f50f5e02885270a4629dc0104319a5c200ac8fe8850846b12c4abe406b9f0e1b0c1eb823506324bf41eb823506324acc7a7806b0bce0ff46b5867511d63f7c0b793a28ceb3d3c4358d6a87fb0f5c11a83190bce0ff4330c4cb0592221c0f98fee87fb4acc7a78ab71ef615bc3b6816f0bc6046c1fe89bf14d251545134213957a116430d96eb04250c666f3823500d60f5c4d183191e9e0acc3308baf175600ac0b58095104e207c83c88f71f76) (ReplayFast.packedGroup 6 0x19f4456857504be36641bd8dd08fc715d476646a58fda039a290d533076f0bbc57240e781ce02b4290809d015a60448a28f351e7602b47a7876d02de2e3c7f78e850aea03441648ef9005e0d1429b83b68a43039c056809d0a41164e24994cd1349148607391451ef63e1c0568fef059202b4c088f4f228a1484a2690090a6e26ea290cb8f015a604452281491e9e1db42978ea30aea167c35288c681cf3ce40738de682b31ffc4018fab071e2bc2073c0e70472056429096292e0d056607382390a4205647c4437d86d6478a0acd6291e9e183c26691830f061fe4b09837d1d4600ac0ac80d1005614bc40f88231f76443407683450b26240460c8e2b05960d0a2c9c3391e111486073889d1ef63954270d4af07fb24047af40e781ce3ce21edc4c7236e509a1bdc4590c2a574c0d581112c7201d402942538eda11b42ba912110f6226445f83da81cf08e407382531bd5075eb7081d684a737a41298d8b05de1b0c276849d21220784a98953315c9094e6f48d8b1bae1384025846d0c2a1b0c33282ef1202533c41688330f3a411c83c82531e9e11643ff87871bc64484b708d9a84a71b0c1598307086a1ffc3ae968281cf08e4073816b149a3d3a073c0e71cb23e2c15a8ccd199e23ec04940e781ce3e1a0d1c4c7117a55f2073c23904a6039c0d18e53114a3d3c0b582b50126209c8318fc90c7a127448641a38472068c52688fc83473d3c0b582b50c2a024c413906320f223dc36182ef227a288c1fe830681cf13b449f87e302da039a088c1ab02ea080a073cf4f08b21b0c60b8c1b056a18542dd81bd0126209c40f8823104a418c7db910d227a3f243ae87690ebe200c2c98e070aea00ac29b80d1238245c49eb80ed01ce10641bd855d0222068c290884b10ea222c31f83468b27163c0ba93a91486164a49fc16d0fc63d3c47ec459056a1854049882720c623dc89e96db14451f8e15a81710126209c352d06310d5094e35287e31e9e5b841298e53114b131c4c6425382a6116415a86150126229412947e391fa39522ecc61503564d7c0bb89310206080c3f185d8926315f40d5935f2c26040cb6648fd82d60ad4049881f1f762404129c81f1f76209c47b907904a51a9647e86152dc211643524253995232b412948fd856a3d3c47e917a914b0bbc33286c300962404a67882d0f3a411ca7a87fe87ab0bbc36182b1105a20cc8239079227a0f5418346a5a726207c7dd88a5104e23dc831881f010e44f43ae87ff0f3a288c72386a51c0d244e890882c91fb207c7dd882720c621ac452ce5712023d8211cc0cb047221f6056809c894f17dc43e4239819608e4253828d113a23f46fd44a7847214b411c8de6869f0a3447e889c8473032c33884a700b6229411c8f490c361e0c3fc834f0a76199c8fc864521ba41b4277837d91fa0a3211cc671099200d4489849d2afa23c4028828d071623f47fe8f9b0d92163c26b85eb18722d1457f8b4f03f6169c1be8e1b04722d42489c67100b6004c47689131ee20d0c01582a9285d244e26480131eea00ac30d87830bd61b24b17961302a5229625380cb0026229444e8f6c914b004c44e889f1ecd129e06584c9114a244c7a48c99192e00ac30d8783094e0d0c1a796131e9e0aa429786671d0a054c8fc80d10c9e3be41a2921092273e0406588a50992244c47891a1126123f68d084c90c361e0c94f8af703d623f4aca49319f1201f472a861b0f064a7c15682ef2c2605249fb8ea2922722940658cc31f12331c30d8783069e199c29c91f925a21604277906c914b2be47c0489d899200d424e957d2bbe192c420c3d70a7920ee01695648cf70dc487245e9805658ba2f3c63d038915de65e921c89134c1404940cb819601ac7a341a982c23c9a065c0cb007201b403585e7091206a42f585771c2a17a406492e927f638022f4c0131c6a00e426595df0c7a4fec7009689055254622bbc1a90aee067401c960b116a215ca8f8a891e4d15de2f584d7007217a406484f51ff24ba42bb88aa8bd3086c01c84cb2bbe18f49ed968911560aa483095190aef05247d38e7083533b0c71b85ef187a3cac0d48d4d019204742bb8ff8835317bc71b81190aee4afc0d44577829205ecbf28e84891301b403585e70912004c4b385771d8a38e431085e924fa353a2f4c5e91e5915de03585771c7917a624e86c1168915de244806d0c42179c2b7806b12ce022433e448980da032c03585e71d863cd471b85e90ade12240ce8f4f0c42436c74281b512da05445198fa7150e19ec9d944898ade520c45f8665284101b6065806b1e92179c79c884100da227430d803909ae17ac27a88ad208e229441d8489011615dc33e48a58302418415484cb2faa584a44ed2791c7101b603682610996353c2f5861b0302418468582a901124f6c33e88ad0ada411cbea85b480db227457984d7002638d42f584f527d601b244ed145171e3cb474385eb08da022c2bb93269083179c03580cb1e72210444e8f39291238f244ec2612b4e22b48628f210bca15bc2c78f270eda25dc2ce48419e722104428c013291238d2420cf390026352c52281490a6e1b046b4425b80263bda091c0131e61032e0358dcd0246179c065806b04b65ca46978e1510774c8c2dc425b8bce01ac065812304b519f6360867c84b717ac063825b15c21274bff425b8026)) (q (ReplayFast.packedGroup 6 0x39e04e80e703ae02743d9807502b2070c36589cb0f2e120427d91608903039c09181c282b3039c04e815903af1d8c79f41598386004c073809d0f664b34365807502b2129400987b3259a1b2c2404159813a1ecc3cb8b7902b207e44178051093a565440e856483873ce4073c075013a039c0e187630eca075c2528f5083af0274366801303ad0e8e7f483a28acb1ecc30f87bd09da173424944a5893a014406e89052dc213b473f43a3903a56520ebcdd9138639220e1c09d00ea070c1d186cd013a1ecc0eb41c3874602743d980750d9a070c25244fb893a014427d957d293e12c4328823f09261e448088cb10e9e1c5a27dc71b025a1e420e1c1c3081d12960738013074602743d980750d9a180c240c1c316f2056430f96e109490e8e04e86cd0f661e5c4e5809d0d9a1ecc3cb80e70746103e24e8b508747004c3d987970d9a180c0508b7909f207ec4568b31194610ec8b28dd083af070c4e540e7813a0e8c0eb80e7013a01d43d981c304731b344e541d78472039e04e80750f66039c0e1809d01ce01d40eb83a38ec63dea0ebc2c70d9a1ecc56c82b51bc617e45bc815903ae187a073c6cd0f661e5c7a7876508762bf4073425b856a261211cc09d0d9a103a0e1ccdb03861b9c3c841c384220b1c0e18cdb0f221bb43758fc680eb02743d98075015a4514c08879704721b2c3fc809d00ea02b48a287b330221e5c11c8261228a180c36580ad302202847f782a90f661e5c265803509e622b450486cb00261fb211ccf39013a02b4c088f4f0eca29143d986cd08762cc40f681f5145a2de47f88567170501d603a8dcd0902131c04e83a30d9601d464c825b2bbe55f438f853909f631dc712860309b600acb1784f92dea05240a988ab0e0a3eec880823889f7577c31e86cb26ca209c6519063115a13ea240c09d074601d43d98565259a179c6e58d8709b61d8c6da849d0d9600d427c88ad218a411c9aa82a9169a5ebc31e848120ce14bc9e68d950b31179e1d18075013a1ecc96686cb0bce3bec71284db2949179e36582bb005a2fec71c8763005a0aec9b290a7274115961d180750e2a096e1d1807504b60e8c03a809d0f664b3436582bb005a2fec0098e3487a317e43b1802d057642242568e30874701d479c41e38bf21d8c9b288251fbe05b48b940758746131c9b081e30a5a01d21d1c1e300ea02741d18dbd07a212746c284db193a22cc47b85e70f6a13b432a94c687a3004c6dc43a383c601d404e83a3055e1b341e88d8d09b6180c27c88ad1166411c83c88f705de1fc4b6a43d1893a13641e843a3855e078c03a809d00264d546ec41e380ea02740f1807c83cb13b470141e3a4a6328c45686cd217501d66f3809d0d9a25cc0f1849d07463dec0f280750dfa060c01585648dfb1b3437e41e583c600d404e87b307463dec7fe897303ca060c3d6807c9133153448b8f808f5b00b424e86cd0acb3d7c2638b1b1f02414c3ae8a9283cb25cc3668f4f05ce1d944fe8ad715b2159c2b28acf0b4e2b220f1c3a312e602743668ac305ce379c36680350f662264263818308fa296c0a9938d0b065b8484b801b07162bfc06f8a13175a07940f187c10f5a16d244cccbb197e00ac729888b91f651d21d1c973013a1b341d18de6903b00d49c047f9adf63c9a3f6c9cb0eca3d2a27dd46f09f51f8e0f481528f330bbc35d46a58c0619f626c8c388bcf13643688dbf0be20bbc35d84f888a7180c229452183f62cc2207c7b31e9e1e5cb7d41e9858e060c2c196ab074e2674a3d89990cda07a452b43bb82a628fa11cc5830472425a1d1c5f914b212b49eb423983220e9c11c80a884bf0e8c75e423985d2103a0acca6f03e62de2073c79914dd02760738159015a45145228b8f04c2052411c8f49013a097c7308e111ca239ac2ba853709aa455a12fc4db00263dac74f8f770bee14dc3f1423982b202b404e815904be451479f80e704be2b740ac80ad0472039c30a8fef055229142fb881c84bf08e40738159015a098404e80130c2a02b47f782a9148a451412f881d0bee3d9a1dbc6cf1ccd0d3e3678f9284bf1b3c7b9415981ce08e40ac825f0992004c338805b1eea014427695df15664bc452f923084bf039c0ac834f024605641a780e700263774073815900261b2411c867100b652344568ca300564e4c82e808f05520ac40a9834306f63d2a0d1c52f0bcd0566073823902b23d2464c86150346373c64f80131e6601442768035093a0784249854715ba3d147a08593098e4e140bb93368347056407382391b9a3d2471e81a309da014424e86c1006a00acb72859306f61c120d1c0131c6a00ac3608f451e5a131c4c687052dc90566073823902b2332400981a31bbe36446fe86c909da127484881e12a6214820d1c25f076e1b2402884ed15663d140d18f96876f13b424e80512122078455995312a661b241db8f450346397a1dbc6c9076d097e0098f770d9200ac0098e4f1e8a3da4263898d21da3d5a0acc0e70d9e08e4352815909da424432a825f1b26136c98c87b484bf13b424e805103c22acc84895312a66097c1dd8bcd034636321ddc4ed212254cc24e86cf076d097e6c786cf0c2a17dc1778aec82b3004c3678bdd1b12378430a82ef04be3764263898d1ba20acc1dd875d1262056421a8b6084bf18540098d8901121b3c2fb853727b6) (q (ReplayFast.packedGroup 6 0x12b4239409b80ea1af437086df099207c404d91450f06186cb09839106c201d435e86df03e2026c8a286e10c3613243c1961307220b846c4802b01cd0e4600983911ba23a3c1d1d5ef2ae10e4600990f31bb90d860098e40813701d436f81f101363934170c01303e1026e35e84db00260b847a5914f1e8a3a3c04d8dd085c300d435e912721e6004c6ec8be1291a2e6429b816f000244541a283391b7107c603a86df09921b847a781f1228a1e0c30d96131caa379c7af82b10056054c90041f19caa01d436f803503e2449c6f341f19e9e0ac47bd8171012607c440f429782da469a133cca319cd098626a93ec848313343c1861b049e0b84b1494a10f1a2ae48f285810afe58cc3fe872d0c8d08e615882b51ead088e29185ae83f70d140b580e483f305dc1d881f7a73248b20f2c76d18c244720ebc8fb22c9070e26d94a30ade117a073c2b1285d02868658f57056a374204ec6f9249901ee36f8075813a1ecc03a807b00a2039c64c80350992098414688f12d52577c32581f723423ff429c80a103ca075a050c6450c96326464b87030ef6028427683e881cf01ec03a81f7238e02743d9807b00ea07dc0e196a90a72468433880e700b623c4146826101421e3c3bd85a72056419423287c683ef01ec44e807481cf01ec03a84c92bbe02743d9849d2d5223c41468261113a46840e191c7078202843c785a70d2e3d3c1118ac305623792050c4c90f662bdc1e2407b80ea01ec05080e7192a0ce20ebc0e11e85028603a887d014201d404e83c100f6075c0738e351b8e136c91d86a283af028404e83c100f6039c71a8dc72a123cb2073c01301433ce403dc07b014203760098e4c80f701d4050809d07820374009887d0c0601ec5f0833880f70bbc27e8a8d055201ea06ec075013a0f04050801310fa039c6218ddd09b6004c17780dc81cf004c7b38ddd083601f2050ce5500ea02741e081d7228a028441c8f4f05de10ec0738de6814301d40eb8c431e9e02741e081d705de4514050886903e33eec1fe41d780ea075c7fa8f7b09c2379a0ebc07510fa379c7af8159920220b4651802b24a6023c0b68f1081cf0ac49f040dda27e4a4a050c43b260e0c1c1588dba80eb01d47a3807519920274073849d0142056426391a1121a55f438f853903ae014406e81e589da2acc70141d7898e55f429c849d121a1c7c8d086d104c2075c5fa8d9105de079424e87b31bea1e7c64341d78da2075c3528e3283af1b4426d860309f222ac01582ef1f7658bc2e593f282b3039c13080751cce37e404e807501ce02840ac8f92838712741d1415984c21b4430184db09f222b465181592a2e12947ab41598da2127430181591be2370c6c882ef2a7a1aec45688b31bea431483c93071eae5b844398da082b3056433e8e3282b3136c55781f0824717f42f88f8e81cf028403a821281433e1c03ac075221601d401a809d0f66039c26391591ffa028464c8123093a4684aef957d0c9214e40ac86cb03ae070c0c182410b6a2bdc0fc87bd2b2a405411d8ab8838732640eb8f270eca070a0ebc4c715a9070e263957d0a72577c32480350f663ff48ac840f0f26169c2d68a6b0e9e1f1c0fb88f92b2a08ec1df4159813a372448784a51e9d048e0ac80a10245056679c80a181ce131c0fd8ad503f6027405087650eba056436680e7006a1ecc03a8ffd098e08e40c190530386075c4af824719b61fa20fdc0a10eba039c01a809d0f6601d47fe9159098e07ec24e91a12bbe55f457b86490a72147c39791a30e061d449c284ed0e1e22841b5854883f7056404e80a10eca1d7436680e7006a1ecc03a8ffd098e07ec11cc0131e99028607384c701422b540508159013a1b3407380350f6601d47fe915904720b1c12d852c84731b344e587b30f261d2c3a787490422425415282e905521f145a440a182b2027407380750142129411c42418efe543464187312e2908e60c180130d9a08e4307860314d232d46ee8cb30fc508e600986cd180a180c9e988ad1bba411c01a82b50d0e18f448680772119028604e86cd01ce00d43d980751ffa456426380a1093a577cabe8649081e1e4c2d3874f0e921f1c3aa81e70e9a596c32f84ed10be5c52050c159013a1b3405084530a59056604e807502b208e46f3876504823d3a11ccde7013a01d40ac823904830ad43668296847301d40738035013a1ecc3668159139645643c9874f0e963d3c11c86cd137e16ac2d3942704220a941208962847305640738035013a1ecc03a8ffd22b2178411c87930e92257211cc09d0472056604e86cd01ce00d43d980751ffa131c0ac875d0eca3d3c0fdc18320a6070c0eb81fb0f7a40741638ab883af1ecc2da87cf17b226aa0e1c75d0f6617843e587d30f7216d45978bd91709056604e80e7006a1ecc03a8ffd22b2056425284c72bbe18f48d086cd0f663d3c159843b2cce09acaca81eb03f207dc2da90270f8d056604e807501ce00d43d98ffd02b2070c36691590f663d3c21d81d711021e4c3a782670c1e07e42d3889884cf2c9c47c90410fb1075e2908b7882b3027407380350f6601d47fe81590387379c3668183056a331c66182c703d20eea0acc6cd1e9e10ec2f09159098e1ecc0ac87930b021d2c3a787490f8e07dc8208267042216c41b08391206e11d4507415997062cc42b381f71459) (ReplayFast.packedGroup 6 0x36c227dc7711b5a17c46d94385870a37b21eec4fb07ba0fe401285eb30023992269c5eb1f310fe62f58df487bb13c41ee866b0aca0fe42c1938509a614a427b43f989b213dc45688af1946205c1fc916a8acb0b1426c856502ee28644e9803f010a204c7dd9409014a0ba40c89217003e44e22b2c5eb20f513ee27d8f550b7222bc40b94411c8913ee0a784fb09fa14a64568ca3216113ee9a08d90829f19ac0a78583270a134c25380251615129e27e88af102e51046c7414f89b213f4457881707f2413c0a7446380fa0adc6f743f982d6053ea208d8c80db053c0368d5287ef1af436280ca80db053c03688508007000c00481d48793032c3d98621079226ac23483f707f2418222fc4f10d7a1b2c065406d829e01b4a4496811c2901b60a784d908be52242318e3f0d8201b470085f72a2a22b48628e8924b901b671f84f1256e0aa425393550dbe01b2231c45f08c62b0470044a782e6132c458829b0e25119616884d488c713c4895445fa68e52246c342498076403c32782cb042231fc124414f88ca053c1d1c0131ac9053e232814e8483341485a8872833747b494e8e72829f15940a782d920c20524278845f121613642fb8d391a2e34a42ba81930232213c0e9414f8aca00e4265858f029e464c0c592bc829f1594120814f09b2118c2fb84a72f9213e40cd88ad1a1a34641d18d06894f05bc0b18d308337132c458866309b213e445688b3115622d486283df11ee3eec42b96c3094e2e846988f5709b2535c08c85372b6a03a40ec92e703360de422188912a9e216c1789408894f136427c88ad208e43142538ac70b821dd2253cd3b0eda45ca0a7c4a7029e343468a8d051a321db40ae86c12101053e253858f232613ec3608d3b1a5635ec0a790350326171c4218011253513ee93684d90b1e13e445688ab218a13ec924814f1a623a2473844fba4da59242c7859d0ede1db40038d312b563d52253c46324da1364be484f9115a4314823858f094e34c46ad8760894f49b427d8ac7094e35ea27dc4a71a6d090601c858f23e241c40c582411a2e47c46bc90d11f7634e46bc819d09f60dba0fbc17508aa0b041d3847308061c740fb4265874e05d4a3d96ab069212e425d82652c56051424cc01b093100761d3866b191e4be415284b70a52007494a41f78f2219bc0fb43a1874222522b2c5651a024e4c4128fdf10e634a22b2cd01090235f42b2889f1af115962768a608a9319acba644fb8d5e4fca20dc4c90c96106a232c4fb08c914862918ada89f700e426594e3257913861748b1689ab00e433591cb099613b491892cb0b0a1d6400e821715661c0a259c2c50cd600ec327900f0d3a0c3c8ae44a58c521b6c4df44818d823d12239c1752cb111969a394891b1d07360e68fa888bf02ccc084453a3e2377220dd2430621039e15e80e687fb132c3a6946b201251321e0c4f11eb203847aa43bb83561624ae990a5188e036c8c082d30b12050c5f395d2874b058c40597a8874743148238ac6872319942ba84d927b64c9c45688ab08e211bc86291770b3a0dee80987690ebe1b921b7c56f284109062688fdc842b0b14b974159856e21e207bca51059e19ac30083a7054a007c10a821705f2583c1b7835d085e219cb6884b30f165ddc35040ad8dc2189454a409b8d8621ac17788ef10de444a03dc6c3172101d604d8075049e1b8422c80ad098e060c3c3878d00f609041df40ad81ee056403a86e1013602b435e83a306f60e440098dd91b12366426d914e87470e8c44e83a48747026c05680f702b201ec26c80750dc21e1422c86bd0026376c6ec85eb0ade14dc8a78c7b1b3205241d140f782b2026c03a86e10d7a1b7c1dd83fd2c5203dc1e0802b02a623b40098f2f081f17acb1743fd80ea0eec36f81590d7a22740098f451e590f162fb8b06877701d4370809b0dbe1e142648459049e0eec0c182410f1a0efe167851d2ae62d5c20643bb80ea1b7c44e815900ea1b7c04d8abf00261af472684db077617dc4ee82ad1e150eee0098c39294a3c2a0acc0750dc2026c0568159077e0eec6eb43bf82b201d4370809b077e3cac1ddc3c107761b7a1e0c4c723421e321dfc0750dc2026c36f8785099205641df962901ee1e348d08caf1c8e3d74751815314f20bbc9fb43bf80ea1b7c0ac889d1ebd0eeeb54849d006a19ac16791cb1081056604d80ad1bce3ce40ac809b00ea1b7c1dd96291f010eee72a848509c23dea0acc3bb02b23a1461f8e3682b30eec03a86e10136093c36f84c90f0a05643c68ea302a6034439a8c1d24c5056603a809b0dbe2afc0ac8e548777026c03a86e102ea116436f878507470b3cb2c4339898e3faa056c0ad30210b862a18b0284c317948d4409b81363c9c13082e10722098613084c7228a026c03a86bd0dc21b7c30d87832c263ce419c8e351b8e0e8c74143398136004c79c4261806a01d436f912701363ce413080750dbe1af40098c951b8e20bc8a88339227d026e04d83bb093a014403a84c723422434abe807b0dc214e458e88f1253e19140f590931f4a4244b8a8b6709da19ea1ddc09b0723227403d4235893a0144848971516ce08d21b0c4ed25950b8624e805100ea131c8d0890d2afa14ec29c8b1d0dc21b7c30d88f10f064a7c348864514ba2bdc0f588352126405440e87fc83e3412443540e79f66)))) (q (q (ReplayFast.packedGroup 6 0x45642be84c709da440c30790a1117a076c0fc95f303ba4e2c0a74201a38e2e8c778857d098e13b488192cb238e183c85088bd2be616bc0a492b122d6120c6518017115a30dcb2587ea83ab056406f833b09da335416b81d51f261614bda41d58d7a3e4c26483e92451056606f833b02b20804104802509da13c426c959b05520e1406181d503b7456401d857d098e13b488181db03f107565598c01007a07521c2c57d2b2e22b4651916b0292131c276860f2be60c9e85088bc84130cec276820909b24bd49de8e1284131b04332857d098e009430790a1117a57cc2d781830eba5c048444201ab3e38b410097251c39080627683270776565c13f8e0883f315f426384ed117a380c2a38499186d076e1088fa52716091419197cf053d056606f80250d8260020a7c4ed22be601425d90a5162e151c82f85df0c2a4b6a06fc0df1b1d0386307857d098e13b445e92cb1c0657cc2d7854703061e4c2eb944f2a62076c3ee855681bf49e46f784ed255e37e203cc06d0676136406f856301c2004c03c92791c961b040098c15004a17acacd92f52c5e0af47148e41277a054c0f4821a80f30384009856309e213bc0ac8e4f1c9645547148079182a0aa415b814f1c8105660ac80131ed9056607085eb02364a0a070c0e124f21cfa070c73f0ac613c401f80131bb6377c8aa8db900520384943821a81c3004c6ed8be109e213bc2f580e105b6053e3c7898881c3004c6ed8dd101c2378436287db029e366206fc06d0676037c10080250676056426c927903f23094acb959b25ea22b415e8e2f19463d548b593bd02a607a470f41f989e207e406181f90412565c4568ca322d60524012959b05521b0433884f10bd6049408d815312aa254c36d87f70fde5962104c0252b2e566c45682bd1946483c70b41f9ab2e22b4651916b115e205c45988f7004a566c15492f503f21154104811b02a6018c19c826b0d82199433884f10db65c6c17491531cd10826604820883f30094acb959b25ea22b445782a9057a389c6518817182200ec8ac821122d6054cbdd9107007a09ac010915d01b6460488081f885af0094c00426585822662100d2791b1d06be132840282b31b0416b8025035e19c426c84f1070a080483a861f09f258bc45581491f76056406184a482b311540ac4385804a136472d93ef0bd622bc98a92f52c5e205c1548e2d00760844aea94db220e054c70e826b27ce091417a826484030b5c0d7803f08ae009426c84f109ee4db484c91dd262a22b445582e904d6043415482bb19463eec192832322d602940618149032208043f784092ae20e149f38d9c870b0e9c73e41af89b20b5c19386c1035d0c9ebf38e4285af49e46c640e18f061b5473983aa81bf037c07082d7064d0d36399849685af1af462184d907520b5c1a683850c0617ac7ce4385870a11540c1802520a213d415488ab115e3eec40b8bf32e9e05621d4c6bd188637e401286bd09b2399c269905105520efa193c6bd09b20c9c36283a91f2d0efe1e084f4875337c40128f8f1cbe360c2dc905105520f02193c4c905b613641d4832709e90ea6278931720e90c9e72e8def0d7a0f04b2342d78d8a39aa070c0df0752038416b8f57098e1af426c83bf00fa00ec73384d322b213d401288af102e46c413588ab1f762fcc174935d057e08441e098052d665b1c6d383270f262bdc1f243c1915e205c4558fbb004a13c45f991b105d209ac1928561064d0efe01284d9056e134c82842d789b20efa112c2d70c9e089473988e30fa90efe01284c70d7a48a425982c50a921dec3c187a907823f9c03e82b720a2178428285eb1f3503866fc84c70d7a03841d7c7830a910eae230861b0ffe200c8f2954b0779038635e84f11be603846fd43a99f261af426c84f109660b146f780251ea2118c8569051103e208c83a8fbb102e39745f991b105d209ac192846120f90e16012811b286e4ef471143758f1e0b6c1d7862709920efc670413fa0e60eac29d853906a60d8c96897a682031a84b168ab32485037e06f8101027e0e146d08d911bea50547dd88ab07f213f209fc2c109b213243358ad1027e00941ba83a90a3a1e3c74885e1077e052489d43bf899216d42d984b72ae611d4aad43a989e2267c80f962e86eb13243358ad109660b0422a83750f1e060c55c840d07521474322864b0f1e13241df90190b6e0d8c999437589e241d401284d92c5e13e40a488ab1f761364278861f1cba056601f93f5250504fe264866b15a237bc09f84fb02b104fe3c784b3099211540c184a70bc20efc2da410185820f74012813f06ea14a484b938d298610bc08081b88a53397c7c787e11dcd0dd6160845502ea5304174837513320a646184375858205d4a6082e90532397a09fc3a70582136427884c904a219acb9f8ad1054a007c00c8217239600744cf962f02921c9409f83750b190f7616083dd1be23644a4294c287bb09446f7415989fa22ac7dd86771be5037e06f8159070b1364414815322d50d0e36a834282b3129c2f58df281bf136427883dd01860e1406f815928a244ea0acc4f1096641f42c1919b1ba605643398ebf0be23aea06fc02509b258bca2884d909f222b465180252c5e13c425985290b06466c0a48627024a39d44a980df133514a67a881651cee3ae21c2c4a7070a160c27d919b2cfe) (q (ReplayFast.packedGroup 6 0x25e21e0c3c12a26000a1e0c05b0782363a1e2d5852d750f06264866b09e2000c17d80c50d92092487b828f12f21b841e091c70f0613641e282a9055a45fc6048e2f04a255cc6ff878d252e384a1e2c6c910f10f0600182fb09e21b2414790f712f21b8401284c918ce25d415482ad22fe38b43c284d90bee1a844bd962f08ea165a1dfca3500f90eee364800283ab009400186c909b2075472f889b1c465b841e28e0e8753009411c931487470bec27886bd0da201aa1c2c18308aa5b7a1bfc18305b61e3cb27909b16822eea1bac4db06e908a62fb822886eb135c68a4373a512029216ac1910d710a662f58a9884ff1b147ba406d899a0b5a001c00300da354a06fcf290eb101b600180df00da38f493c84f12b863d1a100c4cb110e0b24ad640df800638f406f806d0006080493c84d91e8e3d0c01285b90bd622b4455905119463eec154916b22d25054915814903223a2c17492730f3508060018dcc81bf000c71e800300da13c4009820124f2037c13f91551e6509fe8ac833b238e327c5d180e11d9508960c195f28403004c93c80df1e620cec10040df9b8e471c6e7406d800601b479f40038006037c1d141dbac5240c206fc0df007201b40018d7504aa3fec26581db22b20b54af38ca72a32052413f8299123208948f683630e5a1cbc5cb86d5064216b42d483510c0a0f2a14ccd3b1a3234acbe48605032613f487095b484ff3fec01c825503b645645948d5d0c7a34e4133c6650d8218149ed9689115a22d48238857218107a627e81930de9076e0f481db0072095403c8ffb024a00e4161951904aa181408c827f04ce352468d91c727f6351213fcf571a3e471c3a3426780720b0ca8c84cb257a464412a8345140a27e42d485ab289a281c1e983c71406280419091170a921ba20f4c1db0072095426582c3257a54640a4860502324f6c45688b507be215c0e98d2903260344686978d1a11076e7fd8d38829f064c4c740df8006345c19d800300da35d406f81db1a02136c26384f12f66471c0f4814f0d7a1b142a487831afd053e015814f2c5d07a60a483752e69076e680826703d2076a133c6c52f9235fc162834283b7076c6bd84b304cd076e01584db0bd658bc0a4815302d6160c0ed87251ab9076e5e581da84cf35ec6a293e518b222b415b8ca31eaa55c41288d2683d300ac276857d0c1e471c85097c92e6e076e0a9816b04fd04de068819f026e212455140df89e20cec001806d1aea037c0618d010d82136c0ed802b029e58bc0f4973502a608449c690972baa035c0dc41db89b613b413382bf03b64ef45cb42678056131c2be86c103d2178485088bd0b620524acc808e829f17ac0a741e98056136cb178bfb02be0aec696414f8056351c69b40df8676340426d84c70cca1b040a780df05320dfc1c281af0d824fbc6ae88ad057a099a0d7c211057e3e840bb81e908aa4f9c1d38373035d0e165df8265070a5e4a1bfc37f1a89037e36084db01be054c015840e81bf037c693414f8d8219c426384ed0afa183c0a79103214222f4af985af03064ac4a13802325ea5b9415e8d3e86ff2e6c01585eb04ca58bc0b58d3e853300b415d8bfb2112178454b420985d20822114c5eb1ae501e61aa853b2309000e03c806d0006158c0098e4d1ff65fe410d400380f201b4001410183264a2c96240038676000c11481010072452c733925f1c4238340cb91c71cc50406080803909960a6492f811d0072095401384db267a1194b8742998236009c96184db267a064c75841018072132c95e8039229605ec0a484db04aa132c1bf915905aa28a414c83a914e608948f6864f063e16b487881008753046c7768027120e4cf214cc4db007209548a584ed0afa06cc08d802705320f9499e437f9ce23bc48e3837f1d6a3aea1bfce71007e136c014811b010a034499e88151cda0f7cbc542299cba08a4013837f023a5d047c6437f89b606f4278811d06fe4cf448581931d4d0dfe08e84ed06fe16248418f9286ff136c99e819308ca3aa2114d1931dc9000e00184d904520f7401c84cb06fe0b54653951902920f04acb88b510ae398c8738e0c86ff49e4acb88ad07be09541fc422980061364360919320fa13cc457881707760ea2001c3bf07ba118c276857d0996329c0a4821907ba4e1433184d90d82565c45988f72d8622d442b88af102e22b41ef90470c0a047400181d300c6076420a837f2f76579448e80430082512c19888712daa08a433f446380720954acb88af102e534c26c9597115a0f7c1fcc11d000601f4bc68e4487bb00e48a583dc87cb0ba40c884ed162e60142a3879487bb49e471043bfa3260efc1d443c18ad2565a1dfd597115e205c1ddd4d31cb90eaea2b803909964ba40bd965d24ae4c2c99f85cf003650ea1d4d2791c390e1615e8f54867f0d144fc42d78f061b542a4427f9eae099622a826483f3150c19f4069898e0b6c3c7818300d1037e13f959680f301b403c80df0ac607e406e42098a722c5a0fcd2790a5a13c4104915503f10826012857d03f2466ca4882092c52086a104c07d004a004c7ba8f4d0d8a0adcb7241f9804a00fc08d80852ec220540c88ca30a7e45aa0accc2f2642208a06fc07900da056406f8e5d03ab471c73340df80da01e40ac80df0676075427891c71746080415f814f018631cc0ed414f857e) (ReplayFast.packedGroup 6 0x1a0c3ae92570bd6358a0f9c605032b071c00980c5025e358426c8039174e000c9e988ad208e547c6ab82b32de21694687412f8bee004c0e384d91752000c06293d304c222b44558d5710863c8486d8d331a4205440ca4123824604bc0e38cff19da000c1ba80c50d9e4fbc45988ab11ee03aa097c00305f6031433884f1025e070e30181f2825f070c01c812f038e0dd400180c527a622cc45588f72a3e0804075cfbb01d508064569047038e03140018bb91eaa0acc1a741c3838e345a097c1c70452071c1ba800305f6031433884f127a622cc45588f71f7604bc0d981c31ae616fc5a141c3818a000c367826103863d520d9cf21040104be0628003038e0dd49e988ad208e344c43590bd025e06ca091c1c7024634020eec1c70bee344a0d9c1c7018a000c36782408247132c27680c500061b3c0d981230afa060482984bd20c21d7433182a911ce1a0a091c1b30996000c17d84f10246089c14582c9110e19841088fef256e07743ac8230824706cc0e380c500061b3c17d8f21024617dc68984d91a86401c17782af2151048e0e380c500061b3c0918301115a18f468b90c5208e51342978d5d05662bd45d8834fade21692180c0c500060c0415996888603071c00180c50d3234fa0d9c03909da031400186cf05f619c4278806501923fbc180857d25d206cc36f82c9099615f425e8ff9030a3fbc1478079117a440c14d8979289a083c95883c28603000c17d84f101923fbc164800305f613c40648ff91fde13b40e380c50d9e19c416686df119e0ff44e5419589b2199404591d7072206548ba42df8b0634a20f9c6df0195071e0e381f30006544c6c7422789964acc06494ec840303249bf41f383e613c400182fb040207cc26784f1018a19c400182fb0dbe1b3c14790f7078e24ec49c80c903024184154942b2a4a5e1c45688b30ada18f48239079289a5b54184875d20a616d4065861b2b421f3455241f38006031436781f309b20b7c27b41f383e6089c95984d9000617dc37182611c89089e11381f3800607cca1582df91563eec8c78e5c83e7000c17d84f1018a19c436f86cf078e032487b828f018a000c3678939127617dcb5d9525153e22b40f9904720c228dc15485912da90a661389818844f000c17d822684c3031400186cf27a622b48629047060107ae45d8658838f0314248800281c723ec8b340c5802603140718d64818b038c00980c51ee5065e3b588ca818b03140e381ea818b000c07184f103d6455436484d9099a004c02d82fb018a0a64325864504c2310c12886e105be2f846ed8d9921ba1e340cb821a85bf004c27b8879115a0ab465195711cf1098607181eb018a000c17d84f122aa0a3c87b86c90b1e004c16f8db91ba2376c15582608533031400184f122aa19ac17d828f21ee1b242c78013245e147415482df1ba2376c130d0ab248e086c2af84f109460a62062c00309e2455417d828f21ee1b240628261078e25d428e86e108ea460a16fc6c909b2004c17d913f10f10986a8986c909b2004c17d8d8922fe21e20f5cb4b03d6038c00190f700260984785802924463922130c00321ee004c07182612a2638a2130c03909e2000c17d8ba509a200a436480132976523446a8e4083d707ac90f84f101c6128a0f5c0030026038c36481eb05de0efc6ee41eb80061b2426c801301c639246c487d11c51038e0718d7d03d6071c00182fb0492038c0f580030d9209848e382df04a20d3c6798d451916346a16fc0030d92098417791c7069e33cc6a28d3f05620b7a1a7d1c71af2340400186c90bd62aba16fca8d27dd09868e384d90006342468a867519d907ae00182fb049207ac27880e300b6000c17d826109b200e45d283bb05be344c6a190071ae6356417782ab05a24c4495b819f1a490b7e01c82d124c2052400182fb09e24adcb2482292b62048a130c4f100060bec01c8ba509a219ac458846483d7000c17d824901c6000c17d83bb03d6344c67e8d43200e56f20f5c3bb000617dc26c8d01187201f2091d53d0005006633584c9054a1a8400c945f3015042e3648f4481c7016c00182fb09e2042c07184cb024608441648201110e4adc7f7814901923c8433081dd0eb208c400183a303d613f44558f991cce3e9c7584231842213b41b0969f0bae440c2a38ab48247042c01c80e30006016c17d90f7051e048ca8f823105be00fc130943d1e3909861d18f5705f613c46fb91b3103641e4184843b04c10b7e7ab90f705f613c471993e91bee4b54130c6df00d508c600182fb09e213b42be86df0d9225e4064860f064e4e0a091c00301c6048c87b823129f215ea118d0f7078a397a0f5c5f71b050756a8c8cb081c7042c02d800305f613c416880e3006e08448078ad30e8a2e9416f923881c7038c0e3c2310005038e00190f705f613c4168866b1fde418401c92b7019205240f981eb174a1354364904b00060bec14790f709b2472c1aa81c71c5e038c71641c789b2472c1aa81c701c6390c1a282ab1515038e13085e51522038c4f941c7838e3d52085c3c1021637e2091c3b70ab20d3a085c4f100060bec06283c10dbe1b241e3803b03aa136403587b30216456439b887907520aa466d87a912b6257c1f983e71b4e31fc877410b89e20bec03587b30246042a0eac0030782319c11c951303a90f1e17d90f7051e))) (q (ReplayFast.packedGroup 6 0x13c4395961b05d21b6c8a4940927e61ecc0068047000e107cb1881a10ae6213208fc2a9208e328c3608665002604bc0a5811e838f4f6c4558fbb115a328c360801309e215d4b3e8007000a24cc497920719a21b6c30a8dda829713c4001807508aa052c0fb8175074e4f343ae94c1080619fc174863d27e650740c88b412319070e9ed88ad0436000cb44863d2996411cb6a876d0eba328c33284d90026000c05c81950582052c4969121025d06566e893651e05052e22a82c108e504be6cc93651cf102b6009812f0bfe01bc0568f331c9e54f445688ab07be3eec9e740ad802604bc03780ad1c9a1b042ff93db115a411c8628ac70996004c0a58195234a3d320cac5ff27b613649e580131d3505e61648fef23123ea20a5c6c1099605e486d814a82f317fc9ed84d9279622b43608013000600d413b8c4102f228242d2417984ee0abc73c40ad8bfe1b0426c806f015904be09786c100de084a097c12f2576000a0a5c4d90bfe13e44569047218a004c5638f4c825f01bc26c810b8bfe02b6a52852c80df080412080ad025e052c82b8003015a01bc146814b025e13c406380352f2a02b4037800302965aa4085852f1ad23baa037c14b025e042c0378003093a13c47768ecb073e070c364953d00d61e6471140ad815a000c24e84c920ce192c322814b00ca01441a680352d520a3409784f1018e0f5c381810b032a05e435e86c90d8a3d243bb82d12c4505e6001849d0992419c325864502960194028834d006a5aa4146812f09e2031c1eb87030216065425b84d902f214bc4788a5f0bfe13e445690c52cc649840a48d690b42071c3ae86e107163aac59d83b11eaa0ef43f3875a838f1684534875d012e588a0bcc10b02965fc2056c10b025e02b427883f6815b042c0a5806f09b217fc0978003093a13c405684f9018e22b4a2b81c3218a14bc06596630f66189458a81631ad229a40bc8eac832b1274a2b8fa900a2424424995f90329042e097814b00de019400180c50402042c6f88ee71e82136430286c929c1042e100814b025e01bc0e3823102163b2a118c1c7040204bc26c8ae72f95071e100814b00060194062806f1bf104be00181c70296019409782310483052c0378f928463000c0e3814b00ca08c4097c49d0992419c3258645051a5aa4028834d14be00d416283d7025e1c0cb8a900d21260c3418f82150e9e1522118c2410462071c0a5806f113e3bb2120c23109b2090400196a90a5e23c426481670bfe5f2c35e807d005a4d0c41285491fbe5f1a120c231038e052c0378e67000602bc028849d09e207cc03e8f99005a3bf481a4231800602bc0a5806f1bf2080644e8002838f071c001814b00de22747c941c7a68e052c00180af093a014427684930a8e01bc032834d038e0fa46fc41c78006127483384c91bf1052e001849d00a20d3401a84f100ea0d9c05c917d22c20db41b5823523c63e94791949e80df01bc26c814b0ce213c40e3845f12ce13e44569047015a031c0e180cb04021ecc79e8e391d8a18943cf819d150e502c5bd40ad89e202b2100c671000612742788fa9038618f4bd780ca838f000c057849d00a213c40e381f3a50a077615f8285006a08441c68da6815f12740578fa9163a515a0e3c06f0ce2048c001412f88d6493c8f1412380a2127401a9361096242441ca849280df048c0ee812f038e01bc15d97251d7101be772860500de4f6a0eec123000601940628dee82471b047a28122838f0afc0ee4123838e0aa426c86650d82000c27690910caa0194062812327b622cc47b86b705d2080424e805109da124c848862f045207ccabe422988ee0d8464142018caa199436084d927b622cc47b86b705d2000c24e906703e712d423582a083bb000c24e805109da124c2a5909100ca03142788285250a077431797590cbd077624e805109da124c2a3834d006a527c0968fe2838f136433286c1000613b4848865500ca031409193db116623dc35986b7083a0ba44569047025e16ec0a5849d26aa5a24b6a863d0eda55548338929096a224c0e38da51b660d5c22b82c12f5a24f48908e70838f136433286c1000613b4848865500ca031409193db116623dc35b88ad208e5b5424e96890c7a527c297876d218a04bcb318003093a419c25a8d9f05d25eb46ea414b8ce213c417d86cf0296071c17d814b09b21b3c3388003093a13c47d481c30c7a032c3d986090c4a4f4c45690472e1a1d741cc41c7818e02b636f80ad0f66032a0e1c4f10dbd0656806909282970bec097c065000613c406280c7000600d424e84ed00a24bac24941238bee18146d540c5893a014427684930a8e42441a684cb1f52515c317871f28e5000e26c800280472ef468a8bb903ad000e00181230026031415a81c700462e9c5d48d0f11f64172011c4f10246000c17d812f018a19c401181c3025e17840018123018a1b3c0a540238006031415a81c70452077427683ed24120bbc135863d032a4d9404880932086008c2fb83d51a8642346ac419580060bbc062881f19463eec5a389150ada0b520a5c1950292052a0cac4c70cca0ad492b875d005642220a5c1230006052c062412f8006048c06282b520ba000c06286cf2165048e09181c7002633e426581c700262e9c06280030d9e19940978d61032a17840f9821b0302343c83082a9189e) (q (ReplayFast.packedGroup 6 0x287209dc60b098213ac2be95050baa06b481b8551044a2204950411f8afa182c27590a109824b2c5e888bd097a2b6c0c192a1110215441b681ad1fee5412085c3eb15a6091207fc6d5265d03ce0b492e281df0744af680e481bb04643db40cb8a6e5eaa057c033050a532c15f9290815b0a1401994cb057e416c6d340a39eaa02860af964280ef14dc1a28119074901be3c1861b0b5d004e263957d2bbe5654324800c8007004c001406985b61e3c22a8183081a01a41b186e706a501a616d878f08aa2ae40c1840d027e131c034853b0215016e4888285006a532c10882bf00b6091417482f720b6052c57d405b850a2faa023c0d102aa312a003d23d06aa14eca0f4003808e016c00384f10006193c954400380b6011c03b800700de13c40018075043602b401a80af05a24984a8c81490c0a01bc278800300ea086c05680cb01423c0c7148e7908720bbc05140a189e2000c03a821b015a13f445988ab116a41e47dd885701420bbc48a951d03263a3a065c4f1000601d410d8e3503d23a0a057c4f1000601d410d84d9015e3774015860509e2000c03a821b187206a4b1740af89e2000c03a821b1dee36e40798f02814307bc71a406f800600d417284f100ea086c05684d904a23774737802b19d1016e02384b30006011c003807709b2028426380dd00de086c325867100b60b141a18737019622e405740cb8ce2016c16280070686000c05c807709e21e3cb14818303b6115476780ef197101be32586450c0a01bc06540dd8d7a0ebc13f40cba9c2000c45c867100b62f846e890dd09fa466c45a8de110ae1c1a037c00311720b143c7825118861af40de806f1cde17a2037cd8909fa438403740a1800622e428e80a1015f3774a4688ad194600ac047816b1e990286001941f0ce2016c35e827f196a444203bc67100b6000c00384c7006a13c424e8051234255f4aef828d11e20d3433385390c8a41943bd806500ea031c06e800d2b2a57e4b8a867b04690196aef8645051a55f405c800d2b2a0c7c18b869e801b127401a800d0276557407f835f0cbe08d2023c047015e084c00380cb00ca546c00184f1008e01d4057821b00ee18f405083cd045d0286278800300ea086c1338f2680ef032c03281790005019602380af00ca01dcbc382b51bb901de00184f100ea086c05694d91b8d019602380af09e2000c06586df043201d405680650c7a52344568ca3208e047c03b80a12daa1c2c056948d115a328c08f88b510ae22cc47b84f1000601d410d814f0c0a07ba0a7cb990f6a01240f540778422001c001941f0a7224342638035211a336c1638077052a096c9288be11569047e278800300ea086c8358dc68197011c0578f73008e02bc00380cb023e02b4acb88b320f201f4278800300ea086c0cd8e4c823f442400140cb808e02bc278800300ea086ca188ddc815f13c4001807500ca001c2638035093a01448d0957d2bbe0d3429d8539163a02bc8c086df018e546c06e80cb0f6611a439b86270f8e2284387837d2e29037626384ed0e9a164c25e8757075502be0018359000d011e0238f730006011c057821b017213c41b38007006a199436080dd22b20a1408f814f29960afc6d38911294e0c8c82d83510db60ba404183630c3611d41029351032223bcb7f90c9151e39020a7c047015e086c00380dd023e000c14286c10cca02e48a284f106ce136401a8d8917c2532c15f8da71222529c191905b0db60ba48b680830c3600f40a5c475040a4d440c88fd111c9047e00182850172001c278818308aa1cacb6486db0c365dec45283391711042e22a81832c9e414c5a081fd06a5037606e9597115a328c97a8c7d000645145479571032a099473c40dd800645146ee40af808e001c00184c728624ae46ee406f829e36641d3817d0711011e0018007098e55f4aef8b1d0172127402880af09e207cc1ac400da99a4c2453b400780de158c03780dd008e001c006806f2b6e004c4568ca3272613c40018075218a47c46e885f702de0b1429b90eb0e1216842b68de10eba5ed436a9622801b004c006401985b6323c1d392d30b160062006c4f10006011c03a8007099201bc0068047000e01bc7a284f10006114c03a4047800e01bc02380dd0436136400980ad29de042c93d816311563eec08c853702964b04000811e83373cc47a682ef2a39052e0b188ab1f7622b41ef81190a6e12a49608009023f3f54793410ba4f6086c26c810b002602b4be580031c6a3624a9e918b115a44c4702410b8436136400980ad0216086c26c8013015a53bc4558fbb115a0f7c00184f123164f3c52940ad8d923cc2023c007008e01bc08f821b02ce004c00188b909b25f2c0c786bd015a066c7a682b7068a2974be0412f8a62216208fc06f0026000c45c8ddc808f01bc10d800701ba000c45c84d90992004c2968167008e02b4a77827b113622ac0008fbb28120ba480786011cf102b626c86bd033601f2023c01309b200b444d800da62e09fa003c01300de02b410d800309e201d405c80071c9e30348c88dde800f01bc056821b000613c403a80b92322004c037800709023622003c5f70d82199426c801300de02b410d800309e201d405c93db115a22cc455904711ee3eec0e182a9038e047c00394cb0c7a19fc3b694a51ba1001e00182851f760224360866509b2) (ReplayFast.packedGroup 6 0xe94964834e84bb0d0c964823084531284ae041c9839237ba0f4c4e9092a0e4c00a9466839302cc0ed81c904ba07a411481bd0182107c213442b83225412114c22903d2109e274849b224600ec02a94670c92148c2a783f186e2197c9f1422983d20bec24d912300760154a33833b0c9208a20f4c25d03d10e3e1c7900b1b4d04ae30584eb0afa428401d915909820afc1088e03117a2f4406c863925420fc417b82f529be015c6d38021071e04ac81c43f189d61304965860b0afa4284c02842b07e242fc89a87a5084e1b64a6f96c68807185cbb943ff8c1613ac2be84c104224b2c25e8adb0212154481b86ed25422a6c3c983ff0802369a12ecd8f0066100cad994c908d6123c24f84e92ab653240de825d26cd100e21d84031bba115c6e64403ab1210ec01981bd08a613a4ad994c9093e100caad846b091e0976257857d213a40fc31a835f06d60974bad93dc88a7114c21d84a1095e15ac6e38ddf1bb60bbc361819d02322b944d98a7f254a284a22bc3cd1be5114e21d84530dba185c12784c10942448c2e985390ad619248ac8dc717c2376c86e9181033a1dcc3bc88310b6a21540a4809888a71b7412781078c2e13ac2be90a10942448c2e9853923021e8c08385d488770a1405e8033037a085e2508083170e049c1c380ac8393076c0598217037a072421d8ced023a361c6c28ced04e20304147958c88771074680442587ee144a20fc49b26cd107603e841ba3be37320e4c1c91b1d103e3a98a2e83930724680811d055e103608e89e91b7d0c8636c95dc855f00a4ba08df283930abc30584c1093658d49b383210db206f4092840d037a0494680811d0052284450581c92ec110366798dc5023a51b2157c2af00f9102e96d8594855f377468080292df2204c938421783b602cc10b82af1b1d0f5e1eb85d2880713042749615093e0fde28886170db90abe1fb84030ba64dcc29785390c7a0abc5f8807d17da373408c802f12023abc4168d9f07be217420d848b0a065dd46ea42af8ba614bc01a84a10096139c260847903821bc437f807d1b9a37e408c802f05de1b0c03d82af1d5e027c6ea8d9f04d6425c9c6817d074e160c96c8bd118a5100e24281bd094200d42e994052ad237346f982ef033a150c4c8896b085e329210bcd8f03b602cc1fb81db042e0ff605e86d709820fce1f98548842f012c05981db017a085c6ea811902c24a3ca028df287f31b5c6214217890a0b0405e84c1037a128401a85d326e6501423c81c12ad21ba410b95d5054a1ebc1d38df3036a06742f78543150a2a0c3cf86171bf50fde0de800d1bb90fce25085d30b4e145a1f6c03f231e047401482712449037615c80dc87cf0b041d3817d212e5f7c9c6840b0812109417a80d72d610f96146835880cb131c52f8064820f40dc08395048157012c05543dda8ae16a47fc43d789d622f21eac5ed15950f36b65890087971864b8587a7084e080a0aac0d102aa580c92a88d08007000c31d43c780062bf2098c00302610f1600197068787000c62443c180062eaa1dfc00319890ef60018cca8777000c7a743b78006317a1d8c00318c50ebe0018cfa8757000c6d443a980063e1a1d2c0031ae10e8e0018f14873f000c7b0439980063e0a1cac0031dbd0e460018f3a871b000c79a438b80063df21bec0031ef50dd60018f7886cf000c6b6436180063cda1abc0031d850d4e0018ea286a3000c76c434f80063a921a1c0031cf50ce60018ea08647000c691431f80063a5218bc0031d090c360018f388603000c6b742d580063e0214ac0031f110a460018cc08517000c663427f80063d7213dc0031abd09de0018f0884cf000c7af426180063d6a12dc003195d09160018d6a8483000c69a423f8006353211dc003175d08d60018ef88463000c6a0422f80063ada0fec0031e2106560018dc882f3000c72a40b382f23b940bc80b3032a37bc05a8e5d1aea046c013803f228e204c7dd8fd523223cfa0d4c0b5232106560bc80b3032a13147e281a91cba3d9c7538c3f239a3e320cacdef02f302cc0ca81fd1b5e05e410dc4e90982605401c80550936519c38f8733299a14e4084854f0c16071c2578689274a18c412786dd2a36460452b87a30ef205eca8290451d021cf43fe4179816e05e20fec1fd1daa388469c821380964e4404297b91dd507f66d780b128b251940f9c5d30b5207ca006d4c9098255f4aef95f90c5e0034aca4195816643d40ca81fd1b1e08066e694fd1a0102762f6809c83d3363c0f48d0083fb02cc05d95fb03ef18640f9c5d3280a1284ab489b1135e15742ad89512a6a26d20cac0b3032a363c680952903d3377408d8027228e204c9c881e8832b02ccafd80bf032907a6b7c8df2832b37742e99405094255a49018df28167000c0f481f31ad6394c01f8ed91bc602144098fbb1faa3cd4059819483e7000c0f48ed900ea02e417d819483d307a40f7c0031db907560288031099e577c24e80130c9208ec11f8fa503aa5c520f4c00303b645147fd8f391caa53f46b741db8006379a0e3c4ed0afa12f20e1d5a3049e066a0d6d1cd1f5d06a626284e90062014424f8fc50b25068636c95628337605402a803928ce3c8c34d419580063cd48c88de282f3130427480392fee3fe20a7c39d05d208520a5d4590ba612842d4898681031284040413f8522))))) (q (q (q (ReplayFast.packedGroup 6 0x19a0c2cd4b1ace2ea45d3888a82d731b46348ef111163b22075d475104e207c47b8fbb09ce288c07589150f3a10ac011400f856e39dc413882310c644347f29237001d011e30c9462801f003c0aa401b8b1e02cc00d804700fa05ac08d8185061a13040d1866b2b123d0c9c88fb51e625e7c74541a38236061401f911b1e8d05ae0168d39178a2f041808d530c320bbc156888b1afa05ac6ae96292eea35e40a993f71a5105ae0168bc51782222c6be82ef0602130473b881f1f7619acac48fbf1af235945ae82df2dd1050e87b9222808f011c266801b00fa0bec19d858f0166050c0b58c6f1a7219acba395890c8a192c77590dd27225ba476a416b8dae133430c80bf2c2e4df4a94837f096e12e48cd91b902d600fc0428815194639dc7aa93911e9905ae30c937d096e35e46b28d5d1afe10c43cf85ed02d634a4525817707961f0a0a1c4e703de0c0408d8143077658a412882d51f6a0d4a0a1ce77103e208c7dd910d22d205540c88142814b1e7c4ac4047803601f42c780b3014a011c69c81591de104a62608320808f068ca94861908aa02fc0c182030322426c086802d09ce4cf422a8619017e060cb6e909b02520d8c6be8d650576011c1328bde808f207c7dd82c1008d068ea94802d034600fc08d8c131ee64e448a397b91f31068e05f8d7d1aba35944878a8f009635fc40f86d9112e4e248018d78814b163c05981ef09ce022418083a9051600fc08d8c2f0576207c4118fbb102e443405297270322050c0aa83bb030609941608153126e08720aac02d03f5050e06680d122720d4a034c26502a5011e05f86190306115484d82032dba04a40c883972dde4fc200dc58f0166006c03e802d008e01a40f78ec918de31ac9b985d3001a0bbc506863d0e3e3b547df9209105a3bc46518645012a43740a4872502a501a62c780b3003601f4023802d211e07bc7648ed1001a0bbc0b591ff1da9011e03a8619017612846268517008e060c0344047a11e01d42e9804701765014ab493730942186428b803502861a443698ffd1305050e03a86190942131c05d8517049e4dcc28c8c4d006a0b9c0e086e90de218cc8e782a5054249a40bb81a7075a020c59e81212ea901a6a87970a808f57ec03a401b808e01a412884c7006a05f42c182fb0676050c0f780bd09424dcca0281c10c660c0c834801b2e75050e26385830286083c145826480d3011c03e858f0166131c034815503de02f40f64155800e05dc0db83bb056e05acbe14069805a01a40f78ed126e6068c2e9406986b2001c2c18089017205dc0d381b707760ea4133890f151e05ac1a28295103e186c2ec93fd14920b542a985bd148d011e03e858f0166011c17d833b02aa1e3c16d806903de08a436b962280d302e4034415585f60cec0aa8e7103de3bc405e94050576236477541558306115405c84c7006a05540a9818306a60ea415d88d905aa263416086db2e3228fa0aac61909424dcc1078203038211e421786332edd011e03e82fb0676163c059804703de4dcc2e9863d0a5e05520f6c6d707e5055601681c51da1011e02395fb0c3202e401684a126e6174ca0281b72dae54bc28b852f2ad216b450786d7021a07b437487a901f63d6475981551f35011e1dd82b702a602e40168035000e131c1f281f306a60a2c133834505ae19ac1628ffd239628e455891c50c8a4374bda84ef0c1e011c556845d106d011e2638383008e14bc556957f090507ce15b8153005a0d4c13383a9068a11b4332890f03e6139414a882710460b5430a9063221a15f41c1852f07b5083e01a84a103821bc48be41b78c3202e42509373189a145cb6b970b036e1bdc34741f3857a02520eac0b300f207220c2c029007e09c4913407980f2052e0a581bd012e05e4a8d81851c7a345c6168e45023a246473386c30566435c164812513fa142c4fd4185812e47540bc414ba90e05e404bc1bd012e052ca43821b030a53f4a8d8bc71aba359448c807b1af90616a438d5327d63cc455481f30109052e26781bd0602052c7fc8ca70191052e0bd841e81df0c8c01f882b29a5025e0de81d5012e4754a8d828b0776099c48c807b0751025e267833723aa0c3203cc25501de06f401c8079051e01f471e8d1702f230a46168271023a00a410d8e4d232e398c2be84eb0c164e1459b81252a3e2f446fb8947012e27c203cc1bd00fa05e40589459001a501425085d3030a393403c95691cc60f7472285ef05c103be12a809f837a03bc04f95c3043601f41c983ed00fa00e417281bd1aba0b44092807905560cfa04fc0ef007206f40a5821b00fa0e4c04f8d65223e3dca04fc07d23be01f402582ef09ce35f455586c300f6547c107809e8727354c798811d00524bdc8a381f3af723d0a0a5c28f037a04c436f80c915de25e2077c1f3029600e40f982e5077601f41868439023200bc0b0834501de5f441a940ef83260344077425d83260c7a0f9c03906b207cc18683a904ce01eca8f83ba829702c40a54099a51202620f9c0b103e6516212ac393026a563c0bc4135917206f416e81250072563c92f825504ba01e41dd90610292107c1918193023200bc1a280d1067e03bcbc683b902690e4e1c980391f9a05e21c9c9d5205a0e4a20fd2c906a50e4e01c8255077606f41619519024a01e412e839305720cfe08c833e8727) (ReplayFast.packedGroup 6 0x7240298059013a007422a8053017e12fc30989a102221b646fc8dfb1b3e14dc2fc876302b100760298059003a02762138122803b014c05f84bf0b1e184c27589a10db21e5c6fc80f10b1e0afc10892cb00c221dc0c68759239e440c8508adb156a0074291876d0a6e298a00ec58f10ee2f5c5ed801d1b2d01860d585891f422f22029c58f00a6340422a82d301e212849b985d3050a3f0c1c3872b2dae19447f387c9025a453464484291bf61e442048b1101f5014e68080bf094202ba00dc06100a6006c04e8ee5113e3baa055c4a109861b5c05e82290a2e12e4568862280c3027400c8053003602ac09b8ee500c234e48ef8ec880ff126cad197eb0a21018625f84eb00fe1b5c03080ff09360154b1a85c92f6903fe17d833b09d6317407f974680c30bec19d802d097e13ac63780611a7101fe01684bf02863b5424d8ef11e3601fc77941439e2e34e209bc0ab1d72484c696406180c239c4ba3866b062102ae27593730c7a02ac764920918de31ac77880ffa5e25ed2055c4eb045204f204ec0531b5d01fe36c8b8a80a7006c00c80ab00a601fc09b809d01fe050c44f91df1ae9050e15682ef09ce246c6bc40ff828603fc44f8d44813b02ec0d684a126e6174c09e81212ad2068c44f82ef097e3e5436385ed013a3d9c66a8cd31d4e150c4d892d30cd626f428084bc834701f4929881f12063db209bc01b003202ac029807f1e7e04dc44f92131aa104de03f8f3f017606b425085d3027a14bc0908f490bf201f47a188450f3e3c9c0d1856f01ee05b409b8e82834715bc27385430b862334862829682431b4cb67407f80fa01fc20d8d0080ff06b46e682ef1bba06b425093730ba655a46e681c9006a04f403f861d1bf61b1c38f81210d12140449341219bf637cc2a1879f16e6405c575407f8e3e02ec28b8519049e1b4c7f38691141e04843e4853d0a4e095c5c3807f229a603459a899282b315d419792ab0b31014e00c91cd0156006c0ac81a3038a01f40db91df09d6014c79897b5093615b4a3081ed1e9106de27591cd036e494c5e18bc7103e5ed47dd8fb70ada16249788fd51202054c694803d0012359409c849b28fa0e74a668495054e3c8c9c541ed8bf24f5a0e2c07d24260712029c02d00a6018479396e11d1507168e681b724a635f45e28bc111f506de8e68d52834747340d1841b239a34020d1cdb529fa33ca0acc01b0392050c6ba91df1e7d050e77d8d4301ff00940a140e3a00e203c071802d01fe3cfc156950081ff353c6bb8bb51762222a071cf191df6321464080e31a8502ae07f8019003602aa09fc04b09ce02246be8d790cca316a055c2fb067602ac05f81a3027e1b5cb0b95a300fa07cc78b9617017e1b5cad181f3178e35e40fc89ed056e34a46ae86952e8d04fe25f80bf027e568c35e86d900fa484c0e28d7e827f02fc0ac89a1027e01f40f981b703da1afc78b8d7c827f02fc273861d08c204fc195832d05d20aa448d81f9af4635e20acc6d902b107ce44f8f6c82b31af403e81ed1aca05647b941ed836e3c5c0e2c3d11af906de78b8d7e83470bec19d80bf027a473425093730ba600d436b96d72a5e14bc3e4812d22fa11443d4863d00fa068c0db879f0f822d543eb8b1e836f00b40e2973f1eb1068e3d48f9b0a3e5cfc81440ab817e02ac0d186d72b46585c0db8f6727223e320dbc0ab1ae9068e25f80bf0346568c24d80550db2539c45089b91f1a1e7c7ca41a380fa3d9c6ba8f930236012c88d419782361742055c0bf027a06b48e684a126e6174c01a86d72dae54bca31864b0f9204b42f0853d22fa1ea429384511f1a3e5428f902913c23f5c7b382e901563a9a086cd011bf237cc4b28ddc81ff00640e480ff021a585c36b80bf2b46048e6808df31bba562c29b811b0bc607e2086c01901fe006c17d833b09861b5c05f96152c2e12849b985d3006a5b5c7f387c9025a55a48be87a908a237cc6ee8dfb0a861e7c5ba8b230fae2dca07fc01b0032072409e84bf017e139c6fc8d010cca14dc07f95a309361af436c94e703d237ec6f986550f3e3e1493240ff8a6e199405f84e701123774236887f1be6184c27589a10db237ec2fc8763267615b42ba8d9f03564ea420585da81db08fc11d83c111160e92030c46d09ce02242ba815b19a2472440f8fbb10f61ab484f4053805a02246e0881f009611b419a88251fbe208c40b88971f760adc0b884e7213e58eca3c80612282017c17882f3090e15042a2855d0cae09cc9e085a110b215cc0cb4019803207ba00ec6650a6e139c1978575106e443441f836922ee45d4461847108de10641bd859e8033006403a807d061a477c180401980360bec19d81db005601f4029837d058a03b400c83011e2e4e4c1338823003a44341978352803319ac29b816d05160224264828100322b441338353052a11b4025857501a217e42cd88c311924434864822122f503b629b816d0776043415b8345104e208cbd188631112443416a852b00ce0e0c076826b02360d4c0668301035616240a380b9073a03fc1f08767052904361e3979d0775014e03e837d2426043418080b900a50436133808906020ea429b80b905765e8c8bd82d5104e207c411906327fa4434b8e8575052a0d4c23086152dc206ac102810d00cf0f1c98983ba80a7458456a849d238612c4a66812300a6)) (q (ReplayFast.packedGroup 6 0x3fc197883d1032021407fd1f1047d03de07080f701fe04dca7e8d7c827721ac3b69716826f06f4076808d0166038407e80b530223fe40a494fd02473574435876d11d63f7c86f85751a5103fe07b80ed01fe047e79083ba821b0bbc33286c314461a0ca90830726f22484aab40ffa9fa06f4076808d016603841d2886b11ca23ac7dd88a71fbe288c3ce80ff09da240413d40ff8eda14dc0b780cb0b3e17842b685750bb606ac19140f781da038407b80fb016a131465b80fd04f21af405a81bd011a02cc0d48f270b1e070c7fc8fef02920aa47a3803f09ce0224332876d0d0623a488680ff04a63a2a07fc32f1d0503f630980b5035616240b981a703fd03ee18680f9a32603b207bc0ed01c203dc0d48d5281ef464c11f40ed837a0072070d1cd01b706f400e919d00e9031632680f6815b06f458a409d93d60312041c49b03d101be266806e80d70bec03540618b16267202bc1df1601014e2738b46803b006c00e805300c2015c04e8427010602b406cc42729fa01c41e68d78815b354c79893911e85020e01d8427042212fc05d84a126e6174c86a863d0ca21cf405687c9025a14f438085270042036401e914d010652bc7ea408381061874a0686dd1e921ea4289851f0972108c21090948107146428b86bd04be020a06cd3730c7a3cfc9048f92815b02ec0fb40839e4e3d1c332870511e5015e8e680570b1e02bc124921300e2354c034c04b1faa20b42168d7c80af473402b8249097e4734275861300761b74287849b039601a2038c02b030901a625f861309d61b74287849b239a00ec965806901b604ec1ff82930f5501a625f861309d61b74287849b239a35d403480830c71015e8e68249239a13ac30984bf0076015c12795790395015e2758613007601c402b912d015a036a02bc071042247342758613097e00ec273849b01b645642be80ad214216c42d793851c0654c49a5814916720364012803f2376064482f81030042015c13182a92b0e025206dd4fd1e7d02b62be832680e3473427584bf00d218e431e8d53241235f2034cd75178e22f2030c053003a006c17d833b096601a4030842700b6484c09f81f280b700ec02d406184220afc034858f017e12fc01d861309d647344d080af25961b6403080ad04861154aea87ab00e218e481780db242635fa06dc5f9158901c605f94e704220afc23a915d00e20932041d2a1027608943a4913480d3084415f8069017e00ec041838f01c2109c64d80db01da03e4a34949b0506369a076ca0f0c3235d408d895081b7084401d842719360afc1c78651096602fc23a80ed08aa03ec14194690aae1864283976301b503ee10882bf017e369cb6483490a0e51a42ab40ed857e0e3c07d8211193602fc076828304fa08f4a3485570c32141c3cb80db05d2457cc0296b3065212ec22881f5222e0f640d38ca081f7187423086d90896554a076c2bf1b4e416c81297670aad038610882bf096601a405f84bf0076184c27589a129ce4b2c36c849b00c2047c05684552baa55ac3d580db05d2457c84384bb15b60a0cb1585da81b7139c0cb8d74815b473c0c68adb0206042401081ff00ae0ecc131408384220afc05f84bf0076139c891915d0c7209348f9807101060ba40cb8d750c320e12041c2112baa115415f80bf300a4f9c19483eb0376141c1014071a3e6336c39180bf0c2626841c286d9061e14f4290915e80d300ec8e6805b89424dcc2e98651050a02fc0418b3d015a1154226917d0de61f2482c8619271a03f41014053803a006c029807500b60924186918f105a328c8b383a880b701d4124802b01d9014e00d84b300a60bec19d801d0036016c03880688173227c16a4071a4260c02034c05b00d20e941cf838b22b20ef40708399004a0ef4273811b1f6a5d842e8834f03220ba489c80db162d01a602d807100d209141ba802502363ed4910976106720af40c896ab077501a602d84e700d20844332803b005602e41dd81af030657540a981bb01f600fc41040fb82a60d9c19184e5033e24d205cc2bd24420c02038c4e700e2091401f8025023648840429761057a20540c883bb19465aac8d74071a2b215f4307806909da42840704069898e00ec13d825b094611f408d853909c2174202dc0b922c6099a029c01b09660bec19d801d0036086402983a906020a441df802500e242b404782bd0776016c78b837c80b70a2c0344053890a014c27783a90cca0b54236808900b60df40b692ad11a5016e33282d508da13941a9828b090a4564263858302ee12f40d3855321fa4402029c3a90cca00ec273805b06fa0a2c14280b908da0afc5f782e900a606440d593f112260d4a02dc3a90cca0a2c02584e70c1e0a1405c803b057e369ca658bef05ea0bdc029823700b62444b894053850a02e417a82f7232a3ee48be845b040a529c30a9702803b006c0ed801d00a6027651e824880a707242c7805301f6109c6ee4053813a00740e480531bf211b424284e7011219946f9810d0ade178c2a18537017612849b989092676435432888cd0eba1d8c39e85c31bf61e7430e8b12813b00740e4858f013a03ec2138dc71bbe376c6e886c30cca14dc2b785e303c903ee6ee80af8076126c02a94672246151c328853c813b07240298df91b9a11b427380891be615bc9a78dd480a74734100401d8966) (q (ReplayFast.packedGroup 6 0x14400f8d651afa057c08c804b26ca4a3c40f96f91af1007e05e802d098200d49b985d3094250140e0801f0c66057c1819069007a1bec7aa8119001d01460288d2924ee3592028c0bd09425014b8781b512d101260af84e7103e3eeca6b882510aa208c8868fb7005a064c068932b233202a40e8949d2f1a0394024857905e60de44064007800600fc03e80c3058a0c040288267005a131c0af811924ee0d4c12883bb000e0adc0078345067e25f4a2a8a388187030c1ac83008187000c01f815f00fa000c01f80dd0185007e16083a7212e4e34a61817d0712007c06b810305ee1dfc2d38787054a2b6c0dc40dd8752099c15d84892ea203ba061c58f000600fc01680c31046443440f88971f76209c43183bb056e02241d483bf04ce199406e811902aa1aa455493fd0c7e19043a1908881df099c0a6835280cb126c274955b099211ec33385a32dd1014626482fb06765aa424e80512bbe14e41a692d10ef60192061c3bb078a504200bc2c109d2126ca66955b00aa12fc17d833b0252030c00b8015092a03cc077818681e712fc17d833b17a2250c3a9831d061627944f186ab13b503be2c19103097a197c14d837106d6051c0dc9367063a12ba061c49b09d2556ca338109117a4bea01fc00301e6006401f92131dc900fe001808d003600fc07982fb0676006402f82131da9017e01d84e90936109ca33955b117900fe00180f3003203bc1ca803f24260d4201fc0f30032046c02c8125000602340618025007e006c27382bf12920af40cb805f07760ba440a94c323a103ce0cf80f3003234e2079c003011a03e400d40ef80060234077401da6023f2a001c00309660072078c0f307750076273801d0286000c26480f12b1e0b7409a837d023a17ec8f780590032049403e814f0a921d740bb414f8daa0c54314821518ea27fc96d846b14561ac451240f1800612cc00181db039200740a184e70dae1324078866b058a5d1c2a4875d029e05de2fd811d007e14dc0b188c10b4210d445f88c31f76205c05393b12e4d053e5ea80fd0819050e00180190286563c0a784b3045d053e0a1800305ba41840a4958f0166007401f80590032139c29b81770776242c738832f106e3eec7db80a7029e45c20bbc11b007e06320a1c00301df12cc00d4003828600e47e68003075101de3b681690bf600a49388815218a22dc4c585a0800700740cf814300b20064001807701de242c1dd81018bf659b406540ef89ce04742fd84cb194e05240bb81990432040402c83c30a6e03bca6982f1102a206486283df10aa16840748331225d01de00c805902f6242c1dd85fb00ee01f20bdc4e7023a17ec08083528007007426580190006329c0c5817b06f9062e0c5951b25920ce20c5c4cb194e01e40c540038032007402c8125023a07540fe92c906720b0c86d83bb00060ae44fc923d06aa1c8ca26419f803207ba0c6c3452bea03a20c2d181224505fe092813e8287050c00e817f03b605060e485fb023a163c02c8019024a03ec0a0813e82ff00646d74177a51645a20a8d1010bb904060a881008287006400e8059024a072400d85fb023a076c099813f028237e427486bf00fa37ec25f849b0a1e18441574141807e44946ee413f8266284c513850912a904ce35e96c50a0e142c4a94131a82e3d62091c1d50489041627592ca81fb12fc2758c5707d103b60a881932f32598a00ec01d01da521c07c8d0081f702bc21340f9803202f41428033042d03b600e83012bd2076a00ec01d01da03e48168d0081f302f42c78019097e4dcc2e984a101b61c7c29787c91e4614f400d86530a4e149411486d709d6145c055807d0c46063c91e81630bf600d416285490eba1fcc2d08329065a230c17b8133221a0134082802102820a7451d92dd1b2d03b600e801901da049411883af0482046401c85fb0a6e058c07c83bb01e601dc88683a510a6230c33582d10b42472c1aa965f07a60cfa07cc241121622a419140eda576076a00ec1c903aa40b400e40db9172020200ec1c92576091200cc1bd01f606f406d801901da5e8400e40ed8032036c0de801b010b02d48fa401981f2036c00c80ed006e2fe408f80da803303f407c81bd0032036c1688075010a06cc95b83bb29fa0d84628831681fb03e403a80fd01b602141d78367047e0bbc091925b02e62d64191412381b601d411f8231007248141dd82ab068a00e433582d102620a3c545411f8cd60b2c91f40fd837a02cc07dc08d0039036e09181bd01da023405980db016a03ec042803929e2047c2c781c3027e3e64a7e80fd1e6504fe6b38d2b13da35ea09bc17f05b24daa091c0db01da02d47f782a91ff2052401c94f1302206f404680b30cca163c07d80850112070c08f8123026e21fc7988c5521ae43da09bcf551e8607c48c741238246354a08fc0db035203b207ec9ed1d1903ee07680db228a02ec07bd0d70279036e07c80db037a03b404680b3010a03ec07b92b3077653f407082ef06ce0e94332886b11ca1b7c453915300d503de04280e1037a03b404680b30602047c8c7882d208e00fc43583a305560a62070c6bd0d8e01aa042c0e101da03dc268808509d602d407e8669176619ac16888ff239d03fe29b832f25561682042c08529fa0384180408581c203b407b80ff007e06f404680b3010a51dc8f88316810b) (ReplayFast.packedGroup 6 0x8c03480708047126c9b380fb01c5005e0038019024a000c0608049007e00742fd80171a061b0c08c86792fd6254a00bc4eb097e0074001806900fe01c2003c00300320304024803f003a008c0e480d900fa038c01680eb002e126c00340238032049400180c1003a139c04480231a0633fc332811902c614dc49592ce8047007406580231af501260018c99007e12fc00c8051012a13ac02484a103c212f423c800d00ce025e25781070db9019e0018f3e801b003407d4049812a01440e48003193200fc00e80190182353c024906b00ce207cb7c8070812b01440e4803f000602547d7811902be3cc4025928f1e85025602881c90006326401f801d003203046a880491552019c03840518006326401f84bf0b1e0144275806d26e6174c01a84a1027a1944324812d03c202bc29e865d190612f429382110cc6008401e8dcd043214bc27585fb09ce059c015811927264f5c9229275103e209425581991f764f2442a8fdf014e1844ad081d90b420bc45b6833080db00740018d5280a300fc00e800300a2174c2978dcd1e0a3d0a028ccf5113e3542024c01d0006006467a8d55173a2e7c69e812526ca0aec08c815f009225244a18d1d05ce10041fd83f507de05f44ab894b129e25346a7876308220e8201fc01d0006006406380df01ce0c0401a828d00a207241be809702be0464015800300da310c55f80c50dc200fc8c1882d0a5e328c1ef927f012a0ab41a1409780a20724001801901be007407380c706020a341be803509de5ed40368a51059e1e3c145957280db000c08f83bb078a0ac404b405181ce000c00c80c7003a037c180828d006a01b402840e781be0bbc0018019018e1b7c57789950f760396bad82f906da59da06fc0030619037600e8d7481af00745e340d1803a35e2066c03d2ad9032e0b385fb033a1dcc78280cb106221542aa40cb89ce06745388772812f099c03e8901005a47aa028c26703b601f448081671f7a20ea01fc90104ba245200ed4fd003200740018ec880531b0c09f401d80a2032c01494fd012e000c79f8097023a016400c85fb024a03ec09f80031e62009c00e40298196014401f807729fa047402c80030032326479f85fb024a066c09f800300fa3cc4014801c81970144065803f0281032e01f800308390146001801900a253f41ab4051807e014205cc09b0775014602880778b1e075201dc03b00db193c2bb4051a9fa014402c8003003203248fa819480a353f4028805900060e341c88195044e04047934051a9fa0164001801901920e341c88235032a3fbc03b82cd077500feabd8003003253f47644013a43e05aa003c4c109d20fdcad1400380da001c02882fb0676000c05c8013007e0064259805f1ace04ac5548d7a80db000c2c780b900d902a62fd8125023204fa001c0b9002602a4028849b1aea004c05c803f000617ec00c81191aca04949c9865b027d02a6003803b05f60cec05c8013000600fc90f8051224635d46be863d02ce17ec332980327be357469493e701520ba46468d6480a302e402840c38936151c0c240b9800655ec01f40ab823a17ec43640a9897e13a424d805528ce556ca66847f0212148c38f8150800f000c01f957b000d004e02c8013000d01b600380510ce20bec19d8013007e00640338d751aca04ac5548d7880cf12fc213805f093601540828547176e0612028c0070602004e07c84b30752006403394cb0c7a00fc00985fb000619949ef906b06a6209c40f90631f765ebc028829480cf0a140ee959480a3084415f8fa100660c0c14582fb06760a1413394c51f7e0ba49f3826907760a2435e80e680270df4a65863d050a000c01f801909ce12cc00983a904ce19940258aa905aa014403382952e3241ac332828b104e207c8318fbb0cfe5f848a1875d07760f9c1a9406789660ea413382fb0676532c0198285057e369c390828b0c9243741c7860d2d2a0eec0b282bd20d61224413906320b624441ed81bf2a9a1fea028c4b30d7a1b6c30684b307520bec19d828b20d6209c40f90631f764d4410480a6800f01440038003007e019c0368d750bf6059c25f82fb067601f45e38d7d005a19ac36b97470a9203f43ae91d91af101b6001803f00da17ec0b384bf26e6174c297871f00fa3c149d3802d268620947ef85a10b361d742b684bd09d63e6436b854880db000c00c807d017a0bec19d84bf26e6174c56a871f19aa3e4c7b393a7058a03f40558f8d2ad23d442a182b71301019e003805100ce000c3328051000e00fc03e8d7526ca078c9ef881f1afe34a41b784bf0db235e427585890c22143c24d94931ac9019e338813c80a3001c1be8003007e01f40169343103e3eec2738fb71ea60d4c02883a9005a0df49a1882510aa208c88685fb02ce023405c81190a6e16240e992b500cd0146001803f005a4d0c40f8fbb09ce3edc7a98353104a3f7c42a8823221a059c332836f05aa007e2c485fb0232032c25481d307760334b4740179ace17cc6bd804b02be4a3a003c0070982005c33582c50dae0fe42a48789003e5864b748bc70b06037a00fc007002e0fe4ac4806d000600fc27383fd1aca35fc6bc8d5d009606741b99258802f139c00c8003007e001c03e801f0982023458c8bc5178235f49b282bb093604940af8119001e012400b8d5d1a5205f44ec401f805a)))) (q (q (ReplayFast.packedGroup 6 0x40d241078002393a081c0011c4504060008d0a81fb000470040fb8002383207cc0011c1503de0008e2481e7000468640f180023422077c001180d03b60008e1481d700046c740e780023902072c0011c89038e0008e1681c3000471d40df8002387a06ec0011c69036e0008e1881b3000472840d78002345a068c0011cd103360008e288197000473540c9800230aa063c00117fd03160008c248187000460040b98002302a057c001184d02b60008c02814f000461440a3800230ca050c2b10bde0c6204fc79f09c617d4bc1404ba68a209442a804a813b00040bc40958a2e02f404a858f00e6271204ac4af013101ce04480910d7a130404a851712e2024c2578099013601ccab485d28137000471040998002398a039c6bd098225c404b854300e5025e0008e4c80e717bc50f80e500e62ba417f8a9c812b000436386171cd1024e30c80bb0a2d02460008e3c8113000472e407580ea12f203fc2071fe6081203dc079016501d656d85d50b0e53fa038c03928cd01b607e937280d7130c369866b059e551a030c173275a231202fc1752d564f9c1d382c728f6096403084bb220205141a58b08802f13a424d955b117a005c02f84af28fa3c349504069898216ba033c665057a3f4a02bd3570ff9014e0008e6680a305c45f4404b8bf63f02024c6c3060e555c8a4403f90d61db421c803d11d609ac86683e321a500f6361886b08724e7201dcf1f14a900de369861d26d100ce2628a40805b14dc125832e804702fc4d0401f82da14dcbed917a803b0cf48b3401b835a01d200cd5a11fce51f200bc4c1038d004e2608402801b182c2be87e52a09001ea4380da80071db43b181308003000c00080070166023400d8013147a007a001c01900060074000800701660234006801726e618f401192091de1008e00c800300023b22003c0010032004c003802305a23ec40f74029806e496c171948f201e0844085811e8047004c011800705923ec400f4023800e004c00f858f0101007e00c800103dd004e00c8001003a34e2006c01f1a5d001e0018001003600ec00c8007000239c40098003002e006c0068dae800f000400d8019003a004c00f80330006005c108858f26e6174c32886490f9214f43808527004200f40278023000e0e9c1c393e717a65b42003c0071b49008e0008019076a001c6d7401f99e22e4c5ca81d71a75004e00c80030002368c00d801d1a5e005c01584a10025005e1d5835707620edc0eb8394801b15d41778a0d02b6024c9fb881f1f76014c4808c7118e63bb476b84bf020a030c02a40078b1e139c0448a0d1faa20b44198ca3208e41e447b8093012205c47698005021a19948bc4001800e003400f95af000e007400080791ae9000600c8125000e163c2fd81190046000406884eb002e04cc7ed40178072072c06b92f12105000629b81630232211c0008016804700e4c0a819b28ce192c014401f801a001c00f802280531c0429e4023800e008c03c80dc80470034011801d1afa17ec08c8019024a00a40064023800e01b400fc079016203da006c007007202340018019001a037c8fd803f1696027c1be81190bf622a4133890100fa0d4c416918b07be03c2006c00d000e132c06f8023013a007c03c837c803f139c2fd8537003e00b402597ed07520d4c03d91a5077500b6273839f0cca026c07683bb234a0c7a00fc16309ce099c02589012fda0ea403e882d10620d4c01790c507be215400f4023800e023400e8003074a06cc05c8122801b001c046802d001a00fc5a58119000e000c04f837d0bf6058c29b802300964a3416a403f80ee2272016c0070072000c00c80df05de038436f806b0f661104303862729f62c9c056879d1fe2547c1e4402384c209dc024827e801b001c00e800300320324092811906ce3fe42f7819d12a6015c4a24007807e001c00684eb005a008c003803f001a13ac0168007007e0064001800d024a0304275811902be250cac497b50b120622016c4a103c25ed2006c007007e006400681c90b1e008c2e98a3d0a5e01f46f98ceb005901260b1802d805e005a011c01d1a01003601f8007001a174c51e8faf0a5e008c024890100fa20b401682ad2a750126015815f002e3db2011c03f001a174c29780030056057c7a1801782325722006c019000600fc00380c1001a005c06880d70bde06743b980cb105a20c406e8ca310aa467c929807d0c9e2ff48ac8a731876028a00bc01d000635445548d4a801b12fc274849b00aa556cad18511089e1b4c31180650c96191434490dd2dd1001e01f8049000e4dcc2e9803509421c7c297801709d6078400681c90b1e3c8c3e4853d0e02148c29395b300a237e40e485fb05de139c33286c3013603b4033804b299e37546cf879d04220b1c1c383a727ce008c2ef40679ba236641d393e704220b1c1c396d10047098c5e9400d802e00fc00393730c7a1284024800300324824011800d00a23e4c672809680a312840f084eb006a12fc88181c0801b003458c4023a6e6174c38f80350b1e14f4293813d04224e4c0668020802f00fc00393730c7a01247d78017039248240118901106221540508f9880473dbc0ce877302be026200bc007007e4dcc31e8049002e37cc3b9883110aa058cb214017819648247cc4007809200fc00e80030032030400380170392) (q (ReplayFast.packedGroup 6 0xad43619167104e41e433290630d0223dc01290890ed200fc024c8dd123e0122031c03301d6021c00c80d722ce207c022857127fa0ad4361882720f2022c33290630d0223dc01290890ed2018c209841703d61ad2045c2eb04de0c12031c0190d86035c01980eb004a0ad43329089008a023c00e82fb1f66459c413881f1f6e018483186811046205c47b9079100e018c448888d11c2247c02482fd0116002406a805d0702216a045c019003a00cc07580d7056a1b0c01286652112459c413907911ee418c3408063111a247c44888e100920bf47d9881f08de021c17d8fb700c2208c40b88090116512a02fc00d018a048c02f80f880c7006433286c3006603ac06b8fb322ce0ad44118817004a42243b18445070209d4031408f803a006433286c3006603ac06b8fb322ce0ad441390630d02208c40b88f720f2009484487631246237c4478049088a0bf4045c38100c50116019801d05f603ac06b8019056a19943618fb322ce209c40f8fb700c2418c340802521121d7c3b48044810b0bf403a407b9eaa00340714075887e2164035c1132a0d0126361866500920c1c18284df254d018607583332bfe04ac05680b9026a003416383a7018225fa022c811007f235c321403d81ce243c06c401980320076019803c8033014c01980eb01ae006404b8099001a4a8c04d4019813a13a400c801d084e00cc07580d700320274274801d01c2485403e401d813a00cc07580d7001a030404d8091003a02ac22080d08033027427484c3006603ac06b82fb0dae0cec00f849b00aa568caad80bf013218442e685470136034400c80ab087a285c072877d25a25d2a01ec89f01d500ce019802f8052014a011c2b51f91007e274849b26d10076261806a802f12fcb1a400d813a473406b809d003a03ac05a8ff90292604425f80610052003402980fb01ca1db400b401d803a02748e680d7241a003200ec09d239a007406b803d0046003430984eb012e3c3c24d828f21ee01f4a30936924a60ab400c80d10d7a209c2fc90791542542c3e6801e803b00740b6800c803b00740178025011e1d04411401d805e0034332801d007a1b0c7d996e101c90076012800d0046007434980fc803b03ec00e800c807b008c048402f813a473408f8665013a473401181010d860ad4006816d007a23d2011c09d008a008c04e80bf2c2e0bec275800d007e03ac26281a100c2037c2c78031005e032c7ab876700f500fe011809d017e585c00684bf13421af40298025261a0392011c09d2c2e014c04e8613017e12fc011813701d6003422a811101f6056c04280d0805b021c45f88c9007e4324ae540178aea00b2006c09d001a1854044801701d6133c2be81810b6a13acab184bd049e1f7c33680750ba9005e00b8089001a027426080230121005e00b809d008b473406b401781160224006809d0982263411c80a7008a005c04b408b813a02240068783099a460ca3086d308ea5512011c6d9004501d62be84eb21422a6c2918a56801b0274309808909820414006835b06ca1bbc12780a30e721eac4d087c703ce5412006c613098213ac2be8075020a4284ac48bd10306005c0458551001a0db43d5408b9102088a042c76300f717e407f402f80523d5c0b7810c804f09c408b8027055a057c41d88271046218c40b910d00ba00bc005852f045a18f4a3e407988da1374967406f8f061b4c30c84c90242145425b89c108ea01ba038c619207901ae36990ce80af060c26086190dba543c3c6930b08b216040358057040501ae0c187f5040e3fa4a9a9400807f4ff4066403d8c7a4dcc06b4029813a563c168814101ae00a404882d1013a02140a0809d011a051c03e809b0a6e01c409f86c701ca01ac06840398b1e023403d4033813a00c60188079043200e4019858f0ce20732017c02f04e2045c97990e2807340b40484031807201e401e8031007d01c60de80a880631b0c01c81bd00f200c4054403f8b1e06f404880b7267228c201ec03d007e40b407b403fa90e024201ec03900f200c401e80f301e20acc0b4803e807b039403c803902d20acc01f90f7007900e6038803929e2026a038c07900e2037c2c7813b016a022cc0880b523223c9a09dc0ed016e28c2045c0790eda13140188665016a3fbc154808b0d061a1435e863d1342035ca2680990a5e178c0ac408b80f205743b680390aea022c47288eb27fa3f7c2cf852f28ce464406e40dfa05a03f2038c0fb013602d403c81570aea022c038981101c901c603c886b0276239429793fd00e2025a03cc08d028d00c695d8091013a475403c8143013a12847d4863d28ae14bca2c814902820aa426280b1011a3f244758fdf0062037c07140818d7e034203cc079013a163c33880808287520404e40df81661db42d091a70bc250cc06f4031813a00c43388865010101e603c8088806702340a190f70065050e25080d68067050c07586c3013a01f40a3814501ca00cca4080a90135051e075807b0111051601c84cb080d050e075809d05923fbc0a086c3016a035c04d814b023a02242fd817e82833ec404e413f868a058401782ab04e2045c09f80e9045620f4005881900b904fe08b886110c620f440d848c800300048bf413580022fda098c001181d04ae0008c1e82470004610411f80023462086c0011cbd042e0008c228213) (ReplayFast.packedGroup 6 0x3e000809b013a12842e98039001e16a404a815f013a02642e280fb02fa03940508091007e1b5c020400f82be0274250858f14ca003c05e8960801f02740398a670a1a2582000c00f0002025c04e8039084e01f2007c58f037a02cc0008017013a18642608219012e006c274849b01ae143c009940f225a005424a811b0c5e003c34796b701c9004e00b8001012e086401c80190122006c06b858f037a02cc08d801b01ae09c404e84c109360864007809d0c32130424d84e90a1e0a3c02a86dd01ca4034009818302a6275a00cc09d093613a400b801b01ae00e401b809101320a3c02a80d121ee2284806811b0f3e27da000c039013a000425080450131000601c8099008a150c2c781bd0166121400b809d0c3200e426085d326e602ec0499569189a0064029806f147a1a4403880d100020f5200cc09d26e618f400b858f00e6024c3388665009202ec02b40178032014c01e809d004a128402386bd26e618f47fd80eb0072199400b804993ce039200bc09d094202fc30c8c4d2dae54a42e9956903060f2c00b403d813a54a404b402580323fec075809d2a5202fc30c80390092041c012804b007a03640c184550406502c4e8404b817e118436c8050804b027405f80390096118489984b70049012e7fd80eb013a54a405f8619007a060c22a909b2dba0e6a024c09d017e186401c84c100961b6402495a12d7a3fa47f8934b2041012606b809d009602fc01c86d90092186402e89b1136a1efc3e589b9205626da02ec0d7013a02fc01c801900961b640248619098213fc3a989d108aa1144189831b00be017425d921b0545017e04e95290c3222042a6801680bb0274a94803900961b6430c80692ad2005a025c09d01ae02fc30c803926fa12dc0258461004a01468f4880106da0d742198ade804b027430c80510f02009431b807e80a3027430c84c12c2601a4a9a90211429012e01c809d09820124353895d2056228c123404980724e447cd4019813a02fc30c803909821b5c7ec806f008e12e400c91b9205625740684045a722035a020c15f013a1304029809901a217d404f879f121e03ec072817d2d8240ac5364039813a13ac305857d2142002c25084af049e0f5a019c09121720342012c7110e79007600e80d70016007e04b80992d42026a00ec6d705f6002c274849b0676007caad812900ca020c32586450f6257e432f805521ba0fc41af836b23c248c4345868d2e8a0c94233817d0136034407d809f0131006625b806908ea270200bc09916d20342005c09d00120224005800d01ae00e4060801726cd002e00480190016022200cc0090062022406b800d01360bec08e8017095e049402e86070265005e075800d0136126c44280968017562402940098192002c00e8099001a026c04e80d7006603ac00e80090032026402e80d10c22005c24d92a3012d006600e80990032035c01980eb004a01149a18167104e20948318fdf2f5e4b9c297863d013a5da403e400b803200cc07581e3003a006406b803301d600940249343104e418c057800b00ce18fc0578049004a4d0c4128fdf1046205c0b385fb009643a488780ab00a25ea420a826d04e601042b9812e8017035c01980eb003a00240248019001602aa021c4bf0a1d002e075802500924d0c4118817001609b402194b6801703ac024816700161054025405d81a200fe36c8090801700949a1882510aa208c40b882710c6059c15d803f0016017413984431122223c42d85fb03a603d402f875f0ae6474a02fc0872686207c8f381670576017c29a945a80bf0aec04384ab0ae22014105821f11961da489b404981320116006809a8017002c022827306f208aa022c997088500fe1c081131435002600e80190cca00cc07580d7004a459c15a86c31f66422441388230ed21d7c3b1906320f2218c40b910d0d02022c004907f2a1609c431f830505da032401f822b0016017408e9167104e41e4361950b04e2208c40b802500ba0e0415a830505da1994431907f011642243b18fb3088a224408a885a807f009401f816700ea232c29980d321c500fe1bc84451122223401f810b001a031a01fc85b2896043a004c0190d8600cc07582b50cca035c8b3882720c61a0440f8fb711ee41e401290890ec63ecc17d801d00c2011400484710c5a18ac03e8211007e01ec163804905d24f9c14f839d00be15d40ad916e80bf017c73840498d861994a90830700921ad44469376807f03ac06b9167104e0ad436190790116199441188f7004a42243b1875f1f660bec043858f037a059c060803f05d2548418386b5086e1e84492885b0082202407a804a807f00fc072404581d60bec2c787270e5204c408580ef0d6a003417480c1018e059c01fd3e7058e5de2004c033003a0bec07580d700320ad433286c31f66459c413881f1f6e018483c90630d0200948448769010e0114237800906120c1c13a82ed01a6018c402944b007d018e06b803301d600643618025056a19948449167104e418c340907901161da410688db0c85002601980eb0032035c8b3881f0cca01142b8801d05f60ad43618fb3104e3edc03090790116208c40b80252112018c0b38437087e023c17e8085100e01ac42d884b014600240538883088e04e408440a782ce012a051c57108de0094043805d100a073c28d945a811f))) (q (ReplayFast.packedGroup 4 0x208c88685d30a5e17ec08c813d2786168407481d904321c62008c09d000a1844275873b01d6174c9b9863d0a5e003c35e803f056a23d42568a808013040c01180ec800f02740a481670011000e04e8003017a1b72001c005001a0274250800126e6026c09e800304662e1a001c119013a128400281e1097e13ac00685d3006a003c0009373025a144425e86630e3e14f4293902f027a1f24029863d0d7a16ec010804d009e004400980eb0282001ca7682a92a56000c01d4013849e1af4006808d11ea063c0c482a92a4e0ddc0d8921880230014006809d28b203ac47a82a9050e049c4ef40058002022404c8005113e00bc075400f813a05240b68009a8b203aa002c09d006203ac0b6809d006203ac043866509c615bc00485d300024dcc38f853d0e0218f42978faf234e4b3c03c88c7118600140089063221a00b4254802301b6016c06e400180ee004c04e8039001e3ebc06b8001002a3c3c00e807d004e024200ac053013a130401c800f00263ebc06b811d0002049400a849b09d204a400b809901a20204020879f0a1a103a00bc09d09d2026406887530149005604e8faf011a13a424d84c101821092009c0010135003e00780d7000200e42c7801f028d003e04b8039013a174cab4858f028e137c00080390132150c00785ef0135) (q (ReplayFast.packedGroup 3 0x222001c005001a026c00480d7013a001c00284eb0006002a003c09d0012035c2e98001000a000c9b9871f0a7a148c25084eb008618440f084bf016203ac05e80070bc214bc9c988251fbe16843ae8855104644349e18575005616ec08c84a9097a49140ec81d3019e0d04386843506f20f3c78f8191082a177c084884b10ea0d1c10c844925b61012005c4bf2acd002600280590015000e002800b049e0014006809d00060024061866b00d90026001809d0dae1b4c003802901d64e4c41288550065000e04e8003000a184436c87b309d60034000800f26e61cec31e80eb2726209c831800900224e4c4128fdf10aa) (ReplayFast.packedGroup 0 0x30002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37177 : (runProg 6 (evenMask 217) (s37177,get4 s37177 0) p37177).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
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
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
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
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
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
  have Z5879 := (m.poolC false [5] [24, 58] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [58] 0 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 51] [58] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 29] [24] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [58] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [58] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [58] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 29] [58] 0 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 46] [24] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6151 := (m.poolC false [6, 46] [58] 0 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 51] [58] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6673 := (m.poolC false [46, 51] [24] 0 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6675 := (m.poolC false [46, 51] [58] 0 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h8 h10 h36 h38 h44 h52 h55 h71 h74 h85 h98 h108 h116 h119
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s37177 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3315,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z826,Z4979,Z826,Z826⟩,⟨Z1546,(R Z6112 u71 71),Z1546,Z1546⟩,⟨Z2451,(R Z7056 u71 71),Z2451,Z2451⟩⟩,⟨⟨Z191,Z3589,Z191,Z191⟩,⟨Z1021,(R Z5276 u36 36),Z1021,Z1021⟩,⟨(R u98 (R Z1762 u97 97) 98),Z6377,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨(R Z2776 u38 38),Z7332,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u91 Z550 91),Z3840,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1212,(R Z5616 u36 36),Z1212,Z1212⟩,⟨Z2045,(R (R Z6727 u52 52) u116 116),Z2045,Z2045⟩,⟨(R u121 Z2944 121),Z7509,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z712,(R Z4805 u8 8),Z712,Z712⟩,⟨(R u27 Z1400 27),Z5852,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u101 Z2310 101),Z6882,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3196,(R (R Z7808 u52 52) u116 116),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3373,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z888,Z5032,Z888,Z888⟩,⟨(R u91 Z1580 91),(R Z6150 u71 71),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2483 u108 108),(R (R (R Z7078 u52 52) u71 71) u116 116),(R Z2483 u108 108),(R Z2483 u108 108)⟩⟩,⟨⟨Z320,Z3661,Z320,Z320⟩,⟨(R u85 (R Z1091 u69 69) 85),Z5400,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u98 Z1857 98),Z6510,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨Z2804,Z7371,Z2804,Z2804⟩⟩,⟨⟨Z608,Z3881,Z608,Z608⟩,⟨Z1247,Z5728,Z1247,Z1247⟩,⟨Z2086,Z6770,Z2086,Z2086⟩,⟨(R u121 Z2981 121),(R (R Z7561 u52 52) u116 116),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z747,(R Z4838 u8 8),Z747,Z747⟩,⟨Z1470,Z5985,Z1470,Z1470⟩,⟨(R Z2355 u38 38),Z6929,(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3234⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3441,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z927,Z5104,Z927,Z927⟩,⟨Z1626,Z6257,Z1626,Z1626⟩,⟨Z2559,(R Z7119 u71 71),Z2559,Z2559⟩⟩,⟨⟨(R Z400 u71 71),Z3743,(R Z400 u71 71),(R Z400 u71 71)⟩,⟨(R u85 Z1123 85),(R Z5466 u36 36),(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u101 Z1933 101),(R (R Z6613 u52 52) u116 116),(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨(R u55 Z2862 55),Z7425,(R u55 Z2862 55),(R u55 Z2862 55)⟩⟩,⟨⟨(R Z666 u69 69),Z4659,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1307,(R Z5765 u36 36),Z1307,Z1307⟩,⟨(R u44 Z2172 44),Z6798,(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨(R u57 Z3106 57),Z7675,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z780,(R Z4886 u8 8),Z780,Z780⟩,⟨Z1506,(R (R Z6013 u52 52) u116 116),Z1506,Z1506⟩,⟨Z2401,(R (R Z6955 u52 52) u116 116),Z2401,Z2401⟩,Z3271⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3493,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u91 Z977 91),Z5161,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1652,Z6318,Z1652,Z1652⟩,⟨(R (R Z2645 u116 116) u119 119),(R Z7162 u71 71),(R (R Z2645 u116 116) u119 119),(R (R Z2645 u116 116) u119 119)⟩⟩,⟨⟨(R u10 Z472 10),Z3787,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨Z1139,Z5521,Z1139,Z1139⟩,⟨(R u37 Z1971 37),Z6678,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R (R Z2910 u116 116) u119 119),Z7467,(R (R Z2910 u116 116) u119 119),(R (R Z2910 u116 116) u119 119)⟩⟩,⟨⟨(R u10 Z683 10),(R Z4760 u8 8),(R u10 Z683 10),(R u10 Z683 10)⟩,⟨(R u91 Z1381 91),Z5799,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u44 Z2235 44),Z6850,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨Z3167,Z7773,Z3167,Z3167⟩⟩,⟨⟨Z808,Z4914,Z808,Z808⟩,⟨Z1525,Z6068,Z1525,Z1525⟩,⟨Z2435,Z7008,Z2435,Z2435⟩,Z3293⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3321,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z830,Z4991,Z830,Z830⟩,⟨Z1550,(R Z6116 u71 71),Z1550,Z1550⟩,⟨Z2455,(R Z7062 u71 71),Z2455,Z2455⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3603,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1032,Z5297,Z1032,Z1032⟩,⟨(R Z1787 u36 36),(R (R Z6386 u52 52) u116 116),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2780,Z7338,Z2780,Z2780⟩⟩,⟨⟨(R u91 Z558 91),Z3859,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1227 u8 8),Z5636,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2055,(R Z6734 u71 71),Z2055,Z2055⟩,⟨(R u57 Z2950 57),Z7531,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z719 u74 74),(R Z4811 u8 8),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u91 Z1421 91),Z5872,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u101 Z2317 101),(R Z6892 u71 71),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3201,(R (R Z7814 u52 52) u116 116),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3380,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z901,Z5039,Z901,Z901⟩,⟨(R u91 Z1590 91),(R (R (R Z6154 u52 52) u71 71) u116 116),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2487 u108 108),(R Z7086 u71 71),(R Z2487 u108 108),(R Z2487 u108 108)⟩⟩,⟨⟨(R Z324 u8 8),Z3670,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1095,Z5431,Z1095,Z1095⟩,⟨(R u37 Z1881 37),Z6569,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u55 Z2813 55),Z7385,(R u55 Z2813 55),(R u55 Z2813 55)⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z3886,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨Z1251,Z5735,Z1251,Z1251⟩,⟨(R u121 Z2102 121),(R (R Z6775 u52 52) u116 116),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7640,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z753,(R Z4856 u8 8),Z753,Z753⟩,⟨(R u85 Z1482 85),Z5995,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2368,Z6938,Z2368,Z2368⟩,(R Z3258 u119 119)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3449,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z932,Z5120,Z932,Z932⟩,⟨Z1631,Z6263,Z1631,Z1631⟩,⟨(R u98 Z2577 98),(R Z7139 u71 71),(R u98 Z2577 98),(R u98 Z2577 98)⟩⟩,⟨⟨(R Z404 u71 71),Z3749,(R Z404 u71 71),(R Z404 u71 71)⟩,⟨(R u85 Z1127 85),Z5477,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u101 (R u98 Z1937 98) 101),Z6618,(R u101 (R u98 Z1937 98) 101),(R u101 (R u98 Z1937 98) 101)⟩,⟨(R u55 Z2869 55),(R (R Z7430 u52 52) u116 116),(R u55 Z2869 55),(R u55 Z2869 55)⟩⟩,⟨⟨Z671,(R Z4736 u8 8),Z671,Z671⟩,⟨Z1344,(R Z5772 u36 36),Z1344,Z1344⟩,⟨Z2209,Z6803,Z2209,Z2209⟩,⟨(R u121 Z3132 121),(R (R Z7684 u52 52) u116 116),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z787,(R Z4898 u8 8),Z787,Z787⟩,⟨Z1510,Z6018,Z1510,Z1510⟩,⟨Z2409,Z6974,Z2409,Z2409⟩,Z3275⟩⟩,⟨⟨⟨Z176,Z3545,Z176,Z176⟩,⟨Z985,Z5174,Z985,Z985⟩,⟨Z1656,(R (R Z6333 u52 52) u116 116),Z1656,Z1656⟩,⟨(R u101 Z2734 101),(R (R (R Z7169 u52 52) u71 71) u116 116),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u10 Z482 10),Z3813,(R u10 Z482 10),(R u10 Z482 10)⟩,⟨Z1148,Z5559,Z1148,Z1148⟩,⟨(R u101 Z1985 101),(R (R Z6698 u52 52) u116 116),(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R u121 Z2931 121),Z7478,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z687,(R (R Z4774 u8 8) u36 36),Z687,Z687⟩,⟨(R u91 Z1385 91),Z5822,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u44 (R Z2245 u36 36) 44),Z6855,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨Z3175,Z7784,Z3175,Z3175⟩⟩,⟨⟨Z813,Z4924,Z813,Z813⟩,⟨Z1531,Z6082,Z1531,Z1531⟩,⟨Z2439,Z7013,Z2439,Z2439⟩,Z3300⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3341,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z5014 u36 36),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u27 Z1554 27),(R Z6128 u71 71),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2469,(R Z7067 u71 71),Z2469,Z2469⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3616,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R Z1039 u116 116),Z5345,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R Z1812 u97 97),Z6398,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨Z2792,Z7347,Z2792,Z2792⟩⟩,⟨⟨(R u44 (R u10 Z569 10) 44),Z3864,(R u44 (R u10 Z569 10) 44),(R u44 (R u10 Z569 10) 44)⟩,⟨Z1235,Z5661,Z1235,Z1235⟩,⟨Z2059,(R Z6740 u71 71),Z2059,Z2059⟩,⟨(R u121 Z2973 121),Z7540,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z724,(R Z4818 u8 8),Z724,Z724⟩,⟨(R u91 Z1425 91),Z5966,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2339,(R Z6898 u71 71),Z2339,Z2339⟩,⟨Z3205,Z7836,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3386,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z909,Z5060,Z909,Z909⟩,⟨(R u91 Z1597 91),(R Z6160 u71 71),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u121 Z2519 121),(R (R (R Z7091 u52 52) u71 71) u116 116),(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩,⟨⟨Z392,Z3692,Z392,Z392⟩,⟨Z1109,Z5440,Z1109,Z1109⟩,⟨(R u101 Z1889 101),Z6582,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u55 Z2824 55),(R (R Z7392 u52 52) u116 116),(R u55 Z2824 55),(R u55 Z2824 55)⟩⟩,⟨⟨Z619,(R Z4033 u8 8),Z619,Z619⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5748,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u44 Z2118 44),Z6782,(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7656 u52 52) u116 116),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z766,(R (R Z4861 u8 8) u36 36),Z766,Z766⟩,⟨(R u85 Z1493 85),Z6005,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2377,Z6943,Z2377,Z2377⟩,(R Z3263 u119 119)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3470,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u27 Z941 27),Z5141,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1640,Z6282,Z1640,Z1640⟩,⟨(R u98 Z2587 98),(R Z7144 u71 71),(R u98 Z2587 98),(R u98 Z2587 98)⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z3756,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R u85 Z1131 85),Z5491,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u101 Z1941 101),Z6654,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2879,(R (R Z7440 u52 52) u116 116),Z2879,Z2879⟩⟩,⟨⟨Z675,(R (R Z4741 u8 8) u36 36),Z675,Z675⟩,⟨(R Z1356 u74 74),(R Z5784 u36 36),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R Z2220 u108 108),Z6824,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z3142 121),(R (R Z7719 u52 52) u116 116),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R Z798 u8 8),(R Z4902 u8 8),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1514,Z6042,Z1514,Z1514⟩,⟨Z2416,Z6983,Z2416,Z2416⟩,Z3279⟩⟩,⟨⟨⟨Z182,Z3563,Z182,Z182⟩,⟨Z1001,Z5189,Z1001,Z1001⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6338,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2753,(R (R Z7303 u52 52) u116 116),Z2753,Z2753⟩⟩,⟨⟨(R u27 Z515 27),Z3818,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u55 Z1167 55),Z5591,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨Z2011,Z6716,Z2011,Z2011⟩,⟨(R u121 Z2936 121),(R (R Z7483 u52 52) u116 116),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z691,(R Z4783 u8 8),Z691,Z691⟩,⟨(R u91 Z1390 91),Z5833,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u37 Z2281 37),Z6860,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z3181,Z7790,Z3181,Z3181⟩⟩,⟨⟨Z817,Z4937,Z817,Z817⟩,⟨Z1536,(R (R Z6088 u52 52) u116 116),Z1536,Z1536⟩,⟨Z2443,Z7024,Z2443,Z2443⟩,Z3305⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3355,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z883,Z5021,Z883,Z883⟩,⟨(R u27 Z1565 27),(R Z6138 u71 71),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2476,(R Z7073 u71 71),Z2476,Z2476⟩⟩,⟨⟨(R Z295 u69 69),Z3644,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u85 Z1072 85),(R Z5375 u36 36),(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R Z1817 u97 97),(R (R Z6478 u52 52) u116 116),(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2800,Z7365,Z2800,Z2800⟩⟩,⟨⟨(R u44 (R u10 Z578 10) 44),Z3874,(R u44 (R u10 Z578 10) 44),(R u44 (R u10 Z578 10) 44)⟩,⟨Z1241,Z5703,Z1241,Z1241⟩,⟨Z2063,(R Z6745 u71 71),Z2063,Z2063⟩,⟨(R u121 Z2977 121),Z7554,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z729,(R Z4827 u8 8),Z729,Z729⟩,⟨(R u91 Z1429 91),Z5974,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2350 u38 38),Z6923,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3209,(R (R Z7843 u52 52) u116 116),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3413,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z920,Z5089,Z920,Z920⟩,⟨Z1620,Z6240,Z1620,Z1620⟩,⟨(R u121 Z2532 121),(R Z7112 u71 71),(R u121 Z2532 121),(R u121 Z2532 121)⟩⟩,⟨⟨Z396,Z3727,Z396,Z396⟩,⟨Z1113,Z5452,Z1113,Z1113⟩,⟨(R u101 Z1896 101),Z6600,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u55 Z2830 55),Z7405,(R u55 Z2830 55),(R u55 Z2830 55)⟩⟩,⟨⟨Z643,Z4297,Z643,Z643⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5752,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u98 Z2148 98),(R (R Z6789 u52 52) u116 116),(R u98 Z2148 98),(R u98 Z2148 98)⟩,⟨(R Z3100 u116 116),(R (R Z7663 u52 52) u116 116),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R Z775 u71 71),(R (R Z4867 u8 8) u36 36),(R Z775 u71 71),(R Z775 u71 71)⟩,⟨Z1502,Z6009,Z1502,Z1502⟩,⟨Z2381,Z6950,Z2381,Z2381⟩,Z3267⟩⟩,⟨⟨⟨Z141,Z3479,Z141,Z141⟩,⟨(R u91 Z967 91),(R Z5150 u36 36),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1648,Z6306,Z1648,Z1648⟩,⟨(R Z2618 u52 52),(R Z7151 u71 71),(R Z2618 u52 52),(R Z2618 u52 52)⟩⟩,⟨⟨(R u65 Z447 65),Z3776,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1135,Z5504,Z1135,Z1135⟩,⟨(R u55 (R u37 Z1961 37) 55),(R (R Z6673 u52 52) u116 116),(R u55 (R u37 Z1961 37) 55),(R u55 (R u37 Z1961 37) 55)⟩,⟨Z2905,Z7462,Z2905,Z2905⟩⟩,⟨⟨Z679,(R Z4750 u8 8),Z679,Z679⟩,⟨(R u27 Z1377 27),Z5789,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u44 Z2227 44),Z6833,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z3150 121),(R (R Z7729 u52 52) u116 116),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R Z803 u8 8),Z4906,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1518,Z6058,Z1518,Z1518⟩,⟨Z2431,Z7003,Z2431,Z2431⟩,Z3283⟩⟩,⟨⟨⟨Z187,Z3572,Z187,Z187⟩,⟨(R Z1013 u52 52),Z5209,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u98 Z1758 98),Z6358,(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨Z2762,Z7311,Z2762,Z2762⟩⟩,⟨⟨(R u91 Z541 91),Z3830,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R (R Z1199 u71 71) u119 119),Z5601,(R (R Z1199 u71 71) u119 119),(R (R Z1199 u71 71) u119 119)⟩,⟨(R (R Z2035 u8 8) u38 38),Z6722,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R u121 Z2940 121),Z7504,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z705,(R Z4795 u8 8),Z705,Z705⟩,⟨(R u27 Z1395 27),Z5848,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u37 Z2296 37),(R (R Z6874 u52 52) u116 116),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨Z3187,Z7803,Z3187,Z3187⟩⟩,⟨⟨Z821,Z4953,Z821,Z821⟩,⟨Z1542,(R Z6106 u71 71),Z1542,Z1542⟩,⟨(R u44 Z2447 44),(R (R Z7031 u52 52) u116 116),(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3311⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3316,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z827,Z4980,Z827,Z827⟩,⟨Z1547,(R Z6113 u71 71),Z1547,Z1547⟩,⟨(R u44 Z2452 44),(R Z7057 u71 71),(R u44 Z2452 44),(R u44 Z2452 44)⟩⟩,⟨⟨Z192,Z3591,Z192,Z192⟩,⟨Z1026,Z5285,Z1026,Z1026⟩,⟨(R u98 (R Z1763 u97 97) 98),Z6378,(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,⟨(R Z2777 u38 38),Z7334,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u91 Z554 91),Z3841,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1219,Z5625,Z1219,Z1219⟩,⟨Z2046,Z6728,Z2046,Z2046⟩,⟨(R u121 Z2945 121),Z7513,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z713,(R Z4806 u8 8),Z713,Z713⟩,⟨(R u27 Z1401 27),Z5869,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2311 101),(R Z6886 u71 71),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3198,Z7809,Z3198,Z3198⟩⟩⟩,⟨⟨⟨Z35,Z3375,Z35,Z35⟩,⟨Z894,Z5033,Z894,Z894⟩,⟨(R u91 Z1584 91),(R Z6151 u71 71),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2484 u108 108),(R Z7079 u71 71),(R Z2484 u108 108),(R Z2484 u108 108)⟩⟩,⟨⟨(R Z321 u8 8),Z3663,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z5402,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R (R Z1869 u108 108) u116 116),Z6512,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨Z2805,(R (R Z7373 u52 52) u116 116),Z2805,Z2805⟩⟩,⟨⟨(R Z612 u74 74),Z3882,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨Z1248,Z5731,Z1248,Z1248⟩,⟨(R u121 Z2093 121),Z6771,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2982 121),(R (R Z7563 u52 52) u116 116),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z749,(R Z4845 u8 8),Z749,Z749⟩,⟨(R u85 Z1475 85),Z5986,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2356,Z6934,Z2356,Z2356⟩,Z3240⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3443,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z929,Z5115,Z929,Z929⟩,⟨Z1628,Z6258,Z1628,Z1628⟩,⟨(R (R Z2565 u34 34) u52 52),(R Z7122 u71 71),(R (R Z2565 u34 34) u52 52),(R (R Z2565 u34 34) u52 52)⟩⟩,⟨⟨(R Z401 u71 71),Z3745,(R Z401 u71 71),(R Z401 u71 71)⟩,⟨(R u85 Z1124 85),(R Z5469 u36 36),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u101 Z1934 101),(R (R Z6614 u52 52) u116 116),(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R u55 Z2863 55),Z7426,(R u55 Z2863 55),(R u55 Z2863 55)⟩⟩,⟨⟨(R Z668 u69 69),(R Z4733 u8 8),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u10 Z1321 10),(R Z5767 u36 36),(R u10 Z1321 10),(R u10 Z1321 10)⟩,⟨(R u44 Z2175 44),Z6800,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u57 Z3111 57),(R (R Z7678 u52 52) u116 116),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z781,(R Z4887 u8 8),Z781,Z781⟩,⟨Z1507,(R (R Z6014 u52 52) u116 116),Z1507,Z1507⟩,⟨Z2403,Z6956,Z2403,Z2403⟩,Z3272⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3495,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u91 Z979 91),Z5163,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1653,Z6319,Z1653,Z1653⟩,⟨Z2700,(R (R (R Z7163 u52 52) u71 71) u116 116),Z2700,Z2700⟩⟩,⟨⟨(R u10 Z475 10),Z3789,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨Z1140,Z5540,Z1140,Z1140⟩,⟨(R u55 (R u37 Z1972 37) 55),Z6686,(R u55 (R u37 Z1972 37) 55),(R u55 (R u37 Z1972 37) 55)⟩,⟨(R u57 Z2915 57),Z7474,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u10 Z684 10),(R Z4764 u8 8),(R u10 Z684 10),(R u10 Z684 10)⟩,⟨(R u91 Z1382 91),Z5813,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u44 Z2236 44),Z6851,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨Z3172,Z7775,Z3172,Z3172⟩⟩,⟨⟨Z809,Z4917,Z809,Z809⟩,⟨Z1526,Z6070,Z1526,Z1526⟩,⟨(R u44 Z2436 44),Z7010,(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3294⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3327,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u1 Z840 1),(R Z5002 u36 36),(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1551,(R Z6125 u71 71),Z1551,Z1551⟩,⟨Z2463,(R Z7063 u71 71),Z2463,Z2463⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3613,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1036,Z5314,Z1036,Z1036⟩,⟨(R Z1788 u36 36),(R (R Z6387 u52 52) u116 116),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2784,(R (R Z7339 u52 52) u116 116),Z2784,Z2784⟩⟩,⟨⟨Z560,Z3860,Z560,Z560⟩,⟨Z1230,Z5648,Z1230,Z1230⟩,⟨Z2056,(R Z6736 u71 71),Z2056,Z2056⟩,⟨(R u57 Z2951 57),Z7533,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z720 u74 74),(R Z4813 u8 8),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u91 Z1422 91),Z5879,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u101 Z2320 101),(R Z6893 u71 71),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3202,Z7816,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3382,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨Z904,Z5041,Z904,Z904⟩,⟨(R u91 Z1591 91),(R (R (R Z6155 u52 52) u71 71) u116 116),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u57 Z2490 57),(R Z7087 u71 71),(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨Z326,Z3689,Z326,Z326⟩,⟨Z1106,Z5432,Z1106,Z1106⟩,⟨(R u37 Z1882 37),Z6570,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u55 Z2815 55),(R (R Z7388 u52 52) u116 116),(R u55 Z2815 55),(R u55 Z2815 55)⟩⟩,⟨⟨(R Z616 u108 108),(R Z3975 u8 8),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1252,Z5736,Z1252,Z1252⟩,⟨(R u121 Z2106 121),Z6776,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7652,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z754,(R Z4857 u8 8),Z754,Z754⟩,⟨Z1483,Z5997,Z1483,Z1483⟩,⟨Z2371,Z6940,Z2371,Z2371⟩,(R Z3259 u119 119)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3463,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z933,Z5123,Z933,Z933⟩,⟨Z1632,Z6270,Z1632,Z1632⟩,⟨(R u98 Z2584 98),(R Z7140 u71 71),(R u98 Z2584 98),(R u98 Z2584 98)⟩⟩,⟨⟨Z405,Z3750,Z405,Z405⟩,⟨(R u85 Z1128 85),Z5481,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u101 (R u98 Z1938 98) 101),Z6620,(R u101 (R u98 Z1938 98) 101),(R u101 (R u98 Z1938 98) 101)⟩,⟨Z2873,Z7431,Z2873,Z2873⟩⟩,⟨⟨(R u10 Z672 10),(R Z4738 u8 8),(R u10 Z672 10),(R u10 Z672 10)⟩,⟨Z1351,(R Z5773 u36 36),Z1351,Z1351⟩,⟨Z2214,Z6820,Z2214,Z2214⟩,⟨(R u121 Z3136 121),Z7699,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z790,(R Z4899 u8 8),Z790,Z790⟩,⟨Z1511,Z6020,Z1511,Z1511⟩,⟨Z2411,Z6976,Z2411,Z2411⟩,Z3276⟩⟩,⟨⟨⟨Z177,Z3546,Z177,Z177⟩,⟨Z989,Z5175,Z989,Z989⟩,⟨Z1658,(R (R Z6334 u52 52) u116 116),Z1658,Z1658⟩,⟨(R u101 (R u85 Z2736 85) 101),(R Z7171 u71 71),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨(R u10 Z483 10),Z3814,(R u10 Z483 10),(R u10 Z483 10)⟩,⟨(R u55 Z1155 55),Z5562,(R u55 Z1155 55),(R u55 Z1155 55)⟩,⟨(R u101 Z1986 101),Z6706,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R u121 Z2932 121),(R (R Z7479 u52 52) u116 116),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u10 Z688 10),(R Z4776 u8 8),(R u10 Z688 10),(R u10 Z688 10)⟩,⟨(R u91 Z1387 91),Z5824,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u44 (R Z2249 u36 36) 44),Z6857,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨Z3177,Z7786,Z3177,Z3177⟩⟩,⟨⟨Z814,Z4925,Z814,Z814⟩,⟨Z1532,(R (R Z6085 u52 52) u116 116),Z1532,Z1532⟩,⟨(R u44 Z2440 44),Z7015,(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3302⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3351,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z866 65),(R Z5017 u36 36),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u27 Z1558 27),(R Z6134 u71 71),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2470,(R Z7068 u71 71),Z2470,Z2470⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3619,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R Z1040 u116 116),Z5352,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R Z1813 u97 97),Z6450,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨Z2794,(R (R Z7349 u52 52) u116 116),Z2794,Z2794⟩⟩,⟨⟨Z570,Z3866,Z570,Z570⟩,⟨Z1236,(R Z5671 u36 36),Z1236,Z1236⟩,⟨Z2060,(R Z6742 u71 71),Z2060,Z2060⟩,⟨(R u121 Z2974 121),(R (R Z7542 u52 52) u116 116),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z726,(R Z4819 u8 8),Z726,Z726⟩,⟨(R u91 Z1426 91),Z5969,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2341,(R Z6900 u71 71),Z2341,Z2341⟩,⟨Z3206,(R (R Z7837 u52 52) u116 116),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3388,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z913,Z5066,Z913,Z913⟩,⟨(R u91 Z1598 91),(R Z6166 u71 71),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u121 Z2523 121),(R Z7092 u71 71),(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨Z393,Z3694,Z393,Z393⟩,⟨Z1110,Z5441,Z1110,Z1110⟩,⟨(R u101 Z1891 101),(R (R Z6586 u52 52) u116 116),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u55 Z2827 55),(R (R Z7394 u52 52) u116 116),(R u55 Z2827 55),(R u55 Z2827 55)⟩⟩,⟨⟨Z634,(R Z4035 u8 8),Z634,Z634⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5749,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u10 Z2124 10),Z6784,(R u10 Z2124 10),(R u10 Z2124 10)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7657,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R Z771 u71 71),(R (R Z4864 u8 8) u36 36),(R Z771 u71 71),(R Z771 u71 71)⟩,⟨Z1496,Z6006,Z1496,Z1496⟩,⟨Z2378,Z6945,Z2378,Z2378⟩,Z3264⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3471,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u27 Z945 27),Z5144,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1641,Z6292,Z1641,Z1641⟩,⟨(R Z2589 u116 116),(R Z7146 u71 71),(R Z2589 u116 116),(R Z2589 u116 116)⟩⟩,⟨⟨(R u10 (R u1 Z415 1) 10),Z3757,(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨Z1132,Z5492,Z1132,Z1132⟩,⟨Z1958,(R (R Z6658 u52 52) u116 116),Z1958,Z1958⟩,⟨Z2899,Z7441,Z2899,Z2899⟩⟩,⟨⟨(R u10 Z676 10),(R Z4744 u8 8),(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R Z1357 u74 74),(R Z5785 u36 36),(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R Z2221 u108 108),(R (R Z6825 u52 52) u116 116),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z3143 121),Z7720,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R Z799 u8 8),(R Z4903 u8 8),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1515,Z6046,Z1515,Z1515⟩,⟨Z2421,Z6986,Z2421,Z2421⟩,Z3280⟩⟩,⟨⟨⟨Z184,Z3564,Z184,Z184⟩,⟨Z1003,Z5190,Z1003,Z1003⟩,⟨(R u98 Z1750 98),Z6340,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨Z2755,Z7304,Z2755,Z2755⟩⟩,⟨⟨(R u27 Z518 27),Z3820,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u55 Z1168 55),Z5594,(R u55 Z1168 55),(R u55 Z1168 55)⟩,⟨(R (R Z2032 u36 36) u38 38),Z6717,(R (R Z2032 u36 36) u38 38),(R (R Z2032 u36 36) u38 38)⟩,⟨(R u121 Z2937 121),(R (R Z7485 u52 52) u116 116),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z699,(R Z4788 u8 8),Z699,Z699⟩,⟨(R u91 Z1391 91),Z5834,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u37 Z2284 37),Z6869,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z3182,(R (R Z7791 u52 52) u116 116),Z3182,Z3182⟩⟩,⟨⟨Z818,Z4945,Z818,Z818⟩,⟨Z1539,Z6090,Z1539,Z1539⟩,⟨Z2444,(R (R Z7027 u52 52) u116 116),Z2444,Z2444⟩,Z3306⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3357,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z884,Z5022,Z884,Z884⟩,⟨(R u27 Z1570 27),(R Z6139 u71 71),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2477,(R Z7074 u71 71),Z2477,Z2477⟩⟩,⟨⟨(R Z296 u69 69),Z3645,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u85 Z1077 85),(R Z5381 u36 36),(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u98 Z1845 98),(R (R Z6480 u52 52) u116 116),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2801,(R (R Z7366 u52 52) u116 116),Z2801,Z2801⟩⟩,⟨⟨(R u44 (R u10 Z580 10) 44),Z3875,(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,⟨Z1242,(R Z5713 u36 36),Z1242,Z1242⟩,⟨(R u57 Z2074 57),Z6765,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u121 Z2978 121),(R (R Z7557 u52 52) u116 116),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z732,(R Z4831 u8 8),Z732,Z732⟩,⟨(R u91 Z1430 91),Z5976,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2351 u38 38),Z6924,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3210,(R (R Z7845 u52 52) u116 116),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3415,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z922,Z5090,Z922,Z922⟩,⟨Z1621,Z6248,Z1621,Z1621⟩,⟨(R Z2537 u97 97),(R Z7113 u71 71),(R Z2537 u97 97),(R Z2537 u97 97)⟩⟩,⟨⟨Z397,Z3729,Z397,Z397⟩,⟨Z1114,Z5457,Z1114,Z1114⟩,⟨(R u101 Z1901 101),Z6605,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u55 Z2831 55),Z7406,(R u55 Z2831 55),(R u55 Z2831 55)⟩⟩,⟨⟨Z647,Z4299,Z647,Z647⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5760 u36 36),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u98 Z2160 98),Z6790,(R u98 Z2160 98),(R u98 Z2160 98)⟩,⟨(R Z3101 u108 108),Z7664,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R Z776 u71 71),(R Z4874 u8 8),(R Z776 u71 71),(R Z776 u71 71)⟩,⟨Z1503,Z6010,Z1503,Z1503⟩,⟨Z2382,Z6951,Z2382,Z2382⟩,Z3268⟩⟩,⟨⟨⟨Z149,Z3486,Z149,Z149⟩,⟨(R u91 Z970 91),(R Z5153 u36 36),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1649,Z6308,Z1649,Z1649⟩,⟨Z2636,(R Z7158 u71 71),Z2636,Z2636⟩⟩,⟨⟨(R u65 Z450 65),Z3783,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1136,Z5505,Z1136,Z1136⟩,⟨(R u37 Z1962 37),(R (R Z6674 u52 52) u116 116),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R (R Z2906 u116 116) u119 119),Z7463,(R (R Z2906 u116 116) u119 119),(R (R Z2906 u116 116) u119 119)⟩⟩,⟨⟨Z680,(R Z4751 u8 8),Z680,Z680⟩,⟨(R u91 Z1378 91),Z5792,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u44 Z2229 44),Z6834,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨Z3155,Z7770,Z3155,Z3155⟩⟩,⟨⟨Z804,Z4907,Z804,Z804⟩,⟨Z1519,Z6059,Z1519,Z1519⟩,⟨Z2432,Z7004,Z2432,Z2432⟩,Z3284⟩⟩,⟨⟨⟨Z188,Z3574,Z188,Z188⟩,⟨(R Z1014 u52 52),Z5215,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u98 (R Z1759 u97 97) 98),Z6366,(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨Z2768,Z7312,Z2768,Z2768⟩⟩,⟨⟨(R u91 Z544 91),Z3833,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1201,Z5604,Z1201,Z1201⟩,⟨(R (R Z2036 u8 8) u36 36),Z6723,(R (R Z2036 u8 8) u36 36),(R (R Z2036 u8 8) u36 36)⟩,⟨(R u121 Z2941 121),Z7506,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z706,(R Z4797 u8 8),Z706,Z706⟩,⟨(R u27 Z1397 27),Z5849,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2299,Z6875,Z2299,Z2299⟩,⟨Z3192,(R (R Z7804 u52 52) u116 116),Z3192,Z3192⟩⟩,⟨⟨Z823,(R Z4956 u36 36),Z823,Z823⟩,⟨Z1543,(R Z6108 u71 71),Z1543,Z1543⟩,⟨(R u44 Z2448 44),(R (R Z7033 u52 52) u116 116),(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3312⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3317,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z828,Z4984,Z828,Z828⟩,⟨Z1548,(R Z6114 u71 71),Z1548,Z1548⟩,⟨(R u44 Z2453 44),(R Z7059 u71 71),(R u44 Z2453 44),(R u44 Z2453 44)⟩⟩,⟨⟨Z193,Z3596,Z193,Z193⟩,⟨Z1027,Z5291,Z1027,Z1027⟩,⟨Z1765,Z6379,Z1765,Z1765⟩,⟨(R Z2778 u38 38),Z7335,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u91 Z555 91),Z3854,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R Z1224 u8 8),Z5628,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2053,(R Z6732 u71 71),Z2053,Z2053⟩,⟨(R u57 Z2947 57),(R (R Z7518 u52 52) u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z717,(R Z4809 u8 8),Z717,Z717⟩,⟨(R u27 Z1402 27),Z5870,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u101 Z2313 101),(R Z6887 u71 71),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3199,Z7811,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3376,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z898,Z5037,Z898,Z898⟩,⟨(R u91 Z1585 91),(R Z6152 u71 71),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2485,(R Z7083 u71 71),Z2485,Z2485⟩⟩,⟨⟨(R Z322 u8 8),Z3665,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z5412,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u37 Z1879 37),(R (R Z6518 u52 52) u116 116),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u55 Z2808 55),Z7374,(R u55 Z2808 55),(R u55 Z2808 55)⟩⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z3883,(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨Z1249,Z5732,Z1249,Z1249⟩,⟨(R u121 Z2096 121),Z6773,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7565,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z750,(R Z4852 u8 8),Z750,Z750⟩,⟨Z1476,Z5988,Z1476,Z1476⟩,⟨Z2365,Z6935,Z2365,Z2365⟩,Z3247⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3445,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z930,Z5116,Z930,Z930⟩,⟨Z1629,Z6260,Z1629,Z1629⟩,⟨(R u98 Z2573 98),(R (R (R Z7124 u52 52) u71 71) u116 116),(R u98 Z2573 98),(R u98 Z2573 98)⟩⟩,⟨⟨(R Z402 u71 71),Z3746,(R Z402 u71 71),(R Z402 u71 71)⟩,⟨(R u85 Z1125 85),(R Z5470 u36 36),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u101 Z1935 101),(R (R Z6615 u52 52) u116 116),(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨(R u55 Z2867 55),Z7428,(R u55 Z2867 55),(R u55 Z2867 55)⟩⟩,⟨⟨(R Z669 u69 69),(R Z4734 u8 8),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u10 Z1324 10),(R Z5770 u36 36),(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R u44 Z2179 44),Z6801,(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨(R u57 Z3112 57),Z7679,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z783,(R Z4888 u8 8),Z783,Z783⟩,⟨Z1508,(R (R Z6015 u52 52) u116 116),Z1508,Z1508⟩,⟨Z2404,Z6958,Z2404,Z2404⟩,Z3273⟩⟩,⟨⟨⟨Z174,Z3508,Z174,Z174⟩,⟨(R u91 Z980 91),Z5165,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1654,Z6320,Z1654,Z1654⟩,⟨(R u55 (R u37 Z2703 37) 55),(R Z7164 u71 71),(R u55 (R u37 Z2703 37) 55),(R u55 (R u37 Z2703 37) 55)⟩⟩,⟨⟨(R u10 Z480 10),Z3810,(R u10 Z480 10),(R u10 Z480 10)⟩,⟨Z1141,(R Z5547 u36 36),Z1141,Z1141⟩,⟨(R u37 Z1973 37),(R (R Z6690 u52 52) u116 116),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u57 Z2929 57),(R (R Z7475 u52 52) u116 116),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z685,(R Z4765 u8 8),Z685,Z685⟩,⟨(R u91 Z1383 91),Z5819,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u44 Z2239 44),(R (R Z6852 u52 52) u116 116),(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨Z3173,Z7782,Z3173,Z3173⟩⟩,⟨⟨Z810,Z4920,Z810,Z810⟩,⟨Z1527,Z6072,Z1527,Z1527⟩,⟨Z2437,Z7011,Z2437,Z2437⟩,Z3295⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3331,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z852 u21 21),Z5005,(R Z852 u21 21),(R Z852 u21 21)⟩,⟨Z1552,(R Z6126 u71 71),Z1552,Z1552⟩,⟨Z2464,(R (R (R Z7064 u52 52) u71 71) u116 116),Z2464,Z2464⟩⟩,⟨⟨Z247,Z3614,Z247,Z247⟩,⟨(R Z1037 u116 116),Z5316,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z1796,(R (R Z6388 u52 52) u116 116),Z1796,Z1796⟩,⟨Z2786,Z7340,Z2786,Z2786⟩⟩,⟨⟨Z565,Z3861,Z565,Z565⟩,⟨Z1233,Z5656,Z1233,Z1233⟩,⟨Z2057,(R Z6737 u71 71),Z2057,Z2057⟩,⟨(R u57 Z2953 57),(R (R Z7535 u52 52) u116 116),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z722 u74 74),(R Z4814 u8 8),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u91 Z1423 91),Z5954,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u101 Z2322 101),(R Z6895 u71 71),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3203,(R (R Z7833 u52 52) u116 116),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3384,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z906,Z5052,Z906,Z906⟩,⟨(R u91 Z1592 91),(R (R (R Z6156 u52 52) u71 71) u116 116),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u57 Z2497 57),(R Z7089 u71 71),(R u57 Z2497 57),(R u57 Z2497 57)⟩⟩,⟨⟨Z390,Z3690,Z390,Z390⟩,⟨Z1107,Z5436,Z1107,Z1107⟩,⟨(R u37 Z1885 37),Z6571,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u55 Z2819 55),Z7389,(R u55 Z2819 55),(R u55 Z2819 55)⟩⟩,⟨⟨(R (R Z617 u74 74) u108 108),(R Z3991 u8 8),(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨Z1253,Z5737,Z1253,Z1253⟩,⟨(R Z2112 u97 97),Z6779,(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7654,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z757,(R Z4858 u8 8),Z757,Z757⟩,⟨(R u85 Z1487 85),Z5998,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2374,Z6941,Z2374,Z2374⟩,Z3260⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3465,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z934,Z5127,Z934,Z934⟩,⟨Z1634,Z6276,Z1634,Z1634⟩,⟨Z2585,(R (R (R Z7141 u52 52) u71 71) u116 116),Z2585,Z2585⟩⟩,⟨⟨Z406,Z3752,Z406,Z406⟩,⟨(R u85 Z1129 85),Z5484,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u101 Z1939 101),Z6625,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2874,Z7438,Z2874,Z2874⟩⟩,⟨⟨Z673,(R Z4739 u8 8),Z673,Z673⟩,⟨(R Z1354 u74 74),(R Z5778 u36 36),(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R Z2217 u108 108),Z6821,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z3137 121),(R (R Z7701 u52 52) u116 116),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z793,(R Z4900 u8 8),Z793,Z793⟩,⟨Z1512,(R Z6030 u71 71),Z1512,Z1512⟩,⟨Z2414,(R (R Z6978 u52 52) u116 116),Z2414,Z2414⟩,Z3277⟩⟩,⟨⟨⟨Z180,Z3550,Z180,Z180⟩,⟨Z992,Z5177,Z992,Z992⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6335 u52 52) u116 116),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u101 (R u85 Z2745 85) 101),Z7296,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R u10 Z484 10),Z3816,(R u10 Z484 10),(R u10 Z484 10)⟩,⟨(R u55 Z1157 55),Z5568,(R u55 Z1157 55),(R u55 Z1157 55)⟩,⟨(R u101 Z1995 101),(R Z6713 u71 71),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u121 Z2933 121),Z7480,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u10 Z689 10),(R Z4777 u8 8),(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R u91 Z1388 91),Z5829,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2276,Z6858,Z2276,Z2276⟩,⟨Z3178,(R (R Z7787 u52 52) u116 116),Z3178,Z3178⟩⟩,⟨⟨Z815,(R Z4927 u36 36),Z815,Z815⟩,⟨Z1533,(R (R Z6086 u52 52) u116 116),Z1533,Z1533⟩,⟨(R u44 Z2441 44),Z7022,(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3303⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3352,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z5018 u36 36),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u27 Z1559 27),(R Z6136 u71 71),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2471,(R Z7070 u71 71),Z2471,Z2471⟩⟩,⟨⟨(R Z272 u38 38),Z3620,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1041 u116 116),Z5366,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R Z1814 u97 97),Z6460,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨Z2796,Z7362,Z2796,Z2796⟩⟩,⟨⟨(R u44 Z574 44),Z3868,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1237,Z5689,Z1237,Z1237⟩,⟨Z2061,(R Z6743 u71 71),Z2061,Z2061⟩,⟨(R u121 Z2975 121),Z7543,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z727,(R Z4822 u8 8),Z727,Z727⟩,⟨(R u91 Z1427 91),Z5971,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2345,Z6920,Z2345,Z2345⟩,⟨Z3207,(R (R Z7839 u52 52) u116 116),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3390,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z916,Z5077,Z916,Z916⟩,⟨Z1606,Z6234,Z1606,Z1606⟩,⟨(R u121 Z2525 121),(R Z7109 u71 71),(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨Z394,Z3696,Z394,Z394⟩,⟨Z1111,Z5443,Z1111,Z1111⟩,⟨(R u101 Z1892 101),(R (R Z6588 u52 52) u116 116),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u55 Z2828 55),Z7400,(R u55 Z2828 55),(R u55 Z2828 55)⟩⟩,⟨⟨Z639,Z4123,Z639,Z639⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5750,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u44 Z2129 44),Z6785,(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨(R Z3074 u52 52),Z7661,(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨(R Z772 u71 71),(R (R Z4865 u8 8) u36 36),(R Z772 u71 71),(R Z772 u71 71)⟩,⟨Z1500,Z6007,Z1500,Z1500⟩,⟨Z2379,Z6947,Z2379,Z2379⟩,Z3265⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3472,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u27 Z954 27),Z5146,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1646,Z6294,Z1646,Z1646⟩,⟨Z2594,(R (R (R Z7148 u52 52) u71 71) u116 116),Z2594,Z2594⟩⟩,⟨⟨(R u1 Z421 1),Z3763,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1133,Z5493,Z1133,Z1133⟩,⟨(R u37 Z1959 37),(R (R Z6660 u52 52) u116 116),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2900,(R (R Z7457 u52 52) u116 116),Z2900,Z2900⟩⟩,⟨⟨(R u10 Z677 10),(R Z4747 u8 8),(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R Z1358 u74 74),(R Z5787 u36 36),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u44 Z2224 44),Z6826,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u121 Z3144 121),(R (R Z7723 u52 52) u116 116),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R Z801 u8 8),Z4904,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1516,Z6048,Z1516,Z1516⟩,⟨Z2429,(R (R Z6988 u52 52) u116 116),Z2429,Z2429⟩,Z3281⟩⟩,⟨⟨⟨Z185,Z3566,Z185,Z185⟩,⟨Z1006,Z5191,Z1006,Z1006⟩,⟨(R u98 Z1752 98),Z6346,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2758,Z7308,Z2758,Z2758⟩⟩,⟨⟨(R u27 Z524 27),Z3823,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u85 Z1175 85),Z5595,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z6719,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u121 Z2938 121),Z7501,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z700,(R (R Z4789 u8 8) u36 36),Z700,Z700⟩,⟨(R u91 Z1392 91),Z5836,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u37 Z2285 37),(R (R Z6870 u52 52) u116 116),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3184,(R (R Z7793 u52 52) u116 116),Z3184,Z3184⟩⟩,⟨⟨Z819,Z4948,Z819,Z819⟩,⟨Z1540,Z6092,Z1540,Z1540⟩,⟨Z2445,Z7028,Z2445,Z2445⟩,Z3308⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3359,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z885,Z5026,Z885,Z885⟩,⟨(R u27 Z1571 27),(R Z6140 u71 71),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2481,(R Z7076 u71 71),Z2481,Z2481⟩⟩,⟨⟨(R Z297 u69 69),Z3647,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u85 Z1079 85),Z5390,(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R u98 Z1848 98),Z6482,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2802,Z7367,Z2802,Z2802⟩⟩,⟨⟨(R u44 Z583 44),Z3879,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1243,(R Z5714 u36 36),Z1243,Z1243⟩,⟨(R u57 Z2076 57),Z6767,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u121 Z2979 121),Z7558,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z733,(R Z4834 u8 8),Z733,Z733⟩,⟨Z1447,Z5981,Z1447,Z1447⟩,⟨(R Z2353 u38 38),Z6926,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3211,Z7847,Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z88,Z3417,Z88,Z88⟩,⟨Z924,Z5091,Z924,Z924⟩,⟨Z1622,Z6250,Z1622,Z1622⟩,⟨Z2541,(R (R (R Z7114 u52 52) u71 71) u116 116),Z2541,Z2541⟩⟩,⟨⟨Z398,Z3739,Z398,Z398⟩,⟨Z1115,Z5462,Z1115,Z1115⟩,⟨(R u101 (R (R Z1904 u69 69) u97 97) 101),Z6606,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u101 (R (R Z1904 u69 69) u97 97) 101)⟩,⟨Z2859,(R (R Z7407 u52 52) u116 116),Z2859,Z2859⟩⟩,⟨⟨Z648,Z4327,Z648,Z648⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5761 u36 36),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R (R Z2166 u74 74) u108 108),Z6794,(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,⟨(R (R Z3102 u108 108) u116 116),Z7673,(R (R Z3102 u108 108) u116 116),(R (R Z3102 u108 108) u116 116)⟩⟩,⟨⟨Z777,(R Z4879 u8 8),Z777,Z777⟩,⟨Z1504,Z6011,Z1504,Z1504⟩,⟨Z2383,Z6953,Z2383,Z2383⟩,Z3269⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3489,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u91 Z971 91),(R Z5154 u36 36),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1650,Z6316,Z1650,Z1650⟩,⟨(R (R Z2641 u116 116) u119 119),(R (R (R Z7159 u52 52) u71 71) u116 116),(R (R Z2641 u116 116) u119 119),(R (R Z2641 u116 116) u119 119)⟩⟩,⟨⟨(R Z455 u74 74),Z3784,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1137,Z5507,Z1137,Z1137⟩,⟨(R u37 Z1969 37),(R (R Z6675 u52 52) u116 116),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R (R Z2907 u116 116) u119 119),(R (R Z7464 u52 52) u116 116),(R (R Z2907 u116 116) u119 119),(R (R Z2907 u116 116) u119 119)⟩⟩,⟨⟨Z681,(R Z4753 u8 8),Z681,Z681⟩,⟨(R u91 Z1379 91),Z5793,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u44 Z2230 44),(R (R Z6835 u52 52) u116 116),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨Z3158,Z7771,Z3158,Z3158⟩⟩,⟨⟨Z805,Z4910,Z805,Z805⟩,⟨Z1520,Z6065,Z1520,Z1520⟩,⟨Z2433,(R (R Z7005 u52 52) u116 116),Z2433,Z2433⟩,Z3291⟩⟩,⟨⟨⟨Z189,Z3575,Z189,Z189⟩,⟨Z1016,Z5218,Z1016,Z1016⟩,⟨(R u98 (R Z1760 u97 97) 98),Z6368,(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,⟨Z2771,Z7314,Z2771,Z2771⟩⟩,⟨⟨(R u91 Z546 91),Z3835,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1206,Z5606,Z1206,Z1206⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),Z6725,(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,⟨(R u121 Z2942 121),Z7507,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z707,(R Z4800 u8 8),Z707,Z707⟩,⟨(R u27 Z1398 27),Z5850,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 Z2304 101),(R (R Z6878 u52 52) u116 116),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3193,Z7805,Z3193,Z3193⟩⟩,⟨⟨Z824,Z4962,Z824,Z824⟩,⟨Z1544,(R Z6110 u71 71),Z1544,Z1544⟩,⟨Z2449,Z7035,Z2449,Z2449⟩,Z3313⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3319,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z829,Z4989,Z829,Z829⟩,⟨Z1549,(R Z6115 u71 71),Z1549,Z1549⟩,⟨(R u44 Z2454 44),(R Z7060 u71 71),(R u44 Z2454 44),(R u44 Z2454 44)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3602,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1029,Z5294,Z1029,Z1029⟩,⟨(R Z1786 u36 36),(R (R Z6385 u52 52) u116 116),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2779 u38 38),Z7337,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u91 Z557 91),Z3858,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1225 u8 8),Z5634,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2054,(R Z6733 u71 71),Z2054,Z2054⟩,⟨(R u57 Z2948 57),Z7519,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z718 u74 74),(R Z4810 u8 8),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u27 Z1403 27),Z5871,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u101 Z2316 101),(R Z6889 u71 71),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3200,(R (R Z7812 u52 52) u116 116),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3378,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨Z899,Z5038,Z899,Z899⟩,⟨(R u91 Z1586 91),(R (R (R Z6153 u52 52) u71 71) u116 116),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2486 u108 108),(R Z7084 u71 71),(R Z2486 u108 108),(R Z2486 u108 108)⟩⟩,⟨⟨(R Z323 u8 8),Z3666,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5413,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u37 Z1880 37),Z6522,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u55 Z2810 55),(R (R Z7384 u52 52) u116 116),(R u55 Z2810 55),(R u55 Z2810 55)⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z3885,(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨Z1250,Z5734,Z1250,Z1250⟩,⟨(R u121 Z2100 121),Z6774,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7639 u52 52) u116 116),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z751,(R Z4855 u8 8),Z751,Z751⟩,⟨(R u85 Z1481 85),Z5993,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2367,Z6937,Z2367,Z2367⟩,Z3253⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3446,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z931,Z5119,Z931,Z931⟩,⟨Z1630,Z6262,Z1630,Z1630⟩,⟨Z2574,(R Z7137 u71 71),Z2574,Z2574⟩⟩,⟨⟨(R Z403 u71 71),Z3747,(R Z403 u71 71),(R Z403 u71 71)⟩,⟨(R u85 Z1126 85),(R Z5472 u36 36),(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u101 (R u98 Z1936 98) 101),(R (R Z6616 u52 52) u116 116),(R u101 (R u98 Z1936 98) 101),(R u101 (R u98 Z1936 98) 101)⟩,⟨(R u55 Z2868 55),Z7429,(R u55 Z2868 55),(R u55 Z2868 55)⟩⟩,⟨⟨(R Z670 u69 69),(R Z4735 u8 8),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1329,(R Z5771 u36 36),Z1329,Z1329⟩,⟨Z2207,(R (R Z6802 u52 52) u116 116),Z2207,Z2207⟩,⟨(R u57 Z3117 57),(R (R Z7682 u52 52) u116 116),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z784,(R Z4890 u8 8),Z784,Z784⟩,⟨Z1509,(R (R Z6016 u52 52) u116 116),Z1509,Z1509⟩,⟨Z2406,Z6973,Z2406,Z2406⟩,Z3274⟩⟩,⟨⟨⟨Z175,Z3512,Z175,Z175⟩,⟨(R u91 Z982 91),Z5168,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1655,Z6326,Z1655,Z1655⟩,⟨(R u101 Z2732 101),(R (R (R Z7167 u52 52) u71 71) u116 116),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u10 Z481 10),Z3811,(R u10 Z481 10),(R u10 Z481 10)⟩,⟨Z1147,(R Z5550 u36 36),Z1147,Z1147⟩,⟨(R u55 (R u37 Z1974 37) 55),(R (R Z6692 u52 52) u116 116),(R u55 (R u37 Z1974 37) 55),(R u55 (R u37 Z1974 37) 55)⟩,⟨(R u121 Z2930 121),Z7476,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z686,(R Z4766 u8 8),Z686,Z686⟩,⟨(R u91 Z1384 91),Z5820,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u44 Z2242 44),Z6853,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨Z3174,(R (R Z7783 u52 52) u116 116),Z3174,Z3174⟩⟩,⟨⟨Z811,Z4922,Z811,Z811⟩,⟨Z1530,Z6078,Z1530,Z1530⟩,⟨Z2438,(R (R Z7012 u52 52) u116 116),Z2438,Z2438⟩,Z3299⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3339,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z859 65),(R Z5013 u36 36),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1553,(R Z6127 u71 71),Z1553,Z1553⟩,⟨Z2465,(R Z7065 u71 71),Z2465,Z2465⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3615,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R Z1038 u116 116),Z5341,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z1811,Z6390,Z1811,Z1811⟩,⟨Z2790,Z7344,Z2790,Z2790⟩⟩,⟨⟨(R u10 Z567 10),Z3862,(R u10 Z567 10),(R u10 Z567 10)⟩,⟨Z1234,Z5659,Z1234,Z1234⟩,⟨Z2058,(R Z6739 u71 71),Z2058,Z2058⟩,⟨(R u57 Z2955 57),Z7536,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z723 u74 74),(R Z4815 u8 8),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u91 Z1424 91),(R Z5958 u71 71),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2329,(R (R (R Z6897 u52 52) u71 71) u116 116),Z2329,Z2329⟩,⟨Z3204,Z7834,Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3385,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨Z908,Z5053,Z908,Z908⟩,⟨(R u91 Z1596 91),(R Z6158 u71 71),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u121 Z2516 121),(R Z7090 u71 71),(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨Z391,Z3691,Z391,Z391⟩,⟨Z1108,Z5439,Z1108,Z1108⟩,⟨(R (R u37 Z1888 37) u38 38),Z6572,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u55 Z2821 55),Z7391,(R u55 Z2821 55),(R u55 Z2821 55)⟩⟩,⟨⟨Z618,(R Z4023 u8 8),Z618,Z618⟩,⟨Z1254,Z5747,Z1254,Z1254⟩,⟨Z2117,Z6781,Z2117,Z2117⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7655,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z760,(R (R Z4860 u8 8) u36 36),Z760,Z760⟩,⟨(R u85 Z1488 85),Z5999,(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨Z2376,(R (R Z6942 u52 52) u116 116),Z2376,Z2376⟩,(R Z3262 u119 119)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3469,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z935,Z5134,Z935,Z935⟩,⟨Z1635,(R (R Z6278 u52 52) u116 116),Z1635,Z1635⟩,⟨(R u98 Z2586 98),(R Z7142 u71 71),(R u98 Z2586 98),(R u98 Z2586 98)⟩⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z3754,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨(R u85 Z1130 85),Z5490,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u101 Z1940 101),Z6627,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2875,Z7439,Z2875,Z2875⟩⟩,⟨⟨Z674,(R Z4740 u8 8),Z674,Z674⟩,⟨Z1355,(R Z5783 u36 36),Z1355,Z1355⟩,⟨(R Z2219 u108 108),Z6823,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z3138 121),(R (R Z7708 u52 52) u116 116),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z796,(R Z4901 u8 8),Z796,Z796⟩,⟨Z1513,Z6038,Z1513,Z1513⟩,⟨Z2415,Z6979,Z2415,Z2415⟩,Z3278⟩⟩,⟨⟨⟨Z181,Z3551,Z181,Z181⟩,⟨Z995,Z5188,Z995,Z995⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z6336 u52 52) u116 116),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u101 (R u85 Z2746 85) 101),Z7298,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R u10 Z485 10),Z3817,(R u10 Z485 10),(R u10 Z485 10)⟩,⟨(R u55 Z1158 55),Z5587,(R u55 Z1158 55),(R u55 Z1158 55)⟩,⟨(R (R Z2009 u71 71) u119 119),Z6715,(R (R Z2009 u71 71) u119 119),(R (R Z2009 u71 71) u119 119)⟩,⟨(R u121 Z2934 121),Z7482,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u10 Z690 10),(R Z4780 u8 8),(R u10 Z690 10),(R u10 Z690 10)⟩,⟨(R u91 Z1389 91),Z5832,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u37 Z2278 37),(R (R Z6859 u52 52) u116 116),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3180,Z7788,Z3180,Z3180⟩⟩,⟨⟨Z816,Z4933,Z816,Z816⟩,⟨Z1534,(R (R Z6087 u52 52) u116 116),Z1534,Z1534⟩,⟨(R u44 Z2442 44),(R (R Z7023 u52 52) u116 116),(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3304⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3353,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z5020 u36 36),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u27 Z1560 27),(R Z6137 u71 71),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2475,(R Z7071 u71 71),Z2475,Z2475⟩⟩,⟨⟨Z287,Z3642,Z287,Z287⟩,⟨(R u85 Z1070 85),Z5369,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R Z1815 u97 97),Z6464,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2797,Z7364,Z2797,Z2797⟩⟩,⟨⟨(R u10 Z576 10),Z3873,(R u10 Z576 10),(R u10 Z576 10)⟩,⟨Z1239,Z5691,Z1239,Z1239⟩,⟨Z2062,(R (R (R Z6744 u52 52) u71 71) u116 116),Z2062,Z2062⟩,⟨(R u121 Z2976 121),(R (R Z7553 u52 52) u116 116),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z728,(R Z4826 u8 8),Z728,Z728⟩,⟨(R u91 Z1428 91),Z5972,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2348,Z6921,Z2348,Z2348⟩,⟨Z3208,Z7841,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3412,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z918,Z5084,Z918,Z918⟩,⟨Z1614,Z6238,Z1614,Z1614⟩,⟨(R u121 Z2529 121),(R Z7110 u71 71),(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨Z395,Z3703,Z395,Z395⟩,⟨Z1112,Z5450,Z1112,Z1112⟩,⟨(R u101 Z1895 101),Z6590,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u55 Z2829 55),Z7403,(R u55 Z2829 55),(R u55 Z2829 55)⟩⟩,⟨⟨Z640,Z4131,Z640,Z640⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5751,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u44 (R u10 Z2130 10) 44),Z6788,(R u44 (R u10 Z2130 10) 44),(R u44 (R u10 Z2130 10) 44)⟩,⟨(R (R Z3099 u108 108) u116 116),Z7662,(R (R Z3099 u108 108) u116 116),(R (R Z3099 u108 108) u116 116)⟩⟩,⟨⟨(R Z774 u71 71),(R (R Z4866 u8 8) u36 36),(R Z774 u71 71),(R Z774 u71 71)⟩,⟨Z1501,Z6008,Z1501,Z1501⟩,⟨Z2380,Z6948,Z2380,Z2380⟩,Z3266⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3475,(R Z139 u71 71),(R Z139 u71 71)⟩,⟨(R u91 Z964 91),(R Z5149 u36 36),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1647,Z6296,Z1647,Z1647⟩,⟨(R u55 Z2606 55),(R Z7149 u71 71),(R u55 Z2606 55),(R u55 Z2606 55)⟩⟩,⟨⟨(R u65 Z443 65),Z3775,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1134,Z5503,Z1134,Z1134⟩,⟨(R u37 Z1960 37),Z6662,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2901,Z7458,Z2901,Z2901⟩⟩,⟨⟨(R u10 Z678 10),(R Z4749 u8 8),(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u27 Z1363 27),(R Z5788 u36 36),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u44 Z2226 44),Z6830,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z3149 121),(R (R Z7727 u52 52) u116 116),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R Z802 u8 8),Z4905,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1517,Z6057,Z1517,Z1517⟩,⟨Z2430,Z7001,Z2430,Z2430⟩,Z3282⟩⟩,⟨⟨⟨Z186,Z3570,Z186,Z186⟩,⟨(R Z1011 u52 52),Z5192,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u98 Z1755 98),Z6356,(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨Z2760,Z7309,Z2760,Z2760⟩⟩,⟨⟨(R u27 Z531 27),Z3824,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u85 Z1176 85),Z5596,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),Z6720,(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,⟨(R u121 Z2939 121),Z7503,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z701,(R Z4790 u8 8),Z701,Z701⟩,⟨(R u91 Z1393 91),Z5847,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u37 Z2291 37),Z6871,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3186,Z7795,Z3186,Z3186⟩⟩,⟨⟨Z820,Z4951,Z820,Z820⟩,⟨Z1541,(R Z6105 u71 71),Z1541,Z1541⟩,⟨(R u44 Z2446 44),Z7030,(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3310⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3372,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z887,Z5029,Z887,Z887⟩,⟨(R u27 Z1572 27),(R Z6149 u71 71),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2482 u108 108),(R Z7077 u71 71),(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨(R Z298 u69 69),Z3651,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5399,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨Z1851,Z6484,Z1851,Z1851⟩,⟨Z2803,Z7369,Z2803,Z2803⟩⟩,⟨⟨Z596,Z3880,Z596,Z596⟩,⟨Z1246,(R Z5716 u36 36),Z1246,Z1246⟩,⟨(R u57 Z2083 57),Z6768,(R u57 Z2083 57),(R u57 Z2083 57)⟩,⟨(R u121 Z2980 121),Z7560,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z739,(R Z4836 u8 8),Z739,Z739⟩,⟨(R Z1469 u21 21),Z5983,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R Z2354 u38 38),(R (R Z6928 u52 52) u116 116),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u55 Z3219 55),(R (R Z7850 u52 52) u116 116),(R u55 Z3219 55),(R u55 Z3219 55)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3420,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z925,Z5098,Z925,Z925⟩,⟨Z1623,Z6252,Z1623,Z1623⟩,⟨Z2548,(R Z7115 u71 71),Z2548,Z2548⟩⟩,⟨⟨Z399,Z3742,Z399,Z399⟩,⟨(R u85 Z1122 85),(R Z5465 u36 36),(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u101 (R u98 Z1932 98) 101),Z6607,(R u101 (R u98 Z1932 98) 101),(R u101 (R u98 Z1932 98) 101)⟩,⟨(R u55 Z2861 55),Z7410,(R u55 Z2861 55),(R u55 Z2861 55)⟩⟩,⟨⟨(R Z665 u69 69),Z4657,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5764 u36 36),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2170,Z6795,Z2170,Z2170⟩,⟨(R (R Z3103 u108 108) u116 116),(R (R Z7674 u52 52) u116 116),(R (R Z3103 u108 108) u116 116),(R (R Z3103 u108 108) u116 116)⟩⟩,⟨⟨Z778,(R Z4885 u8 8),Z778,Z778⟩,⟨Z1505,Z6012,Z1505,Z1505⟩,⟨Z2398,Z6954,Z2398,Z2398⟩,Z3270⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3491,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u91 Z973 91),(R Z5156 u36 36),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1651,Z6317,Z1651,Z1651⟩,⟨(R (R Z2642 u116 116) u119 119),(R Z7160 u71 71),(R (R Z2642 u116 116) u119 119),(R (R Z2642 u116 116) u119 119)⟩⟩,⟨⟨(R u10 Z471 10),Z3786,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨Z1138,Z5510,Z1138,Z1138⟩,⟨(R u55 (R u37 Z1970 37) 55),(R (R Z6676 u52 52) u116 116),(R u55 (R u37 Z1970 37) 55),(R u55 (R u37 Z1970 37) 55)⟩,⟨(R (R Z2908 u116 116) u119 119),Z7465,(R (R Z2908 u116 116) u119 119),(R (R Z2908 u116 116) u119 119)⟩⟩,⟨⟨(R u10 Z682 10),(R Z4755 u8 8),(R u10 Z682 10),(R u10 Z682 10)⟩,⟨(R u91 Z1380 91),Z5798,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u44 Z2233 44),Z6848,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨Z3166,(R (R Z7772 u52 52) u116 116),Z3166,Z3166⟩⟩,⟨⟨Z807,(R Z4911 u36 36),Z807,Z807⟩,⟨Z1524,Z6066,Z1524,Z1524⟩,⟨Z2434,Z7006,Z2434,Z2434⟩,Z3292⟩⟩,⟨⟨⟨Z190,Z3577,Z190,Z190⟩,⟨Z1018,(R Z5273 u36 36),Z1018,Z1018⟩,⟨(R u98 (R Z1761 u97 97) 98),Z6370,(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨(R Z2774 u38 38),(R (R Z7316 u52 52) u116 116),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u91 Z548 91),Z3837,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1208,(R Z5613 u36 36),Z1208,Z1208⟩,⟨Z2043,Z6726,Z2043,Z2043⟩,⟨(R u121 Z2943 121),(R (R Z7508 u52 52) u116 116),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z711,(R Z4801 u8 8),Z711,Z711⟩,⟨(R u27 Z1399 27),Z5851,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u101 Z2307 101),(R (R Z6880 u52 52) u116 116),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3194,Z7807,Z3194,Z3194⟩⟩,⟨⟨Z825,Z4972,Z825,Z825⟩,⟨Z1545,(R Z6111 u71 71),Z1545,Z1545⟩,⟨Z2450,(R Z7054 u71 71),Z2450,Z2450⟩,Z3314⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37177 ok37177)
