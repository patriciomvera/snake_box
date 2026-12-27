import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1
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
private def s36698 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440955) (lf 6493992588950267789338) (lf 57349)) (node (lf 31339370061861) (lf 1035935128759353396) (lf 31339370061861) (lf 31339370061861)) (node (lf 876621) (lf 8412616113201252728878) (lf 876621) (lf 876621)) (node (lf 1941613) (lf 8707502790911056789516) (lf 1941613) (lf 1941613))) (node (node (lf 927837191354310794) (lf 3342701) (lf 8560181050895361425440) (lf 927837191354310794)) (node (lf 131403519221903) (lf 1117015862219309152) (lf 131403519221903) (lf 131403519221903)) (node (lf 1744981) (lf 1112477078286237708) (lf 1744981) (lf 1744981)) (node (lf 2056419) (lf 1044912086343778316) (lf 2056419) (lf 2056419))) (node (node (lf 101715631349909) (lf 1144021517937393688) (lf 11811717168) (lf 101715631349909)) (node (lf 1466519) (lf 1008911876090232860) (lf 1466519) (lf 1466519)) (node (lf 1135030266232520908) (lf 98416626008090) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 70926889607277) (lf 720654011073822734) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 6509830175) (lf 878307491728326696) (lf 1044943972181082182) (lf 6509830175)) (node (lf 12953575611) (lf 7822320299542938452008) (lf 12953575611) (lf 12953575611)) (node (lf 130307766132901) (lf 2023492) (lf 130307766132901) (lf 130307766132901)) (node (lf 3514795) (lf 6493947549655459119124) (lf 3514795) (lf 3514795)))) (node (node (node (lf 873787397950750854) (lf 3162439) (lf 84667764604954) (lf 873787397950750854)) (node (lf 12416524453) (lf 1135009370007896122) (lf 12416524453) (lf 12416524453)) (node (lf 1925339) (lf 9371846814931498893376) (lf 1925339) (lf 1925339)) (node (lf 16980484269) (lf 5903651734897633214476) (lf 16980484269) (lf 16980484269))) (node (node (lf 10134659219) (lf 3408249) (lf 8707854082677108604960) (lf 10134659219)) (node (lf 35737416605737) (lf 1144040762276560998) (lf 35737416605737) (lf 35737416605737)) (node (lf 12618104419007622332438) (lf 999897532962947084) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 7852564533) (lf 1062926485121794060) (lf 7852564533) (lf 7852564533))) (node (node (lf 18143888236565) (lf 116557561364508) (lf 1062946276331094064) (lf 18143888236565)) (node (lf 8120639529) (lf 1117015860944044060) (lf 8120639529) (lf 8120639529)) (node (lf 140202833862815) (lf 16577200160) (lf 140202833862815) (lf 140202833862815)) (node (lf 16980484317) (lf 792711604306575374) (lf 16980484317) (lf 16980484317))) (node (node (lf 123158188531870) (lf 878300894926897196) (lf 15570108496) (lf 123158188531870)) (node (lf 96718788228421268019740704) (lf 8412499018511429255212) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 128108608413863) (lf 1044943977214443590) (lf 128108608413863) (lf 128108608413863)) (node (lf 3375385) (lf 8781370836397368541204) (lf 3375385) (lf 3375385)))) (node (node (node (lf 10134610055) (lf 3277139) (lf 8191345245313766752282) (lf 10134610055)) (node (lf 3020201997) (lf 1144021520621748288) (lf 3020201997) (lf 3020201997)) (node (lf 14832738445) (lf 9371909869724328706120) (lf 14832738445) (lf 14832738445)) (node (lf 140203773452463) (lf 87970325725196) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 99516071190675) (lf 3383707) (lf 999889283538518052) (lf 99516071190675)) (node (lf 1466419) (lf 783718697226534940) (lf 1466419) (lf 1466419)) (node (lf 104576584825608357357961242) (lf 135799216046094) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 974935) (lf 9445732841830971326476) (lf 974935) (lf 974935))) (node (node (lf 52229017165851) (lf 878296495940796446) (lf 108857020432452) (lf 52229017165851)) (node (lf 11585104751532957909018) (lf 9297933719155262193694) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 70925010313297) (lf 999897534573559844) (lf 70925010313297) (lf 70925010313297)) (node (lf 70927023841401) (lf 1071934784022282254) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 88253503491431971867082756) (lf 1135001673426501676) (lf 1153052355081388112) (lf 88253503491431971867082756)) (node (lf 1597507) (lf 7896107278036934131756) (lf 1597507) (lf 1597507)) (node (lf 66527500738601) (lf 14765416540) (lf 66527500738601) (lf 66527500738601)) (node (lf 3227941) (lf 81369229721620) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1269899) (lf 3342687) (lf 96767761055776) (lf 1269899)) (node (lf 130303739076749) (lf 1026937276360065108) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040845519) (lf 9298194957620464107604) (lf 16040845519) (lf 16040845519)) (node (lf 140753462165680) (lf 8781388846397831544844) (lf 140753462165680) (lf 140753462165680))) (node (node (lf 14429642899) (lf 878300893584719896) (lf 122056797306916) (lf 14429642899)) (node (lf 12148056213) (lf 1116987273641295900) (lf 12148056213) (lf 12148056213)) (node (lf 68725718605853) (lf 806241100255068180) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056315) (lf 8559955861018387841038) (lf 2056315) (lf 2056315))) (node (node (lf 105014032031887) (lf 1026927928028200990) (lf 15838576708) (lf 105014032031887)) (node (lf 1135012671697354924) (lf 8264925063722461151272) (lf 1135012671697354924) (lf 1135012671697354924)) (node (lf 7181475939) (lf 1112510066051481648) (lf 7181475939) (lf 7181475939)) (node (lf 17249067201) (lf 120955809267726) (lf 17249067201) (lf 17249067201))) (node (node (lf 1368103) (lf 1026916381881040942) (lf 8707908159957497610334) (lf 1368103)) (node (lf 98530627489893313900199942) (lf 8412724198492798189612) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16712016041) (lf 1112516666208354398) (lf 16712016041) (lf 16712016041)) (node (lf 3440943) (lf 1153002877057892372) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 286739) (lf 3375425) (lf 90170288537626) (lf 286739)) (node (lf 89464347826477860678582308) (lf 1144021519816441908) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 12175328519692063703106) (lf 9298113871936450363438) (lf 12175328519692063703106) (lf 12175328519692063703106)) (node (lf 13429788191944845590572) (lf 5903624713299868942348) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 5435940877) (lf 3260783) (lf 990879885126402080) (lf 5435940877)) (node (lf 1071961176731410598) (lf 1144037459983581280) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 12544308438262509879316) (lf 1112485874379390988) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1859763) (lf 891789697402585100) (lf 1859763) (lf 1859763))) (node (node (lf 1269787) (lf 107213658325020) (lf 1062946276330995760) (lf 1269787)) (node (lf 1368215) (lf 1035937872303685660) (lf 1368215) (lf 1368215)) (node (lf 69825498701915) (lf 135800021450778) (lf 69825498701915) (lf 69825498701915)) (node (lf 14020102025499227553884) (lf 8560009904213916385294) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 6509830173) (lf 1008898684836642856) (lf 122059079008326) (lf 6509830173)) (node (lf 12819325103) (lf 9371846801737359360040) (lf 12819325103) (lf 12819325103)) (node (lf 1062977070778040484) (lf 127555362160708) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3195149) (lf 84672327663636) (lf 3195149) (lf 3195149)))) (node (node (node (lf 2483200005) (lf 3457353) (lf 1044919782925172762) (lf 2483200005)) (node (lf 15637881001) (lf 954870336271843392) (lf 15637881001) (lf 15637881001)) (node (lf 1679437) (lf 8412724209487914467392) (lf 1679437) (lf 1679437)) (node (lf 1957999) (lf 693631313797922828) (lf 1957999) (lf 1957999))) (node (node (lf 7748434236364146507923) (lf 3506553) (lf 792723698934480932) (lf 7748434236364146507923)) (node (lf 11215908654132681343016) (lf 1144050657881211000) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1108007568553951430) (lf 1062947927746248716) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16712114389) (lf 122055186694156) (lf 16712114389) (lf 16712114389))) (node (node (lf 51129237069845) (lf 123158389325852) (lf 122057602613296) (lf 51129237069845)) (node (lf 12416622745) (lf 1117018059967332380) (lf 12416622745) (lf 12416622745)) (node (lf 9371954918371161194702) (lf 1112511164489383968) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 115457138711704186634747966) (lf 8117360104038119899150) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 303139) (lf 878307491996762156) (lf 999920069864292432) (lf 303139)) (node (lf 17248559295) (lf 7379535393577343860780) (lf 17248559295) (lf 17248559295)) (node (lf 9076870068535266394278) (lf 2023504) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3162395) (lf 90169885884436) (lf 3162395) (lf 3162395)))) (node (node (node (lf 13356032135) (lf 3424599) (lf 7305649331493499338784) (lf 13356032135)) (node (lf 59926672416805) (lf 1026930675532202056) (lf 59926672416805) (lf 59926672416805)) (node (lf 6376005711) (lf 8486529204579442917448) (lf 6376005711) (lf 6376005711)) (node (lf 16040960177) (lf 8707583855704349605900) (lf 16040960177) (lf 16040960177))) (node (node (lf 954862087250813074) (lf 3539327) (lf 891802891542118436) (lf 954862087250813074)) (node (lf 1532083) (lf 1008898681950502940) (lf 1532083) (lf 1532083)) (node (lf 14832853147) (lf 135799216144398) (lf 14832853147) (lf 14832853147)) (node (lf 2023639) (lf 8781713105571002810380) (lf 2023639) (lf 2023639))) (node (node (lf 86441664369572614550798358) (lf 878300893987373086) (lf 1044943972181000260) (lf 86441664369572614550798358)) (node (lf 1126004372998078618) (lf 9298167906335885885470) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 12987084341976450695200) (lf 1062947929356861476) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 70927023808577) (lf 8117459183229922230286) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 99517145063587) (lf 810743599766863918) (lf 140752253354076) (lf 99517145063587)) (node (lf 1630403) (lf 9150485875051465343020) (lf 1630403) (lf 1630403)) (node (lf 15638257893) (lf 16577790056) (lf 15638257893) (lf 15638257893)) (node (lf 3408169) (lf 1044916484390289428) (lf 3408169) (lf 3408169)))) (node (node (node (lf 9887797121271134789636) (lf 3391845) (lf 8707655924293503942688) (lf 9887797121271134789636)) (node (lf 3288719375) (lf 1135023667417153620) (lf 3288719375) (lf 3288719375)) (node (lf 6510223437) (lf 8486529217773582450784) (lf 6510223437) (lf 6510223437)) (node (lf 1007699) (lf 792710505600253964) (lf 1007699) (lf 1007699))) (node (node (lf 7895918115861830975622) (lf 900827138058944536) (lf 140748495257636) (lf 7895918115861830975622)) (node (lf 516153) (lf 900815587817930780) (lf 516153) (lf 516153)) (node (lf 68725718556701) (lf 98416223453204) (lf 68725718556701) (lf 68725718556701)) (node (lf 8523833435) (lf 6493947546356924235790) (lf 8523833435) (lf 8523833435))) (node (node (lf 7010483411371519295630) (lf 1134993976845107230) (lf 1044956066809086020) (lf 7010483411371519295630)) (node (lf 138551351476396) (lf 9371729708147047514152) (lf 138551351476396) (lf 138551351476396)) (node (lf 8634112179769926238370) (lf 1112516663121346608) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 141304224751809) (lf 130851414065166) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 11342766243) (lf 1135002772938129454) (lf 11342766243) (lf 11342766243)) (node (lf 8486430125394151096454) (lf 9371954890327439704108) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1925227) (lf 5460875833932270125068) (lf 1925227) (lf 1925227)) (node (lf 3424565) (lf 8560280123490093989908) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1335431) (lf 3522881) (lf 7305703371390492999706) (lf 1335431)) (node (lf 97318121824421) (lf 954870335869190202) (lf 97318121824421) (lf 97318121824421)) (node (lf 1925325) (lf 8412616116499787612212) (lf 1925325) (lf 1925325)) (node (lf 13429788191944442740780) (lf 666609716033650700) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 3288604685) (lf 3482023) (lf 120957017227296) (lf 3288604685)) (node (lf 1071961176664227982) (lf 1117018061242564708) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 120960574963860) (lf 98415686582284) (lf 120960574963860) (lf 120960574963860)) (node (lf 8389599349) (lf 8560181039900245147660) (lf 8389599349) (lf 8389599349))) (node (node (lf 50031738707987) (lf 107214061027356) (lf 8117459201921619902512) (lf 50031738707987)) (node (lf 1515577) (lf 1008922871206674460) (lf 1515577) (lf 1515577)) (node (lf 69825364451415) (lf 1112479278651703328) (lf 69825364451415) (lf 69825364451415)) (node (lf 16980599021) (lf 738668408778031118) (lf 16980599021) (lf 16980599021))) (node (node (lf 53330676293657) (lf 1035935127954047016) (lf 140750776959046) (lf 53330676293657)) (node (lf 17114325167) (lf 9150593959243499175976) (lf 17114325167) (lf 17114325167)) (node (lf 1892455) (lf 135805658841156) (lf 1892455) (lf 1892455)) (node (lf 3326221) (lf 6051252713483388846100) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1543626759) (lf 3260747) (lf 990876586591518746) (lf 1543626759)) (node (lf 1342130966160048162) (lf 1026926277485690944) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 5436448781) (lf 9298276011418640646208) (lf 5436448781) (lf 5436448781)) (node (lf 13503584176538449985582) (lf 8707556834106585333772) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 46731190542357) (lf 3375485) (lf 8117360116132747804708) (lf 46731190542357)) (node (lf 106114751783081) (lf 8412580072309605793816) (lf 106114751783081) (lf 106114751783081)) (node (lf 9076798001593970114710) (lf 1153057303689166860) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980549813) (lf 140746884644876) (lf 16980549813) (lf 16980549813))) (node (node (lf 51129505521677) (lf 136348770959388) (lf 140749300564016) (lf 51129505521677)) (node (lf 16711688377) (lf 1144050653250650140) (lf 16711688377) (lf 16711688377)) (node (lf 9371954918370892693662) (lf 806241101328810020) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 141304358756543) (lf 8781442890692871716878) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 1017911383462019235) (lf 963864887586111532) (lf 1153042459476590672) (lf 1017911383462019235)) (node (lf 12953526433) (lf 9297996777246626889772) (lf 12953526433) (lf 12953526433)) (node (lf 1908841) (lf 127555362160720) (lf 1908841) (lf 1908841)) (node (lf 3293467) (lf 792714902841458708) (lf 3293467) (lf 3293467)))) (node (node (node (lf 13490266265) (lf 3178845) (lf 8191093047033168429088) (lf 13490266265)) (node (lf 11879686309) (lf 1117002671837872200) (lf 11879686309) (lf 11879686309)) (node (lf 7449731143) (lf 9371981927318366765128) (lf 7449731143) (lf 7449731143)) (node (lf 17248919785) (lf 738667309266403340) (lf 17248919785) (lf 17248919785))) (node (node (lf 2080579607) (lf 83572212072472) (lf 11006509092) (lf 2080579607)) (node (lf 64324987297813) (lf 1134999473395925020) (lf 64324987297813) (lf 64324987297813)) (node (lf 14698569883) (lf 1044933529370951694) (lf 14698569883) (lf 14698569883)) (node (lf 13872528070710259515448) (lf 5903624714399380570126) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 105014166282395) (lf 878307491057238046) (lf 122052099571780) (lf 105014166282395)) (node (lf 12550840493) (lf 7822194198753371848744) (lf 12550840493) (lf 12550840493)) (node (lf 141302345490593) (lf 135801497747504) (lf 141302345490593) (lf 141302345490593)) (node (lf 70926889394241) (lf 9445624756539425865742) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 125905692598437) (lf 864786795295408174) (lf 129757942218856) (lf 125905692598437)) (node (lf 55531042086981) (lf 8265096202707324796972) (lf 55531042086981) (lf 55531042086981)) (node (lf 15638257833) (lf 16577839214) (lf 15638257833) (lf 15638257833)) (node (lf 3162411) (lf 8117459186528457113620) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1171471) (lf 3408231) (lf 10737975328) (lf 1171471)) (node (lf 61026184060943) (lf 1026938375871692886) (lf 61026184060943) (lf 61026184060943)) (node (lf 6107603027) (lf 9372081019704308629600) (lf 6107603027) (lf 6107603027)) (node (lf 2056437) (lf 8560081960708442816524) (lf 2056437) (lf 2056437))) (node (node (lf 10330428900450345598996) (lf 1026904287253135384) (lf 8781641061171104284708) (lf 10330428900450345598996)) (node (lf 93696104730989123072213014) (lf 1116988373152940060) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 105181121517887267174711324) (lf 1112516661242298388) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 16980599019) (lf 8117261024846317568014) (lf 16980599019) (lf 16980599019))) (node (node (lf 8191210140627843072142) (lf 774711504212951080) (lf 1071978764487606340) (lf 8191210140627843072142)) (node (lf 4362592287) (lf 7084387486198430908456) (lf 4362592287) (lf 4362592287)) (node (lf 57731139018789) (lf 1112519961656279088) (lf 57731139018789) (lf 57731139018789)) (node (lf 17249018081) (lf 8707854072781503954958) (lf 17249018081) (lf 17249018081))) (node (node (lf 11745419427) (lf 878307492533633076) (lf 11745419427) (lf 11745419427)) (node (lf 44535120453701) (lf 9298276000423524368428) (lf 44535120453701) (lf 44535120453701)) (node (lf 909419) (lf 6493893502061884063756) (lf 909419) (lf 909419)) (node (lf 3359031) (lf 9445777882225291624468) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1597579) (lf 3227973) (lf 8191147086930162090010) (lf 1597579)) (node (lf 15637749927) (lf 1026927929907249210) (lf 15637749927) (lf 15637749927)) (node (lf 1925327) (lf 9298113878533520130106) (lf 1925327) (lf 1925327)) (node (lf 16980484325) (lf 8559955859918876213260) (lf 16980484325) (lf 16980484325))) (node (node (lf 1225005489071439884) (lf 3506547) (lf 130852622024736) (lf 1225005489071439884)) (node (lf 3288719405) (lf 1144039659006836836) (lf 3288719405) (lf 3288719405)) (node (lf 134155184283796) (lf 9396215820) (lf 134155184283796) (lf 134155184283796)) (node (lf 8389566565) (lf 9395896332) (lf 8389566565) (lf 8389566565))) (node (node (lf 981871590588432522) (lf 105562444922908) (lf 11811815472) (lf 981871590588432522)) (node (lf 8120639541) (lf 1144030862041055260) (lf 8120639541) (lf 8120639541)) (node (lf 105785658228184424664121374) (lf 135800424005664) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 17249050861) (lf 8117306060842591354894) (lf 17249050861) (lf 17249050861))) (node (node (lf 123708011454623) (lf 1144021519011135528) (lf 8707908146763358076998) (lf 123708011454623)) (node (lf 11806208975238511067168) (lf 9372080988917983051816) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 108203214782563847118798886) (lf 13289021510) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3457297) (lf 87970862596116) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1171591) (lf 3211601) (lf 1071941381092147226) (lf 1171591)) (node (lf 1417261) (lf 1116999922857476160) (lf 1417261) (lf 1417261)) (node (lf 7315628109) (lf 8412670170690432434248) (lf 7315628109) (lf 7315628109)) (node (lf 16040911023) (lf 6493974566855176880140) (lf 16040911023) (lf 16040911023))) (node (node (lf 83418980732527781374738436) (lf 3473789) (lf 891802890871013412) (lf 83418980732527781374738436)) (node (lf 11879686313) (lf 1008893184392282140) (lf 11879686313) (lf 11879686313)) (node (lf 6241869851) (lf 1112479277443743758) (lf 6241869851) (lf 6241869851)) (node (lf 9298276040562678857908) (lf 8781641047976964751372) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10478164982626875817996) (lf 139651063988252) (lf 8781641067768174051376) (lf 10478164982626875817996)) (node (lf 9150449853405299277976) (lf 7822194193255813709854) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 70925010329693) (lf 98417297195044) (lf 70925010329693) (lf 70925010329693)) (node (lf 9445881521099733975230) (lf 9530015758) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 29140078370853) (lf 1026927928967725100) (lf 1071984262045827152) (lf 29140078370853)) (node (lf 106115288670369) (lf 9150449846254446313516) (lf 106115288670369) (lf 106115288670369)) (node (lf 66527500755017) (lf 130853897093200) (lf 66527500755017) (lf 66527500755017)) (node (lf 3359007) (lf 8117360107336654782484) (lf 3359007) (lf 3359007)))) (node (node (node (lf 109962438312070) (lf 3162463) (lf 9445471644047699640352) (lf 109962438312070)) (node (lf 15906250925) (lf 963886881576763476) (lf 15906250925) (lf 15906250925)) (node (lf 7449731087) (lf 9150593983432754987092) (lf 7449731087) (lf 7449731087)) (node (lf 140753462198504) (lf 8117306059743079727116) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 10671562903) (lf 878294296514854936) (lf 1062939679261327396) (lf 10671562903)) (node (lf 11363716796102272647188) (lf 900814488306286620) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 53332555817045) (lf 1153057303823384590) (lf 53332555817045) (lf 53332555817045)) (node (lf 9445854497302812360888) (lf 666610815545278478) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 105014166282383) (lf 963877533244899358) (lf 140746078945348) (lf 105014166282383)) (node (lf 16980123829) (lf 9297933724652820332584) (lf 16980123829) (lf 16980123829)) (node (lf 1153045214564941984) (lf 135801497845808) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 141304359002337) (lf 1044913185855504398) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 1026915284316102818) (lf 954870335063883822) (lf 8781650099156684619868) (lf 1026915284316102818)) (node (lf 97926681115943859833552900) (lf 9371900847131911159852) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638241449) (lf 1044956071842349148) (lf 15638241449) (lf 15638241449)) (node (lf 3309867) (lf 999880487445594132) (lf 3309867) (lf 3309867)))) (node (node (node (lf 9961593105864873598982) (lf 3178861) (lf 1062937480237973536) (lf 9961593105864873598982)) (node (lf 97318524477583) (lf 1144031966183538774) (lf 97318524477583) (lf 97318524477583)) (node (lf 14698602707) (lf 806225706555179020) (lf 14698602707) (lf 14698602707)) (node (lf 2056439) (lf 891789696731480076) (lf 2056439) (lf 2056439))) (node (node (lf 88520954929301) (lf 1116999920173121560) (lf 9445732855025110859812) (lf 88520954929301)) (node (lf 1515671) (lf 1116994970222805020) (lf 1515671) (lf 1515671)) (node (lf 139103322218701) (lf 1112477079225761818) (lf 139103322218701) (lf 139103322218701)) (node (lf 17114816699) (lf 6051252710184853962766) (lf 17114816699) (lf 17114816699))) (node (node (lf 2214846493) (lf 878300894658461736) (lf 1153049056546455620) (lf 2214846493)) (node (lf 8523341883) (lf 9371783751342576058408) (lf 8523341883) (lf 8523341883)) (node (lf 107598678076773038304280644) (lf 12013142084) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 9482770506747171569856) (lf 8781695092272004923406) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 15503515783) (lf 1008905281906409524) (lf 15503515783) (lf 15503515783)) (node (lf 1477237857281687620) (lf 8412553062806469427246) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 15906726115) (lf 78074720927756) (lf 15906726115) (lf 15906726115)) (node (lf 3506487) (lf 8117288053041151606810) (lf 3506487) (lf 3506487)))))) (node (node (node (node (node (lf 286725) (lf 3506491) (lf 738675005847797786) (lf 286725)) (node (lf 57727649128485) (lf 1116999922052169780) (lf 57727649128485) (lf 57727649128485)) (node (lf 745551) (lf 9371846805035894243374) (lf 745551) (lf 745551)) (node (lf 68726792478821) (lf 8781289767206029213708) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 7600842271574514024582) (lf 3162479) (lf 8707755003485306273824) (lf 7600842271574514024582)) (node (lf 131403384938639) (lf 1117015865977405536) (lf 131403384938639) (lf 131403384938639)) (node (lf 46734814781461) (lf 806234502648332300) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056403) (lf 1062926485121695756) (lf 2056403) (lf 2056403))) (node (node (lf 12416393365) (lf 86870746972188) (lf 990888681219326000) (lf 12416393365)) (node (lf 1564839) (lf 954873077803057180) (lf 1564839) (lf 1564839)) (node (lf 1135028616763703500) (lf 135800021352474) (lf 1135028616763703500) (lf 1135028616763703500)) (node (lf 70926889492573) (lf 87970459942926) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 2214830105) (lf 900827139132686376) (lf 1062958370958999622) (lf 2214830105)) (node (lf 12953575599) (lf 8412616109902717845544) (lf 12953575599) (lf 12953575599)) (node (lf 134706081079461) (lf 120958292295748) (lf 134706081079461) (lf 134706081079461)) (node (lf 3547567) (lf 693635711039127572) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1409392645) (lf 3211591) (lf 10335322138) (lf 1409392645)) (node (lf 15637749925) (lf 1135014320964337722) (lf 15637749925) (lf 15637749925)) (node (lf 1794187) (lf 8265096213702441074752) (lf 1794187) (lf 1794187)) (node (lf 139104127590605) (lf 6051225687487578062860) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10403094675) (lf 3424633) (lf 8781641058972081029152) (lf 10403094675)) (node (lf 3288703017) (lf 1135043454868357240) (lf 3288703017) (lf 3288703017)) (node (lf 12618104422856248573974) (lf 1112511163147206668) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 7852433461) (lf 1071933684510752780) (lf 7852433461) (lf 7852433461))) (node (node (lf 18143888236557) (lf 116561319460892) (lf 1071953475720052784) (lf 18143888236557)) (node (lf 8120639513) (lf 1135030259721961500) (lf 8120639513) (lf 8120639513)) (node (lf 140202699612375) (lf 990879885126164512) (lf 140202699612375) (lf 140202699612375)) (node (lf 9445872513900345131228) (lf 7305703364793423233038) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1008911880453079192) (lf 837764098019508268) (lf 15838576720) (lf 1008911880453079192)) (node (lf 11806492703664302850080) (lf 9150368781461153497132) (lf 11806492703664302850080) (lf 11806492703664302850080)) (node (lf 131407143526599) (lf 1112516664597741638) (lf 131407143526599) (lf 131407143526599)) (node (lf 3408153) (lf 6493992585651732906004) (lf 3408153) (lf 3408153)))) (node (node (node (lf 11208351879) (lf 3391829) (lf 8560289133987883630618) (lf 11208351879)) (node (lf 7315234853) (lf 954873085252239432) (lf 7315234853) (lf 7315234853)) (node (lf 15906480269) (lf 8412724213885960978504) (lf 15906480269) (lf 15906480269)) (node (lf 9372022478413690945710) (lf 8117288045344570212364) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 117110136316053) (lf 3408255) (lf 1044925280483311652) (lf 117110136316053)) (node (lf 434227) (lf 837761893560287260) (lf 434227) (lf 434227)) (node (lf 14967087323) (lf 891811142040076302) (lf 14967087323) (lf 14967087323)) (node (lf 2040055) (lf 8707908114877520871436) (lf 2040055) (lf 2040055))) (node (node (lf 52229017165839) (lf 783713205909569566) (lf 13288128580) (lf 52229017165839)) (node (lf 12819325083) (lf 9371720695450234617886) (lf 12819325083) (lf 12819325083)) (node (lf 53332555735073) (lf 1112511164757819428) (lf 53332555735073) (lf 53332555735073)) (node (lf 70927023841377) (lf 1152999578522910734) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 88255274378863047984037892) (lf 1135014320024813612) (lf 122060555403356) (lf 88255274378863047984037892)) (node (lf 565315) (lf 8265042159511796252716) (lf 565315) (lf 565315)) (node (lf 57731139051561) (lf 16577691740) (lf 57731139051561) (lf 57731139051561)) (node (lf 3309861) (lf 9932668948) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1155085) (lf 3490145) (lf 8117360113933724549152) (lf 1155085)) (node (lf 15906218125) (lf 1035944475614822484) (lf 15906218125) (lf 15906218125)) (node (lf 14966972559) (lf 9298276022413756923988) (lf 14966972559) (lf 14966972559)) (node (lf 140753327947952) (lf 9445471633052583362572) (lf 140753327947952) (lf 140753327947952))) (node (node (lf 10671546503) (lf 878304192119652376) (lf 127554355527716) (lf 10671546503)) (node (lf 16443154597) (lf 1135001672419213340) (lf 16443154597) (lf 16443154597)) (node (lf 68725987057749) (lf 1112485874916261908) (lf 68725987057749) (lf 68725987057749)) (node (lf 8523849851) (lf 8707529813608332689422) (lf 8523849851) (lf 8523849851))) (node (node (lf 122606218076303) (lf 1035935127282958366) (lf 15972810820) (lf 122606218076303)) (node (lf 138551351525556) (lf 8412499016312405999656) (lf 138551351525556) (lf 138551351525556)) (node (lf 15504023779) (lf 999897535378866224) (lf 15504023779) (lf 15504023779)) (node (lf 141304358772929) (lf 122055320911886) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 3154452519) (lf 1026927929101942830) (lf 8781713156148537688168) (lf 3154452519)) (node (lf 98531217785703672605851654) (lf 8486511174787770613804) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638012073) (lf 1112518865231642718) (lf 15638012073) (lf 15638012073)) (node (lf 3178801) (lf 120956211920916) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 9518817198302440767492) (lf 3408193) (lf 8117306067439661121562) (lf 9518817198302440767492)) (node (lf 10920940896786378440740) (lf 864793392365174842) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1695949) (lf 9298167915131978907694) (lf 1695949) (lf 1695949)) (node (lf 13429720636300764741676) (lf 6051198665889813790732) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 3288604687) (lf 3285391) (lf 1044923081460154400) (lf 3288604687)) (node (lf 1071953480082833550) (lf 1144037463741677664) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 12544308434414017740820) (lf 98415686483980) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1728691) (lf 108861046964236) (lf 1728691) (lf 1728691))) (node (node (lf 32437673631771) (lf 94567328481308) (lf 1071953475719954480) (lf 32437673631771)) (node (lf 2023591) (lf 1117002666804314140) (lf 2023591) (lf 2023591)) (node (lf 69825498701911) (lf 1112511164086730778) (lf 69825498701911) (lf 69825498701911)) (node (lf 14020088513050675347548) (lf 8707583856803861233678) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 53330676293661) (lf 1008913530189774888) (lf 127556637229126) (lf 53330676293661)) (node (lf 12819325087) (lf 8265096200508301541416) (lf 12819325087) (lf 12819325087)) (node (lf 1099005867797004452) (lf 135805256138820) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3244301) (lf 8117261028144852451348) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630683653) (lf 3162443) (lf 891797393983979546) (lf 4630683653)) (node (lf 8560118009301034123428) (lf 963877535526600768) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 5436448837) (lf 9150593972437638709312) (lf 5436448837) (lf 5436448837)) (node (lf 69826438291503) (lf 84671790792716) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1220629) (lf 3539321) (lf 7305703376888051138596) (lf 1220629)) (node (lf 97318524526761) (lf 1144052853146370172) (lf 97318524526761) (lf 97318524526761)) (node (lf 1108007568553951382) (lf 1112518859728715788) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16712114357) (lf 127552744914956) (lf 16712114357) (lf 16712114357))) (node (node (lf 51129237069837) (lf 125353654517788) (lf 127555160834096) (lf 51129237069837)) (node (lf 16711622837) (lf 1135032458745249820) (lf 16711622837) (lf 16711622837)) (node (lf 8265145767599913156766) (lf 1044933530578911264) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 115457138711704186634616894) (lf 8191147080333092323342) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 11208532131) (lf 900827139401121836) (lf 1044956066809086032) (lf 11208532131)) (node (lf 106115691323553) (lf 7822257251347178405932) (lf 106115691323553) (lf 106115691323553)) (node (lf 9076843046387410583718) (lf 120958292295760) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3195163) (lf 8117306064141126238228) (lf 3195163) (lf 3195163)))) (node (node (node (lf 11342651527) (lf 3490135) (lf 738678305187987488) (lf 11342651527)) (node (lf 59926672416781) (lf 1026930672914726979) (lf 59926672416781) (lf 59926672416781)) (node (lf 7449747535) (lf 9150611991234194735176) (lf 7449747535) (lf 7449747535)) (node (lf 17248936169) (lf 8781370831999322030092) (lf 17248936169) (lf 17248936169))) (node (node (lf 116560313360530) (lf 9328680988) (lf 8117459195324550135844) (lf 116560313360530)) (node (lf 1466531) (lf 1026913080728420380) (lf 1466531) (lf 1466531)) (node (lf 14967070931) (lf 12013649934) (lf 14967070931) (lf 14967070931)) (node (lf 2039929) (lf 9445795892225754628108) (lf 2039929) (lf 2039929))) (node (node (lf 86441664369572614550765582) (lf 837756401438113822) (lf 1071965570347876420) (lf 86441664369572614550765582)) (node (lf 12953542837) (lf 6420241649148895789096) (lf 12953542837) (lf 12953542837)) (node (lf 12987084341976316379168) (lf 1071955128611618852) (lf 12987084341976316379168) (lf 12987084341976316379168)) (node (lf 70927023611969) (lf 8560181040999756775438) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 125905424130211) (lf 878300895061114926) (lf 129757271130206) (lf 125905424130211)) (node (lf 1728707) (lf 9298059827641410191404) (lf 1728707) (lf 1728707)) (node (lf 136904835916005) (lf 15838576691) (lf 136904835916005) (lf 136904835916005)) (node (lf 3424553) (lf 1062930883168206868) (lf 3424553) (lf 3424553)))) (node (node (node (lf 11543879818) (lf 3457381) (lf 8781442900588476366880) (lf 11543879818)) (node (lf 7449485359) (lf 1144030866671910996) (lf 7449485359) (lf 7449485359)) (node (lf 6510223433) (lf 9298185957018279116896) (lf 6510223433) (lf 6510223433)) (node (lf 679987) (lf 96766418878476) (lf 679987) (lf 679987))) (node (node (lf 1253401) (lf 954870333587488792) (lf 8191345250811324891172) (lf 1253401)) (node (lf 466967) (lf 954858784151683100) (lf 466967) (lf 466967)) (node (lf 105181121531399715726983244) (lf 135799618797588) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 8523833403) (lf 693632412504244238) (lf 8523833403) (lf 8523833403))) (node (node (lf 8191075032088930599054) (lf 1135014319085289502) (lf 1062970465587003460) (lf 8191075032088930599054)) (node (lf 1564735) (lf 6862999535715749363752) (lf 1564735) (lf 1564735)) (node (lf 1876069) (lf 1062947930162167856) (lf 1876069) (lf 1876069)) (node (lf 17249050849) (lf 140747018862606) (lf 17249050849) (lf 17249050849))) (node (node (lf 11745435815) (lf 1135014320159031342) (lf 11745435815) (lf 11745435815)) (node (lf 8486466154191170060422) (lf 9150611975841031946284) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449976939) (lf 5682236762817187397644) (lf 7449976939) (lf 7449976939)) (node (lf 3473717) (lf 8707854076080038838292) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1597575) (lf 3547567) (lf 792718202181648410) (lf 1597575)) (node (lf 11342766245) (lf 1008908580441292858) (lf 11342766245) (lf 11342766245)) (node (lf 1679499) (lf 9371846808334429126708) (lf 1679499) (lf 1679499)) (node (lf 15906726117) (lf 81373255860236) (lf 15906726117) (lf 15906726117))) (node (node (lf 5436088333) (lf 3359091) (lf 122056528871456) (lf 5436088333)) (node (lf 1450033) (lf 1117018065000661092) (lf 1450033) (lf 1450033)) (node (lf 1098999269653364884) (lf 135799081926668) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8121131109) (lf 8707754992490189996044) (lf 8121131109) (lf 8121131109))) (node (node (lf 10404224882845128286226) (lf 107214463729692) (lf 8191246178216592326704) (lf 10404224882845128286226)) (node (lf 4362543157) (lf 1026937269984591900) (lf 4362543157) (lf 4362543157)) (node (lf 69825364418591) (lf 806241101060374560) (lf 69825364418591) (lf 69825364418591)) (node (lf 16980599005) (lf 7305649321597894688782) (lf 16980599005) (lf 16980599005))) (node (node (lf 6510092321) (lf 1116985074618228776) (lf 8560280150977884684358) (lf 6510092321)) (node (lf 17114325151) (lf 9298167911833444024360) (lf 17114325151) (lf 17114325151)) (node (lf 61029942616135) (lf 140749501890628) (lf 61029942616135) (lf 61029942616135)) (node (lf 3162383) (lf 6493974571253223391252) (lf 3162383) (lf 3162383)))) (node (node (node (lf 2617368583) (lf 3293515) (lf 999883785980477466) (lf 2617368583)) (node (lf 1342130966965370924) (lf 1026927930309902400) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 6241755205) (lf 9372062987713613070400) (lf 6241755205) (lf 6241755205)) (node (lf 17114718443) (lf 8781343810401557757964) (lf 17114718443) (lf 17114718443))) (node (node (lf 46732801155093) (lf 3391869) (lf 8191147092427720228900) (lf 46732801155093)) (node (lf 11879702697) (lf 9371846792941266337816) (lf 11879702697) (lf 11879702697)) (node (lf 1794139) (lf 806225706689396750) (lf 1794139) (lf 1794139)) (node (lf 16443547861) (lf 8191345237617185357836) (lf 16443547861) (lf 16443547861))) (node (node (lf 51129237020685) (lf 136352529055772) (lf 8191345257408394657840) (lf 51129237020685)) (node (lf 12416524441) (lf 6346436652957855711262) (lf 12416524441) (lf 12416524441)) (node (lf 9371950412022486253726) (lf 1112485875990003748) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 140204578824415) (lf 9445525677347623534606) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 1351717) (lf 1008900883859898412) (lf 1044957166320730192) (lf 1351717)) (node (lf 12953460897) (lf 9371783753541599313964) (lf 12953460897) (lf 12953460897)) (node (lf 66527500755045) (lf 135805256138832) (lf 66527500755045) (lf 66527500755045)) (node (lf 3326235) (lf 7305703368091958116372) (lf 3326235) (lf 3326235)))) (node (node (node (lf 11275534470) (lf 3277149) (lf 8560027928508030550048) (lf 11275534470)) (node (lf 97318390243469) (lf 1135017070347386952) (lf 97318390243469) (lf 97318390243469)) (node (lf 5302181903) (lf 9372062992111659581512) (lf 5302181903) (lf 5302181903)) (node (lf 15906709681) (lf 7305649320498383061004) (lf 15906709681) (lf 15906709681))) (node (node (lf 5838675991) (lf 107212584484888) (lf 990882084149657636) (lf 5838675991)) (node (lf 11363716797751741530148) (lf 783720896249823260) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 16846119067) (lf 1112516660839645198) (lf 16846119067) (lf 16846119067)) (node (lf 13872496543863466164280) (lf 6051198666989325418510) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 122606352326811) (lf 900806796221415454) (lf 127550328799300) (lf 122606352326811)) (node (lf 16980074677) (lf 7895981175048344272936) (lf 16980074677) (lf 16980074677)) (node (lf 141302345474209) (lf 891811144321777712) (lf 141302345474209) (lf 141302345474209)) (node (lf 70926620958785) (lf 9530114062) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 125906229469349) (lf 878307492130979886) (lf 130857722298476) (lf 125906229469349)) (node (lf 97926681115943860034904130) (lf 8412670155297269645356) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 136904835915945) (lf 17181892736) (lf 136904835915945) (lf 136904835915945)) (node (lf 3195179) (lf 8707754996888236507156) (lf 3195179) (lf 3195179)))) (node (node (node (lf 3154239495) (lf 3457383) (lf 990879885126303776) (lf 3154239495)) (node (lf 3154436111) (lf 1035945575126450262) (lf 3154436111) (lf 3154436111)) (node (lf 102157552558725185994768402) (lf 12013461584) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2007267) (lf 8707655913298387664908) (lf 2007267) (lf 2007267))) (node (node (lf 1261038683667218452) (lf 1026927927625547800) (lf 8560289139485441769508) (lf 1261038683667218452)) (node (lf 1515699) (lf 1135002771930857500) (lf 1515699) (lf 1515699)) (node (lf 123709890978005) (lf 1062947928283119636) (lf 123709890978005) (lf 123709890978005)) (node (lf 16980599003) (lf 8707556835206096961550) (lf 16980599003) (lf 16980599003))) (node (node (lf 8191210140077751713934) (lf 878296496611885096) (lf 1153043558988234820) (lf 8191210140077751713934)) (node (lf 8523358271) (lf 8264979106917989695528) (lf 8523358271) (lf 8523358271)) (node (lf 64328745918533) (lf 108863664209988) (lf 64328745918533) (lf 64328745918533)) (node (lf 17249018049) (lf 9445723835731228196878) (lf 17249018049) (lf 17249018049))) (node (node (lf 15503515811) (lf 900827139937992756) (lf 15503515811) (lf 15503515811)) (node (lf 57729259987013) (lf 9372062976718496792620) (lf 57729259987013) (lf 57729259987013)) (node (lf 876643) (lf 639588117464072204) (lf 876643) (lf 876643)) (node (lf 3408183) (lf 6051252716781923729434) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1335443) (lf 3260741) (lf 8560081968405024210970) (lf 1335443)) (node (lf 101716705222821) (lf 1035935129162006586) (lf 101716705222821) (lf 101716705222821)) (node (lf 1695883) (lf 9298167921729048674362) (lf 1695883) (lf 1695883)) (node (lf 15906676941) (lf 8707529812508821061644) (lf 15906676941) (lf 15906676941))) (node (node (lf 1225023082331373582) (lf 3539315) (lf 140748226822176) (lf 1225023082331373582)) (node (lf 35737416622121) (lf 1144039662764933220) (lf 35737416622121) (lf 35737416622121)) (node (lf 1761367) (lf 16577036300) (lf 1761367) (lf 1761367)) (node (lf 8389566549) (lf 990868890010124300) (lf 8389566549) (lf 8389566549))) (node (node (lf 981886983952621706) (lf 107215269134364) (lf 990888681219424304) (lf 981886983952621706)) (node (lf 4362543145) (lf 1008923970718318620) (lf 4362543145) (lf 4362543145)) (node (lf 140202833862875) (lf 891811143248035872) (lf 140202833862875) (lf 140202833862875)) (node (lf 17249050845) (lf 8560027918612425900046) (lf 17249050845) (lf 17249050845))) (node (node (lf 123708011454617) (lf 783720902490964012) (lf 8781695123058330501190) (lf 123708011454617)) (node (lf 11806492703664705568816) (lf 6862972516317008347180) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 108203214755541699262988326) (lf 16577511494) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3178773) (lf 8117288049742616723476) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1237127) (lf 3244369) (lf 120956614574106) (lf 1237127)) (node (lf 3288703013) (lf 1135012668542779456) (lf 3288703013) (lf 3288703013)) (node (lf 6241755149) (lf 8486457146985404858440) (lf 6241755149) (lf 6241755149)) (node (lf 17114718415) (lf 720652910756888588) (lf 17114718415) (lf 17114718415))) (node (node (lf 83418980840614172431630340) (lf 3506557) (lf 90165322743844) (lf 83418980840614172431630340)) (node (lf 12953460909) (lf 1116979577059786780) (lf 12953460909) (lf 12953460909)) (node (lf 6376087579) (lf 806241099852414990) (lf 6376087579) (lf 6376087579)) (node (lf 991351) (lf 9445723834631716569100) (lf 991351) (lf 991351))) (node (node (lf 10478164982626875768844) (lf 756691608145297438) (lf 8560289146082511536176) (lf 10478164982626875768844)) (node (lf 1531963) (lf 7895981169550786134046) (lf 1531963) (lf 1531963)) (node (lf 53332690051105) (lf 135800692539428) (lf 53332690051105) (lf 53332690051105)) (node (lf 9445881518900173848766) (lf 990869989521653774) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 55528357437477) (lf 1035935128222482476) (lf 1153049056546455632) (lf 55528357437477)) (node (lf 141300197695649) (lf 9298023798844391161900) (lf 141300197695649) (lf 141300197695649)) (node (lf 66527500754985) (lf 135805658841168) (lf 66527500754985) (lf 66527500754985)) (node (lf 3490079) (lf 8560081965106489327636) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13423149208) (lf 3211615) (lf 792721499911225376) (lf 13423149208)) (node (lf 130304007577741) (lf 1008922874092453972) (lf 130304007577741) (lf 130304007577741)) (node (lf 14966972615) (lf 9298167936022699835476) (lf 14966972615) (lf 14966972615)) (node (lf 1153052362330144944) (lf 8191093036038052151308) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 10268893319) (lf 774702708119928856) (lf 1071946878650286116) (lf 10268893319)) (node (lf 12416622757) (lf 954857684640038940) (lf 12416622757) (lf 12416622757)) (node (lf 68725987057755) (lf 1112477078823108628) (lf 68725987057755) (lf 68725987057755)) (node (lf 1153058410315284664) (lf 81373390077966) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 122606352326799) (lf 1008893187278503966) (lf 14764703812) (lf 122606352326799)) (node (lf 16980123821) (lf 9371720700947792756776) (lf 16980123821) (lf 16980123821)) (node (lf 140752589668512) (lf 12013928496) (lf 140752589668512) (lf 140752589668512)) (node (lf 141304359002305) (lf 1062927584633421838) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 1026919682362613922) (lf 963877534318641198) (lf 9445732885811436437596) (lf 1026919682362613922)) (node (lf 1630279) (lf 8265105209906579554348) (lf 1630279) (lf 1630279)) (node (lf 136904835899593) (lf 1112516666074136668) (lf 136904835899593) (lf 136904835899593)) (node (lf 3326251) (lf 1044916484390387732) (lf 3326251) (lf 3326251)))) (node (node (node (lf 783713206178758790) (lf 3195245) (lf 1071944679626932256) (lf 783713206178758790)) (node (lf 131403519221927) (lf 1026943869671735392) (lf 131403519221927) (lf 131403519221927)) (node (lf 14430134419) (lf 1112470481216372748) (lf 14430134419) (lf 14430134419)) (node (lf 2023651) (lf 76971183210508) (lf 2023651) (lf 2023651))) (node (node (lf 10268893333) (lf 1134990678310223896) (lf 8781695104366632828964) (lf 10268893333)) (node (lf 2023609) (lf 1135009369000722460) (lf 2023609) (lf 2023609)) (node (lf 9298167940976811344076) (lf 806234503587856410) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 16846119099) (lf 6493974567954688507918) (lf 16846119099) (lf 16846119099))) (node (node (lf 35736342749213) (lf 878304193193394216) (lf 13288210502) (lf 35736342749213)) (node (lf 4228243487) (lf 8265006128515753967656) (lf 4228243487) (lf 4228243487)) (node (lf 107598678076773038304280612) (lf 16576544836) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3162371) (lf 9445777878926756741134) (lf 3162371) (lf 3162371))) (node (node (lf 8486285992611741450374) (lf 1008913530995081268) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1477237857751474246) (lf 9150422825756193669166) (lf 1477237857751474246) (lf 1477237857751474246)) (node (lf 16846266603) (lf 8117206980551277395980) (lf 16846266603) (lf 16846266603)) (node (lf 3522871) (lf 8560009910810986151962) (lf 3522871) (lf 3522871)))))) (node (node (node (node (node (lf 286727) (lf 3522875) (lf 7305649328194964455450) (lf 286727)) (node (lf 57728185999397) (lf 1135006071473012788) (lf 57728185999397) (lf 57728185999397)) (node (lf 876623) (lf 8265096203806836424750) (lf 876623) (lf 876623)) (node (lf 68726792429613) (lf 9445372553860781031436) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 2214715405) (lf 3211631) (lf 8781541979780278698016) (lf 2214715405)) (node (lf 131404458745999) (lf 1135030260728823904) (lf 131404458745999) (lf 131404458745999)) (node (lf 51132995510293) (lf 1112479277309526028) (lf 51132995510293) (lf 51132995510293)) (node (lf 2056371) (lf 1071933684510654476) (lf 2056371) (lf 2056371))) (node (node (lf 12416458905) (lf 107212987154460) (lf 999895880608284720) (lf 12416458905)) (node (lf 1564823) (lf 1008916274136809500) (lf 1564823) (lf 1564823)) (node (lf 1135030266232471756) (lf 98416626106394) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 14020102025499227619436) (lf 8117288046444081840142) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 35736342732825) (lf 954870334661230632) (lf 1071965570347958342) (lf 35736342732825)) (node (lf 12953575583) (lf 8486403086197690269736) (lf 12953575583) (lf 12953575583)) (node (lf 1099008067021611234) (lf 122057803939908) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 3383707) (lf 7305604288900155785236) (lf 3383707) (lf 3383707)))) (node (node (node (lf 2483134469) (lf 3227975) (lf 990876586591420442) (lf 2483134469)) (node (lf 12416589993) (lf 1144021520219095098) (lf 12416589993) (lf 12416589993)) (node (lf 1925259) (lf 8412670166292385923136) (lf 1925259) (lf 1925259)) (node (lf 139104127590573) (lf 6493947545257412608012) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 14161191059) (lf 3449251) (lf 9445723845626832846880) (lf 14161191059)) (node (lf 4362477613) (lf 1135043458626453624) (lf 4362477613) (lf 4362477613)) (node (lf 122609976631495) (lf 1044933529236733964) (lf 122609976631495) (lf 122609976631495)) (node (lf 16980582645) (lf 1152998479011381260) (lf 16980582645) (lf 16980582645))) (node (node (lf 51129505521691) (lf 117660831105052) (lf 1153018270220681264) (lf 51129505521691)) (node (lf 12953526453) (lf 1144037459110920220) (lf 12953526453) (lf 12953526453)) (node (lf 122610245099679) (lf 1112510064977739808) (lf 122610245099679) (lf 122610245099679)) (node (lf 2089087) (lf 792711605111881742) (lf 2089087) (lf 2089087))) (node (node (lf 123158188531864) (lf 878304193461829676) (lf 15972810832) (lf 123158188531864)) (node (lf 12953575601) (lf 9297942734051098345516) (lf 12953575601) (lf 12953575601)) (node (lf 131407143297191) (lf 1112518863621029958) (lf 131407143297191) (lf 131407143297191)) (node (lf 3424537) (lf 738671707312914452) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13355835527) (lf 3490133) (lf 6493992592248802672672) (lf 13355835527)) (node (lf 7315234829) (lf 963880284506996808) (lf 7315234829) (lf 7315234829)) (node (lf 1695823) (lf 9298167929425630068808) (lf 1695823) (lf 1695823)) (node (lf 16040960233) (lf 8191075021639542636556) (lf 16040960233) (lf 16040960233))) (node (node (lf 98966248267922) (lf 3441023) (lf 1062939679261229092) (lf 98966248267922)) (node (lf 483379) (lf 900812289282998300) (lf 483379) (lf 483379)) (node (lf 14832853203) (lf 1112497969141694478) (lf 14832853203) (lf 14832853203)) (node (lf 2089207) (lf 8781695091172493295628) (lf 2089207) (lf 2089207))) (node (node (lf 52228882915343) (lf 878297595452440606) (lf 990900775847247940) (lf 52228882915343)) (node (lf 16845889723) (lf 9371846796239801221150) (lf 16845889723) (lf 16845889723)) (node (lf 70925010313249) (lf 1044933530847346724) (lf 70925010313249) (lf 70925010313249)) (node (lf 70927023841345) (lf 891790796914212878) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 88255274414894044026257412) (lf 1144008872681259052) (lf 129757136912476) (lf 88255274414894044026257412)) (node (lf 581699) (lf 8412616112101741101100) (lf 581699) (lf 581699)) (node (lf 66527500509225) (lf 16577708126) (lf 66527500509225) (lf 66527500509225)) (node (lf 3326245) (lf 990873288056537108) (lf 3326245) (lf 3326245)))) (node (node (node (lf 3020136461) (lf 3514795) (lf 8191147090228696973344) (lf 3020136461)) (node (lf 1062946280693858444) (lf 1117009268907638868) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16040714383) (lf 9372081013107238862932) (lf 16040714383) (lf 16040714383)) (node (lf 1007733) (lf 792710504794947596) (lf 1007733) (lf 1007733))) (node (node (lf 14429708439) (lf 864774700667502616) (lf 129753378816036) (lf 14429708439)) (node (lf 16443154581) (lf 1144008871808172060) (lf 16443154581) (lf 16443154581)) (node (lf 53332555767837) (lf 98416223354900) (lf 53332555767837) (lf 53332555767837)) (node (lf 8389615723) (lf 9445399576558056931342) (lf 8389615723) (lf 8389615723))) (node (node (lf 122606218043535) (lf 1116979578335592478) (lf 17180917828) (lf 122606218043535)) (node (lf 138551351525548) (lf 9150368779262130241576) (lf 138551351525548) (lf 138551351525548)) (node (lf 15369789603) (lf 1112511165563125808) (lf 15369789603) (lf 15369789603)) (node (lf 17249050873) (lf 127552879132686) (lf 17249050873) (lf 17249050873))) (node (node (lf 6912548903) (lf 1035935128356700206) (lf 6912548903) (lf 6912548903)) (node (lf 127008023044231) (lf 9150593961442522431532) (lf 127008023044231) (lf 127008023044231)) (node (lf 136904835670185) (lf 1071984266676387944) (lf 136904835670185) (lf 136904835670185)) (node (lf 3375413) (lf 129752305074196) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1138823) (lf 3440961) (lf 8707601877799440515098) (lf 1138823)) (node (lf 10920940896786848227366) (lf 878307492936286266) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 1679555) (lf 8486529190285791756334) (lf 1679555) (lf 1679555)) (node (lf 13429788191944845393964) (lf 6493920523659648335884) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 5436088335) (lf 3309935) (lf 1062937480238071840) (lf 5436088335)) (node (lf 1071961176731410574) (lf 1035953267949748324) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 134705007206549) (lf 135799081828364) (lf 134705007206549) (lf 134705007206549)) (node (lf 9224480056518695862450) (lf 8117459182130410602508) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 50031738724379) (lf 107213926793244) (lf 891809488611885104) (lf 50031738724379)) (node (lf 2023575) (lf 1135017065582231580) (lf 2023575) (lf 2023575)) (node (lf 53332690001951) (lf 1044933530176258074) (lf 53332690001951) (lf 53332690001951)) (node (lf 14020102025498824900700) (lf 8781370833098833657870) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 4362346521) (lf 1026913083346157608) (lf 129755660517446) (lf 4362346521)) (node (lf 17114325179) (lf 8412670153098246389800) (lf 17114325179) (lf 17114325179)) (node (lf 1099008066820260004) (lf 129754385449028) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3260685) (lf 8559982885914686996500) (lf 3260685) (lf 3260685)))) (node (node (node (lf 4630814725) (lf 3195211) (lf 108861986488346) (lf 4630814725)) (node (lf 3959808045) (lf 1008911878976176192) (lf 3959808045) (lf 3959808045)) (node (lf 6241787981) (lf 9298167925027583557696) (lf 6241787981) (lf 6241787981)) (node (lf 13503584176538450182222) (lf 8117261023746805940236) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 29139004465171) (lf 3187075) (lf 792723699739787300) (lf 29139004465171)) (node (lf 106114751783085) (lf 1144052856904466556) (lf 106114751783085) (lf 106114751783085)) (node (lf 1108003719927611542) (lf 1071955127001006092) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16980549861) (lf 129751768203276) (lf 16980549861) (lf 16980549861))) (node (node (lf 18143888187405) (lf 125357412614172) (lf 129754184122416) (lf 18143888187405)) (node (lf 12953526441) (lf 1117019159478976540) (lf 12953526441) (lf 12953526441)) (node (lf 9371954918371161194654) (lf 1112516662047604768) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 115457101795695841518534718) (lf 8560081961807954444302) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 15235063971) (lf 954857688331354156) (lf 1062970465587003472) (lf 15235063971)) (node (lf 141300197744801) (lf 8412553061706957799468) (lf 141300197744801) (lf 141300197744801)) (node (lf 9076870068535266164902) (lf 122057803939920) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3244315) (lf 8191093040436098662420) (lf 3244315) (lf 3244315)))) (node (node (node (lf 13490135175) (lf 3490139) (lf 90170691190816) (lf 13490135175)) (node (lf 59926403915789) (lf 1026930679290298440) (lf 59926403915789) (lf 59926403915789)) (node (lf 5436465167) (lf 9371972920119112007752) (lf 5436465167) (lf 5436465167)) (node (lf 16040927409) (lf 9445453618654073847820) (lf 16040927409) (lf 16040927409))) (node (node (lf 116560313385109) (lf 86870747275294) (lf 8560181053094384680996) (lf 116560313385109)) (node (lf 1466515) (lf 1035920280117379100) (lf 1466515) (lf 1466515)) (node (lf 16846151899) (lf 990890333842407438) (lf 16846151899) (lf 16846151899)) (node (lf 13872528070710259515496) (lf 9445804899425009385484) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 88521357615255) (lf 878304192522305566) (lf 655428) (lf 88521357615255)) (node (lf 12953542829) (lf 6862963506918730334248) (lf 12953542829) (lf 12953542829)) (node (lf 141302345490653) (lf 1112519960850972708) (lf 141302345490653) (lf 141302345490653)) (node (lf 70926889590881) (lf 8707754993589701623822) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 125906229436579) (lf 837765197531136046) (lf 130856782774366) (lf 125906229436579)) (node (lf 1859779) (lf 9371846803936382615596) (lf 1859779) (lf 1859779)) (node (lf 16712016103) (lf 15839158380) (lf 16712016103) (lf 16712016103)) (node (lf 3457321) (lf 891794095449096212) (lf 3457321) (lf 3457321)))) (node (node (node (lf 13691363466) (lf 3539301) (lf 891800691847757856) (lf 13691363466)) (node (lf 26941189316623) (lf 1008923977362178134) (lf 26941189316623) (lf 26941189316623)) (node (lf 12396644407632502292552) (lf 9298276029010826690656) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 111830139851395718072385586) (lf 8117360102938608271372) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10330428900450345598996) (lf 1008889888743620632) (lf 8560280132286187012132) (lf 10330428900450345598996)) (node (lf 516119) (lf 1008901980485435420) (lf 516119) (lf 516119)) (node (lf 105180088500219139439820828) (lf 1112511163684077588) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 8255135803) (lf 693632413309550606) (lf 8255135803) (lf 8255135803))) (node (node (lf 8191210140627843104918) (lf 1144001176099864606) (lf 1071977664975962180) (lf 8191210140627843104918)) (node (lf 4362592315) (lf 7084360464600666636328) (lf 4362592315) (lf 4362592315)) (node (lf 59930430971973) (lf 1112518862144634928) (lf 59930430971973) (lf 59930430971973)) (node (lf 17249050817) (lf 8191345238716696985614) (lf 17249050817) (lf 17249050817))) (node (node (lf 11342766215) (lf 1144021519413788718) (lf 11342766215) (lf 11342766215)) (node (lf 8486466157489704943750) (lf 9298185928430976794668) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8255283307) (lf 5903597691702104670220) (lf 8255283307) (lf 8255283307)) (node (lf 3506485) (lf 9445723839029763080212) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1204363) (lf 3178821) (lf 96767358402586) (lf 1204363)) (node (lf 128104447402149) (lf 1008913531397734458) (lf 128104447402149) (lf 128104447402149)) (node (lf 1695939) (lf 9371846811632964010042) (lf 1695939) (lf 1695939)) (node (lf 16980484331) (lf 8117234002149041668108) (lf 16980484331) (lf 16980484331))) (node (node (lf 5436219405) (lf 3391859) (lf 127554087092256) (lf 5436219405)) (node (lf 26941189365801) (lf 1135032459752079460) (lf 26941189365801) (lf 26941189365801)) (node (lf 134154714497172) (lf 9395658764) (lf 134154714497172) (lf 134154714497172)) (node (lf 8121131093) (lf 8781541968785162420236) (lf 8121131093) (lf 8121131093))) (node (node (lf 10404368998033204142098) (lf 102263909990428) (lf 8560181059691454447664) (lf 10404368998033204142098)) (node (lf 3825639465) (lf 1117009263874179100) (lf 3825639465) (lf 3825639465)) (node (lf 69825364353055) (lf 1112485875721568288) (lf 69825364353055) (lf 69825364353055)) (node (lf 17249050869) (lf 738668409583337486) (lf 17249050869) (lf 17249050869))) (node (node (lf 106113677910169) (lf 1116999921246863400) (lf 8560289158177139441734) (lf 106113677910169)) (node (lf 1581121) (lf 9298275998224501112872) (lf 1581121) (lf 1581121)) (node (lf 61029808365639) (lf 108863664291910) (lf 61029808365639) (lf 61029808365639)) (node (lf 3211535) (lf 720657308803399700) (lf 3211535) (lf 3211535)))) (node (node (node (lf 4764852231) (lf 3342667) (lf 1044919782925271066) (lf 4764852231)) (node (lf 1342130966965354530) (lf 1035935129564659776) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 7315497029) (lf 9372081002112122585152) (lf 7315497029) (lf 7315497029)) (node (lf 16040943791) (lf 9445426597056309575692) (lf 16040943791) (lf 16040943791))) (node (node (lf 46732801187861) (lf 3416479) (lf 8707655926492527198244) (lf 46732801187861)) (node (lf 12953460911) (lf 774706000279355420) (lf 12953460911) (lf 12953460911)) (node (lf 6376104027) (lf 806232303759261710) (lf 6376104027) (lf 6376104027)) (node (lf 16443547829) (lf 8560280119092047478796) (lf 16443547829) (lf 16443547829))) (node (node (lf 10477894764999764770828) (lf 138547794247708) (lf 8560280138883256778800) (lf 10477894764999764770828)) (node (lf 16711622825) (lf 6420223629252828135454) (lf 16711622825) (lf 16711622825)) (node (lf 1843297) (lf 98417297096740) (lf 1843297) (lf 1843297)) (node (lf 140203773386943) (lf 891790796243107854) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 29139809902627) (lf 1008913530458210348) (lf 1071978764487606352) (lf 29139809902627)) (node (lf 17248559281) (lf 7379562415175108132908) (lf 17248559281) (lf 17248559281)) (node (lf 57731273498697) (lf 129754385449040) (lf 57731273498697) (lf 57731273498697)) (node (lf 3391773) (lf 792714903646765076) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13423018118) (lf 3293533) (lf 8707601881097975398432) (lf 13423018118)) (node (lf 130304007577765) (lf 1144024264971190339) (lf 130304007577765) (lf 130304007577765)) (node (lf 7449862223) (lf 9372081006510169096264) (lf 7449862223) (lf 7449862223)) (node (lf 17248919729) (lf 738667310071709708) (lf 17248919729) (lf 17248919729))) (node (node (lf 5838725143) (lf 711652313336627224) (lf 999889283538616356) (lf 5838725143)) (node (lf 11363716797751741530132) (lf 837764092583575580) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 9224371956933029675162) (lf 1062947927880466446) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 13872528070710259417144) (lf 6493920524759159963662) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 88521357582479) (lf 900827138461597726) (lf 129749620490308) (lf 88521357582479)) (node (lf 16980074669) (lf 8264916056523206393896) (lf 16980074669) (lf 16980074669)) (node (lf 140752589668572) (lf 1112497971423395888) (lf 140752589668572) (lf 140752589668572)) (node (lf 141304359002361) (lf 990869989521752078) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 125906229502117) (lf 900827139535339566) (lf 140753327095916) (lf 125906229502117)) (node (lf 97926090784102505085681668) (lf 9150539918246993887276) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16712016101) (lf 999920075568562268) (lf 16712016101) (lf 16712016101)) (node (lf 3244331) (lf 9932767252) (lf 3244331) (lf 3244331)))) (node (node (node (lf 3154370575) (lf 3539303) (lf 999887084515262496) (lf 3154370575)) (node (lf 7449468943) (lf 1117010368419266646) (lf 7449468943) (lf 7449468943)) (node (lf 14430150867) (lf 806222408020246540) (lf 14430150867) (lf 14430150867)) (node (lf 2007251) (lf 8781442889593360089100) (lf 2007251) (lf 2007251))) (node (node (lf 1261038684137005078) (lf 1035935126880305176) (lf 8707863092075386617892) (lf 1261038684137005078)) (node (lf 1564857) (lf 1144009971319816220) (lf 1564857) (lf 1564857)) (node (lf 123709890928845) (lf 1112518860265586708) (lf 123709890928845) (lf 123709890928845)) (node (lf 16980598971) (lf 8781343811501069385742) (lf 16980598971) (lf 16980598971))) (node (node (lf 1318945) (lf 783718703467708456) (lf 1062977062656868420) (lf 1318945)) (node (lf 4228341807) (lf 9150422822457658785832) (lf 4228341807) (lf 4228341807)) (node (lf 59930162274341) (lf 135802974158916) (lf 59930162274341) (lf 59930162274341)) (node (lf 141303956119745) (lf 8560289127390813863950) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 11745419399) (lf 954870335466537012) (lf 11745419399) (lf 11745419399)) (node (lf 57729796874311) (lf 9372080991117006307372) (lf 57729796874311) (lf 57729796874311)) (node (lf 1007723) (lf 7305550241306580729868) (lf 1007723) (lf 1007723)) (node (lf 3424567) (lf 6493974574551758274586) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1597587) (lf 3293509) (lf 8781442897289941483546) (lf 1597587)) (node (lf 11879653541) (lf 1116994971498381370) (lf 11879653541) (lf 11879653541)) (node (lf 1794243) (lf 7822320312737077985344) (lf 1794243) (lf 1794243)) (node (lf 15906676909) (lf 8781316788803793485836) (lf 15906676909) (lf 15906676909))) (node (node (lf 1204243) (lf 3252619) (lf 8191345248612301635616) (lf 1204243)) (node (lf 3288719401) (lf 1117019164512288870) (lf 3288719401) (lf 3288719401)) (node (lf 52232641470535) (lf 990890333708189708) (lf 52232641470535) (lf 52232641470535)) (node (lf 8389566517) (lf 999876089399083020) (lf 8389566517) (lf 8389566517))) (node (node (lf 981886983751221386) (lf 109960491499548) (lf 999895880608383024) (lf 981886983751221386)) (node (lf 4362543129) (lf 1144031961552699420) (lf 4362543129) (lf 4362543129)) (node (lf 140202833862871) (lf 1112497970349654048) (lf 140202833862871) (lf 140202833862871)) (node (lf 16980549869) (lf 8707601871202370748430) (lf 16980549869) (lf 16980549869))) (node (node (lf 105563922088088) (lf 878297596391964716) (lf 14764703824) (lf 105563922088088)) (node (lf 11806492703664705568800) (lf 7379481350381815316524) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 131407277777095) (lf 999907980940656710) (lf 131407277777095) (lf 131407277777095)) (node (lf 3195157) (lf 8560009907512451268628) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1368199) (lf 3260753) (lf 122056126218266) (lf 1368199)) (node (lf 3288702989) (lf 1135014321366990912) (lf 3288702989) (lf 3288702989)) (node (lf 7315496973) (lf 9298113886230101524552) (lf 7315496973) (lf 7315496973)) (node (lf 17114718383) (lf 7305631306099873546252) (lf 17114718383) (lf 17114718383))) (node (node (lf 83418980840616371454885892) (lf 3539325) (lf 11006410788) (lf 83418980840616371454885892)) (node (lf 12953460905) (lf 1144001175226662940) (lf 12953460905) (lf 12953460905)) (node (lf 6107586587) (lf 1112485874513608718) (lf 6107586587) (lf 6107586587)) (node (lf 1040503) (lf 8560289126291302236172) (lf 1040503) (lf 1040503))) (node (node (lf 1302559) (lf 878294296917508126) (lf 8707908134668730171440) (lf 1302559)) (node (lf 4228341787) (lf 8264916051025648255006) (lf 4228341787) (lf 4228341787)) (node (lf 70925010329681) (lf 16577232932) (lf 70925010329681) (lf 70925010329681)) (node (lf 9408965512754617893054) (lf 1044913185855406094) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 55528894308389) (lf 1116987274916986924) (lf 1071986461069115472) (lf 55528894308389)) (node (lf 141300197630113) (lf 9371810775139363586092) (lf 141300197630113) (lf 141300197630113)) (node (lf 57731273269289) (lf 140749501890640) (lf 57731273269289) (lf 57731273269289)) (node (lf 3178789) (lf 8781442893991406600212) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1155211) (lf 3277151) (lf 7305703374689027883040) (lf 1155211)) (node (lf 11611185293) (lf 1008922877850550356) (lf 11611185293) (lf 11611185293)) (node (lf 16040714439) (lf 9371954912317672259668) (lf 16040714439) (lf 16040714439)) (node (lf 130857723297968) (lf 8560027917512914272268) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 14429659287) (lf 878296495538143256) (lf 1153011673150914596) (lf 14429659287)) (node (lf 12416622741) (lf 1008900880973791260) (lf 12416622741) (lf 12416622741)) (node (lf 53332555816989) (lf 806234503185203220) (lf 53332555816989) (lf 53332555816989)) (node (lf 1121531563521933496) (lf 8117234003248553295886) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 122608365609119) (lf 1008913529518686238) (lf 14898937924) (lf 122608365609119)) (node (lf 16980025517) (lf 6862972514117985091624) (lf 16980025517) (lf 16980025517)) (node (lf 140752589652128) (lf 16577331248) (lf 140752589652128) (lf 140752589652128)) (node (lf 17249067257) (lf 1071934784022380558) (lf 17249067257) (lf 17249067257))) (node (node (lf 1026919682631049378) (lf 1008901983371526190) (lf 8707908158857985982556) (lf 1026919682631049378)) (node (lf 56630687899719) (lf 9150548925446248644652) (lf 56630687899719) (lf 56630687899719)) (node (lf 136904835899561) (lf 1112518865097424988) (lf 136904835899561) (lf 136904835899561)) (node (lf 3457325) (lf 1062930883168305172) (lf 3457325) (lf 3457325)))) (node (node (node (lf 927828394254614662) (lf 3244397) (lf 891800692518862880) (lf 927828394254614662)) (node (lf 105015240155279) (lf 1026943873429831776) (lf 105015240155279) (lf 105015240155279)) (node (lf 14698569875) (lf 1112473779751305228) (lf 14698569875) (lf 14698569875)) (node (lf 2023635) (lf 9395798028) (lf 2023635) (lf 2023635))) (node (node (lf 10805780631) (lf 1135014318682636312) (lf 891809487940780080) (lf 10805780631)) (node (lf 1564851) (lf 1144016568389681180) (lf 1564851) (lf 1564851)) (node (lf 1008927827197329612) (lf 1112479278249050138) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 9372081034554964132026) (lf 720654010268516366) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 35736342749209) (lf 864783496760524840) (lf 990900775847329862) (lf 35736342749209)) (node (lf 8523341871) (lf 9150449844055423057960) (lf 8523341871) (lf 8523341871)) (node (lf 107598678058756990325784612) (lf 557107) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3293443) (lf 9445804900524521013262) (lf 3293443) (lf 3293443))) (node (node (lf 1384489) (lf 1026919680415924276) (lf 1384489) (lf 1384489)) (node (lf 15638012103) (lf 8265006131814288850990) (lf 15638012103) (lf 15638012103)) (node (lf 16846282987) (lf 8190993956846249820172) (lf 16846282987) (lf 16846282987)) (node (lf 3359035) (lf 8707583863400931000346) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 548871) (lf 3350935) (lf 738675006653104154) (lf 548871)) (node (lf 10920724719606218145828) (lf 1135014320561684532) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 876635) (lf 8412670156396781273134) (lf 876635) (lf 876635)) (node (lf 13429788191944845590604) (lf 5682263784414951669772) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 3288457229) (lf 3244399) (lf 10738073632) (lf 3288457229)) (node (lf 855780697969049742) (lf 1135030264486920288) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 64327135043605) (lf 806241099718197260) (lf 64327135043605) (lf 64327135043605)) (node (lf 1859795) (lf 1152998479011282956) (lf 1859795) (lf 1859795))) (node (node (lf 828750302635278484) (lf 92368305192988) (lf 1044931877553078320) (lf 828750302635278484)) (node (lf 2023615) (lf 1026930672914726940) (lf 2023615) (lf 2023615)) (node (lf 1826911) (lf 84670381948954) (lf 1826911) (lf 1826911)) (node (lf 14020102025499227619420) (lf 8191075022739054264334) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 4362346525) (lf 963877533915988008) (lf 120959567364166) (lf 4362346525)) (node (lf 17114341567) (lf 9150485872852442087464) (lf 17114341567) (lf 17114341567)) (node (lf 9003074085041039229092) (lf 135804584968260) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3178765) (lf 693635711844433940) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4630618117) (lf 3293511) (lf 999883785980379162) (lf 4630618117)) (node (lf 15637815465) (lf 900827140743299136) (lf 15637815465) (lf 15637815465)) (node (lf 8634058124478226382986) (lf 9298113881832055013440) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 9298226494919463764140) (lf 693631312992616460) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10403111059) (lf 3473785) (lf 9445732852826087604256) (lf 10403111059)) (node (lf 4362477609) (lf 1144050654123114616) (lf 4362477609) (lf 4362477609)) (node (lf 122609976533143) (lf 1112516660705427468) (lf 122609976533143) (lf 122609976533143)) (node (lf 16712114405) (lf 120955675049996) (lf 16712114405) (lf 16712114405))) (node (node (lf 15944730714125) (lf 123154631229468) (lf 120958090969136) (lf 15944730714125)) (node (lf 12416622761) (lf 1035953265466703900) (lf 12416622761) (lf 12416622761)) (node (lf 140202699579551) (lf 999887084515123232) (lf 140202699579551) (lf 140202699579551)) (node (lf 70927023726687) (lf 96766553096206) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 1335331) (lf 864785695783780396) (lf 17180917840) (lf 1335331)) (node (lf 12953575585) (lf 9371729710346070769708) (lf 12953575585) (lf 12953575585)) (node (lf 9076870068535266394310) (lf 1466448) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3490073) (lf 738671708118220820) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13355901063) (lf 3359063) (lf 738678304382681120) (lf 13355901063)) (node (lf 26941055082509) (lf 1008916280780783688) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436465223) (lf 9371954905720602493000) (lf 5436465223) (lf 5436465223)) (node (lf 17248936173) (lf 8560009903114404757516) (lf 17248936173) (lf 17248936173))) (node (node (lf 116558434312338) (lf 3506559) (lf 1071946878650187812) (lf 116558434312338)) (node (lf 1482931) (lf 954855485616750620) (lf 1482931) (lf 1482931)) (node (lf 16846135515) (lf 98415820800014) (lf 16846135515) (lf 16846135515)) (node (lf 2023655) (lf 9445777877827245113356) (lf 2023655) (lf 2023655))) (node (node (lf 86440483642843358226989070) (lf 810734803673841694) (lf 999907975236206660) (lf 86440483642843358226989070)) (node (lf 16845856923) (lf 8265096195010743402526) (lf 16845856923) (lf 16845856923)) (node (lf 70925010214945) (lf 1112516662316040228) (lf 70925010214945) (lf 70925010214945)) (node (lf 70927023808609) (lf 108861181181966) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 95119098552483) (lf 1144021519279570988) (lf 130856648556636) (lf 95119098552483)) (node (lf 680003) (lf 8486403088396713525292) (lf 680003) (lf 680003)) (node (lf 13282128667113555558440) (lf 15570722920) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3375401) (lf 999880487445495828) (lf 3375401) (lf 3375401)))) (node (node (node (lf 5167620109) (lf 3375461) (lf 8560081971703559094304) (lf 5167620109)) (node (lf 1433647) (lf 1135023663659057236) (lf 1433647) (lf 1433647)) (node (lf 1071978770998018190) (lf 9298167937122211463254) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1007715) (lf 7305703363693911605260) (lf 1007715) (lf 1007715))) (node (node (lf 14429642887) (lf 878307490654584856) (lf 130852890460196) (lf 14429642887)) (node (lf 9002839869819446395028) (lf 837765192095219740) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 68725987057693) (lf 135799618699284) (lf 68725987057693) (lf 68725987057693)) (node (lf 8389615675) (lf 5903651735997144842254) (lf 8389615675) (lf 8389615675))) (node (node (lf 122608365592719) (lf 1116999920575774750) (lf 999920069864292420) (lf 122608365592719)) (node (lf 138550948823212) (lf 9297942731852075089960) (lf 138550948823212) (lf 138550948823212)) (node (lf 15504007331) (lf 1044933531652653104) (lf 15504007331) (lf 15504007331)) (node (lf 141304224751841) (lf 129751902421006) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 6912598055) (lf 1116999921649516590) (lf 6912598055) (lf 6912598055)) (node (lf 7896134315035445444742) (lf 9298167914032467279916) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9150634525732254580904) (lf 1112519965414375528) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3391797) (lf 130851816718356) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1204359) (lf 3473729) (lf 792718201376342042) (lf 1204359)) (node (lf 10920940896786848227364) (lf 900827140340645946) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 1794253) (lf 9298185929530488422446) (lf 1794253) (lf 1794253)) (node (lf 110016824868412175078228012) (lf 666609715228344332) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 5436219407) (lf 3342703) (lf 1071944679627030560) (lf 5436219407)) (node (lf 8781505959783715618958) (lf 1035953271707844708) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 134155184283858) (lf 1112497969007476748) (lf 134155184283858) (lf 134155184283858)) (node (lf 2007157) (lf 8191246158425383026700) (lf 2007157) (lf 2007157))) (node (node (lf 50031738740763) (lf 95666840125468) (lf 108863462883376) (lf 50031738740763)) (node (lf 9076653869361316282518) (lf 1144024264971190300) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 69825498701855) (lf 1112516661644951578) (lf 69825498701855) (lf 69825498701855)) (node (lf 17249050875) (lf 6493992582353198022670) (lf 17249050875) (lf 17249050875))) (node (node (lf 6509830169) (lf 1026927928699289640) (lf 130855172161606) (lf 6509830169)) (node (lf 12819226783) (lf 9298113868637915480104) (lf 12819226783) (lf 12819226783)) (node (lf 1099008067021611172) (lf 130853897093188) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3293453) (lf 9445426601454356086804) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1105927) (lf 3244363) (lf 10335420442) (lf 1105927)) (node (lf 1342104577880981538) (lf 1008913531800387648) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 7315529805) (lf 9371954901322555981888) (lf 7315529805) (lf 7315529805)) (node (lf 13503516619794991923246) (lf 8559982881516640485388) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 29139004497941) (lf 3219847) (lf 96768029491236) (lf 29139004497941)) (node (lf 11879702701) (lf 8412490000317058220056) (lf 11879702701) (lf 11879702701)) (node (lf 1108007568553853078) (lf 1112519959240359948) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980549845) (lf 130851279847436) (lf 16980549845) (lf 16980549845))) (node (node (lf 51129505521685) (lf 126456924258332) (lf 130853695766576) (lf 51129505521685)) (node (lf 12953526425) (lf 1135043453861691420) (lf 12953526425) (lf 12953526425)) (node (lf 9371954918371161129118) (lf 1153057305031344160) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 141304358887647) (lf 8707655914397899292686) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 15235080355) (lf 954870334929666092) (lf 1071977664975962192) (lf 15235080355)) (node (lf 12953526449) (lf 9150422824656682041388) (lf 12953526449) (lf 12953526449)) (node (lf 9076870067985174806694) (lf 135804584968272) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3277083) (lf 8707601874500905631764) (lf 3277083) (lf 3277083)))) (node (node (node (lf 13490266247) (lf 3539291) (lf 8117306070738196004896) (lf 13490266247)) (node (lf 11068532859376786243596) (lf 1035937878545055816) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 6375989319) (lf 9150620998433449492552) (lf 6375989319) (lf 6375989319)) (node (lf 17248936113) (lf 6493992581253686394892) (lf 17248936113) (lf 17248936113))) (node (node (lf 1237015) (lf 125353654517827) (lf 8781541981979301953572) (lf 1237015)) (node (lf 1482805) (lf 1116985074618007580) (lf 1482805) (lf 1482805)) (node (lf 14967070875) (lf 1112511163281424398) (lf 14967070875) (lf 14967070875)) (node (lf 113643749955258445950943288) (lf 5682263785514463297550) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 88521357615247) (lf 864777999202385950) (lf 120952453726276) (lf 88521357615247)) (node (lf 16980123835) (lf 7379472340983537303592) (lf 16980123835) (lf 16980123835)) (node (lf 123710025212065) (lf 98418102403120) (lf 123710025212065) (lf 123710025212065)) (node (lf 70926889590849) (lf 8781541969884674048014) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 99517413531813) (lf 878304193596047406) (lf 140752387571806) (lf 99517413531813)) (node (lf 55531042054213) (lf 7896161321232462676012) (lf 55531042054213) (lf 55531042054213)) (node (lf 15638257865) (lf 16577822828) (lf 15638257865) (lf 15638257865)) (node (lf 3522857) (lf 108861583835156) (lf 3522857) (lf 3522857)))) (node (node (node (lf 112161729912970) (lf 3359079) (lf 87966299488288) (lf 112161729912970)) (node (lf 61026184060967) (lf 1026938372113596502) (lf 61026184060967) (lf 61026184060967)) (node (lf 5839167571) (lf 9372063005305799114848) (lf 5839167571) (lf 5839167571)) (node (lf 2023669) (lf 8191147079233580695564) (lf 2023669) (lf 2023669))) (node (node (lf 1261025489527685140) (lf 1008913529116033048) (lf 8707854084876131860516) (lf 1261025489527685140)) (node (lf 319511) (lf 1035923578652311580) (lf 319511) (lf 319511)) (node (lf 105181121531399715726917660) (lf 1044933529773604884) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 17114833147) (lf 84671925010446) (lf 17114833147) (lf 17114833147))) (node (node (lf 8191210140627843104910) (lf 1144021518340046878) (lf 1044957166320730180) (lf 8191210140627843104910)) (node (lf 4362592303) (lf 9150395800859894513704) (lf 4362592303) (lf 4362592303)) (node (lf 59930430971941) (lf 1071955129416925232) (lf 59930430971941) (lf 59930430971941)) (node (lf 141304224555201) (lf 8560280120191559106574) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 15503532199) (lf 878304193998700596) (lf 15503532199) (lf 15503532199)) (node (lf 1646665) (lf 9150620983040286703660) (lf 1646665) (lf 1646665)) (node (lf 893035) (lf 6051171644292049518604) (lf 893035) (lf 893035)) (node (lf 3522869) (lf 9445732846229017837588) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1335435) (lf 3195205) (lf 8117360110635189665818) (lf 1335435)) (node (lf 11879653543) (lf 1026922978950807610) (lf 11879653543) (lf 11879653543)) (node (lf 1794255) (lf 8265096210403906191418) (lf 1794255) (lf 1794255)) (node (lf 139104127639781) (lf 8191020978444014092300) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 5436219425) (lf 3424627) (lf 129753110380576) (lf 5436219425)) (node (lf 35737416622125) (lf 1135032463510175844) (lf 35737416622125) (lf 35737416622125)) (node (lf 1098999269653364884) (lf 12013633548) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8121131061) (lf 9445624755439914237964) (lf 8121131061) (lf 8121131061))) (node (node (lf 837756402512576650) (lf 107214866432028) (lf 8707755012281399296048) (lf 837756402512576650)) (node (lf 3825639449) (lf 1135023662652096540) (lf 3825639449) (lf 3825639449)) (node (lf 105784551419033653416149022) (lf 98417028661280) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 141304224653533) (lf 90169483231246) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 123705863954585) (lf 1135014319756378152) (lf 8781650087062056714310) (lf 123705863954585)) (node (lf 70922862469153) (lf 9372062974519473537064) (lf 70922862469153) (lf 70922862469153)) (node (lf 108203214782563847118798918) (lf 135802974240838) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3326223) (lf 720657309608706068) (lf 3326223) (lf 3326223)))) (node (node (node (lf 4764917767) (lf 3178833) (lf 1062934181703188506) (lf 4764917767)) (node (lf 1342130966965370914) (lf 1116998270033264704) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 5167947789) (lf 8265096218100487585864) (lf 5167947789) (lf 5167947789)) (node (lf 17114718439) (lf 6051252709085342334988) (lf 17114718439) (lf 17114718439))) (node (node (lf 83417800140907063963435012) (lf 3441021) (lf 8781442902787499622436) (lf 83417800140907063963435012)) (node (lf 106114751766697) (lf 963857187447488540) (lf 106114751766697) (lf 106114751766697)) (node (lf 6241869907) (lf 806234502782550030) (lf 6241869907) (lf 6241869907)) (node (lf 16443416757) (lf 8707854071681992327180) (lf 16443416757) (lf 16443416757))) (node (node (lf 10478164982626875818004) (lf 138551552344092) (lf 8707854091473201627184) (lf 10478164982626875818004)) (node (lf 16711622809) (lf 7379472335485979164702) (lf 16711622809) (lf 16711622809)) (node (lf 53332690051153) (lf 135800692441124) (lf 53332690051153) (lf 53332690051153)) (node (lf 9445881521099734106302) (lf 78070694838286) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 55528088969251) (lf 1026915282369413164) (lf 1062977062656868432) (lf 55528088969251)) (node (lf 17248559265) (lf 8265006130714777223212) (lf 17248559265) (lf 17248559265)) (node (lf 57731273498665) (lf 135805524607056) (lf 57731273498665) (lf 57731273498665)) (node (lf 3490077) (lf 96766955749396) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13423149190) (lf 3342685) (lf 8781388857392947822624) (lf 13423149190)) (node (lf 11879686285) (lf 1144024269602144328) (lf 11879686285) (lf 11879686285)) (node (lf 6375989263) (lf 8412724220483030745172) (lf 6375989263) (lf 6375989263)) (node (lf 17248886961) (lf 90169349013516) (lf 17248886961) (lf 17248886961))) (node (node (lf 10268893331) (lf 878288798956634136) (lf 1044925280483409956) (lf 10268893331)) (node (lf 93091568007182266614972436) (lf 864785690750451740) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1810525) (lf 1071955127135223822) (lf 1810525) (lf 1810525)) (node (lf 1153058410315284712) (lf 666610814739972110) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 122606352326807) (lf 954870333990141982) (lf 130849266335812) (lf 122606352326807)) (node (lf 12953493677) (lf 9150359772062875484200) (lf 12953493677) (lf 12953493677)) (node (lf 1153045214564941984) (lf 98418102501424) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 17249067261) (lf 999877188910710798) (lf 17249067261) (lf 17249067261))) (node (node (lf 810742502202319010) (lf 954858784151855150) (lf 8560289170271767347292) (lf 810742502202319010)) (node (lf 97926681079912863791333380) (lf 9298113870836938735660) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638241481) (lf 1112511168515915868) (lf 15638241481) (lf 15638241481)) (node (lf 3260715) (lf 990873288056635412) (lf 3260715) (lf 3260715)))) (node (node (node (lf 5301854223) (lf 3309929) (lf 1044923081460056096) (lf 5301854223)) (node (lf 91277957943850287122137102) (lf 1135024766928781398) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14295916691) (lf 1112467182681440268) (lf 14295916691) (lf 14295916691)) (node (lf 2007219) (lf 9445525676248111906828) (lf 2007219) (lf 2007219))) (node (node (lf 1261038684137005076) (lf 1116976279800709144) (lf 8781650068370359042084) (lf 1261038684137005076)) (node (lf 1515687) (lf 954865381221548060) (lf 1515687) (lf 1515687)) (node (lf 139103322218709) (lf 1071955127537877012) (lf 139103322218709) (lf 139103322218709)) (node (lf 17114816731) (lf 9445426598155821203470) (lf 17114816731) (lf 17114816731))) (node (node (lf 18144022470681) (lf 878297596123529256) (lf 1071984262045827140) (lf 18144022470681)) (node (lf 4228341791) (lf 9297996775047603634216) (lf 4228341791) (lf 4228341791)) (node (lf 64328208785445) (lf 5369266227) (lf 64328208785445) (lf 64328208785445)) (node (lf 17248821441) (lf 8707908115977032499214) (lf 17248821441) (lf 17248821441))) (node (node (lf 15503581351) (lf 963877534721294388) (lf 15503581351) (lf 15503581351)) (node (lf 57729796874309) (lf 8412526041208705155118) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040960235) (lf 639588118269378572) (lf 16040960235) (lf 16040960235)) (node (lf 3473719) (lf 87971265249306) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1597603) (lf 3342661) (lf 891797393312874522) (lf 1597603)) (node (lf 128104984289445) (lf 1116999922454822970) (lf 128104984289445) (lf 128104984289445)) (node (lf 1925315) (lf 8412616123096857378880) (lf 1925315) (lf 1925315)) (node (lf 16980484301) (lf 9445399575458545303564) (lf 16980484301) (lf 16980484301))) (node (node (lf 1812111379) (lf 3375481) (lf 8560280130087163756576) (lf 1812111379)) (node (lf 4362477615) (lf 1135033563021803622) (lf 4362477615) (lf 4362477615)) (node (lf 12618104422856248672278) (lf 1112510063635562508) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 7852564565) (lf 1044912086343876620) (lf 7852564565) (lf 7852564565))) (node (node (lf 8043618172539877081226) (lf 109964249595932) (lf 1044931877553176624) (lf 8043618172539877081226)) (node (lf 8120705081) (lf 1026943867054456860) (lf 8120705081) (lf 8120705081)) (node (lf 123710025162911) (lf 98417028759584) (lf 123710025162911) (lf 123710025162911)) (node (lf 16980549853) (lf 9445471634152094990350) (lf 16980549853) (lf 16980549853))) (node (node (lf 123156108132504) (lf 810742500255236140) (lf 14898937936) (lf 123156108132504)) (node (lf 11806492703664705503264) (lf 8264925065921484406828) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 131407277777063) (lf 1112511167039520838) (lf 131407277777063) (lf 131407277777063)) (node (lf 3277077) (lf 8707583860102396117012) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1630343) (lf 3293521) (lf 129752707727386) (lf 1630343)) (node (lf 7315267629) (lf 1144019867797536832) (lf 7315267629) (lf 7315267629)) (node (lf 15906611405) (lf 9371900862525073948744) (lf 15906611405) (lf 15906611405)) (node (lf 16040714415) (lf 720652911562194956) (lf 16040714415) (lf 16040714415))) (node (node (lf 83418980840616371656237060) (lf 3359103) (lf 990882084149559332) (lf 83418980840616371656237060)) (node (lf 864788446912544936) (lf 774711497837576220) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 8255135771) (lf 98415820701710) (lf 8255135771) (lf 8255135771)) (node (lf 974951) (lf 8781650055176219508748) (lf 974951) (lf 974951))) (node (node (lf 18144022454287) (lf 774706006654812190) (lf 8781695110963702595632) (lf 18144022454287)) (node (lf 8254873627) (lf 9150359766565317345310) (lf 8254873627) (lf 8254873627)) (node (lf 53332689952801) (lf 990890335318802468) (lf 53332689952801) (lf 53332689952801)) (node (lf 2105473) (lf 1062927584633323534) (lf 2105473) (lf 2105473))) (node (node (lf 55528894341157) (lf 1116999921515298860) (lf 1153051255569743952) (lf 55528894341157)) (node (lf 9445602264933327044768) (lf 7822320301741961707564) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 66527500738633) (lf 14764703795) (lf 66527500738633) (lf 66527500738633)) (node (lf 3195173) (lf 891794094777991188) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1171595) (lf 3318163) (lf 792721500716531744) (lf 1171595)) (node (lf 15906218149) (lf 1026937272601968724) (lf 15906218149) (lf 15906218149)) (node (lf 13893165199) (lf 9298185950421209350228) (lf 13893165199) (lf 13893165199)) (node (lf 140753462198448) (lf 8707601870102859120652) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 10671546515) (lf 878297595049787416) (lf 120957285662756) (lf 10671546515)) (node (lf 16443187381) (lf 1026915279751708700) (lf 16443187381) (lf 16443187381)) (node (lf 51133398294557) (lf 1112479277846396948) (lf 51133398294557) (lf 51133398294557)) (node (lf 1153058410315186360) (lf 8191020979543525720078) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 87421577519247) (lf 1026907585788018718) (lf 15570108484) (lf 87421577519247)) (node (lf 105565599989932) (lf 7822203205952626606120) (lf 105565599989932) (lf 105565599989932)) (node (lf 6913040483) (lf 990890336124108848) (lf 6913040483) (lf 6913040483)) (node (lf 17249067233) (lf 1152999578523009038) (lf 17249067233) (lf 17249067233))) (node (node (lf 1026919682631073957) (lf 1008913530592428078) (lf 9445777921807710224476) (lf 1026919682631073957)) (node (lf 98531217821735768226848834) (lf 9371909854331165917228) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16712016073) (lf 1044957171353976926) (lf 16712016073) (lf 16712016073)) (node (lf 3359023) (lf 1071938082557263892) (lf 3359023) (lf 3359023)))) (node (node (node (lf 927837190347636870) (lf 3309933) (lf 108862389141536) (lf 927837190347636870)) (node (lf 131404458762415) (lf 1035951072684589152) (lf 131404458762415) (lf 131404458762415)) (node (lf 8043744303020015894674) (lf 806232303625043980) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2023603) (lf 990868890010025996) (lf 2023603) (lf 2023603))) (node (node (lf 10805780629) (lf 1143997877564981272) (lf 96762392510512) (lf 10805780629)) (node (lf 1466535) (lf 954868679756480540) (lf 1466535) (lf 1466535)) (node (lf 1135030266232520916) (lf 806241100657721370) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 2072701) (lf 7305631307199385174030) (lf 2072701) (lf 2072701))) (node (node (lf 4362346527) (lf 864783491928686632) (lf 999907975236288582) (lf 4362346527)) (node (lf 8523341855) (lf 9371810772940340330536) (lf 8523341855) (lf 8523341855)) (node (lf 130307497681061) (lf 1466436) (lf 130307497681061) (lf 130307497681061)) (node (lf 3318163) (lf 5903651739295679725588) (lf 3318163) (lf 3318163))) (node (node (lf 57727112241189) (lf 1026927929504596020) (lf 57727112241189) (lf 57727112241189)) (node (lf 15570903238) (lf 7822320302841473335342) (lf 15570903238) (lf 15570903238)) (node (lf 1126030764565946594) (lf 8559928838321111941132) (lf 1126030764565946594) (lf 1126030764565946594)) (node (lf 3391803) (lf 9445453626350655242266) (lf 3391803) (lf 3391803)))))))
set_option maxRecDepth 524288 in
private def p36698 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4c0450989dd021601d477452c3a58624c299ec05f1e4d4cee36185df24a51b7e36186dea6730edc99a4903920601d4487533780c2017402f8ee91c4a02248095335a62e017c77d805d1c724cce044905ea6630034997c32f065a014a996c93f045a252a964c423083614bc9928528917f4b2445f532b915e21ea90dc6c324354c0e030805f26054ca694a82d4a64f0cdc90d532580c2017c1c280e502d14c4e2f09312a48f0e1c3b083be8033006400b800d083603749234341858a042c1a05323858a0d02990c06100be0be417a8168a63f0db41b9894b0fde25b298ec8092637230445f531780ba017c98b93199be2024c7925317810a023473453158bbe015a51bd2a3146d4c4e36183350db14c4625d814502294c3e18283bea24b277411689b29e67027c08a4817915e205a73bc05f1e6601748928e76a61b1c84280530b822a47f43c346338bca18ca984c47509594c1e3c88807103d4c1600a81a506b20312981c38f050e0c240b4512581124492980c05f25654bfe408881311794bf645287e8a5f702cc16a47fd91821ff297cc36d06de273297bc1eb050e0bd411552e9a5d2271297ac05f00ba3b5676a8fb501123832979c08920dd3886030805f00ba391471081451bd94bc60958f82a5df3a04976cf3d0112454a975c5d125cd445688f911507e2441a974c9a70e9226f2973c1ef0b554b96032810b1c0d4b761c192dca5c73e5470781231f054b8695282d4a5bf02bc449c89305a94b760f582b1050d4b6e36185dd0db14b6602e8ea125af090486c52d58d5a186439152a78d760c6495352d3872218f40f58290a5a31b0c19a86a50bc21b6295ac5e1252d148e95a8522908f1aec34a91f50da64b2442352cf86de0e62903c2f1240e1f1a95fc6b125054ad695a92bea587249c3a689348fdf0e3496147838f061fba16ac2c305a938f671e8e3b07e238fa966c1e325614a6e055806100ba4a6c030805d025a04840978e2ca59702bc4a352c99182227a958c3210d764ac23e6c8910f994b1e02f82af25654b16030805f0a4205aa961c06125830b2437c8348a57f28fc3a98a88a57b2034451c8a511454aee95d8a890e822a1295dc74d0e8e2aaa95cc05f056a4aca95bc017001a18dc31e81fa91531e0445452b58e8e1d2451652b38c7a0a2a958c20d0da64abe3e68891114d4ab630e81daa55727e43a68a04a5530c8435d82c30d2e06e4953c6d305a64a963f388a0a5474a8c542874f14594a8e3a6875314754a864d9874d138105be06c838502d105ae0b5830502dd4a6e94d8133253f04a4710528787264a1a94ec78310214a6e030805d1c863e6c0938ff88f4b22943d2528780c2017c072928690e7224443952978d861aac19586d891274a5c07847a3916a1e8a3c2c785112619b294cc423082613f294bc7e70f454996178926507314a5640587e7916a1f9a949c6f90e711fc63c287f105e14a461cc820d251f20343e5c8a50f9521be460886ea51b1e94452880c9eff04c47bf528b8d0a0c3a944c6b525051e9e09581231f351e063c087a6a50f149c0b9528585921b1437c868c933f267c0dd81b913f9267e4db81bd133d4a0e16382e6a503005c0ed835d03b149fe8848703220549ee02e927b24fb09041218e72954f2a8c5538745146d49ee02e9279a16a091472752778ea22a8a93ac35703b549ce21e82450bde1832938c8c1108d0a36377873685170a2c181828ca4db49b405c526f835607ea936c81b0f3f222c3cf526b88ea1252934c4c90231499e36186a72491497e361925ea4cb481c40452418d864902931c6c703e6159c2d4458f8ce21a0c24945898b1219cc2c7526196fe2dec3a38b7ca4bf0cd435486dca4bb1acc2c2525b976e1d245f448778ec60e1c39c477f80ba01b22e3c81d0b8e1dfc43b426180ba0984221806ea4b321f492bc89d1031128e36084a2a4ab1104036525386621b7a3f0c27705e21f8445287f487d30f241f452518d8618ce19a86de8a472a9c540874b146d12663648633084e11e429186f709560c1439c4491892219d424c524f8ce21a0c247524d84a601ba925c1ef0b59492619a86dca48f036406b852b08460082922c0c30929490e19b86dea4830cdc36e523f80be01fa91ec1f70ac616a291dc6a70dad48e60728527072612ac3418738a46f017c03e807f00ae0154072838f066647c291ac8ad0fa148ce1e1881507aa12042815231886a15b4305522f89de48b63c6922b9116214a914c3c30aea0f5a913c3c3086a15d401683d68fb31dfc3ec52258bee109a911c0ff0189488601683c307ae071490fc81d0f87217c3e147d3915e1f4a3cac7950fa548762f8826b0461486e35286daa43300b410185710385485e1138056a42b015c02a9213866608aa908c32f077d483e45a8894904322b4410520d8022015a905c5ef0c15482617887e5240f23043f85205843a015a901c7d1115a1e1a900c22300ad47ce1c986ef23e51e4e4568792a3ff03f418751fd915a1ea23d5c7ab0f2b22bc3ca51fb90fe217c3c747c1913a1f028fcc56f0c1547de17582ed0739218e4328862a3eb11bc24f51f38d8a14843ac8738a3e31b1c0f7830ea3df119404146418d8a19048f6c1f70b5d47ae18982c3037e0b4a8f4c0dd09552fee1b6836f17f5479e189839aa3cb157c2cc41c7838e0082366c6bb0d99) (ReplayFast.packedGroup 6 0x17c041434985920d2239ec6c50e791cde36287368233018408c447f879611fa035c05d00d51b7636186dc8db31b0c36c46d78d861b5a39dc6c50e7502a616680a88b571b1c2d551ed8d8e47b22d7c6c70b5d169e36385a6a3d71a848f545a98d8e16a22d6c6c70b590fae1e483ea87cf0f241f34569879a15a20d8c2cb036101f602f807c80df017403751e98d9247a2254c6c9095112c636484b089571b2425544af8d9212ba03fc46500fd19fe33f9276a4cf1d94968488986e24c7a2eec5dd24cd217631885191112222c42e530b824e027c98580689033206444e887d24154e2622e8426a36b131c8da538181fe4d94112821712d24e040ce53878816105c27e538584f249ba446c279061d217e42f888c929717bc122894aa7071c9c318538192d2017c1d582b1061e010403d537981fe4de29bfc3b926fb00ec01e830ea6f34de4063537b8bd618c29bcc00f00a54dde1eb9375a4b2182a9b9c22700b5483e178866d241e1fca03fc05f00860a0c03f5371864a0cbc062536f82be0c3a8dac4c50d1945fe8bf844f08a246d29b6c229061d1ec63ec87b08ff70bc440987faa6d7088c0ef4789915e1e22980c06126014d3e5178a410e8e28e2429c8531116206a37bc6f70db52e665ca8b930e8e2e623e8d34f0fa14da617a8288a6cf15ac0ed53658072014a921c6c3248512b636484aca6c70cbc029536184424d7e0818052912b2254336535d81b20e3c0b4535b802207629acc01103ad1eee43287baa4ab017492a53578ad6182a9aacdf701223c024b6c0d912d921ee43d88af10711e76457879ca6a707ac14453518d92039425647a98f524d3e4568814a69b041c9a5c2f7051121264528848a69300e491f4aa389862a8a984c03900ad465e36493088103017c040517f9086461422a917e9087112c22491968f471e8c42153479d12021c7a25345803a109a397c5510e5d4d0e39a852ea6830414110805aa67f0f34346533d8a7213ba99cd23510f14cde07f80548f23201c3c853338fa222b43f1531780ba4c5a996c05f262f00e403e53018146133c08c406d8882017c03652cb8d921b1429952a3881e102c949c6c90d8a14a293bc2ff0d1216a22e3c5c707ad47ee16781da8f5f222c3d7472f8e5e14ba387c70f0e2a1a328f7c251057d0eee2988854875b0eb41dd830e955710342098aa7859a0b2c0104a3fa3f6183243fc85f10fe1832510c96923dd284e0828054939b08a4081805892db015c02a8333020d25a60aa8159061d25960f291e4929710f4011806923f6182a298c85f10fd14b629884170a59251e8cf8f6301123aa2408c0e109551ce6362838d25251b6e362873885cf005417386db0fd30b7408180c48db7273436d87e9128e25943b888ed139a4c5c99b84230826017440849478db6273499b88ed262e108c209805d1426204628081a122491fa636d89cd266e23b436589470fd2253c0858a131022282a4a3c6db139a4cdc47689690216284c51088118fde1de23f4c6db0e7e4c5c18f83a31022204c45e880d114a1fa436589cd05ce02ac99b88ed0d220b544a587ef0ef2284c4a3896d05c20d44371893f0e0a180493d4a13a62e017402f8a131df644940a2854d20c9284e02f85510aa6284c0958f29028a44ca509c05d00be37c40a28e6e92971b6c39f89cd05ce4cdc476931700ba017c1b2836305c20994300870d0e0a135c09584e70dce44946f88a13129605142a88e6e8db7273499b88ed1cee1b6c955810b14761fbc5058a1d94421d3c50e4a3b954e2aac51d8741147d1b6e17380150d861b6c17286a901952aae3a4874f1555273602e89cd1cd64cdc09592ca946f28dc951927715014b2e02f933f1e51449671c812b20c5273698b84230826017402f8501139a153c71c93331df52736209842305ce1404030800d002a017c0b58197018a0b84892817306062732892c00d0612273602980550bc608aa173d33711da4c5c211841300c20174006805f224a38e46438c891be238340948e6d0a02140c2a785531cde39dc0a289cd2556065c02992cb05ce0e2c1a492f58d0619c424a42e786ca0d8c0e786b705cd4b2e030805f25870be417a8172939b018402f86a90db60be417a832b02e60cdc4e652bb80c2017c17c82f5065605cc955c94f12d21d3c4b25125a66e049c97a4aa38a9e140241ac8350811281640b883892871b0c36d49039346042c49f48eda66a003402f88ed0336014c793895b0332240c0cd806100ba00545028e251286031497a81291cda153c7378145139b4b2c46a494386960d5c4a18075021627324a1d32d128528160cc819b00c2005404480652026049c09592f5223603142a78357223a051449f495b80be4b72319c6c30c6523b699893391cee4cd4211841311da1b0c280895b01fe4bd436d86a91546281499e495b8d8600344ad4aa380ba39a47368e650a82121452d4a0580c20224809911b21fe049c4f4c4851241256e02a863300a523b699c8e77266a2a8c95d87ef260223b451089e9045a27041ab895b032a25a403a933c92b7281449a801511f603149a048eda67239dc55192bb26021fbc99a80150e9a284c892835725864aac4ad8195018a23b49a0c0af25e92a8e99c8e770846104c02e805f15462a0428092c309ce3ca4736933f8112446a4adc06100be1d3495d895b0fde)) (q (ReplayFast.packedGroup 6 0x17042dd8c48989f313c2db8c4aa8bf0dc4a2ec74f063e1b4495e839ca8b71bbc36d533d896a4cf2a2cc4c308c2109aa2bc53708d951562a0846c89b711b426d8606a8a71fdc43c860ca8a31f343f5541ba83647d2a27c209289e15ea335c66b093d513e42787c8a89b4af41cd4409881248ac275544b88c6056c03e51fba3f602eaa24c7f7106d511e121842f0bde15bc30581c30f8b1f1444041c38352070aa22c46d104a20eaa21c54d0a0151062d0830ea43f00b42b89219243e0f5aa1fc45b07d14c9e1e19326a87b133c0b85229886a48a2980c1632601071e1108213038e02841875245a48a1fe2a14c2490bd64e4ca0948358bde20d43d987db285150ee90f81c2a81708fca0553cf88a24f3aa1cc16500f950a6a148114a86f17bc11f93930c1550d6016857507b150ce2d28642a86317bc415542fa62e0e3c9a4416788c6059c98b542d8bde08fc118542b8bde08c231dc45f007e18eaa14c00904614ed621984852782214c9da542786321b3a993c56d264d50963e883d6a84710d41ea42378be208daa10c50109fa1abc378868ca83f1be4a0ec38d0e6d506e1c5811ca78300ac9e0541988c6058c98b541790b21c1212dc25b00dd505613a879492db25b402a54138aea5032a08c039111a23040819364a81f0394257540d8bd6182a9b6c21926d9502e2f79230a81312eca03c4550fed500601c9401280518ee1f3863b07d1223603e888d247d50161ff93fea7b74f6c0345403807248caa00c07d247e040c07d888d871e22329ffc03924094ff623d84aca76b14ec9da53fb84ce48fa9fcc0a302394fde252847ea7eb073401053f3897604529f8c5f104614dbe232807ca46f114491b416182c24dba9f7c10326f94fb61e493ec8b3b11742ce400b8fb2002a19fc33d067e483a9f6c5f727114fae1208068a7d31aac9e653e7865a08aa9f2c0c50d6e031a9f1c15b08c64cb29f0c46500fe25a499653df8aa61402140c46505014f76228859307bd4f6e98383d6a7b317ec2fc868ca623027c0939310a7af006c04e81d7059e02ea9eac241268717c40d49342a7a746d434685fb084d4f462df8ace90b720ac42d53cf8be220aa9d8c45127614f361958942a797006c0ec44d189a21a329e4c871109e15ea799c1271e654f0621993c0a78f119498b53c588be48fa1f1c00507c54f0e2b883d6a78312141ea53bf871a1be439e53bd80fa010418753bb88ea12aa9dcc6530b154ede3d78408a76b12d427651ff820a47fa253c4a701d14ec62b883f327614ece4108814a7630f5c2c9881510420f8a9d0d3a1274d4ebe129806aa75b088c029538d80564e329d5c60f275314c400553a7813e04a408a53a58aea027c21a83c30bde06a42048835105a1ebc3e29257022a071405a83d8a747037c07180208f2b01e43ca82308c07180c27853a18f524a9a9cfc00f00a94e760d48230a737205425c87f68f571eac03c5399807e00829cbc4390e0618329cac40b0efd4e4e3fb8878a7231e0407a538ba71608c29c7d37d00a54e363059259254d4e2e3ed8834918b1cac40388c4a6ff21a4438537787de015a9a1c27504614c2e0d58020a57704cc01180688e5f133c39752a7890a0f622c3c5630b0d493607e88c0a48b217c31752378b260f8a413c3e30c5e217c4135233843a014a8fac0a30231479e1d5937ea3cb03fc0294281850248fa080c4bb115903e607c8101061d45fe22e83e69443117c022808292cb167c0fd459d8b3a0fa2460c217044a0c3a45ac45f008a01f2459c4372465171e1e185c6915f017c510463b807248da24cc63b093122b6011930a914b1a5c953489d8e7e250a44dc32525751cbe230872e913311849a148978d7e259244ac23b24f91e9e09387a691231adc922488b80ba4932441c6bf23c9166e35f859a8b2f1afc2cb45998d7e16621eac3c307a90f661e183d887a70f0c1e943d787860f5a24fc6c1093d219636091f48da31aec36846d58d761b52367c6bb0d9d1b4e35d86d289431b04250472b8d7a1caa396c6bd0e591ca635e872887bf0f141ef43e3878a0f8a16cc2c305b10b4e16182d285af0b0c16b43e1878a0f82421c36d23cd20c68bf8813888e210a402c81310091f3e40987ce900f229441847f3914a1fca3edc8070fb51f1640387c48f67201c3d94797900e1e5a415c8af10551efe45787be905f2194417484b90ca212a422c86510891ede43287b690d7224443547dd91221f723ccc8910f3120a6448882890d322d444a4859916a22ca427c8b510d11ffe45a87fe8f6b22d43da47df91821f7a3dcc8c10f7111ce4458472904b227441247f7915a1fda3bdc8ad0ef521364568882908322b442c466d913619b2419c8990cd920c644b866c8983213c260482f909a1302239c84108e510264188408905b20bc204482b905a10223fcc83308111fde415840885e31fe417847f58fee0bc23f9c7f505e11df63f982f080171df4005477b8ef6002a99dc06100be05aa993c43526ed4c7e3bf840f02314bae3619326a5cf1dcc99d52db8d8e4b9a968c6c725d5204623d8810851b1b141465277866a4b6a43bc6c510ed49a60309268a4731b1491c523b8d8648ea929c6c324a549263619248a47b1b1c91e524b8d8e492a08dc0610235045e0308116823b018408e411f80c2047a1f6c3c907d901ee02f807a8107) (ReplayFast.packedGroup 6 0x27c09380b70f361e7c8fe878d10364c444a38517087646742a789268a2f005c006806904720904868821d03b2015c2b583ef07ae4532243c245087a01a205dc0bb00ba017ca7c8e6b00c238ac70980190652108c2098017001a249c0948ea709fa1404a69835d043a076402b85d72af502ee02e80611c56384cac495850176153cac081291cfa12444f440bbab1256140cd819700ba3a64226805f29f201847158e130032251c0a28e7d00ba253c44488cd00c238ac25d8e6b013e325464c80eb059e10ac4a983ef00a224ec18d8399101a11b40158839106e1e7440b882b108202ec1eb85610bea145c243846f100d254e02e800d00ae254c113958b87ee3aaaac4c05d2b1202340428e98ab13017402f8df91243024c7a9401986520174006805f0a6a24840838019128e561429f8e992b0f02147a9558580ba017c7818e412aff0224843555fa57a1b4295bce991ea6021c88c492182ea108c2098329058e03fc49084fd0a021adca69835903421c6c4a192bf0a461b141c991ff051a084c95b52bf80ba017c8d38eb101123daa490c01706525604490849114ce4afc111835d2abe015a490c3290922299c358835306b21b741ae957f124224c448a891912161a541b68753063e0a94ac1c6d1257a0e62ac0c05d00be467475380891ec155fe030805d09ca26b40328e132afb04a47154a67aafa13942738a66aafb24842718934aaf7108c2098017065213f428086b729a61254343835d2a0e0762416d257105955e61e483cb2a111d563aa921aa63f053c98f877f001e102c03e5577871e015402b80e312da040c0f5830eaaeb015c071936caae71aa492055718e620574297556fa486494402d556d8f2e2182ab5c309051155a6199830eaacf18ccab2d24300a5558e0a793c6aac30b6c11081d6aabf175c0ec555d80aa178c029555b83524872aacc71f0d19555e20f8642aaab097403755538eda0692aa8c09720f1553e0d88020aa9b17c40d482410c5e1f6c118554b807e015aaa4c441295914162168504aa8f175c2c45545883e0082a24d44908d9550e9f2848f018d550642f8630911f18bc3edc7db111d54fe01f83e8aa7b158c2d3553b81d614d40d15539881601baa9bc039044a085c4b4807aaa6b0ecc0d25533814e053408c553185c2075a2cec0450b3954be1db8368aa5b084c0d581d6aa3717c4a8d552b8b0615fc346485d80fa48fc09e826710b954a61db83b30cc1549e225842b27822814a2a5525858a0ddc3fd552383ca157c2cd534580c2134c1a39344a45300b4914881d0fb214c42ba84350352090c2f79221292a183c167833b0dfe0d9a43dc87b0c154dfe21b802707a917b62af856d0bda4dfc4414615887e108430a8502aa430394255551f8b9248f25c3c15b11690bae18b8b8681ef035443240ef81ee0bac077551d86321b42a8dc7270c59546645586d2aa2f46dc1f89198aa2b0824a89d2af0da554462378488aa1f514416b550d8b824ac29c4c3c92711483e2af920eaa17011422f83e6aa1303742565345a68a0472a83c7210e3e1612a82c6950da1540e27b86af0e45540629083930e7553fea7f8f111e3615b478e54ffa9fe15c42ba8f76a9ff3cfc2b78f3ca9fb1104037543f895a50fc25554fb8d760c8c06887f2a9f337e40478e98a9ef10d42158ea0a9eb10dc2188d78a9e712ac1f654e985920b1ca74518da31a45841f891a2a9e3035442354ef81b205caa69c0c329a553b61ee918a8c23079c3f040d781b6035c01046098c1210043084cc9999231dc0478c929993021c04a8cc8a9d71c6c27f54e9876e1c6c1b154dfa9ba537aa73c02b29c553962ba856f1d01538e21a856d07ee0f5aa70c08f1bdd537e6ab8cbb0112321aa6ed4dd010e025466354dd9922023c63a54db9cf6023c6f954d98f86535e3c78068a9ab168c1f654d38d6e4a0aa68cde9011e3842890d1211ce638040478ea0a243534489080891e5d534604a94cf810e3d6aa66c0df0041532e72e85751d8553263c1866ca98f021c79b54c580565262a13c697284d530e34e82d50e1a53063c188bca97f1ff445854bd889a3c8aa5dc3f507e64532a5cc3f707ea450aa5bc5eb08961fdaa5ac12b09720452a59c839102e4f02282c4b5089220aa27fc4ff081e1412071c0e301b20152a58c05500ae07ac90954af8e4e1462a56c25700dd28fe21e8a3f00d152ae0ae815711814e9e25c93a6a953214c27854a7876e069242bc7b310ad52963c38068a9470f5442984eca94311b4a4fd4311071527603d827923fd526e221877ea93310ac1ea549787fe016aa4ac5ef0469180e30183d8a927095c0355491a72a4d2212dc44304b5523e2329348a91b00e4140548b83ca16dc105548983ae0764a43c5d5252d521634986cca90718e40fb85a8a903133c08d48778a3a21dc34191e88de7008455381f1061d1bc637886f3084d51fe2eb858486fb0df4394547d8b66220aa3dc28502b202023fcc4b5085a1fe2a3cc3fd007e16723acc6ef0eb21c8aa3bc6970da551d63759322a8e71a6c2748706a78b01149e254718dc61ca2a37c69b063a4beaa36c757072218f4146546b86e60e72a34c6710cea147425583050db5519e31b873aa8cb0dc41ce54638cde19f424a54618d2a1d24a2686d0989f03445c3c0b301e12e166278b87170a16cc5c14c4f989e))) (q (q (ReplayFast.packedGroup 6 0x17402f88e52242091473548e5936e1b740ba805d002e239451888f7131a076440382bf0636065c4af8889125601941cc88090ffa4c6c48785070aa2253c54c88ff152a4bac548874913473b2c1218e62929f1fbca368a17152a042c49fc6e72645243e4878a990ebe18f448ac3910e75243e4878a170dd60d02487c06107120d2434186f523d22a54537851311fd23de47289b700ba017c15989e111ee065c4af892b00ea01947008243043a37ba47bca3106de1b740ba88f1063a23dc4af839910124c6c4878915152a24c64988a990fde24d61168a1692630dbc030874528e208b4314862b142e2a341c5834903de174434085a8922b0c743b5926723e615545488a9909ee518452f490f8a0e14842a88a9911fe2a549338a9112071d2495f48ff8e8a23ee371872a91ef04f40ce48e5857a26dc36e801703b20ecc93d48db87120d2246ac8cd036627f4189889b11a30e6494a82d2919b017493d8265136d226e347869726262a42420c05f05260a7c14589e08f3706cc2118413002e017c1ab835b069a24ac4fe81db152a285c34e831925ba1b9c16989e10fca0dd43fe9323021609a44af819914f614043a684e71ee5163e2c795028f2f0174132928105cf0b9c49546dd85320a9415189e11462256c4c6448780ba39aa139d2bd2a39062e1218e56806704a4709401981760064019890b11a20d5c48c818d006602ec485805d090e017c6fc818b126a0d5c48c8351122a0db4950893106561aac36e894304e639ac134890f0c960a2a139c0330176242c0c5893506ae24641a8891506da4a8449886ab0656250c32b86dc831700cc05d8840806709cc1ac879704e60d4c05d805d00c2121c715801906ba236c4d989a713460c740c5803302160db4758839d127e1c6c40688091d4e1e9498d812909ca03c44d680cf01a626c49438475138a12ac28389e88f2f09cc3cb83530176017403084871c560d744d1810b127e47cc3cd876b1d611e6e39f93e925d11e5e1ac8273919a1cfc9f4879b0176017403084871c56017c6fc801904e6390409f879714764b14955479786ae060c46d427380ba121c3cd80bb00c238ac139834b06ae0664481427382ea017424388cd0e7e4fa43cd80611c56006451d87ef06ca4b1c44d92f9143a042c9558273063a0c7c47b42738e4a14d402e80611c56017c6fc8c951932003420d813d2a02148494383930c6e3aa40b983ed08ae12ec28c80cf1d16218401a879700f209a4139926491371cfc9f48a3b258e1fbc02e8061090e38ac02f8df9193600641638a0b13a2042c13492ab1cd614841c982b911364e3a466c79b0176017403084871c56017c00c800d1d6223343af877111aa05d42a98ea7025223944a789a729f239ac15c805291cb23ec47288ff11ee0dcc950494f80ba017c243831d29f20e8c94680ee91ab017403084871c56017c6fc80191c82049409f8ea714ce4cec4a7818511a9233602e848700c238ac75880bb00320d2c3ba8357076e270446d89bd1346390419186910dce049436888cb8e0e227642c88a08f37017403084871c56108c20985011d4e04a4092879d1c26390435b82dd090e017405d80190f36529c758479b913a1e6c51b40bb80ba121c05d8ead0486395c11f88cd1cd502ee02e8487017639ac02f94f8817702ec11c84250826232c31389530032201a465c05d090e19543248eaf0be2017c6fc827508b2194c7558e9927d202ec70980611c5618643908ea7025212e421688cb126224ac2d99244919b006400692328177121c02e95891c8200641708e57048608ec7568e6b076619549f481a5033a4f3439080bb11994f3602e848719360064163800d0aaa4c36a558052a60b090412290e4a5431a44a2e479b86ae0d643cd4a678846104c38d944294b71c6c28049e98dd61caa0a1c1432079254e19386b503a64a0a4a3c6eb0a1e1caa49dc6ab127500ce39f87510ea627044de86b1279900c601880330fe524ee19586dc90830d74485479ba54226f2243c019001a017c24388410f3608f41208f2724663c5a420c023004a3b6c1708f168f37017c2438019001a210402981fd0f360b3c034878f0f863d4c04a8f2724663c5c0d481c0908310dc79c4487810e0224243824122320064006923321a1121e044808722320064006805303fa02243cd82cf246643440448085035200940e087bd0f8648d43c78069090e100421d823506765614ac091a307661c8412c8364900f0034029479b80c2201c3cd812b2b0120f641e8ff70256424241ec123026240ea3cdc79b2b0a048c420479b907a1adc00c806100be1e6c0d2819d09ee153c2a992c312862336006841b257e01540298a3b0bc648e41c9946707da0ffa3cdc79b119a00642118413260a1402466c34b03322104032835712052106030880780be201a41ec019002a031c3cdc06100be1e6c09388079dde0224817479b80be3b6c0448fd480330064ac4879a8f3b299c54284e914b51e6e07f958482831e6c78181411ec51e6e0a2813f212517d62a08eb08177108c209854f2619006607582cf00c20174006805f003202ec76d8df91dde3d4c011809f024e025421880b71e4e1e7c3c6883d090e01a47b382411e2e087432480571ed20fbc28bc44b08d902eeac49585003203ac167806100ba017c05d8089010e3f5481791190046) (ReplayFast.packedGroup 6 0x24ac032848680cf00c42128413002e019c4c680730c4e076432a86530e421c7436b8a91021e28c415f946d12062a6213bc69705a5043e4db805d07660d642ae899f125629ec03281891c6d026e3b483312435019e01882590826109401882bd1462189c9338a91063e0acc4f0836f0caa26dc324809b00ce0a4c390871107322034404880f25fa4c6c3cc810f14f61554283827713fa226c16982ad02ba257c03a824101310ab6030828d06922a6450b874913d109de1a98934821f1d4c95f409b80ce5612039c2590061019e15e8a31030e24aa018c05d00ce026c018821d057226dc9828e56806300c403380731462233c030805f266a0a7c42089e10c7a07ac98182871532257c1c4817f142e09dc71080871e163b9c783843d021e1454a1b42778062019c0398a31266a0a7c4f088410c7a4c0c00c82770846106c47b852e84ef005c4db81dd0dba49ea04dc03100ce01cc518805d0366026c13288cd054a26da04dc06701360ae44db416f9c0239240468ea080e7006400b8073136e077436e82bd24f5026e121805d04823ab2039c01900be4b744f0832d13fa017415b835b069a099454a88ed142e24ac0d986e706ea491c54c80730fca1ff498d932304d6042c396895f0a0e4cea039ca950d3a24ac211841305a60b6418c929b1522140c2f0925e80cf00c44c6806700e628c4153831b0136257c444817f02de0d7454a83510732285c49588090dce042c3fe932282df00c403380731462026c4af817f1112263418d82a713fa201c1cc880d1012202c97e87fd10b205bc13b8a99055a0b5434b869d15222a5419b8754855b27f4518817f001a015c156873f08d22a543a78a910f2f177c92144698e7e4bac4958a91016a4a6c3a98a5f09ee29ea156ca1700c20d8c495810b25361c6c7ff427782de285ca3a810b125505be3f7835515322a54495869d0dc61d1416a870709ae4a6a04dc03100c2017c04d8a17071605a406c8806813700c40338073146200644fe933b0a0e4c844c6831b054e018402f836d100e036404d8169020e27841c980ab03c62a640b788430e7e1d243a28a9125d62a520b7c80d10124bf43e5931b05aa08344f486970b621cfc36f8a9080e7263400b927500c2017402f8265055a0d5c1a683a513c227f450b892b03c60dd4039895f027f01d40bc810b1dcd01ce18a82c300c2017c992816914de033c06c86c10fe223c43d08183015e03b2033c061002e017c0ec880700e6019c0b7895e80cf26dc030805d00be09dc0338e371bde04fc7114277936e090413b8179125501ce4db86dd002e076493d880714620afc039809b12be05fc120827780ba02ee1218e488137018402f935c80e726dc00b81d900ba017c0338e371bde02344d6406780be00cc04282451e3900ce12290548063019c53d805d0f3628c405d803104ca1e5c0d981cf0442088c4fe831300662a443a986970da24a94169403394f61b7c924925f0e2a297c94c8a9509c65602018c0bb04a200c402e80bb0f3628c40338a7b02ea108c20980611256069408280ff0066384471481291d36140438d921b1d4a1d4c548403392560a4c11c8a7b119e017423482b9055e26344f0831b06de078c1cc880d101e202c3e587990f6a081c04c8073013600cc09d809f00523ab4056c5ef03524ea4305409b80c20174715403181760a4c11c879b146205d4467800d006210c404482b9055e263402989e1063603fc1b781e30732203440487cb0ffa1f7c10382770be206a4495809b0c1621e491a94b7292a1bb408693228137018402f8ee3024e3bca018c0bb0f36019c46a803100c240dc49581a5024e03fc7ee4031852608e45188175119e01840d280ff1256252c37f835506ba285c4fe836d06260e64406880f25fa1e6404d803105aa3e1c34b812b15223f5c38d92ea80630b1421e802500c2049c0568d070bde06a401893aa929724ac53d84230826018454a850109ce40c40938fd6926301a43c787c3038523560d28061200e03fc7d38127125502ee4db88d5129e271405d824525b102ee4db89c500ca019c46a894f0f36017c0448931131a201c07f80bb133e3b4c4a58f1c938b019c46a894f136e1e6c4d68931131a02ec02e899f1cad24c653d846b14921b745188175017627f418982b300a227840d1836f0732203440488a3263624c454a926715221d4c4d8c6972a3926b602e8e5504863a824a7c01711cb08740ec48d5936e1b7400b927b017607723cdc0170f3626dc36e83b324f623b41ac81dc8f37019c02e800d11aa257c0ca879a91ab04f41d9805d002e017c13294df06ae0d6c1d381db11da067c1098cc923fd019e02e800d11ca019c0cd879b80a6015415b8265076e0d6c31988ed0f362a42033c17511ca28c447b89e106de0a7c46a898d047200340298057032e0fbc4af892b00ea019c00c89fc921f018402e805f1dee38140938ee480cf078c18d829f06de14d41cc880d1012203c40587cb0fbe1e6442c820d04ee026404d85b10c52112c2f880670cb211b439f87710ed61d7c41c8a91152a2a6499586970dc6182c38248d580ba0ae413281cf044627f446a865d06261cfc3b5875f0c520e8454a890f153123de51882af11ee1e5a487d31d28e11e5e4c682a70f2d23de02e82af04ca017c0f581cf04460a1c33183890ed60d8a472c9b70dba)) (q (ReplayFast.packedGroup 6 0x53541fe805f29ce5614ac7c0a3100e4d82ac2c45f285e4c5c1e48f7f038f00e402f816d252a071c03554e7812e510440e853128164252a20d09529ce3e624e6c3fd139a51041f45477a8ee39aaa69c4490a7e11b2a3bd47729a5535e1c48288944300e40b28a20a6c300e49b08160a8ef0f247bf9585103a51dc1fe863aa8ef51dca718003281621e491a94d728595616ac2958d87fa56261e48f7f0c7528869b0830e850b0a1451055858a62502ca3bc0971c8d347622f94768b3b16746d486c90d8e0fbc01c83eb07e2347404b8d54ab0314c4905c23f2415346e6ca83f31b6116762ce8da707e255ec6a980971a3555ee01c805f2ae30f2455354538bd6514aa91c0a300be1034207802123ea06ac0b0494b81b2029c934459d87de252c2ce8e98a677118c01c933aa0ff09242f7907ea8530f0ca14551da4ea20daa8dc25d2a6149be9e581d9023e007c1c486f2a0ff546ca7b459d87e21674887809720fd420e04b90828b3f167c937447384d608fc239551ba6724e72a7cc7ff0ef94206264811a8b3b16748404473a77a4ce423954f78aea0924305459d88be0fbc02283e90b4216744d6c8b5135a4f12a6bc2672789534e04b8e48a1030fbca69845f2102252ca6c508187ee420404b9114a9a7534c1f794d729aa536674f83f31d11535e1f783f707e23a44a6ac039262e55dc9a454d387de18eaa66c84d10f13fe626493f89eff017c01c8aa68f4f1e9c7bf812d02663fe27bfc7a71efe3e2aa61c2c705960772a1cd04b0ae2422a020c041287152de8698a0b21a952ae86993bd235d529e170947b87660da2446c045116a055444654778d8e1b2402283eca8eb053c08d4615887e1854313546188ea123a11ac5f10fa620ac0868234a8bf0904866545d84fa056403d5443a536016a3d4d3c10f524e9a8ecc44b089247625c3d3c504fa09e45c3845f008a4a6c1fe83e907ce016c36391e90d1647fa8c9c3f707e2464a9b2c0ff26c950ee9e093071ced421622584472109429e29b8541214d50d62b894138352233aa08cf9927824242a03d29b278a09f413c88b508be0f2401c805f252a4d94553810328224ae49f8c6c707d94a6e1128227278a09f413c88b508be0f24a46803900be2a9c95c83ed0d8e498c94d508187ee0fc484053d380724f361ff8056a147413c85193bd83524fc29dac43f27a54ec61209052a757090486853a98482435a9d0c449271b12ec3fb5383896a17c4a03537584364ba2819c4b9096a40ca90bc039242d4d7606f80d901893fce827812b1fe5057e03e815f11194cfe231933b82c601f299ac14f24d2003c03e53318442014a992c437004e091ca6c9218a643134c268531d80724cda985c40f2607108431352ff803e075a97cc4ad0a654bde2318082a5d30b6c0ef52d98816106431352c7808a22d4962d2b907d94afe4b493bca57717e42d452b98d92039418752ab887e1c8455152778b2614f493b846d254f213441b52a588aa4e0a94dc03900be533446052998fb2535a94ac0fb26c94a3606c8106a50f0b840ef48cf805a233a940c02b274149ee21c938c8eab1a643aa40678e9e019a93bc4552a3549d621794b6989f0c5c627524d8d22517a3fcc4490ff128c601693b090870c6442144a78aa255c2023c047094d11ce21a8a30878f0f1c239524980564a9a452c2c3114909de18c827691ff0dcc47f49e986f227a2922c5b72a45465e22e94d4a0ab10dca7b4fff8aa653aa783c43528693bde18c94769de70de4a3a4ee588ca51ea73bc43b25751cbe0a9872e912f16dc44b4e21886a4dd41eb4d07888255523b3c76725d52a6619494d2952b03748cb48118d922042548c6a724ed08d62f88234940b28141eb4a8d8992140253dc19724d129be3908a1c94cf1ad42c24a5f82a20eac0d04a498986153c27e4a318492504a50ec4c90a05285e502846c941704bc9da49fd8686054408b49e193c20154926805693c300f401d91ff1182016a4e2c153099e04624dbc0ff246526b61c78288933f16040ec498d866e250a2e3c5930b8d257ea99830e92b708e4a7e494b80721dfca48840b2aee4c5a4a3c45b084d24d61f8922692571f043ea490f81820082481c3cb267d23de35486d691e30f1425a844f0fed235629086da919f50ec1eb48cd88ea12a244dc4b5280d22261fa9236908709dc95294268887110c03748418146045a403c3c900924c2a3efc0dd020d1e6e37387068f2f1a8416a45158d3214523aac6050e091cb634985c10dbb0c8436745158c0a1b9c382446986f2251a173c0d301e10b663fe87e484e71a5c139410f83c60822039c69d05a9019e18f86910dce0e7497f87048063019c0188073021e2a44173825f00be188454a846914621d3c16c8e770c8a0a7c15389e125ee2632234c621152a1a44173860111da0d341ab8a17125627f43738319266214543828469116e278497e88a312b60b4c3678203131914564fe892b00c2005402f87410e9a2a6453d92b9248e06644f0819b12be23c40628075021602bc7674487aaba1982234c6e70e0a22dc97e82d5015609a448742e78c02108c209873f0e322a5432382d914621ddc1ab83b71256140453d89fd2536139c18c94c2821f019c018810f0e321dcc3238a3105b32104173410f821e0ab62f09250821f0034029879700ad01ce4db86dd00ce) (q (ReplayFast.packedGroup 6 0x1bc6b285350816103c29441c786160c1c1448d2a820735b4a4782672b66561469940fb812e3482071c0df1902025c64440df81c64464071859d0206071c06f80fb02ce17acae090d082cf10d47ce90da81f703ec06f8d2b26ce00e49d69369020e53549b38039275a088c9b4810702ce0a240f8951a81f7037c31a80fb2922099cad54635a11e422c135909e81f703ec06f8d2b04ce288431a9367285e4d2ca16416587920ffa07dc4632692099c035825d2b55037e0b2929501be4d7484340df88ca50bc03f93c70072017c92a80fb0efe103455580df2ba24db49af40df81be4d34aa740fb807242dc07d93aca6bb059492a919f1faa282c8ce5295a91e099c94a909f21154a56a4782672b2e059403f93c708ca50649ae929501461fa40b05295ab5e56d494a535da91e099cacb8465285e01fc9e3803900be42dca0580df2b464d72a0cc4352b4e288492a8f9d296d2886ad3909f2366282c68391aa82cb523c232942f00fe4f1c21a94192b7a28840b28f9d1a7105969e3816508ca50bc03f8039061e571c9af4a2188ca50bc03f93c704462884165951aab7b099cacb8a212b5556e60d49360ab5710d483f909f21ad569e84f8fdaa83350649e3813d24aa3f5481787a92339565e84f8db0838f038c74c4103a346038e2ce81c72b2e56ac071810320c1548e25c92748207038c08195232b4d5476a8e846cab4f413484c956b8bd65702a91c10301c610aca47826720fe41329a6c6870ce6123c050410381c610ac01c95b1020634ac9a6936926ce041ca6ad395285b00e4a1795af05120bfca91877ea6cf0c14ab5534d84ce00e402f846302ce01049a693532b7e0a24a9682ff047256f4adc4d2ba69218d62059554820700e4ad8842b291e4f1c13380d91a56088c08190b7020e0ca411f94d50ad609740ef41039a56088c9e380392b620364a47826700fe10ac08181072b4e15ac11f94d48207088ca478465007256c402f81030652099c31a806f03ae11040d39411285918d6133842b04724d9c22084c30c6a56f62b594d58bde482c7108879000648d4a16463583b6007c31a8426a6cf17bca08942d0006069c9b38e20a8231f5492b94109a57523c133846507fe34aca6a55b180aa4eb41ff53618aea233a9abca17244d34ae84f8d2aa16f11949e3807f26c256ba071d5cd012e10ac1e180e32b8656dc9ab95c92b7a4954ad88839106e205c91390b3216242dc25a9274ab7b00e402f948f278e03640b695d50146040cade5357807257649ab830506120364ae25357ab6e5764111842b29224da408392552b6220e499595c90072017cadf82890bde4d5a9b4c2f726d1576623293c700fe50bc06c816d26c2575692a91291f6e282c89355c3812e5734071846328324c5c9a4813d2b86495413385ef2b2610ac1e195d5005a575e2ba8e20abab42ac80090b1088e12e40928834aba715d44ad55d1ab5a0c3aae1c4632692099c0208167085600e402f82232b864d34adf828905fe54b4adc82390ad617bc9ab8e2110f2000cae7d2352855570e231807f262e04f40b39419202a356ca058fb70f52341c89355b988c64d2498b804102ce00e402f934d2b8628829a6c463269201040b3934cab4f118c9a493170082059c01c805f144256fcadc40e380720ffcad380e32962523c32e40e3a72a4c241098039285e4c5c071816d26c225b2ad3d3090072118c9a495a72961573601c805507fe00e4aae55cb814e0082ae4d395285d571e231816700824db2ae2c28900f5570eadf81f103b55706016857504923882adfc103018256f63bf840d0de556ee16395b98596076aadbc4470892444aadad3492b5e07ac17c822aab67097403555b188da534c8cac54322651116222844708924d247fd9194ab5f50bc0b69316ab4f00e4ad38aab2aa956aead59096a6c300e49b095ad95561dfaad5c097225956a69e091c4ab4f118c0b380412b39569601693c2ab4707240e780212b431034037559f858e0b2c33b86890b0a076a050c0fb0142031aacec22104260c3aacdc26728ed4d5e0d5952d03b608e49ab5597ab2e39aaaccc2391c41565e04b8e40a81728849b0940aab2b3abc7548e2b0bd64e32ac8c2a1052e2d82ac7c0d9061d48de4109236a0a703ec05080e89ff7099c84f41c78072167402f83c908be071c9a48aa70c760ff4829912d08be4d2401c83c900be2a9c31d83fd1ff6414e8298267215e5616913881d0fb251de2f782432739414e04b82670856427c8295441942e0f4a84fc56d213d414e133907f20a5427e2f7823f2b0a000c7104f9da44e15d484f495b8bd638820e3c59d28ee3e748968f9d08be0f247bf9317285e256ca20845f262e3e744ad958f07923dfca1781c6ab1f0f247bf805f2b1d256e22f9317027a0f247bf94d507fa5644a0c912b1f6e40542f7856d00561ea4710895b224d5646ac89060ab2708e40355591885644ac8948fb729a600aca73c839102e538aa20ca21042606aca8d4f9d9f3a3feaa05d29502d93fee04b90969f3b117c9a4826707923dfca6a83fd262e50bc215805f29ce3e7451082f7042606ac403938f0182076c2b580971ff6427eac0881c9ff70f5c001958521293e7622f9419262e04f41e48f7f29aa0ff404b9441103a14c4a058f9d1ff61ea4683909eab0b502c99c942ca9cf117c98b83c91efe) (ReplayFast.packedGroup 6 0x37c6b0806d014204f40ad8da51b86059c411806b0472000a31dc43521a2467c31d91a49b87028488c813d0142037c6b0806d1b3a36940ac8dc30f520554232934904ce00e403f843500d61dfc11c8aab1b9a4d940fe95b91a763f4cad54dcd99d63f4cad34dc3886a3e748694dad886a3e748684da5ab6635826cec0a12345366e052848e9133153c26188989ac3028474c4851886a0f0c8569123221a489c41988149047434c8d7956b2235059e21a83c3223a42b489184551045000e25c84350786059c2f595c121aa115444d826b28a6205441a938b09d2000c1ea463b88aa50a2304c15b1b5e36b44b443e1807201ea050c0df01420f841f893e30c120fbc98f806d1ac2017c01c933710a20f24553863a90a310ac1e19189230e463c8168fcf0a6e548c42884049ac30fbc8c68dcd0c75215e2028857274d214e2f5862e8c130fc41f7803900aa04143bf8aab27c218ec6cd43bb87761822411c4bb0bd63fea31ad3c110a61012222c5ef1c41101625c8485025213b21f0c0df014210146b093e324aa4c7c1f09127225210ac1e18e5b106e4054a91912e87c34c7c1f093e30c6a473481e844b04d612e422243e1a63e49546ce83c30856370c9f191d90072471c6e0903b0bd612ec11f847304d64e84a18938b21be20dc4118885000a4cc4848846d26f603f49a6850b07c2461a6ced25527c6470a6b0c40524aa4f8c8e291cb0a6e1124215846d08560f0c41b938323a5101621584051ac236726cfc2672b093586772807f00724f1c0aa8d9f24aa18d46b08d5f23fe3f4caa780529b3f4f8c01c8d651ac647fc7e9933100a644ec85981fd28ad367603f8ee51ada35ac01c93c723fe055499880531fa642d40fe913d035215c4ac988ce880b10146d24445847e17bc21583c328621fdc9c5883910f22054001846d2a3614a2202c07f1dca00e492a93c702aa101431a84451b8637047e94635889210ac1e1863499db527c72d4445a91e099c92a8445213e3762222d255291e099c6ed807f1dca47fc998842b21d910169e38155291e099c01c93e300fe3b946768447080a51e46cf8d9d1fa5101620295c127c600e422294b71a3a4d34848909f21e533b6772807f00724f8c9e3815519da3714ad68fd299db3b9403f803927c64954a478267278e05546ea813d2ac610ac1e194b720861ea425c8ced07fe34749a691ff00a60cb4a508535034933b69f1803900fe3b9499b805519da47fa6eacdd71baa475c7e9d1ff26da014a6d2c03924aa4f1c0aa95ad23ba10ac87a853708923b942368839102e56a48f0959528f236947e9936d26c9565621590f50892477429b846d1072205cad491e100724f8c03f8ee52b2a34749a691ff2122014c0fe90e528164742acac0391fa60ffc99b51e1807201fc77283db1b9e3f941879365266e08a611483fea1eb00e49f1807f1dca378c8ff830f2662014c87a81fd04524f248f051dd807201fc7728ddd23fe0c3c998805321de07f4114940b23b944d689a91110b2644e2aa7c1fd1ac2357c89a959d28ae42c2a8dc4e32931535636486c50a59376e84f8ddaa1db427c83f90eca087427c82154b7a13e377aa2bc02d288d475e84f91d6a85f120427f542d84d617c4a0cc1a92715502e21593c98ae208eca0940a181be02841f783f707e2326c64b8eab1d1600e49b4c45f07d222d42d0815902aa4d7e9b691ff00b54d764158884814302847354ffb905a489a72ec5ef2b81396e224945699431d6c1464813829e49a2050c0df00724f8c75680a11026328472d935f26ca4cdc64d8e5d04524f849b44e5d9cba0ffc7fd93c49027028406f93e30072424499880ff19364d74111805707fa204c64b93e09027204c9afc42b252b384c7548ea7119b4a549e040a181be4d7c07f8c9b01420b3416380c48143037c9af80ff266200e499b936527c64f24114821907fa25a403d819d07064db482988cd01414f2606f83ff278a22d40f5896905ba0cb406681a509ee09941b4535f9d5a00e4215935f26d2119491f826720fe395a9b4ceaf2ad6395a72dc4050892570472d535f992e4d7406f80390446015c1fe93e32662326c07e90911d5a017c9f0881326be4cb403d8415082e4da48ff86f303564f242a9865ea7934e1c9b386b308ee12529b4c42b07860e9c1c481a128ea14d42369595106d4d7e06f93e32662326c01c909127c24d74111805702b206544b4819703564d7a9b3c1d903b60b8c1ae84ff092a0f2c23b8020a6bf177c2eb865f03b63ffc38d82e3092a1de4341873ca6bb326c64b80df007242449f0865ca69b017c1e4845f278a22d40ac89690de607dc40883eca66300e484895b100a60f2422f8d1d116a084c7bf8159257d42460829330994310ac6418ca12122327294ac537142d42de0f5822a9cbb10ac72e8eb51d7a424691385370892285a695c03926ca03fc10982212b6225a445a4d15886a0f5c92c860e9443006c06248338bd611443fb482f870e1cea378c5eb0aea090c71046358a6e12d4a5045ff905e20ca2cec5a507d9166624290908a5317bc11f860c83e3007c0d684270de217fa0e3d1cb274240fa081c5eb0c1903ee39986fc81c7157c9e4859881bf037c6d480df1a3a1b14364859d0856038c07d8d6d1a2a355422381031ae217ac0e38d33244e00b42ba92571c4220ec11c94d308da))))) (q (q (q (ReplayFast.packedGroup 6 0x334e25d93b72621253e0f880892439226e10f903c87d700fc1f544098e0617ac21b83c30a7212d444d840910f20f3c30341f1804e10dc12281f10ada253a0f8ccd31bb607c40368601238209441d9821d057e09ec13f80891a5636cc6d88dac99a707c42f78cd319a2376c12883b3048a01b430080271c4215ac10e88e5057e4d6c32c81ab04fe475a8e0c6010cb136b68ff8011246534ae10e88e503ae0b1c1718dad043a34aa8d8d39b2781420607580be9fc303fc10e93592465181e2f586069bb707c42f48245004e11124a7c81907ad17a62ba856d21c513d6170894e89e70b1c164835e83e309140f88ddb00da13cc326808921ba3f848e0881d0fb24d0a279c64d004e376c04481f100da089c1d9908101fe06740d2805326f2003c01e803b09021fa406293e528460b1c40e88150a621e4c2798555091e057433e830e89e703fc1138053005e004c00683b3033a04f49bc903d034a10dc2a784f509e6119c418842700f217a4305857504ea436a840c437004e02247f0881d0a6242048c285eb12b618342ba870321a542060138437103e1e440348089269a3e9c09390db04ea20543c9881d0fb2436c80385ef046650ac22c833b000a01e409e90809fc3489c868494f944254c227cd32b0fa6183411986ff06760d920f8c0271bb60224326821f00da180481e84f9238217ac710856b03e246c4a1d91c71fc113e621b80271bb60224326821f09f20ecc12882bf04ce471c8c285eb12b615ac0ec81a7129e1834381919c929f573c43c44f9843e40f40138ddb0112193430081f10ad6256c8d241f184a20ecc15f88e5129e077ca6181ad03560b8c1488307071e0e248da81a106ca153c27c846703e146c604491b0a6cf03fc9b94ddb848a009c6ed8f17269b15d42224ddba69a089c01384370766094415f864d04ce3b6c7b4895b0ad64f2c47281a7035650ac14887d913fa1e3c6ed8eeea69b09148e380270c9a3c5cae98f68a4df1fa49be51c7844e03fc9b985d70fdf0944943406d8cae1fbc036824d238e0fdc1f7927321a248c601f9204a38f0fbc940803f240a438a036c7ef0cae49bc30783f70ada193c1f78027086e49cc8d2803f0bd64cdc90292311faa434443e860300da495c8ce83d90e3650ba036cfd5004e10dc1e185510aa6467c8ce91c708ae39dc099848500d94a0693983f12315183e04491a080db01b43075273a3420fcc8bd526f8cae1fbc7b283f71ea548761f7821d00ae00fc87a51d9954e47fa3f7c6570fde476412280270112373422251fb953251ea3f7c64f0cae476412287ee9b5b19ec2c247ef804e36b40138089043a0ef48dc85eb1c4215ac12882bf03be1fbc17091e1a35650ec7ed51d9848a47623f7c3bd0aa63f3ca7495351ffe1c6c07e81050342518ca3d8365127622441c78779079611dc9be87ef0de534aeab08d2aa3bb15b44ad51d9804e36b432b8f64a3af47fc91951d1807e0ffa8e5c1a501b206828e3cf07233a12147ea5185a35e50ec7ef513da46a4f52307c81d102a207c29887f70f22183c2708068a1eb3d4c1f88f46a1db102c295503d87fa552a7e7c0ff034934ae8ff938e8c07009c099848524f639dc036c4070f1a48ac3c59257086a180a001c06d225a01b40018437223234ac8578575049a00e47e783ef07ee0fc4895910f08be51e41f4912f0b22112c2f5860b10f221349fd862e9f9f09342ba8039004e256c913912f103a11943ec8fce9a57000c122806d223234ac1f783f71bae44aa695c06d000634ac7db943b224e40f46ae8d5b086e009c1e193e3206e44a489785eb12b64c9c879856b225640541118813099251d400d93cb06a2076a81ed03d223134ae695806d2232000c81ec09320c140e645a8155208536b62f793269a5703fc998406d80da468c81c93e300da000c21b80270496467c81e8d2b1faa36b48768465265a04f40a78101205d43b68688473234936b66d38da9266240dc07e91a5208617ac8bd8e2107e60fbc6eb91a09a57369c6d480391a564cdc1f78daca07b01b481c93e3233e369c6d48003049600e421b80270786017c2b5856d0aea46848688223275a480484890371a5603f41f791a51faa17aca1d919d21da4cb403d840b082e40f424090f3205e51d493783550a0543ce0939409294943b601c9091275a088c02f819712d206ac9b350b59fb640d408091b2a08700e484893e3079234747bf934ca07b088c013937f103a206c9d687d90f3e03ac90e8009034e47ea81cc06d000602448435037807242449f0502da3a215c48724ffb8bd648c27e7d59b247d3e760998703147d376e09380689bb3113c9c64dc39b8646e26ebc0392401375616380c89b9b15d42b690d69b870fcc8c24da58dfe49ca429c44b10a5358607887a32a21233e192830e81bf358c67f810119c102862b888ce80db0254001c0a12232028406f8d61263e40bc00191a327c656cc036400381be358403f8ee508ca000c1f780a100720154082877f155636a495f4d9d89724a02428c04508be0fa4411d3c503ee26b2001c0a101be000c4118d61263e40dc80990390bd65704ad990069047000c05080df10464c7c81b9013086a56cc7ce90069047000c05080df1c5218ee2328167829e4cb2036c63b0976467a001cd61014201b46ce8003116a36949e38823097236b442840039b3a) (ReplayFast.packedGroup 6 0x224042908a8383194c7fe40119ffa194c7ac80931e1203fca9a853500223ff43298f5903823dbc21b802707862abc3248839106e3de43c48817089617c4034840907a907060088ffd0ca63d6421b80270382024c78441c18e4209647ac80ff1b9a54d4a53947b03fa14d478d82cf155e06a441c87bf038133166618cc50d19402e21085029ffb402c7fe500d811246da805c1830112468a7fec1831ecd3f9e05180c49fc3132c2994f5b84823fca6d2d0a102563ff2008c011010a36926eac24121dd374e120900c9b4b00446d280892116373410e93a89b9b03fc02d91d100a536961138239030602243298da49b6f09048254da5a11a36d46db80ff07660afc029819d001e00f401d838f0fd20c3a68acad70a82090482c4ad78482413a008c0111b8a089c0c180931eb62b5c1208f1495af16043f740118472004478482411e360b847f04aaf8c9211b42258f78813b0274a5a40118306194c11c8aaf044e1fbca988581002226dc78544dd89ba1fda55ac721087e189a558c67d091d2abe1208f1c9243116425d8145295d0b663908614856f015c9f7805a84ff4fa44a186a703b509ee13d827e84670b346ea41838c0201b40c18251124208cc10e88811ba5060e013843700da09144908233156a2b5c30085891b9a0f5c40f879100d204b40918183030e2abc16c8dc9056e307c0288ab0955f37343008589178a2abc0288dc921f52b5ea46908b23ba423a55ac0931a2908ce490900b27fe175c490900b04a2089ca018fe71b4a00e4122806d26ea4f2c3f7810701b201f403d8417056a04641198ad702fe2ad216cc2d91f4d402e0138437048a369487483d7103e1e44034812d02460b6480550fba4523e9a874c575201743447f3c0931b4b17bc12280271b4a15ac7104da59242345403682512806089c01c8245004e4dd40ec87ef020e069c06c807d00f6102c20b8267285648d4a0888791b4a22ca68ac245004e4d34036904c9103094444049219a2a02144908d159a2a01b4abf4d1580da3c0a16cc3d7103a1f643e195850bde06a40e18d152442525434e831505aa1b9c1ba82d92645376e33b89429ba74ffc6e8c3ff280622d406c81072ac20b6c1d793750aca161435683689b93501c9e94dc7858e0b2c0eb4dc581263d6213fc27f061d368690d89430d52140a68dd43b209d233e16388ce91030b843f79531003606b492e80ca8467048c0968f86838b15ac27c406d80da08cc0e283ef129e2202498cd1b07ee0fc46d04881926249ca119c881038b0714036882b00da52340e28027048a371411941c5844e372432b8793038a089c6e48dc704720ecc15f4dc980da09e4113803928ba071432b82451b8e375c9d690910bae03f4add8dd3061d371e01385ef1c4215d48744dc58bd6009c2f48e209b5b1f449de4a3fa4e6253e01c945d291a117c68e93c528860fa413c867f23fd07160e2873f00da1804a468658846708cc222493187de0fdc43ed2811b92371c22f9443020a2232415d3ff26620ffc07e904289f309449ba44df864254520e2c4df09f201b443e81c500da2e1ca46882a90fb2e1c9f186ec89bf13e403693e3291a2e1c113936510620914a1d8fe70e06009c21b83c30bd6040c51f887910fa1fdc92b84df284513e627c888187de485c036482ba34a0fc48c746eda33e0fc48c444f980da52341228027088a1bb410f806d0ad600e49f193ff170e4cc4a2e883101fa56ec2e784f9270a37447e944f980da1bb4998821f048a10dc41588810f2617ac13382af056a4a9427c8884910301b410f95bb007251749f18daf23fe09e43c9482b8dda087c41585eb086e130441f885f254a099c3c9482b8dda01b401c945d27c6087c1288793298609e46e291fe8f270ecc8f746ed80da5234122806d27c62e1c41886ed21ce47349139257107610dc26091a48ddb01b49f18831004e10dc4ad857521c21bb426090d08ddb1c9c013895b0aea17ac0368039086e0f0c41c883f106e4cac40b882b10be50240819423096618c437f848104ce4d2403d840b029e140c8054603860616ba260c53d08d9102626f87f687b310dc73b9307249108ce2ba856d21f507c62ba927a838b1154204406d838a0f6403681f10c9a08ca1ecc1c507b237348688245004e10dc37681fd126207c4376822500da49cc22e83ef007e0fa42d286c707ce4cdc1228da71faa180c093919d205e1324a9988c10982297c2a788108ddb07c493983ef2a9513066d38fd5061e049c4fe902e87b3193403641c583e20fdc6d681f100da0224a3c90f480db1e4c8d28793038a07c4036823387de48c4939406d80da07c40e28793234e487422c85eb048a009c21b83c3129e15ac305887910fa220491a884d0fee495c3c883d900d211c426f827504664a949bd86ed021a13044028ef2929f07140f8821f07de09449ad92048f27253c0e2c1c5234a0f0c21b802700da09140e28ddb0f2617ac12284371ea6182c89e88788f2717ac78a90dd08b209d4305887911021e4c91a884d0fee1e44a158233254a01a4002833b021a435403c9007027a52026edc1c51a5715d486841c59a5601b4300865903e209141f78027086e376c2ba940d10fa22043e092570f220f64034808903524d9c0e280b51db5376e0448f16817f206c3cf80be9b5b02247b24d2b81123da2278d22b09e1)) (q (ReplayFast.packedGroup 6 0x194c0af8b8504ce0014a4683ff280e33bc0b1459984b2194c0af8b8504fa09e41338005291a0ffca0386551a4a058e0498437004e3de4034878f0fb237120afc16302be08e45c2821d0ca6371ca01827d04f200141d7c3ff1a3a22d406c8d3d061d058e00287d102be36dc11c8b8504fa09e4002887d0072523432a86531b922b5c231807d02c60ebc68a8f5b0aba12442cc8b10875f00e4231807d02c63724a46805f0e42130c21f83ff0792109c2fc85fb0b520d241f6851f094a13ec24a86770d6e4ae41d7836095af36dc11c8437004e336c2ad8d0f15ae34542cc83d51036495c032922b107613b42018bb499b736dc8428cfc82bf00140af87d1a53633ea0afc00510fa00e43e8940304aa371c6868d3b0ca6336c68d83ff08be057c69ed37505b60cbc30c83689a77194c6e44d0d8fa20954a018b8504fa09e4002948d00be10fc3298dc90caa0ffc692845f0082130c6864d2587fe156c6874d0d87fe041c1e48329084e184c0ef47d1970a099c43e8437004e00e4a4687d108c601f40b18cef0ca6372468687a72531346e24887a70b322b6a677c03908c601f45c28279000a523402f843f09861c84280851f0ca60ffc1e483ed2576109a3e8cb8504fa09e4002887d291a194c6e482590caa099c21b83ff212a156c6878cef1a1a1f44ad24d0f916a117c21f8721146214040b6842105f20c0455a923d258d16662cc8f989a1b33bc851943b1a7533f621b8db72762090482c9057209249dc828441990fa106267dc22707fd2e169e28005170a0ffa678c1bd0b822292677cd1b1f212ed623690a71769336e66d943b1a492ed684e84c121492e1643e86530833060c20c8183212d106604991a2800b21f490b800519de2e14159887d242e00146778b8500724cdc9ff8183247e01ec2058419027a053c5da9537048234f25dac2390cee1a242c582411a9233ec31387211a7e1ea466e4b858472253c01c945d27fe523402d8cf104f216b45c28bb523fe09046a24cf1807201ec0ca82be99df485c0029309056652340fe8039266e4f8c9ff887d086e009c1e1807b029e33bc6788d0d2a6d33c60a78437004e0f0ca1a8cdf1a9a33f48468d4299df00e403d814f27c652346778cf12a6d2e167d091ff0cee1a249208b849823304458380b5187133c66f08d0f1bce42346784d0da86a33746a58d41211a33ea677cd0d19de37948468dde976b09046a34005800a4ffc5da8fdd81264eaa7d0c66f0cf61b0c5c24bb5800a4ffc87d4005800a0acc5da800504ce485c9ff887d030652346e48fdd01264ffc43e948d212a41342b88259169e2f1491e8bc70b762f2432a956e9a774ef47d04bb5800a099c90b93ff10fa10dc0138039291a017c80681fd05560ac487489ab176a05fc0c38b3700d21e3c55395770fb234ec9de8dbaa01b523421b887d27fe485c0028267004e3724840900d21a210dc01395a5103e1e44034812d1fa94036847904b1b5b36b4ad24b858b162e127cfd1bd21b236b48064005a7fe00147cf809321f709048264f9fa7fe4eac002cf9f0126485c9ff887d000a07f421b9095286a41327cfd21727fe21f400281fd21a210dca1a91a0800b001401c807b242e372402d80d9020e0cbc3c5c259057d00169e2921727fe21f40c18437291a425c3c58f9f1b9207f404991bd21b2460c8db800521b202848db438b87160d22874d04b2872504a518c721151900160028a308f1710dc013812d00d21e2c92b8093201b4364ad291b69fbb425c7ee809320193f7687480931fb943a621b8027025a01a43c787d923a64ef48724f9f9fba024c7cf508d8be243ca81ac51f095521f643e83ef27fe10dc013948d206a16c41fb908d04ce49cc86893ab210e4694a0393bd1faa04b494c508da06a0fdc2d893c524e540d643e83ef27fe10dc013948d206a4a049e2940704ce42040499094a1033f6c84590d723724ea4096806924064ef2389c7132ab140d61f79216a01b091496b4f7b869e04727bcc12d02623f5a78dc67925153b8692d8be49b8b46949de90d09b330fc46cc487d80da21f251fca3f07ee0fcc12090c8947f4ea41f8945e90fb0fbc43e85b107ee28fa43ec3ef1b8a194c43e4dc59b8a2e1c8c64dc587de253ca8b401180224f2a459d25d0d0e125211bd43d0239086e7f2943b238908461208fae838300d451840bd843a4d6c0ef9233059e4202008c21b04220c3a004c8b31e36070400886490caa3714004808923c1002600881c111663c6c32486551b8a009c11c8089081201948d58fdb23723b8430c8fdb2782206c3cf881d0fb212141d9947b06ca0b3c4a9833b017a0afc0048267046d10169e0881b24561e7c24287a9013e101409e953b01713b869e0881508b210240448239086e0f0c9d493830be208749e591b30fee271425c90349b8b3b847b78f591ef2549c7bd48b39b8a022478d843f038210dc01386490caa10248dc91bb08b222cc2b5861907ae207442f8aa323661c9c13a85f10c6122ce044840904ea17c421f802704b21c8455a8aa3084246cc459884d25493e5e1c483649b8b07047cb8dc51e113e5e0e08f5903823c6c21b8027087e09643908aa31eea112432a8f7b098220e440b861587ae0f542b584810c293c6e0e08183201a3dda557d23527391efe04480851f2d183e0c191a2802300440e0860e8813) (q (ReplayFast.packedGroup 6 0x409c9de812725310896811812721e601a41e2878f0fb2089220cc3b3007251740a7949d07710ef60028e7d0437086c002809320e10cf6002865322c10b7e218821a844b4ef485c421b800a453210bc0411c1e00a47284041804a008c7d24005808200149ff940707fe0014020821d0fde00142eb93fe800b524c00241c58486070a002c0410fa20014a4681c5195a32bc0209381291a00140e280391cc2086c7648d9f247e118c75f8ea3244e495c41d843529a6392a0e2c005077a395a020c217275e523441581c50082106210bd48d1056071402090e6838b0fbc9ff93092536089c0afc15f21ae0fcc864415f87e20fdc8664041a926010205cc217044a00e4a2e8301061a54dc95f82ab2a71010602080b9280603f4821821d0072517400293cd0226325c64d8fd2822708749ff80390b9e4e1205cc82b05bd0106020882b022607140af80b91f51057e10d833c817300e405c8463267e4c5c09e802b21c6477411c806f0882057a0e2c041022620ac10d81c5067b4ffc1298dd0838b086c8724113905602dc7d480b7007220ac05c8463267e4c5c09e954902bd02e6870904d1416495486f40b7844e4c2401c80531116102c98b928d0652094c2eb81de8083001474c80051c260014415821b20aa1bc427c8267016e02e423180410056112ca468e571d56500ca71856d020e207492b8337065e14c442f883b0c0e4dec23686590dfe1c9429a8778817300ac7548e411d56539ca6940b78056099c4158005078600e4113903d00a603ac4a5850708c6010499f807d020e395c09e8c95193239047458e2b016e07141eb40b7813e0484225881d102a206c92b885f23fa49d43cf883b26f6214c08984bf097a02dc05c846d0b2a0cf435185471189252e2f58ea91c82534c41f885f254a223632b8eb089f320ac002894f007201ec113805700a6395c94685d709f120ae01c948d111a20ac1f780572536089c6e183f107ee466a415c82b111a086ca4691d2911b00e44a583ef00ae089c94d85fa90fb21f48db83f3230521f61f883f7233120ae43e888d1055253e01c93c500f60ffc4b6494b929617ac6cf8575105600e4016923f08165664037494b9296099c10d8fe51056086c3bf84412b5220743ec95932779252e4158039247e223620594ac90570ef4415487d9b3e4d22415d48d0833001475743bd877a106437847b18486256a378c21b000a3ab22ccc02d2ba5106601686f0877b001474c821b000a00e41f88e8b08be4f1413383ef07e23a2c75683e928ee16443ed88528437194c10d87b104b600144158e56843700e43d8821b280e166499b421b80721ec4a2e825b000a52341de8225042e086c6578cad2a6e47fc4b482b10339086e3d883bd10fa096c0028419043521f601c814f056601ea10dc3bd044e4a6c002825b0f624f8c33f821b102a0f0c4a585f11c564e8475443bd8f6221f4996814f027a4d2413c803928ba4f8c12d8005291a194c4a7888d1c3a3a8c6578cad1d7e3b1471987a90856071c8ff95a51d72495c41d84c1077a3b32446c653129e1ec443e932d029e4f8c12d8005083222324a7c7b104b600141f7894f0cfd223610d8815078638ac2f8888c929719fc1e18e891d3e3a7471485f11bb22054ad2487d88be00e432993cc8f6321f400286531296096c3d8494b95ae10ac4a54ad784b6001474c825b000a523475780050ca6195412d844b0436390492b8eb11076151c236494b84b6001474c488da8123aa22e3c5710b8d21f6002825b04fa395a409c02d284a4ef23e8d407000a0fbc90b867e8f63562c74c467fa9b20fc41fb8e908c1f39541f88e528bf749cc1fb92808a87150c29b8e4489e710ac2198e9a875f041c029427d8ca609549ff83ff278a09e413e83ae883310ac74c42df800a395a10dd5a51d5508463d8939c838f112c2248ebe830704c47f9415fa0121ea486f400582be060c9b2940719f600120c1c2df02be001443e8183038e086c20c83ff116a04f40aa814f2086374c6ea87a90421106610d8239038e057c1d982df10fa060ca468227057e468c32b82791b9e13cc20c91d289e700e4a2e94031b8e47fa20ccdd50422549c8ea421b838e0b7c43e81830435071e0af83b305be0014a4681c7047213cc20c83ff1a3a117c4468105077a196220cc15f0766071c11c8227057e09e427982df0072517443e8183260a500c6e791fe838f057c1d982df007251749f1800510fa060c21b948d038e0ffc68e845f116a4f1499a815504ce09e482184191f3e47fc8e9844b0bf5071e16f887d0306523430781c723a5183e16f887d0c1d071e0e3815f07660b7c01c945d10fa060c0a783b91026252c03d82cd04f2373c7e941c782be4f8c16f887d030640fc7f28437004e0f0c09380690f0e17c40e345fb830610dc01383c3034a14d481f85fb107211b22fdc78900d2049c7d781a90469166667d93648773053c0ce42df82be001432983ff1a3a117ca46803927c622d40aa8419111a0ee402f945d07924f1413c91d9029e19540d282591a3a117c44683b90792017c2aa872106ca51ec1a482df0d061a049da44198d1619fca7943bd877a058e2a981a482bf10645c2827d04f200140b1823902be0ebe329821d1b8e0ebca01415f82c63f740af416382c608745c29403000a09543298dc704fa09e41d741638b32) (ReplayFast.packedGroup 6 0x36d22f6c45510b915ce2b985ec867f0b1419f4a1380564e92210c4212841273601f89cc8b4700e450993e08ad3088c81e41ad835a168c2b44dd3840610cc9e44dd18c72547a6e7c51f27753726015840492d30b1c19389689b8b03fc0ce4dc3826648bc73b4db7810e3b5a6cfd3e9018936660f592bf050d363631e83910e6d353600780569a97021c7dc4d4995fe0a9c5634d47848e092c8774d459eda44cc0438eb29a8730441444d139a2645826a0c5e9205934fe15993529a7b0e0c1c781a29a770e3c1474d25871e4ae268dc743185530b63a087471859345e8809127090a3eda180c3010d1612aa68ace79006a37ca67eccfd2995344e126824b2151343e8b08e6504923942686ccfd22c215bc7284cfd8ada15c472f44d3856642da1a3c4d3068d33ee38b93de928f133c03083c9128d33be0a9926899b700e497b4cd5847650b2662c005001132d63b985d50db1210e3a788428fbf066c19787de995f0b4ca28820a995b0c5c05982d69953175491d4ab18cde2ac264cc2e103b9036e06c80db00f931d663a91c90a6e469a64ad1191cd62e7e0448f2696c32e7c5aa829916c12e7e14e82a3173d31d629c853d233917e68e7919f0a82470a2b4c5f90ad1304691f838f00f92e1e0ec83272b3a4df4ae548c588f60384054488f8d52250a429c0df088a01b45c340df98ea0224665800501be0aae01c82ff05fa3dfc1448233882a48fa06fc00518ea02542228039055633fc9f18d63097635ac608802708560b1c232932d027a037c447806510a62314abd89311abe14dc3d494a319c2120411940df858e0b3491180de98ff011422f83e898eb325c63a808f2936524c6b54c75a93630444f08cd4970b49545c24c49858e0b349114c119b1a30446a780952936322a608c25b000a2ed66458b87811232fa5c2c6770d160b1c166848f0195252e26782c9059a252a56bc72109fd2aae10193c8918b097c4624a318bee10fca2c4a0b81fe1252119c0ff046527860028002929f0b241638257129d25b614882be929f0ecc1af494b82a6047a462c2c9058e1c841b342ab85920b34155488f847a0904698488b90e61faa443c23d195121ee025802090c3130c281485384be16049b5444590a6111404b809518fd214e2228293012e023c68b8cb5109b526c00148338d1219dc16582c704ba07740eb82230b091ebe01a87948c4b18942c6462d8f5e4e9a222c833088a02343168089292631fa419c0050c59111631686890d0a19dc3458cb5012631d412d8253104a335465b8cc5197e0fc41218575005a1112412c05d0f15094e12987d08fdf36646bf47d1843a371a3d9c43f27d91e2e16582cd07924e62316cd130c5a024c643462f8d3a1e6a316cd4f2936000c65d808d1a2516b621d8437229d0d1e051834702391416121860689e704bc73f44bd8d6649aa20cc435083100068ee8ffb000248dc43c4441a49654f493181d8867b094410f82e106790f8e20b8502867b032c00d953084fb10dc279421b885a141441c8e5a822710fc51840b986420822002c33d000902de2f584510c5e221444387d3104a0f8ca154005816e00146bf80b9280603f4821803928ba08748ff8113279902de10d80b9000a02dc13e826122c109f605c800504fa3a0a05bc0050172087410d85ad088202dca039401097a39e205bc0b9043618049ff87b304a602dc6e845ad9b8e094c6454441843602e422094010816222c3d944418882086c05c8005016e39f225ec40b111511061ed940501710ef62d883fe817302e419ec0051b0109e612185ef0ade21ec2364211897604047998401042102e605c948d000a458a05cc0050072017c05c82792ae235ca13cc005007209e4555833d0efe322a19ec2c7059a35e404992231a2d09e600280391a6a339413c8c8b155652b213cc0051af200e4a7a82791b0a512c0498d1684f30f1416482cd000a00e413c8d010126345c155c14f00fa105c08f4279805217c412090f28173524c05c4217885e10b48b540b981724e041de40b980721f44a2e821701720cf402940b98072517405c88c0842f085c0028fc2842f1fbc15587d104f2085c21887b2842f0aac3d980390fa24f8c0028217278a01ec09e814f228e407c16fc2410201085e3e8821705be22d41ff885285bf099c9f18005027a053c1208029097a110213cc00504f24f148a042798072517413c91ff0566014a155c7ef000a0aac16f8e7c883310f42178e7a8557085c3e883db07fe1064a5d8005007218b473e82ab0f1601ea155c59307b600e4a2e948d04f247fc2d6805b055609045e3478b80721f44a2e800502aa230402d91ff032a09e43c591608c5b164c22883c507b64f8c002948d0c0217ac121856f0b12182c62488790b5a169c410884d10660bdc343867327ba18b424a92830a2230447e34853807251744f04419842e00144298e81000a085c8a9843121861f449f184191f9245bc8a49029116a090442fc13d0201214e1ed80390fa2517410b882b87fe27823f7c00521791f4610b83bd129e0abc03547b3800a39f2378c7b310c1181e2f8888f277913e612182451ca112fe4d081bd13710cf68ff82792921085ea498216844b03742574217800a39f419e8245067a10f41de85eb000a085c20c8fc327c62e1c01c800522ba0894133807b027a12f608090228883)))) (q (q (ReplayFast.packedGroup 6 0x194432283bf032a43ec54c82d9160a4df402b83fd01fe0fbc97392830cea19c4a848737088607bc6a290431676019463341ef8bf2211c8248b130a1a2b240dd81ee908f46e442384e917a20a8c0328e6a960b010c03e4443a5b246ac981852e83df43e487b90eb21823eb4a9390d483db2d8464a40e381c6084c54c40e386b20d5c15e92d9060607ac0f6923f08860ca460d81ef05b2038c5828213043201441f48b0b077e191c584905718d606245949135216215c46344b298122022c6fd4b0b8432084c1ac835706520d2c0ca80ff250619d4585840f1652046c0544b0b8c4e17dca944b09a20639fc583c095229d2c16181830b058e4db4028835701c6110c18181eb03de07b41ac835725b20fa487082d906520af460d8c19076e31ac8288b0518c22c2c58485b3160d318623583f322f92c165908b1f0b7e2c1260cc35706960ca41df80ff18323d6c56d4c199ec23a9c0438d1681c70d5c221832906b20c0c15e8c1b03d607bc0f692d904260864028923f07d2038c60c4c1b83361ddc1df4c19a0922c0c8288a3f947e19fa071c1ed03de0d641ab92d900a20fa40f5923f0432438410982bd06060784300832918320efc9238777169231ac828857102be038c62284e9186d30661ab834b06b2066c595cb2b09ce139460c8bd7045a3022595cb2b182e2f441168c04965713a460d8be7045a302a071c4e709ca318c6048c6118ca16cc34980e296272cac58984e3163d3d6e8b98af69653104c20681e886830ddc1a04b278a1e0dfc47d4acd86ee042c3738f5b0f352b2e49680310041247648e891f00412aee58a8b2f15e22aec56784e3053a3ca20fccacb03f22ca2565cb27159616cc5664b278b76170459351c7882a555a8e1cb110e9a2c528e0c6930d3e2c52821c507044a143256acae315b62b9456a8ad315c22afc34d87412086227c36e51bb8bb624ea796c29509bd3c261909504965b3c0c79380971ea52c6e7848b1a958b2b145964abb957601d45784f099e12170c9e84f09965217145654c6b98d63c24045808f21153c267ac80971e1114ee29d853720bd31ae8338f2d011a447a45fc8bf13d12c6e58d8b0698bf10247ba4c5796422c7c2e08ac887c7102c1f14b49969213942738c5e9693315c2748c6a968f05e40c48b4709d22d2282bd0632112023c7824c67a0ae3a6a423cc6b169231c462d8c6d18ce170442351b9971613a45c951ab8816103c297519b850e4dbc1444c75832a0e140b641f5870607d446745f998ea17e2861c19521854666204915ca31b2cbc5718af30376137a2cec04908ba16728c4d179198a3b1a8b9c22d15d52ae600290c28813451c2048ab8a2bb00146ff8cc51e79451e78484091c8d3fbe7608fef287645ca89ece03011a392a87dc1ab03b143ce02693f4a1d3103420e84fca1cf030408350e58a66156a26fc1e309bd43863b99296a1bf2b6c570869521ad402e208900aa1af2b8456992cd157d03de28980f6a19b33f47404b0d91820ada1f3c3eb07ce1174931484786420354289884696072c0c58684e31609201e95780b88b53201c2d450c3870a425a562cac50b7217145664ac5958a16ec58450b78816105c853c5030ab911fe23f86fd0d19429630c8584a1471b141c388cea12f045c0b44b2d96162b3c2de8b2ca12b0ca4083508fa11a3bf40498f36a11b021497950819c7639ec0468df2963b3a840468e0096372b142e08b0a846f06ac47241f9965a16dc5674117846e045a0f9c1f303f12af627484e714b907e60fc890e9573023474f40e38c56038a55bc5fb1b01143655b850d1636144c592450d8a1e143458e4ab795722adc2858abca0b3534470650579cda023c6fd4d4b9a963b72828d05120a7536c04a94c6a0a3399487f80891e414136021807aa09710e421e8e7e92cb07ec4b285a52799412656e8ae309c62b6a0f4c1ed03d1410e375931b04d60df281fc42f2a39403625a8537201940b69e08de7a4ae20ec6f350278c7a0a222fec5fd084d407e381933ca01b04cc218802307e21214a51500988ca00e403f805500ae304406d956883d307a40104ffb8bae22ca7f9c1eb051d372602f846524491cc60948dc882871cc41c7852e828305047fb81431ddd3f961988da0895f114c2574fdd8be25052257c5f1095d3ebe28f940e87cb19c41f24fa981b21ebe290816c895f09d43d743e58d021632073c81100420f9407384ae8acf07cc2b381b09f43170c3e2c1bd21c507160e287c5241508a698e936504524f827cfc09f0056049c936937e9f3324d4416c5ef10593de621a93609edb1b9c3828f5ba97e4c8a799c5c1037a210a692c1e3053a0832384c1eb1a49199638486650e190e8e2e69482873f0e140cc817085d30e8c174839e9cb71d746c64be9967e2fcc2898bdc97bf1a5c970942697b74af4a134b3da4fa49e259dcb3b17b62cf42898be896772f7c59d850b16852f7e286850f17bd215e2198856985b1d246164cfb887e33ea000c3f3000118d6217940c820710bc081459f886618d210ac2150b3d379e2168e5a80cf0db40334de5878a4f3a6cec4331b39378611d955a835b15fc0d64cb5866232d26efc0a3283532b63518cac842f10ac10b4041804e01022d6c4310b5922660ae88989bb300ec8294dcf886649226dac0e51b9d038607093fc9a3f111468f485d81be) (ReplayFast.packedGroup 6 0xedc08380c100a201343bb842289a33adc1248e5888470d5c03582e505c20ea41da83b706960d6416382350846183c62b9049084a1e74098812b16163fd49fc834709a1183e73584250c1e08fc72f460f884a09247564567a3722b22212d0490f3a10942a6c4e708ff13945eb442596c226d4379442380d608dc16cce6d1c86025c74d42379612418c04a9088846b08dc6908091012635620f9c4252a8907a6211841d0041012e16c877705b2066c632804a81cf066c84a404b85b2066c1a5832900964fe4083404b86b20b640cd88570a06103455d83e30652333c2a6810701820b840b492cb046207cc025805103d221ec85190e501ce159c343943e846300e481d808283e71d8c1ac82d90336215c1f18ccf065215340b492cb020e0b8406093e90a061034214847f0b620d5ca7e8abb01c60b1c3078c61074a4df44e686f3119e00840f981a70bce0fbc326853519b608d489e823115a609d46fc4cdb8012423a11ace551cf648a47504231a27a112c2f8846d10721f4c11882751bd637d41e2823498c34fa42d8835729fa066c19483bf0706437c5ce8df11cd2023471c4b9d9832404c091905e8c1f0b849f483590a06103421485b106ae53f455d83e303360d2c1948293077e0c0c1c38383207a439456a95090d0e039c02690512242183c60c8c608c1f342c83f860f17391d8e19482d90336333c2a68169020e0b841ab94fd01c63d6c14983bf0706336c7804169870a1d8c0b44f5b86520b640cd8ccf020e0b842a693e906b2215c281840d08fe16c41ab94fd15760f8c07192cb1eb6179c1f7804d00fa3db459e503b87061bca7b6cf6d01762c74121900b9caa02346f74f6d801209148b0418ba60a062c7564f5b85c207cc46783a5167902ee05d8e36999f0b640cd8cce9e034484694c23f1679342e14e8269166605e46f6447f85b2066c19490e708fd0e7e1c2839f0ec700141df447f85b2066c071847f0ec6333e3bb855a8ec71534331447f86520d6416c819b10ae2aec23f86c92af21f7c43b83e32016038c16383b5074a233c9be81f30de6190c32c447f86b20b640cd885707c60d2c23f86c5199e103c68580050ec6430c2994d0b86520b641838c1a999f0ca41ac82d90336215c23f83070a06130c60d876383360ed42ad447f85b2066c23f838706521d8c1df82c71182428c1ac885715760f8c6674cd38bf6457a667c329058e4df408382b707fe0f240f983ec88ff0b640cd832908fe0b940834c818cfe3a0263bd077025a3f2223fc35905b2066c42b8abb07c6402c1a58329058e11fc585838507524394632c4c30ab5315e11e8b3c96170f3416388cf26fa06bc0104abb8826108c281447fa36a11fa16cc35909fe2a641ab82d9121f084c87d42d986b213fc06182c705b20e9ca3191fe85b30d6442b84fe83df44ec11e8ad481cf0b840d8890e81c70b1c1ac835701c6428c0f780e70eee215c16c855c90af0ca4061810688870b8408341f9828a215a0f6c45719a5039ea4d82c706520d641a5835701c6428c0f781f9070a0e0c1d483a518ca030c17082d927d24b6404084430bf241440738b0b03da012c2e8805107d20894595850d0dda2c0a073c4430bf24b640408f0118c61984635822b0bee315c5b086431576159c60c806501ce2cec88e4c658652038c163835906ae428c0f7810698bf4d6c02b4b2f84464d6c90041f9a936428c1ac835726164b641a588cf252607e40b8800500720efc91f8647051107e6364811b03f208dc41e850d1aca34a404b8dae907b1b240328b3b1a16048c69442379902322404b8c9283f31b2432982bd000a07e42868b3b00ca320463b808d192507e636186c71946342c62f8d29024607e20f7d2d903360ecc0ca83a723fe526c996844303de328c6b28087199d07be364850d167601946648c8881c70d5c0f7823703de526c32983b301c60c0c1858329058e00149be805707de46640f7800506ae2a6416c834b06b2526c32990e107660ed4071930b1e02318c59780c103e64fe4861855d03f220f455dcabb18ca2c12597c32903de0ecc0834b059c863a6c0468dfa957739fc5a38e3a8087010c582454382163db20f7c0e306ae07bc87d8a9883df0d641ab81ef21c2526c19483031836038c1a582d90a8601fc32385f7077e189c0ca80ff081e046c8288abb165e40ec7c4813318d12cbe597903b209241642428f88965f2b3c5978ae1162a2c8415184e3202d2aee3238f5b20822c842fc8abb0c7a110a820cf5b20a241048249059090a32547ea80951c2541665888b17158e1d341519130a083319c8ce8fed812a32527adcf5b1f5a049c6334fad9c2a3f5c04a8fb89eb704ac09490589c3f3d6c09581291c3d3d6e75d81271fd93c0620984250c4d2c16181830b16093ace84e8eb302464102634ce132afa3a9a2a1c30306520c2c16381ef01c654a42a182b7020d150e181832906160b1c9be8542961302445844c63881a107c313454386ae038c87d832906b207bca94924705b24384a4d830318360c2c96c834b020e0ffc06083c90a86430c582c05f0de648fa2a1d2d9160a110c63590511616318c74c8c650a86315a632cb49168e15c471b4c6398323254630c091010e3c0260cc093012a022477d4b0ba0ae2ca47368b098126446a0f7d49b06520d641ab83031836038c18592d9058e)) (q (ReplayFast.packedGroup 6 0x1c2c3a0860115a22b7c851887703c21fcc06a851b17812b7e0cd803306ae0ca45e6810705c2551a568c3210b8a1b4a44ec69b0eee0d5c1a58329158e2274566c19b02d215747fc8106913b22745a14ac78eee066c42b803306ae0d64194838721461e9c1df81e1052622ec59b851b8aba041c170855b0a36140c30d954691771714958489d8dce066c3a0947311624c6c4f485070ab50e7e3bb819b10ae08dc1ab834b06522d445ea8bab06421b9c44e8bd90e820e7c26b88bb06823bcc59c812502560e147269493077d22ee3ff88c313d2141c2ab489d8336215c1a5835717560b1411b8bd50d761ddc19490a310ee1e9c0f08bcf16720ddc1a080d529f10e7e0cd885706960d5c5d586e7046e2f54348877706521e6c45887fd0682041c59c80c1073e05a498090c2908f2d345668b328f4f066c290839e8def079410645439de627a4084850718e908de01991bb046d145628a8e59047639b228ac23d048242c2279c1831c7a049471541838482060a23fc50708fe2cea249c84715a2396223fc3870db507d61c181f50de502fe0158dcf090a02fa096c12d1c7613cc707412f8f4e04bc7168e150242390a16cce271cfe04a4707404ba8960a2a019c35700662a6448780c30d6e012c23f82d9119d11fe01980c306520e9c08342d98cfa124a0b0c6f71605038e207840b070a0e1c2994033806611fc17082d901c60d5c163806b0a86058428a889d13c22c742ba900a913b39ec04b8e65074a2c322a1c89d08fe0d5c03582e105b2038c2a18160913b03fc23f45439c9238ec2ba8e368a2b32ac6428575191905861ac889d0a2a150a021c84127f2430c0b08417083a010a23fc32908fe041a097c12f253e3822097c12f024a381a23fc47f05b200cc071835706b2066c1d9889d00d622ea4d1c1291c4922ee21285431a5208fc732856d165e39c244ec2d900960d5c0358ea688ff0b6402580e306ae0d6484a819b08fe10940358eb688ff0e9c1d9835706b201ac23f46f78dee13a42728c448def30f42738c3688ff32ac75b8e831c3639cc467848505460a642b381eb08fe2baa096c6f71f8a04b483946f7826204cc7ca460f8262060c1268da48a970e141c183e085b30b6428ac19b00961ddc2ae44d191421b4a16cc35706b2134421282d900660d2c28a8bc517da2f4c5d68beb17c22b7c3a6869b031211ac3cd854b10c622ea28ac35706b2134421282d900660d2c19482c70a2a2f0c56c8ba9177e2f2c5e486e70d3e1d3438388b71162228c3fe86cd1e120d042d98b4f166e2f1c1c291f08a2b0d5c1ac84d1084a0b64025834b06520b1c28a86f7079e183c1d990730126453a307c04b0c1d1bde2128bd117ae2eac5ea874d0d32521445188b70f35183e58391028a2b16d42df85c315c22f545f28bef16ae0f3c0c491f1074e41ca268c2d90066038c1ab834b06b213442a18065160614541e7860f0dee0af458d46f7852601942a191610c0a1bda307c0650a2a0f3c30746f7a3820af415a918d0acd145658b8af7162a470c2df8515113a5212307c245221202548aa44d18066012c07184d10366268a268c0630096038c1ab82c70c1e134437b8091158e092c8508c5f074e5672268c4d12161183e025835707660014307904f010a3c62307c21d18bd17962128add15c62b943a191da85b300cc11bc6ab0d860ca4163893b12860edc1d48107119e086415b40338096038c1ab8359065200cc36186ab128624ec1db83b507521dd42f2810701820b84026806b05b2315c212823685b301ac30782d895a3090c75b4ac79bba092c64f447f88fe302c2728c0888ff13a42738c04884735ec04a8c8c80f7419c88f80931ce100ce019842300960d5c1ac807b08fe10924e6ce4f1e1e0214822407b80f6012c89383ef00f6273402580e3076600147fe908d1e7527361ab806b0096038c1948e6d1d6e0ecc08382e11cb248a473f4847908e268e1268dd4908f091487746f7848a44da019c42300f61bdc019804b01c60d5c0358847226e0914736484786ae012c211807b0dee00cc1d9800500d62c14071804b084601ec37b8033000a0fbc7fe915a8def012c23fc19b0ab900ce1f780e306ae0d2c1ac832908fe041c06082e100a201ac2b38b3d000a430c2a181bb0066268c71b8e5f0e0615145a38b22806700147fe8033010a3c422a6cd11190a021465c454396922c4a23fc35700d60ecc0718051167a0e9c1d9835721f6233c6b6824519111096824842508fe2f9a212c4e909ce2f4203dc9cd074e06540cd82930846012c1ab834b06b20144026806b084a43ec8cd90a300f6153414c82a30a862cd41bb8b5c884b0d5c4e6806b01fe01441d381950336108c02580e306960d6419492830cde19d421284d10546159e37b856709ce138c56346f7971e2e4c2728ad0884b03fc026805105260fbc5848425209202a408d948123d21bdc59d8fef108e2ca423f4b0985262c2473f800318cd2c261498087012a3d54001914e8a9b15345b08b0916522d6414e8ba496531d343a18bf296133dcc0438eba939b0a4c211804b06ae0d2c1ac8329077e0144026836b070a0e1c1c1806b00f6150c4e644d19a8e13422a1c29905462da45af8b3515822d9c5b18b5d16ca1a7c3a086050a8527363b1855d0a9b41242a68b608ec72ca472180871e09108e02580e30652) (q (ReplayFast.packedGroup 6 0x19340f482232b76175c4198dd729bd07a632586450c9a07cc0f480392b5907a6a3c823710ba07a46618cb7198e17bc65f824d87e257020f4c85d011e49546d5843903d108de42e91311976354c6ab844d088a10bc92a8d5f0e0617bc1e2860d10f223c43fb8d630972252c67f41f38c8a2174326823703e610f40f441f3846e537c4f081f2846f537c112c9e1191507ce04a8d4e83d321746ab8d391af2000c83f818384d2331a0b4c5270726039436d8683096104461bd80d10fe102060889494808715042a2906e80670204019835906520b1c02183a701fe4a240b484ff0306518c9be418389fe1ad424a83cb098a11dc280841327e905a602180ff0922010c07f803307660d5c0358169030615ac07582cf224e3edc7358133017e44020b4c04301fe00cc04083b306ae01ac4a983590ace05a4893418386ae01ac0408359054610940b4cea7012a4672021c3290886010a08bd0650a76418a060c23f048a3992021c16900860ea41da808100661ad41ab834b06b20ca4163928915320304a758225003207a401e803926fa428c86181170d9219eca6a858b0ca2060c0f94225879a162c328858c83d30ca40199289018200840f485650d6a162a0f9c515167635120f4c03306524a2406081e9004107be0468df083d317642eb920c83071b242128c9b0c1e060c2868de2830709341258d3282d30d5c03540438652110c021416182c22afc14c8ac082c30a741518ad2824b0f2c2068501092d038e002854b077d02ee05d8e090f7e3b4205dc0bb1bd2023470840bb8f7e024c76c404380661ad4071858b06960d5c019832903ea038c944823101822a6405d8081046e0d64163867b0d0e0f3434085630aca010c0b48125070e0e940b0804d007e54242968183158a410c0f78ebc830713fc0f48b2b0a29058600c8020824b0b1c467937d03f5038e01980bb0bae483401985d706524a240608a990176020411b835706960d6416380e3077e152c1638329069600cc94480c106b20d5c11b808101762a642eb81f501c60efc1838043070a491c2d884ff024a14b496491ab2af201bc010803f02c2060c28a8567054627341208e6a83072b5486f416186b213fc1ab8161084a1d8c5ce8b04824b0b1c194834b00664a24060835906ae08dc04080bb1532175c07183bf060e010c1c292470b9213fc35a8125030600fc035822502c2109459d8eb282c3175c1ac84ff0a2a13cc0b041e989fe109423f8eb2830707a40f986fd1206008420d805d0f3a0fa428a8eb3044a11fa092ca99024904fe37e8902824b13fc035903d2086179428a8567054627341208e6e81c716c40fa84ff05260e94002806b207a126c86181170d8a53542a680e321be410c1208ca281c75354362883d1656327a05dc033065202ea040c0330652066c3bb80810177074c15e85d9077e0c0c11540818eee066c42b803306b20e7c0cd8329020e038c0cd8777027e02041ab834b05c201ac2ab80bb01cf133c9fc40e38652066c3bb885700661ad41a58359058e039c1708ff907c6066c0b481250986140c96595470b1a162415b8687207a12b407141258336156a05dc493030602ec0928e23048638c228dd3b90b190e7e2ae855b0c362182118d49b0b1104fe3bb819b065207d40408777033608dc1ac8329027e2bcc5788ac104622ba41cf83bf05460e1c28d913084630d64579834b15ce1b9c11b8af10d22066c3bb832915a2228442c823105260efc1c38af5047e1d043824231846e2bc41ac8af30d2217143bb82312561146e3a08af484630d6457981e103ca428c5778af50d8e1d0446783a5226104fe0408237069604fc1168af8827f0204163832906b20d2c1ab819b0eee0a64118813f00d60e7c1df854b19290e7e194819b020e0b84060877710ae00cc35a834b06b20e942eb8acd216e156c2ae8abb09860e7a09fc299033604fc89883a50936524c0028d2f1962021466c423183360b1c19487770d8a0e1c1df823109372c3408342318eee066c42b803306b20ca428d413f827e08b457d413f8e8208b457e408186ae020455f890b06b22b8c0cd885715b608dc570877700661ad41a58329159a07d4569829d04620e9409f8ad90bae156c2ae8107216e130c06082e1073f4b2c585858a827f2b8434a813f157d08c692391310e822b920fac383056a0efa09fc5c521ad02063bb834b06520204566835906ae0d2c5d88b41021605e41ac83571682270c4e087770336215c1a58329020e42dc060884119f208c40fa8ee700ea2e92040c7770336215c11b835706960d6419482c7073e26f44df849b17ba1b243ef90b7018207d45d18baf008605a459f8081027d126e11b835706521ddc1a58baf0dce150c566849b17e60de45f48b3f02160d0406a88030f7605e40a44543833621dc3d3924717ba2cfc15a80d502160ddc1a08adf17450e7e1cf869b0eee066c1ab834b0652150c5a688471766428c3d38ac7248e0ad48268b9b02f2227603a8f02908f0c8434d87410dc651cc45b88a30da1150e1cf869b09d21ddc1ab834b06521b9c44e8af716b61d04423947311621ff498d854295ef066c43b87a7248e2d4c59982b501aa042c1bb834116962b7e401817900ea1eec0a3489d8dce0b1435d869b09d21ddc0cd885700660d5c1ac8329064222741bb83411002201445188bd0f36) (ReplayFast.packedGroup 6 0x2c922a2c401155e1ef22a1c269213d012602485a507d114ee2c9850984d6181a26cc20307ee502a05bc59304d602da238c3f10856112c01683c304d637842f8860719aa204c3ea87d90fa616542bb9257107e2214a4c846d0c6211c426c85090dd217fa06bc0d7020d02fe2b581d701d60b3c05f44db8896136c93a450daaee01f2053c027025612e4a514011814e0042279c2c306e2482422144b781a6156c2aa817509ae358224dc17b28c9124e0c292a089130cc436c447f8d2a11bc4344475871e563a221c69d05a510f623780b309151096354898c81ef144c1bf80f711f6212c463441b8fda1f9c3c0880b23ee03b2195c6ab06564a0a1d4c6930da50e7e06b803281e7034c07943038d4206f4a87820a860311d4a1f42ff8d360b543f68783108a22f424486690e0d0b2e165803d00764d7a165c05500ae08648ff42c9889a112c70142c181be35e2155c4f7091d09e621b8271848250d211bc3f1205907ce06f8da683e3066403e4031806207cc11e827103e2180411b427183e607c40188271048a35aa138c1f300c600c4125888683e707cc42e81f1006208e411f806b190d07ce138860101be07cc648427183e200c413c860101be08ec6ab41f1806207c4138860101be34e4120825b192109c60f8803110ba0aac138894f08890aae0f8885d006209e41228c8284f300c4121885c84e3090c69c41f1806208e43e84031806200140f8422581be3652100c5b70f8907c60f88da683e7098469c41f183e200c45da80df088a01b464b41f1888a253c01841e9806a22220dad26117321d143a7875118dd013e0f28cae8063013c33b82ff05fa1a2c01881b51b72355c0f4828f198e537c13892551b5607c42ec82231a7235e45c28ce9092e12146038575293621720f8c2ff05e61974130822a83d3013c15541b78c421d0451e41b5809e00c406f86010cbe19742f181e901be06d40db94df0c0208940f941b781be17ac111860124aa07c40db820083e334c46a781f11abd080641282230fde09e20f4c0df036a180422281e929be2e1420d8ce083d3000c98e8ce4836b363c6b780df0c020e7a018c04f1ab600c46d380df0c020ea40da81e901be080413c802b12b615acadd427981be08042cc808f196d08060478cbe83d3037c30081b7800635fa0dac44507de06d49f187ef0602542a0dac08f199500c66ad82cb009e0bfc17e830319d210946d581b5036e0a3c66380311af106de6d582fd05e6017c12993650072194468f83bf154e36f41cb85450aba28ba0dac65d03d236c2018c04f1b7211641388433078633a4163843d2b7634e401881b7037a27244e58aa7005e17c49c58fdd096612e409e91f51a0900c61008ce9087a013c6dc845904e210cc1e18c730d120bfc16082c9058e2e84018827917ee2fe4310878b036a303c6ca85af0d3a1b9c60685f1271601cc2ca84b7299110f60278db904e21a1417e85d504f2194430e86190e6e36f45d18ba70e822e9213ccc4904f1109692a8c9129be02449b28d1e8607013c06f86010cbe356c1818cf70836025463c441b81be111416482c7076e106c1af86ff04ba040c66e8879246a3782181cc4908890b2e165804f1b4e037c30083030cb90ea66c7839f8006023c66b430381be17bc2d8873f05920b1c181839f16e22dac56187610ee61db43bb8b7916ea2ddc5b986e30d2e509c27388ca873f0c0c2d880df088a0e7c1d48425085e1cfc37f876d0eae1d94306897f16fe2df443c8ef3284e4e8445f4425888a106e16482c7076e0d8a209d33305510ea62d8873f05920b1c4008805114622f4a1383a90ee61d941b143a996fa1db439f8b7d159e2e543bb862f09ce2e421cfc2c7076e2db2181c5b1088a05d416482c7072a0c0c5b5836306da1cfc3b28b6f063e0e7440688a30da90c0e1ca85b1088a05d406f842f0e7e0c4c181836d073a203440488a30ffa4c6ca13839f0dfe1d5c3b2860d13262e5c43c8ef3274227a21cfc2c9058e0d8a181c3950b6211140ba82c9058e0d8c189873f0eae1d945bc8b7517b651aa166c4e70e0d0b2e027868505fe0bf439b865f0c02037c6dc8d571b7a0a2413582cb1696097c69c42cb809e0bfc17e826b1bc20a245a58b69246a18843f18b670e8a0aa211bc0df1aad07a630080df05960b1c0fe82031a724ab40eb404f846e013c0f4885d044a0b34a6f8303198e32440428d1f00da35e2181c8530bde32943448677191616141fb9327005a320c10e95ba859b00140f94225a9ba089404a8252846f013c17f82f3058e0b34300864901be537c6488d5708ca00e4a7a809100fa347c09e81670c123414080922319d1013ea4d885d046e07a402742b7971a0a9c61241838b722a4a027c82504f249540c1842f011e013c4f0931f27c636246b98d831a0236142f783c5088e0fd425c85372891013e92a882500ba1a2433b868b1986334466683f50b0a2e1465f8cb3092e15b42428a6118722a9c027959f171a080c65b4183904a094c0c18db11af224c484f4279888a347c0458cc704a727846bc423783d208dc15b954910ba37041298b850bde209413c85e912620c0c710802d19b909e621c8d791a6a36246c98d73088e0fd42a08278860717a493d42b7846e07a4331423783d2193c92a8d5f1ace35ac6a78b850ada33842f7927a83e7000c6a741e98c8a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3be24d8c53031631343498273179a056c610817509fe304c07786b70d6230fc62a874f0c0a0ba440588590b1e1c32077c4ff18260c9c24d8c5304e62f340ad8c2102ea4a0c0558b0f00ca03bc60a835318aa1d3c174880d10161e943da8231027613a461f40ef84e62f3427f8c13064e4a0c58780650156126c6298c21063e056c0ba836d0732203440587a50f6a04d40858b45032e03bc55944ff83163134610849b18a60c7c1398bcd02b605d48f581bf0fce202c1cc836f18060acc587806500d6393a0c5cc210316304c24d8c530d2e0c7c0ad8273179a161c40692fd05aa2c3c05a8c3f0156202c3da817506d213fc248418b8936314c6108273179a056c2c3880d25fa199440587b50f4a228c18f817512a602ac5878065027608c461f869509d2315436985b10c32062a118cc21063e05d454c8ab3033a0b9c6da8c408317161c40692fd0cca08c45e68587101a4bf4332818a90c3112c81f46658366074c13b8c1289ff135c27b8b0f187e019434a813b0c4613fa2c3c31f02ea0ba41cc873f0e9e0dbc62a8c030bb21864159866289ff304c05589528937126c3b882ac893709cc0ad817524ce311c5e68c2118aa1d44174880b10b2126c2ee8c4c89371d44302866509ce2c3a249d21b18a90ee62c38c5084e7056c610817505720ee4623849318a60c7c3a991310ef20d746098273157e264a249c3b9188e0ae40ad8c2102ea499c2f08c550ea226f45578c130d3a0ba440692fd05aa02ac92f8c3f09fe345a1dccc2107720c4c18f8c130936314a1dcc2b902b630841dc8c13039e0d7462a849b18a61d3c8988553092630fc893858f89d22c3a249cc2115322acc1a88c15161e0db4249449b8ee24ad21dcc3b90d3a1a5c62a926718a50ee615c815b184205d41dc8c5509361cfc2a982e9101a4bf416a80ab0b1e124461f458f8c462c3a24dd1310e9e0ab462943b98ed618841aa8b0f182a0db452d415b98420a945e682a717120a7c60183b902b61cfc24d832718260ccc559833518a61a5c3a78c550c42163c3f388a105261b4c2d886628b1f0b540578b0e893730841538b89053e300c1528bcd0772056c4308c4703d60a4c24d88a10fce163c11581b303a2073c6268c1315831a84169458f8e7e17842ec8c53189a1d3c3498c550c420d74609879701562c3c311858e893730841538b89053e300c1528bcd0772126c2f085d918a616c41d48c4c893730841538b89053e300c1528bcd0772056c39f8293055a314c3a78c550c42198a1dcc3110935056e0ad880d11464bf4610829f18060a9c5c482a5179a0a4c1dc8327066a304c4d88c5287732b040f5822b039e0ee2560c5b10bc217646298c4d0c7f1a4c36743b998260ee462992670bc2315411581b308850ee6a1382770b6206cc115415b98420a7c60182a717120a945e6817502b60ccc24d8abf0772305224dc313063e304c62981cf0bc2134a1dcc2a717120ccc14f8c0303d60a945e6829307120d44144828718262c3c31f83130936036c5a28f1b029e0d220adcc21053e300c1538b8903d60a945e6829302ea2acc18e8abf182a0e241aa8289050e315431c8c7f06a20ee46098b0f033a0d24057815b02aa1a0c49884b10fda31043c082e6957f0db41ce4abb853e0dbc1d04aaf8bc224ea52dc399101a4bf416a86230156163e61f84f70b1d27361168c1487370dbc1cd49c998a6304c7998c55037a1a4c19082d30fce202c4e48bcd06aa3054587836d054e061c1cc49c998a6170460981bd06421a4c16987eb0f9a0a8410749c183c2078c23a8c02937b0c4c49d8c1293270d5460a410f852a043a4bfc6a7196917fe18d855f03ca06f435082d30fca1fac437886b0f9a225c2cd857d0af608242ff85eb08a210d4150937b299a18324adc1e50b7a082a49fc93f026e1edc401494f8d820bc442584a292973e2c4028e2c827304dc40281388f7b31a440287bc8293042c0a4404f837a013a498c31700e523ee2748f8a919702d405888e0918f242448981bd125904869718805024238ea45fc6a1116f06f465741218242389a454c6bf03ce044244ac69725bd22260689524910f3bdc45480f090ef175c1ff44779532224423b90f290c31d443a982a718aa314c9338b8890bb00b42f78243264d215e01681c290a709a48834847805a19a2420cd2918ae225472f47a78c5644fa000ce271c5e0004719479d8f4e1e7241ec71905c2097ca97483383d611d2404c55314b520164028127205d201609387ef0112001477747ef824e025480a47df8266049c8188095202e00140448ef08fa3221495247c58406171a3dfcc6f18e21d3c61747bd9fc604ac7c44623816a0b5230bc6170c46109a3d3c7a717761d045dc47a78e921d145f8479d97ea2ef43a78bf28c1717bc121860a8ec71a041318c628e0f004c02b46e98d02097c63146e584be3262345c31917bd1a26357848e8d0b107c20e86fd1482240c3a086ab14711a06388871d1205142611d85088cd315c40e1462f8bde08fc99345258a4a5482307c1e70c56220a304c6932a1905261bb932302921eec40145ff83c60a6c10445e586920d8a2b0c6990dca158433644db8bd6136a2bbc42d0a6e12d4a2443bb88721c0c1dd901e8acf00fc1fe80588acb1b9c1a04563a6323bea2a6c32d03e9152e2a58b310e962c822a5c7490ea6) (ReplayFast.packedGroup 6 0x10e021914f0a8e41ca3aac40d079a0f2c3898a1c8e1b107420a95790a651a8620f84150cef1b1c183830b0d8a0a1c3214673811e3c0a333c8dd121a02bc4d045c78b021ba22c3c5870b8e17f474345c78ce644c42c380051e8602248ac45878ce644c4a4983c90b8e161c76391a70856199c339913100264f3410e8e632b4a19dc42e8eca8b8f161c8d386670ce644c400983c9004e1a849e68005231207f410e808908563df47a885c71e3d1a868d386670ce644c400982810c923ff233bc6732262469c2c38ec707923a5c40a88210cee1924766467783d2001470245878ce644c432985fd0b0d19d635b84948b0f19d43399131234e199c2c346758ce6001489846738ce617f47584673812a469a333c3c922ca0fc48c84665810e3d7a2fec40d0efd172e00995668b870f2c00e80ff2a85163e285893888c7118c02f84cd0bf9106682a841922c1161e8b28ffd1d610be617c930e8ac3153c7e7455782a652022a4c0cd1b36031228cc5811d5513fe54894888983112426044f38fbe4bc47e244a1886652a46e7449f8ed2122224dc4cb2a55124e266952a8917442c1348f40887b162c12a85848837114441343d1866620ca1dcc7df134639b2166c6910dc60b321d1c0b312610e2e19682bd248d0cae3b2948685ff06ec30286990b821cb445388a110d621642bd86670ea90bb635988b285d727ac3a789e6851b1d5c14642d78442016c906832903ad0ac689680051ecd037606e80d90a6509ce18b86a1037a170c16b83030fda0bbc118c78101d9083e99482e883ab1a5436940f388de03cc3d1848a83231a443a686d082fb0e0c15883be821f1a740dc82d328a2043a0adc317026f02bc34e889281df1dcc0778331128503be35586a71826313409b815b171203bc92185b10b9a31440f28315117d056e15680ef81de1dcc61040ef8d4e31343558c130d4a315418980ef088606f40be8b8881df04dc0ad924303221f9443780ef168a04dc0ad92430d4a31543558c1306261a9c6268675037a173462886bf248a07941ed84f32a120354620417d826e056c2f0924281df04dc0ad92430b621aac6098313072a0cdc3538c4d0cee1b0c077928d015605f40c8c5e1171105f64e0830281df065c077415b8d56304c3548c3f02b602d4587415b8d4a31543558c1306261cfc3548c3f05fe1aa461f86a518aa138c3b88c46826f1aac60982c30d4e31343548c3f0d4a3154347867514aa2acc05981370e7e083c610946f03aa1f943f68783032205f49388845188e2d140ad8c410d8211bc069843d093e1284a88856107a2113c25a885b0a31083e09b873f0d56304c55983170d5230fc05986a518aa1dd462384e305fd075618b80b3083651ba09bc6ab18261aa461f8ab301661a9462a868f0cea083c610946f0fca1fb493888450462075409b423182ea06440be8c4704e62d120eac33517120be43558c130d5230fc3528c5528de1fb443187810fca21bc3538c4d0cea093c62084ab095a141c1ed924518a207545a2815b188e138c3a8854883ab1aac60986a9187e1a9462a946f0fce202c18b867306e20e6414d83a3180504de1078c21156604dc0ea8b4502fa08c20eac6ab18261aa461f86a518aa51bc3f688450fca49c4059868f0cea07540c88c4704e7056c620846f01a6127ca88850709ae155a0eac6ab18261aa461f86a518aa51bc3f687810cea093c620815b188e075484d424f81a60baa0adc0e5206904de35586a915661a941078c210ce205d41188b4502ea304c61f8ab318aa3084a3787e710161fb43db831701662c3c274813702120e2c60a836d02b508c63558c130d5230fc3528c5528de1fb43c08c4e82b7056c1cc420f8d56304c55983170d5230fc05986a7189a1a9462a925312621fac3e682ad0b9a2e2462881bd291508260e88588831705fc926413ba53a2aea077cc47184203bc5c4831b02b605d409d8bcd0316304c1048c5313921d4c34b8c4d05d2203497e88a305a65414a1381b3187e16c42dd86b30c3a0ee2104c3370d86062c6098c47184203bc5c4831b02b600c40ba81d505d2203497e87cb04121a9492085b103422704106420998420c6c62a8443037a313435385d52481075639f87510925062e09d8bcd188e30840778b890636056c0ba818b05d2203440588a30f9621640ea8c53041e30fc58784e506ba0d441048c54841f1aac1078a9883ab54143968c3f189a075454c4209982a1a6c3cd413b988e308409d818b8e7e1d443a98c5525d6314a09dcc2101de2e2418d815b02ea0ba440692fd0f9604ec60981b923d609dc1698c4d18a61a3c92085b10b9608240f28c508277056c610817505d2202c3da8c47031602ac0618b0f187e0194272813a831703bc6108b890636056c0ba82e9101a228c0c58c530d561f2c195820f836649042d8820e83172e243968c4d0da21b5434885bb18aa31441a98dd1046103be0ad8c2102ea126c629831f01de311c3a9818b18260694174880d1146541461f8a9903a6313434986d083171d4c18f86972abe0ba2077c0ef0316308424d8c53063e09cc5e6815b02ea2c3c0358065049e0ba41cc874f05da0dc41b68c55168a30540cb8ab306a62254609424f8366313418f880d101e4bf445187dd23d6093c6098c4d0c0a315434984ff0ada1b4a27fce6505660d4c118c9cd1805)) (q (ReplayFast.packedGroup 6 0x32341198087198115362ec8c6288471da4a4d80310d02108c6a842c185821a020fbc01f03ee00c4310861912e6263c0ec835912f206fc193cd370d0107de07984890ed2161c1e683c9132e19140fb89950e821d344cc898b070e1cdc39d95010dc21be4283851d127a25ec4c382c501aa0c9c17b8311065e0c942d788d912f2264477b889f11520a244bb4327a48e05d40a4890883ef03cc4cb84890c02107c20685cd0baa2644313898f0abe1a642bc886b11720cc41a6890912f61b9c38584e9111e2612079c4891b12362c34085c503ee318c0798a9112a503ce2c384890ed2441c2a686e918c60c441e683cb0f460c9c19988530ec628e44f886910e821d345208a2f06c21ce4942851d0d6628ac0798a288ec71d3c15289be8dd328f415289c283ef17142a681f7091218042c3861d0dd20cd419387750ec62a9454b8a070d2e157c3d248af8e9a28ba436c74f0ea22a0a429c8f90e9e239a3b1c5870b8a07dc2a6861d0dd20cd43ba832709121da4883860104c63a040438f3d0ec628cc2af89f114721a743d2c579109e228477b47638ed2161c00984150e9e1d14554923f0c7a1982374c54d062207dc24486010b0e26443d18997131e4a5c19b855f0d3225e446c857911ee21b44c2878325f517162a68013265d15362448d891b161a044de854d0c7a12243b4910722a61714119c01304651536244854d137a454c0fb8769220e36246c591c709a61ba481b809720ed1ba688385c5811e3cf22d5c39126a515360fb84890ed2161c0098415132e15342e287a313021b6447a86711cb625dc2d589928b8b15340fb84890ed236246c58587002610544de85ab0c7a26643a08743132a262c4bf81990ec601f482845ab9b12362c00f801312ee07ec45788531e7915360fb84890ed2441c2c38013082a41dc1cb8981077e491c0fa8385238e25dc04187a483ef0f341e492db0b5607dc4bb84890ed2004c20a8853247e3cf2244c7690b62153424485c50c42186437483cd003e0f2454e8a93137e169c96d8639132a07644f381bb052a42a2374c5c5006215342d8876912ca170437486c50d012b1631b85a68dd3186431080310b0e2ae43a489c10dd2264456191c70cc12b0e196801f06b207742694ab9879a0f2455092db133127061e683c9146a4b6c4c049658c3200c454786e98d8e1a022e2c3c90b620f342a684890dd217142d386390b5607f400f801312c917161e48a9d0b8217145478877149d1ba6244854d0b62161c55c892f0dd2526c30e89bb00ca39f2374c5870b62122455c854d153a2a7c3a08aa10d8a26443ba80310ed21ba44e0866095730f341e48ab90b4d2afe1e683c9151e4b6c4c74ab9879a0f2496d8637132a265c3a08998891316c41e683c9091216ac17b86de94ab00740658a6113fe24b427980b51c1d23d64cb87451331122636180310d0216c42a68587153e1224550874524a628d2244c54d153e1b0c01885b10ed2004c20a88f5146a25fc24487630ce2396c52a48f5a52e280434e8587079600741e483130ea229fc92188f711ea032453192fb01661fb47d88781072e093c5398ab38a3a12a2557c6c514b71bbc48146b5947216cc519454d8a9a16c41e486b507fe060a50ec5b513e6110e18984428b6b2a5c2da8a52939b26fc2d989b893831da4196822b00fe2732449c41f082a0e2c19681f50c85060e44981831499224e2da88928d6b0ab435a48b3811e3b5a35ac54d0b620f2435a85b711651ad62d88013131e16ccab289948a9b16c43b48587081a004c20a861d0c3215344a9806f0d6a265c4ca874113321984828863d247d1ad62d883c907fe1ad2079c0b301e51ad62dd85bd14a1153635a89c11522186430e8769002610541308a55006218f42a682211cca354487f905101264f8482d454d8b0e004c20a8a1d154a26fc5549053054a1d0c03e8a39150606642a64a1d8b0e004c20a8221143a270c5569053054a1d1c03e8a3d150e06640be4a1d8b0e004c20a87410e9e1d345458a4120a607c40be485b90b626aa35ac5b1079a162c35a89c10c3218742c88a1d0c7a1da400984152936295691f9050943b16c420f84150c86134c1968368939b526c82849c994a2294c3a08a56938316c44dec7690cc1268e17589d28f471e8c4cb4993a47e1e924a9c3cd003e52244a1c6a70b1522ce2de83ff1499224e2d98a5090c7007c94b88339522075a413c22d13cd1e968bb82751e791da632985870ed2362c3d286491b211e961e48d750d8a1b0c18686c7083a105400e8593153a2a843a087490e4e2a7c51a8d8707660d3c55c92ca8ed309643298587083e10341e68013082a0f2401886490d02169c31387690b161a9c3d282b3057a01bc91f88270eea4bbc3efc3c90fbe20cc2c9914101123cd2419d15701123d023bac775153d1f7e1e48e791d0a1f7c6f94827881a01bc1e483cd0b4e2114413883310b726fc2dc89ba908b103403783c925da32023d2c01326ee1e92419c2411cf20fd473d4827879242ec1fa90b88f4b096420f840d00621a0431383cd0b161a9c35a83c90c92169c1ff87a48fbf34542f882750fbb164c20d47b5a2a63a04044915c8f4b26ac4c18a5113e6293c2dd81b921c51da632987688f4726043a789948eeb2a743a78a348ed30f241ff801324091d5e5138a510e9e294a2a3d1ff00a5) (q (ReplayFast.packedGroup 6 0x15e62c3841d081a0f2c00e89370a061d3c49984f9884a4fa435480c50929049620e86a9024913ce6728712864f13e4193442380260152091c70d0ab503e62fe842301f2010c0918587083a00742bc864103ea0cbc19284f3069a0d6c08e80c5024224dc49987410d5624e2279c0f90c8207d4192832f05f6010c09184230af200c42c384f3137e1a144e18741138e1aae31e865e8d0b0f341e5801d0d0919060098415247e1902342c713121a0314096464181f2048c82885798b62004c20a82b5057a48fc2aec01300ae0fbc66d90808847048c10ac0130bbe178402b40f9824603e436185df00620e9c16540f9808600c407c95a1076613cc211821489e703048b04215874e56840218587079a0f2c00e89bf136a24343a3874d138e270c362945b0dde0d6438989c50e46043435780ca81f30aec02181230b0e197c07c81f10bfa414207cc01d083a0d3408e835b06ae0e9c15d8031081a004c244850109161b1431e85fd021a0994062821501f1048e02181230766198a245c93712661d3449441238086458492985fd003e13cc15d82bd0246122c0ec84f9137e25cc2e089b889e7010c331448ba2ea3a042458245121913462908738891703cc740442383e241421a3cd131a1d0c9e741824121890b661e683c9158908ce4cb8a53152e3e845034123879a007c2c4858505c6075a086c4f305b103ce83b8d891b1631dc0918131205245a41a38755091a240a021c86d0086108c2fe9052808703cc0218645021a1da4193823307064d2c0fa43278b0e0c9c0f884898912122c5458741150d122e3a3874d155912265528aa90e862a0a0f8c013082a07c2193c013289620ba079c031021a03cc0fe86210c3219041ac8451064d098e1c1919a808700c43618681021a25fc36180310b0e107c20e840d003a189c24589030d521aac244834d04c604747f280cb0aba010c097892889130074086897f083e1034313834d083a047413180310d86122c48186ab0d523f9452a83a7066203cc211848900261054829807d28964afc0cc85f903c22a1c45b89fa891704344bf841f081a189c198864508461da420e8013069a098c37e9247105e512c829415b81a2056a0dbc6af092d0436079810d0d0a28e419086bb0b0e1d8c0db886d09121da430086210c3a191451e8a3305521d343488951145e122c25f8d8d122a28d437c851d03ca157c5068a2b0af20b14268448b8026105424589d28d0b21b43b1810d01e61224300858707921b0c01886210c3a177c2e68a3d1466289c51a81e50abe22dc34c857913e2219c1a8868510de1ff4506891b248a15941ee895102d228aa45bc3150d3a22da436c0f30fc707f43d2c01307924f323b1c423021a03cc374c2a31351190600f899e89a30ddc43580d50fe912fe1e683c90c7247b2228c4bf037206ec4ff44238ed24402086c769021a44021c6c38d25810b064368aa50ea62a1a086c2a701e7108c07986c324360bcc34040f388460b04a3685870c021224079810d08a2108c1e682c1079219148f684d1132a178c5288a9d00621a041e486c91aea0f7453a44d1863e1d2454d8aa10d26157c2bc884f09a1114630c8422821b108c08680f3091226042f08a390c020f341e583c90c32178c9688a33144e28d4349855f0af2213c450845111ce542451585ab87ba450a228c32307510aae35782aa88470b0408680f3091218042c383cd079211442a685e10c8a17642f192d10eae1dd42118a39036e28cc51e82a9122a1a642af874d12a2141c2bc8a2f10ce14749388a2b07ba035425144238b0e03cc22885e10a9a16ac21185c595521d1455245ab8ed20b0422880f30c8a16aa228c2c1021a03cc24486010b0e0f341e48981132e1e8c47a87510c82262c4c886450bbe1754a8089151306263c49e85070a3a1a642af89870af20f7406a886724e2128a160c10d01e61da42c38013082a0b044c0897708a2265c47a875113161914a80848a88a3161c3b480f3021a0b042e286c308a117164bb8981002610543d189950ea61d244c5899923e61914245c083051106de51c81b71481108e3a787490c422ab2160c10d01e6161c16089d3084617844d144238b0e108c4f686c508a300c434044238e9217844f342c1821a03cc3b4858708460b042f083cd0792114452080310c8a4b443408a350c563642160c6010d8a0b02228c48b0e9200c4310868108a226fa245c0310c421a044e38451852e3542211c10d01e61da42c38013082a19142f0828901060aa42098aa50ea61d2454395011559104e2c3886d0e9e1d14a808aa88553161c51e8a390e821d345209501145d0a26245827504d63c820fbd10304d23cea086c0f303ee108c2a68239072a1da420e83c1003a0f2412f8263069a047414484131a6a42a485c90031ca2171432290c704d617c422882a9139e24443f1810d217610c43fb44138512007407981f7084615341a6841d023a08e43b483c90826353c87e900f03521714322910b0dd208cc79046e988a217c401a82750f2a273c08589108b8b0cb41c181eb02fa0a1c9f09352882703cc0fb84230a9a098c11c832d072a1da400984150b8a0efc0be83850106191420945c58c8a0e9c2a6826304720e549a982330827104c74280871e81104e6f0826b08250a2607981f7084615341318769060e0c2c6a886450512) (ReplayFast.packedGroup 6 0x32c3578d7f155d048600e82cf083a0d4c08e80f90b0e0cf451c8a410e8228f42fe81210aba2b7c086455d81f20cf409089f11472161c5208741147a22bc00e84f701961bf2090c58701f20cf42fe8a3914821d0451e8a5b02410cf62c380c10b8a0cf43a480310aba0f341e587132a0e1b1c6c58a9b0b662a822aec55d15be09122aec01d059e10741a9811d0bfa296c086433d8b0e171407c88af003a0b3c20e8353023a010c2068031065213cc1ae833d0ab913ce1e5868915890ca616783cd0796007419484f70e26280c0658a65016a339a1a9c2cf01f2010c2c3801d0d0a22bc42a85c50dea0d4ca8180cb048a299450180b509e62b3242ac58701f21a1445782cf0086007451c8a410e8228f437a83532a0627c40658a290d2e1bf405a92d506aa21545198ac7135122be4b2934e8d0b03e42c383cd07964a1439c82890d0a0b0451c88af14791a16167841d081a00741a986af019613f41aa806f021a2714096455d80de0432144c6750719030607c858701820a2451c8a3d0e821d345208a2f0cea0e3416780f90512161c0608a3d14721d345178741148219d402191610e061c0420e840d05d62544154864d0c7a274c34285030aba0d92342c013082a48fc0fb455d859e03e40608363051228f42c38a390e82290402191610e021c0c3a68a2f0cea0bac4a882a90726148436d8671008610341e5849505c21dfc57142eb941a107420683cb02160d04812880306c6140c3db813902ee22444734289881a1dfc2c380c10582171433a838d0512030407c836285130b3c2c380c10582171433a80f9008612dc172836505c22b8ca808685096e2b8c2d88013082a0bac041828912fe2b9454c93790ab92b960ce855c95c7193413242e5879a0f2c17292848ceb107400e811d09a204622e2c5c50e9e1d2455644b7883a10341e5810d024f19d428140c18b620b3c2c3841d003a03040db82c70d620d4c08e8aaf14b612dc3a489650bfa043409384f7120229ac0588fc2896f1034090835d00dd048607c8587058e1ac45578a410e8e28bc00e82cf083a0d4c08e83cb07920434090812709ee153c4738a2909520c8c34a80b1096e28aa52dc04301f2161c206835d05c2296c03783270e9226a252dc2c70d622abc206835d05c201bc19389c6836f03e42c3801d036e032c3578adf09ee296c4b28ae18d8a1bbc018890294b728bc3a38d7f1b02296c5204adf803a032c56dc6af0796123a0dbc2cf01f20f2c12289f106321a5c37e8ef711421f9c31181b7145122deabc8a2a8dfb161c07c82cf00621bf45208747145e13dc51480b509e51bf636288b6848b161c1e58749048a1abc24a4245859e103437e824513262b643bf812c95b30b3c20e801d15a6047456ac9c50e710916167840d14ce010c7e582cf083a103400e811d06860d54037812d1c1e2714122945b138d2b4e2068a668dfb1bf41674acf929202d44ab46fd879a0f2c27986fd132729ac05a8a0889e70f341e584f281830b3c07c8587079a0f2c00e8a3914aa030427b8a650652280c06580b509e7339c27943298b0e0b3c07c8a3914aa13dc5328043083a0f341e5801d058e0d4c08e833d024e23e40588ce70e25049e35882c7081a0f341e5832925061c4caaa8d0319ce049c646433d881a0cf2060c3cb0d12030219ec35d05c201bc4c940c180860b3c20f840d082a458456686f5268a2b141ae806f137e0434060833d064d2b1600e80cb15892b365328043059e007c00e872325aa1ac45498a03019602d4562835503ba26fc563c1bf1f492b1620e840d003a0474533c77f0219295620e840d003a259454186c50dde00c448186af0d6213f40658a6514061394500c0b51f8927de4528a06937b0f34533499f879a1a9c2ea85849067007c41981dc93270c9c4df497f857209924bdc6c50c830f341e5864092cb25945458749150525963a9874b1551231e4c58753132922e64c5874b133122de1e683cb0e2522763d1887f152e1d3c549487f8bb21622436ca7d0ea62a4a433c3c90bbe0ffa42aca3303660f3400f83c913e2076c13b92d10fd628d443585b30abe15f2417c3cb07922aca3b4c3cb079227ec5048a0113e60f7455989f68ec7004cab247598f060b4a3aac3910c7a34fa355c24321511a1615786aa8ba7004c20a807d247e18f4a8045ab8026014a19ac33507960f2436f95090c66174c53b8a530b562a7a277c6a9091d0b3e07c80430b0e246c342875512660b3c3a8874b126e24e435286ef0e450b3e3aa8933059e4fa448942cf92521d54499868501f2010c20f840d0796105400e82cf0eb2234c0628763126e1a9424b872312464d1437a80b306be3f2c7e28f83047210e425c84ef10aa17bc43f4763859e1d54499868501f2246c0218587079a0f2c37f874512720d8c8b092850e061aa47e280b312451d663aa89330d0a010c2c3801f24861d9c4c689370d4e45842f0870303b6231c85f47558d0a03e448d80430b0e107400f8013082a007418f874f0ea61d2449b892912721d64a3691f30dde458496a86af0d62020c4888119120a2b2c06589130eaa05fc44e475586de10340ba877f20960a7c03a83991be63bac79d8ed7101a12e497e91eb1b851a1607c891b0b0e0f341e585790d0a24cc3a489390dfb1b14320468581f2246c2bc83cd07961b0c320c0310e25)))) (q (q (ReplayFast.packedGroup 6 0x278c1e789d8826b25841e78956824f0f341e48a4f25a2260a090c5870e9e24ca084c07d0515041e07c86370c7a1dd40f389a281f307842c383cd079216bc3ba81e703ca268c3d183911a7d030e2e9816a809f161c3a78395003a013c05581210582171406180c511f24f9406382e5030a287c1b6810712ce0e4c290946701f1041e1e5810b127e135c24740c38b0e048416085c50cea0e54055874f0792041c4b3817b024e0dc40618a951406042453a82c3062601cc50f86c101aa1f943f386f90e721fc43dc880b1b1a141c0a5839904da268a093c17b015600740658a6505ca13a450f836d021624fa090c01d024210949f480ca824300746cf40f98eea03e435f85870582171433a839501561d3c1e683cb09ae12349428a1f058a0db408480c311f20c740c2893f0216259c2098db50c7a29d44d180d303ce08c417841098156007450180c5062601cc3f287fd0aca259c083c393032e3ea207cc6bf0b0e171416083950e9e0f2c247924f0d6e51a46c68a0314ea268c161831300e60dbc0f387e50fe203544b380f387262352027c5870e9e0e54021841d081a0f24027810901e6140c532812109d23f447f483f307fe1d5a079c5870e9e12440798107140503ce2c382c10b8a19d41ca874f079a0f2c1e482c3062601cc3f2812710a62a5453a84950d8219c43598d8d1526268c1b780f30f464b44199877501f2079c3f84127862601cc3f687810b0e1d3c16085c50796061424a946905ce29d2090c5870582171433a86c500621d3c021841d081a140c53284e90bfa385409781211f56171c7f5806d1f72021c2e98edc824338542c3874f02423fac3298fac824306cc2c385c5072a010c300806d0aea3ee4549889d05360f946c689a282130854084804f27d206dc24880430b0e0f242e5812702423fa470c8703293621f2090c3f307ee3f32084c04f27d206dc2488043079204240908fd11fd20fcc2e581278b0e1d4452389f31486295c921831300e620bc47487ed148a06143c0824e8243010c1e48abd09d204ac53588670cea290c7c283f31f19042602781b709220f240848abd09d204ac53585cd0bbe19d44178a6314863e141ee8a58821306dc7f1404f809e4fa42c3840d0582171433a81070efe1ef2083c41d081a0f2c093404f8b0e1d3c1ca8043083a10341e683cb0792013c26b85010a0606dc2e28a030cea0b0c189869d015e214c54a8a75092a1b0433886b31b1a2a4c4d1836f01e61e8c96883330eea079c07c87f10ff61f944588875088615d42b8870b11061b9c314941d143d03e606780d5020e065c4b340f386de1b0418982c3037a078c14d84430fca1f9c3f8880b019e03541cc896702ea0e4c3d7404f8b0e1d4400f83c9021203cc24880c1066e03e433a882f10ce2634921804f0d4e0ab413f85cd09d204a452c8a6113ea290c4c28a63037a0f7480240f993f602d452e404f81820f24433898d24861a3c35382ad0b62173402780b50ed2461a027ca6113ea26145318313009d03ce3a78a03016a124453240c1919627d405788ea8087161c02182cf01820484079824504ae06dc8b080f9155a1c0c7e281098922264a07cc0430182161c12b80f9133e0b3c12281b701e6107400e874506e6281c54b831305ba23f40c280af1f2a1e5c3f687e70f6e202c5698399021204640a78db702690b7602180c10b0e048412b80f9133e2a5c0798a07048a0b3c00f8337084a29a419a827f016a23d40de8fa481f30b3c0608257048a06dc07980f90086161c51e89f122c21c0c7e280af016a239c2128a2884af095c06086c3083a10341e683cb1b420bcc389425781821a9412282cf0086107c20684150e464d14533424581e6030400e812c824303cc060801d024204b606584250189048607c812d024227c451e80c1059e0f341e581b706c64a143548a2909d22802096c0c10086107420686a50dde2abc39182f31b4104860608043083a103400e80f30242109428180cb025a0b3c079801d0182048421280cb081a10742818a0714d202d47e284e5150e19d4569412182420304079801d018a06dc021812d825a45820dbc41d081a0f2c28186a9092904b62c38703059e03cc07c804315b20da4096907304ae0e5c93f4121859e03cc00e80c501f2103447e8a07030a02bc7ca83630e7227145518ad281e74fa4060c2cf01f2010c2c3841d003a03041a9811d024206dc0798a1f058a0db412282c1154a458416c85fd0e061dd435f8363096e02ac2e98187127e042c4b383932a021484a7781730c7a214c06789a3063a079c14f9264848b06dc167835301e6287c090801d083a04742c38a5523e6259c0858d01155e0ca435884f281e706dc09080f3067a091416386b1155d03ce0db85870e9e048406080f907920b643ba80f30b6616e454b88770ead03ce0db82cf06a6288c060858701f20b042fe803102421b1400e841d023a010c8148e81021603cc402836506c625ac0cb8fc907260b74170897f271d06de090801d059e10741a9811d018203e40218587079a0f2451c8a0d0d760b140db8a3d22c20b6434887010e061d343ba8a2f05d62544154839302d21484314863d14561b6c4d1867103ce161451986b50abe220c8a4916f10e2127443441b781f228e409080c100622abc35686b1146606dc2e085b313810cf6090801d14b6) (ReplayFast.packedGroup 6 0x26fc0378933132a075c47c80c5046606e405787831f463e4470588bd0262092c38541118b0e1d0450186e30d7a10741e68013082a00741e48a1f06f20524499811d0222265419692d1112607d41df8a9d13ce0e1431589670106042c80e82691de9044617c869d05860f2418a826d13ce078c08883bf070a259c1a0810b10023fdc97e87f302ee188c06a88f914ca2a5453a411185860bd419788f9015e01cc3f2811102da1fc2136c31505860e0c25f81f5153a0cbc0f288f9015e01cc3f287fd0fe20d040b6c0d312ce29d428f816c849f26fc1168a1e84670c4419682d3037226520a4c2bb056a209c4df40f180b2013c2c380dd0e8228e43928489064a03c40fa834b0b0e1d0450f89e706ae08b44df40f18b0e1d040ba81990336259c47c893301a203c41a58a1e81e31b8c1e583c90292141c28984a914e903762c380590e4a12240278a3d154a08cc1278a6901ba23f4191826d02ea06644b5893701a202c4078834b0f42288c3fe86eb068109b62c380590e4a1224127841d081a429a06ec41d082a066c01980dd0ab5093e119824f02ca0914211424f84660914009955c848b0f2c448423380b22a940278a3d0b0e1c9424483cd0792281c18c8697049e0cb415e92d1153e09142d885d90bc62a5c4e48233113e228443787e70c1e27ac1c18c1b11fa0b540578936848b161c02c8725079a0f2412792d1153e2a9400981650489093e3d2899700b22a9450386970632013c51e85870e4a16c41278a97037a09b42e78a9f0abe522c3e387c910de213c30788970af627ac3148601056a197a136c997152e16c455283191392179c11984bf114e27ac3e68d24849f093c5348059009e28f42c387250912107c1e58415003a0f242e485d70d662a7c4e48495018a0cbc0cd8a9503ea29dc4f5864304d9093e02c8aa500860f3400983c9049e4b4413f887700ad09fe1e683c925a2265c503801f152e076c1e785c1037a294c2e790e2849f010c1e48a9f049e09fc54b83cf14a6178c1ff427f80b22a942c3872500260f2443b85d9048b27242dc824500a9093e503858700b21c941e48997049e21dc4e48059154a1a5c56888a10fce0c6416a80b5126d093e54f8997154a16ec503869706322a5c0de9513291501660ea92e702f6016454b81d50662010c52983cf111e29a202cc17b03aa0cc43928587083e10541e48743049e29f44338a4d00b2066c92181f52af217344f1864314e22a3c136c62b07ba463a02cc8670026494c2f08058849f075497385870e860754198824f04da09fc4478a5c84ff07541988725003e0f2410093e913ea0b040cd924303ea0ab4abc827f0b9a471c4ec898514b2298c31581bd07ba433a160c013055a0162136c2011485093e2c3874303aa1af402183cb07920f3c52392530b9a1784527898303ca4fa44f982c3062a06f41278a45095a55e47d780cf11d22554656837f2411093e0de831500860f3c34c86e308de1d642af86bd0cda0b0c16289f30696283a0eac04f030b010c1008a2902f6219c51983cf144d013e0218587009e1c943a285c510ce08040bd8a5314d20f3c54b404f872a161c0278aad030a2a940ea8a97049e16c42d982d90ee9093e0278aad0b0e06141ca8aa5063e075454b8693049e09b4437889f0da5093e0278aad0b0e06141608395154a0c7c0ea8a97059e1d5c4178a770d261aeca80941f12d6288c1b882c501aa093c3fd9518849f161c1e683c903c2093c2d787a30eea178c0f386610566268a167caa50b0e0f2c1e485bf0466227c455886f24e209b4a80896b283e288c1678ab314ed0b3e35d80d52a4a161c1e683c903c216bc3ba81e707ba268c2518507122909b6314863d0c6e268c3ba81e7110508ce2df83a883ab161c1ca8185009e2ab41608aa5063e08cc0ea870684af172416c424f83ca078c3ba84bf134507562c383cd07924b443ba81d503ce1d544d141d5954a161c3ab83cd07924b443ba85d903aa16e4122c3c92af2095a0eacaa50b0e1d5c1e683c925a21dd42dc85d90d7623f41228a6903aa22ac1278257a9da29da127c3c90a3a05a439c896b1112288a122c5d9079a1acc2c581b303a627da119c3c910ed06160bd818484030f2c00e84f8830b013c5568231153e2a5c02182010bc2177c4cb8a53079e06145344201809e2ab41188a9f252e08cc5298633140e2a5c00f899703b60802119d297152e010c00f83ef079e29a4354931303b608ca118c5cd05b108562ef88f6830b109447e831d030a4fa450341858b6e04860f288be809f161c3a8804f1252061402781210086093c0bd8867097e06dc41783910c7a3634a80873b0ce21b8437c8507131a4c4c10a813506e209144c28a6311d629641188a10848b0f3c4c78a8f11e629c450c82318636079406983dd058a253a10ac983148629344748a45141e293c18d81e50d36034c360846f058a0db490741b794ae2a6c1e78a6a82f705ec0db4185809e0484156804f0242093c0c28239036e219c02182150b62173411889e3131e0c6c08793e913fd08c634c860504620f3c122424f87961aa42bc848e8463260c4ea8231149d09164ec898514c608c614b831b03c606ec2af944e842b013c3b18120836f2a442ea8952830b013c0908043003e0f2c009801d10ce15e4486891f02f62b2c1e784ef124505ee30e899e8297)) (q (ReplayFast.packedGroup 6 0x2bc9f48a390b0e1d34517867501e6030c4a840f387960f3402c804f1482032494293e91472246c09e80ed82f201ca069c3cb079a01640278a4101924a149f48a390b0e1d34517891b079214740b491e912a201cc0bb88e68193013c05793e91472161c3a68a2f083a103435b90a6815f013c20e840d02ea02bc06980ed145e03c428093e9019103c60bd8a3300860cdc2128a29079e289c2ef86de819327c400e88e701e228a406484e301663f8a078c17b14660f2c3548215092e4c4c51380ab04e62602076c0d3009e02bc1008a29008610742068013082a007448d850309d203b49f4898d2486065c4f880cb0d4e16c403e877f016a28cc76e8e15079e021c0048fb881db246c514801d11ce031c0588fe281a702bc20e840d003a0cc40698201033607c428180c7076603c46ed80ec81e310343bf8201083a140c02c93e914d624e450484e9016a03ca076c3b3074e0074100819b083a066408c81f106621b0c009882f01d20c3c0f092c101e24fa407640f182ea4fa44a688e313de056c48b40ed803a031c20e811901da2524470891313ea042c05888fa81db0b1400e80c7081a1dfc07880c101e613a4475895714b20c5c068893106ee03b2079cd4b1c2903c61628923120a234c4928377062e03441d180ed8d824822069c0af003a034c1ab812d0bfa02bc092801d069a107408e817b01ba0ecc021801f002603b40788acb12460f3c973891c81e30f24273894b25ce3eb440280c11d363a340ca83f1159e042c50740ed824a05ec0218a7d14ba0f3c9738a4681bb1074206850081a7016405783b302f6318c06993e906cd034ead0801d069620cc42089c715aa03c2057c0af076602bc2c380dd0e9a1aec02c804f079a004c5208a2f01a6239c19180ed141a0b1407a82a90726148407986290c7a18dc3268649050219d40b9867113461dd42c280cf06ea079c51987f510e651f207ac04f01ba161c3a68a2f01a6239c0768a0d058a0c8c02c8a41015e0a4c35d817512a203441bb810701f20ddc06882c506461aec1788781064603d2083c6290c7a18dc4d1877500ea1842076c059009e29042c381750df21ce4a0f84d11b1a141c28e863712a2268c515877501a20dec0f380ec81a7161c06e874d009e28bc02c8a4102ea065c33a838d00e502be2c380dd0e9a016402780af148228bc14480d281db1aec19180f50f4249c433587f081a7161c06e874d009e02bc517805914821aec0ba83c9141a0b1407682a902d2065c31e86371456239c4d1877501a60c8c1ba81e727220bc2076c0af01ba05d4039c01d083a047c0278951141a1b9c48d83410216200440192fd0f6e04e426b84e9145203b4473824513e2124418c80ab00e503b61bb82c500b2013c5208587020e53ea057c58701ba1d3405780ed12521aec02c81990336241449c891711a60ddc0a38111058a0c8c06886290c6e2444497807503ce22243f0887505320a74a3e890d121224b42ec861d041103b602c841d003a24a40cc811901e224e2057c58701ba1d3402c841d003a02bc1a580ed091227ec119811901e103b60cd834b033207c40768175022225bc480832301a2240409b8a0881db007420e8119070210343bf834d06921be44e3896f13da01d413140af881a1dfc2c380dd0e9a01640768a15144a06640cd81f1129a238c1918111139e01d40a386371436098c4d2835713de0b0c05788a90fca24c2131c065053237c20a3c19b0026121a088c38703e2066c009863d051e07ac02940ed803a107408e80ed058a037435d817500b2161c0098111091206640cd896f12020ddc08585650646034440187ff0efa1eec0f0814700ea098c4f641118b0e03743a68013082a0d5c08889fb046601f409892b313bd08ce18c8175079206540b488ef14da034c44a4131881a1dfc4ae819f01fe05b2088c40d0efe05d41e5801d079206640cd81f1018a0444098816d1292235c18c80af12621fb43c082e7156625620b6c10b00ea37ac4028ece8223004c0884131803a03144a288df1396042c0578e071d9e021c7c040ed858a161c06e874d0d7605d402c801301da26d44e3819903360e1c4a088dd06ee042c2b2832301a2200440187f30f7607840a3919b00ea2672076c01d083a04742c3805901da08b4009848913da066c0f88111a5ba014a076c40d0efe0194116858701ba1d3408882a3026207c4076810b1bd6023c714413193be1d544c54111881a1dfc2c380dd0e9a1074712810b01da14044ef8e6d1b1a493c55e40ed833207c4959894481bb01640278a39155203740768357137e0d2c50f804b802608b44f3863d00962452076c04f076628e206ec04f1472280c09880ed022223e406e893082232a0c0278a3900b22aa40ba841d081a00740ca8967023224cc280877f09ce03c450f83770216252c055893e81e30e1c96040ed809e28e402c8aa9070e107400e87e50ffa03b447c819512ce046449985652582287a076c05915520f2407680d101a6259c0b48a7481db1fb43c08a03062e05d407680dd815e24ca02cc04f0b0e1c9402c848901ba1d0451c80f114060444098c1750332066c4b388f902b624ca088c5870e82280c0b686e3026204420b6c69d05260aec15a82bd137e279c4ca81e3062a06e416987eb0f9a081a098c38114061a74206801f003a0efc1a6832d065e) (q (ReplayFast.packedGroup 6 0x9be1b7873f14ea29dc5388691063e1b3c44f88ab10de4a7430783a114f2064c3af8a6c84db013c325873f0bc216c4041820114ea29dc4ed8691063e07ac14786cf06d65132131d2bd0741082602786510bb2178c1e683c925a2020c5198a35144e082413183dd040228aa131c3c921fa15d488b42579e420fc4792423387960f249a842098bc6289c1e683c925a228d402786510062020c1e58013082a0824001807d182208c41ee9351145508c600983c91aea55d2104c5d914660f341e492d1146a157c2f18a270bc228e4027864b0e7e16c4041820114560f74a42889f10de49c42cb859b04de078417789d309464b4c147838f1482144c4a84201802655e4aae41e38446013c32885e3079a0f2496880310106004c10081e3146a289c104955d04620f7445b42319e26023c864420180261054001807d182234dcaba41e38402088c027864b0ca21cfc2f085e30106078c5288209053e085614589e684130f2485690ab07e242a20f1c5e102f216c418f86cf11564a74453886b108617642f183cd07924b4400981e30516272c4f289e313aa157c2be83cf13b22a6402a42018446013c32586510e7e17642f085b1079a0f249688083153e2a9454b855f063e1a4c36788a7115621ac94e857d0006078c14589ea83c70a7c55d90ad011a3c3a05ccd43247d020e04182bd009e195c041821d01060af402786550c9e103415c806f05661054009923f0172438c43f81e307de1ed47fe802d1d8a43343d88ec283c7103403783c903c617ec42241e3949a1ed47fe8cfc809f013c0398a3c81e301cc02c8aac8173103404182b900de0acc20a8013247e0af41e683c925a207f40b280550172216c078887f0caa161c0218a3f0ead03c605c841f081a189c0c181e30eea161a05cc41f081a02e431381e3009e03c20f1c3c903c629344dc8a3f064d078e1e48d0d29fe02240f185fb297645020f1c64f024e3ff43ef41d5a2ee08742f4417d8812451c7ac80931bfd05e61e6868f0d321a442c68a9282ef01cc39f8a510d1627ca0b7d2b11551020e04180730cae1e920b4ce41011a37e2067c1190f7902e61e6894281070f341e48997019e2a5c0b4816f0172438c2db8a9f0b4e193c04140b982de033c54b80b9154a265c0de893b140d05be05c8aa50bbe1c1a0b4c01f019e09440ec40cf81722a941e686a7019e05a421e85850caa218a0b4c0cf01722a9400985db2401033e05c8aa50d4e0f34009858b0bb6015a05cc99702d202e406789eb03c61cfc14983cd0792193c32a86572a7a16142c48a9f0d1e06cc2dd88070db9033e05c8169003e19541578657137a075c2c440b9809e28f415a804f147a016455683870d8a05a44cb83210d760a4c1e6801f002627ac04181e3283e1cdc5118671058a0dd428d82bb04ae06cc97f81fb153e233c2dd80cf240e02e20b4c99705262a5c0b489eb03c618220b4c99702d2079425f8a9e82d32a5c4cb85c102d21cfc39688a70f9a0c84149820c82d3013c15a8a3c82b70e4481341498ebe174a0a3c3f710b905063518622827f0cbc60d4139807e0f9a09bc743164d04b634a8ad0824b1a9424f411f88f21492024c45d009104461c38ca080e71bfc039410f858e2e1a083c129080902b612180ac81f310cc8d840f58bd615ca079c243142503be21994a281c7008c7ce40d588221082064c43529ed02be21a907e810701cc0278a3d057a19343d240738b0e004c1e480af00e603240418489071603cc197924701aa19349e640d580e6161c0648083091202bc079832f03ea0354a0f80e30e9a034e50a80d31369038e2c380c9010601cc057848901e60cbc9238149143d035603985870192020c24480af083a103400e82bb06ae491c24585010bfa0cbc1a680c5023a04ba041c073015e03cc197855b01060aec9238c1b070a1c32041c073015e03cc19781f501060f240288013003e0ffc2e781fb0bfa16c4071855b10ee0f2ca84803107de016402181d918c603d43628387248e1484187864d0012376439b86712506035472b857501dd03d654d89c70c0a03bc89040f38106004c1e4955d07fd03be004816e810701cc0578059083a0f2c0098415003a0f24383832d057a0e2c0be82f9077e0e141c0896f0106047c97c814081db11444c78979037e25ca06ac9e3131e26e44ff8315021d034e11689de819301cc05780590192034c97380ee81a7004c1c592e700ad032603980af00260fbc06480d30716015a069c17b00621b0c03980590086107c20e81b714121aa41a5813e81930fbc0398331015e07d40bd80590086032424083cf036e278c923838b04620aec4c78a8f13720c542de810e81930fbc0398331015e07d40bd80590086032421281b714c22764923838b04620aec4c28a63135e0c542db810e81930fbc16040c383c607944f2407383aa161c02780af14721d34517855b009e161c51c874d145e01cc4f883190586016452085070a3a14845158951018603540278a390d76161c02c8a41079a0f2c37c9285283e3634314863713461dd41bd81e70fea0bc4439884b28fa219451986b31451030e4a88a3901da246a039c059009e29043628587079a0f2c16393e914721d34517891b0192240c94286e1141a034c51580c30a0e14844a88073068203540bb880111ce212412288651451030e02780591482) (ReplayFast.packedGroup 6 0x22c0438e3e821339a4042905e80df09d41358f2480b305ac0378a53079a0f249688a9f00b2004c08483dd14ee55e402a410994a60f248c585b50b72177455240e587960f2407284b080df01641e483ff02b601bc392807300b20f341e492d103fa020c009810905f60c2c361822b0ef20154093817703a607441b44127879235a46d18db31b160fc404b8183032e34b2084c05900de056c04181090312049a0c6c50d247d06261e48cd2824f00c41e683c925a207f40098127144e062402a83d103050626392841f082a190c4ea829f0f4d060e39283cb0026105403e870d12aa47a45228513236644ec0478f74821300c402c806f03fa020c00984150306049c0c486290c56275421183d102110626009805500de056c04183cd07924b4402c8183144e0dcc039873f28e2230c3f38725083e10340098415066606240c6923f0c863cc489180890efe39d20c6c8c9253a01cc39f803107a225540bf82e8831307f409382a5053e26ac4ea84d3036607440e78a1c830752ec1e485fb079252e48a0415b82d6004c0418055006210540ad85fd25ba01f40ca823507a1056e0b5801301060164037872500aa0f341e492d103fa107c20a923f0c8619740c1921304c241442fd860100e61dcc371873f024e29444ea869102b6505c4614183810601640378725079a0f249688415083e190c32e8013247e05ac03987770ee607f420e840d042617f482883b718d605dc2c5861d0d66216c27d8a3f0a2a291c2718a4282ef060c55f8a4f0b7e2a720adc62b06f901be039805903fa0f2403787730eee1d845548a8b15720ffc0c78a5680df056c0398059079a0f2496881fd010605dc0ba81890eba1d7c96980f700a201bc4e08a39144e16e4635406f832629fc541806f148d06260ba81fd14822ae40c9818d18d62a2c4808771155216e40288a5682ef056c02c83c903fa05dc55c83ff0106004c1e48a5700aa55e42fd8a7907ba43f479a808f228105de02c83c907fe4b4c039875f0eba01641e683c925a2020c009805500e61cfc0bb8189153a28d44f28a7f063e2aec95e81908313062451c8a2f031f16e423591a083130f240378a8313ce11ac14f85fb21fd01be1e485b9222a0a7c4ef957900de276a0bbc0730e7e289c4ea8a51053e0dbc18f86912b05056e02c80310106004c20a923f03d605ac0ad8415002601f491f83c914ae015455b83d082d701640b240f781ee06340c78a2e81ef239c0c988ee80df16e423583dd2301016607b805900e61d843bb864b0ca205ac1c085e30bb20f341e492d1010605dc7f9834d00dd05de02c80730ca2020c0f1405981ee05ac2ec85e10b620f341e492d101062a7c5528a9700b21cfc3258761155a521444f886f0c1e27ac0f594d682d703dc19685d90bc216c41e683c925a200c402c873f0eee1d84100816b153e2a9454b8a23150e521444f886f2636183c4f4846913d6142c4b5870914ed05ae07b8059076e16c42f185e10bb203dc10487770ec20804328873f01061074206801d0bfa0d5c280811d046205dc0c4816b143e27bc10a89168313007c009801d152627fc10a8aca82ef007420e811d003e004c0bb8189123908c654189fb125208563458189815604ba0b5c5e108d605ac499818909ce42220b5c3790dc616c4a42889f11424c6c42c872b026e0b34283890503c605aa100c73f155a2aa45128a9b15161a44a4288a110b21e6c273893880b3178c07b832d0062020c0398059155a1b141009246841303dc041854d03c64b742ec85e3079a0f2496882090cbe1ddc3b0806f881a01bc00990512242480469489ab137226ec4e3899d136a15d4315846b21b5082607b92dd0bc60f341e492d10062020c20f84150c961a84321889304030e1c16541e38026105491f8c1126a6192c001804282f3350c14540f7809e192c0418013082a03dc91f8c1126a503de12b81e30412088c027864b0e7e178404183cb07920a7c0bc8313063e0c745018aa513ce23e454c81eb25a60a3c137870d14ca2aa41828967096203dc53a418b954a18fc54b417984ae078c104829f009e192c2f08083042a095c0f18209053e013c325873f0bb216c40418179152e27ac34981eb25a60a3c1c4826f0d9e2ab41b58a2312d6227c10086eb263629dc289872a82f3020c11181e30412095c14f826d009e192c328873f0bb217842f185b1079a0f2496881790d9e229c414818b046609bc4f289e313b608c41ee87250ef216c400983c92aba0fe41fd81970aea420a137c1eb1a7508c63288031079227944f189ed13b61d7c1c983dd13be08c423585752305062e2d8804f0e7e088c2f0865102f21b3c44f931b0106078c1048257053e192c137827325a6062c4a24273851627b2137c25703c6082414f804f0c96020c47f828b128a144c10089da84db013c32585e30516275212bc1e30412088c027864b0ca21cfc2ec85e10bc616c4041825714a629440bc831f0d9e22ac94e826d030e247a136c31f04fe2aec1b58ff313a9095e04183c9221e078c1048223009e192c328873f0bc216c41e683c925a2020c12b8a9f153a05e418f86cf11564a74136828b13c909b654e831f009e1cfc1cd42578106095c1ee804f0e7e17642f085b104da0dbc13780750466259c139827f863e0e8440688a30d9e1a443498a9684e705fc0c6957911ad))))) (q (q (q (ReplayFast.packedGroup 6 0x32c02580cf01063dec09740838eda244c05988d3065e07d4488834f06b6020a067c04b09020074065840d0efe013c3b680dd0175012e07680e51252120400e80cb21d210343bf804b03fa10740098053032a033a076c04f0eda120407290e9009607f420e83cb002610541e48053032a03f4256852b0bf10396027835909020074065840d0efe013c3b7804b03fa10741e6801f07960d3c1ad811d03ae0394076819b01e204bc0888805006232143894111879a0f2c66e8cdf0e2503c602580ed065e245c48681f5045a2442076c1fd0b5503960fe801f03ae0f3407686ad01a318642c640c383660f3450181bd03722a4c4df86ad0c49020e48b822d1219016612789e68097020c02c873f0086013c1e683c900624b4415e926701862a74025811101ca2aa454983cf14a2178c32d8621137e2b0c4f3862b053235c4340404b809e499c15e83cd07924b44018832d0902105400e889306b217f41a7835b074e280c49980cb143e26fc05a804b00ca471c63d81eb257e4b72061c04f01060af41e683c925a200c419680590e7e120420e8415003a030c55780d11126471c1ac85fd069e0d6c1d381eb0196047496e81f1257e43a43de8c9b1a2e08f448640d18062013c02c808301862abc15e832d0e7e010c240841d003e004c20a801d01ca03441ac834f06b60c1c185811d03ba0efc11593530bc6557491f81b7032a066c3a389df125204c450a40e58bb2186432d40d180b2020c39f804f06b20392061c04f0e7e19bc35686b101860344072c2bd0062010c027801f0bfa0d6c34081dd0cb621042f189b9079e26aa068c2bd079a0f249688031065a105444991c7074e3662061c04f0d621ab43379267057a0f341e492d10062007c088946d0c5217f41ad868103ba21044dd89a1133a24344dc89cd0632079c0a0888b1105020e02783cd0796020c4cc86c50dde0444018863701861a344c8886f0d5a1a94358889f131e26544bc85b31ded030e31486ef0d8a0f341e5803128da18dc346897713221ab435281e7131e51f44ca408380260f249e680590e7e013c061898b0106265439285b101ca05d40cd819911b224f44848323016203441ac888712f103960278013003a0374029834f02460e1406c909681bb17f40188043009e004c20a923f056a08d434080028107010c0bd88670106263a061c73f00861d1c4ca817b024a263c2ef8083879e260a02cc0590b0d01ce6648cbd191202246ac40598eda013e03980590026015c02780e5010605ac2ef85d71526030c06e813701ea2784868808f1e2d0376880912d0aea42ba061c0590026015c0b585df00e6175c4ca804f01ca020c206801f03b6030c88089e12aaa3252061c2a3054e26fc1ab8a3880e701cc04180590026015c02780e5220210344f0877f192901ce06180730d2201640098057009e0394029873f083a103400f83cb01ba262c0b285b10b9e175c3668991131e229c2af886b026e278407a80f103b622444c284fb09c63d84047919c826f10348a680950efe39f207ac9e10aea3d9c04791a281e343442be808f13c23c5a072c3c90ca20ffa06ec2a70642030c0398691009e1cfc02c801300ae03740b585b10b9e175c36e88a70f9a0a8c07289b514fe29f4a4581bd06ae27ea072c04f0e7e01cc348816b0b621b744508859114e1f3402c801300ae175c2e78651018603741908083053a03940f2820b036617f40788265137103c602787610d9601cc39f81bd03a2078c50440e580e6013c07289e481bb0c8406186bb00b2004c0298073009e015c1e48a2f053a274c0c884bf114e28d43e681e50b76082c1ff81e52af228ac51783ef083a10341e586510bae28cc0de89f1112213ec51484e308de47148ad8dbf01ea5702061c0730d221aec02c801300a655e4027873f00ae0fbc1e485350eee1d7c43b83ff0b62194432585cf0186037419086dd113e229c450886f0f9a0a9c5208a2b146628d415186e30abe225ca4581bd13e20914514847f1afa16646e540dd80e61a44027873f00b2004c02b83ef01060f044c889871302266414f831f0dc60dcc4bb86cf113e4c6c47f8729051614444f0916110c204da061c04f0e7e0164061898113320dcc13f81871211030e0398691009e1cfc04183210dba229c3e6820d03c2030a039c04f0e7e016400980570792265c03987710eee2a9451e83ff10ee0c8415385b10b9e063c0c5407380b2004c02980dd01fe265c0398a3d054e020c20e840d0a02124468b8a6881bb2a1c0398a3d032601644cb82a701064182039ca8700b2265c027873f0026014c3b08773155a2a94100807301b200cc50389b1113e228498d87e713d209dc51181b9069a270a039c073009e1d845438aad0402107420a852f12d606048494073876e013e02c801300a6020c20e801d00e6013c0788387065e04fc2fe924701fe065406e81190f7a24da09bc6bf079245046bb8595093a1e12072c73f097e28d44dd87610ee62a8454e86910dba227c98d813712c603944f4834d14350396283850b01ca29ca100c5070a1e142c4b580e514ed078e166891283a30d5c4da89bf138e1cb44508859059a24320e7ca29030e248a0adca8309be277a061c15b0185063e4538a9f0f9a1bda0c4c19b2421060e0018e6482f3009c9ed416b8792016400993cc82b7004c20a8178824f) (ReplayFast.packedGroup 6 0x26e041801f0b0e013c1e6809b0e922a4c30c947e813700c40278aaf0136175c54d409b8062013c55780651535020e025804f01061abc514801f00861ab451983cf144e061451c86b113e20c6404d83c907fe178c2e78981146a079448d80b50605020e059804b003e061451c80c30bae28cc34985cf146a178c4c081e50642026c021804f0da6182445380830f9a188407a820a8167030c025801f003a010c0278a27016626042ec80c08167012c0618a27019628d400f801d030a28e402781fd0642179c05881b312b61f3c455812d0165032e025801f003a010c02785c90183030451940c382ca012c0328a33003e010c00e804f144e03061e780b381ba28a204dc04b003e061402783cd0b62026c35690a4813716c451c86b5146617044e04065809e0f34852405981ca007200fc04f0ed6007600f804b01360074320804e803f0074027871b0b0d0076206877f00b2013c059801d00ca1a3c35686a50d62030400f8586818307f4149804b009e22bca3682bf06aa03040c9831b0ea62fec50180c311a1030651c8a3319e227c2032c01d03fa00c402c804b009e004c557801f0b0e22bc98a806480e7012c02786ff14822a842ff8a0880cb012c2c386d7115d007e32b87e2803b00c402c804b009e004c1e4801d155e007c4c088b90b0e195c9e6401f8062013c557804b079a004c20a83c905720acc93392d1247e22bc8e385870caa195c2c2821d003e26e44df899d1376271c2d9862b03aa478a00fd1c707920c9c51f8ffd19fa2a6c54789e30c563b147518ec9028e398200ec0590096013c1e683c90d5a1a94358801d147228cc4c089f105724b444d48a35037e1ad4452401d809e1ac4352868f016601640c9801d140625e43a9831f0da20acc455813b139500760598193009e1ac435286ad0d5e1a3c02c8293003e007406580c10572077403985870ea621b44df8a65126606fc03280b51c15030618989851212231c05a820e8167012c51780b3030e24a2059c04b145e016402780cf13f602cc34786ad0d4a29f4060898b037a0342060c2b9056626d44ef836f0181034654182930b824aa40ad82af136902ce0258a2f062600c4149804f155e2a2c1b98399101a4bf406880b30b0e22bc933817b131629f40de8ac081a3188430c89b523d629f2067c03100b2012c02786b1155e033c32a86530b0e4a5c45740cf8062013c3588aaf009628bc02c801f0166161c457835d0656499c49489b514fa262c0ec80650376395a059c031155e2a2c1b98293079a0f2439f864f0cae1d942c285a7150629f40598a7e81830c4c14983cd0732203497e91eb05a629f40d986ad0a3502ce18f8263019d02c61e680d08107012c374898080e71c54027405980e6012c02c80f7034a347c0278235079a0f2c38740738096016407b81a51a3e013c20e83cd079600742c3809b00e628bc494808301661a3437a9267023a262c7fb82a72249020e02786af0d4a1ac406040738b0e012c02c81a501ee013c00e80b10106031c03986a50d62034c45740738e96012c04d8d1f009e2abc076893914d6264c03940ed883e10341e683cb082a0b1c557868d268a04bc49c40b1809601640d280f7009e2b6c473891b003a031c51484e501623e6a039c4e51f350166025804f003a01cc35787150d4a1ac42c388af01960304069891b145227c4272805881a70074065875328da29944998a0313ce139405a829f1f71030602588af009e28bc4948a5d150627ec0c3831f02821f9ca36880b13be0a7c96740738096013c0398a2f1252061c060804b145e013c1e683cb0e7e1c64018870f155e1b1c3618a8b14fe2a0c1b9831f073a203445180cf14fa16142d886d4819f1a4c2d986ce80e7013c03980c18b0e4bac059c04b009e2b84457409b8d861b144574073809e0f341e5871900621c3c557841d082a4a4c0258235034201cc0a78307061a1b242e189e10136361c2c78924813705cc4f0810c80b302d47f1404b81360e141c08013082a304417e830700b210343bf804b009e0f341e5835906b61c4c076409b80b210343bf804f083a0f341e5801d069e0d6c08e80b301820efc17d82f3019e026c389812f121903060598059081a1dfc02783cd07961c6411a870f29be111412940b3809e0d6c1a7835900b210343bf804b0796004c20a83b7016603040ca807d01a603b6344801d083a04744918957019628444d7816d021601944ec8e2525ba0a8c4c240d38182013c20e840d07961c7c50584fc81830edc021804f06b60d6402c840d0efe012c1e683cb003a031406086af092e1c8406988410b1a199c4dc81110aea33d4679871281a7013c025840d0efe01641ac835b003e0304357801d018a0f2c24b8721079a004c0ee93ad0b09030600e80c5124626bc060806518f6383463c823f0d02386a059c01d083a04740c48199016603144918957142226bc06092e4819f00749b840b38d5e0f2c00e818909ee031424b409b86b60d6417d832d0d024bfc4204059876a013c01880b30d5e2abc15d82b5069e01644e389ed045a289202cc0cf009e161c3a3809b009e0aec15a834f00b1033e02782bb056a0d3c06780d281cb013c06ec3cb0555033e02783cb055602ce02782bb056a0d3c0258a11135e08b44ec408395b6013a025c04f06b20394240804f083a103400e877f21d2)) (q (ReplayFast.packedGroup 6 0x338c7dd827123fe098a13fce651f62403c882843105bd09be73d8e9f1caa09bc0df427987fe4c7213bc42b155509ce002825c84df19fc73d426d9562031a131c1fd292d0976324823284af3f6c7d38fc11c220fcc13c425387e6093e2b88245886e05e2119d49b04634adc7f681db1bf108b6a2a9130842b2aac6f8420f810e3252106c7e90455082e12f92e884130254793420184b637e20fac0931bf107c621f84c90219079e2b1935503c7025c040416f8a2a3ee473683b900d1041e04a8ea68187030c04a8ee91e52075476a40c387e210ac6338de91bd600ac08380c3076e05ba0f0cfd7206204048d441db811e39aa0eac42b07e20522093c08f19290426093810883a344640438e98839f47fc9b941bf805a080c2328039247e099c11d86690a8a2aaa073c25f036e006c64c40a98f3a0a846188d1b1865029618482f7007a02a407340a3814a028c26a41bd80c2028c01041bb88fa02a2009c10d0026126a0dcc21d0f2506de17080c483370fc41fa915e817300e405c418fa06e19e40c741938dca0b8407f8a208323152c580418fa06e119408693e30cfa059c26a418b87e239f20c4c43f14dd061e390825f05c20d9c1b483810691061612f8ab48303325c6fc8c9b206d05de1ed817682ff327c64e90371bf505ee215842d1cfd05de1fa8c8082e700147b441718bea3a9a0b7c5411c0905b60028f1882d70ecc2b0416580723044165415982b20f82087c1b1021d056e9958528829704ec7b840d38b26034a0a4c0c30e6215041db91308283103c205873502ba14ca09fc25f250d04ee001916a826f001478b40d781ae014a09acf11000a42a2098cf3f000a4422097c6bf0d820f7a096c0392962523a092c3f72785034e01a80d28027004c23141238026185a090c01308ed047600993a28223004c1cf40d78026035a087c01310f504360098dc88217004c08740f7802628c207ac01327e903c60098f7e81db004c55340e780261bca072c0130931037600984268043004c01040838bde51dc99c80828103020406e8089000a3c0a06ec0d10101036692b883b0981034e13a85f1083502060408e4081a3025483040cf9c76025482d40b5983238e40478dec810710bc8fc4081a926020405a905d011e3bfa040c0b5019e034492a80cf011e416c1f8803520ae02047c9802b0bde01ac11c825d2bae4112040c3f10856111c1e295b3208a01ac01689350472207440a87d90bde02040d487f711e23fdca4a80830676039a068c08f293641a2067cefd29363c2c77d83f10bde5704ad98ef8819709a405740c387e2167a05bc48509d902d60029255016e523c13393c7027a1114a4d8003016a41e4836905b1a3241cc11f85ef078a111c80483ef0aee41d499d8ff7097220d43fb944910f2139c30640b781861804001908520da416c83d80b720ee495406540b7847e0fd405b40cba0e608fc01c85eb078a033c7fb80cb2676411c83a920107de15da067c42f09723354ad990468187526c06140cb9bc21f642f883c51fee4cec06783f10195033e83987f920e9032e6f087d9107e09ac30386bf085611c42368d230a6e349a064c02d0f89030e4f09078818311f4a9540b5885a10bc85040b3800a3ce2058c47908f64fb42d44081886a17bc0d49227103a20543ec87f701021dea041c4b30972020c80c409ba20a000c795408381464fe408c8ddf02e203641a880c480eb023c6fc4073893a0f1a032c023100a01a202cc0891e45013e5f18be10b6e2d52025c6951e59010e34e844329821c1200fc3f11d15007678392590191004e00e801f009e219c009876700a9007e02c8083003e010c2c3804b00ca01cc0db8749016a2992039c04f12f601ca032c0590096013c009806480e70164025801f0086013c009807314ca02d4032c6ad01624804032407380b2012c041801f0086161c3a48073036e02cc535407381060c7c02c804b0062007c00e804f0dde47cca368149155e51a496a80730b62155428380c300b2007c02183c9026a026c03a90f48137016400f814b008501ce04d81fd00e60164025801f009e1bbc96a8031155e0074a3491f302ee155402c8083063e141c06080c394862914a7889548183007c02183c90bf5026e02c804b0e0d01ce02783cd079218dc301828c8097007c02783c907fe173c2f185b10106161c02580c100e61ac404d869f01961d2406140cb93322a8415381e502dd030e5548995153a24cc1b9831b054e07940c3929080e70f241ff85cf0bc616c443b8083003e161c03987491526265454e8a0306360482039c3c907fe173c2f185b110ee2a6c03989988183013c1e483ff0b9e178c2d88877010600c437f8725155e1ac406180cb01822a4c4ca8a9d0bfe280a065c04f00622abc358801d23e61c941e483ff0b9e178c2d8887701061bfc4b18961127a17fc4a440c3809e00c455786b128da1c941e483ff0b9e178c2d8887701061bfc4e589e513c617fc4bb40c181060dc40bf831f009e0f241ff8031155e1a3c2d8829f0732203445186d28097007400f804f07920ffc2e785e30b62020c2c3804b14ca261453181cf063e1d2415381e514d608348f987cb12ae20341b88398816700c402786ad155e007c0bd80b2816b29441e78a928167295c02786ad00ca17242ec8031155e020c554899915421a5415381e51175) (q (ReplayFast.packedGroup 6 0x346a3c84650c764cb409e91a127c6091c06881e1031e2aaa068c20301a24c741f7827081a3091c2b883d91f0e04ac0d49324819f119474f8e3f1d3606fc2b8863b265a0fbc714813d263a3674708409d80f64532034c0052231009603d80a3000a00dc8868e89004a191404e807b006e432405181a9087e043425981f120564604002910d048e1194996813d228210dc90f88ad07de4c747e6402580f600dc86480a3000a44347448247004a45f4034809d812241f2034c43b1b2e3654232863b27c64cb49f0902b206604f409588ad00d23f343c391fd013a1fa203dd49b00f5031602f947900721194067407b80f6028c08a80c4819f4cb4092923e818b0014857407ba936058c0498163012a03140b180a301a201ec002906128f200e4002846500be4cb491f8125225600140968025086215c4ad280cf103a207c3e1879102f205ba092c7b3023e04920b7c0050a2a05bc42b81fd26c905e6012843102564faa067c4312b4a20743e18571004a001412081c302f207f49b28f80818b028c00280c527c6033a062c163012a031405180d128f200e4002846500be48fc03e905b220605540bf40c582c6034403d80a3012a180406f80250862347401c800508ca01fc03e8c1120b6403c8ff813d0256090413f806926ca1e1c4b491fd013a03120b1c0a3000a058c04b8e6a82c7028c0b193e31c81058e06894790146001473e818102c6391c26c8e3882c73474a3c860101be00e4002846500be4cb49f0807f247e0554082816309b205fc75a41638856180406f8e711cde39b41fb95a524ae20ec2609131075a058a0c0d4790302562c13b8eaa830310ac0028e711cde0fdc6f395a482ff1ecc26284ab024b465ca4183ec81a300dc05180d103020202068c07b0c02037c0518005006e05fc068842b024a02540c3418f87de4c720c3c465265a04f49f18005222640446aa810104523eca092c0370146034421580051cce1914748867f155503460028e79012a43f203dc0a32676063c06880a3030e049404b94790c76001403d4125805a10ac09292571076025c04983f708560014a698e6e830f03440c380a2831f03440518005012e024c7324187806e060604b80050126399a068c0a303e218ec00280cf010251e4002818707ee03440c041879c8e025403d41819c86374c71c40a3830e096c05181811ea6022c88c418781460604ac381811d31042608493550ac5028e05190870303028c0c0818704b62cb20c6c3f71555061e046818104b6028c04790608093012490a4181830e06040518f02830f024c6fc8181811a028c0448e4082ff090411d8e6680b300dc02c40a3a936028a096c3f72255049e0478f3a8247021c78a40ef9eaa0f6476c40e7890a1282061c0871eb1028e0518f53014619240e840a3814651e406180e72556192432382091bfe37bc6f98dfd1c0a00b42b8842b07ee281426040e78c92049a061c0c30c923fb2020c1330081030e32480a328f24144061958b02f6076c10a8dfe818737bc0478e4e814f193c70240a3806e45ec74580891e8d016602c93472219016602c8df5011e399a02cc09500b100de05382610146119401b864507b600140788039046a030a053c0a707b6028c32283ff0259030e1ff818c814f0014051c3db006e526c05386490145029ea4d803707b60204324808d03cd028e08481e6806f00dc13080a70186017c2328ee5000a18ec9f180f1265a40dc09e86791af636bc6848c931ab20d2421b823d020233ac07f82e1036e097c0c380e706ce028c09140c3814e030c7a940418a7212d402040c3806e0984324820f006e098474c80a7806e0984322860101be029c038800527c640dc0cd86470186060404a84311aa2359489884c1004e20e440b825f0e421852061c4650c02037c81b932d027a01c40cd863b000a09840c7861b018602546ae40c3991a31f40bf87a9032631ea053c03704c219140778095011210c40cd80a70c924144013825f25561c843238f2b0c2a036489840a781de191404a8089006e066c21882610c923ca482880c305c220f407f8fe7019a44c477484810a82029a061c09501123ca421884471daa030c9e0900d24ae3cac41d872f045903be01b82610c9203bc735412f9a7a0a1a077c08f03010106242802b01dd00de12e949b04e6119432283db0c764f8c01c932d247e04f41338279006e01048568e551f4e42ec80390d5047a10dc080404188ca4cb409e93e30c760f6c020826f048e04bc21b90b50406095c4028252825f40848a882111f81010687f8e69202644747da843705bd00de1ed864504ba09cc13c8465265a04f49f1863b293601c409780370082045604a8e568083526c72781351f464004859843100821fbc0ea809f0976040408a90b104721eb439092570c2904be1f883f502ee025488340378c8a00dc04a812f08562aaca4d8eaa825f526c04a8e7c806f0f6c322825d04f2180406f825d08ca00e491f8267265a04f49f1863b293609cc03f8ee50c8a0f6c13f842b005a098c0bc80370482191c7388e6f226201ce06c8124806f10ac01b8e71020244ea01bc09f005a10ac0d48447078a15c409280a12442207440a881b103e07fc10282d10fb220843bd8791273a08bc097803700ca101c2f9833f1cde120c03941798856406c712857104821fbc0bc42639c1a) (ReplayFast.packedGroup 6 0x9409f83ae8087009400b803f00860874110949b00f9010e0128013002e097ca61890f08ba00fc08a820b061e526c02980db0c92031200bc02504be004ca61890f0c8e117401f8115035a17dc0c980170922010c0e1804b00c247fc187805102ae011c00d81dd06b205ba030c45d0e6a0574030868d094a3f82030c5f70e220d1407d405184be530c487845d007e04548ff830f02ae0672021d29724a2077a00bc0250026097ca61890f0c8e117401f8115035a010c00b83a723fe56742aa806103ba014400d814d2a66028c38e930a80c3072400c811d033d014600b8043004a117401f8115019e004c96e825f0326124432385f90aaa192403587bd15da2b7458882991a2d005e3238555002d012e171871d0d71005e01281ad08ba00fc08a80130086012c0c986470bf2005a025c25f2986018402582e303924c84085804f8686054408d404b84be530c0ee836906be006c38e834301460534ace4017804a191c12f806b002e192422e803f022a033c0b140178096010c0128017009e01440d2404f839200fc22e953f22fe231401086370a45005e0258043004a117401f825f002606b40ee801700ce0144a9f917f01a2013c30f80b080cf0094009825f03ba005c025845d007e0454067864900d6243c323812f0346019c30f80e5192a3b8414c82a517f9019e0bc8118809f18dc08c404b8086191c9284043804a117401f811504be004ca61890f00860e9c2a34043804a004c09f86470bf2155412f81d9002e077c94b82e308ba00fc08a80cf0c9201aca6181ad0bee010c313807b27da0394388868d08f20fb431c804b02c244c2025c19116c20ee476a4043804a004c12f93cb0416530c487845d007e0454207818f0c3e010c0128013027e191c2fc855504be077c94b845d0c9201ac0ba81b30c02019c39c8637072254fc1f7804b009d019e2fc8555252e01ac05481870271010e012825f0026010a027c17f009e0602025c17b0922012cac88d1718b631640338c16809730a46158c2317fa17040254043807e009422e8115121e530c2a3401388ba00fc08a80250c36010c06081e1043a009422e803f022a17dc0da8013037606fc9c440c18086009432380c101ae087411083bf070a0a1413080c481af010c06080d7074a0e1414280f481af191c0608043007e19249b183be8183186c02180c101ad06fe02e80c48183191c2ac85f90c32009412f86471522072c0e9821d06c21ce40608a3b145a26cc1529130836b209407894de81af186406b40f5a936031206bc02504be186c0218647035a160c03d923b01ae192418285f90ab200fc0da80e5015206fc07a8360837f009412f86490c8e44c42fc80430ab2076a06bc619004a06b42c1807b037e097c32385f90ab200fc32481d5036a0b840e680d6837f097c17a82db03aa1c441a4835e808700942c1861b04be191c30081d10db2010c0f383a7037e07cc22e803f022a17dc01981bb2b3a4e240ab8015008d06fe1d381be83cf0094324825f00d606b42c1807b08ba00fc08a81e70c32074c12f836883cf097c32385f71b8e06ec9c48015002e54c424893f72a561c443998a3b2262061c483890b054224620f0c25f0bee371c0dd9389002e00640eb4043804a186c323858303a21b640218555004a192430c825f0c8e07842fc81e70c7a03944d988ed053227720f3c02504be191c2fc81cb03a6117401f8115074e00c4019861900d60d9c0d6858300f6191c0608549150a2a0454489270e82061a0f0c3a7004a06fe22e803f022a097c6e3803300a5010e3238555004a097c30d86470bf2160c0e886d90366180430c81bf03a6072c1b08739023203045168a8515121b8c02140c1a7da1bec06041bf8c32009412f861b0c8e17e42c181d10db219240d6807b007e06d40728119226206fc18281e101eb0b8407a41e18bf20d840edc38916c106fe324825f0c8e44c422e803f022a033c0d6858300f6075417080f506120a1c5b041b5936628b44c481b5037d075612f81d706c2005c1a486fb27d9074691d81c384420b6c1d88105067100ce07e80332a5a47fa0dfc2a12261004e68e80128377132c2494161830e05820dac01709fe28da0cdd14f0a7245420c7c9fd12bd061e70f8e35100a3e3a09ccb1f15922b7459082ff164502a63ce8119036a04e405482a1185a1d3461a4139827214e42a0911c827344cc29e911a822f045c29f919481cf3f648d480e722a1030622e803f022a1e2c01080c127d903d607a81bb27d901f603e80c480f7117401f811500c21e2c030807a81a301448f4813880fb117403e8c1101a1039601f845d0c6e03941f641819fe245e4763943b23bd05be22e8115006206740b7834b01f61a320bfcbe717ca1d3c5db417b96e62dec5c88067172505e601f845d0c6e48e41f6416f88ba129426583ed0c6e14ca0b1c125234d010e4fc804315090496898808f012a381207dc4cd01f504663df8c2d18da1d1461541158d924fc2084cc1101890346018845d278a01fc31c92c4819f55ec81b40c5821202d605a8c19012e07ba051d32102310286218817a813b44c42a0912680f74c849f6406984721852012d49b013a0094048807b00d2028a04ec07b1d31009604e8025018a028a04ec07b21a20094a3c807b014601a404e827d019e091c068908b040606a405083ef2b11)))) (q (q (ReplayFast.packedGroup 6 0x33e604829f184d02868d180450092038c3bf840f08160edc01880a10aa205e495184a7034240bc07d82cb027a0fbc3d440a1808a012432580e30efe103c1db84910322033c02780a101f2178caa390d10aea0ada07cc28b00620b2c5ff806f1b75028637684b50141038e325803101fe5574007803f007a00ec063848115620eb40d2855101c600768d691af003a434a071c83100d61dfc207842901fe0f0c0c99033019e46f466a90d8819f40cc4188108814343d43768d2b01f1012602295b30cba011403e81910922028402483ef023a1dfc21480e3019e46b208ecf1521c6150c86c40e38866468c067c3ef005a0f5440e85e92b01012601f8048814316242fd83ff00a630e42b885e9236d01f632e80d10efe03fc205840f082201ac0c983b702f637147e792c30ebe01f41ff803f23ca134ca19822a80fb015402d803d0455014e78a90e321b2057c2a1404580be033c029914f1cf602849f1819b22a212d403e8013008a455a03ec73f01a206fc7e09155049601f2050c05320a501f60bf80e280a7033c39f80d100be0f0c08e800327c6004c0298e9b1d3a3a8c25a80a080a706fc39f93e3002601f401881570aaa17e4248819118ba014c6eb82230bbe2e2c62c82a30e822f443108c5a80a720c411e805323521bb4a1d8fd8837f00e407f955c82c7480c73b405380a646bc86980a38e4e028a029c23d0a7212d402981631fbd03be07f856681a3198c0098660819f45340e180cf000619448d340cf9d32070c067824b01de4482067c0d10386033c0df943b010e030476c41bf8386033c043856921e9033e0e181bf019e194433240cf819e448402c80870bd6570478a40cf819e021c87a41c3823a3a6411e81510006070c81c83ff263a12440c8825f177d070e0a88003002607240c8918526fe20743ec826b1bc2070ca5541518006004c0a841c98006004c98e936507fe4f140f589ac819f00fc06741c3a8763e9a077c6510085032609180871eba3d147ac83f30191033e89089e1019e03ba0dfc64b0cc906f692a807a83770fc4a93417782ee3a2a0dbc53d1e4e4f8c89441b5889a11246fe41ad889a37d204ec73f013a11b441c8817244e42ba0d1c08f1e71067e78b85991ed1056e1f884470a821c0c236815b10710676217844707e2285c49a4199903a14c430540e382661c0c73b80e30f1a101c27840c181fe030400793ac83273f9c1a893f8832305fc8ce41878196434a073c70309ae0eec07341499dde061c76d4025829244b480a8fb70bd600920a4cfbd029240720c7d0fd222240447d98187876e1cc20c2c3f71ec906061d883a7061d04a607d8129205d03ee7e68f871db23e9c22984b901f505fe7ea8485229905ee2a883b71f9d05e60a981a082df15440a98cef02de03840d0875b0a5905be261815319de2a3407090ec82c73f647e08fa708aa0f0c2198cd482c3007c75388cd1c250566a598e1282af00e41fe8d1d26d104be89480271a2e04bca4c9257107610c4893912f0a6e145a0a8c3ef10a217ea0a7c08d029b000c793413f811a3c9a09cd127220212d422483c3085e443c7cc90ae825f04b4880408381064402095c40b082e2022080d2551cf6154c1db8fcf03423f0409e814f0202408200ec5eb003904760788e988233023c7b3410dab6642fa023c23f0bde04641e291452b1a04340239168823306a49c58cd504ce523c8b6410d84ce4f140fb40ed80ba00e407684b508920f1467683c5021a42f47728cd522c504361f78d810595042e25a83c3089217bca1b821b0ada0fc47a540d784ce035a084c0fb21a103e622b80f881f715d407cc435078650da07bc203038903be0438f151eaa15d4077933723ca0fbc0fe8f79048a069c09581bd1dd903c60438f5281d317bc10d40e58a7e390206dd3bf06c5035e2f7941881a3021c7aa40cf8492092c72a40c181fe06da05cc08f1e1902dea4d8e748163526c75440a9a176028e1358078814311542f8826b0145011602291410be209ac6f287d0808b117c02287270141028e9ae92a4814317c42f6408387e2443a03ec73b122a0562029c1331cee48b402940798be201e46f0407b812a01d2030d0d52176434c29c806080f31f6c318407387ee01ca033c459028a2484ab6807880c3435478a90d3200e07e47d3405f8b5a09f40508e7a80b33a8c0438f5c80af03fc27a40138c8a004a029c433016d014600280b8809708ec29d40478486020a01bc0f1206d00ce26593f6804b0f0c07c40158d663fea009c601006e004c1128014802f015c16b937c802b00941308649002600dc00a8017191e355404a8d96802f0ffc80440158c920164009d4790026005407b805f0c92017406280132556005601880130e42192400a845d007e04540128013087e06b42fb81851a0e160c8da810d01890056012845d007e045400980170bee011c3d98015087e097c0c283a70a0614040198199036e014c25e80e92b39011e012801308ba00fc08a84c7098a54ac2fb81848087199475240178c92117401f8115004a004c21f81ad0bee097c0c287210c8e160c8da87b308ba32a401f836506d2140c39c82e103a649ac51d83ed226218e400b804312e20a5c4ba404385420a6c4cd4017934e25f414a89d08027009400b845d007e010c009821d29360422009c04305ea0c1400b8013007e) (ReplayFast.packedGroup 6 0x160412f8721121e4b640284053803a008402180030026011c0684049807e54fc1f58301270d011e21f87170aa600c412f92ab2a5220241b293bf098e131498587790d8654aa021c09501e10086010801d0062010c0ab804a8087011c010801d24aa010c024805329c24954021805300aa01bc1fe82c900f2380c2f8826b08e637842848e010fa6164432888852a7e3814952845b1bf901e60219255011e014a037d4e10856023c0c68dfe80ab004ca3c94e1011e37fc0a38e0080a739546fb81a90476032c75080131d4611649a185090faa16443e092191d3e0ff4328953f08b60152021c03f0062010a024c095004200fc00e803101e2010e001815708be22d4009843f01a2208c2a9871707da047c2804021803a49540218e7d012a007492a804320a64f8c010914122a2113c02480130ca2455c8ac872701510126010801d24aa010c82981bf1f824f8c8a8823d0832012432f84650c764cb442f90208087008400e925500a6010c9f180030026194441880550856007c02eceb11d5e17c41358ea900b34a9495384c080ab395474e8ea301463a92021c0530042007492a804300aa004c32892ab0592023c0928def1c06028c6fe405584ca01541f8808f224248a46f740559bea394c0658e928087014c010801d24aa37dc72a8e8904d2032c2298ea100261944751804300f21c9c9558e9c80a7008402980950006004c32890d127c620c48d2919f04d601e439391a680a7008400e9255012a048c02980130ca24aac02c8043106201bc04380790e4e3d5a029d4cf004e10dc0578575053a0712010c01d24aa0084829804b81a21c6c1db8fff0aa600c49f18fcf034a518c082957315324f8406d877880430074068925500ba014c0108df71caa3a2474f80cb08a6012c02a405d8e360edc7ff812b0aa600e400181671822069467d8a99098e179202acea100263a8a029c095004e10dc0648013299e014c2f480f70185012600e925513c20d1c20c93e302024542023c01d24aa414a022c05b1a9a29ea01bc401083500860de801d806e0124010810d006e526c00e804527c601240109167089200dc98f90250976085c023813a804300dcad980372936012401b8045263e4f8c01c805d003a00c48b080210cba197c0df955d1b02524403583b70efe08e42058c11265a01440b2813d032e02942ef86830e7a1de437f805500f6040c43c91fd274e408a03dd58d085a4f8c8a580ed22e10156ac6842d27c63efc0768fc680434f8c01c805d00623b94232807f278e523c0aa86391b02168c7e983ff07da204425580210d0e06c2024c037109a011601b949b006e56cc01b8045007e017402483fd00f5012602a80491e22007401b91611e7a080c03e8ed70052511a02ac037008a00fc02e805507fa15a403dd03d2aba08642e880fd2a7e0fac22d943f10221a1c087405580aa56cc01b4055806e00740248185042e01f40639593014201ec02a40c79eee2aac78e40a1a9fe06142f795c124f63b4a022c01d034600dca4d801d006e0114047814b1e9256cc78c85ef0499011601b95b3008a00dc00e804921ea02847898e5d1e99028603582391ece10ac0ad80a10c96067a050ce5d1e3d0126047801c808b00740248127009200dc00e8045002609840478f351e7a3c447a084470095011601b95b3003a012401b804511664584216808f1e7a53fc788802901ed012601b949b006e011400e804923260154047807b8056052c3178f6e80ab023c76e4049806e526c0688037003a197402295b30bf610ac024872f011e0522024c589092217ec1ff8049090a350461c4049811e10ac76f810b1dc5011607f83ff00aa4e7c02d803d2b66083201bc037008a39f201bc01d020e00dc001801327c6017c00e8031008a071c024815702a24a54030c03908be30449e2935326c9012601b93e30006004c00e8045038e017c02481bf0ca201840b08ec11c2e06ec74740619d2a3afc11b8e1c809300dc9f180030026007402281c700be19fc1ff931d2529011604a801c806f01ec00ec045003a4c7c01b95b3293601ac4f091550efe524411c914f20423f0485d81a90816099ca15932d0fae04f43164037a63e1dfc07f949b26ca06fc20589e12922034432e932d1af60a0c024803712d24f9c0668363249e236a00ec0452936011400e914f1e6e455421c8061014212440bf95b300d642ec11c85ef035209a49ce923510f24e5c30691590c96455c145845913ae2bac270938a814345546bd803101fe5574035802f007e00f401d82392282114cad98181217637142f781a904d204f43ca4061803a453c8aa8439008a454cad990bb00fa080c2b78fc100520712024c76b2aa50076022801d235a3d54ad98186803b012400e873f0cbe0114ad9806b0efe102c20784110cee02848d18491032251e4018870300c20d6c1d3834d07622c5c9be81292aba065408d40618e0612440c8823928f21cfc01880c70bc2178c165804f02522bfc0308b150e6a1d2458c40c7818e033c0948d48819f054c4e2855701c20d54299863d019d031e2fc855517160a9c61140a18efe00c407f955d001e00f401d87e927ca031c0c0830f28c206940a0855480c30184819857501cd007602295b3003a3d7c8df80cb21b9007602480450c96038c0c8801d008a0124050803f07fa40f42e8939507d1)) (q (ReplayFast.packedGroup 6 0x205c1eb802b1c25014e128821d00ae0ecc0dc85350a7a54d40d08c9b1d62041423a8fff05da43ea026c0011d51011e2179356807b0174014403b852600740f1402980760a4c014403b9cfa524c880403980060082005c01d00160202000c0010072000c0108097029d00e600091010053025c00e9070804300743398011803a4182005c09722050006a49800b000a004422d8001113651e41fe82c92a7e16447578df91cae09d428240019cfa004422d803f022a003c01e83b30062001400081b92466424407e827b0cb215440bc8df91d5638ac709856d0041000673e958b0002004422d803f022a003c03c803d078600142178cfd008e207440a881b24ae14c4915883b09b63abc327817108da100c226803909d5004601e8e7d000200ec326822700a601e400f800500520f0c018842f009a195c0b8846d107220dc40b94c507a6387463d856b2a4600447034053801e2ac49bc404d803e0014014842f00f2195c0b88a17008f489ca628e0a8077007c1d98175052600c41ff804d00f2124460e8047043a06e41289205241a317c5c0803b03ae0b8c2c28053268219ec13d4053863606cc22086591876079439f8207251e0ba2023ccfd0b12011a026c0ff001e4e7c136404780f2014a01ec0011d4d00a622381ac801f00c40074001a4aa000200ac0970171000600080150052000c06240299c7602d404b8182802b5524000800b800a05a2000c01d0a9e00c4000803f08b604540058899076654d407e810523fe0684460827b0b4a16740fd84a50a4e06bc06a864280170074000803f08b60454018854f00160ff4a9f85a1039e0eac0ae81a080170074000803f08b604540b580310a9e002c10e9205212248cc1d9879304a2068432c84751ffe0054487400ba4aa002c7554001803a000432680011132153c261846125260074018882a80030074018854f27c6000410e802907661e4c12881a102ba0a4418590fb0bae005a014c029003a000410e80310a9e49549e68ca7007a479ca9a8793020a11d40d040298b6219642d8801d00020874018854f09861e4c095825107fe050c949801680030074149817509ae0002005c01d02d6153c2d883b32a6a05e40d0815d0cb23ffc38d92f515321792000c0810002002c014804d008e00743268eb4809b002c02381471cfd00a6040801d29263962005c01d24aa002c026864d085e43347408c8100a9002e2a79255003a16c42c4804d0ade0ecca9a864f07fe52e49218c43183e312c3a981471d0d0006040801d0002002ca498028808f524c00e4029803a39fc75a8e8d1cb2067432b8170801700740b59255009a00a403e8e1324aa4f8c121800b1cf2011c00f85988017090c00e82271a9a33bc92a93e3078a062c005407da4aa3aaa014c04d24aa384c1f7925527c6090c0148e790b32011a014c243003a0fbc2a7925527c60f141d98179001700a49a68d151be63a140058e26809b495472b400181024f8c00e842f00020134a49807d1cb101360b5801c800302049f1801d085e0004026949300fb39fc75c8dfb03823a32026d0bf21e205b4865807d1f5500062d8858901024f8c00e842f24aa153c03f94e5010e0ef4a5c8bc5013a292c32c82b905760abc014873f02de2e0c60f8c010142081455d8001101e027c3cc8099006a0132050ce7923ba011a04ece0f1c3a00b48ee40878b62007411c95350cb23ffc38d91fa80ff39447308def1ca6382c03ec02b29c64ecc0f4400f8766371407f815d261a003c93740479e9e022474a4037806a112c2c98037008d002e04f800a80f73a9c29b8ea880f3384c2428ea680ef0964390947b2a6a2a6456b4075802609644b640598be209d402c406f8bd64e4c31a406b828a03ca034c44d0892026a030c21f0856195c3c98eb104ce016202eceab028e395a02ac199244d014e2488c38809b00a42b780ac801706a412193430052002a012c0930049012e28183e3022a46d2023c1e907ea5112021c42d0a2d004612884cf009e00444e240398e06029a012cf0b00263c32010c4b908660f0c6ce8dcf00ee20b200ec01d220200e4a4d8039002600949f1801d00620084021903902ae012c0308046808700842158039004a4f8c038801d2b6e020c02181bf0ca244c40db846d10721e2440b8fb7005653142408d171cd60624390806900c9010e0108039002600949f1801d07fe4c740218047825e39aa021c0d10072004c0128047009500e601289e1007100960128039803a4402012c039293600e4021877f081600941fe903d0ba254fa012c0390efe103c205806b047256cc010842b24aa010c00e80310106014c896809d027244c432583b7051644a42a881792546129c0bd81a50342472c9b691ff0596063c026813d0b9e07ec0d380251e5212bc89c402588560092029c447297901460a2809f12421bc49f94043803a44041198042807300e400e8e6a808700e400e804324aa39aa021c0210072007473580432b6601ac11c807d1a2e44b421585e910320f4a021c01d025900e6010801d173d008688c801d803a49540108e7d012a4534010c021003a4954021805527c6000c0098053085600e46eb865107de017201cc01d00aa000c0098021207200e406893cd0426014420b8cfa80ab010c00e805324aa01d2029c01d24aa3a64021c01d0086000c009802100a6) (q (ReplayFast.packedGroup 6 0x19540138001087e002c1f783ff007e48cc0758275001a006c0d591ff075617c415f838f24d2010c7cf80070902292401b400d807e48cc21f8255006223940eb85830afe006409087210095002e12a8031240a005c8f382bf0e423e5a000c255007204cc000805b18be483405f4001807204cc055800109220954329803d00460fbc1ff8041278200fc01b881b24661e7c07580bd27ae3e7c2c1803300864f6430d8946800b004c0154003802a00140058003005d002e006949b00150036006801d012200a2009c0130099014e005949300a501360268053803a00340458028809b013401d802f00da013e0428028809b524c0054007828a07b498880070f550126120816327a9011e12c81890e4213241d99533009e51ec46086b700ea0bdc941400f8ae209d4007400180020642021c001205d00f60008da8807700048d140398002467201bc001233d00be000914c805b00047ea402b80024692014c001210d009e00091a6804b00048d04021800245ea00fc00121a100560008f52802300fc4db400d80024462005ce990003002c049800d0022001400e80008023002c04980150041002e00f80110016025c0028e6a800302041fe800100262142005c011001600f2008c0150021002e0058201000100560008653001b003400a8025000a024c00e80010026025483540258016003400080150c02009400e800b001a00040098172802b003400a8027012e001400e80010026526c7254027800a000400980b6802b003400580010026380c12d801d002a3cc2006c00d012a003404b800d0526004600e800129363902006c00d01260004a4d80111cd5007ea4d80008023000412d8005001a002c0fa400d801a0042007c241102500360058005001a003c7818001001600140c2801f043a373432a8f611db6549c7b5401f8002096c0058005030a457421583c3089637e409b8f612b4a205492b883b0a2e09042f884dd049d003e00580051e06000412d800b000a0614215800f04aa19546fc8f6b004e4aac3908f6301b21852007c00104b6002c002818522ba10ac09b95a524ae20ec28b853500ed00360028f3900170224005800104c2007c0468089001601c400082610462002c0008261001a003c720800104c2194cac5821d09ae19546e6817102b2010a006c00b00e20004130823100160004130800d001e3a9c01480010016098401585692b1610ac75880591d5100a6005800104c200a4720402b8caa0002007c00b0002098473e400d8016000413080710c02037c00980810462087412a865302ee0ffc9e68c5f241a016c006802f0a32075c08881b90caa099c30d86130c32003c955836508ce3ac41c480dd1d52005c264853d00ce31f2007ce8d02e200da005c08d0112002c007802b00e203d4000402b8016003c000825b1c81003e01d8001003a096c009800f1d0a398475f8ec5085600b403980391d99003e015842b0002007412d844d2b16003c01c8eb10e4e130441f85f104ea550201cc0010caa0072007c0b10001002e0008013001600fc22d800f07fa0fa401d8e412132000412d80390b221134284801080770004329801c801f002c000800f1c82096c023400f807e116c08a844d0002007412d802900be00acac5800f00f2395c01683d524ae20ec236865502e100ae000801d04b639f2014d2ab0001002e0008081003a194c005401f8002004c757400b8002007412d8013001610ac72b8e8b1d560704757400b8002007412d817700263a1473c80d31d010006000800b13c2046400f8093003e002c4f08001005202347974029803e002c4f0800129262c7200fc001003e0224158401f803e0004a498eac803f000400e9068801700040058e83012a00040058e83011204c2005c00100160a4c00e955080170004a499108800300040498001003e00a44f0800b1e0500a6036801c803f007c04a8000803f0004049800b003e416c0028efc803f002c059801c80170224000c029009a15a401d804d005215a402480010056026c00f8029009a088c0298003261243f400583ef078a03a2029c5ef1e423c8c79483c307e2086a026c02b003a00a4024804d012e0204ac68f02809b007c0248001005600740148069022e026c026814d085e3c84881958d096a43f41e280532216523c35580d680a7563487e83c5096a2184ac68082809b04d44f08f0e809300ac0468047811e004200fd255003d00e604790448057524c00fce7d13c208c473e89e11bf202347208001005239f4754801f005615a47538e8b046e0304709402b800200a403d8e7d13c206d475384b51cae15d41e1842f007251e4757824300dd007e0008ea91cfa00a40158569003e193475785eb00c100ae73e89e11bf200a40008e7d13c206d411383b3005603bc7e78535007100ae72b8c9b0062384c023802b1c5612ec0354047807214f44464039803e011c72b402b87fa4dcc07e8227008a012452f85a1039d00a601489e10056524c01c803d812e04fa01cc0290056524c01c402b8052278401882310052562c02689e1000206d4217805301ca11b441c881702fa00f410e802913c2538c01588810175014e6fe808d1c89013601e821d1b9a00a4ac589e1000206d42178eab0ada013403d80792881013602680292b1600f410e89e1000206d4217856d04a2015c029846d1072) (ReplayFast.packedGroup 3 0x6014c002802f00e2002c00385b100120fbc000800d0059001e0078275001600040168025000e007c008804e801f009401080350be209d41f987dc801b4d9c027400b80c601c4118400788b24f544958241086e36b442385bd2a990006027802f003a0014055807100da00c4000821d007600f400392ab00ee011c32a80370a6a010c4028051004d001e000821d0016007a000c001003e001c005c0490071001e000801f00da00ec21b800704824f543ec878f00ca01140894007886e0fbc0078cc4800300f4036803b0062116421b865304aa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36698 : (runProg 6 (evenMask 217) (s36698,get4 s36698 0) p36698).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [13] [4, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [14] [4, 32] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [4, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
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
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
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
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 42] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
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
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 49] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [39] [24, 58] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 46] [58] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [24] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6629 := (m.poolC false [43, 45] [24] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6641 := (m.poolC false [43, 53] [24] 0 0 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h21 h30 h44 h66 h68 h78 h85 h94 h98 h104 h108 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s36698 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3593,Z7308,(R u1 Z3 1)⟩,⟨Z1000,Z4452,Z1000,Z1000⟩,⟨(R u37 Z1876 37),Z5545,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨Z2753,Z6898,Z2753,Z2753⟩⟩,⟨⟨(R Z350 u72 72),Z3817,Z7457,(R Z350 u72 72)⟩,⟨Z1184,Z4662,Z1184,Z1184⟩,⟨Z2117,Z6044,Z2117,Z2117⟩,⟨(R u121 Z2939 121),(R Z6997 u98 98),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z603,Z4120,(R (R (R Z7645 u44 44) u98 98) u108 108),Z603⟩,⟨(R u91 Z1385 91),(R Z5141 u78 78),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2379 u78 78),(R Z6254 u98 98),(R Z2379 u78 78),(R Z2379 u78 78)⟩,⟨Z3160,(R Z7074 u104 104),Z3160,Z3160⟩⟩,⟨⟨(R u8 Z786 8),Z4272,(R Z7772 u104 104),(R u8 Z786 8)⟩,⟨(R u91 Z1580 91),Z5373,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2580,(R (R (R Z6544 u44 44) u98 98) u108 108),Z2580,Z2580⟩,⟨Z3337,Z7176,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3642,(R (R Z7354 u98 98) u104 104),(R (R u65 Z34 65) u66 66)⟩,⟨(R u68 Z1029 68),Z4506,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R u101 Z1901 101),Z5716,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u120 Z2794 120),Z6917,(R u120 Z2794 120),(R u120 Z2794 120)⟩⟩,⟨⟨(R u65 Z434 65),Z3859,Z7476,(R u65 Z434 65)⟩,⟨Z1212,Z4708,Z1212,Z1212⟩,⟨(R Z2194 u44 44),Z6082,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u57 Z2955 57),(R Z7013 u104 104),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z672,(R Z4154 u78 78),(R Z7664 u104 104),Z672⟩,⟨(R u27 Z1403 27),(R Z5175 u78 78),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2418,(R (R Z6324 u44 44) u108 108),Z2418,Z2418⟩,⟨(R u94 Z3204 94),(R Z7108 u98 98),(R u94 Z3204 94),(R u94 Z3204 94)⟩⟩,⟨⟨(R (R Z827 u72 72) u78 78),Z4320,(R (R (R Z7799 u44 44) u104 104) u108 108),(R (R Z827 u72 72) u78 78)⟩,⟨Z1631,Z5425,Z1631,Z1631⟩,⟨Z2630,Z6586,Z2630,Z2630⟩,⟨Z3432,Z7200,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3703,Z7383,(R u65 Z125 65)⟩,⟨(R u21 Z1101 21),Z4552,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u101 Z1940 101),Z5767,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2850,(R (R Z6939 u44 44) u108 108),Z2850,Z2850⟩⟩,⟨⟨Z488,Z3881,(R Z7526 u98 98),Z488⟩,⟨Z1254,(R Z5074 u78 78),Z1254,Z1254⟩,⟨Z2299,(R Z6132 u98 98),Z2299,Z2299⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7030,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z728,Z4196,(R (R Z7733 u98 98) u104 104),Z728⟩,⟨(R Z1470 u30 30),Z5220,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2449,Z6382,Z2449,Z2449⟩,⟨Z3265,(R Z7135 u98 98),Z3265,Z3265⟩⟩,⟨⟨Z904,Z4362,(R Z7817 u104 104),Z904⟩,⟨Z1659,Z5465,Z1659,Z1659⟩,⟨Z2662,(R (R Z6630 u44 44) u108 108),Z2662,Z2662⟩,⟨Z3491,(R (R Z7249 u98 98) u104 104),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3757,(R (R Z7427 u44 44) u108 108),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1140,Z4600,Z1140,Z1140⟩,⟨(R u101 Z1998 101),Z5809,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u120 (R Z2910 u104 104) 120),Z6957,(R u120 (R Z2910 u104 104) 120),(R u120 (R Z2910 u104 104) 120)⟩⟩,⟨⟨(R u91 Z554 91),Z4072,(R (R Z7547 u44 44) u108 108),(R u91 Z554 91)⟩,⟨(R u94 Z1350 94),(R Z5099 u78 78),(R u94 Z1350 94),(R u94 Z1350 94)⟩,⟨Z2339,Z6186,Z2339,Z2339⟩,⟨Z3105,Z7049,Z3105,Z3105⟩⟩,⟨⟨Z764,Z4232,(R (R (R Z7751 u44 44) u98 98) u108 108),Z764⟩,⟨(R u94 Z1548 94),Z5333,(R u94 Z1548 94),(R u94 Z1548 94)⟩,⟨(R u57 Z2493 57),Z6472,(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨(R u120 Z3299 120),(R (R Z7152 u44 44) u108 108),(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨Z936,Z4398,Z7843,Z936⟩,⟨Z1787,Z5488,Z1787,Z1787⟩,⟨(R u120 Z2691 120),Z6676,(R u120 Z2691 120),(R u120 Z2691 120)⟩,⟨Z3539,(R Z7271 u104 104),Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3614,(R (R Z7313 u44 44) u108 108),(R u1 Z15 1)⟩,⟨Z1011,Z4468,Z1011,Z1011⟩,⟨(R u37 (R Z1888 u5 5) 37),Z5557,(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩,⟨(R Z2775 u56 56),Z6902,(R Z2775 u56 56),(R Z2775 u56 56)⟩⟩,⟨⟨(R u8 Z357 8),Z3822,(R Z7462 u104 104),(R u8 Z357 8)⟩,⟨(R Z1196 u85 85),Z4670,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R Z2140 u44 44),Z6056,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u121 Z2943 121),(R Z7001 u104 104),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z618,(R Z4128 u78 78),(R Z7649 u98 98),Z618⟩,⟨(R u91 Z1390 91),(R Z5152 u78 78),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2385,(R Z6264 u104 104),Z2385,Z2385⟩,⟨(R Z3182 u30 30),Z7078,(R Z3182 u30 30),(R Z3182 u30 30)⟩⟩,⟨⟨(R u8 Z792 8),Z4286,(R (R Z7777 u44 44) u108 108),(R u8 Z792 8)⟩,⟨(R u91 Z1590 91),Z5381,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2590 u98 98),(R Z6554 u98 98),(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨Z3373,(R (R Z7181 u44 44) u108 108),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3656,(R Z7358 u98 98),(R u1 Z43 1)⟩,⟨(R u68 Z1035 68),Z4520,(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨Z1905,Z5732,Z1905,Z1905⟩,⟨Z2806,(R Z6924 u104 104),Z2806,Z2806⟩⟩,⟨⟨Z455,Z3863,(R Z7502 u98 98),Z455⟩,⟨(R Z1223 u56 56),Z4728,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R Z2217 u108 108),Z6090,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2975 121),(R (R Z7017 u44 44) u108 108),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z678,(R Z4164 u78 78),(R (R Z7668 u44 44) u108 108),Z678⟩,⟨(R u91 Z1423 91),(R Z5180 u78 78),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2429,Z6332,Z2429,Z2429⟩,⟨Z3233,Z7112,Z3233,Z3233⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4328,(R Z7803 u104 104),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u94 Z1636 94),Z5444,(R u94 Z1636 94),(R u94 Z1636 94)⟩,⟨Z2642,(R (R (R Z6604 u44 44) u104 104) u108 108),Z2642,Z2642⟩,⟨Z3441,(R (R Z7208 u44 44) u108 108),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3719,Z7402,(R u65 Z130 65)⟩,⟨Z1108,Z4566,Z1108,Z1108⟩,⟨(R u37 Z1960 37),Z5774,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u120 Z2889 120),Z6943,(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨(R Z509 u66 66),Z3886,(R Z7531 u104 104),(R Z509 u66 66)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5081 u78 78),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2311 101),(R Z6140 u104 104),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7034,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z747,Z4204,(R Z7737 u98 98),Z747⟩,⟨(R Z1499 u85 85),Z5296,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R Z2458 u44 44),Z6390,(R Z2458 u44 44),(R Z2458 u44 44)⟩,⟨Z3271,Z7139,Z3271,Z3271⟩⟩,⟨⟨Z911,Z4370,(R (R Z7822 u44 44) u108 108),Z911⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5470,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u120 Z2674 120),(R (R Z6640 u44 44) u108 108),(R u120 Z2674 120),(R u120 Z2674 120)⟩,⟨Z3509,(R Z7253 u98 98),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3776,Z7431,(R Z272 u5 5)⟩,⟨(R u21 Z1151 21),Z4616,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u8 Z2026 8),Z5838,(R u8 Z2026 8),(R u8 Z2026 8)⟩,⟨(R u57 Z2924 57),(R Z6974 u104 104),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z560,Z4084,(R (R Z7551 u44 44) u108 108),Z560⟩,⟨(R u27 Z1363 27),(R Z5105 u78 78),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2348,(R Z6202 u104 104),Z2348,Z2348⟩,⟨(R u57 Z3117 57),Z7056,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z771,Z4246,(R Z7755 u98 98),Z771⟩,⟨(R u94 (R Z1552 u78 78) 94),Z5339,(R u94 (R Z1552 u78 78) 94),(R u94 (R Z1552 u78 78) 94)⟩,⟨Z2537,Z6480,Z2537,Z2537⟩,⟨Z3303,(R (R Z7156 u44 44) u108 108),Z3303,Z3303⟩⟩,⟨⟨(R u91 Z964 91),Z4414,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1814,Z5493,Z1814,Z1814⟩,⟨Z2700,Z6884,Z2700,Z2700⟩,⟨Z3566,Z7279,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3619,Z7334,(R u65 Z26 65)⟩,⟨Z1016,Z4480,Z1016,Z1016⟩,⟨(R u101 Z1892 101),Z5611,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R Z2779 u56 56),(R Z6909 u104 104),(R Z2779 u56 56),(R Z2779 u56 56)⟩⟩,⟨⟨(R u8 Z367 8),Z3830,(R (R Z7468 u44 44) u108 108),(R u8 Z367 8)⟩,⟨(R Z1200 u85 85),Z4682,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R (R Z2165 u98 98) u108 108),(R Z6070 u104 104),(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨(R u57 Z2947 57),Z7005,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z637,(R Z4136 u78 78),Z7654,Z637⟩,⟨Z1394,(R Z5158 u78 78),Z1394,Z1394⟩,⟨Z2394,Z6296,Z2394,Z2394⟩,⟨(R u94 Z3193 94),(R Z7085 u98 98),(R u94 Z3193 94),(R u94 Z3193 94)⟩⟩,⟨⟨Z796,Z4296,(R (R Z7781 u44 44) u108 108),Z796⟩,⟨(R u91 Z1597 91),Z5400,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2594,(R Z6564 u98 98),Z2594,Z2594⟩,⟨Z3380,Z7188,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3666,(R Z7371 u104 104),(R u1 Z99 1)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z4530,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u37 Z1909 37),Z5750,(R u37 Z1909 37),(R u37 Z1909 37)⟩,⟨(R Z2830 u56 56),Z6929,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨Z472,Z3873,Z7506,Z472⟩,⟨Z1232,Z5006,Z1232,Z1232⟩,⟨Z2222,Z6100,Z2222,Z2222⟩,⟨(R u121 Z2979 121),(R (R Z7021 u44 44) u108 108),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z686,(R Z4178 u78 78),(R (R Z7672 u44 44) u108 108),Z686⟩,⟨(R u91 Z1427 91),(R Z5191 u78 78),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2433,Z6354,Z2433,Z2433⟩,⟨Z3247,Z7116,Z3247,Z3247⟩⟩,⟨⟨(R Z878 u85 85),Z4338,(R Z7807 u104 104),(R Z878 u85 85)⟩,⟨(R u94 Z1644 94),Z5452,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨Z2647,(R Z6614 u104 104),Z2647,Z2647⟩,⟨Z3447,(R Z7228 u98 98),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u68 Z187 68),Z3742,Z7406,(R u68 Z187 68)⟩,⟨(R u94 Z1132 94),Z4580,(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨(R u37 Z1970 37),Z5782,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u120 Z2896 120),(R Z6949 u98 98),(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨(R u27 Z518 27),(R Z4050 u78 78),(R (R (R Z7539 u44 44) u104 104) u108 108),(R u27 Z518 27)⟩,⟨Z1327,(R Z5086 u78 78),Z1327,Z1327⟩,⟨(R u101 Z2320 101),Z6154,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R Z3075 u44 44),Z7038,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z753,Z4212,(R (R Z7743 u98 98) u104 104),Z753⟩,⟨(R u94 Z1531 94),Z5318,(R u94 Z1531 94),(R u94 Z1531 94)⟩,⟨Z2471,(R Z6456 u98 98),Z2471,Z2471⟩,⟨Z3280,Z7144,Z3280,Z3280⟩⟩,⟨⟨Z922,Z4378,(R (R Z7827 u44 44) u108 108),Z922⟩,⟨Z1729,Z5474,Z1729,Z1729⟩,⟨(R u120 Z2680 120),(R (R Z6648 u44 44) u108 108),(R u120 Z2680 120),(R u120 Z2680 120)⟩,⟨Z3517,Z7259,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z300,Z3786,(R (R (R Z7446 u44 44) u98 98) u108 108),Z300⟩,⟨Z1158,Z4628,Z1158,Z1158⟩,⟨(R u57 Z2070 57),Z5852,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u121 Z2931 121),Z6978,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z588 u44 44),Z4098,Z7555,(R Z588 u44 44)⟩,⟨(R u27 Z1377 27),(R Z5112 u78 78),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2354,Z6220,Z2354,Z2354⟩,⟨(R u121 Z3136 121),Z7062,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z775,Z4254,(R Z7761 u98 98),Z775⟩,⟨(R u27 Z1559 27),Z5352,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2557,Z6488,Z2557,Z2557⟩,⟨(R u120 Z3307 120),Z7160,(R u120 Z3307 120),(R u120 Z3307 120)⟩⟩,⟨⟨(R u91 Z973 91),Z4428,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1819,Z5506,Z1819,Z1819⟩,⟨(R u37 (R u21 Z2716 21) 37),Z6889,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨Z3572,Z7289,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3635,Z7338,(R u65 Z30 65)⟩,⟨(R u68 Z1025 68),Z4492,(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨(R u101 Z1896 101),Z5678,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u120 Z2790 120),Z6913,(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨(R u8 (R Z374 u4 4) 8),Z3840,(R (R Z7472 u44 44) u108 108),(R u8 (R Z374 u4 4) 8)⟩,⟨(R u8 Z1204 8),Z4690,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R (R Z2169 u98 98) u108 108),(R (R Z6075 u44 44) u108 108),(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨(R u57 Z2951 57),(R (R (R Z7009 u44 44) u104 104) u108 108),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z666 u78 78),(R Z4146 u78 78),(R (R (R Z7660 u44 44) u104 104) u108 108),(R Z666 u78 78)⟩,⟨(R u27 Z1398 27),(R Z5164 u78 78),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2406,(R Z6312 u98 98),Z2406,Z2406⟩,⟨(R u94 Z3199 94),Z7089,(R u94 Z3199 94),(R u94 Z3199 94)⟩⟩,⟨⟨Z813,Z4312,Z7791,Z813⟩,⟨(R Z1627 u30 30),Z5417,(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨Z2616,(R (R Z6574 u44 44) u108 108),Z2616,Z2616⟩,⟨Z3395,(R (R Z7195 u44 44) u108 108),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3690,(R Z7375 u104 104),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1095,Z4544,Z1095,Z1095⟩,⟨(R u37 Z1913 37),Z5755,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨(R u120 Z2839 120),Z6934,(R u120 Z2839 120),(R u120 Z2839 120)⟩⟩,⟨⟨Z481,Z3877,(R Z7522 u98 98),Z481⟩,⟨(R u120 Z1240 120),(R Z5066 u78 78),(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨(R u37 Z2285 37),Z6116,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z2998,Z7025,Z2998,Z2998⟩⟩,⟨⟨(R Z695 u30 30),(R Z4188 u78 78),Z7676,(R Z695 u30 30)⟩,⟨Z1446,Z5213,Z1446,Z1446⟩,⟨Z2438,(R Z6370 u104 104),Z2438,Z2438⟩,⟨Z3260,(R (R (R Z7130 u44 44) u98 98) u108 108),Z3260,Z3260⟩⟩,⟨⟨Z894,Z4348,(R Z7813 u104 104),Z894⟩,⟨Z1649,Z5461,Z1649,Z1649⟩,⟨Z2655,(R Z6622 u104 104),Z2655,Z2655⟩,⟨Z3460,Z7232,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u68 (R Z191 u66 66) 68),Z3750,Z7410,(R u68 (R Z191 u66 66) 68)⟩,⟨(R u94 Z1136 94),Z4592,(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨(R u37 Z1974 37),Z5799,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u120 (R Z2906 u104 104) 120),Z6953,(R u120 (R Z2906 u104 104) 120),(R u120 (R Z2906 u104 104) 120)⟩⟩,⟨⟨(R u91 Z544 91),Z4060,(R Z7543 u104 104),(R u91 Z544 91)⟩,⟨(R Z1332 u30 30),(R Z5092 u78 78),(R Z1332 u30 30),(R Z1332 u30 30)⟩,⟨Z2330,Z6168,Z2330,Z2330⟩,⟨Z3100,(R Z7045 u104 104),Z3100,Z3100⟩⟩,⟨⟨Z758,Z4224,(R (R Z7747 u98 98) u104 104),Z758⟩,⟨(R u94 Z1539 94),Z5325,(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨(R Z2485 u104 104),(R Z6464 u104 104),(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨Z3293,(R Z7148 u104 104),Z3293,Z3293⟩⟩,⟨⟨(R Z932 u66 66),Z4388,Z7835,(R Z932 u66 66)⟩,⟨Z1737,Z5480,Z1737,Z1737⟩,⟨(R u120 Z2686 120),Z6658,(R u120 Z2686 120),(R u120 Z2686 120)⟩,⟨Z3524,(R Z7267 u104 104),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R Z326 u5 5),Z3810,(R Z7450 u98 98),(R Z326 u5 5)⟩,⟨Z1180,Z4648,Z1180,Z1180⟩,⟨(R u121 Z2102 121),Z6034,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2935 121),(R Z6992 u98 98),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z592,Z4112,Z7560,Z592⟩,⟨(R u91 Z1381 91),(R Z5135 u78 78),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2369,Z6236,Z2369,Z2369⟩,⟨(R u121 Z3144 121),Z7068,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u8 Z779 8),Z4264,(R Z7765 u98 98),(R u8 Z779 8)⟩,⟨(R u27 Z1566 27),Z5362,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2562,(R (R Z6538 u98 98) u104 104),Z2562,Z2562⟩,⟨Z3313,Z7168,Z3313,Z3313⟩⟩,⟨⟨(R u91 Z982 91),Z4442,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R (R Z1842 u4 4) u44 44),Z5526,(R (R Z1842 u4 4) u44 44),(R (R Z1842 u4 4) u44 44)⟩,⟨(R u101 Z2732 101),(R (R Z6894 u44 44) u108 108),(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3578,Z7301,Z3578,Z3578⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3595,(R Z7310 u98 98),(R u1 Z6 1)⟩,⟨Z1002,Z4460,Z1002,Z1002⟩,⟨(R u37 Z1879 37),Z5550,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2758,Z6899,Z2758,Z2758⟩⟩,⟨⟨Z352,Z3818,Z7458,Z352⟩,⟨Z1193,Z4664,Z1193,Z1193⟩,⟨Z2126,Z6046,Z2126,Z2126⟩,⟨(R u121 Z2940 121),(R Z6998 u98 98),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z605 68),(R Z4122 u78 78),(R Z7646 u98 98),(R u68 Z605 68)⟩,⟨(R u91 Z1387 91),(R Z5148 u78 78),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2380 u78 78),(R Z6256 u98 98),(R Z2380 u78 78),(R Z2380 u78 78)⟩,⟨Z3172,(R (R Z7075 u44 44) u108 108),Z3172,Z3172⟩⟩,⟨⟨(R u8 Z788 8),Z4276,(R Z7773 u104 104),(R u8 Z788 8)⟩,⟨(R u91 Z1584 91),Z5376,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2585,(R Z6546 u98 98),Z2585,Z2585⟩,⟨Z3339,(R Z7178 u98 98),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3644,(R (R (R Z7355 u44 44) u98 98) u108 108),(R u1 Z40 1)⟩,⟨(R u68 Z1031 68),Z4508,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨(R u101 Z1902 101),Z5718,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2796,Z6918,Z2796,Z2796⟩⟩,⟨⟨(R u65 Z437 65),Z3860,Z7477,(R u65 Z437 65)⟩,⟨(R u8 Z1213 8),Z4722,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R Z2195 u44 44),Z6084,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u57 Z2956 57),(R Z7014 u104 104),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z673,(R Z4156 u78 78),(R Z7665 u104 104),Z673⟩,⟨(R u27 Z1404 27),(R Z5176 u78 78),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2420,Z6325,Z2420,Z2420⟩,⟨Z3205,Z7109,Z3205,Z3205⟩⟩,⟨⟨(R Z828 u72 72),Z4322,(R (R (R Z7800 u44 44) u104 104) u108 108),(R Z828 u72 72)⟩,⟨(R Z1632 u30 30),Z5428,(R Z1632 u30 30),(R Z1632 u30 30)⟩,⟨Z2632,Z6588,Z2632,Z2632⟩,⟨Z3433,Z7203,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3708,Z7388,(R u65 Z126 65)⟩,⟨(R u21 Z1102 21),Z4556,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u101 Z1941 101),Z5768,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2858,Z6940,Z2858,Z2858⟩⟩,⟨⟨Z501,Z3882,(R Z7527 u98 98),Z501⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5076 u78 78),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z2304 101),Z6134,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7031,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z733,Z4198,(R (R (R Z7734 u44 44) u98 98) u108 108),Z733⟩,⟨(R u94 Z1476 94),Z5221,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2450,Z6384,Z2450,Z2450⟩,⟨Z3267,(R Z7136 u98 98),Z3267,Z3267⟩⟩,⟨⟨Z906,Z4364,(R (R Z7818 u44 44) u108 108),Z906⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5466,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2663,(R (R Z6632 u44 44) u108 108),Z2663,Z2663⟩,⟨Z3495,(R (R (R Z7250 u44 44) u98 98) u108 108),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z247,Z3762,Z7428,Z247⟩,⟨(R u94 Z1141 94),Z4604,(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨(R u101 Z1999 101),Z5814,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u120 (R Z2911 u104 104) 120),Z6958,(R u120 (R Z2911 u104 104) 120),(R u120 (R Z2911 u104 104) 120)⟩⟩,⟨⟨(R u91 Z555 91),Z4076,(R (R Z7548 u44 44) u108 108),(R u91 Z555 91)⟩,⟨(R u94 Z1351 94),(R Z5100 u78 78),(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨Z2341,Z6188,Z2341,Z2341⟩,⟨(R u57 Z3106 57),Z7050,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z765,Z4236,(R (R (R Z7752 u44 44) u98 98) u108 108),Z765⟩,⟨(R u94 (R Z1549 u78 78) 94),Z5334,(R u94 (R Z1549 u78 78) 94),(R u94 (R Z1549 u78 78) 94)⟩,⟨(R u121 Z2516 121),Z6474,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3300,(R (R Z7153 u44 44) u108 108),Z3300,Z3300⟩⟩,⟨⟨(R u27 Z941 27),Z4400,Z7849,(R u27 Z941 27)⟩,⟨Z1788,Z5489,Z1788,Z1788⟩,⟨(R u120 Z2692 120),Z6680,(R u120 Z2692 120),(R u120 Z2692 120)⟩,⟨Z3545,(R (R Z7272 u44 44) u108 108),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3615,Z7314,(R (R u1 Z18 1) u5 5)⟩,⟨(R Z1013 u4 4),Z4470,(R Z1013 u4 4),(R Z1013 u4 4)⟩,⟨(R u101 Z1889 101),Z5570,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R Z2776 u56 56),Z6903,(R Z2776 u56 56),(R Z2776 u56 56)⟩⟩,⟨⟨(R u8 Z361 8),Z3823,(R Z7464 u104 104),(R u8 Z361 8)⟩,⟨(R Z1197 u85 85),Z4672,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R Z2141 u44 44),(R Z6062 u98 98),(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u121 Z2944 121),(R (R Z7002 u44 44) u108 108),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z621,(R Z4130 u78 78),(R Z7650 u98 98),Z621⟩,⟨(R u91 Z1391 91),(R Z5154 u78 78),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2388,Z6276,Z2388,Z2388⟩,⟨(R Z3183 u30 30),Z7079,(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨Z793,Z4288,(R (R Z7778 u44 44) u108 108),Z793⟩,⟨(R u91 Z1591 91),Z5383,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2591 u98 98),(R Z6556 u98 98),(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨Z3375,Z7182,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3661,(R Z7362 u104 104),(R u1 Z44 1)⟩,⟨Z1037,Z4524,Z1037,Z1037⟩,⟨(R u37 Z1906 37),Z5735,(R u37 Z1906 37),(R u37 Z1906 37)⟩,⟨Z2824,(R (R Z6925 u44 44) u108 108),Z2824,Z2824⟩⟩,⟨⟨Z459,Z3864,Z7503,Z459⟩,⟨Z1228,Z4730,Z1228,Z1228⟩,⟨(R Z2219 u108 108),Z6092,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2976 121),(R (R Z7018 u44 44) u108 108),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z680,(R Z4166 u78 78),(R (R Z7669 u44 44) u108 108),Z680⟩,⟨(R u91 Z1424 91),(R Z5181 u78 78),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2430,Z6334,Z2430,Z2430⟩,⟨Z3234,Z7113,Z3234,Z3234⟩⟩,⟨⟨(R u65 Z859 65),Z4332,(R Z7804 u104 104),(R u65 Z859 65)⟩,⟨Z1640,Z5445,Z1640,Z1640⟩,⟨Z2644,(R Z6606 u104 104),Z2644,Z2644⟩,⟨Z3443,Z7209,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u68 Z175 68),Z3722,(R Z7403 u104 104),(R u68 Z175 68)⟩,⟨Z1111,Z4567,Z1111,Z1111⟩,⟨(R u37 Z1961 37),Z5776,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u120 Z2890 120),Z6944,(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨(R (R Z510 u66 66) u78 78),(R Z3903 u78 78),Z7533,(R (R Z510 u66 66) u78 78)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5082 u78 78),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z2313 101),(R (R Z6142 u44 44) u108 108),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3052,Z7035,Z3052,Z3052⟩⟩,⟨⟨Z749,Z4206,(R Z7739 u98 98),Z749⟩,⟨(R u94 Z1527 94),Z5313,(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨(R Z2461 u44 44),Z6394,(R Z2461 u44 44),(R Z2461 u44 44)⟩,⟨Z3274,Z7141,Z3274,Z3274⟩⟩,⟨⟨Z913,Z4372,(R (R Z7824 u44 44) u108 108),Z913⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5471,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2675,(R (R Z6641 u44 44) u108 108),Z2675,Z2675⟩,⟨Z3510,(R Z7254 u98 98),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u72 72) u78 78),Z3780,Z7432,(R (R (R Z294 u66 66) u72 72) u78 78)⟩,⟨(R u21 Z1152 21),Z4620,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u8 Z2029 8),Z5841,(R u8 Z2029 8),(R u8 Z2029 8)⟩,⟨(R u57 Z2928 57),(R (R Z6975 u44 44) u108 108),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z565,Z4088,Z7552,Z565⟩,⟨(R u27 Z1365 27),(R Z5106 u78 78),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2350,(R Z6204 u104 104),Z2350,Z2350⟩,⟨(R u57 Z3118 57),(R Z7058 u98 98),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z772,Z4248,(R Z7756 u98 98),Z772⟩,⟨Z1553,Z5340,Z1553,Z1553⟩,⟨Z2541,Z6482,Z2541,Z2541⟩,⟨(R u120 Z3304 120),(R (R Z7157 u44 44) u108 108),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨(R u91 Z967 91),Z4416,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1815,Z5496,Z1815,Z1815⟩,⟨(R u37 Z2703 37),Z6885,(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3568,Z7280,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3620,(R Z7335 u104 104),(R u65 Z27 65)⟩,⟨(R u68 Z1018 68),Z4486,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R u101 Z1893 101),Z5616,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u120 Z2780 120),(R (R Z6910 u44 44) u108 108),(R u120 Z2780 120),(R u120 Z2780 120)⟩⟩,⟨⟨(R u8 Z368 8),Z3833,(R (R Z7469 u44 44) u108 108),(R u8 Z368 8)⟩,⟨Z1201,Z4684,Z1201,Z1201⟩,⟨(R Z2166 u108 108),(R Z6072 u104 104),(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u57 Z2948 57),Z7006,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z639 u5 5),(R Z4140 u78 78),Z7655,(R Z639 u5 5)⟩,⟨(R u27 Z1395 27),(R Z5159 u78 78),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2401,Z6302,Z2401,Z2401⟩,⟨(R u94 Z3194 94),Z7086,(R u94 Z3194 94),(R u94 Z3194 94)⟩⟩,⟨⟨(R u8 Z797 8),Z4303,Z7783,(R u8 Z797 8)⟩,⟨(R u91 Z1598 91),Z5401,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2600,(R Z6566 u98 98),Z2600,Z2600⟩,⟨Z3382,Z7190,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3668,(R Z7372 u104 104),(R u1 Z100 1)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z4532,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u37 Z1910 37),Z5751,(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨(R u120 Z2834 120),Z6930,(R u120 Z2834 120),(R u120 Z2834 120)⟩⟩,⟨⟨Z475,Z3874,Z7507,Z475⟩,⟨(R u120 Z1234 120),Z5020,(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨Z2276,Z6102,Z2276,Z2276⟩,⟨(R u121 Z2980 121),Z7022,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z689,(R Z4180 u78 78),Z7673,Z689⟩,⟨(R u91 Z1428 91),Z5193,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2434,Z6356,Z2434,Z2434⟩,⟨Z3251,Z7117,Z3251,Z3251⟩⟩,⟨⟨Z883,Z4342,(R Z7808 u104 104),Z883⟩,⟨(R u94 Z1646 94),Z5453,(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨Z2649,(R Z6616 u104 104),Z2649,Z2649⟩,⟨Z3449,Z7229,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z188 u66 66) 68) u72 72),Z3746,Z7407,(R (R u68 (R Z188 u66 66) 68) u72 72)⟩,⟨Z1133,Z4584,Z1133,Z1133⟩,⟨(R u37 Z1971 37),Z5787,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u120 Z2898 120),Z6950,(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨(R u27 Z522 27),(R Z4052 u78 78),(R Z7540 u104 104),(R u27 Z522 27)⟩,⟨(R Z1329 u30 30),(R Z5088 u78 78),(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨(R u101 Z2322 101),Z6156,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R Z3076 u44 44),Z7039,(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨Z754,Z4214,(R (R Z7744 u98 98) u104 104),Z754⟩,⟨(R u94 Z1533 94),Z5319,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨Z2477,Z6458,Z2477,Z2477⟩,⟨Z3283,(R (R (R Z7145 u44 44) u104 104) u108 108),Z3283,Z3283⟩⟩,⟨⟨Z924,Z4380,(R (R Z7830 u44 44) u108 108),Z924⟩,⟨Z1733,Z5475,Z1733,Z1733⟩,⟨Z2682,(R (R Z6652 u44 44) u108 108),Z2682,Z2682⟩,⟨Z3519,Z7262,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u8 Z306 8),Z3789,(R Z7447 u98 98),(R u8 Z306 8)⟩,⟨(R u21 Z1160 21),Z4632,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2086,(R Z5923 u104 104),Z2086,Z2086⟩,⟨(R u121 Z2932 121),Z6979,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R Z589 u4 4) u44 44),Z4100,Z7557,(R (R Z589 u4 4) u44 44)⟩,⟨(R u91 Z1378 91),(R Z5113 u78 78),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2356,Z6222,Z2356,Z2356⟩,⟨(R u121 Z3137 121),Z7065,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z776,Z4256,(R Z7762 u98 98),Z776⟩,⟨(R u27 Z1560 27),Z5356,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2558,(R Z6534 u98 98),Z2558,Z2558⟩,⟨(R u120 Z3308 120),Z7162,(R u120 Z3308 120),(R u120 Z3308 120)⟩⟩,⟨⟨(R u91 Z977 91),Z4432,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1821,Z5507,Z1821,Z1821⟩,⟨(R u37 (R u21 Z2719 21) 37),(R Z6891 u98 98),(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨Z3574,Z7293,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3637,Z7339,(R u65 Z31 65)⟩,⟨Z1026,Z4496,Z1026,Z1026⟩,⟨(R u101 Z1897 101),Z5691,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u120 Z2791 120),Z6914,(R u120 Z2791 120),(R u120 Z2791 120)⟩⟩,⟨⟨(R u8 (R Z378 u4 4) 8),Z3841,(R (R Z7473 u44 44) u108 108),(R u8 (R Z378 u4 4) 8)⟩,⟨Z1206,Z4692,Z1206,Z1206⟩,⟨Z2170,(R (R Z6076 u44 44) u108 108),Z2170,Z2170⟩,⟨(R u57 Z2952 57),(R Z7010 u104 104),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z668 u78 78),(R Z4148 u78 78),(R Z7661 u104 104),(R Z668 u78 78)⟩,⟨(R u27 Z1399 27),(R Z5165 u78 78),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2411,Z6314,Z2411,Z2411⟩,⟨(R u94 Z3200 94),Z7091,(R u94 Z3200 94),(R u94 Z3200 94)⟩⟩,⟨⟨Z822,Z4314,Z7792,Z822⟩,⟨(R Z1628 u30 30),Z5419,(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨Z2618,(R (R Z6576 u44 44) u108 108),Z2618,Z2618⟩,⟨Z3412,Z7196,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3691,(R (R Z7377 u44 44) u108 108),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u21 Z1096 21),Z4546,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u37 Z1914 37),Z5756,(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨(R u120 Z2840 120),(R Z6936 u98 98),(R u120 Z2840 120),(R u120 Z2840 120)⟩⟩,⟨⟨Z483,Z3878,(R (R Z7523 u98 98) u104 104),Z483⟩,⟨(R u120 Z1242 120),(R Z5070 u78 78),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R u37 Z2291 37),Z6122,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7026,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R Z697 u30 30),Z4190,Z7678,(R Z697 u30 30)⟩,⟨Z1447,Z5214,Z1447,Z1447⟩,⟨Z2439,(R Z6372 u104 104),Z2439,Z2439⟩,⟨Z3262,(R Z7131 u98 98),Z3262,Z3262⟩⟩,⟨⟨Z896,Z4352,(R Z7814 u104 104),Z896⟩,⟨Z1651,Z5462,Z1651,Z1651⟩,⟨Z2656,(R Z6624 u104 104),Z2656,Z2656⟩,⟨Z3465,Z7234,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z193 u66 66) 68) u72 72),Z3752,(R Z7424 u98 98),(R (R u68 (R Z193 u66 66) 68) u72 72)⟩,⟨Z1137,Z4594,Z1137,Z1137⟩,⟨(R u101 Z1995 101),Z5800,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u120 Z2907 120),Z6954,(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨(R u91 Z546 91),Z4062,(R Z7544 u104 104),(R u91 Z546 91)⟩,⟨(R u94 Z1344 94),(R Z5093 u78 78),(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨Z2332,Z6176,Z2332,Z2332⟩,⟨(R Z3101 u108 108),(R (R Z7046 u44 44) u108 108),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z759,Z4226,(R (R (R Z7748 u44 44) u98 98) u108 108),Z759⟩,⟨(R u94 Z1541 94),Z5326,(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨(R (R Z2486 u104 104) u108 108),(R (R Z6466 u44 44) u108 108),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,⟨Z3294,(R Z7149 u104 104),Z3294,Z3294⟩⟩,⟨⟨(R Z933 u66 66),Z4392,Z7836,(R Z933 u66 66)⟩,⟨Z1765,Z5481,Z1765,Z1765⟩,⟨Z2687,Z6660,Z2687,Z2687⟩,⟨Z3525,(R Z7268 u104 104),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R Z347 u72 72),Z3811,(R Z7451 u98 98),(R Z347 u72 72)⟩,⟨Z1181,Z4650,Z1181,Z1181⟩,⟨(R u121 Z2106 121),Z6036,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2936 121),(R (R Z6993 u98 98) u104 104),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z593 68),Z4114,Z7562,(R u68 Z593 68)⟩,⟨(R u91 Z1382 91),(R Z5136 u78 78),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2376,Z6238,Z2376,Z2376⟩,⟨(R u121 Z3150 121),Z7070,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z780,Z4268,(R (R (R Z7769 u44 44) u104 104) u108 108),Z780⟩,⟨(R u27 Z1570 27),Z5366,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2563,(R (R Z6540 u98 98) u104 104),Z2563,Z2563⟩,⟨Z3317,Z7169,Z3317,Z3317⟩⟩,⟨⟨Z985,Z4444,Z985,Z985⟩,⟨(R (R Z1843 u4 4) u44 44),Z5529,(R (R Z1843 u4 4) u44 44),(R (R Z1843 u4 4) u44 44)⟩,⟨(R u101 Z2734 101),Z6895,(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3579,Z7303,Z3579,Z3579⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3596,Z7311,(R u1 Z10 1)⟩,⟨Z1004,Z4462,Z1004,Z1004⟩,⟨(R u37 Z1880 37),Z5552,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2771,Z6900,Z2771,Z2771⟩⟩,⟨⟨(R u8 Z355 8),Z3820,Z7459,(R u8 Z355 8)⟩,⟨Z1194,Z4666,Z1194,Z1194⟩,⟨Z2135,Z6048,Z2135,Z2135⟩,⟨(R u121 Z2941 121),(R Z6999 u98 98),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z608 68),(R Z4124 u78 78),(R Z7647 u98 98),(R u68 Z608 68)⟩,⟨(R u91 Z1388 91),(R Z5150 u78 78),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2381 u78 78),(R Z6262 u104 104),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨(R Z3180 u30 30),Z7076,(R Z3180 u30 30),(R Z3180 u30 30)⟩⟩,⟨⟨Z789,Z4280,(R Z7774 u104 104),Z789⟩,⟨(R u91 Z1585 91),Z5377,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2588 u98 98),(R Z6550 u98 98),(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3341,Z7179,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3645,(R Z7356 u98 98),(R u1 Z41 1)⟩,⟨(R u68 Z1032 68),Z4512,(R u68 Z1032 68),(R u68 Z1032 68)⟩,⟨(R u101 Z1903 101),Z5719,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2797,Z6920,Z2797,Z2797⟩⟩,⟨⟨(R u65 Z441 65),Z3861,Z7478,(R u65 Z441 65)⟩,⟨(R u8 Z1215 8),Z4724,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2207,Z6086,Z2207,Z2207⟩,⟨(R u121 Z2973 121),(R Z7015 u104 104),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z675,(R Z4160 u78 78),(R Z7666 u104 104),Z675⟩,⟨(R u91 Z1421 91),(R Z5177 u78 78),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2421,Z6328,Z2421,Z2421⟩,⟨Z3211,(R Z7110 u104 104),Z3211,Z3211⟩⟩,⟨⟨(R (R Z829 u72 72) u78 78),Z4324,(R (R (R Z7801 u44 44) u104 104) u108 108),(R (R Z829 u72 72) u78 78)⟩,⟨(R u94 Z1634 94),Z5429,(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨Z2639,Z6592,Z2639,Z2639⟩,⟨Z3434,(R Z7205 u98 98),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3713,Z7399,(R u65 Z127 65)⟩,⟨(R u21 Z1105 21),Z4560,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z1958,Z5772,Z1958,Z1958⟩,⟨(R u120 Z2886 120),Z6941,(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨(R (R Z506 u66 66) u78 78),Z3883,(R Z7528 u98 98),(R (R Z506 u66 66) u78 78)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5078 u78 78),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z2307 101),Z6136,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7032,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z739,Z4200,(R Z7735 u98 98),Z739⟩,⟨(R u94 Z1477 94),Z5276,(R u94 Z1477 94),(R u94 Z1477 94)⟩,⟨Z2451,Z6386,Z2451,Z2451⟩,⟨Z3268,(R Z7137 u104 104),Z3268,Z3268⟩⟩,⟨⟨Z908,Z4366,(R (R Z7820 u44 44) u108 108),Z908⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5467,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2667,(R (R Z6636 u44 44) u108 108),Z2667,Z2667⟩,⟨Z3496,(R Z7251 u98 98),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u8 Z261 8),Z3763,Z7429,(R u8 Z261 8)⟩,⟨(R Z1144 u85 85),Z4612,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u101 Z2000 101),Z5816,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u57 Z2915 57),(R Z6972 u98 98),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u91 Z557 91),Z4078,(R (R Z7549 u44 44) u108 108),(R u91 Z557 91)⟩,⟨(R u94 Z1352 94),(R Z5101 u78 78),(R u94 Z1352 94),(R u94 Z1352 94)⟩,⟨Z2342,(R Z6194 u98 98),Z2342,Z2342⟩,⟨(R u57 Z3110 57),Z7052,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z768,Z4242,(R (R (R Z7753 u44 44) u98 98) u108 108),Z768⟩,⟨(R u94 (R Z1550 u78 78) 94),Z5337,(R u94 (R Z1550 u78 78) 94),(R u94 (R Z1550 u78 78) 94)⟩,⟨(R u121 Z2523 121),Z6476,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨(R u120 Z3301 120),(R (R Z7154 u44 44) u108 108),(R u120 Z3301 120),(R u120 Z3301 120)⟩⟩,⟨⟨(R u27 Z945 27),Z4404,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1811,Z5491,Z1811,Z1811⟩,⟨Z2693,Z6694,Z2693,Z2693⟩,⟨Z3563,(R (R Z7275 u44 44) u108 108),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3616,Z7317,(R u65 Z24 65)⟩,⟨(R Z1014 u4 4),Z4472,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R u101 Z1890 101),Z5572,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R Z2777 u56 56),Z6905,(R Z2777 u56 56),(R Z2777 u56 56)⟩⟩,⟨⟨(R u8 Z362 8),Z3824,(R Z7465 u104 104),(R u8 Z362 8)⟩,⟨(R Z1198 u85 85),Z4674,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2162,(R Z6064 u98 98),Z2162,Z2162⟩,⟨(R u121 Z2945 121),Z7003,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z628,(R Z4132 u78 78),(R Z7652 u104 104),Z628⟩,⟨(R u91 Z1392 91),(R Z5155 u78 78),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2389,Z6278,Z2389,Z2389⟩,⟨(R Z3184 u30 30),Z7080,(R Z3184 u30 30),(R Z3184 u30 30)⟩⟩,⟨⟨(R u8 Z794 8),Z4290,(R (R Z7779 u44 44) u108 108),(R u8 Z794 8)⟩,⟨(R u91 Z1592 91),Z5384,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2592 u98 98),(R Z6558 u98 98),(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3376,Z7184,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3663,(R (R Z7363 u44 44) u108 108),(R u1 Z45 1)⟩,⟨(R u21 Z1044 21),Z4526,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u37 Z1907 37),Z5736,(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨(R Z2827 u56 56),Z6926,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z465,Z3866,(R Z7504 u104 104),Z465⟩,⟨Z1229,Z4732,Z1229,Z1229⟩,⟨(R Z2220 u108 108),Z6094,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2977 121),(R (R Z7019 u44 44) u108 108),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z682,(R Z4168 u78 78),(R (R Z7670 u44 44) u108 108),Z682⟩,⟨(R u91 Z1425 91),(R Z5184 u78 78),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2431,Z6336,Z2431,Z2431⟩,⟨Z3237,Z7114,Z3237,Z3237⟩⟩,⟨⟨(R u65 Z866 65),Z4334,(R Z7805 u104 104),(R u65 Z866 65)⟩,⟨Z1642,Z5448,Z1642,Z1642⟩,⟨Z2645,(R Z6610 u104 104),Z2645,Z2645⟩,⟨Z3445,Z7210,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u68 Z176 68),Z3739,(R (R Z7404 u44 44) u108 108),(R u68 Z176 68)⟩,⟨Z1114,Z4568,Z1114,Z1114⟩,⟨(R u37 Z1962 37),Z5778,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u120 Z2892 120),Z6945,(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R (R Z511 u66 66) u78 78),Z3907,Z7535,(R (R Z511 u66 66) u78 78)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5083 u78 78),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2316 101),Z6146,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R Z3073 u44 44),Z7036,(R Z3073 u44 44),(R Z3073 u44 44)⟩⟩,⟨⟨Z751,Z4208,(R (R (R (R Z7741 u44 44) u98 98) u104 104) u108 108),Z751⟩,⟨(R u94 Z1528 94),Z5315,(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨Z2464,Z6396,Z2464,Z2464⟩,⟨Z3276,Z7142,Z3276,Z3276⟩⟩,⟨⟨Z918,Z4374,(R (R Z7825 u44 44) u108 108),Z918⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5472,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u120 Z2678 120),(R (R Z6642 u44 44) u108 108),(R u120 Z2678 120),(R u120 Z2678 120)⟩,⟨Z3512,(R Z7257 u104 104),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u72 72) u78 78),Z3783,(R Z7444 u98 98),(R (R (R Z295 u66 66) u72 72) u78 78)⟩,⟨Z1154,Z4624,Z1154,Z1154⟩,⟨(R Z2032 u56 56),Z5850,(R Z2032 u56 56),(R Z2032 u56 56)⟩,⟨(R u57 Z2929 57),Z6976,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z586 u4 4),Z4094,Z7553,(R Z586 u4 4)⟩,⟨(R u27 Z1372 27),(R Z5108 u78 78),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2351,Z6216,Z2351,Z2351⟩,⟨(R u57 Z3124 57),(R Z7060 u104 104),(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨Z773,Z4250,(R Z7757 u98 98),Z773⟩,⟨(R u27 Z1554 27),Z5341,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2553,Z6484,Z2553,Z2553⟩,⟨(R u120 Z3305 120),Z7158,(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨(R u91 Z970 91),Z4420,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1817,Z5497,Z1817,Z1817⟩,⟨(R u37 Z2708 37),Z6886,(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3569,Z7282,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3632,(R (R Z7336 u44 44) u108 108),(R u65 Z28 65)⟩,⟨Z1019,Z4488,Z1019,Z1019⟩,⟨(R u101 Z1894 101),Z5671,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u120 Z2781 120),Z6911,(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨(R u8 Z369 8),Z3835,(R (R Z7470 u44 44) u108 108),(R u8 Z369 8)⟩,⟨Z1202,Z4686,Z1202,Z1202⟩,⟨(R (R Z2167 u98 98) u108 108),(R (R Z6073 u44 44) u108 108),(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨(R u57 Z2949 57),Z7007,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z640 u5 5),(R Z4142 u78 78),Z7656,(R Z640 u5 5)⟩,⟨(R u27 Z1396 27),(R Z5162 u78 78),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2402,Z6304,Z2402,Z2402⟩,⟨(R u94 Z3197 94),(R Z7087 u104 104),(R u94 Z3197 94),(R u94 Z3197 94)⟩⟩,⟨⟨Z809,Z4304,Z7787,Z809⟩,⟨Z1606,Z5415,Z1606,Z1606⟩,⟨Z2606,(R Z6570 u104 104),Z2606,Z2606⟩,⟨Z3384,(R Z7192 u98 98),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3670,(R Z7373 u104 104),(R u1 Z101 1)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z4536,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u37 Z1911 37),Z5752,(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨(R u120 Z2836 120),Z6931,(R u120 Z2836 120),(R u120 Z2836 120)⟩⟩,⟨⟨Z478,Z3875,Z7509,Z478⟩,⟨(R u120 Z1236 120),(R Z5058 u78 78),(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R u37 Z2278 37),Z6110,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2981 121),Z7023,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z692 u30 30),(R Z4182 u78 78),Z7674,(R Z692 u30 30)⟩,⟨(R u91 Z1429 91),Z5194,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2435,(R Z6362 u98 98),Z2435,Z2435⟩,⟨Z3257,(R Z7128 u98 98),Z3257,Z3257⟩⟩,⟨⟨Z885,Z4344,(R Z7810 u104 104),Z885⟩,⟨(R u94 Z1647 94),Z5454,(R u94 Z1647 94),(R u94 Z1647 94)⟩,⟨Z2650,(R Z6618 u104 104),Z2650,Z2650⟩,⟨Z3452,(R Z7230 u104 104),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u66 66) 68) u72 72),Z3747,Z7408,(R (R u68 (R Z189 u66 66) 68) u72 72)⟩,⟨Z1134,Z4587,Z1134,Z1134⟩,⟨(R u37 Z1972 37),Z5788,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u120 Z2900 120),(R Z6951 u104 104),(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨(R u27 Z531 27),Z4054,(R Z7541 u104 104),(R u27 Z531 27)⟩,⟨(R Z1330 u30 30),(R Z5090 u78 78),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨Z2325,Z6158,Z2325,Z2325⟩,⟨(R Z3077 u44 44),Z7041,(R Z3077 u44 44),(R Z3077 u44 44)⟩⟩,⟨⟨Z755,Z4216,(R (R Z7745 u98 98) u104 104),Z755⟩,⟨(R u94 Z1535 94),Z5320,(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨(R (R Z2482 u104 104) u108 108),Z6460,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3291,(R Z7146 u104 104),Z3291,Z3291⟩⟩,⟨⟨Z927,Z4384,(R (R Z7831 u44 44) u108 108),Z927⟩,⟨Z1734,Z5478,Z1734,Z1734⟩,⟨(R u120 Z2684 120),Z6654,(R u120 Z2684 120),(R u120 Z2684 120)⟩,⟨Z3521,(R (R (R Z7265 u44 44) u104 104) u108 108),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u8 Z308 8),Z3792,(R Z7448 u98 98),(R u8 Z308 8)⟩,⟨(R u21 Z1164 21),Z4640,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u121 Z2093 121),Z6030,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2933 121),Z6980,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R Z590 u4 4) u44 44),Z4104,Z7558,(R (R Z590 u4 4) u44 44)⟩,⟨(R u91 Z1379 91),(R Z5114 u78 78),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2366,Z6224,Z2366,Z2366⟩,⟨(R u121 Z3138 121),Z7066,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z777,Z4258,(R Z7763 u98 98),Z777⟩,⟨(R u27 Z1564 27),Z5360,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2560,(R Z6536 u98 98),Z2560,Z2560⟩,⟨Z3309,Z7163,Z3309,Z3309⟩⟩,⟨⟨(R u91 Z979 91),Z4436,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1824,Z5508,Z1824,Z1824⟩,⟨(R u37 (R u21 Z2720 21) 37),Z6892,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨Z3575,Z7295,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3639,Z7341,(R u65 Z32 65)⟩,⟨(R u68 Z1027 68),Z4502,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R u101 Z1898 101),Z5708,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u120 Z2792 120),Z6915,(R u120 Z2792 120),(R u120 Z2792 120)⟩⟩,⟨⟨Z406,Z3854,Z7474,Z406⟩,⟨(R u8 Z1207 8),Z4700,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z2181,Z6078,Z2181,Z2181⟩,⟨(R u57 Z2953 57),(R Z7011 u104 104),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z669 u78 78),(R Z4150 u78 78),(R Z7662 u104 104),(R Z669 u78 78)⟩,⟨(R u27 Z1400 27),(R Z5171 u78 78),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2414,Z6316,Z2414,Z2414⟩,⟨(R u94 Z3202 94),Z7092,(R u94 Z3202 94),(R u94 Z3202 94)⟩⟩,⟨⟨(R (R Z824 u72 72) u78 78),Z4316,(R (R (R Z7797 u44 44) u104 104) u108 108),(R (R Z824 u72 72) u78 78)⟩,⟨(R Z1629 u30 30),Z5421,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨Z2626,Z6582,Z2626,Z2626⟩,⟨Z3413,Z7198,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3692,(R (R Z7378 u44 44) u108 108),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u21 Z1098 21),Z4548,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u37 Z1915 37),Z5759,(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨(R u120 Z2841 120),Z6937,(R u120 Z2841 120),(R u120 Z2841 120)⟩⟩,⟨⟨Z484,Z3879,(R (R (R Z7524 u44 44) u98 98) u108 108),Z484⟩,⟨(R u120 Z1245 120),(R Z5072 u78 78),(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨(R u37 Z2294 37),Z6124,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7027,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z724,Z4192,Z7682,Z724⟩,⟨(R u21 Z1461 21),Z5215,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2443,(R (R Z6376 u44 44) u108 108),Z2443,Z2443⟩,⟨Z3263,(R Z7133 u98 98),Z3263,Z3263⟩⟩,⟨⟨Z898,Z4358,(R Z7815 u104 104),Z898⟩,⟨Z1652,Z5463,Z1652,Z1652⟩,⟨Z2657,(R Z6626 u104 104),Z2657,Z2657⟩,⟨Z3488,Z7236,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3754,Z7425,(R u101 (R u65 Z227 65) 101)⟩,⟨(R u94 Z1138 94),Z4596,(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨(R u101 Z1996 101),Z5801,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u120 (R Z2908 u104 104) 120),Z6955,(R u120 (R Z2908 u104 104) 120),(R u120 (R Z2908 u104 104) 120)⟩⟩,⟨⟨(R u91 Z548 91),Z4064,(R Z7545 u104 104),(R u91 Z548 91)⟩,⟨(R u94 Z1345 94),(R Z5095 u78 78),(R u94 Z1345 94),(R u94 Z1345 94)⟩,⟨Z2333,Z6178,Z2333,Z2333⟩,⟨(R Z3102 u108 108),Z7047,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z760,Z4228,(R (R (R Z7749 u44 44) u98 98) u108 108),Z760⟩,⟨(R u94 Z1544 94),Z5328,(R u94 Z1544 94),(R u94 Z1544 94)⟩,⟨(R (R Z2487 u104 104) u108 108),(R (R Z6468 u44 44) u108 108),(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,⟨(R u120 Z3295 120),(R Z7150 u104 104),(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩,⟨⟨(R Z934 u66 66),Z4394,Z7837,(R Z934 u66 66)⟩,⟨Z1773,Z5485,Z1773,Z1773⟩,⟨Z2688,Z6664,Z2688,Z2688⟩,⟨Z3531,(R Z7269 u104 104),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R Z348 u72 72),Z3813,(R Z7453 u104 104),(R Z348 u72 72)⟩,⟨Z1182,Z4652,Z1182,Z1182⟩,⟨(R u121 Z2109 121),Z6040,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2937 121),(R (R (R Z6994 u44 44) u98 98) u108 108),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z596 68),Z4116,(R Z7643 u98 98),(R u68 Z596 68)⟩,⟨(R u91 Z1383 91),(R Z5137 u78 78),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2377 u78 78),Z6240,(R Z2377 u78 78),(R Z2377 u78 78)⟩,⟨Z3155,(R Z7072 u98 98),Z3155,Z3155⟩⟩,⟨⟨Z783,Z4270,(R Z7770 u104 104),Z783⟩,⟨(R u27 Z1571 27),Z5370,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2565,(R (R (R Z6541 u44 44) u98 98) u108 108),Z2565,Z2565⟩,⟨Z3325,Z7172,Z3325,Z3325⟩⟩,⟨⟨Z989,Z4446,Z989,Z989⟩,⟨(R u68 Z1854 68),Z5535,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u101 Z2740 101),Z6896,(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3589,Z7304,Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3613,(R Z7312 u104 104),(R u1 Z11 1)⟩,⟨(R Z1010 u4 4),Z4464,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨(R u37 Z1885 37),Z5553,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R Z2774 u56 56),Z6901,(R Z2774 u56 56),(R Z2774 u56 56)⟩⟩,⟨⟨(R u8 Z356 8),Z3821,(R (R (R Z7461 u44 44) u104 104) u108 108),(R u8 Z356 8)⟩,⟨(R Z1195 u85 85),Z4668,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2137,Z6054,Z2137,Z2137⟩,⟨(R u121 Z2942 121),(R Z7000 u98 98),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z614 u108 108),(R Z4126 u78 78),(R Z7648 u98 98),(R Z614 u108 108)⟩,⟨(R u91 Z1389 91),(R Z5151 u78 78),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2382,(R Z6263 u104 104),Z2382,Z2382⟩,⟨(R Z3181 u30 30),Z7077,(R Z3181 u30 30),(R Z3181 u30 30)⟩⟩,⟨⟨(R u8 Z791 8),Z4284,(R (R Z7776 u44 44) u108 108),(R u8 Z791 8)⟩,⟨(R u91 Z1586 91),Z5379,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2589,(R Z6552 u98 98),Z2589,Z2589⟩,⟨Z3372,(R Z7180 u104 104),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3649,(R Z7357 u98 98),(R u1 Z42 1)⟩,⟨(R u68 Z1034 68),Z4516,(R u68 Z1034 68),(R u68 Z1034 68)⟩,⟨(R u101 Z1904 101),Z5723,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2804,(R Z6922 u98 98),Z2804,Z2804⟩⟩,⟨⟨(R u65 Z443 65),Z3862,Z7482,(R u65 Z443 65)⟩,⟨(R u8 Z1218 8),Z4726,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2214,Z6088,Z2214,Z2214⟩,⟨(R u121 Z2974 121),(R (R Z7016 u44 44) u108 108),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z676,(R Z4162 u78 78),(R (R Z7667 u44 44) u108 108),Z676⟩,⟨(R u91 Z1422 91),(R Z5178 u78 78),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2427,Z6329,Z2427,Z2427⟩,⟨Z3219,(R (R Z7111 u44 44) u108 108),Z3219,Z3219⟩⟩,⟨⟨Z830,Z4326,(R (R (R Z7802 u44 44) u104 104) u108 108),Z830⟩,⟨(R u94 Z1635 94),Z5430,(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨Z2641,(R (R (R Z6602 u44 44) u104 104) u108 108),Z2641,Z2641⟩,⟨Z3437,(R Z7207 u104 104),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3716,(R Z7401 u98 98),(R u65 Z129 65)⟩,⟨Z1107,Z4564,Z1107,Z1107⟩,⟨(R u37 Z1959 37),Z5773,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u120 Z2887 120),Z6942,(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨(R (R Z507 u66 66) u78 78),Z3885,(R Z7529 u98 98),(R (R Z507 u66 66) u78 78)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5079 u78 78),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z2310 101),(R Z6138 u104 104),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7033,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z745,Z4202,(R Z7736 u98 98),Z745⟩,⟨(R u94 Z1483 94),Z5278,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2455,Z6388,Z2455,Z2455⟩,⟨Z3270,(R (R Z7138 u44 44) u108 108),Z3270,Z3270⟩⟩,⟨⟨Z910,Z4368,(R (R Z7821 u44 44) u108 108),Z910⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5468,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R Z2670 u56 56),(R (R Z6638 u44 44) u108 108),(R Z2670 u56 56),(R Z2670 u56 56)⟩,⟨Z3508,(R Z7252 u98 98),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u8 Z262 8),Z3775,Z7430,(R u8 Z262 8)⟩,⟨Z1148,Z4614,Z1148,Z1148⟩,⟨(R Z2009 u104 104),Z5821,(R Z2009 u104 104),(R Z2009 u104 104)⟩,⟨(R u57 Z2923 57),Z6973,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R u91 Z558 91),Z4080,(R (R Z7550 u44 44) u108 108),(R u91 Z558 91)⟩,⟨Z1357,(R Z5103 u78 78),Z1357,Z1357⟩,⟨Z2345,(R Z6196 u98 98),Z2345,Z2345⟩,⟨(R u57 Z3112 57),Z7053,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z770,Z4244,(R Z7754 u98 98),Z770⟩,⟨(R u94 (R Z1551 u78 78) 94),Z5338,(R u94 (R Z1551 u78 78) 94),(R u94 (R Z1551 u78 78) 94)⟩,⟨(R u121 Z2529 121),Z6478,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3302,(R (R Z7155 u44 44) u108 108),Z3302,Z3302⟩⟩,⟨⟨(R u27 Z954 27),Z4412,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1813,Z5492,Z1813,Z1813⟩,⟨Z2697,Z6696,Z2697,Z2697⟩,⟨Z3564,(R (R Z7276 u44 44) u108 108),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3617,(R Z7333 u98 98),(R u65 Z25 65)⟩,⟨(R Z1015 u4 4),Z4476,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R u101 Z1891 101),Z5575,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2778,(R Z6907 u98 98),Z2778,Z2778⟩⟩,⟨⟨(R u8 Z363 8),Z3825,(R Z7466 u104 104),(R u8 Z363 8)⟩,⟨Z1199,Z4676,Z1199,Z1199⟩,⟨(R (R Z2164 u98 98) u108 108),Z6068,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨Z2946,Z7004,Z2946,Z2946⟩⟩,⟨⟨Z634,(R Z4134 u78 78),(R (R Z7653 u44 44) u108 108),Z634⟩,⟨(R u91 Z1393 91),(R Z5156 u78 78),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2392,Z6280,Z2392,Z2392⟩,⟨(R u94 Z3188 94),Z7083,(R u94 Z3188 94),(R u94 Z3188 94)⟩⟩,⟨⟨(R u8 Z795 8),Z4292,(R (R Z7780 u44 44) u108 108),(R u8 Z795 8)⟩,⟨(R u91 Z1596 91),Z5388,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2593 u98 98),(R Z6562 u98 98),(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3378,Z7187,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z88,Z3665,(R (R (R Z7370 u44 44) u104 104) u108 108),Z88⟩,⟨(R u21 (R Z1063 u5 5) 21),Z4528,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u37 Z1908 37),Z5737,(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨(R Z2829 u56 56),Z6928,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨Z471,Z3868,(R (R Z7505 u44 44) u108 108),Z471⟩,⟨(R u120 Z1231 120),Z4960,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R Z2221 u108 108),Z6096,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2978 121),(R (R Z7020 u44 44) u108 108),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z684,(R Z4172 u78 78),(R (R Z7671 u44 44) u108 108),Z684⟩,⟨(R u91 Z1426 91),(R Z5190 u78 78),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2432,Z6348,Z2432,Z2432⟩,⟨Z3245,Z7115,Z3245,Z3245⟩⟩,⟨⟨(R u65 Z872 65),Z4336,(R Z7806 u104 104),(R u65 Z872 65)⟩,⟨(R u94 Z1643 94),Z5451,(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨Z2646,(R Z6612 u104 104),Z2646,Z2646⟩,⟨Z3446,Z7212,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u68 Z177 68),Z3741,Z7405,(R u68 Z177 68)⟩,⟨(R Z1121 u30 30),Z4572,(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨(R u37 Z1969 37),Z5780,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u120 Z2894 120),Z6947,(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨Z512,Z3951,Z7537,Z512⟩,⟨Z1307,(R Z5085 u78 78),Z1307,Z1307⟩,⟨(R u101 Z2317 101),Z6152,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3074,Z7037,Z3074,Z3074⟩⟩,⟨⟨Z752,Z4210,(R (R Z7742 u98 98) u104 104),Z752⟩,⟨(R u94 Z1530 94),Z5317,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨Z2465,(R Z6454 u98 98),Z2465,Z2465⟩,⟨Z3277,Z7143,Z3277,Z3277⟩⟩,⟨⟨Z920,Z4376,(R (R Z7826 u44 44) u108 108),Z920⟩,⟨Z1726,Z5473,Z1726,Z1726⟩,⟨(R u120 Z2679 120),(R (R Z6644 u44 44) u108 108),(R u120 Z2679 120),(R u120 Z2679 120)⟩,⟨Z3515,(R (R Z7258 u44 44) u108 108),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u72 72),Z3784,(R (R Z7445 u98 98) u104 104),(R (R Z296 u66 66) u72 72)⟩,⟨Z1155,Z4626,Z1155,Z1155⟩,⟨(R u57 Z2067 57),Z5851,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2930 121),Z6977,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R (R Z587 u4 4) u44 44),Z4096,Z7554,(R (R Z587 u4 4) u44 44)⟩,⟨(R u27 Z1374 27),(R Z5110 u78 78),(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2353,Z6218,Z2353,Z2353⟩,⟨(R u121 Z3132 121),(R (R Z7061 u44 44) u108 108),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z774,Z4252,(R Z7759 u98 98),Z774⟩,⟨(R u27 Z1558 27),Z5349,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2554,Z6486,Z2554,Z2554⟩,⟨Z3306,Z7159,Z3306,Z3306⟩⟩,⟨⟨(R u91 Z971 91),Z4424,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1818,Z5500,Z1818,Z1818⟩,⟨(R u37 (R u21 Z2710 21) 37),Z6887,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨Z3570,Z7286,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3633,Z7337,(R u65 Z29 65)⟩,⟨(R u68 Z1021 68),Z4490,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨(R u101 Z1895 101),Z5673,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2784,Z6912,Z2784,Z2784⟩⟩,⟨⟨(R u8 Z373 8),Z3837,(R (R Z7471 u44 44) u108 108),(R u8 Z373 8)⟩,⟨Z1203,Z4688,Z1203,Z1203⟩,⟨(R Z2168 u98 98),(R (R Z6074 u44 44) u108 108),(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u57 Z2950 57),Z7008,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z665 u78 78),(R Z4144 u78 78),Z7657,(R Z665 u78 78)⟩,⟨(R u27 Z1397 27),(R Z5163 u78 78),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2404,(R Z6310 u98 98),Z2404,Z2404⟩,⟨Z3198,(R (R Z7088 u44 44) u108 108),Z3198,Z3198⟩⟩,⟨⟨Z810,Z4308,Z7789,Z810⟩,⟨Z1626,Z5416,Z1626,Z1626⟩,⟨Z2615,(R Z6572 u104 104),Z2615,Z2615⟩,⟨Z3390,(R Z7194 u104 104),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3689,(R Z7374 u104 104),(R u1 Z103 1)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z4542,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u37 Z1912 37),Z5754,(R u37 Z1912 37),(R u37 Z1912 37)⟩,⟨(R u120 Z2837 120),Z6932,(R u120 Z2837 120),(R u120 Z2837 120)⟩⟩,⟨⟨Z480,Z3876,Z7510,Z480⟩,⟨Z1238,(R Z5065 u78 78),Z1238,Z1238⟩,⟨(R u37 Z2281 37),Z6114,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z2982 121),Z7024,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z694 u30 30),(R Z4184 u78 78),Z7675,(R Z694 u30 30)⟩,⟨(R u91 Z1430 91),Z5212,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2437,(R Z6364 u98 98),Z2437,Z2437⟩,⟨Z3259,(R (R Z7129 u98 98) u104 104),Z3259,Z3259⟩⟩,⟨⟨Z887,Z4346,(R Z7812 u104 104),Z887⟩,⟨(R u94 Z1648 94),Z5457,(R u94 Z1648 94),(R u94 Z1648 94)⟩,⟨Z2651,(R Z6620 u104 104),Z2651,Z2651⟩,⟨Z3456,(R (R Z7231 u44 44) u108 108),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u66 66) 68) u72 72),Z3749,Z7409,(R (R u68 (R Z190 u66 66) 68) u72 72)⟩,⟨(R u94 Z1135 94),Z4588,(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨(R u37 Z1973 37),Z5796,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u120 Z2903 120),(R (R Z6952 u44 44) u108 108),(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨(R u91 Z541 91),Z4056,(R Z7542 u104 104),(R u91 Z541 91)⟩,⟨Z1331,(R Z5091 u78 78),Z1331,Z1331⟩,⟨Z2329,Z6162,Z2329,Z2329⟩,⟨(R Z3099 u108 108),(R Z7043 u98 98),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z757,Z4220,(R (R Z7746 u98 98) u104 104),Z757⟩,⟨(R u94 Z1537 94),Z5324,(R u94 Z1537 94),(R u94 Z1537 94)⟩,⟨(R Z2484 u108 108),(R Z6462 u104 104),(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨(R u120 Z3292 120),(R Z7147 u104 104),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨(R Z930 u66 66),Z4387,Z7833,(R Z930 u66 66)⟩,⟨Z1735,Z5479,Z1735,Z1735⟩,⟨(R u120 Z2685 120),Z6656,(R u120 Z2685 120),(R u120 Z2685 120)⟩,⟨Z3522,(R Z7266 u104 104),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u8 Z309 8),Z3799,(R Z7449 u98 98),(R u8 Z309 8)⟩,⟨Z1173,Z4644,Z1173,Z1173⟩,⟨(R u121 Z2100 121),Z6032,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2934 121),Z6981,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R Z591 u4 4) u44 44),Z4110,Z7559,(R (R Z591 u4 4) u44 44)⟩,⟨(R u91 Z1380 91),(R Z5129 u78 78),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2367,Z6226,Z2367,Z2367⟩,⟨(R u121 Z3143 121),Z7067,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z778,Z4260,(R Z7764 u98 98),Z778⟩,⟨(R u27 Z1565 27),Z5361,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2561,(R (R Z6537 u98 98) u104 104),Z2561,Z2561⟩,⟨(R u120 Z3310 120),Z7167,(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨(R u91 Z980 91),Z4440,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1830,Z5515,Z1830,Z1830⟩,⟨(R u101 Z2729 101),(R Z6893 u104 104),(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3577,(R (R Z7300 u44 44) u108 108),Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3641,(R Z7353 u98 98),(R u65 Z33 65)⟩,⟨Z1028,Z4504,Z1028,Z1028⟩,⟨(R u101 Z1899 101),Z5711,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u120 Z2793 120),Z6916,(R u120 Z2793 120),(R u120 Z2793 120)⟩⟩,⟨⟨(R u1 Z411 1),Z3858,Z7475,(R u1 Z411 1)⟩,⟨(R u8 Z1209 8),Z4704,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R Z2193 u44 44),Z6080,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u57 Z2954 57),(R Z7012 u104 104),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z670,(R Z4152 u78 78),(R Z7663 u104 104),Z670⟩,⟨(R u27 Z1401 27),(R Z5172 u78 78),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2415,(R Z6318 u104 104),Z2415,Z2415⟩,⟨(R u94 Z3203 94),Z7094,(R u94 Z3203 94),(R u94 Z3203 94)⟩⟩,⟨⟨(R (R Z825 u72 72) u78 78),Z4318,(R (R (R Z7798 u44 44) u104 104) u108 108),(R (R Z825 u72 72) u78 78)⟩,⟨(R Z1630 u30 30),Z5424,(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨Z2627,Z6584,Z2627,Z2627⟩,⟨Z3417,Z7199,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3694,(R (R Z7380 u44 44) u108 108),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u21 Z1099 21),Z4550,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u101 Z1939 101),Z5760,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u120 Z2842 120),(R Z6938 u104 104),(R u120 Z2842 120),(R u120 Z2842 120)⟩⟩,⟨⟨Z485,Z3880,(R Z7525 u98 98),Z485⟩,⟨(R Z1248 u72 72),(R Z5073 u78 78),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u37 Z2296 37),(R Z6130 u98 98),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7029,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z726,Z4194,Z7683,Z726⟩,⟨(R u21 Z1467 21),Z5219,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2444,Z6378,Z2444,Z2444⟩,⟨Z3264,(R Z7134 u98 98),Z3264,Z3264⟩⟩,⟨⟨Z901,Z4360,(R Z7816 u104 104),Z901⟩,⟨Z1657,Z5464,Z1657,Z1657⟩,⟨Z2661,(R (R Z6629 u44 44) u108 108),Z2661,Z2661⟩,⟨Z3489,(R Z7248 u98 98),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3756,(R Z7426 u104 104),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u94 Z1139 94),Z4598,(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨(R u101 Z1997 101),Z5805,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u120 (R Z2909 u104 104) 120),Z6956,(R u120 (R Z2909 u104 104) 120),(R u120 (R Z2909 u104 104) 120)⟩⟩,⟨⟨(R u91 Z550 91),Z4068,(R (R Z7546 u44 44) u108 108),(R u91 Z550 91)⟩,⟨(R u94 Z1346 94),(R Z5096 u78 78),(R u94 Z1346 94),(R u94 Z1346 94)⟩,⟨Z2336,Z6180,Z2336,Z2336⟩,⟨(R Z3103 u108 108),Z7048,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z761,Z4230,(R (R (R Z7750 u44 44) u98 98) u108 108),Z761⟩,⟨(R u94 (R Z1547 u78 78) 94),Z5331,(R u94 (R Z1547 u78 78) 94),(R u94 (R Z1547 u78 78) 94)⟩,⟨(R u57 Z2490 57),Z6470,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨(R u120 Z3298 120),(R Z7151 u104 104),(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨(R Z935 u66 66),Z4396,Z7839,(R Z935 u66 66)⟩,⟨Z1786,Z5487,Z1786,Z1786⟩,⟨(R u120 Z2690 120),Z6674,(R u120 Z2690 120),(R u120 Z2690 120)⟩,⟨Z3536,(R Z7270 u104 104),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R Z349 u72 72),Z3816,(R (R Z7454 u44 44) u108 108),(R Z349 u72 72)⟩,⟨Z1183,Z4656,Z1183,Z1183⟩,⟨Z2112,Z6042,Z2112,Z2112⟩,⟨(R u121 Z2938 121),(R Z6995 u98 98),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z602 68),Z4118,(R (R Z7644 u98 98) u104 104),(R u68 Z602 68)⟩,⟨(R u91 Z1384 91),(R Z5139 u78 78),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2378 u78 78),Z6246,(R Z2378 u78 78),(R Z2378 u78 78)⟩,⟨Z3158,Z7073,Z3158,Z3158⟩⟩,⟨⟨(R u8 Z785 8),Z4271,(R Z7771 u104 104),(R u8 Z785 8)⟩,⟨(R u27 Z1572 27),Z5372,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2574,(R (R (R Z6542 u44 44) u98 98) u108 108),Z2574,Z2574⟩,⟨Z3326,Z7173,Z3326,Z3326⟩⟩,⟨⟨Z993,Z4448,Z993,Z993⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),Z5542,(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨(R Z2748 u85 85),Z6897,(R Z2748 u85 85),(R Z2748 u85 85)⟩,⟨Z3591,Z7306,Z3591,Z3591⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36698 ok36698)
