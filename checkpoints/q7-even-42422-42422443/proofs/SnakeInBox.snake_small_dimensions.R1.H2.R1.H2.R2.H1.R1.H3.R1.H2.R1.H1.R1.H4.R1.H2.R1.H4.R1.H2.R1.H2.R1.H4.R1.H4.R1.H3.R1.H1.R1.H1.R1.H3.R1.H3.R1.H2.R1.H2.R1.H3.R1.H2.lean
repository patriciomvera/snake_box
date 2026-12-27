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
private def s35596 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9482770506747171700928) (lf 57349) (lf 57349)) (node (lf 123705863938201) (lf 8486258962213521129496) (lf 123705863938201) (lf 123705863938201)) (node (lf 8523358271) (lf 8855464093750886432854) (lf 8523358271) (lf 8523358271)) (node (lf 141302345474257) (lf 8117414153830718210074) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 7379454313395251101828) (lf 3547567) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 792726454291169416) (lf 7084360458003596869660) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1035945575462789254) (lf 1112479278651703328) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 139104396091621) (lf 8191246171619522560036) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10182981059645553131524) (lf 3309953) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 91882494649641645491191848) (lf 1080973873006903336) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 14430134419) (lf 76974940848136) (lf 14430134419) (lf 14430134419)) (node (lf 9224480056518695862450) (lf 9445795929609149972560) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 51129505521677) (lf 864790094165835828) (lf 51129505521677) (lf 51129505521677)) (node (lf 12416622761) (lf 9297996781644673400884) (lf 12416622761) (lf 12416622761)) (node (lf 121510733455517) (lf 8117261023746805940236) (lf 121510733455517) (lf 121510733455517)) (lf 141304224653533))) (node (node (node (lf 1335431) (lf 3244301) (lf 1335431) (lf 1335431)) (node (lf 1351843) (lf 8264925054926368129048) (lf 1351843) (lf 1351843)) (node (lf 1581121) (lf 1112466082901360648) (lf 1581121) (lf 1581121)) (node (lf 1053968771944571042) (lf 6493992592248802672672) (lf 1053968771944571042) (lf 1053968771944571042))) (node (node (lf 11745239175) (lf 3342673) (lf 11745239175) (lf 11745239175)) (node (lf 128655344124066) (lf 8855446047466539712540) (lf 128655344124066) (lf 128655344124066)) (node (lf 1794255) (lf 1112503468176310308) (lf 1794255) (lf 1794255)) (node (lf 7584145455) (lf 8117459201921619902512) (lf 7584145455) (lf 7584145455))) (node (node (lf 2214797321) (lf 756688309945958424) (lf 2214797321) (lf 2214797321)) (node (lf 132503030800529) (lf 9298167911833444024360) (lf 132503030800529) (lf 132503030800529)) (node (lf 122609976533143) (lf 7305631303900850290696) (lf 122609976533143) (lf 122609976533143)) (lf 16443416757)) (node (node (lf 846764701413228684) (lf 117661167124566) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 16845856923) (lf 8265006138411358617658) (lf 16845856923) (lf 16845856923)) (node (lf 69825364451415) (lf 8117306059743079727116) (lf 69825364451415) (lf 69825364451415)) (lf 141304358985919))) (node (node (node (lf 1105927) (lf 3440927) (lf 1105927) (lf 1105927)) (node (lf 125906229502117) (lf 1117002668952191000) (lf 125906229502117) (lf 125906229502117)) (node (lf 141300197728417) (lf 12013600776) (lf 141300197728417) (lf 141300197728417)) (node (lf 135255434215622) (lf 8117459193125526880288) (lf 135255434215622) (lf 135255434215622))) (node (node (lf 10805715081) (lf 3391845) (lf 10805715081) (lf 10805715081)) (node (lf 12684992677) (lf 9371720695450234617886) (lf 12684992677) (lf 12684992677)) (node (lf 6376005711) (lf 1112503470458011718) (lf 6376005711) (lf 6376005711)) (node (lf 8657969201) (lf 8117459208518689669180) (lf 8657969201) (lf 8657969201))) (node (node (lf 85231410240267290920763402) (lf 963856091828633628) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 93091568025198314593337380) (lf 7084387488397454164012) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1549291054145634328) (lf 8191147077034557440008) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 2056315)) (node (node (lf 14966595743) (lf 1080987065535823968) (lf 14966595743) (lf 14966595743)) (node (lf 35738221912093) (lf 8412724209487914467392) (lf 35738221912093) (lf 35738221912093)) (node (lf 8265145767599913156766) (lf 8191246158425383026700) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 70927023743041))) (node (node (node (lf 9740061028098481635332) (lf 3424565) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 15503581351) (lf 9150666008041444212760) (lf 15503581351) (lf 15503581351)) (node (lf 14295834757) (lf 9395658764) (lf 14295834757) (lf 14295834757)) (node (lf 68726792478821) (lf 9445732852826087604256) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 1204243) (lf 3252619) (lf 1204243) (lf 1204243)) (node (lf 11879702695) (lf 9150368779262130241576) (lf 11879702695) (lf 11879702695)) (node (lf 1513271053890756686) (lf 14765416540) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 111830139851395718072385586) (lf 9445723866517553774662) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 981886983952621714) (lf 1008898685172187176) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1466519) (lf 9150548925446248644652) (lf 1466519) (lf 1466519)) (node (lf 14967070875) (lf 8707800026287440527368) (lf 14967070875) (lf 14967070875)) (lf 70926889492573)) (node (node (lf 53330676293657) (lf 900805697581842456) (lf 53330676293657) (lf 53330676293657)) (node (lf 139101174472885) (lf 1035951073020133472) (lf 139101174472885) (lf 139101174472885)) (node (lf 6510321745) (lf 7305631313796454940698) (lf 6510321745) (lf 6510321745)) (lf 141304359002305)))) (node (node (node (node (lf 90119) (lf 9482761497348356702400) (lf 90119) (lf 90119)) (node (lf 106113677861009) (lf 9371702677753190219800) (lf 106113677861009) (lf 106113677861009)) (node (lf 8523341871) (lf 8855464099248444571744) (lf 8523341871) (lf 8523341871)) (node (lf 1153045214564942032) (lf 108861986488346) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 1155085) (lf 3260743) (lf 1155085) (lf 1155085)) (node (lf 11745468579) (lf 7084387479601361141788) (lf 11745468579) (lf 11745468579)) (node (lf 114912455614601) (lf 936847139521822752) (lf 114912455614601) (lf 114912455614601)) (node (lf 139104127590605) (lf 8191291207615796346916) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10268893319) (lf 131951059927051) (lf 10268893319) (lf 10268893319)) (node (lf 11216124835161333661736) (lf 7896161319033439420456) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 6241820755) (lf 6051225685288554807304) (lf 6241820755) (lf 6241820755)) (node (lf 8389566565) (lf 140752253354076) (lf 8389566565) (lf 8389566565))) (node (node (lf 6241624093) (lf 864793392700719162) (lf 6241624093) (lf 6241624093)) (node (lf 12953526425) (lf 9298023803242437673012) (lf 12953526425) (lf 12953526425)) (node (lf 139103322218653) (lf 6493974566855176880140) (lf 139103322218653) (lf 139103322218653)) (lf 139104664527037))) (node (node (node (lf 872488965) (lf 3178773) (lf 872488965) (lf 872488965)) (node (lf 1351717) (lf 8264952076524132401176) (lf 1351717) (lf 1351717)) (node (lf 70922862567457) (lf 1112485874110955528) (lf 70922862567457) (lf 70922862567457)) (node (lf 1603345245797105700) (lf 8191093047033168429088) (lf 1603345245797105700) (lf 1603345245797105700))) (node (node (lf 11745353863) (lf 3195229) (lf 11745353863) (lf 11745353863)) (node (lf 59926672416805) (lf 8855464061865049227292) (lf 59926672416805) (lf 59926672416805)) (node (lf 1712333) (lf 16577232932) (lf 1712333) (lf 1712333)) (node (lf 8523702319) (lf 8117504237917893689392) (lf 8523702319) (lf 8523702319))) (node (node (lf 3825475609) (lf 837753103238774808) (lf 3825475609) (lf 3825475609)) (node (lf 8855301943827497320592) (lf 9298239969427482083368) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1108007568553853078) (lf 87970057289736) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 2040055)) (node (node (lf 990895282651873420) (lf 138551888052348) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 35738222026797) (lf 9298167921729048674362) (lf 35738222026797) (lf 35738222026797)) (node (lf 105784551419033653416149022) (lf 6936768482219049484300) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 9445881521099733975230))) (node (node (node (lf 4765048839) (lf 3244321) (lf 4765048839) (lf 4765048839)) (node (lf 8412526037914533249156) (lf 9150539907251877609496) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 141300197630113) (lf 693631311851765772) (lf 141300197630113) (lf 141300197630113)) (node (lf 1108012517094375590) (lf 9445624766435030515744) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 14027071633) (lf 3244397) (lf 14027071633) (lf 14027071633)) (node (lf 15906349229) (lf 9150539910550412492830) (lf 15906349229) (lf 15906349229)) (node (lf 778319) (lf 13288529990) (lf 778319) (lf 778319)) (node (lf 62129722499121) (lf 114361826410556) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 85232590957989897410068490) (lf 1144000076923781148) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 9002857885867424759972) (lf 8265006130714777223212) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6241869907) (lf 8117414143935113560072) (lf 6241869907) (lf 6241869907)) (lf 17114833147)) (node (node (lf 14966579355) (lf 1080990364070707302) (lf 14966579355) (lf 14966579355)) (node (lf 68723570810925) (lf 9371954901322555981888) (lf 68723570810925) (lf 68723570810925)) (node (lf 9371950412022486253726) (lf 8117504218126684389388) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 70926889590849))) (node (node (node (lf 1188972293469052932) (lf 3424567) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 26940786663433) (lf 7084261378811794538524) (lf 26940786663433) (lf 26940786663433)) (node (lf 125358017413252) (lf 1062947927746248716) (lf 125358017413252) (lf 125358017413252)) (node (lf 68726792429613) (lf 7305703376888051138596) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 10403111059) (lf 3449251) (lf 10403111059) (lf 10403111059)) (node (lf 12819243183) (lf 8855247895680004816936) (lf 12819243183) (lf 12819243183)) (node (lf 132506252353737) (lf 15839158380) (lf 132506252353737) (lf 132506252353737)) (node (lf 2007251) (lf 129755660517446) (lf 2007251) (lf 2007251))) (node (node (lf 33537319477275) (lf 810742500590780460) (lf 33537319477275) (lf 33537319477275)) (node (lf 1368215) (lf 9150593961442522431532) (lf 1368215) (lf 1368215)) (node (lf 1810525) (lf 8707854069482969071624) (lf 1810525) (lf 1810525)) (lf 68726792364093)) (node (node (lf 10625756967207516225560) (lf 900806797093486616) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 103915996946589) (lf 1117024662405972080) (lf 103915996946589) (lf 103915996946589)) (node (lf 53332555735073) (lf 6936714446720102334490) (lf 53332555735073) (lf 53332555735073)) (lf 141304358904001)))) (node (node (node (node (lf 155659) (lf 3178761) (lf 155659) (lf 155659)) (node (lf 7084274890716363292816) (lf 900814493674995736) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 12953575583) (lf 9298276029010826690656) (lf 12953575583) (lf 12953575583)) (node (lf 1153045214564843680) (lf 114359544709146) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 9887652997285959254020) (lf 3244363) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 15772115117) (lf 8265006121918684200988) (lf 15772115117) (lf 15772115117)) (node (lf 876623) (lf 16577200160) (lf 876623) (lf 876623)) (node (lf 8855504637150434525356) (lf 8707854084876131860516) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10671546503) (lf 1008889885857701912) (lf 10671546503) (lf 10671546503)) (node (lf 132503030849705) (lf 8265105207707556298792) (lf 132503030849705) (lf 132503030849705)) (node (lf 16443482325) (lf 7674539163777948139528) (lf 16443482325) (lf 16443482325)) (lf 16712114405)) (node (node (lf 121506840682651) (lf 954868683783176256) (lf 121506840682651) (lf 121506840682651)) (node (lf 16711622809) (lf 8265105214304626065460) (lf 16711622809) (lf 16711622809)) (node (lf 9298167940976811344028) (lf 8117288045344570212364) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 9445872513900345131196))) (node (node (node (lf 2483134469) (lf 3293461) (lf 2483134469) (lf 2483134469)) (node (lf 88253503491431971867082756) (lf 8855274908481676066840) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 96718788228421268288241696) (lf 891811141637423112) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16443613413) (lf 8117360113933724549152) (lf 16443613413) (lf 16443613413))) (node (node (lf 113260302041222) (lf 3342685) (lf 113260302041222) (lf 113260302041222)) (node (lf 33538124849165) (lf 9372026939125384740892) (lf 33538124849165) (lf 33538124849165)) (node (lf 1810637) (lf 12013928496) (lf 1810637) (lf 1810637)) (node (lf 13503521123394619293742) (lf 8191345257408394657840) (lf 13503521123394619293742) (lf 13503521123394619293742))) (node (node (lf 87971199107208) (lf 963853892805378072) (lf 87971199107208) (lf 87971199107208)) (node (lf 483379) (lf 9372080988917983051816) (lf 483379) (lf 483379)) (node (lf 5839167513) (lf 7674584199774221926408) (lf 5839167513) (lf 5839167513)) (lf 2039929)) (node (node (lf 34636831121435) (lf 1080980468466057300) (lf 34636831121435) (lf 34636831121435)) (node (lf 33539064504349) (lf 8265096213702441074752) (lf 33539064504349) (lf 33539064504349)) (node (lf 123710025195679) (lf 8191147079233580695564) (lf 123710025195679) (lf 123710025195679)) (lf 70927023841401))) (node (node (node (lf 13355786375) (lf 3227941) (lf 13355786375) (lf 13355786375)) (node (lf 6912548903) (lf 9371909843336049639448) (lf 6912548903) (lf 6912548903)) (node (lf 9445602264933595480224) (lf 846753699786547212) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 876643) (lf 8707800039481580060704) (lf 876643) (lf 876643))) (node (node (lf 114908697043081) (lf 3162479) (lf 114908697043081) (lf 114908697043081)) (node (lf 130304812916909) (lf 900814494748737576) (lf 130304812916909) (lf 130304812916909)) (node (lf 14966972615) (lf 990906279244038224) (lf 14966972615) (lf 14966972615)) (node (lf 132507057660081) (lf 140750105870396) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 102815008776339) (lf 1144001176435408926) (lf 102815008776339) (lf 102815008776339)) (node (lf 93696104730989123072213014) (lf 9371810775139363586092) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 8255168603) (lf 8117459179931387346952) (lf 8255168603) (lf 8255168603)) (lf 17114816747)) (node (node (lf 1318945) (lf 1135043455203901560) (lf 1318945) (lf 1318945)) (node (lf 95509714816837451367415836) (lf 9298276011418640646208) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 70925010329693) (lf 9445669791436188024844) (lf 70925010329693) (lf 70925010329693)) (lf 70926621089889))) (node (node (node (lf 110510650499205) (lf 3506491) (lf 110510650499205) (lf 110510650499205)) (node (lf 92919941079177) (lf 8264898035527627112476) (lf 92919941079177) (lf 92919941079177)) (node (lf 12027736550504854511682) (lf 1112485875318915098) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 13429788191944845590572) (lf 96768029491236) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 3557007385) (lf 3391869) (lf 3557007385) (lf 3557007385)) (node (lf 35737416622125) (lf 8855274917277769089064) (lf 35737416622125) (lf 35737416622125)) (node (lf 8855446076609906966728) (lf 5682227753418909384712) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 2023635) (lf 120960238452816) (lf 2023635) (lf 2023635))) (node (node (lf 6241361947) (lf 954857688666898476) (lf 6241361947) (lf 6241361947)) (node (lf 1515577) (lf 9150666019036560490540) (lf 1515577) (lf 1515577)) (node (lf 12839366271999406669852) (lf 129751499767816) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 114852675792889672121417788)) (node (node (lf 123705863954589) (lf 6641584554839210524696) (lf 123705863954589) (lf 123705863954589)) (node (lf 7084401006900703232156) (lf 8855401042256591503444) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 8657838113) (lf 90170288537626) (lf 8657838113) (lf 8657838113)) (lf 141304224751809)))) (node (node (node (node (lf 1106053) (lf 3293449) (lf 1106053) (lf 1106053)) (node (lf 8265006124671624741008) (lf 8412490000317058220056) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 17114325179) (lf 9372063014101892137072) (lf 17114325179) (lf 17114325179)) (node (lf 15772459235) (lf 8707854079378573721626) (lf 15772459235) (lf 15772459235))) (node (node (lf 918828891648401540) (lf 3211601) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 102266259734690) (lf 963880281889751068) (lf 102266259734690) (lf 102266259734690)) (node (lf 12175328519692063621130) (lf 891811143516471332) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 7584178279) (lf 9445795905419894161444) (lf 7584178279) (lf 7584178279))) (node (node (lf 1253401) (lf 1080987063388209163) (lf 1253401) (lf 1253401)) (node (lf 106114751766673) (lf 9371909852132142661672) (lf 106114751766673) (lf 106114751766673)) (node (lf 6376054855) (lf 8707556831907562078216) (lf 6376054855) (lf 6376054855)) (lf 16980549845)) (node (node (lf 103914654638221) (lf 1080969473349779520) (lf 103914654638221) (lf 103914654638221)) (node (lf 105016045559963) (lf 9150666023434607001652) (lf 105016045559963) (lf 105016045559963)) (node (lf 1826911) (lf 6493992581253686394892) (lf 1826911) (lf 1826911)) (lf 2089087))) (node (node (node (lf 1122437) (lf 3244315) (lf 1122437) (lf 1122437)) (node (lf 125905692565667) (lf 8855301930079440338968) (lf 125905692565667) (lf 125905692565667)) (node (lf 141300197744817) (lf 1112503466297262088) (lf 141300197744817) (lf 141300197744817)) (node (lf 1099008066820260004) (lf 7305757417884556427296) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 9731940489) (lf 3277151) (lf 9731940489) (lf 9731940489)) (node (lf 11879686309) (lf 8264898036627138740254) (lf 11879686309) (lf 11879686309)) (node (lf 14832738445) (lf 12617932860) (lf 14832738445) (lf 14832738445)) (node (lf 8657969261) (lf 8707863098672456384560) (lf 8657969261) (lf 8657969261))) (node (node (lf 101165808427144) (lf 1134990678645768216) (lf 101165808427144) (lf 101165808427144)) (node (lf 1466531) (lf 8855247897879028072492) (lf 1466531) (lf 1466531)) (node (lf 8120967253) (lf 8707601867903835865096) (lf 8120967253) (lf 8120967253)) (lf 1153058410315284664)) (node (node (lf 10805829787) (lf 1080981567977685078) (lf 10805829787) (lf 10805829787)) (node (lf 68723570860061) (lf 8855401031261475225664) (lf 68723570860061) (lf 68723570860061)) (node (lf 140202833862815) (lf 8117414146134136815628) (lf 140202833862815) (lf 140202833862815)) (lf 70927023808625))) (node (node (node (lf 13355901063) (lf 3244337) (lf 13355901063) (lf 13355901063)) (node (lf 15503532199) (lf 9150593950447406153752) (lf 15503532199) (lf 15503532199)) (node (lf 680003) (lf 936825693676134412) (lf 680003) (lf 680003)) (node (lf 1941739) (lf 8707854082677108604960) (lf 1941739) (lf 1941739))) (node (node (lf 97317584773257) (lf 3359091) (lf 97317584773257) (lf 97317584773257)) (node (lf 130303739076749) (lf 9150359772062875484200) (lf 130303739076749) (lf 130303739076749)) (node (lf 1513271053890756686) (lf 16577593424) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 132506990543024) (lf 8707800060372300988486) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 837756402579759250) (lf 864783497096069160) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1515671) (lf 8855392013067104190508) (lf 1515671) (lf 1515671)) (node (lf 16846135515) (lf 9445624753240890982408) (lf 16846135515) (lf 16846135515)) (lf 16846119099)) (node (node (lf 35736342749209) (lf 6198808653873847435288) (lf 35736342749209) (lf 35736342749209)) (node (lf 139100906021045) (lf 1008923977697722454) (lf 139100906021045) (lf 139100906021045)) (node (lf 6510338081) (lf 122055186694156) (lf 6510338081) (lf 6510338081)) (lf 116061638510497148122693696))) (node (node (node (lf 110512261177481) (lf 3309885) (lf 110512261177481) (lf 110512261177481)) (node (lf 101716168319113) (lf 6862963500321660567580) (lf 101716168319113) (lf 101716168319113)) (node (lf 127008023044231) (lf 999897533902471194) (lf 127008023044231) (lf 127008023044231)) (node (lf 132507057873069) (lf 103365099356196) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10182836931263069306884) (lf 3383707) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 62125695672361) (lf 9150449844055423057960) (lf 62125695672361) (lf 62125695672361)) (node (lf 14430150867) (lf 7305541231908302716936) (lf 14430150867) (lf 14430150867)) (node (lf 2056371) (lf 8707863116264642429008) (lf 2056371) (lf 2056371))) (node (node (lf 2214830093) (lf 1116987275252531244) (lf 2214830093) (lf 2214830093)) (node (lf 4362543129) (lf 1008916279371497518) (lf 4362543129) (lf 4362543129)) (node (lf 123709890978005) (lf 6493947545257412608012) (lf 123709890978005) (lf 123709890978005)) (lf 139105067180221)) (node (node (lf 123705863954577) (lf 7822176175558769311768) (lf 123705863954577) (lf 123705863954577)) (node (lf 9298023808193998979228) (lf 9372026969911710318676) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 123710025212065) (lf 8117360110635189665818) (lf 123710025212065) (lf 123710025212065)) (lf 141303956250817))))) (node (node (node (node (node (lf 90117) (lf 9482770506747171569856) (lf 90117) (lf 90117)) (node (lf 106113677893777) (lf 8855193843688383250456) (lf 106113677893777) (lf 106113677893777)) (node (lf 4228341791) (lf 9150666042126304673878) (lf 4228341791) (lf 4228341791)) (node (lf 123709890896033) (lf 103364428267546) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 7379454317793297612932) (lf 3162439) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 828755251310133384) (lf 8855247889082935050268) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1035945575865442438) (lf 846775146974248992) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 132507057823917) (lf 108862657576996) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10182981059645553180676) (lf 94567664214060) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 11216124826914795126824) (lf 1117002670025932840) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 14698569875) (lf 8707493781512778776584) (lf 14698569875) (lf 14698569875)) (node (lf 2007157) (lf 122060555403356) (lf 2007157) (lf 2007157))) (node (node (lf 51131384602653) (lf 963869285968166964) (lf 51131384602653) (lf 51131384602653)) (node (lf 12416622745) (lf 7896071253637961613364) (lf 12416622745) (lf 12416622745)) (node (lf 139103053766813) (lf 8191048000041778364428) (lf 139103053766813) (lf 139103053766813)) (lf 141304224653501))) (node (node (node (lf 1335443) (lf 3260685) (lf 1335443) (lf 1335443)) (node (lf 15235063971) (lf 7084360455804573614104) (lf 15235063971) (lf 15235063971)) (node (lf 35738356162593) (lf 806229004821676040) (lf 35738356162593) (lf 35738356162593)) (node (lf 1876069) (lf 6936714450018637217824) (lf 1876069) (lf 1876069))) (node (node (lf 11745353873) (lf 3227993) (lf 11745353873) (lf 11745353873)) (node (lf 1417261) (lf 9150593952646429409308) (lf 1417261) (lf 1417261)) (node (lf 1925327) (lf 11006271524) (lf 1925327) (lf 1925327)) (node (lf 8523751471) (lf 8191246178216592326704) (lf 8523751471) (lf 8523751471))) (node (node (lf 270361) (lf 774702708455473176) (lf 270361) (lf 270361)) (node (lf 7084346957107568115856) (lf 9371954888128416448552) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 1108007568553951430) (lf 7674566185375712411656) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 991351)) (node (node (lf 990879889489084556) (lf 123158725263456) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 9224227824150620029082) (lf 8855301948771138011194) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 69825364451359) (lf 8191093036038052151308) (lf 69825364451359) (lf 69825364451359)) (lf 141304358756543))) (node (node (node (lf 1543577607) (lf 3490079) (lf 1543577607) (lf 1543577607)) (node (lf 6641602578041397330052) (lf 7896161310237346398232) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 106115288670369) (lf 16577003528) (lf 106115288670369) (lf 106115288670369)) (node (lf 135255434215590) (lf 8191246169420499304480) (lf 135255434215590) (lf 135255434215590))) (node (node (lf 11879456905) (lf 3408231) (lf 11879456905) (lf 11879456905)) (node (lf 11611185293) (lf 8265006123018195828766) (lf 11611185293) (lf 11611185293)) (node (lf 663631) (lf 1112511167039520838) (lf 663631) (lf 663631)) (node (lf 7583965233) (lf 8191246184813662093372) (lf 7583965233) (lf 7583965233))) (node (node (lf 85232590831888008332066826) (lf 1080949682140479516) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 103916265447589) (lf 8855274919476792344620) (lf 103916265447589) (lf 103916265447589)) (node (lf 1549304248956256280) (lf 96766150443016) (lf 1549304248956256280) (lf 1549304248956256280)) (lf 8523849851)) (node (node (lf 122608365609119) (lf 1117015862554853472) (lf 122608365609119) (lf 122608365609119)) (node (lf 68723839311917) (lf 8855446067257749012544) (lf 68723839311917) (lf 68723839311917)) (node (lf 9371954918371161194654) (lf 108861046964236) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 70927023611969))) (node (node (node (lf 1188963496369373188) (lf 3522869) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 15503515783) (lf 9298239960631389061144) (lf 15503515783) (lf 15503515783)) (node (lf 15369576581) (lf 12013633548) (lf 15369576581) (lf 15369576581)) (node (lf 59930565189677) (lf 129753110380576) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 188435) (lf 3375481) (lf 188435) (lf 188435)) (node (lf 12819243183) (lf 6862999535715749363752) (lf 12819243183) (lf 12819243183)) (node (lf 184725470445649) (lf 16577691740) (lf 184725470445649) (lf 184725470445649)) (node (lf 2023669) (lf 122059079008326) (lf 2023669) (lf 2023669))) (node (node (lf 1286173) (lf 1080956279210246184) (lf 1286173) (lf 1286173)) (node (lf 1564839) (lf 9371909854331165917228) (lf 1564839) (lf 1564839)) (node (lf 14698569883) (lf 9445669789237164769288) (lf 14698569883) (lf 14698569883)) (lf 70926889492541)) (node (node (lf 10625612834976808796184) (lf 8264843990133075312664) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 106115557073053) (lf 1080987069293920352) (lf 106115557073053) (lf 106115557073053)) (node (lf 8657838173) (lf 7674566195271317061658) (lf 8657838173) (lf 8657838173)) (lf 141304358969585)))) (node (node (node (node (lf 155655) (lf 3227907) (lf 155655) (lf 155655)) (node (lf 123705863905425) (lf 6641602569237720039448) (lf 123705863905425) (lf 123705863905425)) (node (lf 8523341855) (lf 9150666047623862812768) (lf 8523341855) (lf 8523341855)) (node (lf 1013431976714698912) (lf 8707755000186771390490) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 1206980094170578948) (lf 3342663) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 12550791341) (lf 8855274910680699322396) (lf 12550791341) (lf 12550791341)) (node (lf 14027399305) (lf 1112503467907874848) (lf 14027399305) (lf 14027399305)) (node (lf 139104127590573) (lf 114360215797796) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 14429659287) (lf 131951059927107) (lf 14429659287) (lf 14429659287)) (node (lf 97318524526761) (lf 8265096200508301541416) (lf 97318524526761) (lf 97318524526761)) (node (lf 7852499029) (lf 6493947543058389352456) (lf 7852499029) (lf 7852499029)) (node (lf 8389566517) (lf 129757271130206) (lf 8389566517) (lf 8389566517))) (node (node (lf 51131384569869) (lf 1080966174814896186) (lf 51131384569869) (lf 51131384569869)) (node (lf 16711688377) (lf 963880283500363828) (lf 16711688377) (lf 16711688377)) (node (lf 139103053717661) (lf 6936696424625011425292) (lf 139103053717661) (lf 139103053717661)) (lf 139104664395965))) (node (node (node (lf 73733) (lf 3195157) (lf 73733) (lf 73733)) (node (lf 29140078370853) (lf 8855247886883911794712) (lf 29140078370853) (lf 29140078370853)) (node (lf 35737953509409) (lf 846751500763291656) (lf 35737953509409) (lf 35737953509409)) (node (lf 15906676963) (lf 90170691190816) (lf 15906676963) (lf 15906676963))) (node (node (lf 13892968583) (lf 3244381) (lf 13892968583) (lf 13892968583)) (node (lf 33538393350157) (lf 9371981903129110954012) (lf 33538393350157) (lf 33538393350157)) (node (lf 14832771277) (lf 1062947929356861476) (lf 14832771277) (lf 14832771277)) (node (lf 8523669551) (lf 8191291214212866113584) (lf 8523669551) (lf 8523669551))) (node (node (lf 88520954929289) (lf 864774701003046936) (lf 88520954929289) (lf 88520954929289)) (node (lf 8855301943827497287824) (lf 9372026945722454507560) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 9076798001593970114710) (lf 8707583853505326350344) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2089207)) (node (node (lf 990895282853224588) (lf 139651399680126) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 35738222026781) (lf 9298239979323086733370) (lf 35738222026781) (lf 35738222026781)) (node (lf 105785658228184424664121374) (lf 7305703363693911605260) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 1153061708849987774))) (node (node (node (lf 1122439) (lf 3277089) (lf 1122439) (lf 1122439)) (node (lf 8412526040113556504708) (lf 8265105198911463276568) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7121298999747529801888) (lf 806232303625043980) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1925227) (lf 8117504229121800667168) (lf 1925227) (lf 1925227))) (node (node (lf 14027202705) (lf 3260781) (lf 14027202705) (lf 14027202705)) (node (lf 15906218125) (lf 9150548917749667250206) (lf 15906218125) (lf 15906218125)) (node (lf 14027448519) (lf 16577511494) (lf 14027448519) (lf 14027448519)) (node (lf 70926083956785) (lf 120958896275516) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 102815008792731) (lf 963857191340261406) (lf 102815008792731) (lf 102815008792731)) (node (lf 1098981675520925874) (lf 8855301941074556616748) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 8255152219) (lf 103363220307976) (lf 8255152219) (lf 8255152219)) (lf 16980599019)) (node (node (lf 14966579351) (lf 1117024658647875696) (lf 14966579351) (lf 14966579351)) (node (lf 68723570810909) (lf 9150666030031676768320) (lf 68723570810909) (lf 68723570810909)) (node (lf 1843297) (lf 8191291194421656813580) (lf 1843297) (lf 1843297)) (lf 70926889525345))) (node (node (node (lf 110510650499207) (lf 3522871) (lf 110510650499207) (lf 110510650499207)) (node (lf 31339370061861) (lf 8264852999531353325596) (lf 31339370061861) (lf 31339370061861)) (node (lf 125358554284164) (lf 806232304564568090) (lf 125358554284164) (lf 125358554284164)) (node (lf 13429788193594314408036) (lf 7674638258362913259556) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 14161207443) (lf 3187075) (lf 14161207443) (lf 14161207443)) (node (lf 1433767) (lf 9297969753449839362088) (lf 1433767) (lf 1433767)) (node (lf 123709085524113) (lf 16577822828) (lf 123709085524113) (lf 123709085524113)) (node (lf 2007219) (lf 140750776959046) (lf 2007219) (lf 2007219))) (node (node (lf 51129505521691) (lf 837764098355052588) (lf 51129505521691) (lf 51129505521691)) (node (lf 2023591) (lf 9371954890327439704108) (lf 2023591) (lf 2023591)) (node (lf 68725987057749) (lf 122054918258696) (lf 68725987057749) (lf 68725987057749)) (lf 114852675792889672658419804)) (node (node (lf 10625756967207516209176) (lf 8264852997332330070040) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 139100905971885) (lf 1135039060915486832) (lf 139100905971885) (lf 139100905971885)) (node (lf 70925010313249) (lf 7305649328194964455450) (lf 70925010313249) (lf 70925010313249)) (lf 141304358772929)))) (node (node (node (node (lf 286739) (lf 3211529) (lf 286739) (lf 286739)) (node (lf 8264866511433774596240) (lf 7822194189957278826520) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 17114341567) (lf 9372063005305799114848) (lf 17114341567) (lf 17114341567)) (node (lf 1153045214430625952) (lf 8707800036183045177370) (lf 1153045214430625952) (lf 1153045214430625952))) (node (node (lf 95118293082253) (lf 3260747) (lf 95118293082253) (lf 95118293082253)) (node (lf 12550791331) (lf 8855301932278463594524) (lf 12550791331) (lf 12550791331)) (node (lf 647179) (lf 1062947929088426016) (lf 647179) (lf 647179)) (node (lf 9298240007368015970476) (lf 122056797306916) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 14429708439) (lf 1080947480969371672) (lf 14429708439) (lf 14429708439)) (node (lf 106114751783057) (lf 8486466136592473571368) (lf 106114751783057) (lf 106114751783057)) (node (lf 134155184283858) (lf 8117261021547782684680) (lf 134155184283858) (lf 134155184283858)) (lf 16712114389)) (node (node (lf 103914386186381) (lf 963875883037933632) (lf 103914386186381) (lf 103914386186381)) (node (lf 1531963) (lf 8855401024664405458996) (lf 1531963) (lf 1531963)) (node (lf 9298167940976811278492) (lf 8191075021639542636556) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 9445872513899808129212))) (node (node (node (lf 303109) (lf 3326229) (lf 303109) (lf 303109)) (node (lf 88255274414894044026257412) (lf 900825488791437336) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 96718788228421268019740704) (lf 891787500996575240) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 134706081079461) (lf 8191147090228696973344) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 113261375783046) (lf 3162463) (lf 113261375783046) (lf 113261375783046)) (node (lf 59927477723173) (lf 9298275991627431346204) (lf 59927477723173) (lf 59927477723173)) (node (lf 1941709) (lf 16577331248) (lf 1941709) (lf 1941709)) (node (lf 13503584177088205799470) (lf 120958090969136) (lf 13503584177088205799470) (lf 13503584177088205799470))) (node (node (lf 101165808427158) (lf 1008889889079164952) (lf 101165808427158) (lf 101165808427158)) (node (lf 417811) (lf 6862999537914772619308) (lf 417811) (lf 417811)) (node (lf 8120967255) (lf 8117306057544056471560) (lf 8120967255) (lf 8120967255)) (lf 13872528070710259515448)) (node (node (lf 52229017165851) (lf 1117009265485086804) (lf 52229017165851) (lf 52229017165851)) (node (lf 68723570860085) (lf 8855392024062220468288) (lf 68723570860085) (lf 68723570860085)) (node (lf 123710025162959) (lf 96766418878476) (lf 123710025162959) (lf 123710025162959)) (lf 70927023841393))) (node (node (node (lf 1237127) (lf 3309861) (lf 1237127) (lf 1237127)) (node (lf 11342766243) (lf 8412724187497681911832) (lf 11342766243) (lf 11342766243)) (node (lf 9445602264933327044768) (lf 846775145632071692) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1007723) (lf 9445669802431304302624) (lf 1007723) (lf 1007723))) (node (node (lf 97317584773261) (lf 3211631) (lf 97317584773261) (lf 97317584773261)) (node (lf 130304007577741) (lf 7895981175048344272936) (lf 130304007577741) (lf 130304007577741)) (node (lf 1695943) (lf 999913478498795600) (lf 1695943) (lf 1695943)) (node (lf 141303419117745) (lf 8117504250012521594950) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 120407194820755) (lf 774711504548495400) (lf 120407194820755) (lf 120407194820755)) (node (lf 1515699) (lf 1080973873275338796) (lf 1515699) (lf 1515699)) (node (lf 6376087579) (lf 8191246156226359771144) (lf 6376087579) (lf 6376087579)) (lf 17114816731)) (node (node (lf 18144022470681) (lf 1144050654458658936) (lf 18144022470681) (lf 18144022470681)) (node (lf 95509714830349899516968988) (lf 9372062987713613070400) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 53332690051105) (lf 8191345237617185357836) (lf 53332690051105) (lf 53332690051105)) (lf 70926621089857))) (node (node (node (lf 92919001325701) (lf 3522875) (lf 92919001325701) (lf 92919001325701)) (node (lf 97318121824393) (lf 8855193845887406506012) (lf 97318121824393) (lf 97318121824393)) (node (lf 12027664488512300269574) (lf 1112497969947000858) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 13429788193594314358828) (lf 8707655926492527198244) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 5704491033) (lf 3416479) (lf 5704491033) (lf 5704491033)) (node (lf 62125695688749) (lf 9297996775047603634216) (lf 62125695688749) (lf 62125695688749)) (node (lf 8265082710607389065360) (lf 5903588682303826657288) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2023603) (lf 8707854109065387671632) (lf 2023603) (lf 2023603))) (node (node (lf 33537051025421) (lf 963864887921655852) (lf 33537051025421) (lf 33537051025421)) (node (lf 4362543157) (lf 9298239971626505338924) (lf 4362543157) (lf 4362543157)) (node (lf 12839492374438441861148) (lf 140746616209416) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 114852675792886373586534460)) (node (node (lf 106113677910169) (lf 6862945483724127797272) (lf 106113677910169) (lf 106113677910169)) (node (lf 9298023808194401697964) (lf 9150548947436481200212) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 70925010214945) (lf 8707601877799440515098) (lf 70925010214945) (lf 70925010214945)) (lf 141304224686305)))) (node (node (node (node (lf 1204357) (lf 3326217) (lf 1204357) (lf 1204357)) (node (lf 8265006124671490523280) (lf 8855211858086892765208) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 12819226783) (lf 9372081028500401651824) (lf 12819226783) (lf 12819226783)) (node (lf 15369789603) (lf 122056126218266) (lf 15369789603) (lf 15369789603))) (node (node (lf 918828892453732493) (lf 3244369) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 128654538801314) (lf 1008916278163537948) (lf 128654538801314) (lf 128654538801314)) (node (lf 1695949) (lf 936838887815667748) (lf 1695949) (lf 1695949)) (node (lf 8523751531) (lf 103365904662576) (lf 8523751531) (lf 8523751531))) (node (node (lf 2214797335) (lf 1080987063388209219) (lf 2214797335) (lf 2214797335)) (node (lf 132504104607917) (lf 8486511172588747358248) (lf 132504104607917) (lf 132504104607917)) (node (lf 122609976631495) (lf 9445426594857286320136) (lf 122609976631495) (lf 122609976631495)) (lf 16980549813)) (node (node (lf 121506840682637) (lf 1116998270368809024) (lf 121506840682637) (lf 121506840682637)) (node (lf 12685107355) (lf 9298239976024551850036) (lf 12685107355) (lf 12685107355)) (node (lf 69825498701911) (lf 6936714439023520940044) (lf 69825498701911) (lf 69825498701911)) (lf 8658083935))) (node (node (node (lf 11074117765) (lf 3277083) (lf 11074117765) (lf 11074117765)) (node (lf 125905692598437) (lf 963880281621315608) (lf 125905692598437) (lf 125905692598437)) (node (lf 141300197744801) (lf 990866690986631176) (lf 141300197744801) (lf 141300197744801)) (node (lf 1892455) (lf 8117414157129253093408) (lf 1892455) (lf 1892455))) (node (node (lf 10805715085) (lf 3318163) (lf 10805715085) (lf 10805715085)) (node (lf 12685025453) (lf 8855193846986918133790) (lf 12685025453) (lf 12685025453)) (node (lf 15906480269) (lf 16577429564) (lf 15906480269) (lf 15906480269)) (node (lf 7584194641) (lf 129754184122416) (lf 7584194641) (lf 7584194641))) (node (node (lf 1269787) (lf 1143997877900525592) (lf 1269787) (lf 1269787)) (node (lf 1466515) (lf 9150395803058917769260) (lf 1466515) (lf 1466515)) (node (lf 6510256153) (lf 7305703361494888349704) (lf 6510256153) (lf 6510256153)) (lf 1153058410315284664)) (node (node (lf 122606352326811) (lf 1117010364996714582) (lf 122606352326811) (lf 122606352326811)) (node (lf 35738221977645) (lf 9150548936441364922432) (lf 35738221977645) (lf 35738221977645)) (node (lf 122610245099679) (lf 103363488743436) (lf 122610245099679) (lf 122610245099679)) (lf 70927023808609))) (node (node (node (lf 13356032135) (lf 3309873) (lf 13356032135) (lf 13356032135)) (node (lf 11745419427) (lf 9298167903037351002136) (lf 11745419427) (lf 11745419427)) (node (lf 811075) (lf 936847138179645452) (lf 811075) (lf 811075)) (node (lf 1925347) (lf 9445723845626832846880) (lf 1925347) (lf 1925347))) (node (node (lf 114909770817673) (lf 3391859) (lf 114909770817673) (lf 114909770817673)) (node (lf 130304812884109) (lf 9371720700947792756776) (lf 130304812884109) (lf 130304812884109)) (node (lf 184724396580942) (lf 1062963873282097232) (lf 184724396580942) (lf 184724396580942)) (node (lf 1153054011597390000) (lf 9445669823322025230406) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 981871590655615122) (lf 109962438246440) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 2023609) (lf 9150539918246993887276) (lf 2023609) (lf 2023609)) (node (lf 14832853147) (lf 8117504215927661133832) (lf 14832853147) (lf 14832853147)) (lf 9372081034554964132026)) (node (node (lf 53328528793625) (lf 6420169582758764707864) (lf 53328528793625) (lf 53328528793625)) (node (lf 103916399599773) (lf 1080981571735781462) (lf 103916399599773) (lf 103916399599773)) (node (lf 70925010329681) (lf 129751768203276) (lf 70925010329681) (lf 70925010329681)) (lf 141304359002361))) (node (node (node (lf 110512261243017) (lf 3350935) (lf 110512261243017) (lf 110512261243017)) (node (lf 101716705222793) (lf 7084324429206577840156) (lf 101716705222793) (lf 101716705222793)) (node (lf 1035945575865450695) (lf 1112511164086730778) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 139104127639781) (lf 8707709969688055742500) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 10182981046451145162756) (lf 3408255) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 62126769446957) (lf 9298023796645367906344) (lf 62126769446957) (lf 62126769446957)) (node (lf 14698586323) (lf 7674476113383164837896) (lf 14698586323) (lf 14698586323)) (node (lf 1859795) (lf 9445732879214366670928) (lf 1859795) (lf 1859795))) (node (node (lf 4093911069) (lf 1144008873016803372) (lf 4093911069) (lf 4093911069)) (node (lf 8120639529) (lf 7084387492795500675124) (lf 8120639529) (lf 8120639529)) (node (lf 139103322218715) (lf 6936669403027247153164) (lf 139103322218715) (lf 139103322218715)) (lf 139105067049149)) (node (node (lf 123708011454623) (lf 7895963151853741735960) (lf 123708011454623) (lf 123708011454623)) (node (lf 4362592315) (lf 8855446079352376918102) (lf 4362592315) (lf 4362592315)) (node (lf 141302345490641) (lf 8191147086930162090010) (lf 141302345490641) (lf 141302345490641)) (lf 141303956119745))))) (node (node (node (node (node (lf 155653) (lf 9482770506746634698944) (lf 155653) (lf 155653)) (node (lf 123705863938193) (lf 9150341748868272947224) (lf 123705863938193) (lf 123705863938193)) (node (lf 8523341883) (lf 9298239994716249522262) (lf 8523341883) (lf 8523341883)) (node (lf 141302345474209) (lf 7674737332057157451802) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 106507) (lf 3211591) (lf 106507) (lf 106507)) (node (lf 828759099802173576) (lf 9150395794262824747036) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 14027399367) (lf 1112492472791433248) (lf 14027399367) (lf 14027399367)) (node (lf 139104396091597) (lf 8707755005684329529380) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 10268893331) (lf 13422952515) (lf 10268893331) (lf 10268893331)) (node (lf 11216124835161333678124) (lf 1135017068535447592) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 981902380739747986) (lf 9445363544462503018504) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 8389599349) (lf 9445732885811436437596) (lf 8389599349) (lf 8389599349))) (node (node (lf 4093878285) (lf 1080962876280012852) (lf 4093878285) (lf 4093878285)) (node (lf 16711622837) (lf 8265006135112823734324) (lf 16711622837) (lf 16711622837)) (node (lf 139103322218709) (lf 84671790792716) (lf 139103322218709) (lf 139103322218709)) (lf 141304224522429))) (node (node (node (lf 89070240841860) (lf 3293453) (lf 89070240841860) (lf 89070240841860)) (node (lf 1368227) (lf 7822230218754297856024) (lf 1368227) (lf 1368227)) (node (lf 35738221944865) (lf 806234502379896840) (lf 35738221944865) (lf 35738221944865)) (node (lf 59930162520101) (lf 7674584212968361459744) (lf 59930162520101) (lf 59930162520101))) (node (node (lf 13892837521) (lf 3277145) (lf 13892837521) (lf 13892837521)) (node (lf 33538393350181) (lf 9298167905236374257692) (lf 33538393350181) (lf 33538393350181)) (node (lf 1925339) (lf 12013830180) (lf 1925339) (lf 1925339)) (node (lf 8523702375) (lf 108863462883376) (lf 8523702375) (lf 8523702375))) (node (node (lf 204809) (lf 783709907710230552) (lf 204809) (lf 204809)) (node (lf 8855301943827497320616) (lf 9150620980841263448104) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 1108007568553951382) (lf 8117288043145546956808) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 1040503)) (node (node (lf 990895282853224602) (lf 131954818285680) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1548349) (lf 9298023806540972556346) (lf 1548349) (lf 1548349)) (node (lf 69825364418591) (lf 90169349013516) (lf 69825364418591) (lf 69825364418591)) (lf 1153061709118619870))) (node (node (node (lf 2617319431) (lf 3178785) (lf 2617319431) (lf 2617319431)) (node (lf 8412526040113757855906) (lf 8265096191712208519192) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 141300197695665) (lf 1062947927477813256) (lf 141300197695665) (lf 141300197695665)) (node (lf 1108012517094375590) (lf 108862389141536) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 14026940553) (lf 3178861) (lf 14026940553) (lf 14026940553)) (node (lf 15906218149) (lf 1080973872335814686) (lf 15906218149) (lf 15906218149)) (node (lf 6375989319) (lf 13288128563) (lf 6375989319) (lf 6375989319)) (node (lf 70926084186193) (lf 108864268189756) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 85232590957989897477251082) (lf 1116978479159509020) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 134702859460773) (lf 9297996777246626889772) (lf 134702859460773) (lf 134702859460773)) (node (lf 1794139) (lf 8707655911099364409352) (lf 1794139) (lf 1794139)) (lf 8389615675)) (node (node (lf 10671579287) (lf 1135030261064368224) (lf 10671579287) (lf 10671579287)) (node (lf 68723839311901) (lf 9150593972437638709312) (lf 68723839311901) (lf 68723839311901)) (node (lf 9371954918371161129118) (lf 8707754992490189996044) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 70926889590897))) (node (node (node (lf 1188972292462395396) (lf 3359031) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 8486285992611741450374) (lf 9372026936926361485336) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 125358554317000) (lf 9396215820) (lf 125358554317000) (lf 125358554317000)) (node (lf 68727060930661) (lf 140748226822176) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 221203) (lf 3408249) (lf 221203) (lf 221203)) (node (lf 1450159) (lf 7084360464600666636328) (lf 1450159) (lf 1450159)) (node (lf 132505178579145) (lf 14899634270) (lf 132505178579145) (lf 132505178579145)) (node (lf 2056437) (lf 8707863110767084290118) (lf 2056437) (lf 2056437))) (node (node (lf 2214830107) (lf 1116985076229275688) (lf 2214830107) (lf 2214830107)) (node (lf 1564823) (lf 8412724198492798189612) (lf 1564823) (lf 1564823)) (node (lf 16846119067) (lf 8191345235418162102280) (lf 16846119067) (lf 16846119067)) (lf 70926889361469)) (node (node (lf 10625756950164884652056) (lf 8855139800492854706200) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 139101174472877) (lf 1117015866312949856) (lf 139101174472877) (lf 139101174472877)) (node (lf 6510321697) (lf 8117288053041151606810) (lf 6510321697) (lf 6510321697)) (lf 141304358969569)))) (node (node (node (node (lf 286727) (lf 3547567) (lf 286727) (lf 286727)) (node (lf 123708011454617) (lf 6862963498122637312024) (lf 123708011454617) (lf 123708011454617)) (node (lf 12953575611) (lf 9298240000213807661152) (lf 12953575611) (lf 12953575611)) (node (lf 1153045214564941984) (lf 8117504225823265783834) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 1206988890263601156) (lf 3162443) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 15772016813) (lf 900825489059872796) (lf 15772016813) (lf 15772016813)) (node (lf 114362699792520) (lf 990890335050367008) (lf 114362699792520) (lf 114362699792520)) (node (lf 9298240007368016167116) (lf 8707800041680603316260) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10671546515) (lf 774702703288090648) (lf 10671546515) (lf 10671546515)) (node (lf 97318524526737) (lf 8855392010868080934952) (lf 97318524526737) (lf 97318524526737)) (node (lf 761941) (lf 6936669400828223897608) (lf 761941) (lf 761941)) (node (lf 7852433461) (lf 140752387571806) (lf 7852433461) (lf 7852433461))) (node (node (lf 88521223397517) (lf 1135009370343440442) (lf 88521223397517) (lf 88521223397517)) (node (lf 12416524441) (lf 1080973873812209716) (lf 12416524441) (lf 12416524441)) (node (lf 9298167940976811344076) (lf 7305631306099873546252) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 139104127525053))) (node (node (node (lf 2483101701) (lf 3227925) (lf 2483101701) (lf 2483101701)) (node (lf 55528894308389) (lf 9150395792063801491480) (lf 55528894308389) (lf 55528894308389)) (node (lf 70922862469153) (lf 846775145363636232) (lf 70922862469153) (lf 70922862469153)) (node (lf 130307497681061) (lf 9445471644047699640352) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 13892968607) (lf 3277149) (lf 13892968607) (lf 13892968607)) (node (lf 59927477755949) (lf 9150666010240467468316) (lf 59927477755949) (lf 59927477755949)) (node (lf 15906513101) (lf 891811144321777712) (lf 15906513101) (lf 15906513101)) (node (lf 13503584177088205996110) (lf 114361021104176) (lf 13503584177088205996110) (lf 13503584177088205996110))) (node (node (lf 101715631349897) (lf 109961364504600) (lf 101715631349897) (lf 101715631349897)) (node (lf 8855301943827363070096) (lf 9298275998224501112872) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 6510272597) (lf 6493992579054663139336) (lf 6510272597) (lf 6510272597)) (lf 2023655)) (node (node (lf 1302559) (lf 963886878154211412) (lf 1302559) (lf 1302559)) (node (lf 68723839311931) (lf 1080973874617516096) (lf 68723839311931) (lf 68723839311931)) (node (lf 105785658228184424395685918) (lf 7674638245168773726220) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 1148555360443547838))) (node (node (node (lf 10134560903) (lf 3326241) (lf 10134560903) (lf 10134560903)) (node (lf 8412526040113757855876) (lf 8855401009271242670104) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 9445602264933595545776) (lf 806234502648332300) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 893035) (lf 8191291205416773091360) (lf 893035) (lf 893035))) (node (node (lf 88520417976457) (lf 3309933) (lf 88520417976457) (lf 88520417976457)) (node (lf 97318390243469) (lf 6641602578033813061672) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966989007) (lf 1062958375723958342) (lf 14966989007) (lf 14966989007)) (node (lf 141303419347153) (lf 122058407919676) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 102814874558611) (lf 1008893187614048286) (lf 102814874558611) (lf 102814874558611)) (node (lf 1098979476296319140) (lf 9150449846254446313516) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 6241869851) (lf 8707709954294892953608) (lf 6241869851) (lf 6241869851)) (lf 16980599003)) (node (node (lf 14966841503) (lf 1135039057157390448) (lf 14966841503) (lf 14966841503)) (node (lf 95507501207548606221221916) (lf 9298239982621621616704) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 6510338141) (lf 114358605185036) (lf 6510338141) (lf 6510338141)) (lf 70926889525313))) (node (node (node (lf 92919001325703) (lf 3391803) (lf 92919001325703) (lf 92919001325703)) (node (lf 26940786647049) (lf 6641584557038233780252) (lf 26940786647049) (lf 26940786647049)) (node (lf 125358554316932) (lf 806234503587856410) (lf 125358554316932) (lf 125358554316932)) (node (lf 13429734148749317144620) (lf 8117360116132747804708) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 14161240211) (lf 3219847) (lf 14161240211) (lf 14161240211)) (node (lf 1564847) (lf 7084387486198430908456) (lf 1564847) (lf 1564847)) (node (lf 132505178546321) (lf 17181335680) (lf 132505178546321) (lf 132505178546321)) (node (lf 2056439) (lf 9445795924111591833670) (lf 2056439) (lf 2056439))) (node (node (lf 1946378253) (lf 864785696119324716) (lf 1946378253) (lf 1946378253)) (node (lf 2023575) (lf 9150611975841031946284) (lf 2023575) (lf 2023575)) (node (lf 68725718556701) (lf 8707863076682223829000) (lf 68725718556701) (lf 68725718556701)) (lf 114852675792889672658419772)) (node (node (lf 88521357631641) (lf 8855148807692109463576) (lf 88521357631641) (lf 88521357631641)) (node (lf 139100905971869) (lf 1144046260170244208) (lf 139100905971869) (lf 139100905971869)) (node (lf 8657838161) (lf 7674584209669826576410) (lf 8657838161) (lf 8657838161)) (lf 141304224751857)))) (node (node (node (node (lf 548883) (lf 3227913) (lf 548883) (lf 548883)) (node (lf 8265006124671624773784) (lf 7895981166252251250712) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 12819325103) (lf 9372081019704308629600) (lf 12819325103) (lf 12819325103)) (node (lf 6913040483) (lf 9445669799132769419290) (lf 6913040483) (lf 6913040483))) (node (node (lf 95118293049477) (lf 3293515) (lf 95118293049477) (lf 95118293049477)) (node (lf 15772016803) (lf 9150449837458353291292) (lf 15772016803) (lf 15772016803)) (node (lf 745539) (lf 806241101328810020) (lf 745539) (lf 745539)) (node (lf 9298226494919463764140) (lf 129753378816036) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 14429642887) (lf 1080956277062172683) (lf 14429642887) (lf 14429642887)) (node (lf 132503030849681) (lf 8855401018067335692328) (lf 132503030849681) (lf 132503030849681)) (node (lf 1761367) (lf 8191047997842755108872) (lf 1761367) (lf 1761367)) (lf 16712114357)) (node (node (lf 121506572230797) (lf 1008911879311720512) (lf 121506572230797) (lf 121506572230797)) (node (lf 11585104751533025091634) (lf 8855446060660679245876) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 9298154428528259072156) (lf 87970325725196) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 9335178535360133824700))) (node (node (node (lf 9463472261) (lf 3162395) (lf 9463472261) (lf 9463472261)) (node (lf 88255274414894044227608580) (lf 7896071238244798824472) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 141300197744829) (lf 1112497968739041288) (lf 141300197744829) (lf 141300197744829)) (node (lf 15906676901) (lf 96767761055776) (lf 15906676901) (lf 15906676901))) (node (node (lf 113261375897744) (lf 3211615) (lf 113261375897744) (lf 113261375897744)) (node (lf 59926403915789) (lf 9372062967922403770396) (lf 59926403915789) (lf 59926403915789)) (node (lf 1679501) (lf 1062947930162167856) (lf 1679501) (lf 1679501)) (node (lf 13503584177087937364014) (lf 8707854091473201627184) (lf 13503584177087937364014) (lf 13503584177087937364014))) (node (node (lf 101165338640520) (lf 1080947483117223960) (lf 101165338640520) (lf 101165338640520)) (node (lf 1482931) (lf 7084360466799689891884) (lf 1482931) (lf 1482931)) (node (lf 6510272537) (lf 8191093033839028895752) (lf 6510272537) (lf 6510272537)) (lf 141303956283577)) (node (node (lf 10551960982613844549654) (lf 1008923973939626070) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 33539064438813) (lf 8265105220901695832128) (lf 33539064438813) (lf 33539064438813)) (node (lf 140202833862871) (lf 8707655913298387664908) (lf 140202833862871) (lf 140202833862871)) (lf 70927023841377))) (node (node (node (lf 1368199) (lf 3178801) (lf 1368199) (lf 1368199)) (node (lf 11745435815) (lf 8486511163792654336024) (lf 11745435815) (lf 11745435815)) (node (lf 9445602263833815416992) (lf 891811141905858572) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 15906726115) (lf 8191345248612301635616) (lf 15906726115) (lf 15906726115))) (node (node (lf 114909770817677) (lf 3285391) (lf 114909770817677) (lf 114909770817677)) (node (lf 103915460010125) (lf 8264916056523206393896) (lf 103915460010125) (lf 103915460010125)) (node (lf 1827023) (lf 1112511167710609488) (lf 1827023) (lf 1827023)) (node (lf 140753663525072) (lf 8191291226307494019142) (lf 140753663525072) (lf 140753663525072))) (node (node (lf 120409073901723) (lf 810740301567524904) (lf 120409073901723) (lf 120409073901723)) (node (lf 1564857) (lf 7896161321232462676012) (lf 1564857) (lf 1564857)) (node (lf 14967087323) (lf 108860778528776) (lf 14967087323) (lf 14967087323)) (lf 17114816699)) (node (node (lf 35736342749213) (lf 1144052853481914492) (lf 35736342749213) (lf 35736342749213)) (node (lf 106115557187741) (lf 9372081002112122585152) (lf 106115557187741) (lf 106115557187741)) (node (lf 6510338129) (lf 120955675049996) (lf 6510338129) (lf 6510338129)) (lf 70926620958785))) (node (node (node (lf 110512261111941) (lf 3195197) (lf 110512261111941) (lf 110512261111941)) (node (lf 101716705222821) (lf 9371702679952213475356) (lf 101716705222821) (lf 101716705222821)) (node (lf 12027736546106338197510) (lf 936847139119169562) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 132507057873125) (lf 7305757420083579682852) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 5704687641) (lf 3441021) (lf 5704687641) (lf 5704687641)) (node (lf 35737416622121) (lf 8265006128515753967656) (lf 35737416622121) (lf 35737416622121)) (node (lf 8855378520966094717072) (lf 6493884492663606050824) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 2056419) (lf 9445723872015111913552) (lf 2056419) (lf 2056419))) (node (node (lf 51129237069837) (lf 1035922481959714860) (lf 51129237069837) (lf 51129237069837)) (node (lf 8120639541) (lf 9372026947921477763116) (lf 8120639541) (lf 8120639541)) (node (lf 12839492372788973043740) (lf 5903651734897633214476) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 141304224768237)) (node (node (lf 123705863954585) (lf 7084306412609045069848) (lf 123705863954585) (lf 123705863954585)) (node (lf 9298023808194401697948) (lf 8855446078252865290324) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 123710025212113) (lf 7305703371390492999706) (lf 123710025212113) (lf 123710025212113)) (lf 141304224686273)))) (node (node (node (node (lf 1335429) (lf 3178765) (lf 1335429) (lf 1335429)) (node (lf 1335331) (lf 9150359763266782461976) (lf 1335331) (lf 1335331)) (node (lf 17114325167) (lf 9372081032898448162936) (lf 17114325167) (lf 17114325167)) (node (lf 15772475619) (lf 129752707727386) (lf 15772475619) (lf 15772475619))) (node (node (lf 918828892453707908) (lf 3260753) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 128655344124076) (lf 1080973872201596956) (lf 128655344124076) (lf 128655344124076)) (node (lf 1794253) (lf 936847139790258212) (lf 1794253) (lf 1794253)) (node (lf 7584178223) (lf 8707709976285125509168) (lf 7584178223) (lf 7584178223))) (node (node (lf 204823) (lf 1144046255204073539) (lf 204823) (lf 204823)) (node (lf 132503030833297) (lf 8855446054063609479208) (lf 132503030833297) (lf 132503030833297)) (node (lf 122609976631447) (lf 6493974564656153624584) (lf 122609976631447) (lf 122609976631447)) (lf 16443547861)) (node (node (lf 121508719763613) (lf 1135012668878323776) (lf 121508719763613) (lf 121508719763613)) (node (lf 16845873339) (lf 9372026952319524274228) (lf 16845873339) (lf 16845873339)) (node (lf 53332690001951) (lf 7305649320498383061004) (lf 53332690001951) (lf 53332690001951)) (lf 115457138711704186634616894))) (node (node (node (lf 1155205) (lf 3326235) (lf 1155205) (lf 1155205)) (node (lf 125906229469349) (lf 1008916277895102488) (lf 125906229469349) (lf 125906229469349)) (node (lf 106115557105825) (lf 990866692798906376) (lf 106115557105825) (lf 106115557105825)) (node (lf 6913024071) (lf 103364830920736) (lf 6913024071) (lf 6913024071))) (node (node (lf 11879456909) (lf 3342687) (lf 11879456909) (lf 11879456909)) (node (lf 11879686285) (lf 7895981169550786134046) (lf 11879686285) (lf 11879686285)) (node (lf 1695823) (lf 1062952878165819452) (lf 1695823) (lf 1695823)) (node (lf 7584194609) (lf 140749300564016) (lf 7584194609) (lf 7584194609))) (node (node (lf 32437673631771) (lf 774704907478728732) (lf 32437673631771) (lf 32437673631771)) (node (lf 1482805) (lf 9297969755648862617644) (lf 1482805) (lf 1482805)) (node (lf 8120868889) (lf 7674638242969750470664) (lf 8120868889) (lf 8120868889)) (lf 136905708437688)) (node (node (lf 10805829783) (lf 1135024763506229334) (lf 10805829783) (lf 10805829783)) (node (lf 35738221977629) (lf 9298122889031309770816) (lf 35738221977629) (lf 35738221977629)) (node (lf 140202699579551) (lf 7674737324360576057356) (lf 140202699579551) (lf 140202699579551)) (lf 70927023808577))) (node (node (node (lf 1122313) (lf 3375413) (lf 1122313) (lf 1122313)) (node (lf 15503515811) (lf 9371954879332323426328) (lf 15503515811) (lf 15503515811)) (node (lf 15369609417) (lf 936825696293617676) (lf 15369609417) (lf 15369609417)) (node (lf 2056427) (lf 122056528871456) (lf 2056427) (lf 2056427))) (node (node (lf 114910844690577) (lf 3424627) (lf 114910844690577) (lf 114910844690577)) (node (lf 8707709976289488437388) (lf 7895990182247599030312) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 184725470322766) (lf 1112518864292118608) (lf 184725470322766) (lf 184725470322766)) (node (lf 140753663295664) (lf 120959567364166) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 981886983952629915) (lf 954855489643642920) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1564851) (lf 8265105209906579554348) (lf 1564851) (lf 1564851)) (node (lf 14967070931) (lf 8191291192222633558024) (lf 14967070931) (lf 14967070931)) (lf 2072701)) (node (node (lf 53330676293663) (lf 6641530511643681980440) (lf 53330676293663) (lf 53330676293663)) (node (lf 139100906021021) (lf 1117010368754810966) (lf 139100906021021) (lf 139100906021021)) (node (lf 53332689952801) (lf 140746884644876) (lf 53332689952801) (lf 53332689952801)) (lf 141304359002353))) (node (node (node (lf 6198790635083801870468) (lf 3375425) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 6789194545579406164104) (lf 8855211860285916020764) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 963883583378350214) (lf 12013748250) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 130307900350637) (lf 7674737337554715590692) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 10182981059645553180690) (lf 3441023) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 62126769446953) (lf 9371810772940340330536) (lf 62126769446953) (lf 62126769446953)) (node (lf 14295916691) (lf 8117197971152999383048) (lf 14295916691) (lf 14295916691)) (node (lf 1859763) (lf 129756331606096) (lf 1859763) (lf 1859763))) (node (node (lf 6241394717) (lf 864786795630952494) (lf 6241394717) (lf 6241394717)) (node (lf 8120639513) (lf 8264979113515059462196) (lf 8120639513) (lf 8120639513)) (node (lf 123709890977949) (lf 7305604284502109274124) (lf 123709890977949) (lf 123709890977949)) (lf 141304224719085)) (node (node (lf 88521223381137) (lf 8264898033328603856920) (lf 88521223381137) (lf 88521223381137)) (node (lf 4362592303) (lf 9150593984532266614870) (lf 4362592303) (lf 4362592303)) (node (lf 123710025113761) (lf 96767358402586) (lf 123710025113761) (lf 123710025113761)) (lf 141303419248833))))) (node (node (node (node (node (lf 548869) (lf 9482770504547611443392) (lf 548869) (lf 548869)) (node (lf 123708011454621) (lf 9297915701458217795608) (lf 123708011454621) (lf 123708011454621)) (node (lf 4228243487) (lf 9372026971011221946454) (lf 4228243487) (lf 4228243487)) (node (lf 141302345375905) (lf 8191246166121964421146) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 221195) (lf 3227975) (lf 221195) (lf 221195)) (node (lf 828759099802157192) (lf 9297969746852769595420) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 13490512009) (lf 891811143248035872) (lf 13490512009) (lf 13490512009)) (node (lf 139104396091565) (lf 8117504231320823922724) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10671562903) (lf 123154966773827) (lf 10671562903) (lf 10671562903)) (node (lf 11216124835161333678120) (lf 1144024267790204968) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 1744981) (lf 5903651732698609958920) (lf 1744981) (lf 1744981)) (node (lf 8121131061) (lf 129757136912476) (lf 8121131061) (lf 8121131061))) (node (node (lf 6241361933) (lf 1135006071808557108) (lf 6241361933) (lf 6241361933)) (node (lf 12953526441) (lf 8855301945472603127860) (lf 12953526441) (lf 12953526441)) (node (lf 123709890928797) (lf 6051252709085342334988) (lf 123709890928797) (lf 123709890928797)) (lf 139104664527069))) (node (node (node (lf 1089541) (lf 3326221) (lf 1089541) (lf 1089541)) (node (lf 1859747) (lf 7896017195049270280216) (lf 1859747) (lf 1859747)) (node (lf 70922862567473) (lf 806241099449761800) (lf 70922862567473) (lf 70922862567473)) (node (lf 64328745918501) (lf 8117306070738196004896) (lf 64328745918501) (lf 64328745918501))) (node (node (lf 13892968593) (lf 3178845) (lf 13892968593) (lf 13892968593)) (node (lf 26941055082509) (lf 9371954881531346681884) (lf 26941055082509) (lf 26941055082509)) (node (lf 128657491869900) (lf 11006828580) (lf 128657491869900) (lf 128657491869900)) (node (lf 7181492271) (lf 8707755012281399296048) (lf 7181492271) (lf 7181492271))) (node (node (lf 2214797321) (lf 810731505474502680) (lf 2214797321) (lf 2214797321)) (node (lf 8855234388183685070992) (lf 9150666016837537234984) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1108003719927611542) (lf 8191075019440519381000) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 974951)) (node (node (lf 8117414157133615939724) (lf 136352864796792) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 35738222026805) (lf 8855446063959214129210) (lf 35738222026805) (lf 35738222026805)) (node (lf 105785658228184424664186958) (lf 8707601870102859120652) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 1153061709118619838))) (node (node (node (lf 4764803079) (lf 3211553) (lf 4764803079) (lf 4764803079)) (node (lf 8412490009117514285188) (lf 8855392002071987912728) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 141300197695649) (lf 1153057303420731400) (lf 141300197695649) (lf 141300197695649)) (node (lf 135255433986214) (lf 8707755003485306273824) (lf 135255433986214) (lf 135255433986214))) (node (node (lf 11879587985) (lf 3195245) (lf 11879587985) (lf 11879587985)) (node (lf 12684992653) (lf 7896161313535881281566) (lf 12684992653) (lf 12684992653)) (node (lf 647239) (lf 13289021510) (lf 647239) (lf 647239)) (node (lf 70926084186161) (lf 8707755018878469062716) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 85232590957988797898440714) (lf 1134992877669023772) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 846777897163571364) (lf 7822284272944942678060) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 6376104027) (lf 7305757404690416893960) (lf 6376104027) (lf 6376104027)) (lf 8523833403)) (node (node (lf 12819095707) (lf 1144037460319125600) (lf 12819095707) (lf 12819095707)) (node (lf 33538661785629) (lf 9298167925027583557696) (lf 33538661785629) (lf 33538661785629)) (node (lf 9371954918370892693662) (lf 9445624755439914237964) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 70926889590881))) (node (node (node (lf 9740061028098481635332) (lf 3408183) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1384489) (lf 6198817663272125448220) (lf 1384489) (lf 1384489)) (node (lf 116561924391044) (lf 16577036300) (lf 116561924391044) (lf 116561924391044)) (node (lf 62129722662957) (lf 6936768495413189017636) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 679955) (lf 3424633) (lf 679955) (lf 679955)) (node (lf 11879702695) (lf 900818892795314216) (lf 11879702695) (lf 11879702695)) (node (lf 123709085556881) (lf 16577708126) (lf 123709085556881) (lf 123709085556881)) (node (lf 2007267) (lf 9445732873716808532038) (lf 2007267) (lf 2007267))) (node (node (lf 18143888236557) (lf 1144006673993547816) (lf 18143888236557) (lf 18143888236557)) (node (lf 2023615) (lf 8855446056262632734764) (lf 2023615) (lf 2023615)) (node (lf 9224371956933029675162) (lf 120955406614536) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 68727329366109)) (node (node (lf 10625756967207516225564) (lf 9371648634557661675544) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 139101174472861) (lf 1144037464077221984) (lf 139101174472861) (lf 139101174472861)) (node (lf 70925010313297) (lf 87971265249306) (lf 70925010313297) (lf 70925010313297)) (lf 141304358904033)))) (node (node (node (node (lf 548871) (lf 3383707) (lf 548871) (lf 548871)) (node (lf 123708011454609) (lf 7084324427007554584600) (lf 123708011454609) (lf 123708011454609)) (node (lf 12953575599) (lf 9372026976508780085344) (lf 12953575599) (lf 12953575599)) (node (lf 9445746397716005126304) (lf 8191291202118238208026) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 1206988891270258698) (lf 3195211) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 12550774947) (lf 7896071240443822080028) (lf 12550774947) (lf 12550774947)) (node (lf 745551) (lf 12013797408) (lf 745551) (lf 745551)) (node (lf 9298240007368016167084) (lf 120957285662756) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 14429642899) (lf 1008889885857349643) (lf 14429642899) (lf 14429642899)) (node (lf 132503030849709) (lf 9150539916047970631720) (lf 132503030849709) (lf 132503030849709)) (node (lf 14832804051) (lf 7305604282303086018568) (lf 14832804051) (lf 14832804051)) (node (lf 16980582645) (lf 140753327095916) (lf 16980582645) (lf 16980582645))) (node (node (lf 103914654638235) (lf 109964048859200) (lf 103914654638235) (lf 103914654638235)) (node (lf 16711622825) (lf 8855392017465150701620) (lf 16711622825) (lf 16711622825)) (node (lf 8265136760400524181660) (lf 7674566187574735667212) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 9445872513900345131228))) (node (node (node (lf 106501) (lf 3277077) (lf 106501) (lf 106501)) (node (lf 55528894341157) (lf 8264979098121896673304) (lf 55528894341157) (lf 55528894341157)) (node (lf 96718788228421268288241712) (lf 1112492471180820488) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 15369789605) (lf 7674638256163890004000) (lf 15369789605) (lf 15369789605))) (node (node (lf 95668115996806) (lf 3293533) (lf 95668115996806) (lf 95668115996806)) (node (lf 59926672416781) (lf 9298239962830412316700) (lf 59926672416781) (lf 59926672416781)) (node (lf 14027432077) (lf 1112503468981616688) (lf 14027432077) (lf 14027432077)) (node (lf 13503584177088205996078) (lf 8707800048277673082928) (lf 13503584177088205996078) (lf 13503584177088205996078))) (node (node (lf 828750302635278472) (lf 954846693550620696) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 434227) (lf 9372062974519473537064) (lf 434227) (lf 434227)) (node (lf 8120885333) (lf 6936714436824497684488) (lf 8120885333) (lf 8120885333)) (lf 2023639)) (node (node (lf 18144022454295) (lf 1008922874427998292) (lf 18144022454295) (lf 18144022454295)) (node (lf 33539064504365) (lf 7896161332227578953792) (lf 33539064504365) (lf 33539064504365)) (node (lf 123710025195735) (lf 8117360102938608271372) (lf 123710025195735) (lf 123710025195735)) (lf 2105473))) (node (node (node (lf 11208302727) (lf 3195173) (lf 11208302727) (lf 11208302727)) (node (lf 3154452519) (lf 9150548914451132366872) (lf 3154452519) (lf 3154452519)) (node (lf 9445602264933595545760) (lf 806241099718197260) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7315742819) (lf 114359947362336) (lf 7315742819) (lf 7315742819))) (node (node (lf 97316510998665) (lf 3342701) (lf 97316510998665) (lf 97316510998665)) (node (lf 130304007577765) (lf 7084324435803647606824) (lf 130304007577765) (lf 130304007577765)) (node (lf 1712335) (lf 1112518863621029958) (lf 1712335) (lf 1712335)) (node (lf 141303419347121) (lf 129754989428796) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 120409073885339) (lf 1080950781652107294) (lf 120409073885339) (lf 120409073885339)) (node (lf 1098981675319574692) (lf 9298023798844391161900) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 6376087635) (lf 7674737322161552801800) (lf 6376087635) (lf 6376087635)) (lf 16980598971)) (node (node (lf 8191210140627843104918) (lf 1144046256412147824) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 95509714830349899919622172) (lf 9372026958916594040896) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 53332690051153) (lf 8707800028486463782924) (lf 53332690051153) (lf 53332690051153)) (lf 70926889394241))) (node (node (node (lf 110512261111943) (lf 3440955) (lf 110512261111943) (lf 110512261111943)) (node (lf 97318121824421) (lf 7084306414808068325404) (lf 97318121824421) (lf 97318121824421)) (node (lf 1630279) (lf 1112479278249050138) (lf 1630279) (lf 1630279)) (node (lf 13429788193594314407980) (lf 8191147092427720228900) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 945853788618670227) (lf 3375485) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1450033) (lf 8264979106917989695528) (lf 1450033) (lf 1450033)) (node (lf 132506252353681) (lf 17181892736) (lf 132506252353681) (lf 132506252353681)) (node (lf 2023651) (lf 8191345275000580702288) (lf 2023651) (lf 2023651))) (node (node (lf 4093878299) (lf 109962706681900) (lf 4093878299) (lf 4093878299)) (node (lf 9076653869361316282518) (lf 9371972904725949218860) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 12839492374438441861204) (lf 9445732839631948070920) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 114852675792889672658288700)) (node (node (lf 106113677910173) (lf 6346436649659320827928) (lf 106113677910173) (lf 106113677910173)) (node (lf 139100905906333) (lf 8265105231896812109908) (lf 139100905906333) (lf 139100905906333)) (node (lf 6510223393) (lf 8117306067439661121562) (lf 6510223393) (lf 6510223393)) (lf 141304224751841)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260681) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8265006124671624773776) (lf 8264916047727113371672) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 12819325087) (lf 9298276037806919712880) (lf 12819325087) (lf 12819325087)) (node (lf 15504023779) (lf 120956614574106) (lf 15504023779) (lf 15504023779))) (node (node (lf 918820095555379332) (lf 3178833) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 15772115119) (lf 954873082634993692) (lf 15772115119) (lf 15772115119)) (node (lf 876635) (lf 846775147242684452) (lf 876635) (lf 876635)) (node (lf 9298240007367613317292) (lf 140748495257636) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 7895918115861830975622) (lf 1080956277062393896) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 106114751766697) (lf 9150548923247225389096) (lf 106114751766697) (lf 106114751766697)) (node (lf 5839151175) (lf 84671522357256) (lf 5839151175) (lf 5839151175)) (lf 16980549861)) (node (node (lf 121508719730843) (lf 1035933477075992640) (lf 121508719730843) (lf 121508719730843)) (node (lf 12819341499) (lf 9298167918430513791028) (lf 12819341499) (lf 12819341499)) (node (lf 9298167940976408625308) (lf 8707583855704349605900) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 9445872510601273245884))) (node (node (node (lf 11074084997) (lf 3195163) (lf 11074084997) (lf 11074084997)) (node (lf 125905424130211) (lf 8265006119719660945432) (lf 125905424130211) (lf 125905424130211)) (node (lf 106115691323553) (lf 936847137911209992) (lf 106115691323553) (lf 106115691323553)) (node (lf 16443547813) (lf 8707655924293503942688) (lf 16443547813) (lf 16443547813))) (node (node (lf 113261375897734) (lf 3244383) (lf 113261375897734) (lf 113261375897734)) (node (lf 59927477723149) (lf 9372080982320913285148) (lf 59927477723149) (lf 59927477723149)) (node (lf 15906611405) (lf 891816092325429308) (lf 15906611405) (lf 15906611405)) (node (lf 1974385) (lf 122057602613296) (lf 1974385) (lf 1974385))) (node (node (lf 828750302635278472) (lf 1116976280136253464) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1532083) (lf 8264952087519248678956) (lf 1532083) (lf 1532083)) (node (lf 8120885273) (lf 90169080578056) (lf 8120885273) (lf 8120885273)) (lf 140754200477940)) (node (node (lf 10551960982613777399830) (lf 1035945571703898198) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 68723570860077) (lf 8486466149786613104704) (lf 68723570860077) (lf 68723570860077)) (node (lf 123710025162911) (lf 7305757406889440149516) (lf 123710025162911) (lf 123710025162911)) (lf 70927023841345))) (node (node (node (lf 1630343) (lf 3211569) (lf 1630343) (lf 1630343)) (node (lf 11342766215) (lf 8855446045267516456984) (lf 11342766215) (lf 11342766215)) (node (lf 581699) (lf 1112497969007476748) (lf 581699) (lf 581699)) (node (lf 16846266603) (lf 120957017227296) (lf 16846266603) (lf 16846266603))) (node (node (lf 114910844559501) (lf 3309935) (lf 114910844559501) (lf 114910844559501)) (node (lf 130304812884133) (lf 8855211866882985787432) (lf 130304812884133) (lf 130304812884133)) (node (lf 1712209) (lf 13960110160) (lf 1712209) (lf 1712209)) (node (lf 140753663525040) (lf 114362497499206) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 120409073868947) (lf 837761899331797032) (lf 120409073868947) (lf 120409073868947)) (node (lf 1515687) (lf 8265096202707324796972) (lf 1515687) (lf 1515687)) (node (lf 14832853203) (lf 8707754990291166740488) (lf 14832853203) (lf 14832853203)) (lf 16846250171)) (node (node (lf 53328528793629) (lf 5829873772398985314328) (lf 53328528793629) (lf 53328528793629)) (node (lf 139101174472891) (lf 1080980472224153684) (lf 139101174472891) (lf 139101174472891)) (node (lf 8657838175) (lf 8707854071681992327180) (lf 8657838175) (lf 8657838175)) (lf 70926084087873))) (node (node (node (lf 110511187435657) (lf 3277117) (lf 110511187435657) (lf 110511187435657)) (node (lf 97318121808009) (lf 6641602571436743295004) (lf 97318121808009) (lf 97318121808009)) (node (lf 118210990497927) (lf 1112503467505221658) (lf 118210990497927) (lf 118210990497927)) (node (lf 139104396091627) (lf 8117414159328276348964) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 5704687645) (lf 3539325) (lf 5704687645) (lf 5704687645)) (node (lf 35737416605737) (lf 8855301938875533361192) (lf 35737416605737) (lf 35737416605737)) (node (lf 8855446076609906966672) (lf 6936606350433440595976) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 2056403) (lf 122059750096976) (lf 2056403) (lf 2056403))) (node (node (lf 51131384569883) (lf 1080958478233501740) (lf 51131384569883) (lf 51131384569883)) (node (lf 4362543145) (lf 9372062976718496792620) (lf 4362543145) (lf 4362543145)) (node (lf 12839492374438441811996) (lf 6051225687487578062860) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 139105067180253)) (node (node (lf 106113677910161) (lf 900812294651707416) (lf 106113677910161) (lf 106113677910161)) (node (lf 9298023808194401632412) (lf 9150593983432754987092) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 141302345490653) (lf 7674638252865355120666) (lf 141302345490653) (lf 141302345490653)) (lf 141303956250849)))) (node (node (node (node (lf 1204359) (lf 3195149) (lf 1204359) (lf 1204359)) (node (lf 11208532131) (lf 9297933715856727310360) (lf 11208532131) (lf 11208532131)) (node (lf 17114325151) (lf 806221308240166920) (lf 17114325151) (lf 17114325151)) (node (lf 15504007331) (lf 140747824168986) (lf 15504007331) (lf 15504007331))) (node (node (lf 10671497351) (lf 3293521) (lf 10671497351) (lf 10671497351)) (node (lf 128655344107682) (lf 8855401011470265925660) (lf 128655344107682) (lf 128655344107682)) (node (lf 1925325) (lf 936838890433151012) (lf 1925325) (lf 1925325)) (node (lf 8523751527) (lf 7674737344151785357360) (lf 8523751527) (lf 8523751527))) (node (node (lf 2214797335) (lf 702645114417414168) (lf 2214797335) (lf 2214797335)) (node (lf 106114751733905) (lf 9150593959243499175976) (lf 106114751733905) (lf 106114751733905)) (node (lf 118211661586583) (lf 6936696422425988169736) (lf 118211661586583) (lf 118211661586583)) (lf 16443547829)) (node (node (lf 121508719730829) (lf 1144019868133081152) (lf 121508719730829) (lf 121508719730829)) (node (lf 12819325083) (lf 7896071256936496496698) (lf 12819325083) (lf 12819325083)) (node (lf 69825498701855) (lf 7674584201973245181964) (lf 69825498701855) (lf 69825498701855)) (lf 141304358985951))) (node (node (node (lf 1351813) (lf 3408159) (lf 1351813) (lf 1351813)) (node (lf 125905424130181) (lf 1080973871933161496) (lf 125905424130181) (lf 125905424130181)) (node (lf 141300197728433) (lf 999897532694511624) (lf 141300197728433) (lf 141300197728433)) (node (lf 13208400238163494748198) (lf 7674737335355692335136) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 14026940557) (lf 3514795) (lf 14026940557) (lf 14026940557)) (node (lf 15906250925) (lf 8264916051025648255006) (lf 15906250925) (lf 15906250925)) (node (lf 5436465223) (lf 936857586157355078) (lf 5436465223) (lf 5436465223)) (node (lf 8657969233) (lf 7674737350748855124028) (lf 8657969233) (lf 8657969233))) (node (node (lf 50031738740763) (lf 864776900026302492) (lf 50031738740763) (lf 50031738740763)) (node (lf 4094074917) (lf 9371756731943835041836) (lf 4094074917) (lf 4094074917)) (node (lf 8120967193) (lf 8117360100739585015816) (lf 8120967193) (lf 8120967193)) (lf 140754200477880)) (node (node (lf 12819112095) (lf 1144031962760986710) (lf 12819112095) (lf 12819112095)) (node (lf 68723839311925) (lf 9371909865326282195008) (lf 68723839311925) (lf 68723839311925)) (node (lf 9371954918371161194702) (lf 8117459182130410602508) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 70927023743073))) (node (node (node (lf 22541666164743) (lf 3391797) (lf 22541666164743) (lf 22541666164743)) (node (lf 11745419399) (lf 8855464059666025971736) (lf 11745419399) (lf 11745419399)) (node (lf 15369674953) (lf 1112503466565697548) (lf 15369674953) (lf 15369674953)) (node (lf 1941613) (lf 8707863089876363362336) (lf 1941613) (lf 1941613))) (node (node (lf 7674638256168252833928) (lf 3539315) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1433647) (lf 8264925063722461151272) (lf 1433647) (lf 1433647)) (node (lf 1513271053890756686) (lf 1153057308252569680) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 1007733) (lf 8707854103567829532742) (lf 1007733) (lf 1007733))) (node (node (lf 981886983818403986) (lf 963862688898400296) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1466535) (lf 8855401020266358947884) (lf 1466535) (lf 1466535)) (node (lf 16846151899) (lf 114358336749576) (lf 16846151899) (lf 16846151899)) (lf 68727732019293)) (node (node (lf 35736342732825) (lf 7084252369413516525592) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115557138605) (lf 1144031966519083094) (lf 106115557138605) (lf 106115557138605)) (node (lf 70925010329633) (lf 6936696432321592819738) (lf 70925010329633) (lf 70925010329633)) (lf 141304359002337))) (node (node (node (lf 7379382255801213173892) (lf 3408193) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 828759099802173604) (lf 6862999529118679597084) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1035941177416278150) (lf 16577151002) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 139104127639725) (lf 8117459195324550135844) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10182981059645284696068) (lf 3539327) (lf 10182981059645284696068) (lf 10182981059645284696068)) (node (lf 11215908654132681343016) (lf 1008916278968844328) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14698602707) (lf 8190984947447971807240) (lf 14698602707) (lf 14698602707)) (node (lf 1728691) (lf 140751448047696) (lf 1728691) (lf 1728691))) (node (node (lf 33537319477261) (lf 837768496401563700) (lf 33537319477261) (lf 33537319477261)) (node (lf 12953526453) (lf 8855274923874838855732) (lf 12953526453) (lf 12953526453)) (node (lf 139103053766869) (lf 7674539165976971395084) (lf 139103053766869) (lf 139103053766869)) (lf 141304224719069)) (node (node (lf 106113677893785) (lf 8412471985918548705304) (lf 106113677893785) (lf 106113677893785)) (node (lf 4362592287) (lf 9371954913417183887446) (lf 4362592287) (lf 4362592287)) (node (lf 141302345490593) (lf 7305757414586021543962) (lf 141302345490593) (lf 141302345490593)) (lf 9482770506747171700960))))))
set_option maxRecDepth 524288 in
private def p35596 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x41444635063897a124443b866f1db202fc05880b500320b7c792830510ae23b443a83d305860cfc7424877918e232c47688d510ae21dc1828309079e0b7c1368393016a02dc05f80211cfa0b0c14c505d8bf613da7facff520ba38e40bc8db6a0bb06140bd8d8c9feb124c2488ff51d8e36dc1578ff69feb130c248905f1fea109482e81ad20ca36f46e2866f118e23b4423885703c60c1416f812720c633e2832d05f1fea109426184930922023c412881f117623b4466885b108e19bc18281e31db20b7c0938d5720c7012c0628f20a0bb417c82e506191aa21da82fc2ad0556371282ec4bd0926124481088ed10ae3fd4212830505be02dc025905d19f23fdc6ab505d9b8640c47744ff5892640947fa8d8ca0b721ec413504b835a412a816c4932059416601080b2a0af124c2478fb6a0ab0b0c04e484b91aa212a829c4bd0922382c687866f009602e446380b320a323b416f88570609413e47688a8a09b04840f1504b8bde079a824c0530a4d411e05d9027208b006405850438bde138a820c8cb1e9615ca81fc2c3048540f62aa85c4a0431244463866f204140ee2aa85f70b8940e62f984e2a06f012c05c80b0a06b060c2b9503380960304058503180524062817c5ed09c540866e284bd0926207c810808f009605fc05880c11c8d40b60bf808ea05715840ad5029904e21ec45084e2a047124477290231d85409e25c80bb0336025a812c4911c8e38e4811c2ad0cdd408640f88c7092219bc6ab8dc5203f00a4046501d89c60c2480dcfeb113d40662488ffaa02f1cbc39585c8a02b1cbc39585bea027073420e80b6a0230884012500f86be1bf4321500d8286002c032500b80520192804c39b02b9401e0e081c91bc140160b38fdf01ca3eca41dc8d51075400e11082a0a0030144243847e9fff0b047fec221048d3ed646288cd11d622ec41a88251f693fee7f7808c9ff31da415b818b1fef19bc7facf27011d3fce7ea88ae887710ec223836e9fe30cec19c80249fdf3c9c3374fed8bc217bc72a4feb9176216a7f4c1c10b813f9e45088b109b6123c2b84fe59fca3f9c2ea85e11e093f9e7f28ef50b9a3bea7f2c5d70bda178c7774fe3897602727f0c4b71e8d3f7e042802f02f2022a7eec08100fe0e340994fdb837a06fc1b74fd9807211a27ebc02f01223c9c3364fd5917623327e9c4b50139171e1c681368b87171c25085c29fa3128c25285c09f9f043c2924f9b8e5610647cd47a98e561ea21c7c38f05093f3619a838306953f2e2fc85929f9302347e3c4db1f8b209c43d88a09f87238440a4f678e523d9a39fc7290e7d3f06283858c9f7f23b44634fbd86ca114a7ddc20708a13ee610184509f6f03940a14fb5811600140a14fb382863ca440e4fb189f2149a7d7c8b311d6225a430c8e910c1341e0ba8d068e771ca41c7873a8e731ca439c4fad8e521cea431c7170d021e3a406c80d10c53eae39587490f493ea619a83e106fe1c6c1a546458e5a1912473c8e911cd3e9e7388e79055636921a7c335069d3e963a4879090bf217c4724fa382e235d27d0c1e5103e3e7e47688469f3b385c6ea81671cad23663948715070a1ce2407c80f11b21b82322c6170c89217e479885e9f371d543d44865901e21941a84f9984c2191a7cbc7490e013e5638f834c9f271cac20e87aa9f230cdc39587550e010d2619a8348869b0cd41a64f8f8e8a0e5619883949f1b1d243d34f8b8cb23e26110829a9f0f041409a4f85943a14e45094667942e295c3338a5295db087c132482f91aa20ba3cbc55b02b50d1e19a83468f271e5c372879294df29bc57283b115d93e0e397810b09f214927c0c7290e22293a7bec7170f2a3d7637a863891f31ca47be44338e321e521fec3fd08660d4447c887c8c3f1ca47ae44558e5a097430f864282731b9437b8512826304e41ac813088a311541aa845095f32bf457a87bb15f13dfe3c088090b1a3df61c787130e793dee5e48c0f0fa6304a7bcc35506c60a0a7bbcbcb182e1edc60c4f7583363dce01e80969ee31fac20987a89edf0e341424f6d80763c92222c38903e604da21cc44508720dba7b5c2d9097600ec04c4f6986c611327b3c38b0e7d3c6e01e8f1a9ec71ca47b14f65807a12d404c4f63871e1cfa52cca5906ca1eaa7b0c387071a08627acc2cd0131296639585250dee1e92143c2590c8d0a061408357050d293e1c7873c94933d645248a4f0a5a29627afc3910e7d3d761c8873c9eb73d6c58b8b1f0a5a2c3a7adcf5b162214bc5854f5b8a6614e45844f599486292c2978a44948714cc29c8a429eaf098430b86429eab1c4439b4f5380620a9c0468f518606207c47688569e9f02c4059808100fe044c20d838d1e3d3d364118f4b91aa22b27a4c7170e013d1e32c84a69e8b089c3804f438da213da429c8bb10a53d0626784f4811b02140464f3f84da3cf602380648e771c3c39d4f3b85963c9279cc4cf1e6f0b940594f35810201fc799c38d04fd3cc647988da910723ac4414f2f8d7a19b242ec34106a2217447cc8f910c93cb609081e49e5704ac1b74f2991d620d2793c8cd11762092792c4af01313c8e410885191c22142790c4cf01653c7e396825906dd3c7620c8755074508fe11b823f00493c6e25a84689e330e240ff81329e2f0e2410481369e2b09643214f1382161492788c0590905) (ReplayFast.packedGroup 6 0x149c3f485bea06316fc3f4892aa05b12f442d8e44999f0494034c02b00d1124e25e885510ee1d742fa84ab0aaa1634249885b8aaa17d40e080c9102b405c2e0902d0161124e82f88770eba21542fa84ab0aaa16342c98163097a124c40a8e471b8a109404788251176216c18282df2062333c2aa85f50b8202dc816c4f92091205643b875d10aa17d425585550b2640c440a4e4984420922643c65b094d205643b876320be21542fa84ab0eba15542c9858d097a170464390651029216632e8ec2902b13e425e8555202e141c0b181a1205a1094249849105be0c1442b885911da2384463881f10562054336808f0c46392467c5065809603140584e49824200ac07d810301c2002c19e833f02c201846ce826704420a2c1224c87897a17d42aa85c109f2171480b84ab190e39243cf8511209b129c761c65b0e01215643b875d1d86130c76c904d055a1d8c42a8e38888b27942228a92a0af048482b906383c640ee41a88eb1089215676d85f7097215542c9819b1c7e10940ca8e0502c6163428384bd207606b482b883511d62154422830503c60b7c09090551a9d40ee0ca8e0501ca066c71f8163197e40dc81d8d4f1e3a048401580fb105a238442c830505be02d405b809300420a6282ac04b017202ca7e5c5551f95414e0f590519142213643d884c9f631cbc7d84ec390ee3b0c261904d9db21da4769504b884a079a761c8771d8612c471c905f0eba124c24785550bf2164c2c681630322141c2618dbd1c0a023c01780e5103a208447588e1106a20b40a383b3020140fe0708100a05b412405b4ec3a0be12f4828903f1b7a38fc76a902d02fe1094412881f117623b442d8847060a0b7c82580b300963b0c6a7503fa0be12f42608e431b821094816817f104a207c45d88ed10b6211c18282df207e02cc05a804b035a41346a9503f8982390c81f8dc0a0a312c482f88770eba0bbc25e855509863b646de8e3f0ec640b40bf84251db6209440f85f7117623b42c9885b108e0c1416f90511c7e02cc05a804b035a41346a75051897a037c0259031016d412e6de8e3f207f05fc17780df009612f4249904b1b7a38fc76a808f084a209440f88bb11da216c423830505be02dc0d6903ea097012c25e84930982390c8258dc09c73130c71c504b884a023c412881f117623b442d8847060a0b7c82580b6a06307240d050238956180c27950218ac20572806c2270541401e38787949fef00ec82a4fb585863e22763c22105313b0e2ec812703d53afe11082429c1706347fb809690eb23b443a4af395e60e9c57548cd8712112a456c5d10ae521de26184bd1c16233405d88771d7e12bc4568163012e006476180b0915b21dc70588cd09863afc76388ad1d87070476148ad817612f4248848f208e02c476080191e4a0a8c33788cb11aa22b47da48779c16233405d84c3097a21dc0b19007095e025c00c80b1038206e40b784c91c0d401e80381b902de3812803c1630176411c0588ed3003e00640bb80971c0a3fde24e815a90ef382c43b81c11feb13247714e3989923b5243bc4c3119a419470580bb097a40dc82380b1016a010416f88771fea401c24788c7119623b446a8857115a0c142138e390b96181c2b98ee09c73231c4768857060a108410c81191c713fd670588cd097a02ec05884c310ee0104823903720ca12442fe90630842086408c8e390cde3ba271cc48f118e232c47688d5102622b471c8d511f6b14342ba4e398056018a43bc4bd208e40dc83280bb092612442478ed910ee353c769866f0842231446488cb11d6238446a8835105a22b42b985cb042e08640c681191c0a03940158147074e03e2466c8cd1d8e36dc157802f2031233670584c3119a058c7da8e39037213246e081731c0d38e670584c320be23340b18e391f6b417c25e81c1204240cc47688571f6a03242fe80b5042e0b7c7dbc42106093ed676c8dbd2062353a466ce0b119a3edc0d681b909923ed27dbc8cd1c16417c71c4fb58926123c8118dc11f6a381a71cc4bd206613247728dc12062354a466ce0b0986417c71c80c9097a124c24881c10bfa408405880b5206623b402082df1026215c1828421043204647db866f119a22ec412808f1b853ede6e28d570052018a705ce0b1f6e3b0e2648ec29f6f382c7fa817b1f6d3fd62618ff520ca382c7fb842520ce06b4828900d20a541a600d815ea0a702fc423885703c60c1416f8f21009613240908d52a0a3109483284911daa3b6433788c711da211c81fc5d903cd403647688c7200f13248114877a0ca414425e84911db221dc3374ff79c163ede2648e429c73124c2488ed91fee36f2705c4c3097a3fd470581631f6e38e475f80bf095e025c00c8165016207246ff4fb79c1605ec7224e0b9d8a3fd4261849120ca419c0d681c9200e10947db90531c1619bc46388ed108e41327dbc425098641942498491091e3edc3378ed9017e3db4742900d1aae012c01a8f211e4a0b7c144830510ae23b441b814301c20092806c493091e00b4136830910ae216447688e1106e20548064f6d85863db27dbc493091e3eda812c03b044240fa803d067035a124c2479025200e3ede46288eb106a3eda833c4c31fea4194722842520c5419615182a5055a3a1476c80bf1ed9418e261906320a312f481b84911a9e355c05f866f016a)) (q (ReplayFast.packedGroup 6 0x15542688fe0a287220c4085141890e014403f513f81ca05c40a1513d8eb20e8a088c10d0222009289dc75d0ce144e63b086c70ce544de23391358e3a18e2899c5cd0ae108d6019823520ae0402898c051004920e63b086c70cdd005e14d829d043a0e4c00b8839028d289e28c8a26a25f00b41368064a25b03940a1512b8a3220444418472a25302ec7ba5127914e15c2892c04f00f93dce25a8f7290ff034c15e8f6490f721ec47e4431886221b443f51238942448617280b4a23f134c02b82df016d44762a6814491ff21cc47f511b8cde446624b8572a22f007414d51158c5e18dc38050fd8072014487e510f9e5215348878142a227061c047435186a223f2888cf290a9a051c887c01510cd44362868576a2171534884c0e5028d441e014808aa207154c46f50f7855e407a86dc2af1efd42a6251829aa00b134c02b80b69faf155c2ac862f0e013ece85c8f7f805e02327a7c51908e52966139827b06dd290e26980570161240632688e091e712c47ec48f180a243da476c4b71efd205626a881491d7012c7a748e9810e4012470c0851fad237e0178fb291bb12fc86d48db897e137246ac2b9220522463958a588e6714fc521463f8e4e18fa391c7230e651e76392879c8293021c0a44141810e05020a3c087028d0516043814488e3115c238447588ae11d20a1c08702850d06197834088e7115c239408b810a022a047c085011d02460428090910313548544873910221ca43dc8e911210d464748350907b21ec41e483390f620ca446c8ed1119213e476884e91a323cc46d48c191e623c245dc8f3118121b6479886c916722ec4804879917621e2452c8d51149005e470801691472384451488791c2221a433c8eb10cd225647588d0912723ac45946e191be1b82448c8dd0dc112664498498911f224424c488d911e1262434c8950931219e446849886a321a41a8480b90ce0d4200bc80b002d44163fc8f669f9f14047e74f8d8e563e327ccc72d1f313dc63958f709ebf1ca47af4f558e523d52527c729149d3d5e3968f56850f1cb414347a58e561e923d6c72b0f591e9e39587a68e7b1ca439e47378e521cda3d5c72b0f5503be19d80ee86970cd41a546498e5a1922320c72d0c813c563968f148c871cb432146478e5a191a789c72f1e25148e39785228a571cbc29545258e5e1492294c72f0a51403e379900ea0cb133c8324f8b858a3e2a881c0c705ca06e405a84a31f11440606390ff80ae134c79b48b991aa22e27d9c08502da03947d98090a1fb121c04050fb85723e2284dc2b9048d207e40f88ed213543e601f84b10a2218dc23650c78ab2431a87bc037202143d630d8024a1e7146424c8473111e23b44424443893612842c74437818e06e43cb8217003e03a421b8443015e43c6173836e91af22ec46b50ef896243b62468468a1d70ae4172822105323e24251865d074602d2874c79b0d65439e26a85550bf23fa2872c74f053d013e026804ea1b7021486d50df819a437a027c04f06dd438e32686b2a1c31d743118672a1af00ac86b50df8972066c86ec035012d436e01490da903721ec40d4f7589623dd286dc08b104f209c43d88a109b943660c88796a1af049403150d58e2e1e42869c4ab0c0213da868c7690ae5433e023900aa19b049c2f281ea9e63011c844424d86a21b847988866848b093400e8244a19713ec2b350c9838a0dba863c5570e01431600680609c73131c71c50779fe619c26f1cde302fe41da6f1cd8f02e6378a435c351110221aa803c805200e201a41bc8ed106d430e1c3844aa01b196c8064f9f86de015417580b691533e7c45450c1908e07aa85fc493098e1af42618ed8a17b12a423350a98ac207248544ddf9bbe362c6bd816b1b71377e6ef8167030238026efce3b02ea377a85dc813217323b440f50b784760a0285ac127026224d2859c42d0ec2267279ec02b1e7942c602390af80564222856c03f08d13c7619b8f1ca15715542c750a982b6429e00f80b0a14b1d4c3d450a38ed219ba596cb2d16421eec59850a18a1a03ea84fc2ed06dd427625484f6a137204c03150998e5e014c29443a3866e105c1d1509789de2f326bacd7502fe05a40c18d809aeb425c0c581771ae9425e6c881731bc94106248848f0ed2410284ac4251331424e3b4899c932b267c4ca87bb133542462f58572a11f0cdc1d145278e5e149a846c28d094d20d641a80fb11d620a2845c425060942260938062a10f144438050858cba1c02249c4c70925420e1618f64a1030b0c83fc221053d41f60c281891b9141ee27c8700a083410433748db91b61b8283cc0b7003e058245fc021048d210e45f8842951f14dc547507782d235fa83ac50d0ae13f760838fdc931f41d427784e9131d41d64cc84eb1759124e2498ec4a0e7049c03450718bb23cb2837c42d0be241b609181eaa0d715c4833d04f1131415e311850708d9231e46388ed113141261c4844b06ca04d2818c813105723b44154877835a02c2249cee910ee124c3b48edc9feb0d94225449389263fd2816c12314ad31ce01f846c90b7048c07d48558b7e1cbc0898526905b23844164493897a21542fa855510ee1d74255858d092602fc2798815039606b427b8593032a216c0b182ef205a1094287848b02621b5c6398c350a4e048c8184c73897a415c0908c731256) (q (ReplayFast.packedGroup 6 0x219a982c6c909bd4c0e0c38e8ea60306b428a85aca5ff072483252fd855e1af433752fb82ea15340a152f9830e4b0497bcf4d0ae14bd635d8e94a5e73f1c7ef52f18a8e130444652ef89863a2a2cbc5d509b516462c8849d0b2d4bb62f084daa5d7059c157808ea5d301fc04082551e654b9e42581e4a5cb133c27952e38f3616aa970c38d05053fbe7f78090a5bf10f419452dd8ac206ec2e052db9d064b6601c848711d54b5e22b8e82a27f153489f52d585964b4e32c829ea5a3143489952cf837202c2966c1b920c94b2e7e284dea593127c24e839b258f057c962c023053d4b0e44c90b9258300bc95fc18701154af60238472a5770e6c0af46978f561e941aa86e50e711a3e347849f0d2d4ae6130864284b700947f8825b06dd1d363a5874d094d4ade00c802104954ad60df80b4a56712c425352b19f0223e423552af900e20143878a4ea55b12ac30184f68a3f1bec1b4851f0c914aae206908ea553015c26980b2a54f1f74952c41d1f194a8e38d874f211e0d5420a8f8b06914a862548fd8a53f052c1d1529d8d92236a94dc7490f51035e06b809aa53312b427848ad8a8e22b294bc031056a0232875c8d521d549660c0925924c54a5620f87aca527179c948c6bf09b14a3e1518090a51b1d742c64f5980763d62945c4a31fa216fc20f87a6886f064421b52898aaa4952348c4a50d214a1e0c8855b0b1d4a160708796a507416c7f35281805249fe0c0808aa4fb3f0c798527ba4be136a93cc55b02bd126624c92779e9615ba8d2c6970d221d2c8d25275805e05b4072808b103a2084441882d08e6486c29a80faa4e713540e080b0a4e344cc2a39220a4cf42e4933889909b549be2c6926d8cae1954935c51124d3143c3805267808e207441088831f8611cc29a8062a4cb049407d52638bd2136a930c89709b1497e40d88a0a2ff00a48bf525d8f02163292dc887113549667e2808aa4af419c2bb525589aa1702929c8c711b5494646d924f9f8a0232926c54d1119186e30d8617004a120423f84d11f9d492e2fb8592a493141c2a05247891a3c6a922d1970b51490e3a7908ea48300b4895517b897645ea91dc0bd057a48ea91fd0f1247b072c058523b85ca0264059849f00420a6a90fc55f243d223e2af855d24450936443888e8237046c12648eb89a6014423f88eb08f9033e01a80cea47312e40ca8096a46f1d842f58576a46b0dd439152338c86120a917d22f01f5279e3cd89e6a463164c2c787190e961c02917c00b00c51d5607291de88331d5420c87a6a45b13540e49036918323043b6522ba4460e843ad5229914a2222913c4f90a2548962b285632445484601e84b52421488e31586310e0148867a58498a43f19742534fdd9fba01fa90ed0550aaa423290dc52d08e548662468466a42302f49085217896a3fda90ac195007a12d415e809ca42714645ed40cf819e484615e8098a41f1af4470520d8a3216a2905c4b70d21482608985289e5f193479751f3809647ca893c54d23be174c7949126a40f1c5c31c52058aaa3f82901c4c910cd48060b38553036616a445a88b7106e221c0a1800b08e543c605890f1016547fe41988b0a3fb008c0708249067a03e28fdc65923f30b148c9518b8442462a84fc2eb213d47de0e581cd06dd43c620d90f0a3eb140429351518ba645428f9c0c31e6d47c6017808aa3d747ac79851ef80ae4042895cf31008e131489551ed8aaa16328f5c81323d342e4883451d8a3a14128f3c51b0a09473e01491cf1e6147960d9855311d1478e43986e0a3c30d540e751df8366154c0a1517f82f245fc84451dd88aa120a8edc05300aa0dba864c1c7219147662698fe0a3af469c253503ba07607928eac0210491216e286885aa3a704c448f51d181ca03ea84dc2212135473e40991cda1723f7a8e5c5950c4644ea8e4c03d238f0b2c7e951c5807a02728e1c29b003a02728e0c4bb05b200ec04e51bf8596026a8dec0fb2377022c8dcc82f104546de153808ca36b089c31051b3870e09fa8d8c74f074546be01291ad89fa144a8d5c1c109aa40ca8d4c6050b25469e32b91a58caa1c028c9c4b72325468e38f834ea3431b3c3c08692a33f0cf407f40d981b200e42598635059e09dc2368245048e1c84010807d025a0d2a8cec8871155466e17680b6a333431c38086572329465e44688b4a32b12cc25351938d221a543c086dca3231bec292518f857e1a428c6c4b30c6a42b28c3c2a704da461a8c5c2c5048d42ee153826d2017407c85d900aa313196415f829aa30f407c4108fc3199d46160dc80b6a307158c3805181a1760232896c16d2259207e0238029030e049440f808aa2ff42ec045517da176407a877c03f0c6a43ba8bdc2cb0131455e1629156a2f342e40485141807245028bbc4b70f021a328bac4b3090e18d47ec517381760b2c7b25171870245be390834a81a7034c1698f64a2db2074048516b807e18d423651699012201c3a487aca2cf10643aa87aca2cb185c32151638936128c34851618162014c1b7515f89f214928aec83b0931456e1728f8aa2b30a8c8abc03f0c6a196411091470496091c8aac3810695454e2a68146a2a3151c2b84f2b825a3caa899c5472265453e82d808aa29b1054847514b8b52452645c88889e8b053c2b185651e8a0a7a8a3c4b30c621a5438c846ca28b) (ReplayFast.packedGroup 6 0x514692f8ccea89f3b24941c5e1250551360639360a5074b040c3850d2505512e32c829aa2d712cc8b554498072121c2335447890a13c2a22c33d02c603e289ec1552279035e25782bd01ad510e2ee84daa88313e429150658952012c832803909164b940fa807ea407151c901543f904a3f547975439854e02429eec4cd27b9217ea1c885f17ed4e262e79307114e4e227a7c4c51e9d50f60c381851a9150ee25986389bbf05b40b88dd69aeb35d46ef4fcd8e423f321bdc37b0e4550e63838340a86f1c6c1a447f18fe20e2c7d65435833a50a2a19c70f0e6d50c63db942f8e861e72a16c7110c3d3c8e7918232a85717e410a54298f0a164aa13c7470f3908f61c0871f047a0d3238ac715070a1cf2a12c3850e2a0d22a11c6cf28431e0c349541f8f1a1a4a23bc11508ee3ec2a0ec6c309c5382e0dc818d1c16025c00f849b01614ebe0bc809081a303449d7541b871204caa0cc7130c3d070e3d181c30b89505e1f184508fb3109c3b287d8a41b151c90654158302023aa09c037068609e412154118b961712a07c30306ee0c12a06c2c71681502e152908aa813067c9f25407832a0272a02c2ab0316023a8dbc031236d4aee2ad92baa8071e1436b54018f161c029fac555099a4fd29ffc167011540262ad819720114ff60649022a7f70dbc84f839705314fe61cd815890cb010c43253f780ae00929fac5f50b894fce06492e4a7e30a949c753ef9f86435a06ac0d527db0b1c04d53e580764f929f5c5e909bd4fa605f8f6ca0a7048482953e780760b5404c53e585aa02729f1c17d1e594f8692f84e2a76f011c9db53df89a6015c521847d035a14542d453dd8bfa13ca9dbd3b711b54f6e26a81c1208d4f661c18346a7af226c7e19072a7ab048c0f253d3a39a137a35ac057113e1ad446b84970d594f462f784d8a79f473427153cd85ca02ba9e5c8a311354f268e684dca78f10840f351cda39a22629e2c12513ed22fe00c88bea787008422a847ea13700dc84d53c18c82191c37a900d190e0d8c2b0908e8913132c244805108fd4efe30b8640a77b019c81880f8a7770a649dcc02302bd4ede92f8064a76b236c92f90cea767236c9d8c89b1f8642ba9d7c0351e494eb6025827b04e63f6c0574f519ea2023a9d5c4b9032a43729d4c18320954e9e1608f88a74b09c410f8242a7473d34047463385ae19649c0462d8c6618b438053a189aa02c29cfd2cb25811ad6269889f112e235c44985ab0b4e06b428a80b709060b7c31d86b4a73b08140f88a4283f302dc0fc80b2a737173c6cd5399888210f436e4691893a1a42235c03908d54e5e3b4864d1fdd18fe30a863ea72b0f943c9530d89864c329c9c39b053948ee162907ea15b12a4856511789861372854c0bd05ca445c04c8019003a42a4059511785ca126c24f911724754e4625d82db01354e3e2128308a71b03140258fdd20c9452e0238519229611ca9c5c54d02d6050a9c4c54721a14e1e0bf8090a70b17b426d538389521214232538184420e6c14f4475808e11d29bfc5f509e54df60988a3ea6f70abc0465379a43e1c029bbc42d269d4dd63158631218e163280cc2af203147ae014818123d54dce058821900a6015421d537189f24dbe0898524a6db12a42428466a6d715cc8a7d14f11614da60768504a6cf12b42fd86cd09e14d9638c8512a68717bc093934309c54d8e05d93618382290a92ec5550bee497297bd2f7011d4d7e25b925ca6bb12d4233535b805e022c7e288daa6b307240b0535780ee07f409853558aaa13442df5353807a11b2432c04510c94d46263847296af2da429e8b56a69f17c40f5534d90964d2e44e84daa6933f1c04544e1a1ae497c270534782424d1619f89dca687497c034534180ae134c23e444f8712113a99fc10b0a4d4cf61b28355026d4cee3c3877f1e1d4ce693d8062a3ab00648ea533789864ca299ac08d266742e444c933189861b0c26e532f896211b2996c31908a14cae25f93298bde136a993d1d500f94c961d48980a64712c4990c03908d94c7e1618098a63b061498dc2b101214c6626780b09ccf16e420f87aa968312e40cf809c94f3445463943c187820f1c1da8b7a94ef29e45998a77074e29ea599ca7907560ec459a45978982165a0a3c0e5005e399c0a34a7994f22ccc1de8b40a62b0cdc19a9314a61f2f946da4b4fa61e36aa5a2c19d07ed2cf698c8b4f167a0e9c5a25319a6322d041d98b34a6330eb41df8b32821304240828024a62f06743c28590a62b0674220878507e920ee41d889ca627043c01253118a4a120a74ec339044e431a73dc04721ad399e41d8823012136a6390834c97df2fbc6d44da7856e0ad47334be597ca3a741588e7297cb0aac1538e7a97bb0a946d34bd9821a0092520c7130e790ff61fe8bd9147a14cc5204bd98a6e14d45f243fd97b228ec29f8bdc85eb0bd412783fca46b17546cdc4c109c12ff601b80791c91286615782a9055a366a332ca1f1436199450c4bf78e0e48d2406c80d11ed2fce252849d013a007414f4bef85663662524c05908fd1cce524873317de14d42988bf697df2fcc29d8bfc8e6714f4399853717dd4c3e28c8db0a61712c474784a91d16178498584b11d1e12d46d292c1217222642598e9509523a2c247930d8d76137a985c4b11d1e12d46d293098a1a4be2983c64d0986)))) (q (q (ReplayFast.packedGroup 6 0x498635d84c324c155e691a9577a4b63d3aabac8c709b155ce397872b0b8555c615687690ce555be0dc9008aadb18ecaa6556b8ed205dc2b955698a2a439a3f0c7e11f19559e0dc90d8aacb226c91a556387f20a2c1fa54c7806e04b4a635561918e19caaafc40f089955763269202aab7109c72948a98ed222a2aacc83723bd418e0d990630ea9555e0bd80faaaab19342638866aaa71934263888caa0f048ca83555188261eaaaa7c3b30cdd55368da8700aa9749ec79855498012480a9c7c6c9055a4e3aaa3c2230c41447e212908b02f6447c0f1554583be29caaa1c16903d554ce0439532aa83173c693524b8aaa492aa9fc1ad028954f615687692a7719343374ffd80760b0c7fe55398bee1632a9bc2ad0ed2446e0c1911aaa6b14c423853d7a7ae4cc21a1c22105820d0c12555338a9a4c1aa98d41109b154be7ea8672aa5b10441f1844aa713151c9c4552b81d20092a94c33506720922a93c5e91d61549601a80b92a49406e26e901b0605549625c931e84f309e4138836eaa471464a805521820e0dba845c2ad2115547e05984a309aa009415080af02a304340a855198366546288fc1ad223d54760e49008aa3726e403b8a4caa3305a48255517883a103c40154e989a653a2851c2ad2145429e26a81c9214e0582a8acfcf0049544e89e82a0aa231534a8848a983d622a42bb51c38972067c16391c2a0d341a4339551182d615c2a03c4b9280d54267448ded2a123892a82c2212a09543e043854d27d65046983889691a74fac88788968d67193444c88d3261a5044359550d81d20582a08c7992821542e0ca855b0b29542632692c8aa0f05ec0f555058736540e1608298aa0306cc2a985a8a593021c2a9915d0ea941a6a80830897e70b1c1cd819325922fcc834809caa033efc42b54ff8f362f3a922c5470ba64912a6cc08729b10fde1cd83f6a9fb48c425354fb832e05720a8c41702a2073aa7cc77f218d53de21481e6a9eb012c01b8ff09bcb05b40bc81871bc953ce2dd8482a9e305fc0c58e4aa47b014c91e54ef887a0fe2a76c49d094a1a4a878c05521e153ae17480b4a9d31cb439780570905539e0dc815ca9cb061c0c28e3aa9c7130c9c254e1818e0ba40df80ae9a2b15342a38d14a49f0b443c6868ea31f493c26e4f1f8cb2463a730c5cf0bce39825ecc1871cad23ae396848280eb030c95482e91486134c025827b11d601d423f847d201e044c78f48eb84f6030c95482e905ce290c269804b1fe223aca5984830e5a11545ec515183024542a6fc4b70d1a12942c654ab893652aaa6ec4c72579536e68887551ab953662a988668643091495b8321062202caa6bc121215e002c07c54d58a9a151c707523f89aa012c061923ea9a7154c0d98144a9a31964172829ca99f19641729392a99b0cec19b815e9e0b17742f98f04a997196434654c9832206e48538796a98f09e403e51838aca460a8a6c29f229a0a6aa62c16d01150f6612583d90d29366e2ee8d9a8d53196435454c380460562a60c49d094a1a52a5fc899273552f625b878d0b2952ee965808aa97313540e080b4a96f135405b54b5868609121a4c71f069145867ed9160a9671cbc089836ea9630c9c1948387050552be25b878d033a3f2a874c4c921d12f660258a5900ea2f62a4ac4cf23e54eb608381328d3b124434e539781824eb2900c2b7272d0bd61bb82f48c371bbc30d4f45894a3d128a5c4c5240144460439110a21f021c887481594862052599c4c522950f061e08b32a92712fc931414782da051a949c4c32525449e0b591269ff302147fc432f80560cba42fc37510bd070e2ff81c2a70f00a49c34da7855e369a875c0c721d551be1649494a86312eca495065895251ba06dc0db20c94e9601b93a49c1702ec7055427880250c29c0c405284d4d9e2669366a62f0b049c052a38c0a4c5a1ecc3d92545442e0b8910aa027135480954098972502291dc65924754d7601e935ca6a712d49a951b58cb646d26d4c3831b5152b60858fb09f9f1cbc7e754ab89461a4a1a2c701068a092a4eac9d3133e1f244ea541f896e507aa54c781096e164aa53c55b0322164aa52c78d29314b8e35e86b0a58b151c2d44faf835a0582354c39b258a056234ec5470b9e1a74354939b1f5e16aa199c5d125c50cc6199833122a5528e30b8f14a94315542fc858e9fa700f47e9432f86660cbca4fc12101f152762438fd8a543122c950549b8ab2488a23ac4bf08e952662ad81970b29525e0dd9496872f0aec1cb82e30531525e2b0818f02b5525632c83970539524e16d8098a923151c97c548f8bb2146426285a8a91b17d427b548b895a1b4427a548987221ce2a43d3eb1f8a5052a42c65923254cde8e69336a90717bc9ea483ba88620ec3aa548189a2129aa3fc15b094202c27a1c4ad1e8551f626085cf09b5482e32c920aa8871304a21547b8a8e15caa3cc0cb21fd1dbe40788ef0edd51de2ad84a690ef010443b475582ca1d52a3ac2d90d2951ce7f3881b106648baa38c12123a305948e8546f899651b624284f4a8d71c4c39b54698c463cbaa33c04121ad519625f802924ce0232a31c02928c30ad4a2fc08d21722264a2ec4c30d761372445c88b1036435aa2dc4570a8e13144335459808e3d3aa2bc555099a3f82a2ad3ef1041514e023881d11063d3a9a5cf4b2695) (ReplayFast.packedGroup 6 0x43246c29627064f540441e88bc80eb030c03a92db00ea131c7e38e8b00eb030c03a8327098643fc9798e44864f4b6476b4075864601d4061804b098e0a8c158832705ca02cc26a80af00724e3413d827325e6398c72e8e3d29a2175428c95e928de459c3088e6529662ffa193c0c31d92393c77e91f305ca19649c984d52bd2384477b8eff0a32177c8a54323889e3694227832300ea0c9a52cd10f114d0c9e1728ddb01864b646e180391b2a030c02580b309aa37642ee80af09860c9c26c86b72c5257a46dd96031b0a071c0e28a592c2601f2193cdd90a32365409181ad1132225c415888311263d3c962800b1baa58e419382d11b75113e191844f09863f1e9798e2a889f0c8c26180c325b2012c22782e5016613547228ee31fbe17747e3444f80ea0c8c26182e501864b6401c804b018602bc0d680b309aa00c42278e631cba175428c91031bce071c0e28a590a5201f49c693ad2c260e0c16886cf1c7a184419f8b90889f4ca4046432386463732193cfdd271a468403d8611142d0c8e03a8efd0186012c17280b309aa3bdc05781ad220638440e381c514b2012c06180af038e02cc25182bf23124e4c1938323003a1b3c22751a18946126c8d0407581864b6491f807524924f346d286bb1c563f7c8f990b909aa22646cd8e92a79b0a8c6cf8e7d056e115c26391f305ca3b2425184d527265422924c2a3247e030c96c82b5056649229c6c07d2c220c8a924c64d1b9a370c6dd84c308ae47cc17284a309aa4e4cb18523f8072122c9c6407580ea48fa922c8872ac948fe6d28e8b061700bca2f4075a48a01d413d923f1c7209cc326804b0186492435d93cd1b86115cb1890c9061602ba9e6c6bb2c790c2e185831112ed4926922827b247e01d4139864d0096030c6e68ed71dee00c422b916d1c2243249e652458072030c0258081090e01f408c864d05ca02cc0579613097a13540d686b7248a58f46ca8dc31bb217bc91a85191132225c44d8fbf1126228cad792c50a82188c6ea8507264549166e68e4f1dae3bdc042803102f2115c28c85d90122238492288210c463bc44519249264558f6018918e95532aa4539822d150558ee37b8790ac7300cc0bd963896cb2cdc56a822d16c958e619f80f8ac6f042c2945635a17222649e84233867e08ca979c5ef25e53c8e0c2833f1e460242b19c8c72b5d580e28c81b32a02154c0b488b5116e20dc4439603028558c66ec8d952592361291ec4d5247958be26a91f2a3130b948c4562d8f36301a2d5c837116a16aab15c5e90b9e364ab14c6bf1bb9589e6ec87551b29570617295c0a6231bfc8079310ac4b195c3d356239f2a0fcaaf9c2d12be558860898482889f113c03e55e985a21b3caf44107820e073aaf9c6cf2be5587e3c695aaac3b1e14ad554018ef65002782c5e91e09586e2f58eee9bc305e40b68de0ac330aec14d56178cf61632b0ac55b0341584e02580c3015e0cacb08c10728352bd657a818102ce344ab07c18502da3432b06c0e1292d582e1ea8160ac1315342ba560786d20d5c099560581da057ab01c00b1e9d097e12d825f06dd017e118800b00be03e29ddc39b277558061cd81609a9b06146a655ff835a4022761c55b033a0e6c5a2815f0ef61e2c01180ed1d860a7a872d0e5229957f615f8692abf71d9445655f98a3257de2eb8bff8f362ffa933c4bf24cd57d62528594a15717d48555329a172226499442e385c651ba683c78d096e1a5257acd071a49202e58e8b230f822bd2024c4730092202aaf9c43f065957c619a8339048557be26a81c901614aee0cb92baa1a71b4c86955ed82fe06046a453b987364e4c14c84a527715236255948cabd73cc4741544385ca40128e6d1cd288557a621f8328abcf4734a2e50398d8a40e24cac799132a1ef43e189c2abcb06e40b055e391064af2af0d589112d4abe19b8339054145a60c581731c19293e8b492af149e1b943d644378c0a10daae8c7af2ba1577e3b1953aabbb235c44f945cabb70b9419355d9818e575e17294b8abab031c875843d05ca0c8aae9c7612a7554bea978824aba31ae477f55cf9e9615d2ae6c0510901426e13b909a85c3310c620836e84df09bc1708322ab97193435c866aab93061476455c789d21b52ae2c1ad02815046a08945cab87125c2b755c185760c8aadfc763139956f635c864d2b771d8c7fd55b9897e1362a9dc6b92a7556de394872b100d56d60dd818f2b670e6c81055b18c9a1aec33755af8c9a1aec3365183a3060582900c18b240156b694a82148e631cc42a1509180ae11f2496c76121211c9e51f892d09de28f2392c7250e4e1ab2ad5c55b032e164a842c2a1201a42128f6c4ab0bea47b2ad3c2212b4d45b60b6958922d956a62ec9522ab4f427ca8f55a58ba651eaad1c2df1ea556860c8855b29cd567e0c387611fdd56762a98146ab373bdc8818e10a9b31314a6c559982a20092acbc42d03d5565611180248aa3194c2a88866ab27156c0b051df82ce477aac0c4c32b013f167e293309d0b0a9c7424fc59f8a46daac8c16d1c39563e32e829aab1b05b468c958b8372560aa3fc8271efd382ea3f8e0aab131324a6c5587824a05c407d558589aa070405b5583a62e0e6c0c784a502b9560632686b0aaff3fcc339557d8a2a06b4962547f8032006c05d81b9031a51faabdc5e12a66)) (q (ReplayFast.packedGroup 6 0x318c0bc84c3214d4fbe26b88dca5cf12fc973534986724622446d211196104fe09f888ca27751f444c904f02fa4b42898c02f0116208c42593d4a14f00bc9a450a186720cec89850918366154c5994fe3897e011c9d892629fbb15848534071a7de226a035c06b00e23fc277dc2db1fc532ee2ad94cc98a3024c0d548d3809616b242ec6c3184d20d625b91a50f0e1a3a386c05709a642449e19514885f05ac469400f8012003c98343ff8c4644ec2c64377830632ea186c30d20090cbe0e49442865b480c40e43258f0a3b22022c04514850c5615b95de8087237403a832d00860c54af38cf8862b010c19684c311ba579c090802b0bde552c26d800b1132226c7df882b1f8601a418a8dbf02fa428218ac0750962585407c80fb2c26141c6ce8313807e4862021c07500860cb4af38d00808b0c548024043865a0114af380750262048435d85ef0086059418981c91b09011619695e700ea04c42f7804302fa375419686bb024201d409895e70bde010c189930d11363f0c44b84d30962011485792b30012003c2a293068627290c8028315062627b40ea8a38808b17bc986889711363f0c8578009001e4c1c2a2812100d2099c02181631142213444c8fbf00ae134c0d681e90842011424181130a4a13e42c7859505ca18443ae87f32b620a8c19240458bde4c3444d8fc3024201a4450884d035a07a41bb8897215e00240079307008605ec44f88d70c761e2c1b48363039e376435d864d09861c94177842f18fe3142021c4c30d761934986889f11ae1c94450884d11363f0c44c882b1f7e00ac090832f03ca07ac0d683ff1486401418a830d215e48bc03494d71436011402183770e1a584c1dd885c865b01d46af88dd1dae00ac090832d1df637240be8fdd0a1a510c0d681c91afe039441a913e9fbb37240be864d00ea372c2e981310c164b44488890f1fb93bee196812102f23f7c411884b288606b40f285e51de10cb61968dcc90fb1e2c959432d824205e47ef882310960cb443e478b8c3a190a196c5cb2886587c2aa865f024205e47ef8823109620844168fc30962134c01581ad0392078c2108069245e099c283858d0b1e1d340d0878b0f0a0fbc77d86d501460cb2b0fc12102f23f7c411884b10fa176477b4efb8daa1e441f783249deb208c425887d83ca21960d694428b473bd42e98efa885f177409086bb09861934ac086ad0812168c3cd886503ca07a443e817b085d58560bd81651b6e31fc6be5613845a08acad753c989864f2263fc2e5057631fab08c1ad20e157560189250a4a71da492995b0ab9700a4a2f553989421652a69c389026d45762a9915d29a552fe97894bea767011c9d95495808211ca46ed21111ba525292ac1c9016d3f1e2b081c924a923767e3807511ba54e46808047098e42bc7e1889b24c651749948dd51bb637743c082cf0c6a1b3c347553991ba3652946c4b121f200fc99786230c5e19ac863928c91bb20f446e54cf8bd24e7a995c46f26554b9e01492e691bb01d446e8d28a65712348c648dd80524cac73186bb28be0adc46e82a31c7a2f640b682e518fe379a995d15b1f8d4a4e25b961e9f8f01d49498fc71c4a34c48e78d9e9f8f36942638fc6a5274caca679494918f4a4c46395d2a937155ca4d54cfa63654e46ca802d056a0ac41518e631c7a499ca67910702da379aa9cd5391b295596023954aa48b4914a2c554ba1ae497ca2e5539805a5426933808ca63700b498d5495a92a393a51dc519147553862aa9538a9a30b9415d839b053116ae0d987550aa616aaa4ad32b239e3732a37c65923294cae99593cd80ea3402995d32b107a01d469453bb89aa48129c9d6150b2141661cd93930532128c82c53af8bc24b2c8895397872605829c6c1b322054cae03a8d5ea65317cc35f84e2a637131c973c5ef2a954a462f99290a5b7131c28c94590f36222445c85a6a58b15840e4815aa49325a49ec8922a47f0b44a67492d8a9a05ac49651f388ae151c126c24d28b1030e01680c2a3031d84ae54fdda406229a79cc39b03553cae0c48cbb8ed215da63fc55b032e4eea5ffc547166524f638d834e84ef032c79c40c39e620ad48c0407580ea09dc06188bd85725752377c7852931030e03a80370096030c17282212a3d0c8e01793ae80eb01d49088c6700ea53a46658075117a46ac6738457018601d4a74804b0dde22f48d58cd9010a38e428c85d505ca02bc0d681b918fe154c19148bda42201d463388bd00ea58bc67348bd80ea32a42cc80c3009601d41b3836d05ca02bc0e7804b01860b9405788bd00ea32445ff844f057e0e6c0a58cbb02fe0ac449e4bff8062518467548bd917a1bbe06180750dde1b8c267848b2542522c31c48bd99b201d245bc0db247d0c9e1938754910f208c2f792e6907b3f7c85c889926551a660c391130c833d349684075809601d42d6c0391fe116a6263879b0bae14642d6444f857e5342191c5a9116a22dc45c888d110e2274238869909b10996018931a80eb099403a427b88e21a6491a426581864b6401c804b29c20b940579397037a06e403e8f2b044a009413280ef0df6190203ad21100e909ce072963880eb525403a80c304e64b646e1427380ea0c8c6e684c70546012c0618d9505ca02cc26a8dd90bba030c02580b309aa376405780391b2a4e3428c827b04e6) (q (ReplayFast.packedGroup 6 0x187484580d11d2a12f4248930b017e03140658da51a6e39c494082af090a20942788fd50bf620e474b51bf8c3a422c25e930b0bea511a30ed08b26161874242911994864b942db93408c3b123c06480bf1c56369430e8e8f11d31794984461d817e369484584ed097a015c23f80c91c56123c9858555094e187495c9005035a07244748df081a30344845c4c71d05034684084bd01a2481474740d1a23203446d2908b1c5606042618e8b018a032c69b8e712502049c411884b090a31b49b38e96a233422c71580d11b4a015caf78df1091e290c0d688e881a3015c8458e2b09860344745508ba5de03242638e8326c242062648e9281a3034405f95ef1be1402e44791949f8b130c97648f791ee1db27a1cfc5099e48148668e8e81a3133c05f900b1e8603444238837027607440d28755240a3a4a7a1c2db1ec9034605f8fc5099e4c2c73c82cb0132034400c8d37016206b409081e503c6172c2128f431ce1402e05f930b237d3f160b1816902ce39e46d280bf27213ece0148090999b064c9f24cbd896e4972544c04b296d2a06047882510463f547a58671a23219c253fc0cd1ee529de3fc8738878329dc1e08a8914fe0ea45404a8987760ebc54447d7997a1f5c5e287c118251f5e3df87d717a532f63e987d10f722f2265bc7b11339195632a8620995b133c8694c998166106c0584bd999322f646ca4c9982fa05e46ea47478e8e0e52649c635007e091a027c037048e0e0413c804f2a55320e0ba808a98db17acacb45018a02043c0774c6b899e13da62ac7130e71314e19c833705720a62625c05709a611fa572c561066e0cec5724c4583324e42618c26d1ea5309619c833b27ed265e0c88cba90bb12d40c690dc825f0d7c1ae835306c20b82032caeb025e01944cb83390676009402b804111a62174611900b04ce309ca328c4490bb234c6188c4b18463094018885d24a1312e19b923a988b32646564c2786720cd431a8248932f2b3c4cb8337247631324cbc339067600944cb80a10de5265e1a988d306be08a413e8335159e307c627826d12aa0cfc5488c5280cb04bc19c833b004a0104469806b06be0d4c19a8c45196a265c655827d005a09b40328813217246dc63480bb1ee625540cc833f1979265e09783390676009402b8ccd11a631144cb82a328ca0b0c634499786be0d4c19c8335132d2bae9a48ce895cb06ec0b0405f801a017a536c2df0de71964957412f807e00e401e812f183e311461293491f8a309a097c03f007200f4035835f06a60ce419b8335025e1bcc626918914de2a4413e8c4f18a61b0c136833f12aa2ba4571868715d60eb41dc8ae5040629b2446c33f15991bce9a4803f1962461c652425b8b9e5242097c03d004e01ac634812f196a44046669509027f0ce419b82a305ca0a62097c03d18d200fc8c38caa80d7135c1af835306c22234177813f00d61bcc64988d301be311412d8ff1007e32ac13e812f04da076a12dc06b0de6234c6228c9304b6015c9738ccc8de7223412d82af0de63ecc44c46f3a662223212dc88d05de01ac26b813f06be0d4c63486c911a6037c60f825b189a09f413686d912c5096e26b888d027e01ac1778c690d92234c06f8c550de60b7c62582c104b6314c44f8feb211531566348c5505de1b644bb4c5585de0d7c1a98339066a0a8c1548c4d007e265e14282428de7234c09f806b18d2223436482ef09ae312c06f8c1f25524ecc62a425b827e22340358c6906ba0d4c3798361067600fc12d929d00ae3152035ca9100d501ce3d687fe80db01cc03680248b5b123c9f5406b997222344cb84250672196419b82a105de0d741a9844b027e135c035885701be02842d6406b911a265c2128a6f05de0d741a9844b0d0e04fc44682ef09ae1b0c4cc80df00d62eb2611c2a314dd265e4cb8a91859229be19c833725a5265e641888d027e312c1558c6b2666023a0edc127124104fe0ed813e93030594a41497d8d924eda0edc2c72101075e0eb81db03a62a420ebca3703ae277a42bc337066a19264c089890766267209fcacf111a323c177835d06a6112caef8857196e012c4468425094a192c177835f06a6420415182c3051a09f4537813f188a09b4655413f911a1b2421295df05de135c37e835f066e0cd402b8649027e25f44c089891332265c1d986db0d5626743ee899e827f1094151835306be0bbc13e8a6f2bbe015c64c845709860cdc19d809f012605846118c6d253a021c0b48899151204fc5344c23884a0cd41368c2302d20cfc5404c99986209b464c4cb7959e2234aef8cbd0d924b5484082c3196d4206aef8339066e3d94050829890af2b3c4468c8f05de0d741a9844b2bbe0cdc8408857197a1b240258cb7992e2234616826d005a4edc02b8cb690af0ce419b82a105be0a7c15190812bbe0bbc1af8353084a4b5413e8a6f10ae32ac364908b1fd6227c94e80571931215e2128339066e0a8416f826d188a1b2484588571f7e0cdc19c829f05460a8419a80a12c3e56ba96ac04b2bbd2b3e19c833725a929be19b8335159e29bc0498958ac3f25641168980ac2b0efc1d68b7ea8c300f416c9460abbf00f47f85515835a520a119c0330465535e01a90a0a8c30ce419a8635049532360189460911b22346474c6b82c6061c0b68c8d197631aaa66c4db24b65162446c88d0bde) (ReplayFast.packedGroup 6 0x34421b8e2b22523694365c16d214d11d6abb84da886f0504749809d107637c20f4cf4f2292523a04ec1411d2610dc2ea8ca51a6e138c450884d013a06b40dc8e2b20e2058c09381e90d9636947b980bd1ce2109423a46cb994602769858ca50d96156c26984a701a2401404e8da525e638ac14b95a0813b4c2c0ca803d051a0272653c6dd283d329621b81411d26175406880750dc2369401784df113242e47ef808d1c5655bc7d34ca382823a4c2ea81ad037238ac091886b82f23e847ef46e181724eaa21bd2f50d7e1b0c74b8e7126161b846d280d11952329497984371c551b860ca82d323891b2e69b81411d26175406894cd1d05193e3c091a888eb2fcc73c442b8c464d4a0d7c5ef24f642220a0c1af1ce211d474a81410196031c05e80431c5506be3658da5028202fc0a086cb1b4a4b5423a8e951d161b240d78e8f0aaa1b2c6d28141261632a4652842b008e3a0c26a80bb190e38ac90f8f43113e22847f5884d024e49ac01e8e95261611b431c87170b2a447c0cf8e7888571b2c6d28141017638ac9d88f42835f05043658da5035e02ec71541af8d9636940a081af017e3a2a0d7c6cb1b4a050405c80d108ea3a5436493eb114221348408e790bd21b2c6d28d3702fa3cb486c86cb1b4a11d401e817d1a6e034474a86c927d62284426889b1f8622647df904f0bd24c2c6518ca7036215340d785710ae6141c28585090ebe049c866846d00d210ac31182f704d221ac336864f0dc13d0e3658da508ea3a540a080d1017e3d0a365c4751d2a050406886cb1a6e4bec74586c9018238acb1a86cb1a6e05040608e2b08ea422c74a52fb8d9634dc06281408d9711d474a82af203e20847e1802926061b2c71595eb26061b2c23a8e95055e407c4108fc3005238ac97d882d104a235c7ea80d1189618ec093864d1e5e188c9c186bd0d620b7c8028507039247446f8530388ea3a54157901f217222640688f439d161b2426e46cb8192050223ac14108ea1b2c0648e2a8d974b4c6f884750d96208c42588211f86050406280cb017e34dc7388da500524bec9b38e97085a3d0a97dc4852bd511d632c8474a523031c46e44759d1611d474184d1252215548ca44758d9642e444c881d11060504068930b1952329426a91950aaa157c2ae888f1d1e498c26d84dd1c56179c35b80c11d2e1a3469b877d2ada11d2969c5610cb213548ca52bf8cb215842669194a5233a3c36590b911323f12805c56129013ebe80586948d971b2c7d7802f1b493ebe0a0802b25a91b2e0a08faf257e3a3c9698da501761b2a829c2db16811b2e365819f25f51b2e7458e2b2606050473c86cb032a4a4474b8cbd20a6109405e8e70a0a739e46f885ef0a0e039482988471056048caab529181a217cc214905310962274948505383d6048496a46cb9cf238ac74580d126164cb43c08e970d9617cc214809d006a4a448298d36a65b4c2c9258fd30d9739e47158e9708523a2c0a082d3265a39c436586dd15254c0e0b192fb02f639e297dc2db1fa54b4e95f8e8f01164b4c7ef8e2aa5a7058c98581851f961e3473c52bf9f5e4b4c95f8da4a5a74b4c71580bb02814b4e0a092d325ab02e469b52d382fa3a2c2f4812122171434a394faf9f5e369405f81409f5f022ca2b93029e3f49b49594e7b809657ba245c4d100a211fca51808082834b4c747910b09163a2c0a08da51e3e4b0202dc01900b64594234448b8282369474792c110423f0c2458d371f5e121473d8e829f5f13340a08da51d1e4b04411884b104220b40c3802f26164f742798e2b0262172c42d8123123e4c240f280e1034606ac1ed85451f5d122e266930b00724a8424592fb0d0613d2969d30b25a5442e985910b1d1e4b4e96a8d3726c24b4c745536189164aba96ac1411b4a4c2c9698e8b255e1214741804721ae45fc4088e2b110655a4a6e52d3828236949698f1fa172135444c8f1ea5a700bc0458fdf298a06147158df11cf206ec804510ba5aa05046d292c1217222644108fc309aa3c7c745910b0cb24bec69b946725a54bee985848b25424bec233510b82823694960881d1e524c2c25385611be2442c1c9829f00424b4a78fc0d1261632a4652933128ba13747388e950d6e19648ca888f1e3d4bee38e85690c721bec28952ef8cb24b5e32d8638a5ab0064969c1411b4a4b0440e8f292bde4e846f881ad01ca4bea0a0c14124bb0b1c7b250d997e637c2434c19927d9050601e930b012e026473c81411d1e034490882cb1ce23a5432686bd21463f5486c8df1034a021c2a6936125ae21a286cc4d503923f7414580b48713193435e90a2828305040ca88808283497473c8f751c564c2c6548ca509aa48f40a08099003200d40598d3702424844902909f1ce23a5421282ad12da0e24491414189aa39e486c8f750aaa050426a80b30aaa0a349594141854606b46f880e51c5639e4985804b094e34dc325802b024248441658e711d2a109435e81e3108e3efc4158837293e553c0a0525d8aaa4c2c92e809909aa423684680b4a55f13349bf525d80324e8286cd30b02c605bc0bd80971be238ac00d81bb21b149460e485c4a37f187c401508b855e0c8a840c5e90d924fac44c904f1f7e54da068d08101a24bba30ed49d226a5122068d08b01a238ac25ec0c926c1034630e908b097a4c2ca3691bf1d1e))))) (q (q (q (ReplayFast.packedGroup 6 0x31caac9c1ab2b260682b1ec7b1164558d611280552a3d4c6602a9318ac6700a47e4563180aa0b9c057562f805e480212bc055015d094e12b8252ab0f02e48fa514180561434ac3448b89164502422cf29108a0342b13c4f32c4e13d2b14c4a50b923f4420e85fb0f4d187630e88b0ac4f17ec36b561f8ec222b2b0bd63328b916862d086b4ac0717bc52b5601897249b4b0b9352abd7321c9185275a4ea1b2a953c4cf01924ab240ac5f50aaa03240e092d929724fd440a92a723d91c3e39b8f550e1e1a32af1c03501720262129c2530049563e3a887a4a4af08841618f1b2b1e445287dc03f044243ec15c958f093e196c84cd11514f21c04390824a91cb17a492b92628f471e8c20d85c49183290c84c80b08e0f1c1c5fb88c111c9574632c829cab9f1d648a65597813a5606759826d1acd55662629602aa4717642a981b3098a548c0f488b5001655627aec6e51eb941de83b8572972f2e5c1d38bc68b6f16dc90446f58df61bd42b34671a09e3efc3385577ab9e232a8f9c4c523e555b626784a6aad3132c25344799f9e009423c9098aaaf08b404e51d786c60d5413e4f3b817e3cea3b9c88f23ad1a4644786908cef19dc2534771899a17f40e080c9247a02d43b887730a4d4cf62f084e2a60f12cca244e858c2e3a12967c0c9259d041e99e8106a4c34c1c9305555805244aaaa7d0b928d954dea2c919d25a14ec6072854d00564ec28e9c19723a554b69408821105a3f0c09081790a1a48baa84c1ad2c0142462ec9090aa03188ca6cd633261953360be910aa993048c8e854c580460582a5bc8211b4f3f0c416922e8ee71bdc2ae8da70b891dc62e085c30abe369a36fc7710dbe1dcaa48c33507020dba842c4031f1d3dde3e08c1496f70f241db8b7a89e3133c2784b8b8242555a5c0c3a121092d8e28c8b8a8eb71284251875a96bb1fac3d54ac18f7a1f045934abf8b323f9255ecabd16ba2afc2d28b6a957b2d8c55e859b15812d8e2ce859f16c50ea61d483c307762e0260dcbd11eee306c5e7413786ae0da409b514180a2121c01c914101023e0ca5195cca91f18ac8cc4437807210da8d4c4bb2351523625a90dd81724372a45c0572552561406f4f3f805a3cfaa40c039090e0144041547d9a9651ce136809ca07706cc81d4bd18f322f42327c4b70c9d51b601794c4a8cf074446e54578d8a5742137c2b904dd511e22b94d8a7ef07bca9646a985921aa2730c5e91cc129de1c58a7690bb033442e4c27807e309a3a3c4050e8d4abe25592ae995b032c65652d9899a52328fac8d325b1043e08791f4991301ac6444cdb80ca336a00bc087002d23b6adb88ec8d6b132435a53bd80564ef2917c02b245d47f600d91fca463129491853ed8ab24f963a884a6a7ab399c7c980b4a76f02fc9548f57189545c6123917104954ec6286907523fe561a83ac5e120e94eae0b1910aa6ff42e49b0c89925d94d3e0dc80c714854ce6a4e871d0a254cb60149267220d4c2e2ea8ecca607131402384758baa11d297ec5d70aa64b6a97dc49d0b8140ee3aa85dd02ca048481d52f58d765602971c64d09924b8a96ac4572aa946b632c8221006e012c31a916b228e00948c991ac90b705f442d527b8d9e1e04a76864ea38b12e40cd8ff6a29317a40158121229146a616586590132129c00e913d053d464636493b292fb09b44be5149897e4ce2885c02b0bc20494885511f8df618e286cc42d1da1422e32692fca0ff128c3464fa78df61b9c2894e97899612148114e95885a049c9a74e93890a4632747c0cb1e413a2e340920680b30164074847d02261e5a742c47b1492457a741c4cf0192532273cc2af1d0939c6160907e9c57062c1324da7883a1e9a5f2cda717c937c615382af1d21369637f85269a6f14f451f4ca398363ddc60ecc1b18392f465e88f771836328a5e8c7b90f821ecc5e84c1d8f9a307260dc7d30f7a306a651c7b90f622f3260dc7c918352d2e1b086ff0a4905065a58b730f6e2dd2068c5d927a902760688da5013a3a2c0a08ca31d06121405f847e9947027474581411d2622dc4458d368c834b040c3864081a3027474581411d26328c69b80d1090a3a0c445c04711165162068c09d1d1637c471580c9194634dc01484cf02823a4c06890231d1e11fc0c38e8301161464af1881c9be3328c69b8029013a3a2c0a08e9301a2049c89585d91d0612149a085151f9e3a5c74a847f019639c49bd881d1046224c42595011be205e486c907103d63a3c0d684250f2e065c73c447fa682015c267847f14863c84089919125713a5e04e8e8b194634dc01481411d2644ac7418485099e3a5c73880cb29153a5e04e8e8b02823a4c6518d37005244ac74184852682176409381d1099e4c2c0988fa709e24364747860121163a5a86cc5472611422e3d7879b0d8222445324fa7813a3a2c0a08e930d9a3a5c448879b127613bc52e4f43a18e4aca654c0cb09ed0986130878a9947027445b8e8a8c3b416c93f409d9952369465181411d260274747947d0c3a0b1c7e94ca399463a540a08e93013a3a3ca3e8899209e151c2ea8e790ed206242b94ca382823a4c04e8e8f28fa32a46d2803d194532a60a08e93013a3a3c652c5470baa4c22651d1c70c3b2264827809d1d1e0504749816325a110dea4e848700a2186c30e409d82823a4c04e8df10baa) (ReplayFast.packedGroup 6 0x9ec45c85a70d361a9491a925b08e109ee28c84911112227413d42e18bae4b6a141ccb100ea32c4141832106be0d741a9836105c2027401f84a90dd6025406584cf184a13dc6638311239e323a190c283064232c237ec54d26110c8625486eb012a0d7c1ae835306c2032c267906509ee331c1708311191e030c57543118b96025495386070bfa33846768ce50dfa4b6a141ccb10dd602241af835d06a60d8419080650cbe0b8401484890506027418882e500d6031c04a94b90656339422484c12cbe3f222c1c63b25e90c86375808906720cdc61b802926920b9414c8cdb054602341908583103a215c5798c7486770cdc19d856126b12bce19c833705ca440415094b9197e192ca238cd295b700a456ccc8312b320844abc82d120b03948a041e98a8e07a237ec5450a9a151c37e8c7890af06e489186fd866e0cecaf246f3acba151c66946eba422318a2dec0cb1e8112261728c52863b1aec922413f899e032427a412f97a2328c5ea4095825e0a8c5378095027e04bc151835f06a60c7465a82b50b7a325218ec095027e04bc151835f06a60abc15385bd1955025609f812f05460d7c1a9831d0912025462685bd861e53d41424095827e0252244cc23025d0c7609782a314de04bc151848919b60c746344489827e04bc15182a9189e1b6418ec0bf1ec90c4663182b519d10c3e19c8335007e090a09fc13f025f1224097830f0da233a2187c489025e0ce48c48cda857b13542fc81c1207904be244812f0572197c0978311057a027437586fd0c72318c244831d061e4aa466386d319da0d4c1af836106ba01d41708e8f00321be43d384a908da11a47d884e90186323ca5c95f919c90af615e84888623335c32f8489025e0c7418792a900ea16f41af835d06a60d8418845bd8dfa1bac16684b5007a18e48764583817a031c190c043191104be24490a900ea0d7c1ae835306c204bc188c2e12b96318a097ccd70912032c7b2865f09121bf43758339066e04bc31c803f062104be1a986eb09121b4c39c84cf00ea0d7c19a83210506160c0978cec8b072db456c9557167504be244807506be0d4c267833506420a0c1ae86f90da61e9c0978b6f167e555c56d412f891201d41af8353099e0cd419082830196193435b879b0f621eec0978337066a02746318ce5005a2d947f78fdd0bfa17d45384311abe20c4414c44898b0659b48078489189613a442b458386ba59b41af835306c216f42c180bf018a318c6478957198d160eb3685830d9a32c45378a910d0e596a2ded66d0b0612b426780c90b7a1bcc058801914de1a0c23446f3895a133c06493dd20461be437f81b90ace3d1a2dec8d30dfe0d84b3685830b7a14ac27483530dd61b3439c8cb106be0a1461396610de611847ad46f3acda160c7f884e901921b341ae835306c21bcc54880a9089a04d410c485786a60d7cb368583050a1bac366873906ba1be43d38cb1066e48ec5378a912cc21a1c2268ced15f22cb43db87c90f9e304a2dec6cd0ee1160e674966d201e325c04a86d70b06323c04a8c63196259b446980c906be0d741a98361198e0b8487b881d1106215ca2c8ce1102a33922c1cc630b0632c4b36900f099e1adc375835306c219344ac8c4b184a015c24184ed004e3c8405893110e7a16f49bd8ffb05be20943ae8feb12092566663835f06ba0d4c1b088d312af473c17049059f6e200a42bc64d010a0cdc66392d528b615346728fdd18f9160eb3685fb0c0213a42778323103a33843268ce5010a24149014095acda02fc92e966d017e3d94b3680bf1ee659b41a980bf1eda12bc26786f906ba1bfc1b08095184a255c05a828d094e160c225844d1c16181c0cd87e90ace149c2e145838b060d7cb368cb111a60d4c13e80bf15e6215c616895890af59b405f885695e7160c1af8cb111a60d4c13e8cb92cc22bca2c1c6f90dd6160c3ca4957acda32c405f8f6d06be234c1a9827d27ee59844ac9661066e0cd44ab8955074e32e264bc4851895230ea1f901e81ab066406a48bb895e4f9a314c89b222d185630a88c3117618a2616cc9704da30b2b36ccd700ca197c36c566ba5aa2072b34c0df12412bce19b833515e62b8e19b8335075a0efc571565b85de0d4c1ae844d19da596c65c5667897e51fab32c03f2a51598e0cc8f72acc351cc097565f99da176c672565d866e0cec2a2854d26b231d24c6c029231d261e4c383a71319596e21388568ee718c43b9564b9c66592c71852d78cea4b5ab2cd2ef0539595e1b1827ea87750ec23346f18de2144a10fc037043d3e8e0be8fa2acab05c46bc4aab805e2aaab29c411081e29d26efcddf1c3137c66f88dd705523682b28c55b0aae03ba7cec0351681087e138821e94e33e745388d850302379a538d6511f39167e2cf8a70a1e30dac878565182d605d46ca564f896611b2555c187258246e408146a18d461a845554a75809602ba2cfca750b3e299a55ac7c70f6a2ad2b26c0230541592e2e985cf1c5d59262ad858caa73126ca9c4fed8baa3fb24a8c1891d9125366898cfd02e635224a5c94d2c9225442cd894aac9316742cf89beac8f10440e74ab78f762ada551caa3154a1ec45534ca98da632a210fc21f048d57d624f95f49bc7378c764494d938e26d42d2894cac8b0ae4763564388aa5732b20c7290e561ffab1fc48d0952)) (q (ReplayFast.packedGroup 6 0x53f6017959ea463127c9184c1d8d6e3072a77c4d71fc9527e015949e8087074402154e5856e56f22a8c4c90aa1418e0b29062a98b115caa9548f858e3c7218dc31b08a107de05981f7016d3da61ab8f6891730dcc45c518f8d86463aa44c17f104d51d6390834ea8bf004c118544f84ce046403e543f8a7614f458f477389661dca7dec3591f7948a69148540950f35fc0b88dc8950b2a1454187c5150d50d62aa85110a1e4132a14c6e92c75507e2a6817120e9504e32c839b0592531414f46a9831e06e435452c787360b249635021831e06ec81053a58bb25562989c4ad0d9a4c4a9acc35706964e92989c60718d52dde9ac817b26252da6a098b7716d61ee45b44b778f7e1f445bb541396e22dd43dd8b669f5b1f6c7d683551f19500eb26815ea7ef0b947db53dda6ba3c6c28386232afe15d29e5c4bf0a824f2c26d48399f7e413c2f387612b8620e2344c6892caa36ba9c8c2d51fa54dbe11082c128254d66a729313031236429a4c74f0f293e167c2853b0a7e2d6a98ece310bc238ba989d31302f205f46dc5313a9ca362a026c04d2a554a460659290a4a3158426a9250a623104420780b4a5eb02741678efc8dbf1b7c4068340a5b70dcc11688b8829b06840a68024a5970d5c8b241358b1610ca036c38d021201b409a527b898654c293bc1ff119923de1c38317089521ce43988f6a4b70dfc1ef844a94ef1c4453b524f8aaa164a413c827011d1c4e3898738a3b74f943d34bf7a3b602da471c8e317ed491620987e90f4d490e018931ca09b487c82651f58966119a8ebc36904fd13ce250849d09e5448e2a68177056655fc2b94c6b819231aa703c2d70d1d18a62ac874d0b2905b66058c0d0f922f0a06dc62902da036c68b4c6f8c0a50a206dc0db224601d46374c71a59646da637cc7118de1a240bc816d1bce00bc0b18e06a3431eb44015019896251242878511293a01442438039094215648aa90a10c361c02703c4b11c3a1b24157937b194e209424884c1097e40647ea866d0eba188c7e5949d1c0d329e36482af231d31ee7aa946b265d31c60b68dfc98df05b40c28e0302c605b40bc8de701b61a240178c7105921e3463794c10d1e193c36e4c6fa95e197c0328c6f011a42e444c8ca70b2e31ea653c78d0cbe01946534c6f8c6a1e341538c6f194f450432c864f194d31c60bc816d1bce1a24a57878d02c6036c32f8065096e00bc6388dfb098217547e482a322821654327926d194d036e0b686291a2e05e40b680db1bcd467e3238f9904c63c824b3c79b12cd467632c82c9283d461e86394fca2ab1cbc396847a87b30b141ec5141a936530288cc78d280518a6344817902da379c31491191116205470d46298c52448e0b68e10a233032474b8e089c3f0a044fb4689830e05b470b462982da061c70b823d9c3e06140b681791bce1a240b18dfd047a446476786292a95446625882a324f63b44a71889b1f86435c314c047220237fa11ec2a3024a10f4314878d29de08f488c4629887a04940638e1d28ba226c7e1806904ce570211ec267047a01a49278fc30d6e18a288cc0c72b81387e092802f011a20847e1806904ce42e444c818502da05e46f3868928be538c7018dfd2b22387c06395f28d13461c092802f09861b0c998918f1132226c15182af10563f0c86b80690016099c70e809d22d618d4283919f048919ee33d8689094d32ae161822119563ff2876c37f070e0922861c4970cd5089611282eb289532e68eb90c287bb0b2c25d86590d2a00ec8e0923b04423ff41ee8cb8a1cb02ec622502386c60d5414248718b764dba421c84310e13ede06395670372007c05744998a8e132424c4f89895211927acc5552869035e0ca80d69e8f12d421b447f8952121423f4f41857e46847f0448b8072122a738c2a91d350b3616690a89c5b43943494e29818247d2676c6590976129a674c13926a50d1601f91150689333e667903122813396280847c8f130abc3c48e62996b19741ce8e70990b173c9cf47898f120a9c31a809c990313342ae84a6915b13a427689c28f130a8c15382ab196a19646728e270f121a5425692831c491e2667282a705460aac65a8c851c4e1e0c7168a6f19021e243ae8659005e061c6748de707360a7c01182272306022c4118f4b115a07247144ce9830e00bc2a685e326d5339615182a7055632d46428ce18c660f62642c6591c76388c6428695095a513a65cc24b0702324e38d834a990b0bbc64286590442439432c8f89247610541108a6f007e324c125838104aa013c1424cb5896e196434a8d070f0e388c01f8221192632ae8aa824a99471e0c36e43d98cb212cc91d82210c6a00fc1ec4c959932073a647c363039e4012644c50f291d31f6a2c919d226531e683584d898d30b0caf14c55a666407a627c4fb0a25313625d82cb2bc530b693b88ca984f24649014c238bc23f225eac10902652dbe0c290a696db10fc4004b65a3120b940108e8e967f56543804b3b8ad2379223fd11908fd025e01d80968e730e2c39c4af987161fec62a4af388264292575d5451405106e20d952091731c2c1df8340913b1c4ca44485786d20a1208ac11526251bae1ee92428d37563c7d5869288571da4ad840bd817a3d621aed1c1097218d48b5926d0b1651d2190c50708550c460cf939084f7146424b84910baa) (q (ReplayFast.packedGroup 6 0x22647df84bf05524204ad786250c4e01c42f4930d11323efcad7862326a6141cad8875f0eba124432684bf0d76227c46b87251142213444d88a31056413c22b8f23026211cc5f98c2b02fa41d4091854901fa150c40788e288e717a468d8d0d02fa41d40919483058e151468a8541142e06b433284d50a2a1f9c2e443cd897e115c79184d71a122374696908117e634ba135c7692069093e038811b1fc6135c69c824f11ba3512127c0710bd212fc26d889911362284827882b1146213438341298d764eca08dc07109ae04a446e84bf00e24c6c69f8d690d924f4403888991f7e0aa4ad7862326a6141c313862510561b2408d800b166e048cb1c824e823717bc9a985071142213444b8883113e3fac44c8875105630ec61e84bf08e6145c59b811b049f2fcc6a441299a663a4490891911cd9047e212954280934fbc32f84bf00e201ac13585e911ca0f3401c809d1b6631946338c61283a1b0c44c889f112e22848278feb110621340248d850cb2143408f8dbb05920e6c8a3829f0046089c5ec95152305047e0c193a9281644cc1274049a09e115c0b5854d2a2249342b985090a16194432986a7101e2344477876d085a31b40f3811f025214c40d88048879b09ac04e8db3079a3402472cc4d1a251c1e0be850d024641d407e88e50a8631b42a5833f0e0d1a9e212940b03d61a9ca9a4f09867e03f2689c0710bd212fc26b92631132413c04e848d26363c6c9ae8d430c62141c36195111a2e0b2c5f983d299c71094a83426b9baa3134035826a966f344c3a2c0332991101e21290d887a702746a5834f084a0a9419f8b39166a2cdc3fe86dc879b524c92f8f3e84d712ec04e8d6719c6565c75986c31e7e20647e18feb1136196416593f109c64ca476585dd1e123c0c3c184d51f5d093e0d682df1512376208dc2a5084a05ec19f93f12816412c1e681eb07a609ac12784070e8a046a926c087249955863618d3e80e33914ab08070984712fc611547f8baa3f2273dc55b01b501c671a80712cf639ea038ce7b00e251fcaba84d7235a398aabace350f1255d4aea809cacff1b0caea547f897e34743c486c328fd39ee73d8d94a35b0b148d6567d85823b1ab3dc6c90f12599ab05c5612c1640aa72dce611cb559e625f92ecacef0ac474d50418c9a4102b3ac0791ff959beb3784dcace732d488a566f9132413ca0f566d8d92398aae7d5cf053d39ee9088e7aa4f700f4a064e7b9c8a59b4b37803d2ce6115c73d9239243a379c72e86bb010e154c2ea927aa8f70a2453a4e7b88ae59b4b378f65058e3dcc0b182a32ce6135cb3a8e311d361da4ad888c5119654cc7a58de71cf6592ca3d8e32aceb59ccb378f65058e59b435d8f7302c659d473d8e571c7a54f43b488cb1e9639742a385cf0ae559d60d28f72a43b12e4af184d5243959ceb37803d22f6398ab38c82b109e08d2b37c0b92cdb01c469443dd80763e2c91d822107ba029c0508ced004a1d64281862cacbf22ac41680fcacbb12349ae565b85a642a2038d56100e12fde8fb8bf6acaf155c287936880e338d472280470d8601c2b2ad2831b115936023807180e2236aabac6c31c6943460c590d0a0831da433790412ae958ee0d681c9227e379a446c34f054a2232b1ac63507b9558626b94e791ba3912a1bc18f0736539a89bc4b103221652891c659054141ee0608a7487031c841c0834c87d70faca1b41d7a26e3f620eac1d703ba07640ea89e2a0cf1c7483d50398176598a2d6c769224512463b086c52072141c2d6866f0922125c26f90670add16b64658fd51e96227c2d6856ea0731b149a986232ac240e2af9ced30b9a3b52aafc7b70f7a2742081c5870b0a0fe207ec103000a03f2852c5ef29753e364c5894307622612131d55f2005097612e826300491f6e3ed8f8c8f5342949f287a8abe312c4af2c4d52869530e01794c2a1e7115c2a390f2a987036c0484fe980ae4aa426982df0b07160c241408d811a0aec6a182c905763aec1638db30582027464688b71d5917f6243934088f70e6c0c794c30541023615d82c128e60b241638db308f63a9415195e528e63aec04e8029010a030c71a808d103a220c96a94590a8a3adc26685fd1fd111eeaf2805b899612a4242847d00b611eaaf2c2c705760b04a398db305923aec15195cb1d5956f62558b5d099a50d2addd4731d6d56a627686d8901b0efc406559f88822022ac8c35b1f2939c61598e70aaff3c1c35e8eb29feb0d647fa431f80f20c7c14248b9a4a20682406c70b117220343b6555983263beaaabc38711ee08ecb2b555386ce114a3fac35b06ce112a18dc7f506355516361930f8d763aea218cd711a961da46b343fb87f610c41ca4bdd9d9e2f945ee930eaa6306ac0af552ba7ce069242bc35910ad548629381130b890e563a283fb075a0e525c5c02b17153b0e0198ec2a51712949455461856e5482963c659258d31be0ce8c6ea8470b44a114f598bee3d621aed46106b932a62678ca8aa1f0bacb1a4b7b87862dea60ec7c118394ec60b893b0a9df1314ad454e58f5e53ba967c02f29c9338616b8ce0a157133c9674b5d895642aa438c41316b91f8627f88708d67104c3f04335803a45ea027c335009d017e35d86b28003000402f515d810e45728b6c02f22d93c8e35d950e9d870ac47914997932e3b0aa90c02f2b75) (ReplayFast.packedGroup 6 0x122239cca30d2908d643f80cd1eca0b0c04e8c651c2e21fc25a8c6508e60394446887f019a29fc0cc816318ca12fc36484dd1132225c415884f11063b2c019803d096a0cfc11a810101f2099c08c8531292a01f2446c87f18ca03347b282cb1e0d21fe632887f2aca359a43fc87f007a31946308e191a0e38046fc803d07b219641658def228e0a04acb888c959b0d3c5664c61807a12d463280e522e635a475a90391d9e05bc6308c2b1d2131861368f3f054a3182632c08908de012443f8c65011211bc61580489a9306248854d3383324e42689c5e900e131a60198189054a0cfca2f8235854a0cfc11a4c6598d231946fe4d0783323bea634c08908de012426b845718ca31a468380cd14fe598c0b191ab1c36387470195450db224249c44d07896a00f405d903901320a8c6838df31bd21b249294d07807a12d404c82a31ee6058c68385e12216346436490409a0f34343f38ece98d3022423791730091319625f8c648e3f1c7c9a94c658bc24d2ca0f4c61867e30f6b38881298770d541a34c2f819a420a615c0bb2105309e03a8d6688eb12fc23a43358596196419a8e2c966f0b0c1108fb52b9e029c253497d85520a9476748399f7e44e482b883891df1da4ae190a28edf157c253476d89aa4952329c5ef19c509ae135855186420dda2a7c50726a5093e347877d2349012600480710092093c2a785e90aa21aec98688970ca63762313c03704424dbca82804d213d15460048049049e135c3b78071008e45242a7c00900923754127c0710aa2153c114850d049d153e25a86270a9e31a46b8462780e23f8c2a8c0710aa204a425a86268aa301c426b88dd1e0e3c0c7598f6b0bba1b0c05c876d1acd012600484bf08ae01c403584d7009215444778c670d76010c7918db31b0a00fc84081c91b764ecc6808a8904420b049b782eb009a4fea47bc39b1fb923be00480491ba9203e7ff8fcd1c911546004804909ae15443b7cddb1a0223748d6463d8ac251ba2a8c071001201247f18dd4809312d4024807102521544313cc691acd154605e84bf0aa2350c84084bf08ae352c7918ccd1a2d09ae3b490c304d5093e2f784bf09b6226482783771136228c0be8123246e093c42f85428aa302e486e922d2a55012626a84bf00e2135c2f784b5059a15440248f071ae2551475d926321ba578c44f88a102c60a8c7f5884d0a11154603882cd09ae0174093848d231a1b64aa2937c8a9f135c024cf6b231a02e4246400987a601242b484bf08ae01c403584d7101e197c2f784db1132227c44b88a11f7e235c441884d0d761934392809d18c223dc6ec85192af211c4004800f008618f42a8854f1b6623bc1548ce329b219bc313876e91ef027498d8d010bde12c463384d7008636cc15494d90c4657c499048ef8f5e1e6c30886db181e22445fd480f87a60124038880f1bb6135c47788dd1b6523be2f786c32086225c4508893109a3764a778d8510ea338c6dd48758ab621d2471c6590592341a43ac197258d203e9dd8dda87a701241e98071013a203c2f7930d113222847df882b109a048c43a88e291cb0a8c5a08e7091c74c34450884d11323efc32684b9097e115c26b88dd0dc24374af18163033e0a8c90e81eb1d3656c41d68dfd22ba3ada43ac12300660aa47978ce30c464d4c28391d109721b8486e819f1c05203e038809d263601ac26b880f11ba350a407c5ef261a228442688991f7e0aa4797862326a6141c09193cb0a32338c01e940d185e57c476647e7805a25f2383c2c71f390f4e024807107a6027438384d711ba1f9c1638ecf101e1b8490e8e1d10763c2a407c5ef1a8a1b0c21284e320a2541a3f3c4b92bc635c2383d31b00e10f4e25c807109ae1964165809d0e0e1e0434986b70d9e17bc3b695e31a8600f48a3905307a51db69f090b08e0f0b2c32c84b900e21c1c2f7803d228e414caf184d71ae642a435f83d31a851c1e1658659097201c426b805d005a17bc7988fc31136138c35b920b0d261e1c01e8fd30c56162c246943a8d4f048c50d4665880e3af42148e9a8ca312e428bc55509aa129a248c7b7139d033eb2988f68093012406780710922145c04e931b1a0217a425f80751b664c1444c882b2102225c6dd86c908ae135c36c8f230c9a36141cd86511bb2182c61346518ac2072432846538a8e003cabc465182c20384019885a8a2f01240678dd4892301240678dda879b038442d411b88422002067c4b5092201c41e6811b097e027428b8651019e2fcc74d8e710d76142a328c5e9097e135c17786c921024c1444c8bf3017248b476686d90a8e2424a624517896a145c25f8457019e3c8c6fe4517896a12fc8408517058e578a28bc4bf08ae3c8c701450b8ed217a49f58899209e3efc88d4509806a02e40259055206e0b7c0d68303289e0792248c3cd023612fc038809d00ea3aec361948d02c601d475d84b52bc6012c05c85e9006a4fac44f88a11fd6213424882c71d9d124621293f1289e07aa239c0cf1d650f3608d803500e2135c78380b900ea012c75986c91eca0b1c36c8ecb084a2664b2988cd11ee01f2119c5ef29b1004e0098232849f17a428681231fce20cc07e411b80e2046c2f484bf08ae3f8c1278f23261a22641e68473092110ae159842a89233efc26b88dd1a162fcc738842b1d3511ce03885e9261a)))) (q (q (ReplayFast.packedGroup 6 0x2426b846f0c6a30846f7818502f2036c74d807101da1b747034def801245ac31a804926b632cc35b86bf24da308e8bb8ebc9843012401780090c6a12fc26b918f05465212319cc21009200240c280db030e18cc7654c2180123ebc024935b0d8637ba576c18501b64024767483d907a01224d2c17901b6562c038466b99c200221e1c2ab2911047e33583c32a0d01260248c231841012608f8db31c06047ca2e889b114622647df846f09ae30840e886bb0cbe1b644d280490962002401f806b15da4cbc2838c670bde048c2a085192bca3762576c04b0c9a12c401f806b08de188c9df866d05460ab46338dbb04424dbc65a8025222a143c07584672b4e4fec84f807915d9380e61081d109ae237408f8ddb1c06002426b91ac9c0f1e347035041896e52926c0d44122d501262378c2103a201224c0c9811b01269624680df134940b603b902c809f013c1255037a1f200fc997954724d140d629b89a69fc71534ab54e2d8a52088408a4c21984211bc0388fe31c5a047c03a8ddb1a021aec81a4e2d89ae1b647f1811f08de551481a8d01235603046ec8e2d0a3236144dc810f2acd40d608f84bf11b6225c44192bd0a2a439c4458dd89fc73f8c08f800908ae376c6ea957b11aa36127f1c11f0012115c6ed8dd51b66551494e957b113236147df81b92a7a560c6dd4fcd8a1e45aa7dad26d23f13ebe31a909a8edf195c3b74c2198420174701c0091c03135c9954c2188de01c47d780c100ea46ac70084b7023e135c2378db31bb21b0c6104e01823e38047018fae9c03380408f8dd49f5f047c6804f9d91c63b3279fc8992172436a791c4b30f021814a76964124de1a4a4d1d0e71f6232f223acfdf00e103b63029292801311bc07684750012576423a811f1346376277dc0e502de0402748c555018e52e426a82bd232a0ba4b1249a3a606268a613c609138116de15f85b6934703b423a811f279911d604e80ed08ea268c611c4d728cd268e61182b1054611bc03880ed2506309c76580c71345308e0768031184651946134c6585a24b7a4d1c43d05ca570419482670d6e4ed22dbc0c7089e46241728021065202cc057843d295606e48d8447588ea11bc632447580623a4477d82b101da11d4933930301164eec6838ecc88eb11d403a93bb1ad511d626b846f0baa11d428c804100ea123406389a113460b942db80ae9df700c425f8fc91d2203b423794650b960bbc14185d50bda01d40638c431ad635cc26a81c121ce32f4a5693729d2303b425f8e91008e3c8c15182b5056233ac767843d132e3bea791c0ed28ca3a4277dd2751c393a4603a8c8d1ae139ce19f818501f938b625f84570baa09ecaf084da9c374fdc06d4e1981b652ea11ec17900e103b608f80ed047a36ca6f4d2c3222d08f60768def01da11bc70c8de9047a39bc696804700524b9c9338071011617e4aa580db030a39cc9498e9a847b3864076846f047a01c49738d42847b03b470c8c8d006237a411e8eb71a8652bcb3b9464847b047c6a28eb928ca499c5ee808b2b6a08f270cc0ed1bd211bc63291ab1d6d37a6076809d08de00c46f482a3056a0ac474d8c65096232c426b8cb31d761e3432c91410d2631bc36e4e17ab6a3a6a3bac775100103b6076809d054e59fa1fdc3ad07f5341e43a80da8fcf0aac7bf40ed9c2e02742378009023e135c25886c301da376c3f38d01235603046ec8c218a3217546108ddd0dba1e6c4dc8891139d30863028781136a510429185570b191f9e361811f008e341cabc851521ce3762076c6c3023e135c237865f05521f9ca2e88991f7e56bcad886230eba03b49918c6718c61b64af8944101823764238c519137103b6258811f183e30840768cff0aaa17e4af8858c81db047c6108c1f28ba225c441864d097e146423a944708e2003c678863b0a8a559cad09137236a03b41d090869c2f02742378009023e375408f84bf0bc2136c44d8fc31e7e38046ec91ab1a01380613d8e009c0746ac6ec4e01897e178426d889708ae552423a4df3a28653726f7d2831d6537a625f947e9a0f12fc79f91432579329e979807098cb20f40384c618d920abcb33487f9e720582329c18b2bf510ae25f83d3855e1b244134235805e329a08fc235023e065425c8ff7046a44a41e942cd855a34ba11ac11f011211bc705804882533efc215411f846a12e463280bd023e37f443f865302520b3243fcc610ca608d425c80bd10fd3186329883b03a201ac08f82350972135c2378c650586578c6148d412be2597243fc1d107a7022423783d2859b194c0e8808908de0024166865303a211bc0448009023e08d416c8eba8ca708d42378509a25201c208fc87f023e12fc36484dd11422134284823508de01c404480092812194c7014509823e21fc11a84bf0d92137444c889f1fd62284426883708de01c43aa846f00e2059436484b901120024a048d0718c214247664d0788de022400494090d9201c49d98d4b08de01c4630c6c918c1328e0cf90dc8a13578c26a82a30bde142208fc87f05de08d408f8c6505b2387208fc87f08de01c4177823518ca0b64a048ecf097e048c2f7934d023d0b66a0484d7238245ac31a82d906ba161c2c587290e561fd434788030db93196237887f01120f4a630c1230bde410c828811e911b1234580487fa25208d6044846f046a) (ReplayFast.packedGroup 6 0x6fc53a4a8baca611323b2c76516592a0e57b8ac116552516a5594ed19d91f5e35f86c11d590f1e7c28944876b0ed453e8b3907622d0a1dac7d7078e0ed45bf47d795160ebc54147d595422e9c1d88b948f771f5c59e87bb0faa1f0c60c47bb967a1f5c5e787bb179520d60c7960481b31e34167863522d6143c06c9163106a43bc1ad88eb19264ada3decbad17d21ef45f64e039fca182459e498783364702162c659058a1a4a1dcc987077126164c589cd0766261269bcbe917da1ec45f54c45975a380c5c649cba8d645aa4e1c49b20fd1efe4e187bf13961eec4e749c3938e270c3dc89c087bb2b3c1ee4ab5838258ea18bc3172aad1bb637b86ec848b3d5412245f38f5e17ca3e6c7cd15692dee3958b7a8137311404d4cb78e5e419a655c4a52b9d0c7e1c3831e97570d7c5d54c538aba479a18dc3e50635307667091568a3b157428e4c1b807e426202fc4c300bd2f5e7cc93c097a712c4a1a46df8e161b7a5c0c4a52c011bb63768b8097a300ec655448b88be122a5d5c36921e12ea676396589747314c87d4b57894658a23b8c4bd0ee11476075851c965b062c9b5436b86b60dac14249d197ae34dc5f449a980e238fa1dccbcd15260ee45d1425b9d3e36ac12d8ea0931326244d442038406083c2c9494596ae285a2d1c5a30be62514b0d8e4c933b04cc39949478392582a3e9cc0b165a30323e4c7c9128e1f343e989d0928f266c3e2899c848b23647b182448b47396c2d18e52928b177c2e88e4a8be717cc73085db1ca9250e4a389450f8a250a4e9d64b0bba549a3e8c9cb139e1ec44e647b7981e30343db8bc28f7f1f443df89d2974b4c2c76443c187823b225c4c73d10010eb64cc898b075a2732248c99909222732596c7b1181d1f065c48b2d0fa61f044e94ba1a0fa3b22596c9cb0f7a273a3e4c9cd13961f244cc4ab79fea506a4b4c0230a090eee1dd8968952b350c0908e34951f140401247cb93be2a3c54a416d82da1f2c60887d3178d1f2e3e687cb0f8a2f1255ac7b30f962f224eac9d52abe32dc4cd4ab3965a58f458f4aa3883e1ea24d3caa3156a2adc5594989934e1ec44d548eb8e5e23aa4bfca1b16e214dc5af43bb87760ebc99243bb92fe0eec4c44b9796fa2e5c5d44b7d96fa0efc1d98ba096fb2df41d68b84971326644cd87b9133d261eb0a8b9b074e2eaa324c649130e0eb41df897e82ef05dc7644b7b8e323e5a0bbd16902ee372259ec7d71ef6302c3de8bc287530ea459e8b7b17120ebc5d2412f97a204bc60d8c1d0f8a2f4a1d4c42107522cf2692c5dd1a49396e7828e5a959b451c566501d884a177480e4ae98eaa343a41dcee3207638221f5ceb71c6a20ec6fe43ab92c62b5c578809314e60ec41d583b915d22bdc594837f07d5450ea398e34a27317a4aa05137883e4a6a4b5c7af0c1125a64b4896b074e25b288dc2df03f1440e02b92a9230a037a86cce6f05563b32864c4270bb64072861c78d228142c646d868ca137208c4258f2ca10f14542d34c95992a02c2841c03109824962835c1230a81415ea0b89429fb714347ed5055854e440a73bcfaf1cda0aac73b50519f5e39a41558e749f5f0ac47d7504ba90209fc1ac85249fb7173c2a3906b2735096e12d8ea29f5f0a9c74d4e078a8e062463c4e03877e2faa19ac4b3069e1c84318932084a7094c13f409b89760b2c19a818d01350cd625d83349c03177ca7b417782ee35fa6f7c1150a5135360cc8ec8999f00748e34c83885a17ac0f34c6181ca333a614cc8324fe379a611c48d23e9308621685eb1785087e0e281c7043e432413c94b495db1bd4253439f9056213c634404f807218d41ec82c5044248ec1cf804e91b7489425348bda8fa3a6a41ec83d1d910e5e1cb8d5e907b1994aad8e2e8a0714645254475804a140c077442ba8e63d6a1cbd4731d5909c64458db0809312ecaf1400980121aec1cb400980120124237883d239e01c41cb842b096209c40c280db1d9e156c63786bf1e1d10ae2158f06872f5934004427184e2002201bc343213e4e9a004c03728ba11d4004889921720e5c875846f0012226485c8049005e269404544bf856e3dfa01bc4bf08de135c004803721de00dc6b844bf806e12fc45e889909b620f42f08d68917b00dc02490b9107a4b046b4483d801200dc700447588ea42e444c945d08ea42e444c8037107a22f4004803700ca11d485c889911b61adc25f863522d64ccc614926d270a308a45ec03708ea42e444c88db2ac212fc9bf8474907b4cc46a246338c6a381a23ac04908ea18cc7bf866b856e0abc74d46338c660124004846f134911d601b804908ea47c46a68009009211d48ac8f7e88eb0e5c01b8049001218cc335958c872f0124237847484eb562c06d426f887a08841728397117a09bcb0c827509464582215c049258659e2138d32d009100de03a846f009200dc0bc807104e2061474d80db2b16002201bc46f107a01c421580370c6642e444c804b018249cc75b86bb246918ce8f88048885700dc215804884e300dc6308048847b4e9c78e403780ea30846f7863309ae1b6475d863300ca0024024846f047a03040258037298e09c46758fdb15d900de3618633001200dc237804b018249cc03e8f0b2c6e11c2610c633184137be31980491842061c7834c21809255149ad463380123ebc31980650092)) (q (ReplayFast.packedGroup 6 0x117c37d852312d60c2c3e68eff1dae4a8c28c82dd16bd1f3618586fb0a461f34480896b0a8103d65268bf101ea2e4a444ced70e2714645268c030a7a2fc237dc6e9223d08de18586fb046e1c4cb1b8888930b36f4480cb430a322fc2389c039010600846f78888846f00e4389823b046e37bc48082af16a524069098dbc8e2711aca2088888df71c4c37d8523061622269098ed684af06e412b471392d600e418581d70962198e6e685418d323bc224ccb851b990b5635e82d51c9d0c5e0928a5685ab222418b82d50262048c24c94091d920ab41618a1a89330a041cb81310246280a16ac30b11120c5c2a0860b0bb226144d8890117ea141c22f8c090e26246448d8d5b05aa2d9c331866909312fd63058bf50a1a3bc24d8c281072e2c724c2cf1b26ba1c7491393408a8312349ae85071c9e357c2a08ed6862f1af44449587062d229625a848ba892122ca4e43adaca649da18bc889007a0c2c18b944101723dcc7b289011372162c2c3819f24722704764859d0b36253c4e7948f083e261492d83ac862f00f49a980b91ee63d944d882a31202067c7648317133210944d48519114a26e218bc3171fea3c64025807c9203182c48089c085ab0b540498ec903062a82444c88901be1af40988935024604946914889877222225c2c6411de124062ec85cd1c9522266e6830b1112393c76b95551abd222618583f11112373435e94411c9e3b5c2ec851902f22fec2c38a9e914b148c37486fb114a18e2444cdcd0d7a0fc41578039265e188c44448a5ac6e14a41ac81150e7a08e45b8853d14352226727817912010fc61f8830a865b193419643f19de22e146e643c187e20f022a0d4590a32222445285408adf151c2e687690add150609385d90a81304648291ff25a1302e0bd9344979f0a8c1568d4d1fa52f0635e893492171af4326890b24052eb634c8ed2974f1d74a534b85855e1a624c5c3fb13152e06a2990f68b47168c4e04b7f8a3239f25b4c859094d2d2602580c100fd1f363e68ed2968714346e44ab18c0a2fea532c60907f927166d48381010525ae15482af1b3d1f366de8e790d310c2e75b8f0b06161f3461587cd1dee25ac4e2830a82af055c01249c585021b246b595bb0176258a3e6cef712d6376415787cc92d73bdc4b5830a9387121c028803911e242847e795cd08fa1cb424d84a308d2119c30b86371eae459427e870120060da41d080ee92d700247148ee286170c2c785485180a23e0c280823f29010c2e1858ef700123b8c4288d6b1cba12d436485ef024e4d0c1339473208622844268ffd1fee188c0b194d905ee07aa428c06b096a51242438fd900a2339c21b88f11f9e13f42408f5724ad0c2e7858ef71bb20abc18547cdab9635aa1dcc487007217f426983b918951f16098812512691ee609881231269004e00996388f6f182c7f689c08ecb143c42c4739827232da389c1270262295a387c2af2b951a6e42c92b28d2f0e24464882d10a231a22e8cfe3243615d223cc101085347fc2ba42498f0a43e401f84b1088231bc95186050ab2155c8638809222a088c38a88f904910ee69e1847885a700bca64422b858225da069c0d30fae03663cd869681a7596c06980f305a61e6c2eb878d1d921e1c3d78fab05de0a0c4e38dcd19b20364727842904562f2418c83b916d20ac404e40d98f1a3b24177828301b2027415882bf16d50ee625986351f9a4692169c79b0f5e034c7d5875d01e63bc46e685d1138e0b4c0638e4e85a7151c0c0936b0062307404e40d385de0a0c07984b30f5e0ee416980d30d261a6c2ef85a319162e0234dc68f0c6212cc3d7869b0e1e1edc39c87d28e1f1a3c31884b30f5e1a6c38787cd0e721ee21dcc79b07721a5e2eb8b4287730ee4177828301e612cc3d78cd90d2d0ee63cd87af07723f945a143b98f3603cc32f8ef11b9a151c2e8870f05a24bd41dc8ec88e1f12cc3d7869b0d1e1f3460a86310f8a1ce460946978d1a49b4a3586930bae05b4aa889c48d1b12cc9ba94de877300c43b240f38f5e0ee434686111f561afc3cd89cf040a082c5588a6512d616140798bf88d1b1afc3d783b91f56176c3cd8c0e892312cca4e848b260d0ee62ed86bf0f362d0c004870f0f5e184425987af12d62dfc3f887ab22ce563caa883550d1a12441a48205167a0ee42698ec489231ebc3e4869709211c3e35f85db0f5e270c38786110f5e30345a187b70f621c4c605470f8c661afc2ed84b30f5e1cec0ce870f0fe21eac8b3958f2aa20d543468f9507e9270e35f85db0f5e202e304873a8fe304bc10787d08e771ebc6068b430f6e1ec47b38c0a8e6f1ebc39b422b8f5e272c46c873b0fe202744058b85045a08ac5e0868b16911ee63d987b918211c4e38987390c62537a39fc6310d190d2631a83488e1f12cc3d7946b1eaa1c3c39f873718f64c8c4e1846506b20d5c3748019091a14943c5848296871ebc60795511f562d0a5bfc69728d61c3c4e782052be91ede3d787b716871a5c0b649c58f9a0c644e387b313891f363e68f77178d0c361868a42967b563c3d28753094d2cae0bd8e008d6b134c02b879b0982176c44b8b2b0d6a224c16f863b200a4c042414b3982ea52ea596d4c715152cae26980570d7e176c264879b113e225c35a88d7112618ec8748483092e421a57bc0091a752b0606087ab1f26) (q (ReplayFast.packedGroup 6 0x19cc5b389c1012600f4a0684b5154223bc287851110b20d3c2538b950afe0f2c60648efa6a643842c843c5807a50341408b1d29d2134c33983c50262280a3e6c30b00de08d40758321007a160c2ea828100d61b242609473260a2c7444c889f11363efc7f58fc329d2134c034940d0ce60f14154809c878b04644b18ad70612024c57583c514e519ce25a850f0a2215e45b443c5a6a6188c33983c51c7916862ea94d88b0708d4894832088eb181458e432181d608d4037830b037a1b2426082811fda182c48c891b09b22c7444c95970c9a4bc20dec05709a600f425a80bb1c163d949548a43051a06f41448475094d08e6ab8832111dd03ae11a82390b0643e4a04805709a600f461294e9096a0b0c1108f65280e00945e88b370a0218bc42c84830c8603ac1308c8e8b0701bc11a82391fda015c269803d0d920c2c26093050c16246448d85a0847308d403786c9061602ec7b9939d2252270411c8abe846b01bc11a85830c4300246e1423580de08d418584c10b0601c42ee86208b070ee42c147b99b8e18146df4235861601bc2c18325046a00246e380090baa1b2491a8897018224244e08605121636fa2c1c06f0b061f3436480df12fe1ee4679497f9b2a1b2406f90b49203173c69245838b0637743e6c30b046a01ba2c1c06f0616160c11a87cc911b09b4a2847efa68255f480247cd8d920a041f88b01091a134c02b87cd0c0a175458e47cd89821b2426e889f1fd6245448b85d5163a07e416f83031be21c4e2a392608cc3003c86b458380de0c2c2c186608cc748244604661801208d46e145ad8a6e2f6a2c1c03f00de1b2418584c10b06181426e85d51232246c26980570b4308840128fcf17f6120c31d85a12821160e037830b0b5a00fc26085cb260a227c46b822109a6015c0fc802505be3f3c2c146219e7e4c122d6c06f061608d46ea86c90b9e151c48c859d9236504211ac4c104690fc6a398d008757014427e84f92c86009216ad61114850816302819d08822d0c95194190435046e671802f22f2211a07ac11b03cd01be77e86bd07560b5407a91c507560b5407a8d331d9201bc18582051ab60fc44658f4b03124b421f8cec90712356a102c3ab05aa03d418583f1096a0b0c7fb82051ec90fc66998ec9179e3bc42a387690312173409293dd13822a849ab8a56847334cc01f80bb09a6015c7b98f652552290c64c939d03de0fc411c80251f9e19821f8cce90f5a401a07acdcd05aa01bc1d583f101ea00fc18586211dfe16b476482ad0c0a198ca20848d17b62f8c2ce8ac50372566a331d0f7104a3f5401f9469265d16b677f8249a62a110430295b7049103d66e6830b05aa01bc1d583f101ea3b242d68d630c0a088461b8c39030a0ab40178091104220b44128fd5096200fc02b802501c21934845928d0eba141ca5381011a220eccace45ada1ee208441688251fd60b5403783ab07e203d476482ad007e015c26980291d9216b416f8125030a0c0c1338221004a3f3c8fe86619eae120a07ad4e901e918866a7848d0a3238b45ed45ad9b9a134c8029103035a566a1d5c6bd07551266742913487570b5424c912900de0a041cb82d509322f3c77890391d921da45948f7d26a61c641d54499893201bc1cb828105aa0c2c4b58ad705ba16b40ce8a7309623bfc6e68e7b18dd16b61cb809d1b9a3bc42e684d300ae3d4c88d89b0893301bc1cb8281111911c619f8e8687574d241d5406f8d7a01ba22ec18b08b901be03783259386091a12ec0cd1149091e2438051007210dc24d847d20023f3c12e824709f21bec23542479e26412a037c2d5061601bc53f885d019a437c0cc8f650586091a187d4410a524d4c11c8114848f08dc1879353027210cc5fa8246861f3b243118f7d048e2dfc28c8ed32be616b470242479d9230143b48ef083af12d401c935d1f4e075a11bd4410a461bec9a9406f85aa0c2c11b84990c420c3c0379323048e0c9428c8edb1b7a18141578b670a6614d45b8941914350c966008b5f0cd20abc1568c05064a3742123ced706160b5411b84990c420c3c0378dcd0a32300466c82a3264603d4764802f030a024454f881d0322162c7088c050cc2511a07aceff19ae0922037c30b05aa08dc24c8621061e00e407a84710442091c125806f0e4246ba238c4711b7a0abc3f744718a322d7c157890081eb0c2c11b84990c4203d41608ec91b9a141c1518ef10a8e17340c592f681eb0a8c07a807708e103d615180f50fdd11769d190d081eb1464389871501e90c3e22f86370cc61f3422e82a3055e0ab41878dd118be0924764445d88be18dc317845d0c4625fc28c89850232546a4bfcedb197e36f46608605218e4a1c4bf858c930b14643898a4d17e23d5429d8ab092ff1d74a9794c28f9b1f344bf82af130925fe5af8b590a62286c03b89768f9b1f3403b82a308e311c43f7cbad1b791f36120862312fe3d5439e844705823b243e68519149a2fc45c98bb90a760efc5fd87ef180925fe1608ec90e261f366de8ed32be6151cab88ff321a1198e03d8f81047625fc15787131b79188601c8e2c89330b54185896b0f9a126460182dd1dfe110433184b12646181498a8b4318de1444adb873d094a431c74e83570c8e1882331c96b0cc5300e5af8bf58a323b5a5a1c6050f0a567a24cd441264612623e6c23705aa) (ReplayFast.packedGroup 6 0xb543108dcd05ab00e4007865f063a019427083751d7a18143c0964105a90dd632f84b30072150c243944922ea014424889c5064e31ec78686c30ad213042ea8c7117c62e345f4820f0b0a0dd462286df17d5150e32f8065001238e42a18ee71e4600bc15193348a8712cc0048eeb005e18143c085d50d8652eca5380da89c30c74007800909c209d477144e1801209d43208edc864f406425986050f02193c10181fd11da520218ec32706390eae2c08fe0864f00e40078cd71dfe3364302878105ab1a34936850f22ee488c22f86350ab2193c0608b4903fe0b5218ecb851ded0c2eb1b85291b0201f41ac91d684eb12cc01c84872892527431883ab0a25096e018943881d700bca5d407381d601ca007c00f00de3aea11bc519064d03fe185806f001e3abc2608db501fe4bcc71b40ff801e01bc75e830b01fe3abc2ea8db5098209d45b78e9a81ff003c0378eaf06163ad42e78547261236d2007c06f04b63ab41f5825b001e0c2c03782371d5a0344ac384d31c6a175426084b50ab6129c325803d280e0a8c0ca8d43152a136c0158899113606bc7df882b1f86228c005806901fe472c9a940ff8056141c5c5854301fe584c42f430f82f63a6a11bc25b00de0c2c11b8e3522763aca11bc00f04b601bc1858e2f1d52174c30582371c5e34f4093813102fa14344998a3d13c6291422f80930ccd08de01e84b52b0e578c05c8e9f0a3226d4187823684b7003c037830b1d5a096c0de84e115ee44a418e8ea089c3437c42e8ea11bf2175422b80870aa6498212dc30b00de003c0de8ead0b9e130400492ed1132413c81c8e0b1d363f8c6fa4205801239a2068c0091d49003e0378db3001e0c2c068806f04b608148e685d501be130468e80290b2e3f2444f82b511ae388401f822100ae00947e78fe884b70c2c068800f077208162608ca6801f034418584c10bba01bc75e820504b6175413a86bb1b5e13642a38897001e33d435d84e084b717740378ebd04b609d63c284410c0a20145a192a3033a12c463794190ab256b212dc20501a20c2c2ee806f0982329469f80290baa165c7e48899056a42e47368275220d08160378ebd0bba0344102825a85ab012c5a4808125d23cd483d836303ea293a12dc32500123a84286825a81a317740378ebd061636b43788e2f01a234f406f82d502f23f7c090881d1e521d548e98df685ab1bc4185806f1d7a177406880df1a7a38bc6d68ea90a8e0604940881d1046212c16a8dad010a4b52068ce2f1b5a1c4c3c284b107723a7c2ec84c50a3205e47ef8123005e0c9c41088231bee20b442581972932034428381ad250a03ea389c7131b591bc603785dd1d7a0c2c3e68dad1a7a00a43788ea90f0a181495184b10a0e56ac6fb80db024a03948de47cd80de177475e830b0de23aa4102c0c104091bc62a386f11b591ede24d84a118dd1c4e3208ea88de3173498445dd80de0c2c2ee8ead1b6619ac26085d52c66350a2eecead0bba3a6c00484b10de236ac2ea949d0c46536415989c31b31120639684808de3130474d85d516dd0b5616a8e9e8c3718140c881b92ace084c10b84471f0d17762ee861a8ce7143470345dd9b663a6c2ee8eb28c3736b43358e9b1d52151c2e6845c8bbb19ac2a385cf08b9104e2ec8ce286f34cec380424d85ba28644bb4201898a09320cdc50d0add03ae40484130ffd01be0cd80eb00de075e0048ee8833708040eb84b5090e3f64a24871d114a014401e819b1e8e186ca049217032a024c4289359048f190cae641d78402091c075806f061644a42ea86c31ae2138c450884d06f2075c23ad3431cc50de6a048ecf19c6398a123c20101d60c2c03784c1048e0de4b368f071ae2498c093889b11423f0c426806905fa075c866816303064e4476743798baa182c0988a5706430494124c1231a55091e0de8201864a03ac6ed820100de03ac18586c30baa4f3c7314235aa9e2262100c0eb1bb601bc361806f01d6080418584c10baa48d46388899217208d414081d708ea3a6211acf0f04921f9c767420180de03ac6ed92831e0d075ea398d7081d701bc185824701d608d40eb90df00e21b242ee84b501725234af189c10546161ca80935283af091c075823500de0c841008fed00e21b2430587b7205a075a100c235048e0c2c03780eb064208dc3648a7f10ba03347b285d503a226e44e081f1040e0804304894f133224d42d28379139e1f7ca47898b13990c863648c2f0c163fb405c89c0859b1b8c378424781d608d416684b52892527438e8487048e502447882c31f9e4d648b295cc859b08d4075819b807a12d4a24848707564ce2075c23500de0c2c07582cd248e066c03880091aaa1b2401e83210b4351cc9a1432180120b0ca03883a8337188c0cd8fd305461682166c30b00de08d40758321001219cc6aa828100e217743648d9b113e3fac0049473271e245c48a82cd0e263b02166cbf3059919ce0378009061608d407586c92072160c2e7939b1132413c7df82391d89160e0048edc864312d461580710bba00249238623064253641e2c2ad1d890c863648d9b113220dc0048ccd15d20b36004883a81d7160c19080eb046a00f4037830b0f9a50341e282a905990f1601e940d0baa01ac36484c1260a226444f8fbf1fd60f1445e84c1260a22647df86c929d2134ca6c862326a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x428a096d05f1d9e0abc6db40f38876200a078c6d9013738a40b680f1013604b48d580f31d6d05b6756812d82da030402594c701e2026c3d789cb23562b043eb812d0f8218cc545416d81e205b48d584c3013603cc3eb91ab0f5e002409685ed1d02437c638862082db03c404d87af0fae05b40f986331d92109c060804b165a26620f9c0f102da00e404d87af18f61f5c060804b23562b043df87d10f821e347b4820d236601f20b6c09b0fae1ebc096c0c123563f9461340f19c5204b407881d6825b3bf4078c0f1185e03c401c809b0f5e04b425890f918f605b465881f3090e4064a4e94490c5e143c10286c5041207fc0ce822b0b26080c10587f129023e4411d8b4483ff32c41048e9b0ec607fa104c4b1091507fe25894490a1e527431780390f5e31ec87c81ff0f2216142c58b7b0e9e1eec1048fa9290208ec1da4205813636b496782051d9107ce0f9816d01a107ce756816d825a12c4107848b041e026c12087630eba07cc363812d00721ebc0788c7b096209340ce8fcb047e05b43e887c9196a3dc2107c2410eba04b401c809b0f5e03c463d90f90962083c2439019293a5124101862f0a1e04bc39590a10e021d4495984d10f5622441b18246841f07cc04d82410ec61d74363812d00721ebc0788c7b0962083c126c0091d8909060f9809b025a00e43d78c7b1c5203048d58ac10482188436382af049a2732120c0f10182012ca63809b0f5e46ac560812d007231ec54587c084571deca008cb70e5a57320f9c09b01e207cc1208dcd0ec608ac764424d92ee0f943e042419b9a026c07881f3048208ae15786c704550906078812d0072026c3d786c703e6273487c87910e9e1d2c764824d0d8e27042c48585265e088414f82411f1909360f9812d0072026c3d780f118f643e42e5824d0f221d243df424d813609340f9c09b0d8e04b401c87af01e231ec25881f30eba1d8c764820f833a3f2c11f816d041e1fc47cd82c1168905b63d7859302da2bcc3e9423f8eba1ebc2e587c70f9e1ed42c98bcb15e630620f9c09b025a00e43d780f118f643e40f982050962527431190190d8e1ebc76482ad084e41a4133948103fa082c10485931f4a1eea0f9c09b01e204b401c87af18f607cc11f86c721f21ebc764842704ba50a43c8874f04c617e410585850701098e5e18fa91f721f5212ec667181907ce04d812d00721ebc0788c7b03e608fe6e686c7033a0abc66c8cd70582193c2ee41f38d8e3b2421385cb21f212c43d781f30f2215643a5874f0e921eec1048fb904c608842c7835921da3ec422f83fc83e7305c5e6853f0412298a096c09b025a097404d87af01e203040f986c5139a1e4c1a2823f21f90d1609680d103e509763b08eb283e73ab4096c12d03e61d7404d87af0d8e17b48d5880a840b121c02889c311e256d42688ce483e7026c07880c103e604b436385ed01361ebc01c820504420b0465a91ab0c122b0439d87bb0f1e0f8431b824a847f121c028825d289211ac24d8637047e11f43c78fcf0a021d3c810425d8e3204e43c741f381361b1c3d78793139a026c36387af0f2604b40f981ff890e2faa0f9c0090f5e1e4c36385ed0926303426f820f11322f3485c842721b636da096c09b03fe07cc060809b01e21ebc1268221058232d43c788d30dc604b2126c6c7139908167af88d91ec63d5499341f3818207ca0ffc7611de107d6157897683e7026c363865a825b1ba4373834481e3026c3d780f1019a437cb318793025a1b14346809b01e2033486f87af2cc61e4c096825d21be17b436280cd2cc6124c7b282a30f5e1e4c25a803909b2226441c86c5001219ca096cead01360334b318ec90ec629fc3d786c7084e2f340ff820714c630347b3853f182d03c60788db31c5204b40788205013604b407886c500124a5c85c8899246a46ac751412d81e23ab207bc5e30ec24a5c4118f4b030e4432078c12d096210dc07b862101e104b607b80f1025a38a40048d9c825b38a415480f701e2026c00488c71b7d03de078809b013a46dc85c88990d8e40ba078cdcd013a026c36381f3090e174477880f1025a01dc0fa819d096200e4126932f0df63e5499f94a11dae3bdc28c8b9317e203dc54f424d81361b1c0f985d11de203c403d807703ea067422f8da90de22aa20fac6c7049903c60f9803901361ebc2e884871de231ec36381f5033a03c43d78c7b09624cbc37d94a10703148c4448ef681e300e424386c71dae030402591ab00fa510477b83810a3229345c980f1153d1bc6ab780da83eb25ac3638ec905ba1d8c50d8b7116e614fc29e8b670b0a2d620f9c96b01361b1c5a982dd1b9a1b1c01c87af0de212c40ce8467153a036c95d855b2b6a402400f89c5171a03c451f889d03ea07cc3de91370b251bc636387af23563f943048be28ba325ac04d86c70ba23732346d5bf1d3519ce4e687631d81176e2ed93048ccf083c5e6465b8f5e3b243c995be8c9f0b040ce855b2b060e6c41a9317132e196c0fd92308bbb036c53e45d18bc653f424b9308813746ac04d45cf8aba149a2a1c47d27862a3a1ffc4b107fe4cba270c76908ae15349268867110a229c2e844c197a6119a248c18f042d0dd6157818b064f023c4128fd507110b562588f588137003c16a80cd01350c762f0867285ab003c16a831d092209d41938ddc863b) (ReplayFast.packedGroup 6 0x196467691471e8911ee0ad84d701be15a44e9860b026224cc093965482b706f42b4857308f6056c6a48e1682b7135c32f86d90d7615a407f87af0bce1d842d18793031e134c02b918503720e6ca1b81590aca03a43c7815b0dce4ae22d1c7af0c12303223dc47b0ad215ce344910a88e712cc32c82c928de1a4444784728a8312cc269805707b21964164946f044a1bd4321848309fe14942b383590dca1de43ac834d0d264e641f9449ba00a51bc89e87e123ba448a24bca432552134c02b946f05d61bd43f0923288f711ec75d44938d6a03fa23dc4d30c7a36cc6528eb682b7134c02b84831f9e14942b1815a88bb17a498e42278596089a094c4d70d6e1afc07f40eb825203ac1c04459891a29921fbc1b904f50e060048d5481d74844094910101d60e042f084d708b21bf422e438187020fdc680445d9bce010c68c44599a06010c6794381a202178423d832f08b23402197c4d30702510a075c12908ba0cbc88080ea8493340c695824910d503ae261913909ae0b9415d923f29a208849dc849302c61aec02180eb19e5124e6b68d031a56420c69c448b83920f34815445da20211ec197845c88f7135c35d80431a3e58bc679445d89a6510c1c08d6d194a340a22dd41f1bcd116637e8d1887ef178425984c30cb2456ca11809d0062386435f8d7287c3007c24143b5a83e345a1bbc6411ad9093e32c95fc8253484409442419486134c02b83b4825304a4120837681db1d5c076424187c204a488082410bc2135c021930d112e226c7e1832f1bce1534330424187c204a414182410bd20a0c09483e1048244042b4824f14e2510c0d68fc511422134796424f82520cbc1f04241a20215a426b824105a2093c7e28899106e2ad2127c4d300ae53a4022900505d2093a1f0c4d7025244042b4860b1fda130c1f08131024a24444879443035a028c510936121720fdc34e92f0886f533473143f7a58253346c943ad875a0b8c0e743e189ae04a488085690c163fb4098812512650ed61d68c94861712cc318830a875b0da408984830c861e2c5764381889e44f4a37424f89661a448ca838104c2184c241851b0ee6093a1c0c4b30ede17048ca85c50a36469c3d387730efa1a3a1bbd1010ad22ddc8854347889e05560aa946e866b06c41044227807a19648a384b509a2465490f855d1956008411388eb0e010c96113829a8253484426b83352506010c03880c7064a575c8758dd90d764e6c44c8dbb02520272192c4d7066a010c03880c70d761934941832506ee0b9415d9059068e37621bbc0c703824e8400f949706890d1e22b94bf010e361219ad211066a4a4426b88dd2506376c24695d709ae23742b482e5231216dc22784550d9e459c7f2860917ce2de43558be0868b4ec46c24335a4220c969418dc2863b4ec46be430ba34e236a16bd4cd00e10b3606382e50576416213dc2e5231200840574263896a1d3409a8f7d26a5093691294c0848f0adc22e4241a506365a11fd51123fe4742105c17d2cbe0dda104c64d0a9a130c98692611132225c22d8459209e44442b98f8f0ece1d7c8f140f1894a11ea076c759094d033e36e860f0b45033602580cf075a01f204dc2ab055a373a027c04f0136025436e8441019a12c40ce878518de03c4104824c819b46ac06682750649033602780cd01da08fc07884c301361b743c184410d6e00246e08dbf0baa151c286966f18f235f40b1820a81db08fc027809b0dba1adc36c824704c652bc0768241005e036c71c80091d461754a5d42638136091c36c823f0d6e09d40048de91d4109762f08b38848f026c36e804f0db21e0c2598441012a091c0ce820918de093616488e3228256441fc424781361b6413a91ab047e026c36c804f0d6e38e46708009048e17547714247801231c49cf8e7e848312c480c8c6e847f013c0668dcd1d5a46ac060804f01361b7422086d909661e0c11f819d0f6e4a8c6378605206614442ac821b252a46fa11fc241235608fc77b424181361b64670804e847f0274153854084170b241fb40cd819a598a027c04f0962437c8d58e2901361adc36e86050db21e04a53823f04163a6c1208dab1d4606140179235113242e41ec90510121090686f8db32356061401782411bf603941ec8e6f067e099441090b9105a226408080f90a7656e2120c3d908ae02746fe82b104f645b2105c23f009e026c36e860509621b643c094a71c5246ac71c90df041600246db8dff174a1b2a105c23f009e026c71491ab1c72437c71486b70012082c6e1423f9d5a013c04d86dd0c0a12c436c8781294e0f64764804f01361b7436c8e290182012c8d5824d066a3bdc86f8dcd1c523b5c017860509621e04a5380db0556024428c881d1042220c4168f4f013a002c19f80f9172214ec080404fa35638a404d86b70db238e411f8ead189a3acc74d831d1b624ebc158804f21b108fe04d86d9189a38a48d5809b1c7208fc1208dbb25063b2a120c6b70416091c120424d80720c2a123c20b1bb206247ed4241801236fa11fcec9235608fc6e6404fa2d60b34027423f9dee0aac2a0422b89a2487a107cff9092e1172105c2ab030a209a104c4b70f02181404a82d7295e4e646378b4522ce15642ab94c110061ca4316420585560abc76741ff869e50941a3837f0dca46820f9c33f030a03e20b6c769185a)) (q (ReplayFast.packedGroup 6 0x464c151901f104a3fac361830309370b7c24d46cb8cb2134ca7484b309ae034417786cb059211cc36182418a82037c06782410f06236c34a45418d521502365c0570cb2134c8ca81570de21c4c26186ca8e27015c32c84d3232a055c26b80d105de522c16f8c310139055e91d8221007e055c1ec46cb8de21b2c06846f18d860342365c6cb13191b9e0c38dde8dc700a499a92831be11b2e17782a71cee329486c4385840a31521b7c38506dd1b1685c90f68d7f240489c8d648d3b0b24471822522c9160e269948b200a0b2c676913d2ba10e9e26980bb0b050036998889b1f86227c7f58899109e20dc36184c300ae09b49f8912f0612406c006800b05be08c43b69005077a0e9cae28de68d230724521463d8bc218f2347c58d0efe4132346d60f02de33c2344c5d515fd198605d90e509a6160e8d48a4287bb135c36d86bf13810e0617492b485b3031ca5c424f8016527a11ac4b7049d034611a80d11a8503ae1ee8f6a81a3034411a80eb00123a941c082d9281200f481384b509ae134c36c930f0ce6160c09281310cc238da339c6d9001e1ebc63d8b3d0c2211443dd45838702049425a945d1132226c4158fc300d2099c2c146618cc217dcb01466188a2199451c464fa81243e47fe902507c24b2c1a54583a1ae00ac0058ff7288a40921c0c0091d4a0a0c26994e907023aec249c03d20a6196416585651fc2451c74e8caa870300f42699027096a135c32f83810db2003c3d78c7b167a18443dd940d08a10e0601e84d70cbe4c3c36c9027024a04c414185550cbe53a4269803d096a5034af88c871d3617749a992071456188c53183c92c2d03fe4158fc3245d0346075823501a203fc26b80091b560e0435d84c309ba572c44c866b134a47a207fc4d7050608d407580d10c9e03fc2c184928c9f53a431a8fb522d5124e26b930f0db23ae4249911681ff08d407580d109ae197c35d86d90cc203fc33994e90506572ca2e866b11321ad485c91071fbe036c3278e328ce70c5ca2e4661846a03ac0688583a9d2134c87c84d705061554a4592b304c20f82068c0eb046a034433085831d76130c6d98029013a3adc2ea8fc9214e341c7d746618b06135c1418ebb00ae134ca45855525660984241851b29d212c49368773234e32f43c386dd2995160e6d98c8d01390b664c382d8844f13442b28226870343bc75340eb846a03ac75942e3a8aa490a124d1010b0645141714235846a09241c0432f8aa6345a137c0c704de43aa124d2110491047e32686bb0bde4c34a6c889911423efc426811e84930a0c07582351ace0cbc88086611a5617bc43282488cc3440426b80431a5118f62ea8d648c4325344134235a42208d22eec34f0a221c7a2d6cbe90b5a28fa2cbc33f14150b8e26980572886462491f82e308aa58840e7458389a6510c227913d1fc1093e3c086cf049d08d607582350b0618842cb933700e1165e2cb866109ae38e401485dd0baa16dc9fb86b71c31165e26b84b12bb21234339803f08ce143c31e8597113242e488388d501b518f60048cc30c7919ceaec86730b2e226485c8e1b220d19ce0048e810012518c7724661818e48f44d18e908c7b0b945d145c5824a136ea2c83ad8a3248a21a3c1b9224108d60758283068e08d41d6863d065e440426185c509b6226485c910702f2398a31ec2831bb60cbea7484d31fc20cbc15f90c2875b51348a294431bb606b48a28e63024a05e44439106846b0d1c1d682350cce18f232dd5dd1fd118f626b80432202572c646945d056e226471190b918fe51b46f34235a8860724a2684d70086379c11a945c875b440426b80431b290d1e31e83ad068e3c1a1d6c65b1e0d0d1e25984d300ae510c880832f068e0eb232dc4d300ae510c8c4946f08aa53ca31ec63d09ae010c32d86610ccf00fc02b82e52886440411095992c89198688094631c4d196e26b8043289a3234a2e95cb1c4e226415b90b91c760b94883950514e118f626b8043220236421bcc55509621344643921f228a17e480a8bd3294216340b19207220e11b485c801b1132314ca7183788c6740545e9462d803e4aea1f0c555096213445e9904d0a360f846294613867a058ca4f45e78bf2155425884d117a6487c82694a10b1a146c0ce87910b824d540e181ed0fb61cca2eec0091dc517465d38ffa89031cbc24045a3a8aa168a2e2c5d50bde397a2d1c0db220d13662ea8dd885af03940b7815b867e4ef2075c0eb1a8603ac0ad84d900120b5c9d88df485af382c16b44d980124a0c6d543eba6521afc35a41af800a002c0d7415b81d6056a18bc6b51b61056e26b815b062e11741f5930f0db204c409284c31226136444b8ebb2a6637f21f5c5a309ae0c5c1f584d329d20a0c2398283044d168e26b815b062e15a406f81a314e204c4092891e8ae7003c3d7860b1c061f4c228939507ce3f4a1f5c31702b60faa23dc4d300ae126a18bc15b09a6015ca7484d7062e07242b095ef200a037c25a900b0262049413084830a3615cc98786d917e6117425a856905063a6c0c4847b13ca141c62893531436413414b871714620edc531457388ba00f4141955906163a6c9a981890a0e11ea22ec56909ae117223dcfe7103620cc917431782b615a426b89d308f64c3c36c800f0f5e183c098831688f70a0ca7484d308f6159601e91c70596) (q (ReplayFast.packedGroup 6 0x34a42f7815719c650346a54157801a01940688d670712352c5f983b4801b055c00680d1001201943878dc28613309482641af8db2003a0abc0d100ca1c3c0068c6302ae53a40d780d100ca0bbc32f84d70db20e140378dd882af055c0068dd50e5a06bc06880650d924cf444c8fbf001a0e246dd958b068906be00680d105de135c06f80650d92197c36c87c4801b003400484d7035e44a44d483092812019426b92470c46002408f8ec48613135c00681af01a2002489489a900ca1b242d041af801a06bc61580d10012135c4d484c3096a01943648cc9198a3b74689908127d63b144509391199a21340b18e0927c6021c19a41af80ca003426b865f01a20bbc36c80090d920de405d89a901a251cc17782810986003426b80650cbe1b6400486c9013a3b74154908115ae0b1c762400d89a6003425c80d100ca0bbc32f84d7007a44a40d794090ce6134c2aa90f900ae577ca7484b90c9e321c78a83e0860f00f426980571e36091662585431eae1db20d7c0d128e610da037c06f001d003626984d700ca197c06882ef0db21b2425a800d035e003c3d794e50c122cf416183dd048a02ec2b941af81a210dc006830726c612d401e80d104ce395c2619331035e226441582c31fee184c75f4307860e0c2221bd45126610c2606880650d921c7a183d36301a20194364933d113222847df884d07120c1c71e93ab27210c1e068826700ca17a47fe8623060e5362006c4d700ca197c06882ef0db21b240de828128e600343058fed16390036032865f01a251cc1778281037a135c36c86c906120274154802d001a2b5c1638eca8613019432f80d109ae0bbc36c86c906f251cc140809d05522b5c0498a730986019406882a90d92137480d8899113e226c16f88371fd63f0c802830900d2077c55a431d8f36247201dc03b0586088423a80248473019406886c9260a22648278fbf04710c1e15182f71fa6058c866425d8c2a18fa0abc0650e1e0342037c4c30d921ad42ed4065801201940378d5480cb01bc0048ee900ca055c037803d001219641658651280e44a441d807080cb034403784d702ae43bc36184c3096e002403282ef27760c74318862b04ba467443a86dd060e315c6e08d7d218e31bc81d8070860f002426e898d11320a9c85c946d1bd5097603781572776034417784d721de0a04a3986c30ad2002412e8d9d1b6e37041528306863b4eec06884d721de1964177828128e61b0c2b480092326238c151825d1b6e3704183d01d219201c43dc84d7091a1a2212ec6c30986002417790511319055e60e815700de034401e947322f602ec9eb8070849b02ec939422780824e820abc157231a135c037848c82af01bc11380d10d8600240ab8dbf1b3a3704446939a82af1b0c26b8e390012055c73f8c851d01089e068806f09aa51bc2b0822700120c746df42278d86130c004802902ae37ac12e8e7e82af130c36182a71319033e2b084a680df01bc6b880cf09a653a403780650926135c378803d0976015c26994e901a20bbc0758659059619846768565044e471c11291470d7e182c37a81630c86120c27184ff0fc2226444f88a10a4a159c05b904f1fd621341ac874d0ea60b7c39e86930dba200c21083072b2e41b422d40cf80de01946b884d300ae033c0ab946e819f135c26994e901a20bbc32c946f019e15642ab922311c6464c15186f10ab6130c680822bac1e209a067c4d70de2134ca3794e901a20bbc11584370592150406f80cf092e1e0c1264437845611ec16f84c30c7a1bc406882ef09c6227c7f5843709b239dc67e44d98de237a4680443781a20bbc21b9597060508ae26b86f109a651bc32c84b329d2034417784730b06223c115900b0aba0b7c176908f0986179c15184d88bcf1964259829f0d2a00749b2964e89b310dc3108cfc886f034417784dd2036226445e90b9280a34020fcc6c31bd107de0fc81f70f75101653881a3123d090616f948a80df0904037806501a20bbc26b94e909a6101401d82c3096a3d9405d8437281243e43398bd107c2528c327443780de10141618f650176090421b8f0688eb501c280440581a20904361806f037a51cc23a424180de0194a7484d3092601bca7480eb0cc2134c67682cb044a015c25d865909ae019406882ef28e60a042b2803d228e089c37a860b1fda190c56a848309fe14942b383590e821d343ac87530e7a2c845778b2315662c7c1db84051f1e1c14439422789a653a4239822680df09040378dda870b12c426980d105de135ca458bd30aaa08ac2fc82bd0bce0bb42c6877f0f4d0de617794730502258a037c24101a20bbc26b86d90d860de4261806f09ba1ad47854379870a034412086c305de135c36c84d329d20194a45855505d64acc3c583e121f251cc140837901be258a1c2c0d104821b8c1c28c5509b24ccc88344d982f21e24ac586e6893704c409289208483019436580d109ae1b0c32c82ef29d2134c02b919502ae09048a285590aae488c47191930546126ca3983031fd6227c26c84e28483134ca7480d109ae1b0c259865905de1c4c164847304811c4e06880570cb2134c8ca815728e61c4c3968db9054a3682396c0d128e61b0c38fd45126791c4e06884c300ae134c361849b20351b2e32c84d701a20bbca7484d300ae46540ab94730d9615642ab922311c6) (ReplayFast.packedGroup 6 0x2464e423380123282111c0091b59087e0048c5e8417002472741f9801237320facfa70e71075e09282d6836300240278e2e82af088c8cc41498a1a3caa096c33f0a9a039423c411f94322fba038c8ff270101ae286906a801b143419f812304150026004800c80cb468c1a7851126450036035815700ca135c006863523f500360ab806b03f2019408f800d0362313426b800d009e01c4261812d1b8600bc2f784d7001a013c0388c71061e52ea096c4d7001a013c0388e691b3a0f0c73a411f801a00e482984d7009e01c40d884c310ea370c6f0802f214901ae0fc81d700ca087c0359409001a135c0ab804f03f201c40968623023e0f14119411f89ae00340278071023e3a6a096c21f00d60524006406b82ae07e4035812d2c2e0abc6e1412d801a135c027807103624f246d5406b82ae07e426b8065001a087c36c8229009e06c403584c30072188c88b889921723efc11c822103ea04b4ad8870900960914a87951f0c8e0b7c4e4901b04a20972122c2210072012c01293230a1e23cc87c8bfd06960d641ad835701de594442c8647256640dc05386ec83eb0884032800d2646143c47984b100723ffc65a82c100f20a1c0fa91b518ae306a11cc4d7001a013c0388fdf1b55087e0fc8ee902ae01940fc821f049a09140068039047109160ab81f900ca087c0068623264600e4126824509ae1b640d8945d11323efcad8875d291a48742c3800f0bda1cea126c707001908e611c824591ca39a41568e748473135c006804f046601c210fc15703f2135c006804f00e24cdc6e141f9801a0194258803900a3121c028949d0253134c122870c80cb00240fc80090986019426b800d00ea013c68981b102524e7c6e14129801a3134032800d00ea06c410f84c309ae013c03881290472521c096866b1d4d04a600680b91eca01d426b804f043e00e47b980cd054601940d884c300e2093409486d9212a3b3a126c4d7001a013c0388e9b0a163a9a11cc4d7001a013c0388dab1b6e42046e2421f8012130c03284d7001a01d40278d13043e06c49cf422b89aa11ca10fc065001a370c104c0b924b907e60328edc83631b0c752414985863d94b3a8f1a8253130c2f484df11323efc827800904d63b12032c06507720032032c15702520194035800d00be05240d88dd71cb23ad426185ef0d864f4a0d8c1490252055c03281b1041207e471b4209836205240ab84c32a8a533a0d8c14902520034035805f00ca376a0abc0750019052613a800c8253003426b80d180ea013a032c0650cbe003424380510902135c03a9587189618ec0688129098605244e984df001e0c5c006807509ae274c26f889921724a5c042865f001e1ebc307889f11ae3efc035864d0d6a0c54358859d1c663ac47378e9b05be1534a0a9181200a37ec1518623043d0346261800d00ea561c03280d11c62579c6d740d18d7619340068487189618ec03a958700a21174986889f11ae1ac416f8a890eda06b49cf8d89085e35e2032c4c309ae019432f82ef0292003c2f99305113242e486d84d700ca197c1778149001e0034ac380d11b220fac6e9414989ae1b62068c00d090e312c31d85fd2b0e01ac3648051090258ac982889f112e235c449814905520ab4068864d0d620b7c80287ef035a3b346d1842f0c4e360a0a4c4d705de197c46381ae80cb130c032406f839a0bb48024065801a121c268806b00be014423e806f05520abc156806501a3121c02884811b0e362c47886270a01019600684d100d6017c03782af00ca4c14450884d113e235c800863b0d92014432686b105be0bc4544876d035a29c40f3406f801a01ac02f806f00ca0f4c0b18a71039256cc5bb40658bc20192037d305113242e47bf800d09a201ac02f93051142213444f88d700a2400431d86c900de364432686b105be2a243b681ad130101be00684d1260a227c46b8899106e3efc800863b0b321b24028806f0c9a231cad886ad0d620e243af84090f3a0b7c47d8a890eda21b40d68de70e8e49342a68015029101be0068039090e1344982889f11ae22647df904f00a211f429090010c761664364806b0902420432694d90e4a231cad886ad0d62188c384875f08121e7416f8fd908d623ec3b6849f0a0e54446248d7b006e35dc31288d10a923e8c83a40658bde364202fc48700a2134423e851b2002120425a8f1b26ba185c38e9378801b130c0ab80d100de002403282af001a1b240d8805f0baa17842f68d531aa2356487382d5021e559c115405f82ae034417780650cbe135c10480d100de134c0d8808905de019426b81c129160b7c11c90db01b642e42b0805e8363172c004800d036209342f78d20849b1354035806f0112034417784d701be003403294e91486196c34885bb0a3608e40b18af5096257ac959423981a20f4c032415781a201bc03282af1efe034403286c9205101be037800d001233e4006800902ae354428485ef001a002403281571aa2130c01e80d1260a2284426940d1a8e44a46718d2082af1784004800d098630cc0688065260a08e444c88971a8e20dc81c8bf31a42343c0b58156841317b40d741b1801a17542f78d2682af130c3268087066208240d8910e80df0034680800d01a20bbc032865f09ae1b6499888991142413c7df884d02ae01bc6b54157801a00f402b80d1049a)))) (q (q (ReplayFast.packedGroup 6 0x9b402381d708b90e9e1188661009e0e9c30987df05a90e9e8b98223069609b4092850d1e7a40c43a9423184620e9c122423184620e9c2854231809e08c41d38612846300b433083a704460a9413681250a1a0cfc3a98831105e214c40b90c504611c96392804f0e820934135881f07691d06330804f0e820c3c1a2804705c51d0601886610562013c7158821105a1d04286833f0d323bec26892d3086d1d0645286608e4b198402786590e82093413a826b03160aac0478821105a12cc3df86990e491d0632c8661009e0ac4259874111e20c3c21b900b0d3221ca478c4df011219847158821105a049428687528e8300c4330804f11e20c3c715850d0e8123c626f866112b238aa0abc15722e11a9e16186d902621a9a43ac8750cc123be15782b51a5923b633081ab084a24fc824891e91d7424c768411f823e2f721f8c3f11b6523963308e71055a09d246dc79308a2199476887610d8e425c5e348d9a33a33da17ac2f500c109e613c8ebe918f22641f548a98aca0aa4126471fa06a268224cc03d0e3e1262452c50d024a0cfc55548a1a8e6225a44fd4590b75035625780d4913b51cc63044298a1a10a4482489b806604b6286812c91331adc363800e912f25844b285390a6614fc4ae895f295a24820fac01b03ea043a448cad908f1223656d840891132b6c2174887a1f2595c3804879809e0b52439c04f09a11cfe7158f4d21a1077e27d873e83ab07544eb81df14d11cfe9b2873f0a250786298892083bf04640f081de8e1312ac384486b85de1b645e0483983061794091850d10d519c60d38d75127d154682787690aa219c20efc9eb1586077c535454b8a1a05f42f2812326122aac96088390a96208c114884b1e9631b40f5880d0aed20ce0be802f1066436a07fc84701fe2122436c60b126617642f284dc90672084419882290ab17d42aa885527e921ae21288a890cb3fcc91b485f9f42023a41cc569107121765f9840890a333d43208d408edf1334256876f0cb22f5c64087732a99033e26680ce907b1334b1348399072175241dc1230bb2202a41cc0310a1249fc411884b104220b42f281810112048c286885b261207943a980e10a8a542241ac82110461514419c82d10963d2c2f281230292216c0f2866101c25422413c48509964554259846524da15e4ab441f5890a12a49b681f508d1206e01f84cb090a1c7c9b6915517a50d3e8d1834f0e424d4a405c809147e295c275893490131adc39384e909da24ca3f8c9e113c613ac48f47738952133464087728fdf453c89947e7920a11aa3efc2a5067e00f432c82cb072e0a0456647d59eda51ca3e6c50d0f891f260c486f88f8b0e243b495768f7f241423a40cd87c603321bcc05d06f1080622b82008df300ac932405fa9ae017a035c5e500d5124e56784928c4f13149064489a9ea189a137c48904dd034e2cc80d28ddb1be4376435786ae2eaa3dec56326d11ee626290f28f6f12cc46d468589aa2fda33bc6850ced18ce2aa86328f071d343c7477ba8d63d5463942478a8e173412347798c820f723b1c6bd0c9a14342a385cd02d91d663b481890aea229c4558867105a005407d4757a88228ea24cc4a9099612149b6849908d10eb6a2c850d024a17341d643d1ac1210da132c4d12b6a10da0ddc50d030e198413282b1067e2094410869910f220b43a98efb0202049421b80e10bb613442b0876903764e5c1e842658dce099433047538dce3c24330474f9a8e57e4768474b8eba54ea3a4cecd11163b120f9c03103e51d0619f88210e7720b477d471b832a198438d8c0a8e73176411b471b89720d3c38d87212a151cb604985968e4b402c14345978246165a38fc4cb090a42b401f805b26da18bc27c85250e270da43218a488e1f1c547c08ebe8e131804b0e46f58be22582379c5f5249d1bc6136825084e34d742c38f72813733d41388daa8013002404d43c180120f02238c00908e105de00481768dcf00245d0439780120e5a371c00910791b2e00494d48d93002454346c380121bca35fc0091bc51aee00489508d6b0024ae446b1801253c2356c00929b51a560048c368d27002466b4691801230e2344c00918ed19ce0048cdc8cc30024764465b8012316a328c00918b1193e0048c5c8c7f00246e7463d8012334a31dc009197d18860048c9a8c2b002464f4613801233ea307c0091b1d17ce0048d7e8bdf00246e845ed8012337a2f4c00919a9179e0048c8a8bc3002477e45db801235822eac0091d1916ee0048ed88b43002477c459d80123c022c1c0091ca115ce0048eae8acb00247544541801232ba285c0091b9114260048ef289c7002466844df80123bc226ec0091ddd13660048dca89af002472644d180123572261c0091d55125e0048e2e89030024708447d8012394a23dc0091c9511e60048e1288eb00246f64473801231d2235c0091c1d11760048e0c88b7002470a443780123442217c0091c0910260048df687d7002475643e18012357a1eec0091ded0f4e0048efe878b002466c43c380123b521dcc0091a9d0ed60048e7c870b002476b434b801236f21a2c0091da50cd60048e9e86630024660431780123b6a187c0091ab50bc60048d6285af002469142d5801234f2143c0091d1109d60048e6a84d70024698425180123892126c0091d0d09160048d9e8473) (ReplayFast.packedGroup 6 0x394a88823f224e229c01584c325aa0b5402f833481c7125c11185e50a1a048c017823f081205f497c8835258101be0008061023a01bc07181932919038e00080eb00c204740c1806f02921af4326813b0bca012c1cd850d02fa066c3278651043e122412282a90066038c2bb92d10ae21d9c3af84d9091e15142a481c90eda058416f80e110b620c47ea8feb11ae19b4080862510f5038e01982a9024605f435e864d0bca22bc45388ab11623f54416884d0cde19b442d81eb03ca1d9c3af8625002a004407380e30846480c468883f036d066e4748545106501be030811d041203ac030811d0306066c35e864d034605f42f288d30a1a048c03785f3005e0abca6192f91556217c7f788230d960cf40d6875d10962a240f584212ac501be28685e5010e153407295112612449c45388ab043e136479492d5105a135489f834b0e8a06b42fe806f048a14849b78f9e8337179423c86fd0c7d060e02585830c9a1af428682090c1e060c3c48187005e23840488699103a208426b8f29105a2ad42b0876d05be3d442f38489073609440b0822d207d060e6f381710a9a021c01c804b0c1e1e2401780910d32207426b92d509aa26a42438542823b0184098820b024604745f980eb0bc21af403081310416048c07585e1023a0b1c2f28183055206d40cd8474836b03ac0988061058e060c7e9803d04421b6452b860b036a1c3c53081bd091a28fa0dec03d00ae0c1c012845f0a02291c2978a4c836b297c125866907da298a0cdc89d04d5060e36c8a1a823b037c0c188f7023905262a5863e82031af4182942721c503ae03080eb029204040fc41498416179403081230262196454882c902921354a3785610aba060c01e91470a264d4c8fa888f29d212320c1c0df08090526670860b072e0a044fe411d81be21b2080c2db009103ae03080eb11a60f14115877881d7082c0c080890262048c06f810110da4b4c0d1406187d603ac0308661023a17940a486610246178421281830bca0ab42a890c0829318fc1c48ff3029104763078583023a1af446288cb0a1a06247948883112a3d2c3e2856f0292123c2a684d70b96379c55a9251245a3f1c3cc82d70a2a438c16f9005257a26a2075c0610336088c626819b092e018411181310246150433080eb04ea0cfc1a78397050227c20cdc061033631340fc419b841619840c18123033604c421285e5036a048c60e8397050212344fb41b585962b3c33084d329d233b40da85610c16278c51b8a171e8a053c228877d145e0edc52d41b5859606946678caa8337037c476412d87ba12049d28384823b0e242c14061811206ac0308497005e17947ef864126122084261854d105a122c20440618cc20aac358808f1046212c030820a8203037c098891f0246049416b40618bca338a000c4df0002018481c81f881e3222c26c406180c2000402781d101e2176c16a82af0d3213440e08265055e444c410882d103a3ca44128feb0d3219340c386bd11c200bc7f7850d010a15340728147227e4b5407d810108060ee408e9005036a0b7c4208303060a218496d40f181e204b4ac5888c825b03c4ac5812d103e2222096c19b21ee208441680f1007e015c28681870259066e014889081e303c413a8573056a14340c386992226130c410882d120a1be4b06840881e3013c0cd81b9037a075c16f80f1286d075e15790f7104a3f547978821105a235c7f5864d00521af47fd87610ebe1d9c40f8305281e0c0c134826d04ba188430a86af25c614340c386f908021e740718350837b1904ada85a08337207c444808915b611e423a86bd04da19047a9824108d5062e4418e3910ce193444f85a080c300040308ce121ca088c0278613048a09b487286a918c217ca030c00119c2000403088790316061c28685411962241441688ab226608ac261418b8d521022030c001074a013c0e8802f00c209ac153850d030e444c34c881d1042208c794882d1e9609942a680e5028e44fc2ba80fb0806421408e88430369018656d86a9090100060eb800100c2137a096c6f901c24042030c061009e04b46158222825b198409687690712232c7a5818b0c26382c286818907a1062e330838911963d2c83088c9105a3f0c46288950d7a0ab43b481d10316382c0dc864f0ca21b9c092850d005605240cd87c90aea172c2f184d901c2002c071848f0a8a49440b087990726438c17a83ce8317241461585f2825b30ac31f406187d619840c5804f040a018419385da80c3407c41288211faa20b41c4803f0a1a207c3e485bb01c247ba000c66100020184027850b0a1222a42b2830f049a11c470580bb096a06f401e8f7304da11741a281631e7a039461e40618cc20184111827510f215cc705802d03121da4096840880c3198402780611c1612d40de803d0d7642fc1cf85db04d610dc3b4889a873f0e7c2ea8475076a193439244e1808e13821cfc26d0d2e16ec1cf88131e791a5e13686968e4b011c1d3c08709c10186330863f048a184c1c481250a1a2324416875280031984027808917ca1b9c1d3802f0aca0c3c1268471012209b409288251042214c7e1882d000201821d3c0890dce00bc5f28661009e02444128fd504620e240dd8274846300bc04481bb0ba9075e60e872503ae45cc12241d78462198402783a70a16159418783451c16)) (q (ReplayFast.packedGroup 6 0x13ca3b838b25650ede03a81ae87171afc2be87ca84f301d4027838b04f217641ee438b919a112c1c5873284f32ec45da852f0a622f14a168a3680f712c403a804f00f60edc1e786dd04f20724820800e84f301ec1db84b1194601d402783cf0bde11f40d6845b02ce09e42e5913084f34c8c03a804f00f6073c2aa84b109aa129c30c83b7079e17b401c88d30b1a163c3c683ed240e0fbc13c43cf8f0a5264a7081ce876f12c4651807503f20fac03a84b10f5e1b7499186232892013c1058385076e46742f043b7835a0abc79788c5119e224c82d85a925d60f740e4848080f700e42589449009601ec26a85551512129c0de810f052a00921bec37d01b6183a0dec4d50aaa4a242e485f704561e9a03dc0390962119c991944911a6012c03a852900f606f4399807701621284221858d1e321e143c68fab22321eec0d741bd89621ca463d87110f0a1634b2890f5218d01ee25894490a5201ec03a804f041612c4a248075009e18443c29499017207640de85cb076e07ae240812320c607ac26c88472172436c12d85a122d60a1a1dbc0b9096201d402786110f0a52641bec16501b617ca0ecc075044610240d8816706f906f601c84b108ce01d402786110f5e512499180790fee06f4007407980ea013c1e7807903b22b2c29e8ac683b30764105407980f201dc1cf89fb05fa0edca8d43cf80f201dc1cf8075009e0f3c1e883f713f20bf41db8a4687ef14dc0ec8ac887a326a428c84d6879f0e7c298852f140a0bf453083b78d0656a21cfc39f076e14c42978a0505ee28721dbc3b70a6e2d6c17b8b0e876f27e417b8a12873f0e7c1db853d16120bdc5aa43b7962e0bdc5b0439f93f60bdc50a407b896201d402786110f0a52643d794490a5200e42339323009602c4a9c81af02c601ec03e8f1902660e44164837d07120e7c1db852f12be0bdc4b943b792e20bdc4ae439f92ca0bdc4bc43899322266c297899286fb01d420484c30362548c19a407b9f0201ec1998351935a26ec29e893086670ccc4d98537125d0cce298852f126d0c9e9d6947b17a90c9625c90dc861f21143aa423f8bca048c019850d047d00362f2800c860f1e6c26485df0b55038607092ba860715a4000406fa502208c425806e85eb010c26b42d994c61ec453041d393a216b4a2085991f62044c5f48a3f158a0df429f8be30b6a2fb420581d30e061c6469b8beb285e23f4473872283a751042da85b30b5e3ec40898ac505b2489c2c285870bf234dc54e81d308f90b667d88361288213e439784a920990b5e59e8c06836f0abc0db42d180424622166c4e917bd09a66b388b709bd09967b6959684bb3ca40a24247848e129a126c1d10ad23b442f588da848f4a2c11585be8483197c17781d10ad21e4c2288665216623aa118c6f70abe08aca9085be8457157c9f242258a9a48844964209895a1b340de41d78d8253fa0dec659059250820ddc859064a1c020dbc08f1e4e422a0dad2230f421dd20cdc5470665062e341929881ef35b46b28d3501ee35ba0c1c4ab0b19040637286ec81bb03743688c6480c34a5440140178d7a350a000c00100c248442858101068a237400b81830a1201d418782e5059a0b6433084dd28a612fa0c1c34511ba4a441fb4017868a01d418788dd0a1600a4042845d01b6060c0728075061e0d1402388dd08ae0b9432c82bf05b2005c2a984dc8307142432681552bb213720aac5530401040608085090086440423d410189a6015c8c4944328de1f848ee40618002484403040e791ba16ea030c00100c2039c08e810129ce03ac014928110423f0c79880430b75047630780430c7d040600080e7023a17940c081490246040208ec00100ea0184098808501ce0b5c2c18187024a193408e94430392182c26b85cd0a8e4b4426489112441047603a82d71bce256408e414980ea010c2ed411d80ea0b5c0148c2881cf0184073811d01d654b4a7340e781ce04ee269844f02aa510a080cef52501039e03080e729ce03ac080811d91ba0d2a075c07501d504060149281104249f444440e780c201d4073860f0c26048c2f985e50a1a00ac11f40e780ea039c16b84370a1a048c01785e5047d03ae46e83b881cf00a459d844f28860e4c0d68c29103a208c794884b223a01bc6f340e389ae519c1e1406f8bca3cb2030c06f00c20b34aec807501c6184c2f986c918221362071c07501c6176c34884d104de1a6415a826a81c7061c04286cb2202038c2d083c30fce4b5441440e38a1a4b4463e88ab12ae10ba030c06f00c24d3caec86e700ea038c30984d92a6e0d2a071c66100ea038c2ed824709a1038e03a90eb0052198411882b70d3206ec14340618dce01bcaec866100ea1b2c030863f0c2617cc26c850d024a00ac326808709921d62037c06f2bb20b4421e80c700ea0b948ad910104f60894ae095e924124b847b1845880df031c1fb86e70352576488080750b6e1b3c7f28609091a2a6a030c6cb0cc2031c03a82e521d6440403085db09a209ac2e6873e80c338e404280610b4211ac1e1864d09c1018604286cb0b9a01bc8f98b330c9a06b4030847880df16ec39f83b480c300a404280b5015e128c01082a105360e4c1518091103a3ca40c5801522a5000600084de80bf0aac9c3400180020184075806f092e15cc2f2850d0246038c42e80870a9a) (q (ReplayFast.packedGroup 6 0x2e40e8813102460b542ed80df10d502e6019802300ea000405c94f52a4a033408a800903f205fc1e2811b0be2050eaf881ae80a312c40284115983a02e2083d4e90661033603a83ea817301d413a8023017209140bf8239046657c403b8286817301d4370921d189a11d41438307035d00ce00081d1020e008c03a8033064a00d405c84b90b160264066921d074a08a4011947503a219240258115051629d208ac151051e0092019c075022a00cc1118169105e208c1914033845201d41d2814305ba4eec01181150a0e05ec19f8033024603f4417882d10462124048841309b1050e1d28229004651d403a81150362050a0b4c0230a0e05a20d8c03102fe141c0488821105a05a60918e72828704541d281d104460cfc2cb8425156e2cd2083c16905aa041c2ed86bd024606c40a1833f03a2041c2ed82b304520e9409885dd02f61cb44ee414383a205a40d8803d05aa1094348869504520e9491c81230262177421b833f0286288c515882908a21ff43fc8f29145228b435685392be228920d8c1d1020e05a416a84250bb60acc11483a50c26037c16e817f006202444b6882519723f547978953045a048c9244169820e053690881488287048c139410783a2041c2ad814323b203aa0a1c10704520e940e882d52776134409181310e3605ec03b8612820f04b421b816904524eec2688107274a0ee2083c437277613440d985d90d2207442698fe105020e5c09981070926048cb34413394ce15f455c412d83a209240754115874a3ebc1528222810728349558a0e80fb1d740db407b8cbe226203cc015092a050a03bc2ab0bb2046a027c5552979008e0118000809b00e495887110c3e020a024c049142a2d8429e8b5480930124509853716b50126298852f1439008e024802306b201d4027836508a600e463d836906da12c4469804d09aa155434292b3052a072c08a81bc809b01d436e804f0f5618443dd83d280471ebc01c84b108ce01d403c85f7035e31340279323009245ac1ac836904fe1e041b688d30c5618c4863859500f61cf41b286230046198422581a1038a0134a868a75043a0a3c03b812d00fa082a096c2231d8609d203ec42500fa041615282ab048901f65a68b470a7a283a011c7af096201d403c85f7035e31340279323009245ac1ac836904fe1e041b688d30c5618c4863859500f6058c2e5944920820b240ec807d2ba2512c1ce80232446141428a810513520f0c1da842f054e4e32082d04100ea013c10583dd2296120203dc36d11a618ac31890c70f020d941ac80391fc2313405380ad224a2f547ca8105064e0a4ca5595930ffa0fca03cc7af00920db4258932311a601d403281af09aa155428e868e80cb12c4096404989624c8c4698075009601941b38079009201ec3d781af025b1e049ba407b807212c463d807500925124025806500f214a41aa804f13390126025806500f201d402780490c2101e626a81cd23350126024932300ca0d5403a87af0f0a10d42fb8079083e105c1db807b035d01f6307834b09b2548c2f9407b86aa45ac341962280f312c4a2485f70a5201243c2949900ca10d43d78ca30b960d541b1803908ce4c8c03a804f009606bc0ec916b0c6209fc39e837d026601f403c838b03d60f42024c06506aa0d8c01c84b108ce51249918075009e198403d812d0bee14a41f681af22d618c413f873d009210840a683490d06105453a8077073e09e40d8414d8f0212c41b388d3264618ac31890c70b2a0d5439e8801036a1074b2b8a7501720682024c4b1264604b42fb807b00ea012c1f681af0c620d9c469862b218e0d8c8b5878128921914024814d081e10343f580b70eb6488c4b49122829b17dc0a68384809312c403d812d0bee0fb403a81af289201241c243ed825a17dc03d866126460d5403a8411083e105c1db81af06931fcc1a48400876f003c3c08631171104b61e9807b807212c4233932300ea013c02587af08a21b8c36e8c7b0fae18445d98bcb025a0fda032c0390962119c9918075009e012c03d80650f5e114437186dd18f61f5c5d98bcb07da0edc30883f7a74201dc29e8a38876f01d402787af08a21b8c1db8bca87db01d402787af08a21b8c5e58bb3025a0ede29c8bc2825b01d402787af08a218442dc84d50aaa04bc3a687170cf61e42032c07b0cc200e425894492646234c03a804f07a604b41db8529039e156c3de83ed07ee45ac3c0862b0c6201942ca814b0802100c33e9195014a03343244403a9560ea43fa919888031a0c3fe83a887ef01d402783b7035d0fb625880752c921e040d743b7896207242aa85f70b1e48740d0412d87a600e425894492646012c09684d50aaa17dc65e92b30b1a06f430c877f021e404431c412d825a12c4a248384825b12c4a24852907a601ec03a804f025a082c13cc66100ea10941f5412d80ea013c10586610962512499188d300ea013c13c83b722d61e043158631277e01240a687f50fd6431c318812d0f7a469c915414d8cc20f7428c8bb9176e05343f2869f177d05365de880122ce2e7c1c583b327b22e0a024d3230c621e048b580390962119c34187fd0fee4b5c024814d14ea01dc1c5851907b90e2e5dd8a350a7a2eba0a6c661007212c42338075009e012c1c58077016254e49ec83a9052605321c5c38b014e0e221c5c4b100ea) (ReplayFast.packedGroup 6 0x49c2187c1b3061d08de6a084c91a1608dc69d43259ad60c463cd8d728597343476695231a8d075626780dd1a52050c2598057090a325c74994e926820b2c16d80950da21b34188882727061444287926d029a3e0c29294770fc216042bf83591f7a02dc1a681d52ac61a34b078cf6862319d414a42db890a4d0464b84cf096613c45a588270cb20a52165c4cf059651ba159c4f905650b2e2429341192e133c06e84a509fe0a549c182b38a4a3e9c3894295a9d218ac7ab87130c86403c80283630f6e073a0efc1392195037606e93130ee235aa0c1c6590ee612cc3669367299612143be876e81bb133ca3784cf01ba42ac00c829503be310c2598563030611b4620830a83bf3a0c134931305661aa46a54183894a3a0c25981de81bb060c064847f26260374259829504d2352c1598c6b0b9635cc2a38653114e224c264879b0b4e14646aa42b38da21adc6b985cd0ca622bc459879b0fb2350a0c1c4cf0192166423f86632626037425992a70c062cf415981830e9d0ace62381ef8bae0aca0c1c4cf0b3212cc98992a7052a032423f919f012a180c33180dd0596060c2ac85572446593c00c801d016219540f790c68307133c33b818283df06b43728787074616442c694c103de07b42a282a305b62e5c38a873285b7237c2eb8d1a8597144428780cd236a466206ec2cb1a860b9406e42cb85960b5e267946e859712842cc84b301924c4c16590650cc616646b98d550d821e6c167c51905ad0b2e25082950b3212cc9898b3d0192151423f86631ae63554264879b0a32175c2d395f7116a13a485c918d013a036c12d42b38f360ab635b821c852b050c6804293899e4ff2147c2af010a174ca0a890706590a1e30084ab01920184635427f9fba106492841cd839a53aa13cca17142a14cc50e42758af21a6a139d5f12b7a47b403ec16300f909ae25784cf03923f740678297016908ce05f88ba84471b3482e41158f4e073408a421d938e26ac27489ce83d712a465441d9a32e169a0dec4cf27aa139c59e41b5955e2f34a0b8b72836350547a695a4833f21cc03a84d082d30084876844d050a22fc1ef91d482cb22dc242812907e2387a094c48500ae00fc09490ac80c3067425586030dae4464637924b088215640b28061042d05960ce910504363d7ca0c92a282af376497e8dc282931bc424b4143ac6a050c0008165012a055c8e48581029a162cb2d8149074a177462682cb05020e5c2468ae715a20f2458241658596050c00081572392162c4a241578286000401e84bb0046119c24684d329d2124a0a6c4d329d23c7a0a4c03d02920b6c5a09431017e00020a4c03d1e7619820a1c03d1e7504ce20e87a8825b4a543d68115883a02d207dca0914021a7c50140eb95fa1ed457d40e18e321e0a05ec5230a521ba41ac873c802b50cca3591ec80230054008955c81731d842f586c718422a841f38c0c80a30144019805d026205ec09383a5084a277c65c947313b10146019805d02620e9413a817b069e4d1a027c61d22a1013643295d2806702e40bc8115017203ac0008051009a013c01185110a1e12c428380330cc2048c01780bd104220b407080fa817b00cc33090db0ce602f208ac00100a200cc43a40eb809e008c00085110a1e12c4026805100ea00cc3308541017b32ec2ad839b20122164a0180ad28ed01460278075000202e404480230a0e07441be88d300a2150420480e5024600bc07d88291e521d54af884c280a3013c0e880b901120df405e8051009e02f405c812300460744044837d0a0e46340178481013a47448dc825a817b013c05c802300020744044837d00661984243845f01d501360278023009a117c05c804f02c600cc3308001032e013424380bd01d7238c017812311a6008c283807501d6436c4108823105a212c8e893770d12050a05ec8d300ea000404480230a8257c40ec404d8002013c0198661032e058c05c805111c6013c011871d0172058c01986610002065c2c380510b1601d402581d100724634094804d017a1354a2083fd2c0e3cd4053919d05922ea436e916707aa200a05ec3ab00450146000803911e6014431188d300ea000401180eb017a150419a84092be2193422b84c72592130a075c8d3004619cc23c85bb2be2131c39c85a0817b0abc326920e8173013c019866100021c1c0fc404f8146013c0a640a385aa02f4178804f0bb6028c30982af0172023c411884b20dd02f60e880b90262048c019866100021e1416a804f0bb6028c30982af03a2037c258891f011e065c40e8821086e3ca4416802f0d5a47442aa85f71f8102e605181790c25028e000803324f61982027c001006619843c684b7017202f4a4c843701d650240cf83110b221654afa804f0b9613440b28281072e06cc8e180a3026503ae00084b7006619843c680bd293210dc05c82d50c264eec26881b301d6415413540eb8066338433040bd8066198400088e303a202f41dc80eb09aa134422f812302621d5a075c0010d221a54066c71d191102f638e86910d2a00042698c88817304b40004033806602e4135803f000243e425886910d2a0e940e880cd017a03ac0a484d322d63f3431a82cf02ad033605c8001096200cc13586910d2a0b54066916b06ba49b4309851702fe01dc26840cd81720b542ed86bd055a00cc13581d10d4e))))) (q (q (q (ReplayFast.packedGroup 6 0x3468041a98b32133c2568b3d08a235cc0c4879b16a10626694811902ee35cc25684cf1ad61e6c2ef8b3d0312505c4a484ef154d06265e484ef133d05de08c8679095a003401b8d290312033c28b8177059219c20c4c1190cf212b400680370a2e033c2768d2902ee0b240d38a8c8233028c0e08189006e34a40da81a9023107063608d72836b0b2420341a982c606a40e08268835312b428b867f0de504660c48037095a046415181c30a2e005433f81a9036a493ca0b8bc30f8e35ca0e1c00d031200dc694817705922a4c95f81a68233003408c8d00838300dc0be8d2883532f2ca0b8aac823306242fa8269006e34a415180a30302505441288231fd6212c6b9842d190631b40d681190d820c1416f81a9200a074c7b3898e835313ac82b898e831335cc05180dd1a5210b425686c1099e2cf40c485f1131e2f0a0c4cf6708a23ef41f287d11e2e17c43e984eb13a2457c2d6417783a20b24228416f8e9a3d22051c2d50146035606e8d288177015c0588c950fc23c4434e84551955028e16a80a303aa350432c84cf095a176405d8d3f28ee08da05dc00d19ea30746968031014635040c0850d0fdd028e16a84ad099e196490280cf1a7e342c60e823f1a5900369088d43001a0bbc05f80bb014500360a18177001a3dd4000400d82ee00dc0068e0b1eda035469c8d351a1234bc2a9816f0f9a3dd413441779a5200cc7b6809d001b050c6b88177001a12e489482711a524b94019417784520034894803d1eca34a4a0692390066345c2ee84cf0d7a04c46a58d2900661214177822905020cfc21289552cc2048c6aa8a2b14464e94274831b1ad618cc8f640a3814634a2006c269001a3d947b9800102ee050c11482c71d9e0d3c0d2833f04d635b400084cf064204c424c8663144e355a006d25d1a9605dc0068d2882ef00040bb8d4b095e21a20bbc269028635c401b8e0b1a2a06243e6413d8a8a129414d829d00420e4ca9f80b6821712b4111406d8a9a10a2033c555099a40545ae84f9246100de03380370ee1019e033803723561354000855521ce4acc25887510f4e0d94809801900ae3ec490c4067857a000201bc1c109aa17fc0338361012a00dc25e8c6b1b4a4bea01bc10b00da019c1a9835f006e46ac14182ef04fa2b9404a83370bfe07042398695047209b40bb8cdb0d7a2aec5868b1d15e204f40d493db000106a666d828305de196c16e81b7262a15ac2714177997a0002085c10b00ce02542ff81a88217141c03682a300ce0d4c1af803723560a0c177827d15ca1a5411c826d02164eec5488acf14da138c0bb86610cb61b0c921882510463fac7a582ff15c615d2085c067050646ac34a8037047209b419c833719b61af4085849f096a0a84ad1865a8217042c28b8000821701b403386ff06c217fc0e08fd1051a4014293406d80ce0a0c04a8339066e00dc2ff806d14de0a7c24f8c6b04720aa466d406d80ce00dc8d585ff06a60d7c14182ef04fa025419c833714de0a7c24f8c6b0d2a08e466d826d0d7a2b5a033c037038217fcab984d500ce01b40008555208e070caec825f240a0b7411e81fd284a042ca3a83c68217042c1c18f9e83fb080c01b806709aa070400090472bb2097c902823d05ba19842aa81c30bfe40f40fe8f1d2ace007cac28297256507f600081fd0775080e03384d5038200042aa81c30bfe40f4ab984470d663e7c91e84b1040507f61e083a903fa1f6c2c583c684bf0704033800100da00dc0ce878508824a8ca158da9295a0fe41fa828b200908f64728bdc833337cc867406d80ce07042ff92890001019e0e085ff09aa12f4064923d2972019c3d1841d0b9e170a033c0c90bfe070491e9573263210ec10b84d526e60464a5c82df24e601040108019003e205498984bd006e1ebc8d5825f00da0dc41c8830925ba17042e1823d093a1514279879918d61adc1aa845f02c6074404e836306ba06641a68e710602019c286826886c735c42158eba86ab1adc0b182df03a2090c2838355013a0d746b88ebb2176376a1aec09d06ba021401882b5012220741b192d51aa90d8e03392d51d490d7604e8db31a020aa4033435582c607440cc8f2505460c06180834d9d763acc7528dfd1d36193426383a68603019c1348d4b0f8a35c2033c09d005a51cc033881310323efc41588371fd6235c180834d1e0e241470e434d8c9a438c33784c707f644247044309819249cc00c85ff247a4c4c25e8037295a149c0d486fb217a090e272846c835312a46354037838217fcab984d5006e0c2425e80c9263248f46d293730876085c2e781c3019249cc0108019003e52e491e881504be01b47b6838304860a2c1608fdd03510c2601b8309038217fcab984d5007e000481e90f90f3e0d246128632869313e40878fb106c2014c59f4309806e07042ff91ab007e55cc26a80010aaa43e425892190a360c2201bc1c10bfe4a2401b92730192000211ec5ff038213542e0849d251232a400040378bfe070426a85c1093a170c1a480210aba157c7e8928925ba55cc01b823d054100de0298021003202841a6829f229a0cdc88a8036869b0b040008c6b0fd206a410b4349803202ec98f43358f5e1f5c36e8ad68663188c9c141db8262076a178c2f10066034423e40eb81d61f3c3e18b30865b133c2528b5704561722193c457098a) (ReplayFast.packedGroup 6 0x23a089c1c3000e530c1918e831a5103f62a2966a811f2164ab640598386001c0bb807d006201646ab8d53055e023c69485d902f2048c08d830f10be351caff8d16811f01f402c8d530772001c7418d0f0aa6032495380311aae19340e18177055e1af4283800500c200bc06d94c3028e351c7f7882107661cea02cc00702ee01f4002803100b21a4434a85db09a201ec26985110a1e12c4047800f0f5e1e6c2eb8b3d04ea303a047c00500621b6202cc0591a521214149800680b3132c0e1800702ee141c03e803100b235b461f80570c9a1af41578485268213e4292811302f2436c09180b711c2208416f882d1ea2206c08c80fc80b305dc0e184cb000e01f4018850f090a023c9a08179061e149403b8d171d9e065c02c408f800e12ac265848522aa143c28881770386141c03e82af26822d2c42c9477011d021e2c0956c80231e6c5284007801a06d428382690062340c0438d2900fa33fc2e9854702fa15c445388ab002220b442d80038006001a043c00d036a01f467f84c904d2151c0bb80311a061af432680010a0e03242e6816d19ee021c678818f036d021e03e800d19fe17342a3808702e215c419388a7035233e20dac1b5038309a40c08d2901b6058c000943d036f42ac0dc801f27f106d60188d7102ee0abc1348507005e02444118f4b226606c603e8d6a8353224c24293de833705e44f141898eaa345a047c0db1a2e023c410882d05a501f6006807d1a01061e7ab8c9680fb037403e817f855e05de0028d42828b145408793510082404203ec0051a8601f406d808f104220b468b80e5005e310c62080371a520374019827310b609a203ec0dd00fa00dc6948561039200bc86d8821105a0e6ca8e8161079a09a203ec07d006e34a406e8033000a00c42e585f50bf609a412081c1041e093203ec0371a520374018807d2bda10c40db407d806e34a406e8033028a47b403e8b5c828b00dc6948033099a3104319413d8262202206ec0311ae1001601880051ae1019e06584cf1e6e008417280b52ada5864a89400580ce000406590ff000a35ac0068d011aaa021403382690a8e193400084cf0196531445a85cd0c4e21dc3dc406785ca00146b5813d1ae6019c694803301964aa406e8d550f36001409e84ab099e2cf474780530062146429495f72b8e2f7a033c0c71f6e4aa40338e8f00a6019c09e84ab000a133c59e86030a5235ac6b995f91aa9019e21b83b9000a134426284570aa600343098085027a0bc4063864d0f364b54a6288c5116a0c54330819d087a16a40d682170b96019a09eccad07c103761f0800501ba35aa08cc22d1a69037606584ab099e32b4002847f0cc603566aa8d730f361ae41674007800e5572033c51903b1001601b80671a5200cc06580d525b209a40c384cd05ca3cdc05a8021035a072468b84a909ee001449685fb1ae500162a688a711623ca482d814527160e4c002928f0531035603380371a5200cc26680cb05ca02d40e480db1a2e06b479b80190da600c400684a9243e045405182690a9a03542e595c70b6242f42348c870a0e44d4a889645114e0e4c12e40d5801a00dc6948033099a1b4c06584a9243e0454051826900ce0b9405a81c901b63cdc00c803125ca03546b987610bd62a943c788630e32090a06ac2e5016a072401b81a28147032c25484cd05ca02d40e48f37003243fc04a81cd006e17d4319885516ba47b423681a10dd21bac15d8ba880cf00dc6948033099a032c0e6800d183e028c86984ab25b217d42aa8517255e09fc12382e51e6e321c00c847700ce47b437596451d1611b2051c0371a5200cc00680a31a0a17ec0f540a384d2003432680371a5200cc06584cd05ca43fc05a8cf90392115c2638d17010e0892018cc1d013a05dc6a583e10412003468083e1099e00c40bf80a2806303541f084ad0cb2033c68b803104d2035401b818704b6207479488251fd60f841778d290312070415384cf095a35cc32c842d027a129a06ac3e1099e00c413484ad167a06a405180d5054e03740648d29023213bc0c48d6b0ba6066a0c4cd290312028a0cdc31116d5046605181c107c204641928b7481bb35ac01882690352028c1f080d504b6207444984c901ba290c0d6819b1ae5037601882690352028c1f080d504b6207415384cf095a2cf4042919f01ba34a40d88189836a06220d8c97512f6240c352920281ab060406a403187c205dc00680310d9a23641f080310d9a12b430084f1099e03746948177090a196428b947701b6467416540318352028c1f084cf01ba34a425681c10362074c0ea8659054e00c4a3b84a701b6345c0488825103a3fac794813d03fb10b46b9413d860a0b7c09e41d59a52028c2568679036a0624a3b80da83a70f8426780dd095a1964694800d1a0a145ca3b8cff060e345a0d8c1a901460f840e0811902ee06a48ce82290502003467b8faf117a2b5a0d4cb6507c1037606e83e0834f30ec0ff417787c2133c0bb817f819605fa0c1d4772cae49b4185932e82ff0b4479b417782ee070c01880dd1a520ac40bf80a30122208c4258425099e12b41d28c41188635ac0d486590d9a060c134860122ee0334032418382fe174c0d895190eba42c468b41778386037469482b102fe028c21284ad074a00346208c430cb2060c9dd80cf08a205dc0d38a7a8387)) (q (ReplayFast.packedGroup 6 0x4435c8e62802304c400180f71f66049c0088dc2821f01d40018057021d046e00b80cb099e183484e411980ea133c065835705ca52c2087c10f1bb9044e0dc8017099e032c1ab8075095216f427b845f08c218342c3947704ee007c01080a924f2044c14891712961044e06584cf002e06e425484f70c1a18b413b410f813a3c3c73280c31dd500466ec8519002103de84d800281eb032c26782e9038e02d2079c0cb099e0d1a06ec6350501025e25780bf012e00dc06e4031806e00c406ec26b04660692018c0370062068a06ac4e901aa22b429689b281ab14bc29989ae805f01ac05f8f73006e01ac05f802f24ba069205cc52d13f502de502853913f901f6a39892080d700dc05b806b024a01f205bc8b7026101ae0358037005e1012035c037005e068c538806b018a000c0928dd5006e031409880b713c617946ca402f806e072419d8561095201ec017808f817e09aa035c08f00d601f645b800280d700dc0358e5700d600dc6f28de7005246ec482406b811200dc03e806b034622dc00181810bca00dc02e812702621fc205bc4eb13c101ae03e92ff00064a0441088a3095201ec28a806a811f00dc04484a900f6158419d81c9005f07d4017407d806e022403e92ff0006049c04781ab026212a401880b7002e15840e494132afd02de03d81c909aa202c2e59251045602dc276848513da043c0ee8947147102de4f48a3f03ba4914519408f895201ec19d81f5258901f645b80371bca02240d18131024627840018485239e3b7203dc5612ada072426a8fc70b920cb42fd841920f101660928002806300dc7ee8f39110100be43f92c4804f48f42934017804e000426a81c9002d009e01380cb00ea13542b081c9202e0cec17280b7200a0064258848d0981009e0e484d52241005e0659120801b2f9408f4007855e230a002c1b90921000e0e18059002e09a40028177004e0abc1f084a9000e01f4006802f013a31cc3118f2f118a233c82d8003012100be326808500fa096c40e8d5528b635aa013c017038100360c39382800b005c13483e10952016401784cf000e01f4002800d006211b4232938303820064013801d1e4202dc06484ed09d6022c694881d1046212c7a588511e5206b4042807d017206c40c495a50ba60e6c080875d03ce0a8494a84210c962014a2d8d588063005c13483e109520164267800700fa188c047956d190e192c32e80d508fe3c8405a812d003e0064020805500a606b423392090a0a044c018807b0d6e02542748177055e19b44628d6b010a0f84267945b186a05bc079828f1a5101ee1f0807d000a13dc2e586071a5201ec6a081e91a7501ee0c082af282a2a04411875d109603d2018c3e1095201f400280310dae01ea06ac3e10952023c2678c87000e01f401880d5277e4db424293410e2600fc37d852481ab005c13483e1019234a40c084a9011e55b432e864b099e321c3118059005e001c03e80050062325c06e80d5023202dc0d6929501ee119c013803f01164bbc903882510461c447ea884b02361adc477866c823713c440085cb278d03de32e929509da13ac23180f7004a1c440a8950325dd046632e84a9003e006423384ed09d637bc282811300e603dc90391672cf9044e39487110e7a0d4c42c40f780e6201c38b83d707ca2ea206ac0dd07c2325c00b8269019234a40c084a900b200bc267800700fa001401886d701ee006423384eb1bde035207bc031000a1b5c1f084a901ba005c13480c91a52060402c802f099e02dc0d680f7004e118c04584f11046172c42581e703fa350a07bc031000a1b5c1f08c97019234a425484cf000e01f4233802509d63f3c06ac0d51a8202e478640dd87c2325c254808f2ada19742678c8700b2005c003807d0062007411084670df64bbc90384ed09d61c44291807301aa03da047c01707c212a402c802f099e001c03e8031094a4e9c37d8f5d0ace0e6c150900d0042007490386391e4202dc9b684670e22071429584ed09d601cc03dc0d51ad5016601880171ad201f40188376805f005c03e803104d20164017807b0d3235b203dc26900f601f4766802f0d3101ee01782690d3201f400283751a81000e0018d6a80b309a403e8005006200346818cff19ea1d8c67b402f800a00c4102866b1a89005e00b800d01ba05fc6804017806235c41f084ab099e001c03e80050062003402c8e830ab651dc694864b00f600bc0bc80171fde23843ae8623293259242ca8c7308ca0b7430081bd1f7613a40a08d72802f001400b407b80b200140068cf50d7a01f40068cff07c23a0c6948131107501660e180852986209440e8fd503620cbc047807b00b1023e1f08007000a342c96a8f2f0662343a02cc3e1095655b432580e51e5202142678007225a01640d691df1a52180c064904507fd01ee07294c3103a220c79488251faa02141f084ab099e001c03e8005006200342a285570ab244b40d6805923be34a430180c9254e3a5c460812d0162025455e804100c23d3c16e8c3514f101661f0800700fa00146a092d51e5e0cc46a9400780fa00140188177000e070c02c846f08ae023c01985db09a201ec69482af0c9a510428c84b1005e45b421b95a122ce174430286db2c5a0bc2047c0311ae2070c0bb82af0226001c2878511095601640e18085103a4b542a28c431882) (q (ReplayFast.packedGroup 6 0x4258855300ce00a4a618147104a20841c98fd5105a1be407c8507067a0c4c1da81f30cc210f40ce92a307ea1d2c18b407980de0074033808500ea000c326815480e74404020806f01c61664039866704a101ce0338041003a01bc32680750006022400882b5252e2074794958906fa04c403c8125035a0c34486406f80221204020c4cf01963cdc02080750006007400885a280cf019ca3c85e080cf019c03785a1006e039a037c06700de00dc785406f8196019c06380750006007401480a310423f0c73181671e623b94254807300de42240d682268147031c03a8003003a00a49ff8e6280e7032c2678067003a022478390d31e164b642aa81cd23b6028a033c5e10b32031c00e80750006133c06580d7095203a4723806700e61ea477685d70f3603d49568edf01ef05d460840f581960ab2074c0c701c7479400e40d7803a01d400195551cc612a403a8003018e154c17080731e1d031e0088e1c809f09bc1da401da422013c6ed8b650039013e00e804f095201cc0899211019611fc01b801100ea000c0ab8d8480e7181c65440678196133c1c0404f80ce013c908806b0039019e03392111bb1013e9088067003a013c06592d91bb1019e02782e5003a166406584cf002201d474780b500a6591c0e7832b06520ae47bc404f803a032c02784ab0da6133c0338b3d242237640f78ddc80cf007406584cf039a013c2aa86d30956476c90880a2809f484400e806b003a1b4c90880111bb236546ee8d851baa29c432684c903662964b0f401da42207e200dc35923c1005e9f687ac8023005c908801103f1005e00d81b9018e09ec03a80030052006c0dc80c72c6200dc908801101d2198400b86d5003a1b9c17288d529620a8c04888231e96013c96783d2803b4fdc00dc0d70962484400880e90cc201d400182e5003a134c02b9005027651dc3b681ad023a006c071864b00e603dc35a94611f66160c411884b16550076908801129ce045c06b801100ce0b94177828300ea462422782bf0cb200741d091470376143c61140d7802203d409d80d681eb484400880f50086082a07ac01101e903a663f80110001038ea2b85e0809f167428495fb0b41006e00b8011003611f2022c029009d006e021859c802f00440008235242a004403a80e302460464258801b0ab6005c177828300060474039955502f2041c08b811b087e065c3c286ef01fe53ec8028045061a1e5c8b3839905ce040c074836f16d903fe28381ad01fe41c208dc0f70b96198403a8003242204749c386b51046212c0f281ad2886045e02180e681ef198415190a9023a0adc15880e70cce1752071c1190022082a052c5110ec9006e2ad811905de0044141801b014a179ca7384d309624acc2c9858f0efe1d92052c011002e0464908855b003652a403985d900ea000c093811d0262066a039c2f50b41006e00881190416004400b81190ab648440b181970cc203dc00d81ad01c60bbc14180730bb20bd42d084b70f020534b244073802201d400181270236006c052814b035a065c33081190262058c90881e5145e211c42490b910563f0c4518073023a4e1c85783af049d01ce2ad80170d9e12dc3c084a72c92195c283873100e5038e03a8131000614a4a7380e3024e17648388a4b108e146485c834b097e3d04073401b81ee00440cb866100ea0464098811b2422156c00b82ef0506000c08f81610036007c7e7813d29ce038c08b81270bb21cac02180e70d9e12dc3c090ef030652ac52d81a706322df209ec4d3200a120c173887c823f459ca21811780ea000c29494e701c6049c2ec89eb14ba169452540f7802201d408c81310ab6005c0018053038a03a408b80f722ce510ca7380e30a46049c2ec851f14ba295417286ab1441046e08c8017002201d409890ff00ea000ca7380e3024e176449941198022031c0dc844900020644302821681ef0714a8640f58606142206bc30311ba0d12033c8dd020d00460088cad01961b4c254806702c63dcc26784f70c0e2f62033c0f704ee007c01080750006049c00886d30196133c25484f70c0e0bbc1418cad01ae0d5c90882e500ce53442528c91087203d419440f784ee0084065847f099e0d5c32380110da612a427b8607002e035c03a80f72bb6171c1728101053202d4194812d0296108422286a113b503de13b801f0196133c00886d3095213dc3038cad2422019c15d84a501eb0a44a9840f39b863b8c34c8edc8023133c065801101ea005ca3c866301e603dc3d58b6524220b9479b80b5003200840dc94d10c1a1e4c08c8b770356269a08ccf5528d6090c5bb81ab152e2a642968a9a81e7032c87f80f3022748446ee40f381ee005c06584cf0cc603d43d580750006044c0798e6482273c340e895550c1a3b844a58181035a01ba07bc01101ee3a0c73280171e1a3a0c03a8003024e176409e40f78022032c74180f5002e1eac03a81ef1cba17c407b410f8f36146416695f881ef000c74181270279035e02981c50161004626780cb2242044c00880d701ee052c172964481ef12ac2de84cf28ee2d9406580750c5257d407b90ff2c7d03de63f90d481af06e408d4011822606e40d680f5002e1eac5b284cf019601d408c82a3023612aca3b80d70ab613dc2e58277003e006402b810f241211b463d86190522481c0af81630fa2) (ReplayFast.packedGroup 6 0x43dc07e85be801b12a497284cf09ee1214950800d02861b3400c801b183a00443668003050251cc0108ddd1dd6258444b81990a6a51ac7af852d13f10086008800328e60a043668031006e027401086f51b2900c600880030502133c33194730d9a02740108dc3021e3762010c04f12c2225c3438f6701d5006e00884cf09524b9424284f7001a1b3400c86b725423af4752801b0cc6043c75b401b80223af40018037247a38d409385f1126608747af94d31329006659e82310229003600884a925ca133c27b8485012a4a8400d800d00323d9401880211d760044140809d1bb6013e15389528043004426784a925424b9424284f7012a006c00680191eca00c41408021013a0aa44a940218022008426784a925424b9424284f7012a006c006807100323d940188281013a3a946d98eb70a320ad45694021899e12a495092e5090a13dc04a801b001a00647b28031006e0082018c01100060fc400f8011010a000ca39809d1d4a1934061801d006e56ec10091f30a8a565c05284a6803f0044a398eba80330044006850709524b9426784f7090a006c04a92a100320b747b98163009e007c01880598952029404340318022000ca3995bb2b2e31f4752401f802212a49728485099e13dc04a800d0032006c16e8f73009e01c495082810dae1ebc001801f031a3dd40ef82630272069c253812d05220a3405a81ed011d007e25492e5090a133c27b8095233e46d400680310dca197400f956c8063004425492e5090a133c27b8095233e46d4006801900360b747b9804f00e24a8414086d70f5e04b409a8131034e49ac0d280b92ada053c02c803081730044098828100060a44047c125006300c450389f3076627c2027c0372be2023c0d2401989524b94242800d00e2006c9508003009e0062038cfb1247a510200cc019004100c650489fd13f627cc2cd80710e8d008600892a100360a0424d80028033004400684a9099e13dc36b8037050e11040028019052203b4865956c8033004425484cf09ee1b5c2208287006e074400692a100360a043d780030032086c1f78139025a200c5208371024a27cc4fa83fb140d006600884a925ca133c27b86d7088200141438037001a4a8400d8281090a467ca0c8da900320fbc0108112803312a426783f50e9a1f7486584a7051a00640188adf16361aac59140318a662c6458986ab15b900665928b2f0d562b82006c01109524a8400d8281099e13dc04a800326a611b400c8c9901623c84175800d05ba0a34ab687e1009e00c48b080b907223d6a05cc0110502000c09280e6806300441408003024a04c4073400d8022133c254846d003202c464c93532542006c27b86d7006202e401b923d02620f1c01783cf001902e60088031099e12a4236801901624b9427b8485233e46d4950801b0dae02543318011035a0a0400187331eb604c40f694732b760404acb811f017104062c894f90b1d02e60088bff1d4900c600884a908da006479082eb099e02c464c935325ca13dc242919f236a4a8400d86d70f5e02540018715220a1f8c3f68101006200341d283f3052e02e4076956d06e21cd438090c70aba049408e41238a7614d4584411d80220a0408e811f13f227c44ff8a07045e15ac33486de823f004400195bb0b9a565a08eca2914a627f451b8a5b14ba08b43348743101902e6008828100064584a5991f7024a02e408bc0d713f902e608b80b913f1045e008801d0bb256ea006c011001904061c8841a8063000c092892280434c44018401b807e006c7ff80208063545c401841f01690086008801b095231cc01f92e5099e13dc36b8485233e025472491b50e2a1c848b7837f003e129c32e80a50f2a200c017812c803f13ec863851280370044267801f016a045c01084a925424b94242803f18e601541428343070e3dbc42b8fb111f2408c27b86d7233e02547b691b50062086c08c801b0202221c3d68433100500c600884cf095213dc04a8c73003e02d4950803f00aa0a141a1838711f2408c36b811b2006197405281350062468208dc0ed253d007e00892a10952215c81180552922045c95b801f007e31cc142834301520a2c1468f6d1ec255b4ac984fb09524b9426784f7090a467c8da809502b204640ef8511230d0466ade806a822f004495084a900aa215c811949118e600fc26780b11e4208841258025051a13f4ab6815301dd015602a82551e41044e09c91a08207332c6758b8119cd03fe09289fb140a14cc4fe406f86be01ba07cc0111dd20abc75240f59baa36546ec8dc30bca049c26d40e9a2563b72073c9f9017227f2071c4852706457c9a040d78022000ca3983f12b760074aaa8ea48197096418f40c78bb2136a051caa3026602d2046c937126614cc49840798022000c1f88179003901d61d68eb680e7004400195bb28e6565c1d68ea480cf00441ad955300cd01be0088353050a54a2033c72b025e33ba027d473011900768a18011803a2d9400e800127760042020c7b305b1004600e800104920f740088553003a000403a8003070a0b8411a83d280230044240401d809e010400e8043806e0f7200ec01d0082082a00ec067003a02240208042809f013c039806f0082038ca73404f80e60104033801d00f2041c05182b5009d028e037804100f201cc07280750006049400e801101b6)))) (q (q (ReplayFast.packedGroup 6 0x1d64da853b126101ce06a89b5135a14e44dd406f801a032423f805d00c251cc01f806708be18dc01b84cf0cc6188c254860709d23d54051878300e627543e8820d040e1b1c199894300de3c1a039c0071e1d01be4d6856d1379019e0648037099e11fc331800d09524fcc85e85cb0c0e141c0708f550146262438f8f0d09b63baa030c011019200dc267847f0cc60034254801900c24fcc09f895b0b961adc02a8f811ede1c7c39340618022032401b84cf08fe198c006845f009201547c08f6f050a0e1c3998333071213a417d89b8809303240304019819200dc267847f0cc6003400c845f009201864af895d0a5a14c42978961124225943038f5e8093004402a90b71f023dbc02440198022256c85b896e802b00547318011000a003431a947300ba037400c8789001a12149a08c4b0952133c568867d031655b42d7829480330014044800d00c218d4a39801880c3398c00ac005001a188c0034005800a032400a4005802238d4002804d802201349898eba809b004401b84cf08fe198c2548eb70022133c01b80a31d7a3a9400882e12bf2151c3018eb2800b004432f8029001a188c3268005254e018474186b71d3619ac33688cf20b602440b98dfc800b004401b84cf08fe021400686230952013430384f70d6e3acc008864d006e00a404292011d361104002805b23e603dc6fa405b80223ada026c0110cbe3af436b80a3006246044628eb70d720c74aae403180223aca00cc0111c6a39146ca90cf0f1245f200ac0111c690036008800d019202fc95084a9026200642838c731f124e0c14084eb0062013400a80bd01ce048c02cc5311621005601791ed16ba00547d6878511710136a1f80b6806300449508003095200642838c73001a032400e80bf07e251cc9c18ea5013a035c28680472b02030c17191ed1d761e3445e40198022003406492a1026202fc00184a9003200c42fa804d00b231cc140805b024a51cc1f8801d148a17c475e8ea5013a32f4061801e80b704944fc40598022013400c80310bea133c2aa9015001a032495081310006016402d82812be20d841a98da5148203fa02dc5110a1e17d425484cf0462155480a800d254200fc037834924d601ec944809f039603bcaca40598aaa405413380592cca57c202cc011000651cc65895f0809b006401885f5099e155480a84a90a2e12146259383201e0292018c0110032003406492a1026202fc00184a9099e00c4a74848500b6312c9c180e302522d2c9b8836506d2215c00b878b2ada51dc02c857900ce013409283f113ed019e00895bb27890136001804d024e17644f1807913f9013600e80db0b3d00c600c800d01924a8409880bf000612a4018804d1dc63914008804d1d4a049c267817900ee0c3c7628e090e12065c59e89e71dd50136008888b1d6e00a44458e5d1e62204c85c937b00be3e747854031800604940188d9311163632018cdc3018e376200cc00d01924a8405f800300d6019c07a800d017e03245ec92a1000600a400680bf00d6019c0648031009a00643c480f311163972026c5d90bca3c0a018d2a1000600a400680bf00d6019c0648131095200c48568c7309d65104047802900321e2409280f30a063972018d2a1000600a400680bf00d6019c064804d003a00c2033c4cf090a016c1599382809b00449508003024e0a0400680bf00d60324098804d09d6045a026c00d019202fc95080110006049c140806b026201cc4fb403180321e2404888211f86433c72187ef1c8100660088e310fde38ca006c0191eda01340188019215a11fc2548c7300e2141c00684e9233e4a8400184cf010e01d4033860101ea00a4047c08f23d60114771408f81d23c0a033c03f00de31cc3bd860d0af2161425380670149021e0268031003242b423f84a918e601c400684e9007e4a8400184cf0c0e1dec59e80870f823bac6ee808f0a323c32047c9b913260bf40cc40878022181c26781fb262202c498c816880eb39146ca8e5d0a3206644db89b905fa1b0434f89931cca1fac4df404d803242b400684e925b200ba018c011003242b423f84a918e601c400684e92542000c752804700623adc01b92d900f638d47598dfd23d605ac6d9814327ce0d32018c01108fe3a94254801918e6141c00685cb254217140014019802211fc00685cb2542000c00c80310c0e17ec3008ea51c6a3adc75991eb024e36cc2a784da8063004400c8ebd0022133c254801908fe00340438ebb00ea3d949a98f730546141c01881630b0e38d40268eb280eb4a8403a4087a542050c03ac0111b663a94001802100d601d4759402180223a9400185f50c063adcaaa8e3480330044950800328e60a0423f80190042076c722402188fe003425484cf006e181c59e8ee312ce3baa00cd2a100060274016800d0952133c0238019004242ec027c4cf0d7a1b046ed8ddd02164c4c6ec912b1b290086008800328e60a040a193530062076c01040319ee6161c7b280371c1607c40ef908c80431af47314019802200349508003050251cc4ad84e906f1003600892a1000612a49728485001a1ca41b580191142006e0088cb28033004425492a1001a0dac26784f7007e00643d7918b0dad0066008800d196612a497292a1001a121426784f7000633bc66586cd19d600647b68c6680331cac39780850206) (q (ReplayFast.packedGroup 6 0x1b144094005916e000c00280130032006c0058055010a424402d400b8036002c05f80191ee6058c7b282a3007a050c0098005116e000c00686232472064c058801d003e00c4a9b805a803f018402c85d30a8e1da432690768017002c009801b003222dc04d401b8016004c024802f001a12a405f814301c6117c28b91ed0c323db49034019801a1214625800503a222dc30b8643026e002c9db8003024e03b2009c021116e000c00d9473009a002c0098dc3090a0062009c0210016319c631801b013a001445b8003001a49046ec80130552376c32c87728027008400580131b76001445b8003003602749208dd9024e319c6319473009a0744006813100d604644f7801f07de47b2009c005116e000c00d809d005a3cc4409884f1056049c0068623054a004a010c8b70006006ca39804d000a074400684cf017e050c23f86fb0042117c013895d12be04c40f04021807a02fc033401f88be04c450880a313ed006e00d800d0c6a0014005801f27d2376c41c8dd4803f006c45b80030952007c05f809727ce11fc3a4401f801a18bc01f800b18c636ec00f8dc3090a4d049b68cb5196d007e00d800b1baa22dc001802f075a376200dc00d0c5e001445b8003001612a4267812900364fa46318c671b8636ec015888b1e62376440b85f50462212c93591ed16ba1e140b18e951bb9006e002842527d204a400288b70006049c006862f0c6e00fc00584cf18c6319c6e1802b02f6431c4458f311bb2204440b85f51106212c0f181ad028a1702005c00d001618d4317803f000a22dc00180290952133c00d8129003e17d428b85550462192c80a91cf1dd2331c02a80f926f649ac79383fe803f00140bc88b7000600a4045800b003604a40068635000a22dc00180291042208c7e1884b1e62015477180f91d2a01dc9c68eeb1d8a1c24704401b801a002c31a8005116e000c014808903a22f64094802f011620847e18f3101f203ca005c051116e000c00684cf28e60a0c005801b0042033400f4021803e014445b800328e6006c006800b0c6218ac141800503a212a426790c7094e19ec2c6867523da0b6c010401f916e000c02880052a5a02e2005c005116e000c02894731fbe2084416882510a62074014800d0952133c00f800b0a0e44d4a388619010a51dc06780b9008a031a00fc005116e000c24291cf00a9002e02888b7000651cc0068623000a0274090801f056a004c0588f29095245fc8e7800b00aa312c30b920701ee02dc8f69499018e1d5404240f7800a22dc001802910b501460028fdf104200147e1805081eb4d7c3c0939280a322dc83980028023004402840ed80220592075c011029103a6008833481cf00440d740e3802220f2070c01111c9037e00888c68137004404d40dd8022094a007c011001d035e00887d681ab00441cb40c980221b8a063c0112b75030e0088ff4817b004479940b98022565a05bc0112b0102c60088e9a8147004485b409f8022464a047c01101bd021e00886dc810b00446fe407b80221b6203cc0110db501d6008845080e70044226406f80220faa036c01105b901860088ea080b30044751405580223a92027c011050901360088280809300446d94019800a22dc001812703a204c44fb4015824e24aa002c015019200147b282a3116e00640088049002a032423f80051ee6058c7ba8e0b207200dc45b8003009a3a6c132876900da00446fa83ad1bf5013600a80c9000a22dc3ea800280930054064803708fe22dc0028f750286000c7838f0b075a3ba200ec0111d6a3ae41d68ea6800b004400284a9002a00749f986070dae04fa002c011099e12a400a8037019200749f986070146003409f8f55116e000c002865f01ba1a0402a8b03160e2c143d88ddc803b005406488b7000601240268011001a22dc00180050092015400a80c9006e133c242866308be376c6e1863501ba18c400e809d005a013a00ec05909d2007202ac01107e218d46ed40498022003445b8003000a01241f886370cbe12a400a80c9006e133c0308f550146377402a806f0c0613a43c187d080df01842548015001a3d5424280c9006e133c331845f00e631aa030c011116e000c0028db3095200543038c6b0192003445b8003000a01242428dc3006e133c331845f0c46376428c9459110a3efc79782f700e629dc4c9405580221b1c6d94049802200540648037099e1214331800d08be22dc00180050092018402a838f1ede2d3c1a84015916e000c0028015017e365200ac06f002900765868b150a6214bc501861f164d0056008807900ea003422f88b70006007414084cf090a00540a186fb004e01642748f5d277e04b4098812501f501e60088075001a117c45b8003003a0a042678485002a050c37d802700b217d401740599eb61c4430f80e7024601645854027804e198a03ac8b70006001403a803d1b2901d6033806f9eda0052033d0bd09524b94006871d099e13d496b956d0af212a4006871d25ae313cab64015916e000c6ca8005800a005402e800d00de019c31a947300c101be0648037099e11fc331805d001a12a41498603254e117c04a807300c21ca47aa87110fda51cc7eb858c80cf032401b84cf08fe198c02e800d09520184a39803f0c6e019c22f806f18d601cc30f8075135e24bc29a89ac80eb01d429685311265) (ReplayFast.packedGroup 6 0x1d451c4017800e0024001804f0032049400b8093005e01f200bc00700060054092865d007a5034004800d069e1984258804f0132007c005c05d26b90026003803d281a12c4001804f21f23fdc1618bd1032a02643878b370cba0024011805d00a2161c1fe4009896200f4a068ff7032a0b0c04c8b370946088402b803b00fe401408d8298800f00240018005007e00740058ff1002e0294004803f0016001400384b1006e008c2368f5700423f3c8084017801200fc0058ff10006001400e90f90962005c011846d09a618bc7a140178016000c002801d000e002425880170b02129c05380ad032206742c3850f007e3fc40028037002a08841768025005203bc10c8359003601ca00bc50f001200fc0058ff10006001400e8015006e004c00384b1002e18142bc858500f23e4c253800f014e02b411080250052084457c87d0802f002c0018005003a001c004850f007e3fc400290f9096200dc00a822105da0094014802b01de0d640868213042a029c9599187002e15fc31791b508d201ec52080cb0ffe3ffc039402b837251dc053821280530884084909f01de0e0c1c695a105163afa005c003000a00740038009007e12c401b805700a602ac05080a9004600a428780a5213e4acc2ac85790b0244541098f61101d001e0039005037e0024269805721f212c40028037002a01ec07380170e6e07da003c4b1225200140048019006e008c00285070006005401581250082001c023888b00c6002c2d040078006049401f8005002a16ec87b80071042188c7e180691b4e099c0c28fff0cc1007601b801c805318f4445863a801300240029129000600640fc812521ee20847e1947300d1002600a80050bc1000e01c8015000a01ec001803300b2019c258800908da01c401b8015000a004c00787af0052016401b804b009200b47338f93015d00b63cd8c070a320e12004c00300ce00cc01b8015000a004c258845f00463d7437d852300f6039c00487af18f500263d78029006e1e943cd8c19180e14bc5fc4003806600dc00a8005002612c40258ff100b200d42338469005a000c2878061008601145a980090cc2178400c8005055e0aa410f9673048901161c6823b017a0374175825701dd010e0028031802a01ea013c0b3192a0a3428b401b8f5e039a00ac005004e050c0188019002a013c092806b2776082c0bc891f00360a8c15582a70cc2065c02184d300a9010e02e918d01390076083888b0bd100560218027028600c400a84b7000a0f1404387810c0a529c092888b01b60e14269801d0035010e01b800507b9009e0028043006600540148059006e00e40438605004e0e1428c83d900b602743028037028600c406d8941033a1984022833f1305016e00a8095096e1cbca20806508d9010e01c806727761c32019c0050066082a020c0f1069500c600281f8803b0a8c00e4015a33a197c2b48031008207440028143006601ac9dd80430f5e0054093804f127224d402d87fb0fd624dc49d87050e861dac47a88e706f61a8c490804d924a0e1c026405b83a200cc02781270032050c035866101ea24cc28385d909b205e4a5b805e802b01040e88005003219842128143006601ac00a40438082074400280190cc210940a1803300d601d400a4041800a0104021808100830014330814300b6166401884b701064634a6591a3041607e404e8605030a0cfc1e98f55150a161c0204083806212dca65805b010619842cc80310c6a117c8d1820b0083006430283d301ae109c04e833f171e2e1c5cc8b9b010a083429e8040810b2e1c4388b9c8107020c7aa86050415020e01884b72995016e2cc8031096e001433080d307a60b14a658045013a0cfc06983d3078a1a4c2cc86310c560194863850f029a117c2918b63070900c60188781000a016c03a803707a6034c1ee405b800a00c43c0877700b502069dd84d680b71984a1983d30032109c06b87bb17861e942f88037041500c63c0857b00620b5c1e940318102016c2c2857b05ae3e2c0a18fe10032198401884d301061a2c017947301d1020e25b805d08c902069dd857b05ae1e04952857b0b12161425b86610c22050c8b5803101ae020401c802908da1e6c3458b748103035ca198031003200bca3980e9150629cc14581fb03f2057406d405b8f021ddc9dd805b00321984213803300961e940408059005202bc0fd81d6809b09540264081803201d406484d703ae11f201ac035204d005601981d1009e005203fc261004101de00c8425125501be0e4803709aa1984000812500d6013c05a8fdd27760a2c004892280b7133c025805b0165017602e848c80d70174047404f80ba04c2026c05d009d00be02e804c800700bc001402d805a000a033c487000501860958002807300e40014035806a000a02dc0c50005016606080028097012c001405581763f8200fc3a5003d006e02e801a803b29bc00e40518e5e0d22024c59901b1011649e81a680831d74020402380460c4a013c0270c35003600680188063041400c400980120062017c04b00fd00b60258080805300dc0cf4027a59a0342010c05709a6120a00fc093032a162c50f8a0b07660efc041401b8056001404888211f86369c03485070035007600286591fc2526c04f401ba2d6035200cc00500dd004e06f85e0801b03844be85d48017))) (q (ReplayFast.packedGroup 3 0x3aa00bc009005e000a007c661002a12c44f889d9077a0f2c1d889f5140e27cc03a831b05221ebc28b800e80170034003803d0962005c005400d800e005401e940d001200340018125009e0064017947313dd005e2698057032a024c0138a4325520a24088400b832a058c0038015007a5034004800d069e1984001804f0032005c092801f084a00740618fb10015005e00480070962000c02780170a2e06540b18015007a5034006834f0cc200640018125003e109400e8013003601e43fc87fd011a024c13c401f824a379c4d480eb04a20394023815a803b283c511809300ee0cfc128401b8cc2006400787af084e) (q (ReplayFast.packedGroup 2 0x5400c8003009e0494004806b0016003416081a100de004c03d8934801b000c00a806d074a0fbc1f183db07d224e44958929124e1c2c1b9839510de21841a0826d005e2482005c0070416000c0038009009e0494035891f02f207e2004c003000e0494027803d281a1984004834f001a002c00b800f0022) (ReplayFast.packedGroup 1 0x28001000a000c004800700d60494027800b124600640018031126a0be417d82f312420134495400b800e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35596 : (runProg 6 (evenMask 217) (s35596,get4 s35596 0) p35596).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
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
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1081 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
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
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4093 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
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
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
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
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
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
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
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
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 12] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6057 := (m.poolC false [5, 29] [24] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 51] [58] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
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
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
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
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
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
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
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
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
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
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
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
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h8 h10 h36 h38 h44 h52 h55 h71 h74 h85 h98 h108 h116 h119
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s35596 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3312,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z816,Z4947,Z816,Z816⟩,⟨(R u27 Z1560 27),Z5824,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2475,Z7347,Z2475,Z2475⟩⟩,⟨⟨Z190,Z3620,Z190,Z190⟩,⟨(R Z1038 u116 116),Z5116,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R Z1815 u97 97),Z6296,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2790,Z7534,Z2790,Z2790⟩⟩,⟨⟨(R u10 Z484 10),Z3891,(R u10 Z484 10),(R u10 Z484 10)⟩,⟨Z1223,(R Z5378 u36 36),Z1223,Z1223⟩,⟨(R u121 Z2106 121),(R (R Z6727 u52 52) u116 116),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2945 121),Z7816,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z686,(R Z4827 u8 8),Z686,Z686⟩,⟨(R u91 Z1422 91),Z5596,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2362,Z6926,Z2362,Z2362⟩,Z3198⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3375,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u85 (R u65 Z862 65) 85),Z4972,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1606,Z5956,Z1606,Z1606⟩,⟨(R Z2537 u97 97),Z7399,(R Z2537 u97 97),(R Z2537 u97 97)⟩⟩,⟨⟨(R u71 Z332 71),Z3696,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5174,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u101 Z1895 101),Z6372,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u55 Z2813 55),Z7654,(R u55 Z2813 55),(R u55 Z2813 55)⟩⟩,⟨⟨(R u10 Z576 10),(R Z4735 u8 8),(R u10 Z576 10),(R u10 Z576 10)⟩,⟨Z1246,Z5401,Z1246,Z1246⟩,⟨Z2214,Z6784,Z2214,Z2214⟩,(R u121 Z2982 121)⟩,⟨⟨(R Z718 u74 74),(R (R Z4860 u8 8) u36 36),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u85 Z1493 85),Z5656,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2394,Z6953,Z2394,Z2394⟩,Z3241⟩⟩,⟨⟨⟨Z88,Z3463,Z88,Z88⟩,⟨Z927,(R Z5018 u36 36),Z927,Z927⟩,⟨Z1648,(R (R Z6014 u52 52) u116 116),Z1648,Z1648⟩,⟨(R (R Z2641 u116 116) u119 119),Z7455,(R (R Z2641 u116 116) u119 119),(R (R Z2641 u116 116) u119 119)⟩⟩,⟨⟨(R u71 Z384 71),Z3776,(R u71 Z384 71),(R u71 Z384 71)⟩,⟨(R u85 Z1126 85),Z5221,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u37 Z1960 37),Z6572,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u55 Z2868 55),Z7699,(R u55 Z2868 55),(R u55 Z2868 55)⟩⟩,⟨⟨Z639,(R Z4760 u8 8),Z639,Z639⟩,⟨Z1329,Z5443,Z1329,Z1329⟩,⟨(R u44 (R Z2245 u36 36) 44),Z6824,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,Z3105⟩,⟨⟨(R u71 Z759 71),(R Z4885 u8 8),(R u71 Z759 71),(R u71 Z759 71)⟩,⟨Z1514,Z5732,Z1514,Z1514⟩,⟨Z2430,Z7004,Z2430,Z2430⟩,Z3273⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3566,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u91 Z980 91),Z5051,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u98 Z1753 98),(R (R Z6085 u52 52) u116 116),(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨Z2758,Z7482,Z2758,Z2758⟩⟩,⟨⟨Z406,Z3854,Z406,Z406⟩,⟨(R u85 Z1175 85),Z5337,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R (R Z2036 u8 8) u36 36),(R (R Z6658 u52 52) u116 116),(R (R Z2036 u8 8) u36 36),(R (R Z2036 u8 8) u36 36)⟩,⟨(R u57 Z2929 57),Z7786,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z670 u69 69),(R Z4792 u8 8),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1385 91),Z5485,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u101 Z2317 101),Z6860,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3172⟩,⟨⟨Z796,(R Z4911 u36 36),Z796,Z796⟩,⟨Z1539,(R Z5769 u36 36),Z1539,Z1539⟩,⟨(R u44 Z2446 44),Z7298,(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3294⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3316,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z820,Z4951,Z820,Z820⟩,⟨(R u27 Z1571 27),Z5839,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2482 u108 108),(R (R Z7366 u52 52) u116 116),(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨Z247,Z3647,Z247,Z247⟩,⟨(R u85 Z1069 85),Z5127,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨Z1851,Z6318,Z1851,Z1851⟩,⟨Z2796,Z7541,Z2796,Z2796⟩⟩,⟨⟨(R u91 Z546 91),(R Z4033 u8 8),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R Z1227 u8 8),Z5382,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u44 Z2118 44),Z6765,(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨(R u57 Z2951 57),(R (R Z7839 u52 52) u116 116),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u10 Z690 10),(R Z4838 u8 8),(R u10 Z690 10),(R u10 Z690 10)⟩,⟨(R u91 Z1426 91),Z5606,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2371,Z6934,Z2371,Z2371⟩,Z3202⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3412,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z883,Z4984,Z883,Z883⟩,⟨Z1622,Z5984,Z1622,Z1622⟩,⟨(R (R Z2565 u34 34) u52 52),Z7406,(R (R Z2565 u34 34) u52 52),(R (R Z2565 u34 34) u52 52)⟩⟩,⟨⟨(R u71 Z343 71),Z3743,(R u71 Z343 71),(R u71 Z343 71)⟩,⟨Z1108,Z5179,Z1108,Z1108⟩,⟨(R u101 (R u98 Z1932 98) 101),(R (R Z6388 u52 52) u116 116),(R u101 (R u98 Z1932 98) 101),(R u101 (R u98 Z1932 98) 101)⟩,⟨(R u55 Z2821 55),Z7661,(R u55 Z2821 55),(R u55 Z2821 55)⟩⟩,⟨⟨(R u44 Z584 44),(R Z4739 u8 8),(R u44 Z584 44),(R u44 Z584 44)⟩,⟨Z1251,Z5413,Z1251,Z1251⟩,⟨(R Z2221 u108 108),(R (R Z6789 u52 52) u116 116),(R Z2221 u108 108),(R Z2221 u108 108)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R Z722 u74 74),(R (R Z4866 u8 8) u36 36),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1502,Z5691,Z1502,Z1502⟩,⟨Z2404,Z6971,Z2404,Z2404⟩,Z3260⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3471,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z933,Z5026,Z933,Z933⟩,⟨Z1652,Z6037,Z1652,Z1652⟩,⟨(R Z2646 u119 119),Z7460,(R Z2646 u119 119),(R Z2646 u119 119)⟩⟩,⟨⟨(R u71 Z388 71),Z3813,(R u71 Z388 71),(R u71 Z388 71)⟩,⟨(R u85 Z1130 85),Z5282,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u55 (R u37 Z1972 37) 55),(R (R Z6587 u52 52) u116 116),(R u55 (R u37 Z1972 37) 55),(R u55 (R u37 Z1972 37) 55)⟩,⟨Z2875,(R (R Z7708 u52 52) u116 116),Z2875,Z2875⟩⟩,⟨⟨Z644,(R Z4767 u8 8),Z644,Z644⟩,⟨Z1355,Z5457,Z1355,Z1355⟩,⟨(R u37 Z2281 37),Z6833,(R u37 Z2281 37),(R u37 Z2281 37)⟩,(R u121 Z3132 121)⟩,⟨⟨(R u71 Z765 71),(R Z4894 u8 8),(R u71 Z765 71),(R u71 Z765 71)⟩,⟨Z1518,Z5737,Z1518,Z1518⟩,⟨Z2434,Z7010,Z2434,Z2434⟩,Z3277⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3575,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z995,Z5062,Z995,Z995⟩,⟨(R u98 (R Z1761 u97 97) 98),Z6090,(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨Z2771,Z7503,Z2771,Z2771⟩⟩,⟨⟨(R u65 Z443 65),Z3861,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u71 Z1182 71),Z5348,(R u71 Z1182 71),(R u71 Z1182 71)⟩,⟨Z2054,(R (R Z6690 u52 52) u116 116),Z2054,Z2054⟩,⟨(R u121 Z2933 121),(R (R Z7791 u52 52) u116 116),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z674,(R Z4800 u8 8),Z674,Z674⟩,⟨(R u91 Z1390 91),Z5491,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2329,Z6871,Z2329,Z2329⟩,Z3178⟩,⟨⟨(R Z802 u8 8),(R Z4927 u36 36),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1543,(R Z5783 u36 36),Z1543,Z1543⟩,⟨Z2450,Z7309,Z2450,Z2450⟩,Z3299⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3351,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z824,(R Z4956 u36 36),Z824,Z824⟩,⟨(R u91 Z1585 91),Z5850,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2486 u108 108),(R (R Z7373 u52 52) u116 116),(R Z2486 u108 108),(R Z2486 u108 108)⟩⟩,⟨⟨(R Z272 u38 38),Z3665,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u85 Z1077 85),Z5141,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u37 Z1880 37),(R (R Z6336 u52 52) u116 116),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2802,Z7554,Z2802,Z2802⟩⟩,⟨⟨(R u91 Z555 91),Z4095,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1234,Z5390,Z1234,Z1234⟩,⟨(R u98 Z2160 98),Z6771,(R u98 Z2160 98),(R u98 Z2160 98)⟩,(R u121 Z2974 121)⟩,⟨⟨Z701,(R Z4850 u8 8),Z701,Z701⟩,⟨(R u91 Z1430 91),Z5625,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2378,Z6940,Z2378,Z2378⟩,Z3206⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3418,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z904,Z4998,Z904,Z904⟩,⟨Z1629,Z5994,Z1629,Z1629⟩,⟨(R u98 Z2584 98),Z7428,(R u98 Z2584 98),(R u98 Z2584 98)⟩⟩,⟨⟨(R u71 (R Z348 u69 69) 71),Z3749,(R u71 (R Z348 u69 69) 71),(R u71 (R Z348 u69 69) 71)⟩,⟨Z1112,Z5189,Z1112,Z1112⟩,⟨(R u101 (R u98 Z1936 98) 101),(R (R Z6478 u52 52) u116 116),(R u101 (R u98 Z1936 98) 101),(R u101 (R u98 Z1936 98) 101)⟩,⟨(R u55 Z2829 55),Z7673,(R u55 Z2829 55),(R u55 Z2829 55)⟩⟩,⟨⟨(R (R Z613 u74 74) u108 108),(R Z4743 u8 8),(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5417,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u44 Z2227 44),Z6798,(R u44 Z2227 44),(R u44 Z2227 44)⟩,Z3052⟩,⟨⟨Z727,(R Z4872 u8 8),Z727,Z727⟩,⟨Z1506,Z5718,Z1506,Z1506⟩,⟨Z2412,Z6977,Z2412,Z2412⟩,Z3265⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3491,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u27 Z945 27),Z5035,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1656,Z6057,Z1656,Z1656⟩,⟨(R u55 (R u37 Z2712 37) 55),Z7465,(R u55 (R u37 Z2712 37) 55),(R u55 (R u37 Z2712 37) 55)⟩⟩,⟨⟨Z392,Z3818,Z392,Z392⟩,⟨Z1136,(R Z5317 u36 36),Z1136,Z1136⟩,⟨(R u101 Z1995 101),Z6606,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2901,(R (R Z7729 u52 52) u116 116),Z2901,Z2901⟩⟩,⟨⟨Z656,(R Z4783 u8 8),Z656,Z656⟩,⟨(R u27 Z1377 27),Z5463,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u37 Z2290 37),Z6850,(R u37 Z2290 37),(R u37 Z2290 37)⟩,(R u121 Z3142 121)⟩,⟨⟨Z777,(R Z4901 u8 8),Z777,Z777⟩,⟨Z1525,Z5750,Z1525,Z1525⟩,⟨Z2438,Z7015,Z2438,Z2438⟩,Z3281⟩⟩,⟨⟨⟨Z180,Z3595,Z180,Z180⟩,⟨Z1018,Z5081,Z1018,Z1018⟩,⟨(R Z1786 u36 36),Z6248,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2778 u38 38),(R (R Z7508 u52 52) u116 116),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u10 Z471 10),Z3874,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨Z1203,Z5359,Z1203,Z1203⟩,⟨Z2058,Z6715,Z2058,Z2058⟩,⟨(R u121 Z2937 121),(R (R Z7804 u52 52) u116 116),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u10 Z678 10),(R Z4804 u8 8),(R u10 Z678 10),(R u10 Z678 10)⟩,⟨Z1394,Z5503,Z1394,Z1394⟩,⟨(R Z2351 u38 38),(R (R Z6878 u52 52) u116 116),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3182⟩,⟨⟨Z807,Z4939,Z807,Z807⟩,⟨Z1547,Z5792,Z1547,Z1547⟩,⟨(R u44 Z2454 44),(R (R Z7316 u52 52) u116 116),(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3303⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3357,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z828,Z4960,Z828,Z828⟩,⟨(R u91 Z1592 91),Z5870,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u121 Z2519 121),Z7385,(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩,⟨⟨(R Z296 u69 69),Z3690,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R Z5149 u36 36),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R (R u37 Z1888 37) u38 38),Z6366,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u55 Z2807 55),Z7565,(R u55 Z2807 55),(R u55 Z2807 55)⟩⟩,⟨⟨Z565,Z4657,Z565,Z565⟩,⟨Z1241,Z5396,Z1241,Z1241⟩,⟨(R u44 Z2175 44),Z6776,(R u44 Z2175 44),(R u44 Z2175 44)⟩,(R u121 Z2978 121)⟩,⟨⟨Z711,(R Z4855 u8 8),Z711,Z711⟩,⟨Z1476,Z5647,Z1476,Z1476⟩,⟨Z2382,Z6947,Z2382,Z2382⟩,Z3211⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3445,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z916,Z5008,Z916,Z916⟩,⟨Z1641,Z6000,Z1641,Z1641⟩,⟨(R Z2589 u116 116),Z7435,(R Z2589 u116 116),(R Z2589 u116 116)⟩⟩,⟨⟨(R u71 Z380 71),Z3754,(R u71 Z380 71),(R u71 Z380 71)⟩,⟨(R u85 Z1122 85),Z5201,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u101 Z1940 101),(R (R Z6518 u52 52) u116 116),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u55 Z2861 55),Z7679,(R u55 Z2861 55),(R u55 Z2861 55)⟩⟩,⟨⟨(R (R Z617 u74 74) u108 108),(R Z4749 u8 8),(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5439,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u44 Z2235 44),Z6803,(R u44 Z2235 44),(R u44 Z2235 44)⟩,(R Z3100 u116 116)⟩,⟨⟨(R u71 Z752 71),(R Z4879 u8 8),(R u71 Z752 71),(R u71 Z752 71)⟩,⟨Z1510,Z5728,Z1510,Z1510⟩,⟨Z2418,Z6986,Z2418,Z2418⟩,Z3269⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3547,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u91 Z971 91),Z5039,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6069,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u101 (R u85 Z2736 85) 101),Z7476,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨Z396,Z3833,Z396,Z396⟩,⟨Z1140,Z5324,Z1140,Z1140⟩,⟨(R (R Z2032 u36 36) u38 38),(R (R Z6616 u52 52) u116 116),(R (R Z2032 u36 36) u38 38),(R (R Z2032 u36 36) u38 38)⟩,⟨(R (R Z2908 u116 116) u119 119),Z7773,(R (R Z2908 u116 116) u119 119),(R (R Z2908 u116 116) u119 119)⟩⟩,⟨⟨(R Z665 u69 69),(R Z4788 u8 8),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1381 91),Z5477,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2310 101),Z6855,(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u121 Z3150 121)⟩,⟨⟨Z783,Z4905,Z783,Z783⟩,⟨Z1533,(R Z5761 u36 36),Z1533,Z1533⟩,⟨(R u44 Z2442 44),(R (R Z7027 u52 52) u116 116),(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3288⟩⟩,⟨⟨⟨Z186,Z3603,Z186,Z186⟩,⟨Z1029,Z5090,Z1029,Z1029⟩,⟨Z1811,Z6274,Z1811,Z1811⟩,⟨Z2783,(R (R Z7518 u52 52) u116 116),Z2783,Z2783⟩⟩,⟨⟨(R u10 Z480 10),Z3881,(R u10 Z480 10),(R u10 Z480 10)⟩,⟨Z1214,Z5370,Z1214,Z1214⟩,⟨(R u121 Z2093 121),Z6722,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2941 121),Z7809,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u10 Z682 10),(R Z4810 u8 8),(R u10 Z682 10),(R u10 Z682 10)⟩,⟨(R u27 Z1400 27),(R Z5544 u36 36),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2356,Z6920,Z2356,Z2356⟩,Z3193⟩,⟨⟨Z812,Z4943,Z812,Z812⟩,⟨Z1552,Z5813,Z1552,Z1552⟩,⟨Z2465,Z7337,Z2465,Z2465⟩,Z3308⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3313,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z817,Z4948,Z817,Z817⟩,⟨(R u27 Z1565 27),Z5832,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2476,(R (R Z7349 u52 52) u116 116),Z2476,Z2476⟩⟩,⟨⟨Z191,Z3642,Z191,Z191⟩,⟨(R Z1039 u116 116),Z5123,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R Z1817 u97 97),Z6306,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2792,(R (R Z7535 u52 52) u116 116),Z2792,Z2792⟩⟩,⟨⟨(R u10 Z485 10),(R Z3991 u8 8),(R u10 Z485 10),(R u10 Z485 10)⟩,⟨(R Z1224 u8 8),(R Z5379 u36 36),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u121 Z2109 121),Z6728,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2946,(R (R Z7833 u52 52) u116 116),Z2946,Z2946⟩⟩,⟨⟨Z687,(R Z4830 u8 8),Z687,Z687⟩,⟨(R u91 Z1423 91),Z5600,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2365,Z6927,Z2365,Z2365⟩,Z3199⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3376,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z866 65),Z4980,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1614,Z5966,Z1614,Z1614⟩,⟨Z2541,Z7400,Z2541,Z2541⟩⟩,⟨⟨(R u71 Z334 71),Z3727,(R u71 Z334 71),(R u71 Z334 71)⟩,⟨Z1095,Z5175,Z1095,Z1095⟩,⟨(R u101 Z1896 101),(R (R Z6385 u52 52) u116 116),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u55 Z2815 55),Z7655,(R u55 Z2815 55),(R u55 Z2815 55)⟩⟩,⟨⟨(R u44 (R u10 Z578 10) 44),(R Z4736 u8 8),(R u44 (R u10 Z578 10) 44),(R u44 (R u10 Z578 10) 44)⟩,⟨Z1248,Z5402,Z1248,Z1248⟩,⟨(R Z2217 u108 108),Z6785,(R Z2217 u108 108),(R Z2217 u108 108)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R Z719 u74 74),(R (R Z4861 u8 8) u36 36),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1496,Z5659,Z1496,Z1496⟩,⟨Z2398,Z6954,Z2398,Z2398⟩,Z3247⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3465,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z930,Z5021,Z930,Z930⟩,⟨Z1649,(R (R Z6016 u52 52) u116 116),Z1649,Z1649⟩,⟨(R (R Z2642 u116 116) u119 119),Z7456,(R (R Z2642 u116 116) u119 119),(R (R Z2642 u116 116) u119 119)⟩⟩,⟨⟨(R u71 Z385 71),Z3786,(R u71 Z385 71),(R u71 Z385 71)⟩,⟨(R u85 Z1127 85),Z5261,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u55 (R u37 Z1961 37) 55),Z6584,(R u55 (R u37 Z1961 37) 55),(R u55 (R u37 Z1961 37) 55)⟩,⟨(R u55 Z2869 55),Z7700,(R u55 Z2869 55),(R u55 Z2869 55)⟩⟩,⟨⟨Z640,(R Z4764 u8 8),Z640,Z640⟩,⟨Z1344,Z5450,Z1344,Z1344⟩,⟨(R u44 (R Z2249 u36 36) 44),(R (R Z6825 u52 52) u116 116),(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,(R u57 Z3106 57)⟩,⟨⟨Z760,(R Z4886 u8 8),Z760,Z760⟩,⟨Z1515,Z5734,Z1515,Z1515⟩,⟨Z2431,(R (R Z7005 u52 52) u116 116),Z2431,Z2431⟩,Z3274⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3570,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u91 Z982 91),Z5052,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u98 Z1754 98),(R (R Z6086 u52 52) u116 116),(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨Z2760,(R (R Z7483 u52 52) u116 116),Z2760,Z2760⟩⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z3858,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨(R u85 Z1176 85),Z5340,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R Z6660 u52 52) u116 116),(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,⟨(R u121 Z2930 121),(R (R Z7787 u52 52) u116 116),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z671,(R Z4795 u8 8),Z671,Z671⟩,⟨(R u91 Z1387 91),Z5487,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u101 Z2320 101),Z6862,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3173⟩,⟨⟨(R Z798 u8 8),Z4914,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1540,(R Z5770 u36 36),Z1540,Z1540⟩,⟨(R u44 Z2447 44),Z7299,(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3295⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3321,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z821,Z4953,Z821,Z821⟩,⟨(R u27 Z1572 27),Z5847,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2483 u108 108),Z7367,(R Z2483 u108 108),(R Z2483 u108 108)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3651,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u85 Z1070 85),Z5134,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u98 Z1857 98),Z6320,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨Z2797,(R (R Z7542 u52 52) u116 116),Z2797,Z2797⟩⟩,⟨⟨(R u91 Z548 91),(R Z4035 u8 8),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1228,Z5383,Z1228,Z1228⟩,⟨(R u44 Z2129 44),Z6767,(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨(R u57 Z2953 57),(R (R Z7843 u52 52) u116 116),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z691,(R Z4845 u8 8),Z691,Z691⟩,⟨(R u91 Z1427 91),(R Z5609 u36 36),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2374,Z6935,Z2374,Z2374⟩,Z3203⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3413,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨Z894,Z4987,Z894,Z894⟩,⟨Z1623,Z5985,Z1623,Z1623⟩,⟨(R u98 Z2573 98),(R (R Z7407 u52 52) u116 116),(R u98 Z2573 98),(R u98 Z2573 98)⟩⟩,⟨⟨(R u71 Z345 71),Z3745,(R u71 Z345 71),(R u71 Z345 71)⟩,⟨Z1109,Z5186,Z1109,Z1109⟩,⟨(R u101 Z1933 101),Z6390,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨(R u55 Z2824 55),Z7662,(R u55 Z2824 55),(R u55 Z2824 55)⟩⟩,⟨⟨Z596,(R Z4740 u8 8),Z596,Z596⟩,⟨Z1252,Z5414,Z1252,Z1252⟩,⟨Z2222,Z6790,Z2222,Z2222⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R Z723 u74 74),(R (R Z4867 u8 8) u36 36),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1503,Z5703,Z1503,Z1503⟩,⟨Z2406,Z6973,Z2406,Z2406⟩,(R Z3262 u119 119)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3472,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z934,Z5029,Z934,Z934⟩,⟨Z1653,Z6042,Z1653,Z1653⟩,⟨Z2700,Z7462,Z2700,Z2700⟩⟩,⟨⟨(R u71 Z389 71),Z3814,(R u71 Z389 71),(R u71 Z389 71)⟩,⟨(R u85 Z1131 85),Z5289,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u101 Z1985 101),(R (R Z6588 u52 52) u116 116),(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨Z2879,(R (R Z7719 u52 52) u116 116),Z2879,Z2879⟩⟩,⟨⟨Z647,(R Z4776 u8 8),Z647,Z647⟩,⟨(R Z1356 u74 74),Z5460,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u37 Z2284 37),(R (R Z6835 u52 52) u116 116),(R u37 Z2284 37),(R u37 Z2284 37)⟩,(R u121 Z3136 121)⟩,⟨⟨(R u71 Z768 71),(R Z4898 u8 8),(R u71 Z768 71),(R u71 Z768 71)⟩,⟨Z1519,Z5747,Z1519,Z1519⟩,⟨Z2435,Z7011,Z2435,Z2435⟩,Z3278⟩⟩,⟨⟨⟨Z174,Z3579,Z174,Z174⟩,⟨Z1000,Z5066,Z1000,Z1000⟩,⟨(R u98 (R Z1762 u97 97) 98),Z6234,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨(R Z2774 u38 38),Z7504,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u65 Z447 65),Z3866,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u85 (R u71 Z1186 71) 85),Z5350,(R u85 (R u71 Z1186 71) 85),(R u85 (R u71 Z1186 71) 85)⟩,⟨Z2055,(R (R Z6692 u52 52) u116 116),Z2055,Z2055⟩,⟨(R u121 Z2934 121),(R (R Z7793 u52 52) u116 116),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z675,(R Z4801 u8 8),Z675,Z675⟩,⟨(R u91 Z1391 91),Z5493,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2341,(R (R Z6874 u52 52) u116 116),Z2341,Z2341⟩,Z3179⟩,⟨⟨(R Z803 u8 8),Z4930,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1544,(R Z5784 u36 36),Z1544,Z1544⟩,⟨Z2451,Z7311,Z2451,Z2451⟩,Z3300⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3352,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z825,Z4957,Z825,Z825⟩,⟨(R u91 Z1586 91),Z5851,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2487 u108 108),Z7374,(R Z2487 u108 108),(R Z2487 u108 108)⟩⟩,⟨⟨Z287,Z3666,Z287,Z287⟩,⟨(R u85 Z1079 85),Z5144,(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R u37 Z1881 37),Z6338,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2803,(R (R Z7557 u52 52) u116 116),Z2803,Z2803⟩⟩,⟨⟨(R u91 Z557 91),Z4107,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1235,Z5392,Z1235,Z1235⟩,⟨(R (R Z2166 u74 74) u108 108),Z6773,(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,(R u121 Z2975 121)⟩,⟨⟨Z705,(R Z4851 u8 8),Z705,Z705⟩,⟨Z1447,Z5628,Z1447,Z1447⟩,⟨Z2379,Z6941,Z2379,Z2379⟩,Z3208⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3420,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨Z908,(R Z5002 u36 36),Z908,Z908⟩,⟨Z1631,Z5995,Z1631,Z1631⟩,⟨Z2585,Z7429,Z2585,Z2585⟩⟩,⟨⟨(R u71 (R Z349 u69 69) 71),Z3750,(R u71 (R Z349 u69 69) 71),(R u71 (R Z349 u69 69) 71)⟩,⟨Z1113,Z5190,Z1113,Z1113⟩,⟨(R u101 (R u98 Z1937 98) 101),(R (R Z6480 u52 52) u116 116),(R u101 (R u98 Z1937 98) 101),(R u101 (R u98 Z1937 98) 101)⟩,⟨(R u55 Z2830 55),(R (R Z7674 u52 52) u116 116),(R u55 Z2830 55),(R u55 Z2830 55)⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),(R Z4744 u8 8),(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5431,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u44 Z2229 44),Z6800,(R u44 Z2229 44),(R u44 Z2229 44)⟩,(R Z3074 u52 52)⟩,⟨⟨Z728,(R Z4873 u8 8),Z728,Z728⟩,⟨Z1507,Z5721,Z1507,Z1507⟩,⟨Z2413,(R (R Z6978 u52 52) u116 116),Z2413,Z2413⟩,Z3266⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3495,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u91 Z964 91),Z5036,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1657,Z6058,Z1657,Z1657⟩,⟨(R u55 (R u37 Z2714 37) 55),Z7467,(R u55 (R u37 Z2714 37) 55),(R u55 (R u37 Z2714 37) 55)⟩⟩,⟨⟨Z393,Z3820,Z393,Z393⟩,⟨Z1137,Z5319,Z1137,Z1137⟩,⟨(R u101 (R u71 Z1997 71) 101),Z6610,(R u101 (R u71 Z1997 71) 101),(R u101 (R u71 Z1997 71) 101)⟩,⟨Z2905,Z7770,Z2905,Z2905⟩⟩,⟨⟨Z657,(R Z4784 u8 8),Z657,Z657⟩,⟨(R u91 Z1378 91),(R Z5469 u36 36),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u37 Z2291 37),Z6851,(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u121 Z3143 121)⟩,⟨⟨Z778,(R Z4902 u8 8),Z778,Z778⟩,⟨Z1526,Z5751,Z1526,Z1526⟩,⟨Z2439,Z7022,Z2439,Z2439⟩,Z3282⟩⟩,⟨⟨⟨Z181,Z3596,Z181,Z181⟩,⟨Z1021,Z5084,Z1021,Z1021⟩,⟨(R Z1787 u36 36),Z6260,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2779 u38 38),Z7509,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u10 Z472 10),Z3875,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨Z1205,Z5361,Z1205,Z1205⟩,⟨Z2059,Z6716,Z2059,Z2059⟩,⟨(R u121 Z2938 121),Z7805,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z679,(R Z4805 u8 8),Z679,Z679⟩,⟨(R u27 Z1395 27),Z5504,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2353 u38 38),(R (R Z6880 u52 52) u116 116),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3184⟩,⟨⟨Z809,Z4940,Z809,Z809⟩,⟨Z1548,Z5793,Z1548,Z1548⟩,⟨Z2455,Z7317,Z2455,Z2455⟩,Z3304⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3359,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z829,Z4962,Z829,Z829⟩,⟨(R u91 Z1596 91),Z5871,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u121 Z2523 121),(R (R Z7388 u52 52) u116 116),(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨(R Z297 u69 69),Z3691,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u85 (R Z1091 u69 69) 85),(R Z5150 u36 36),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u101 Z1889 101),Z6369,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u55 Z2808 55),(R (R Z7639 u52 52) u116 116),(R u55 Z2808 55),(R u55 Z2808 55)⟩⟩,⟨⟨(R u10 Z566 10),Z4659,(R u10 Z566 10),(R u10 Z566 10)⟩,⟨Z1242,Z5398,Z1242,Z1242⟩,⟨Z2207,Z6778,Z2207,Z2207⟩,(R u121 Z2979 121)⟩,⟨⟨Z712,(R Z4856 u8 8),Z712,Z712⟩,⟨(R u85 Z1481 85),Z5648,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2388,Z6948,Z2388,Z2388⟩,(R u55 Z3219 55)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3446,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z922,(R Z5013 u36 36),Z922,Z922⟩,⟨Z1642,Z6005,Z1642,Z1642⟩,⟨Z2594,Z7438,Z2594,Z2594⟩⟩,⟨⟨(R u71 Z381 71),Z3756,(R u71 Z381 71),(R u71 Z381 71)⟩,⟨(R u85 Z1123 85),Z5204,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u101 Z1941 101),(R (R Z6520 u52 52) u116 116),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u55 Z2862 55),(R (R Z7682 u52 52) u116 116),(R u55 Z2862 55),(R u55 Z2862 55)⟩⟩,⟨⟨Z618,(R Z4750 u8 8),Z618,Z618⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5440,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u44 Z2236 44),Z6820,(R u44 Z2236 44),(R u44 Z2236 44)⟩,(R Z3101 u108 108)⟩,⟨⟨Z754,(R Z4880 u8 8),Z754,Z754⟩,⟨Z1511,Z5729,Z1511,Z1511⟩,⟨Z2421,(R (R Z6988 u52 52) u116 116),Z2421,Z2421⟩,Z3270⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3550,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u91 Z973 91),Z5040,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6070,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u101 (R u85 Z2745 85) 101),Z7478,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨Z397,Z3835,Z397,Z397⟩,⟨Z1141,Z5326,Z1141,Z1141⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z6618,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R Z2909 u119 119),Z7775,(R Z2909 u119 119),(R Z2909 u119 119)⟩⟩,⟨⟨(R Z666 u69 69),(R (R Z4789 u8 8) u36 36),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1382 91),Z5478,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u101 Z2311 101),Z6857,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3155⟩,⟨⟨Z784,Z4907,Z784,Z784⟩,⟨Z1534,(R Z5764 u36 36),Z1534,Z1534⟩,⟨Z2443,(R (R Z7031 u52 52) u116 116),Z2443,Z2443⟩,Z3291⟩⟩,⟨⟨⟨Z187,Z3613,Z187,Z187⟩,⟨Z1032,Z5091,Z1032,Z1032⟩,⟨(R Z1812 u97 97),Z6276,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨Z2784,Z7519,Z2784,Z2784⟩⟩,⟨⟨(R u10 Z481 10),Z3882,(R u10 Z481 10),(R u10 Z481 10)⟩,⟨Z1216,Z5371,Z1216,Z1216⟩,⟨(R u121 Z2096 121),Z6723,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2942 121),Z7811,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u10 Z683 10),(R Z4812 u8 8),(R u10 Z683 10),(R u10 Z683 10)⟩,⟨(R u27 Z1403 27),Z5587,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2358,Z6921,Z2358,Z2358⟩,Z3194⟩,⟨⟨Z813,Z4944,Z813,Z813⟩,⟨(R u27 Z1554 27),Z5819,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2469,Z7338,Z2469,Z2469⟩,Z3309⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3314,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z818,Z4949,Z818,Z818⟩,⟨(R u27 Z1566 27),Z5833,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2477,Z7362,Z2477,Z2477⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3644,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R Z1040 u116 116),Z5124,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u98 Z1845 98),Z6308,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2793,Z7536,Z2793,Z2793⟩⟩,⟨⟨(R u91 Z541 91),(R (R Z4011 u8 8) u36 36),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R Z1225 u8 8),(R Z5380 u36 36),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R Z2112 u97 97),Z6730,(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨(R u57 Z2947 57),Z7836,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u10 Z688 10),(R Z4834 u8 8),(R u10 Z688 10),(R u10 Z688 10)⟩,⟨(R u91 Z1424 91),Z5601,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2367,(R (R Z6928 u52 52) u116 116),Z2367,Z2367⟩,Z3200⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3378,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R u85 (R u65 Z868 65) 85),Z4982,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1620,Z5974,Z1620,Z1620⟩,⟨Z2548,Z7403,Z2548,Z2548⟩⟩,⟨⟨(R u71 Z335 71),Z3729,(R u71 Z335 71),(R u71 Z335 71)⟩,⟨Z1106,Z5176,Z1106,Z1106⟩,⟨(R u101 Z1901 101),(R (R Z6386 u52 52) u116 116),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u55 Z2817 55),(R (R Z7656 u52 52) u116 116),(R u55 Z2817 55),(R u55 Z2817 55)⟩⟩,⟨⟨(R u44 (R u10 Z580 10) 44),(R Z4737 u8 8),(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,⟨Z1249,Z5409,Z1249,Z1249⟩,⟨(R Z2219 u108 108),Z6787,(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R Z720 u74 74),(R (R Z4864 u8 8) u36 36),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1500,Z5661,Z1500,Z1500⟩,⟨Z2401,(R (R Z6955 u52 52) u116 116),Z2401,Z2401⟩,(R Z3258 u119 119)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3469,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z931,Z5022,Z931,Z931⟩,⟨Z1650,Z6018,Z1650,Z1650⟩,⟨(R Z2644 u116 116),(R (R Z7457 u52 52) u116 116),(R Z2644 u116 116),(R Z2644 u116 116)⟩⟩,⟨⟨(R u71 Z386 71),Z3810,(R u71 Z386 71),(R u71 Z386 71)⟩,⟨(R u85 Z1128 85),(R Z5273 u36 36),(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u37 Z1969 37),(R (R Z6585 u52 52) u116 116),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2873,(R (R Z7701 u52 52) u116 116),Z2873,Z2873⟩⟩,⟨⟨Z642,(R Z4765 u8 8),Z642,Z642⟩,⟨Z1351,Z5452,Z1351,Z1351⟩,⟨Z2276,Z6826,Z2276,Z2276⟩,(R u57 Z3112 57)⟩,⟨⟨(R u71 Z761 71),(R Z4887 u8 8),(R u71 Z761 71),(R u71 Z761 71)⟩,⟨Z1516,Z5735,Z1516,Z1516⟩,⟨Z2432,Z7006,Z2432,Z2432⟩,Z3275⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3572,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z985,Z5053,Z985,Z985⟩,⟨(R u98 (R Z1759 u97 97) 98),(R (R Z6087 u52 52) u116 116),(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨Z2764,(R (R Z7485 u52 52) u116 116),Z2764,Z2764⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z3859,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R u85 (R u71 Z1177 71) 85),Z5341,(R u85 (R u71 Z1177 71) 85),(R u85 (R u71 Z1177 71) 85)⟩,⟨Z2049,(R (R Z6674 u52 52) u116 116),Z2049,Z2049⟩,⟨(R u121 Z2931 121),Z7788,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u10 Z672 10),(R Z4796 u8 8),(R u10 Z672 10),(R u10 Z672 10)⟩,⟨(R u91 Z1388 91),Z5488,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z2322 101),Z6869,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3174⟩,⟨⟨(R Z799 u8 8),Z4917,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1541,(R Z5771 u36 36),Z1541,Z1541⟩,⟨(R u44 Z2448 44),Z7301,(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3296⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3339,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z822,Z4954,Z822,Z822⟩,⟨(R u91 Z1580 91),Z5848,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2484 u108 108),Z7371,(R Z2484 u108 108),(R Z2484 u108 108)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3661,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u85 Z1072 85),(R Z5138 u36 36),(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R (R Z1869 u108 108) u116 116),Z6326,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨Z2800,Z7543,Z2800,Z2800⟩⟩,⟨⟨(R u91 Z550 91),Z4063,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1230,Z5386,Z1230,Z1230⟩,⟨(R u44 (R u10 Z2130 10) 44),Z6768,(R u44 (R u10 Z2130 10) 44),(R u44 (R u10 Z2130 10) 44)⟩,⟨(R u57 Z2956 57),(R (R Z7845 u52 52) u116 116),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z699,(R Z4847 u8 8),Z699,Z699⟩,⟨(R u91 Z1428 91),(R Z5613 u36 36),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2376,Z6937,Z2376,Z2376⟩,Z3204⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3415,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z898,Z4988,Z898,Z898⟩,⟨Z1626,Z5986,Z1626,Z1626⟩,⟨Z2574,Z7410,Z2574,Z2574⟩⟩,⟨⟨(R u71 Z346 71),Z3746,(R u71 Z346 71),(R u71 Z346 71)⟩,⟨Z1110,Z5187,Z1110,Z1110⟩,⟨(R u101 Z1934 101),Z6458,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R u55 Z2827 55),(R (R Z7663 u52 52) u116 116),(R u55 Z2827 55),(R u55 Z2827 55)⟩⟩,⟨⟨Z608,(R (R Z4741 u8 8) u36 36),Z608,Z608⟩,⟨Z1253,Z5415,Z1253,Z1253⟩,⟨(R u44 Z2224 44),Z6794,(R u44 Z2224 44),(R u44 Z2224 44)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z724,(R Z4868 u8 8),Z724,Z724⟩,⟨Z1504,(R Z5713 u36 36),Z1504,Z1504⟩,⟨Z2407,Z6974,Z2407,Z2407⟩,(R Z3263 u119 119)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3475,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z935,Z5032,Z935,Z935⟩,⟨Z1654,Z6046,Z1654,Z1654⟩,⟨(R u55 (R u37 Z2703 37) 55),Z7463,(R u55 (R u37 Z2703 37) 55),(R u55 (R u37 Z2703 37) 55)⟩⟩,⟨⟨Z390,Z3816,Z390,Z390⟩,⟨Z1133,Z5314,Z1133,Z1133⟩,⟨(R u101 Z1986 101),Z6590,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨Z2899,(R (R Z7723 u52 52) u116 116),Z2899,Z2899⟩⟩,⟨⟨Z650,(R Z4777 u8 8),Z650,Z650⟩,⟨(R Z1357 u74 74),Z5461,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u37 Z2285 37),Z6836,(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u121 Z3137 121)⟩,⟨⟨(R u71 Z770 71),(R Z4899 u8 8),(R u71 Z770 71),(R u71 Z770 71)⟩,⟨Z1521,Z5748,Z1521,Z1521⟩,⟨(R u44 Z2436 44),(R (R Z7012 u52 52) u116 116),(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3279⟩⟩,⟨⟨⟨Z175,Z3591,Z175,Z175⟩,⟨Z1001,Z5075,Z1001,Z1001⟩,⟨(R u98 (R Z1763 u97 97) 98),Z6238,(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,⟨(R Z2776 u38 38),Z7506,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u65 Z450 65),Z3868,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u85 (R u71 Z1188 71) 85),Z5352,(R u85 (R u71 Z1188 71) 85),(R u85 (R u71 Z1188 71) 85)⟩,⟨Z2056,(R (R Z6698 u52 52) u116 116),Z2056,Z2056⟩,⟨(R u121 Z2935 121),Z7795,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u10 Z676 10),(R Z4802 u8 8),(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u91 Z1392 91),Z5496,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2348,Z6875,Z2348,Z2348⟩,Z3180⟩,⟨⟨Z804,Z4933,Z804,Z804⟩,⟨Z1545,(R Z5785 u36 36),Z1545,Z1545⟩,⟨(R u44 Z2452 44),Z7312,(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3301⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3353,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z826,Z4958,Z826,Z826⟩,⟨(R u91 Z1590 91),Z5852,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u57 Z2490 57),Z7376,(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨Z290,Z3668,Z290,Z290⟩,⟨(R u85 Z1081 85),Z5145,(R u85 Z1081 85),(R u85 Z1081 85)⟩,⟨(R u37 Z1882 37),Z6354,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2804,(R (R Z7561 u52 52) u116 116),Z2804,Z2804⟩⟩,⟨⟨(R u91 Z558 91),Z4297,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1237,Z5393,Z1237,Z1237⟩,⟨Z2170,Z6774,Z2170,Z2170⟩,(R u121 Z2976 121)⟩,⟨⟨Z706,(R Z4852 u8 8),Z706,Z706⟩,⟨(R Z1469 u21 21),Z5634,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2380,(R (R Z6942 u52 52) u116 116),Z2380,Z2380⟩,Z3209⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3441,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z909,Z5004,Z909,Z909⟩,⟨Z1636,Z5996,Z1636,Z1636⟩,⟨(R u98 Z2586 98),(R (R Z7430 u52 52) u116 116),(R u98 Z2586 98),(R u98 Z2586 98)⟩⟩,⟨⟨(R u71 (R Z350 u69 69) 71),Z3752,(R u71 (R Z350 u69 69) 71),(R u71 (R Z350 u69 69) 71)⟩,⟨Z1114,Z5191,Z1114,Z1114⟩,⟨(R u101 (R u98 Z1938 98) 101),Z6482,(R u101 (R u98 Z1938 98) 101),(R u101 (R u98 Z1938 98) 101)⟩,⟨(R u55 Z2831 55),Z7675,(R u55 Z2831 55),(R u55 Z2831 55)⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),(R Z4747 u8 8),(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5432,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u44 Z2230 44),Z6801,(R u44 Z2230 44),(R u44 Z2230 44)⟩,Z3091⟩,⟨⟨(R Z749 u7 7),(R Z4876 u8 8),(R Z749 u7 7),(R Z749 u7 7)⟩,⟨Z1508,Z5725,Z1508,Z1508⟩,⟨Z2414,Z6979,Z2414,Z2414⟩,Z3267⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3545,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u91 Z967 91),Z5037,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1658,Z6066,Z1658,Z1658⟩,⟨(R u101 Z2732 101),Z7474,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z394,Z3823,Z394,Z394⟩,⟨Z1138,Z5320,Z1138,Z1138⟩,⟨(R u101 (R u71 Z1999 71) 101),Z6612,(R u101 (R u71 Z1999 71) 101),(R u101 (R u71 Z1999 71) 101)⟩,⟨(R (R Z2906 u116 116) u119 119),Z7771,(R (R Z2906 u116 116) u119 119),(R (R Z2906 u116 116) u119 119)⟩⟩,⟨⟨Z660,(R Z4786 u8 8),Z660,Z660⟩,⟨(R u91 Z1379 91),Z5473,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2304 101),(R (R Z6852 u52 52) u116 116),(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u121 Z3144 121)⟩,⟨⟨Z780,(R Z4903 u8 8),Z780,Z780⟩,⟨Z1529,Z5752,Z1529,Z1529⟩,⟨(R u44 Z2440 44),(R (R Z7023 u52 52) u116 116),(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3283⟩⟩,⟨⟨⟨Z183,Z3599,Z183,Z183⟩,⟨Z1026,Z5087,Z1026,Z1026⟩,⟨(R Z1788 u36 36),Z6262,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2780,Z7513,Z2780,Z2780⟩⟩,⟨⟨(R u10 Z475 10),Z3876,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨Z1206,Z5366,Z1206,Z1206⟩,⟨Z2060,Z6719,Z2060,Z2060⟩,⟨(R u121 Z2939 121),Z7807,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z680,(R Z4808 u8 8),Z680,Z680⟩,⟨(R u27 Z1398 27),Z5505,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2354 u38 38),Z6917,(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3186⟩,⟨⟨Z810,Z4941,Z810,Z810⟩,⟨Z1549,Z5798,Z1549,Z1549⟩,⟨Z2463,Z7334,Z2463,Z2463⟩,Z3305⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3372,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z830,Z4963,Z830,Z830⟩,⟨(R u91 Z1597 91),Z5872,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u121 Z2525 121),(R (R Z7392 u52 52) u116 116),(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨(R Z298 u69 69),Z3692,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R Z5153 u36 36),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u101 Z1891 101),Z6370,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u55 Z2810 55),Z7640,(R u55 Z2810 55),(R u55 Z2810 55)⟩⟩,⟨⟨(R u44 (R u10 Z569 10) 44),Z4719,(R u44 (R u10 Z569 10) 44),(R u44 (R u10 Z569 10) 44)⟩,⟨Z1243,Z5399,Z1243,Z1243⟩,⟨Z2209,Z6781,Z2209,Z2209⟩,(R u121 Z2980 121)⟩,⟨⟨Z713,(R Z4857 u8 8),Z713,Z713⟩,⟨(R u85 Z1482 85),Z5649,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2389,Z6950,Z2389,Z2389⟩,Z3234⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3449,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z924,(R Z5014 u36 36),Z924,Z924⟩,⟨Z1646,Z6007,Z1646,Z1646⟩,⟨(R u55 Z2606 55),(R (R Z7440 u52 52) u116 116),(R u55 Z2606 55),(R u55 Z2606 55)⟩⟩,⟨⟨(R u71 Z382 71),Z3757,(R u71 Z382 71),(R u71 Z382 71)⟩,⟨(R u85 Z1124 85),Z5214,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1958,Z6522,Z1958,Z1958⟩,⟨(R u55 Z2863 55),(R (R Z7684 u52 52) u116 116),(R u55 Z2863 55),(R u55 Z2863 55)⟩⟩,⟨⟨Z621,(R Z4753 u8 8),Z621,Z621⟩,⟨Z1307,Z5441,Z1307,Z1307⟩,⟨(R u44 Z2239 44),Z6821,(R u44 Z2239 44),(R u44 Z2239 44)⟩,(R (R Z3102 u108 108) u116 116)⟩,⟨⟨(R u71 Z755 71),(R Z4881 u8 8),(R u71 Z755 71),(R u71 Z755 71)⟩,⟨Z1512,Z5730,Z1512,Z1512⟩,⟨Z2427,Z7001,Z2427,Z2427⟩,Z3271⟩⟩,⟨⟨⟨Z141,Z3563,Z141,Z141⟩,⟨(R u91 Z977 91),Z5041,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u98 Z1750 98),Z6071,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u101 (R u85 Z2746 85) 101),(R (R Z7479 u52 52) u116 116),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨Z399,Z3837,Z399,Z399⟩,⟨Z1147,Z5332,Z1147,Z1147⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),Z6620,(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,⟨(R (R Z2910 u116 116) u119 119),(R (R Z7783 u52 52) u116 116),(R (R Z2910 u116 116) u119 119),(R (R Z2910 u116 116) u119 119)⟩⟩,⟨⟨(R Z668 u69 69),(R Z4790 u8 8),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1383 91),Z5481,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u101 Z2313 101),Z6858,(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3158⟩,⟨⟨Z787,Z4908,Z787,Z787⟩,⟨Z1536,(R Z5765 u36 36),Z1536,Z1536⟩,⟨Z2444,(R (R Z7033 u52 52) u116 116),Z2444,Z2444⟩,Z3292⟩⟩,⟨⟨⟨Z188,Z3614,Z188,Z188⟩,⟨Z1036,Z5098,Z1036,Z1036⟩,⟨(R Z1813 u97 97),(R (R Z6278 u52 52) u116 116),(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨Z2786,Z7531,Z2786,Z2786⟩⟩,⟨⟨(R u10 Z482 10),Z3883,(R u10 Z482 10),(R u10 Z482 10)⟩,⟨Z1219,Z5372,Z1219,Z1219⟩,⟨(R u121 Z2100 121),Z6725,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2943 121),(R (R Z7812 u52 52) u116 116),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u10 Z684 10),(R Z4815 u8 8),(R u10 Z684 10),(R u10 Z684 10)⟩,⟨(R u27 Z1404 27),Z5591,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2359,Z6923,Z2359,Z2359⟩,Z3195⟩,⟨⟨Z814,Z4945,Z814,Z814⟩,⟨(R u27 Z1558 27),Z5820,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2470,(R (R Z7339 u52 52) u116 116),Z2470,Z2470⟩,Z3310⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3315,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z819,Z4950,Z819,Z819⟩,⟨(R u27 Z1570 27),Z5834,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2481,Z7365,Z2481,Z2481⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3645,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R Z1041 u116 116),Z5125,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u98 Z1848 98),Z6314,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2794,Z7540,Z2794,Z2794⟩⟩,⟨⟨(R u91 Z544 91),(R Z4023 u8 8),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1226 u8 8),(R Z5381 u36 36),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z2117,Z6764,Z2117,Z2117⟩,⟨(R u57 Z2950 57),(R (R Z7837 u52 52) u116 116),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u10 Z689 10),(R Z4836 u8 8),(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R u91 Z1425 91),Z5604,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2368,Z6932,Z2368,Z2368⟩,Z3201⟩⟩,⟨⟨⟨Z35,Z3380,Z35,Z35⟩,⟨(R u85 (R u65 Z875 65) 85),Z4983,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1621,Z5982,Z1621,Z1621⟩,⟨Z2559,Z7405,Z2559,Z2559⟩⟩,⟨⟨(R u71 Z336 71),Z3742,(R u71 Z336 71),(R u71 Z336 71)⟩,⟨Z1107,Z5177,Z1107,Z1107⟩,⟨(R u101 (R (R Z1904 u69 69) u97 97) 101),(R (R Z6387 u52 52) u116 116),(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u101 (R (R Z1904 u69 69) u97 97) 101)⟩,⟨(R u55 Z2819 55),Z7657,(R u55 Z2819 55),(R u55 Z2819 55)⟩⟩,⟨⟨(R u44 Z583 44),(R Z4738 u8 8),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1250,Z5412,Z1250,Z1250⟩,⟨(R Z2220 u108 108),Z6788,(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z721,(R (R Z4865 u8 8) u36 36),Z721,Z721⟩,⟨Z1501,Z5689,Z1501,Z1501⟩,⟨Z2403,Z6956,Z2403,Z2403⟩,(R Z3259 u119 119)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3470,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z932,Z5025,Z932,Z932⟩,⟨Z1651,Z6028,Z1651,Z1651⟩,⟨(R (R Z2645 u116 116) u119 119),Z7458,(R (R Z2645 u116 116) u119 119),(R (R Z2645 u116 116) u119 119)⟩⟩,⟨⟨(R u71 Z387 71),Z3811,(R u71 Z387 71),(R u71 Z387 71)⟩,⟨(R u85 Z1129 85),Z5277,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u55 (R u37 Z1970 37) 55),(R (R Z6586 u52 52) u116 116),(R u55 (R u37 Z1970 37) 55),(R u55 (R u37 Z1970 37) 55)⟩,⟨Z2874,Z7702,Z2874,Z2874⟩⟩,⟨⟨Z643,(R Z4766 u8 8),Z643,Z643⟩,⟨(R Z1354 u74 74),Z5455,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u37 Z2278 37),Z6830,(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u57 Z3118 57)⟩,⟨⟨(R u71 Z764 71),(R Z4888 u8 8),(R u71 Z764 71),(R u71 Z764 71)⟩,⟨Z1517,Z5736,Z1517,Z1517⟩,⟨Z2433,Z7008,Z2433,Z2433⟩,Z3276⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3574,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z989,Z5057,Z989,Z989⟩,⟨(R u98 (R Z1760 u97 97) 98),(R (R Z6088 u52 52) u116 116),(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,⟨Z2766,Z7501,Z2766,Z2766⟩⟩,⟨⟨(R u10 (R u1 Z415 1) 10),Z3860,(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨(R u71 Z1180 71),(R Z5342 u36 36),(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨Z2052,(R (R Z6676 u52 52) u116 116),Z2052,Z2052⟩,⟨(R u121 Z2932 121),Z7790,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z673,(R Z4798 u8 8),Z673,Z673⟩,⟨(R u91 Z1389 91),Z5490,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2325,(R (R Z6870 u52 52) u116 116),Z2325,Z2325⟩,Z3175⟩,⟨⟨(R Z801 u8 8),Z4920,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1542,(R Z5773 u36 36),Z1542,Z1542⟩,⟨Z2449,(R (R Z7303 u52 52) u116 116),Z2449,Z2449⟩,Z3298⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3341,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z823,Z4955,Z823,Z823⟩,⟨(R u91 Z1584 91),Z5849,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2485,Z7372,Z2485,Z2485⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3663,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u85 Z1073 85),Z5140,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u37 Z1879 37),(R (R Z6334 u52 52) u116 116),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2801,(R (R Z7553 u52 52) u116 116),Z2801,Z2801⟩⟩,⟨⟨(R u91 Z554 91),Z4093,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1231,Z5387,Z1231,Z1231⟩,⟨(R u98 Z2148 98),Z6770,(R u98 Z2148 98),(R u98 Z2148 98)⟩,⟨(R u121 Z2973 121),(R (R Z7850 u52 52) u116 116),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z700,(R (R Z4849 u8 8) u36 36),Z700,Z700⟩,⟨(R u91 Z1429 91),Z5621,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2377,Z6938,Z2377,Z2377⟩,Z3205⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3417,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨Z901,Z4995,Z901,Z901⟩,⟨Z1628,Z5988,Z1628,Z1628⟩,⟨(R u98 Z2577 98),Z7426,(R u98 Z2577 98),(R u98 Z2577 98)⟩⟩,⟨⟨(R u71 (R Z347 u69 69) 71),Z3747,(R u71 (R Z347 u69 69) 71),(R u71 (R Z347 u69 69) 71)⟩,⟨Z1111,Z5188,Z1111,Z1111⟩,⟨(R u101 Z1935 101),Z6464,(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨(R u55 Z2828 55),Z7664,(R u55 Z2828 55),(R u55 Z2828 55)⟩⟩,⟨⟨(R Z612 u74 74),(R Z4742 u8 8),(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5416,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u44 Z2226 44),Z6795,(R u44 Z2226 44),(R u44 Z2226 44)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z725,(R Z4869 u8 8),Z725,Z725⟩,⟨Z1505,Z5717,Z1505,Z1505⟩,⟨Z2409,Z6976,Z2409,Z2409⟩,Z3264⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3489,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u27 Z941 27),Z5033,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1655,Z6054,Z1655,Z1655⟩,⟨(R u37 Z2706 37),(R (R Z7464 u52 52) u116 116),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨Z391,Z3817,Z391,Z391⟩,⟨Z1134,Z5316,Z1134,Z1134⟩,⟨(R u101 (R u71 Z1988 71) 101),Z6592,(R u101 (R u71 Z1988 71) 101),(R u101 (R u71 Z1988 71) 101)⟩,⟨Z2900,(R (R Z7727 u52 52) u116 116),Z2900,Z2900⟩⟩,⟨⟨Z654,(R Z4780 u8 8),Z654,Z654⟩,⟨(R Z1358 u74 74),Z5462,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u37 Z2287 37),Z6848,(R u37 Z2287 37),(R u37 Z2287 37)⟩,(R u121 Z3138 121)⟩,⟨⟨Z773,(R Z4900 u8 8),Z773,Z773⟩,⟨Z1524,Z5749,Z1524,Z1524⟩,⟨Z2437,Z7013,Z2437,Z2437⟩,Z3280⟩⟩,⟨⟨⟨Z177,Z3593,Z177,Z177⟩,⟨Z1016,Z5077,Z1016,Z1016⟩,⟨Z1765,Z6240,Z1765,Z1765⟩,⟨(R Z2777 u38 38),Z7507,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R Z455 u74 74),Z3873,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1201,Z5356,Z1201,Z1201⟩,⟨Z2057,(R (R Z6700 u52 52) u116 116),Z2057,Z2057⟩,⟨(R u121 Z2936 121),Z7803,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u10 Z677 10),(R (R Z4803 u8 8) u36 36),(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u91 Z1393 91),Z5498,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2350 u38 38),Z6877,(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3181⟩,⟨⟨Z806,Z4937,Z806,Z806⟩,⟨Z1546,Z5789,Z1546,Z1546⟩,⟨(R u44 Z2453 44),Z7314,(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3302⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3355,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z827,Z4959,Z827,Z827⟩,⟨(R u91 Z1591 91),Z5869,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u121 Z2516 121),(R (R Z7384 u52 52) u116 116),(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨(R Z295 u69 69),Z3689,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u85 Z1083 85),(R Z5148 u36 36),(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R u37 Z1885 37),Z6358,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2805,(R (R Z7563 u52 52) u116 116),Z2805,Z2805⟩⟩,⟨⟨Z560,Z4299,Z560,Z560⟩,⟨Z1238,Z5394,Z1238,Z1238⟩,⟨(R u44 Z2172 44),(R (R Z6775 u52 52) u116 116),(R u44 Z2172 44),(R u44 Z2172 44)⟩,(R u121 Z2977 121)⟩,⟨⟨Z707,(R Z4854 u8 8),Z707,Z707⟩,⟨(R u85 Z1475 85),Z5636,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2381,Z6943,Z2381,Z2381⟩,Z3210⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3443,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z913,Z5005,Z913,Z913⟩,⟨Z1640,Z5998,Z1640,Z1640⟩,⟨(R u98 Z2587 98),Z7431,(R u98 Z2587 98),(R u98 Z2587 98)⟩⟩,⟨⟨(R u71 (R Z352 u69 69) 71),Z3753,(R u71 (R Z352 u69 69) 71),(R u71 (R Z352 u69 69) 71)⟩,⟨Z1115,Z5192,Z1115,Z1115⟩,⟨(R u101 Z1939 101),Z6498,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2859,(R (R Z7678 u52 52) u116 116),Z2859,Z2859⟩⟩,⟨⟨(R Z616 u108 108),(R Z4748 u8 8),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5436,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u44 Z2233 44),(R (R Z6802 u52 52) u116 116),(R u44 Z2233 44),(R u44 Z2233 44)⟩,(R (R Z3099 u108 108) u116 116)⟩,⟨⟨(R Z750 u7 7),(R Z4878 u8 8),(R Z750 u7 7),(R Z750 u7 7)⟩,⟨Z1509,Z5727,Z1509,Z1509⟩,⟨Z2415,Z6983,Z2415,Z2415⟩,Z3268⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3546,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u91 Z970 91),Z5038,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6068,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u101 Z2734 101),(R (R Z7475 u52 52) u116 116),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z395,Z3824,Z395,Z395⟩,⟨Z1139,Z5323,Z1139,Z1139⟩,⟨Z2011,(R (R Z6614 u52 52) u116 116),Z2011,Z2011⟩,⟨(R (R Z2907 u116 116) u119 119),(R (R Z7772 u52 52) u116 116),(R (R Z2907 u116 116) u119 119),(R (R Z2907 u116 116) u119 119)⟩⟩,⟨⟨Z663,(R Z4787 u8 8),Z663,Z663⟩,⟨(R u91 Z1380 91),Z5474,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2307 101),Z6853,(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u121 Z3149 121)⟩,⟨⟨Z781,Z4904,Z781,Z781⟩,⟨Z1530,(R Z5757 u36 36),Z1530,Z1530⟩,⟨(R u44 Z2441 44),Z7024,(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3284⟩⟩,⟨⟨⟨Z185,Z3602,Z185,Z185⟩,⟨Z1027,Z5089,Z1027,Z1027⟩,⟨Z1800,Z6264,Z1800,Z1800⟩,⟨Z2781,Z7516,Z2781,Z2781⟩⟩,⟨⟨(R u10 Z478 10),Z3879,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨Z1212,Z5369,Z1212,Z1212⟩,⟨Z2061,Z6720,Z2061,Z2061⟩,⟨(R u121 Z2940 121),(R (R Z7808 u52 52) u116 116),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z681,(R Z4809 u8 8),Z681,Z681⟩,⟨(R u27 Z1399 27),Z5507,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2355 u38 38),Z6918,(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3192⟩,⟨⟨Z811,(R Z4942 u36 36),Z811,Z811⟩,⟨Z1550,Z5799,Z1550,Z1550⟩,⟨Z2464,Z7335,Z2464,Z2464⟩,Z3307⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3373,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z859 65),Z4964,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u91 Z1598 91),Z5954,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u121 Z2529 121),(R (R Z7394 u52 52) u116 116),(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨(R u71 Z331 71),Z3694,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z5168,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u101 Z1892 101),Z6371,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u55 Z2811 55),Z7652,(R u55 Z2811 55),(R u55 Z2811 55)⟩⟩,⟨⟨(R u44 Z572 44),(R Z4733 u8 8),(R u44 Z572 44),(R u44 Z572 44)⟩,⟨Z1244,Z5400,Z1244,Z1244⟩,⟨Z2211,Z6782,Z2211,Z2211⟩,(R u121 Z2981 121)⟩,⟨⟨Z717,(R Z4858 u8 8),Z717,Z717⟩,⟨(R u85 Z1487 85),Z5655,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2392,Z6951,Z2392,Z2392⟩,Z3240⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3462,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z925,(R Z5017 u36 36),Z925,Z925⟩,⟨Z1647,Z6010,Z1647,Z1647⟩,⟨(R Z2618 u52 52),Z7453,(R Z2618 u52 52),(R Z2618 u52 52)⟩⟩,⟨⟨(R u71 Z383 71),Z3763,(R u71 Z383 71),(R u71 Z383 71)⟩,⟨(R u85 Z1125 85),Z5215,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u37 Z1959 37),Z6570,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u55 Z2867 55),Z7697,(R u55 Z2867 55),(R u55 Z2867 55)⟩⟩,⟨⟨Z634,(R Z4757 u8 8),Z634,Z634⟩,⟨(R u10 Z1324 10),Z5442,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R u44 Z2242 44),Z6823,(R u44 Z2242 44),(R u44 Z2242 44)⟩,(R (R Z3103 u108 108) u116 116)⟩,⟨⟨(R u71 Z758 71),(R Z4882 u8 8),(R u71 Z758 71),(R u71 Z758 71)⟩,⟨Z1513,Z5731,Z1513,Z1513⟩,⟨Z2429,Z7003,Z2429,Z2429⟩,Z3272⟩⟩,⟨⟨⟨Z149,Z3564,Z149,Z149⟩,⟨(R u91 Z979 91),Z5043,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u98 Z1752 98),Z6072,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2753,Z7480,Z2753,Z2753⟩⟩,⟨⟨Z405,Z3841,Z405,Z405⟩,⟨Z1148,Z5333,Z1148,Z1148⟩,⟨(R (R Z2035 u8 8) u38 38),Z6628,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R u57 Z2915 57),Z7784,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R Z669 u69 69),(R Z4791 u8 8),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1384 91),Z5484,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u101 Z2316 101),(R (R Z6859 u52 52) u116 116),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3166⟩,⟨⟨Z789,Z4910,Z789,Z789⟩,⟨Z1537,(R Z5767 u36 36),Z1537,Z1537⟩,⟨Z2445,Z7296,Z2445,Z2445⟩,Z3293⟩⟩,⟨⟨⟨Z189,Z3615,Z189,Z189⟩,⟨(R Z1037 u116 116),Z5115,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R Z1814 u97 97),(R (R Z6280 u52 52) u116 116),(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨Z2788,Z7533,Z2788,Z2788⟩⟩,⟨⟨(R u10 Z483 10),Z3886,(R u10 Z483 10),(R u10 Z483 10)⟩,⟨(R Z1222 u8 8),(R Z5375 u36 36),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u121 Z2102 121),Z6726,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2944 121),(R (R Z7814 u52 52) u116 116),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z685,(R Z4826 u8 8),Z685,Z685⟩,⟨(R u91 Z1421 91),Z5594,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2361,Z6924,Z2361,Z2361⟩,Z3196⟩,⟨⟨Z815,Z4946,Z815,Z815⟩,⟨(R u27 Z1559 27),Z5822,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2471,Z7344,Z2471,Z2471⟩,Z3311⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35596 ok35596)
